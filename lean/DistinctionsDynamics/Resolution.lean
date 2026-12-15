import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import DistinctionsDynamics.LinearClosure

/-! # Exact algebraic criteria for the resolution programme

These proofs concern group actions, linear observations, invariant spans, and
two distinct spectral modes. They do not assert complete positivity, entropy
optimality, density-matrix separation, finite-time semigroup convergence, or
physical selection. No reference repository is imported or modified.
-/

namespace DistinctionsDynamics.Resolution

section Selection

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Stabilizer inclusion makes transport of a candidate independent of the
chosen representative of an orbit point. -/
theorem transport_independent {x : X} {y : Y}
    (hstab : ∀ g : G, g • x = x → g • y = y)
    {g h : G} (hrep : g • x = h • x) : g • y = h • y := by
  have hx : (h⁻¹ * g) • x = x := by
    rw [mul_smul, hrep, inv_smul_smul]
  have hy := hstab (h⁻¹ * g) hx
  have hh := congrArg (fun z : Y => h • z) hy
  simpa only [mul_smul, smul_inv_smul] using hh

/-- Any equivariant deterministic selector must choose a stabilizer-fixed
candidate. This restriction is derived, not a field of a selector structure. -/
theorem equivariant_selection_stabilizer (f : X → Y)
    (heqv : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (x : X) (g : G) (hfix : g • x = x) : g • f x = f x := by
  rw [← heqv, hfix]

/-- Exact orbit-selection criterion. The displayed transport equation includes
the base value and equivariance on the orbit. Continuity is not asserted. -/
theorem orbit_selector_exists_iff (x : X) (y : Y) :
    (∃ f : {z : X // ∃ g : G, g • x = z} → Y,
      ∀ g : G, f ⟨g • x, ⟨g, rfl⟩⟩ = g • y) ↔
      ∀ g : G, g • x = x → g • y = y := by
  constructor
  · rintro ⟨f, hf⟩ g hg
    have heq : (⟨g • x, ⟨g, rfl⟩⟩ : {z : X // ∃ h : G, h • x = z}) =
        ⟨(1 : G) • x, ⟨1, rfl⟩⟩ := Subtype.ext (by simpa using hg)
    calc g • y = f ⟨g • x, ⟨g, rfl⟩⟩ := (hf g).symm
      _ = f ⟨(1 : G) • x, ⟨1, rfl⟩⟩ := congrArg f heq
      _ = y := by simpa using hf 1
  · intro hstab
    classical
    refine ⟨fun z => Classical.choose z.property • y, ?_⟩
    intro g
    exact transport_independent hstab (Classical.choose_spec
      (show ∃ h : G, h • x = g • x from ⟨g, rfl⟩))

/-- The base candidate determines its transported selector uniquely on the
whole orbit; no arbitrary representative can alter the result. -/
theorem orbit_selector_unique (x : X) (y : Y)
    (f h : {z : X // ∃ g : G, g • x = z} → Y)
    (hf : ∀ g : G, f ⟨g • x, ⟨g, rfl⟩⟩ = g • y)
    (hh : ∀ g : G, h ⟨g • x, ⟨g, rfl⟩⟩ = g • y) : f = h := by
  funext z
  obtain ⟨g, hg⟩ := z.property
  have hz : z = ⟨g • x, ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
  rw [hz, hf, hh]

end Selection

section Observations

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Kernel containment is equivalent to constancy on all retained-data
fibres, with both directions proved using differences. -/
theorem kernel_le_iff_fibre_constant (E : V →ₗ[K] V) (T : V →ₗ[K] W) :
    LinearMap.ker E ≤ LinearMap.ker T ↔
      ∀ x y, E x = E y → T x = T y := by
  constructor
  · intro h x y hxy
    have hx : x - y ∈ LinearMap.ker E := by
      change E (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have ht : T (x - y) = 0 := h hx
    exact sub_eq_zero.mp (by simpa only [map_sub] using ht)
  · intro h x hx
    change T x = 0
    simpa using h x 0 (by simpa using hx)

/-- An idempotent retained-data projection is sufficient for a linear readout
exactly when every discarded direction is invisible to that readout. -/
theorem readout_factors_iff_kernel (E : V →ₗ[K] V) (T : V →ₗ[K] W)
    (hE : E.comp E = E) :
    T.comp E = T ↔ LinearMap.ker E ≤ LinearMap.ker T := by
  rw [kernel_le_iff_fibre_constant]
  constructor
  · intro h x y same
    exact (LinearMap.congr_fun h x).symm.trans
      ((congrArg T same).trans (LinearMap.congr_fun h y))
  · intro h
    exact LinearMap.ext fun x => h (E x) x (LinearMap.congr_fun hE x)

/-- Failure of a retained-data closure has an actual indistinguishable pair
of vectors with different readouts. These vectors are not asserted to be states. -/
theorem nonclosure_witness (E : V →ₗ[K] V) (T : V →ₗ[K] W)
    (hE : E.comp E = E) (hfail : T.comp E ≠ T) :
    ∃ x y, E x = E y ∧ T x ≠ T y := by
  by_contra h
  push Not at h
  apply hfail
  exact (readout_factors_iff_kernel E T hE).mpr
    ((kernel_le_iff_fibre_constant E T).mpr h)

/-- Exact dynamic closure propagates to every discrete iterate. No continuity
or exponential-series argument is hidden in this discrete statement. -/
theorem retained_iterates (E L : V →ₗ[K] V)
    (hE : E.comp E = E)
    (hclose : E.comp L = (E.comp L).comp E) (n : ℕ) :
    E.comp (L ^ n) = E.comp ((E.comp L) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    have hc (z : V) : E (L z) = E (L (E z)) := LinearMap.congr_fun hclose z
    have hi (z : V) : E ((L ^ n) z) = E (((E.comp L) ^ n) z) :=
      LinearMap.congr_fun ih z
    have he (z : V) : E (E z) = E z := LinearMap.congr_fun hE z
    simp only [pow_succ', LinearMap.comp_apply, mul_apply_eq_comp, he]
    rw [hc, hi, ← hc]

end Observations

section ObservableClosure

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The one-letter case of the generated linear space. -/
def observableClosure (L : V →ₗ[K] V) (I : Submodule K V) : Submodule K V :=
  LinearClosure.generated (fun _ : Unit => L) (I : Set V)

theorem initial_le_observableClosure (L : V →ₗ[K] V) (I : Submodule K V) :
    I ≤ observableClosure L I :=
  fun _ h => LinearClosure.contains (fun _ : Unit => L) (I : Set V) h

theorem observableClosure_invariant (L : V →ₗ[K] V) (I : Submodule K V)
    {x : V} (hx : x ∈ observableClosure L I) : L x ∈ observableClosure L I :=
  LinearClosure.invariant (fun _ : Unit => L) (I : Set V) () hx

theorem observableClosure_minimal (L : V →ₗ[K] V) (I J : Submodule K V)
    (hIJ : I ≤ J) (hJ : ∀ x ∈ J, L x ∈ J) : observableClosure L I ≤ J :=
  LinearClosure.minimal (fun _ : Unit => L) (I : Set V) (fun _ h => hIJ h) (fun _ => hJ)

/-- Preserve the original powers presentation for downstream calculations. -/
theorem observableClosure_eq_powers (L : V →ₗ[K] V) (I : Submodule K V) :
    observableClosure L I = Submodule.span K {z | ∃ n : ℕ, ∃ x ∈ I, z = (L ^ n) x} := by
  have along (x : V) (w : List Unit) :
      LinearClosure.along (fun _ : Unit => L) x w = (L ^ w.length) x := by
    induction w with
    | nil => simp [LinearClosure.along]
    | cons a w ih =>
      change L (LinearClosure.along _ x w) = _
      rw [ih, List.length_cons, pow_succ']
      rfl
  unfold observableClosure LinearClosure.generated
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, w, rfl⟩
    exact ⟨w.length, x, hx, along x w⟩
  · rintro ⟨n, x, hx, rfl⟩
    exact ⟨x, hx, List.replicate n (), by rw [along, List.length_replicate]⟩

end ObservableClosure

section FinitePrediction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exact linear prediction equivalence is orthogonality of the difference
to the observed span. This does not replace a positivity proof for states. -/
theorem prediction_equivalent_iff (I : Submodule ℝ V) (x y : V) :
    (∀ b ∈ I, inner ℝ x b = inner ℝ y b) ↔ x - y ∈ Iᗮ := by
  rw [Submodule.mem_orthogonal']
  simp only [inner_sub_left, sub_eq_zero]

/-- A target is determined by all observations in a finite-dimensional span
exactly when it belongs to that span; double orthogonality supplies necessity. -/
theorem observable_membership_iff_blind [FiniteDimensional ℝ V]
    (I : Submodule ℝ V) (a : V) :
    a ∈ I ↔ ∀ x ∈ Iᗮ, inner ℝ x a = 0 := by
  simpa only [I.orthogonal_orthogonal] using (Iᗮ).mem_orthogonal a

end FinitePrediction

section SpectralSelection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Proportional first- and second-round-trip generators force the scale to
equal one plus each nonfixed eigenvalue. -/
theorem polynomial_generator_scale (M : V →ₗ[ℝ] V) {v : V} (hv : v ≠ 0)
    {r c : ℝ} (hr : r ≠ 1) (heig : M v = r • v)
    (hscale : M ^ 2 - LinearMap.id = c • (M - LinearMap.id)) : c = r + 1 := by
  have h := LinearMap.congr_fun hscale v
  have hcoeff : (r ^ 2 - 1) • v = (c * (r - 1)) • v := by
    simpa only [pow_two, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.id_apply,
      LinearMap.smul_apply, heig, map_smul, smul_smul, sub_smul, one_smul,
      smul_sub, mul_sub, mul_one] using h
  have heq : r ^ 2 - 1 = c * (r - 1) := (smul_left_injective ℝ hv) hcoeff
  have hz : (r - 1) * (r + 1 - c) = 0 := by nlinarith
  have hnonzero : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hc := (mul_eq_zero.mp hz).resolve_left hnonzero
  linarith

/-- Two distinct nonfixed eigenvalues preclude absorbing M²−I into a single
rate rescaling of M−I. Eigenvectors are explicitly nonzero. -/
theorem distinct_modes_not_proportional (M : V →ₗ[ℝ] V)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) {r s : ℝ}
    (hr : r ≠ 1) (hs : s ≠ 1) (hrs : r ≠ s)
    (hev : M v = r • v) (hew : M w = s • w) :
    ¬ ∃ c : ℝ, M ^ 2 - LinearMap.id = c • (M - LinearMap.id) := by
  rintro ⟨c, hc⟩
  have hcr := polynomial_generator_scale M hv hr hev hc
  have hcs := polynomial_generator_scale M hw hs hew hc
  exact hrs (by linarith)

end SpectralSelection

section FiniteWitness

/-- Four real mode coordinates, with one fixed mode and three distinct
contracted modes. CP realization of this spectrum is a separate matrix claim. -/
noncomputable def modeResponse : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := (![1, 1 / 16, 0, 1 / 4] : Fin 4 → ℝ) i * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' r x := by funext i; simp [mul_left_comm]

/-- The spectral nonselection theorem fires on explicit nonzero vectors;
the hypothesis is not vacuously satisfied by zero eigenvectors. -/
theorem modeResponse_not_proportional :
    ¬ ∃ c : ℝ, modeResponse ^ 2 - LinearMap.id =
      c • (modeResponse - LinearMap.id) := by
  apply distinct_modes_not_proportional modeResponse
    (v := Pi.single 2 1) (w := Pi.single 3 1) (r := 0) (s := 1 / 4)
  · intro h
    have := congrFun h 2
    norm_num at this
  · intro h
    have := congrFun h 3
    norm_num at this
  · norm_num
  · norm_num
  · norm_num
  · ext i
    fin_cases i <;> norm_num [modeResponse, Pi.single_apply]
  · ext i
    fin_cases i <;> norm_num [modeResponse, Pi.single_apply]

end FiniteWitness

end DistinctionsDynamics.Resolution
