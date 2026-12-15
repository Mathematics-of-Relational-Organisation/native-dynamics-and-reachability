import DistinctionsDynamics.Resolution
import DistinctionsDynamics.Part6.StructuralBoundary

/-! # Process choices, finite histories, and observational invariants

A relation or state-dependent action menu is an argument, not a new physical
law. History length is a formal step count, not elapsed physical time. The
finite Boolean witness is abstract; no claim identifies it with A4.
-/

namespace DistinctionsDynamics.ProcessSelection

section Histories

variable {X Y : Type*}

/-- A state-dependent menu induces a relation without choosing one action. -/
def menuStep (Move : X → Type*) (advance : (x : X) → Move x → X) (x y : X) : Prop :=
  ∃ a : Move x, advance x a = y

/-- A finite legal history with its exact number of steps. -/
inductive History (r : X → X → Prop) : ℕ → X → X → Prop
  | nil (x : X) : History r 0 x x
  | snoc {n : ℕ} {x y z : X} : History r n x y → r y z → History r (n + 1) x z

theorem history_reachable {r : X → X → Prop} {n : ℕ} {x y : X}
    (h : History r n x y) : Relation.ReflTransGen r x y := by
  induction h with
  | nil => exact .refl
  | snoc _ hstep ih => exact ih.tail hstep

/-- Every reachable endpoint has an actual finite length witness. -/
theorem reachable_iff_history (r : X → X → Prop) (x y : X) :
    Relation.ReflTransGen r x y ↔ ∃ n, History r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .nil _⟩
    | tail _ hs ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.snoc hs⟩
  · rintro ⟨n, hn⟩
    exact history_reachable hn

/-- Concatenation preserves legality and adds formal lengths. -/
theorem history_append {r : X → X → Prop} {m n : ℕ} {x y z : X}
    (hxy : History r m x y) (hyz : History r n y z) : History r (m + n) x z := by
  induction hyz with
  | nil => simpa using hxy
  | snoc _ hs ih => simpa [Nat.add_assoc] using (ih hxy).snoc hs

/-- Reachability lies in every one-step-closed set containing its start. -/
theorem reachable_le_closed {r : X → X → Prop} {x : X} (S : Set X)
    (hx : x ∈ S) (hclosed : ∀ y ∈ S, ∀ z, r y z → z ∈ S)
    {y : X} (hy : Relation.ReflTransGen r x y) : y ∈ S := by
  induction hy with
  | refl => exact hx
  | tail _ hs ih => exact hclosed _ ih _ hs

theorem reading_of_history {r : X → X → Prop} (q : X → Y)
    (hq : ∀ x y, r x y → q y = q x) {n : ℕ} {x y : X}
    (h : History r n x y) : q y = q x := by
  induction h with
  | nil => rfl
  | snoc _ hs ih => exact (hq _ _ hs).trans ih

/-- No symmetry or reversibility of the relation is assumed. -/
theorem invariant_iff_reachable_constant (r : X → X → Prop) (q : X → Y) :
    (∀ x y, r x y → q y = q x) ↔
      ∀ x y, Relation.ReflTransGen r x y → q y = q x := by
  constructor
  · intro h x y hxy
    obtain ⟨n, hn⟩ := (reachable_iff_history r x y).mp hxy
    exact reading_of_history q h hn
  · intro h x y hxy
    exact h x y (.single hxy)

/-- Repetition of one available identity move gives every length at that state. -/
theorem idle_history {r : X → X → Prop} {x : X} (hx : r x x) (n : ℕ) :
    History r n x x := by
  induction n with
  | zero => exact .nil x
  | succ n ih => exact ih.snoc hx

/-- Choice independence at each formal depth forces stationarity on the
reachable set. Only an idle move at the initial state is needed. -/
theorem same_length_independence_iff_stationary (r : X → X → Prop)
    (q : X → Y) (x : X) (hidle : r x x) :
    (∀ n y z, History r n x y → History r n x z → q y = q z) ↔
      ∀ y, Relation.ReflTransGen r x y → q y = q x := by
  constructor
  · intro h y hy
    obtain ⟨n, hn⟩ := (reachable_iff_history r x y).mp hy
    exact h n y x hn (idle_history hidle n)
  · intro h n y z hy hz
    exact (h y (history_reachable hy)).trans (h z (history_reachable hz)).symm

/-- At any one positive depth, independence from every initial state is
already one-step invariance, provided idle moves are globally available. -/
theorem fixed_depth_independence_iff (r : X → X → Prop) (q : X → Y)
    (hidle : ∀ x, r x x) (n : ℕ) (hn : 0 < n) :
    (∀ x y z, History r n x y → History r n x z → q y = q z) ↔
      ∀ x y, r x y → q y = q x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  constructor
  · intro h x y hxy
    exact h x y x ((idle_history (hidle x) k).snoc hxy)
      (idle_history (hidle x) (k + 1))
  · intro h x y z hy hz
    exact (reading_of_history q h hy).trans (reading_of_history q h hz).symm

/-- A divergent continuation remains divergent after a shared legal past. -/
theorem common_past_divergence {r : X → X → Prop} {n : ℕ} {x y u v : X}
    (past : History r n x y) (hu : r y u) (hv : r y v) (q : X → Y)
    (hneq : q u ≠ q v) :
    History r (n + 1) x u ∧ History r (n + 1) x v ∧ q u ≠ q v :=
  ⟨past.snoc hu, past.snoc hv, hneq⟩

end Histories

section TotalPolicies

variable {X A Y : Type*}

/-- Override a default at one state to construct witnesses of nonuniqueness;
this does not posit an actual optimization or selection rule. -/
noncomputable def overridePolicy (base : X → A) (x : X) (a : A) : X → A := by
  classical
  exact fun z => if z = x then a else base z

theorem overridePolicy_legal (legal : X → A → Prop) (base : X → A)
    (hbase : ∀ z, legal z (base z)) (x : X) (a : A) (ha : legal x a) :
    (∀ z, legal z (overridePolicy base x a z)) ∧
      overridePolicy base x a x = a ∧
      ∀ z, z ≠ x → overridePolicy base x a z = base z := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hzx : z = x
    · subst z
      simpa [overridePolicy] using ha
    · simpa [overridePolicy, hzx] using hbase z
  · simp [overridePolicy]
  · intro z hz
    simp [overridePolicy, hz]

/-- Two legal local readings extend to two lawful total deterministic
policies that agree everywhere except the current state. -/
theorem distinct_legal_choices_extend (legal : X → A → Prop)
    (advance : X → A → X) (q : X → Y) (base : X → A)
    (hbase : ∀ z, legal z (base z)) (x : X) (a b : A)
    (ha : legal x a) (hb : legal x b)
    (hneq : q (advance x a) ≠ q (advance x b)) :
    ∃ p₁ p₂ : X → A,
      (∀ z, legal z (p₁ z)) ∧ (∀ z, legal z (p₂ z)) ∧
      (∀ z, z ≠ x → p₁ z = p₂ z) ∧
      q (advance x (p₁ x)) ≠ q (advance x (p₂ x)) := by
  obtain ⟨h₁, hx₁, ho₁⟩ := overridePolicy_legal legal base hbase x a ha
  obtain ⟨h₂, hx₂, ho₂⟩ := overridePolicy_legal legal base hbase x b hb
  refine ⟨overridePolicy base x a, overridePolicy base x b, h₁, h₂, ?_, ?_⟩
  · intro z hz
    exact (ho₁ z hz).trans (ho₂ z hz).symm
  · simpa only [hx₁, hx₂] using hneq

end TotalPolicies

section LinearReadings

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Displacements produced by a family of linear updates. -/
def displacementSpan (updates : I → V →ₗ[K] V) : Submodule K V :=
  Submodule.span K {z | ∃ i x, z = updates i x - x}

/-- Joint linear invariants annihilate exactly the displacement span,
including sums from different, possibly noncommuting, updates. -/
theorem displacementSpan_le_ker_iff (updates : I → V →ₗ[K] V) (q : V →ₗ[K] W) :
    displacementSpan updates ≤ LinearMap.ker q ↔
      ∀ i, q.comp (updates i) = q := by
  constructor
  · intro h i
    ext x
    have hz : updates i x - x ∈ displacementSpan updates :=
      Submodule.subset_span ⟨i, x, rfl⟩
    have he : q (updates i x - x) = 0 := h hz
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using he
  · intro h
    apply Submodule.span_le.mpr
    rintro z ⟨i, x, rfl⟩
    change q (updates i x - x) = 0
    have hx : q (updates i x) = q x := LinearMap.congr_fun (h i) x
    rw [map_sub, hx, sub_self]

/-- Complete displacement span forces the zero linear reading. No claim
that a specific physical family has this span is included. -/
theorem complete_displacements_force_zero (updates : I → V →ₗ[K] V)
    (hspan : displacementSpan updates = ⊤) (q : V →ₗ[K] W)
    (hq : ∀ i, q.comp (updates i) = q) : q = 0 := by
  have hk := (displacementSpan_le_ker_iff updates q).mpr hq
  rw [hspan] at hk
  ext x
  exact hk (Submodule.mem_top)

/-- The displacement criterion is equivalent to invariance under all legal
finite words, rather than merely a single selected update. -/
theorem linear_invariance_iff_histories (updates : I → V →ₗ[K] V) (q : V →ₗ[K] W) :
    displacementSpan updates ≤ LinearMap.ker q ↔
      ∀ n x y, History (fun u v => ∃ i, updates i u = v) n x y → q y = q x := by
  rw [displacementSpan_le_ker_iff]
  constructor
  · intro h n x y hxy
    apply reading_of_history q _ hxy
    rintro u v ⟨i, rfl⟩
    exact LinearMap.congr_fun (h i) u
  · intro h i
    ext x
    exact h 1 x (updates i x) ((History.nil x).snoc ⟨i, rfl⟩)

end LinearReadings

section NativeBridge

open DistinctionsCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The possibility relation of the frozen native `actState`: the family
and extent are existential witnesses, not a selected actual process. -/
def nativeStep (ρ σ : State ι) : Prop :=
  ∃ (N : StarSubalgebra ℂ (Mat ι)) (t : ℝ), actState N ρ t = σ

/-- The native zero-extent act is an actual identity on states. -/
theorem native_act_zero (N : StarSubalgebra ℂ (Mat ι)) (ρ : State ι) :
    actState N ρ 0 = ρ := by
  ext1
  rw [actState_M, actU_zero]
  simp

theorem nativeStep_idle (ρ : State ι) : nativeStep ρ ρ :=
  ⟨⊤, 0, native_act_zero ⊤ ρ⟩

/-- An actual instantiation on frozen DiR states: independence of all
same-length native histories is equivalent to stationary readings throughout
the native reachable set. This does not identify that set with a unitary orbit. -/
theorem native_same_length_iff_stationary {Y : Type*} (q : State ι → Y)
    (ρ : State ι) :
    (∀ n σ τ, History nativeStep n ρ σ → History nativeStep n ρ τ → q σ = q τ) ↔
      ∀ σ, Relation.ReflTransGen nativeStep ρ σ → q σ = q ρ :=
  same_length_independence_iff_stationary nativeStep q ρ (nativeStep_idle ρ)

/-- Each native update preserves the global reference cost, by its proved
unitary form. This is not a claim about an independently chosen local cost. -/
theorem nativeStep_cost [Nonempty ι] {ρ σ : State ι} (h : nativeStep ρ σ) :
    stageCost σ = stageCost ρ := by
  obtain ⟨N, t, rfl⟩ := h
  exact stageCost_conj_unitary ρ ⟨actU N ρ t, actU_mem_unitary N ρ t⟩

/-- Global cost invariance propagates through every finite state-dependent
native history even when families and extents change at every step. -/
theorem native_history_cost [Nonempty ι] {n : ℕ} {ρ σ : State ι}
    (h : History nativeStep n ρ σ) : stageCost σ = stageCost ρ :=
  reading_of_history stageCost (fun _ _ hs => nativeStep_cost hs) h

end NativeBridge

section FiniteWitness

/-- An abstract two-state relation allowing both delay and flip. Native
A4 matrix realization is a separate obligation. -/
def delayFlip (x y : Bool) : Prop := y = x ∨ y = !x

/-- Every positive depth admits same-start histories with different readings. -/
theorem delayFlip_divergence (n : ℕ) :
    History delayFlip (n + 1) false false ∧
      History delayFlip (n + 1) false true ∧ (false : Bool) ≠ true := by
  have hi : delayFlip false false := Or.inl rfl
  refine ⟨idle_history hi (n + 1), ?_, by decide⟩
  exact (idle_history hi n).snoc (Or.inr rfl)

/-- Invariant readings on the finite witness are constant everywhere. -/
theorem delayFlip_invariant_constant {Y : Type*} (q : Bool → Y)
    (hq : ∀ x y, delayFlip x y → q y = q x) : ∀ x, q x = q false := by
  intro x
  cases x with
  | false => rfl
  | true => exact hq false true (Or.inr rfl)

end FiniteWitness

end DistinctionsDynamics.ProcessSelection
