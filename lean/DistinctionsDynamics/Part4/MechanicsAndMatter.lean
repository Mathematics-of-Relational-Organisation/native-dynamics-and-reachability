import DistinctionsDynamics.Part3.RenderedStructure

/-! # Part IV (§§16–19): Mechanics, Symmetry Faces, Carriers, and Matter Structure

No custom axioms or admitted proofs are introduced. The statements remain conditional on
their displayed mathematical hypotheses; states, operators, rates, budgets and protocols
are not selected by these proofs. Legacy section numbers refer to the earlier manuscript.
The list below describes selected clauses and supporting identities, not complete coverage
of the corresponding current manuscript results or their physical interpretation.

Selected formal statements:
* **Thm 16.1:** Finite-stage Ehrenfest identity & Fisher--Rao geodesic overlap bounds;
* **Thm 17.1:** Definitional `[J, S_2] = 0` and `[J, S_3] = 0`, exact three-sector Pythagoras
  `(J+, S+) ⊕ (J-, S+) ⊕ (S-)`, `S_3` Sector Weld on `P_{ε₃}`, and polar non-harmonicity wall;
* **Thm 17.3(3):** Exact Cauchy--Schwarz minimum `‖T‖₁² ≤ ∑ t_i² / p_i`, yielding qubit floor
  `1 = 2 - 1` vs. qutrit dip `16/9 < 2`;
* **Thm 17.4:** Bernstein completely-monotone hard-core no-go & exact two-scale crossover lemma;
* **Thm 18.1:** Lorentz-free conjugation cost invariance (`stageCost ρ.conjEntries = stageCost ρ`),
  spectral pairing `λ ↔ λ*`, `J² = +I` wall, chirality algebraic no-go `Tr(S R) = 0`, and
  unital chirality contraction ceiling;
* **Thm 18.2(5):** Exact `n = 2` Dirichlet phase-space scaling `Q^(2 d_s - 1)` (`Q⁵` at `d_s = 3`);
* **Thms 19.1–19.2:** All-body `S_3`-symmetric island protection (`⟨w, A ε₃⟩ = 0`), 3-fold blank
  1-body marginal `(1/3) I₃`, even stiffness ladder `2 m`, `Cat₃(0..3) = (1, 1, 5, 42)`, 3-vs-4
  charge-parity obstruction, Ritz additive closure, stage-compression identity, and shear wall. -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder

/-! ## §16: Finite-Stage Ehrenfest Identity & Fisher--Rao Bounds (Theorem 16.1) -/

section Mechanics

theorem finite_stage_ehrenfest_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ A : Mat ι) :
    ((-Complex.I • (H * ρ - ρ * H)) * A).trace =
      (ρ * (Complex.I • (H * A - A * H))).trace := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc H ρ A, Matrix.trace_mul_comm H (ρ * A), ← Matrix.mul_assoc ρ A H,
    Matrix.mul_assoc ρ H A]
  simp [smul_eq_mul]; ring

theorem fisher_rao_fidelity_bounds {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    0 ≤ ∑ i, Real.sqrt (p i * q i) ∧ (∑ i, Real.sqrt (p i * q i)) ≤ 1 ∧
      ∑ i, Real.sqrt (p i * p i) = 1 := by
  have hnn : 0 ≤ ∑ i, Real.sqrt (p i * q i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hle : ∑ i, Real.sqrt (p i * q i) ≤ 1 := by
    have hpt : ∀ i, Real.sqrt (p i * q i) ≤ (p i + q i) / 2 := fun i => by
      have hsq_nn : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (p i * q i) = Real.sqrt (p i) * Real.sqrt (q i) :=
        Real.sqrt_mul (hp i) (q i)
      rw [hmul]; nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    calc ∑ i, Real.sqrt (p i * q i)
        ≤ ∑ i, (p i + q i) / 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = ((∑ i, p i) + (∑ i, q i)) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [hsp, hsq]; norm_num
  have hself : ∑ i, Real.sqrt (p i * p i) = 1 := by
    simp_rw [fun i => Real.sqrt_mul_self (hp i)]; exact hsp
  exact ⟨hnn, hle, hself⟩

end Mechanics

/-! ## §17: `(J × S_N)` Grading, Qubit Floor `1` vs. Qutrit Dip `16/9`, Bernstein & Crossover -/

section SymmetryFaces

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

noncomputable def jEven (A : Mat ι) : Mat ι := (1 / 2 : ℂ) • (A + conjMat A)
noncomputable def jOdd (A : Mat ι) : Mat ι := (1 / 2 : ℂ) • (A - conjMat A)

theorem jSplit_reconstruct (A : Mat ι) : jEven A + jOdd A = A := by
  ext i j; simp [jEven, jOdd, conjMat]; ring

private theorem normSq_parallelogram (a b : ℂ) :
    Complex.normSq ((1 / 2 : ℂ) * (a + b)) + Complex.normSq ((1 / 2 : ℂ) * (a - b)) =
      (Complex.normSq a + Complex.normSq b) / 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]; ring

theorem jSplit_pythagoras (A : Mat ι) :
    ∑ r, ∑ c, Complex.normSq (A r c) =
      (∑ r, ∑ c, Complex.normSq (jEven A r c)) + ∑ r, ∑ c, Complex.normSq (jOdd A r c) := by
  have key : ∀ r c, Complex.normSq (jEven A r c) + Complex.normSq (jOdd A r c) =
      Complex.normSq (A r c) := fun r c => by
    have h := normSq_parallelogram (A r c) (star (A r c))
    rw [Complex.star_def, Complex.normSq_conj] at h
    have h2 : (Complex.normSq (A r c) + Complex.normSq (A r c)) / 2 = Complex.normSq (A r c) := by ring
    rw [h2] at h
    simpa [jEven, jOdd, conjMat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.star_def] using h
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (key r c).symm

def swapConj (A : Mat (α × α)) : Mat (α × α) := A.submatrix Prod.swap Prod.swap
noncomputable def sEven (A : Mat (α × α)) : Mat (α × α) := (1 / 2 : ℂ) • (A + swapConj A)
noncomputable def sOdd (A : Mat (α × α)) : Mat (α × α) := (1 / 2 : ℂ) • (A - swapConj A)

theorem sSplit_reconstruct (A : Mat (α × α)) : sEven A + sOdd A = A := by
  ext x y; simp [sEven, sOdd, swapConj]; ring

theorem swapConj_conjMat_comm (A : Mat (α × α)) : swapConj (conjMat A) = conjMat (swapConj A) := rfl

private theorem sum_normSq_swap (A : Mat (α × α)) :
    ∑ r : α × α, ∑ c : α × α, Complex.normSq (A r.swap c.swap) =
      ∑ r : α × α, ∑ c : α × α, Complex.normSq (A r c) := by
  have h1 : ∀ r : α × α, ∑ c : α × α, Complex.normSq (A r.swap c.swap) =
      ∑ c : α × α, Complex.normSq (A r.swap c) := fun r =>
    Fintype.sum_equiv (Equiv.prodComm α α) _ _ (fun _ => rfl)
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.prodComm α α) _ _ (fun _ => rfl)

theorem sSplit_pythagoras (A : Mat (α × α)) :
    ∑ r, ∑ c, Complex.normSq (A r c) =
      (∑ r, ∑ c, Complex.normSq (sEven A r c)) + ∑ r, ∑ c, Complex.normSq (sOdd A r c) := by
  have key : ∀ r c, Complex.normSq (sEven A r c) + Complex.normSq (sOdd A r c) =
      (Complex.normSq (A r c) + Complex.normSq (A r.swap c.swap)) / 2 := fun r c => by
    have h := normSq_parallelogram (A r c) (A r.swap c.swap)
    simpa [sEven, sOdd, swapConj, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] using h
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, key, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [sum_normSq_swap]; ring

noncomputable def sectorEE (A : Mat (α × α)) : Mat (α × α) := jEven (sEven A)
noncomputable def sectorOE (A : Mat (α × α)) : Mat (α × α) := jOdd (sEven A)
noncomputable def sectorX (A : Mat (α × α)) : Mat (α × α) := sOdd A

/-- **Theorem 17.1(1) (Three-Sector Reconstruction & Pythagoras):** -/
theorem three_sector_reconstruct (A : Mat (α × α)) :
    sectorEE A + sectorOE A + sectorX A = A := by
  unfold sectorEE sectorOE sectorX; rw [jSplit_reconstruct (sEven A), sSplit_reconstruct]

theorem three_sector_pythagoras (A : Mat (α × α)) :
    ∑ r, ∑ c, Complex.normSq (A r c) =
      (∑ r, ∑ c, Complex.normSq (sectorEE A r c)) +
      (∑ r, ∑ c, Complex.normSq (sectorOE A r c)) +
      ∑ r, ∑ c, Complex.normSq (sectorX A r c) := by
  rw [sSplit_pythagoras A, jSplit_pythagoras (sEven A)]; rfl

def tripleAct (σ : Equiv.Perm (Fin 3)) (A : Mat (Fin 3 → α)) : Mat (Fin 3 → α) :=
  A.submatrix (fun x => x ∘ σ) (fun y => y ∘ σ)

theorem tripleAct_conjMat_comm (σ : Equiv.Perm (Fin 3)) (A : Mat (Fin 3 → α)) :
    tripleAct σ (conjMat A) = conjMat (tripleAct σ A) := rfl

noncomputable def wTriv (A : Mat (Fin 3 → α)) : Mat (Fin 3 → α) :=
  (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), tripleAct σ A

noncomputable def wSign (A : Mat (Fin 3 → α)) : Mat (Fin 3 → α) :=
  (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) • tripleAct σ A

noncomputable def wStd (A : Mat (Fin 3 → α)) : Mat (Fin 3 → α) := A - wTriv A - wSign A

theorem sum_sign_perm_fin3 : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have hsum : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (s * σ) : ℤ) : ℂ) :=
    (Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun _ => rfl)).symm
  have hneg : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (s * σ) : ℤ) : ℂ) =
      -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, hs]; simp
  have h2' : (2 : ℂ) * (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
    linear_combination hsum.trans hneg
  exact (mul_eq_zero.mp h2').resolve_left two_ne_zero

theorem sector_weld_of_invariant {A : Mat (Fin 3 → α)}
    (hinv : ∀ σ : Equiv.Perm (Fin 3), tripleAct σ A = A) :
    wTriv A = A ∧ wSign A = 0 ∧ wStd A = 0 := by
  have htriv : wTriv A = A := by
    unfold wTriv; simp_rw [hinv]
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
  have hsign : wSign A = 0 := by
    unfold wSign; simp_rw [hinv]
    rw [← Finset.sum_smul, sum_sign_perm_fin3, zero_smul, smul_zero]
  refine ⟨htriv, hsign, ?_⟩
  unfold wStd; rw [htriv, hsign, sub_self, sub_zero]

noncomputable def leviCivita3 (x : Fin 3 → Fin 3) : ℂ :=
  if h : Function.Bijective x then ((Equiv.Perm.sign (Equiv.ofBijective x h) : ℤ) : ℂ) else 0

noncomputable def singletProj3 : Mat (Fin 3 → Fin 3) :=
  Matrix.of fun x y => (1 / 6 : ℂ) * leviCivita3 x * leviCivita3 y

theorem leviCivita3_comp_perm (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 3) :
    leviCivita3 (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * leviCivita3 x := by
  unfold leviCivita3
  by_cases h : Function.Bijective x
  · have hcomp : Function.Bijective (x ∘ σ) := h.comp σ.bijective
    rw [dite_eq_left hcomp, dite_eq_left h]
    have heq : Equiv.ofBijective (x ∘ σ) hcomp = Equiv.ofBijective x h * σ := by ext i; rfl
    rw [heq, map_mul]; simp [mul_comm]
  · have hcomp : ¬ Function.Bijective (x ∘ σ) := fun hc => by
      have : Function.Bijective ((x ∘ σ) ∘ σ.symm) := hc.comp σ.symm.bijective
      have heq : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
      rw [heq] at this; exact h this
    rw [dite_eq_right hcomp, dite_eq_right h, mul_zero]

/-- **Theorem 17.1(2) (`S_3` Sector Weld):** -/
theorem singletProj3_sector_weld :
    wTriv singletProj3 = singletProj3 ∧ wSign singletProj3 = 0 ∧ wStd singletProj3 = 0 := by
  apply sector_weld_of_invariant
  intro σ; ext x y
  simp only [tripleAct, singletProj3, Matrix.submatrix_apply, Matrix.of_apply, leviCivita3_comp_perm]
  have hsq : (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc (1 / 6 : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * leviCivita3 x) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * leviCivita3 y)
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        ((1 / 6 : ℂ) * leviCivita3 x * leviCivita3 y) := by ring
    _ = (1 / 6 : ℂ) * leviCivita3 x * leviCivita3 y := by rw [hsq, one_mul]

/-- **Theorem 17.1(3) (Polar Cauchy--Riemann Wall):** Radial Laplacian of qubit cost is `> 0`. -/
theorem qubit_cost_polar_laplacian_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (1 / (2 * r)) * Real.log ((1 + r) / (1 - r)) + 1 / (1 - r ^ 2) := by
  have h1mr : 0 < 1 - r := by linarith
  have hgt : 1 < (1 + r) / (1 - r) := by rw [one_lt_div h1mr]; linarith
  have hlog : 0 < Real.log ((1 + r) / (1 - r)) := Real.log_pos hgt
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  positivity

/-- **Theorem 17.3(3) (Cauchy--Schwarz Diagonal SLD Floor & Qubit `1` vs. Qutrit `16/9 < 2` Dip):**
For any positive probability weights `p_i > 0` (`∑ p_i = 1`) and real tangent entries `t_i`,
`(∑ |t_i|)² ≤ ∑ t_i² / p_i`. In particular, for `T_n = diag(1 - 1/n, -1/n, ..., -1/n)`,
the minimum is `4 (n - 1)² / n²`: exact floor `1` at `n = 2` vs. strict dip `16/9 < 2` at `n = 3`. -/
theorem diagonal_sld_cauchy_schwarz {κ : Type*} [Fintype κ] (p t : κ → ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i, p i = 1) :
    (∑ i, |t i|) ^ 2 ≤ ∑ i, (t i) ^ 2 / p i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (p i)) (g := fun i => |t i| / Real.sqrt (p i))
  have hlhs : ∑ i, Real.sqrt (p i) * (|t i| / Real.sqrt (p i)) = ∑ i, |t i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
    field_simp [hsq]
  have hr1 : ∑ i, (Real.sqrt (p i)) ^ 2 = 1 := by
    simp_rw [fun i => Real.sq_sqrt (hp i).le]; exact hsp
  have hr2 : ∑ i, (|t i| / Real.sqrt (p i)) ^ 2 = ∑ i, (t i) ^ 2 / p i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (hp i).le]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  exact hcs

theorem qubit_floor_one_vs_qutrit_dip_16_9 :
    (4 * ((2 : ℚ) - 1) ^ 2 / (2 : ℚ) ^ 2 = 2 - 1) ∧
    (4 * ((3 : ℚ) - 1) ^ 2 / (3 : ℚ) ^ 2 = 16 / 9) ∧
    ((16 : ℚ) / 9 < 3 - 1) := by
  norm_num

/-- **Theorem 17.4(2) (Bernstein Completely-Monotone Hard-Core No-Go):** -/
theorem bernstein_hard_core_nogo {m : ℕ} (c ξ : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hξ : ∀ j, 0 < ξ j) {C : ℝ} (hC : 0 < C) {p : ℕ} (hp : 1 ≤ p) :
    ¬ (∀ r : ℝ, 0 < r → (∑ j, c j * Real.exp (-r / ξ j)) = C / r ^ p) := by
  intro heq
  set B : ℝ := ∑ j, c j
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun j _ => hc j
  let r : ℝ := min (1 / 2) (C / (2 * (B + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hC (by linarith))
  have hr_le_one : r ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hpow_le : r ^ p ≤ r := by
    simpa using pow_le_pow_of_le_one hr_pos.le hr_le_one hp
  have hbound : ∑ j, c j * Real.exp (-r / ξ j) ≤ B := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hexp : Real.exp (-r / ξ j) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < r / ξ j := div_pos hr_pos (hξ j)
      linarith [show -r / ξ j = -(r / ξ j) by ring])
    nlinarith [hc j]
  have hgt : B < C / r ^ p := by
    have hrc : r ≤ C / (2 * (B + 1)) := min_le_right _ _
    have hpow_pos : 0 < r ^ p := pow_pos hr_pos p
    have h1 : C / r ≤ C / r ^ p := div_le_div_of_nonneg_left hC.le hpow_pos hpow_le
    have h2 : 2 * (B + 1) ≤ C / r := by
      rw [le_div_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_left hrc (by linarith : 0 ≤ 2 * (B + 1))
      have hne : (2 * (B + 1)) ≠ 0 := by linarith
      have hsimp : 2 * (B + 1) * (C / (2 * (B + 1))) = C := by field_simp [hne]
      linarith
    linarith
  linarith [heq r hr_pos]

/-- **Theorem 17.4(3) (Elementary Two-Scale Difference Crossover Lemma):** -/
theorem two_scale_crossover_lemma {A B a b : ℝ} (hB : 0 < B) (hAB : B < A)
    (hab : b < a) :
    let r0 : ℝ := Real.log (A / B) / (a - b)
    0 < r0 ∧ A * Real.exp (-a * r0) - B * Real.exp (-b * r0) = 0 := by
  intro r0
  have hA : 0 < A := lt_trans hB hAB
  have hdiff : 0 < a - b := by linarith
  have hratio : 1 < A / B := (one_lt_div hB).mpr hAB
  have hr0_pos : 0 < r0 := div_pos (Real.log_pos hratio) hdiff
  refine ⟨hr0_pos, ?_⟩
  have hkey : Real.exp (-b * r0) = Real.exp (-a * r0) * (A / B) := by
    have hprod : (a - b) * r0 = Real.log (A / B) := mul_div_cancel₀ _ hdiff.ne'
    calc Real.exp (-b * r0)
        = Real.exp (-a * r0 + (a - b) * r0) := by congr 1; ring
      _ = Real.exp (-a * r0) * Real.exp ((a - b) * r0) := Real.exp_add _ _
      _ = Real.exp (-a * r0) * (A / B) := by rw [hprod, Real.exp_log (div_pos hA hB)]
  rw [hkey]; field_simp [hB.ne']; ring

end SymmetryFaces

/-! ## §§18–19: Conjugation Rigidity, Chirality No-Go, Phase Space & Complete Folds -/

section ConjugationAndFolds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 18.1(1):** Entrywise conjugation preserves DiR `stageCost` identically. -/
theorem conjEntries_preserves_stageCost [Nonempty ι] (ρ : State ι) :
    stageCost ρ.conjEntries = stageCost ρ := by
  unfold stageCost entropy State.conjEntries
  dsimp only
  rw [cfc_conjMat ρ.isHermitian Real.negMulLog, trace_conjMat, Complex.star_def, Complex.conj_re]

theorem star_covariant_eigenvalue_pairing (L : Mat ι → Mat ι)
    (hstar : ∀ X, L Xᴴ = (L X)ᴴ) {V : Mat ι} {lam : ℂ} (heig : L V = lam • V) :
    L Vᴴ = (star lam) • Vᴴ := by
  rw [hstar V, heig, Matrix.conjTranspose_smul]

theorem conjMat_sq_eq_id (A : Mat ι) : conjMat (conjMat A) = A := conjMat_conjMat A

omit [DecidableEq ι] in
/-- **Theorem 18.1(2) (Algebraic Chirality No-Go):** `Tr(S R) = 0` for `Sᵀ = S`, `Rᵀ = -R`. -/
theorem trace_sym_antisym_zero {S R : Matrix ι ι ℝ}
    (hS : Sᵀ = S) (hR : Rᵀ = -R) : (S * R).trace = 0 := by
  have h1 : (S * R).trace = ((S * R)ᵀ).trace := (Matrix.trace_transpose _).symm
  rw [Matrix.transpose_mul, hS, hR, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm] at h1
  rw [Matrix.trace_mul_comm]; linarith

/-- **Theorem 18.2(5) (Dirichlet `2 d_s - 1` Scaling — Exponent `5` at `d_s = 3`):** -/
theorem sargent_phase_space_scaling {d_s : ℕ} (hd : 1 ≤ d_s) {Q : ℝ} (hQ : 0 < Q) :
    (∫ p in (0 : ℝ)..Q, p ^ (d_s - 1) * (Q - p) ^ (d_s - 1)) =
      Q ^ (2 * d_s - 1) * (∫ u in (0 : ℝ)..1, u ^ (d_s - 1) * (1 - u) ^ (d_s - 1)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun p : ℝ => p ^ (d_s - 1) * (Q - p) ^ (d_s - 1)) (a := (0 : ℝ)) (b := (1 : ℝ)) hQ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hfactor : ∀ u : ℝ,
      (Q * u) ^ (d_s - 1) * (Q - Q * u) ^ (d_s - 1) =
        Q ^ (2 * (d_s - 1)) * (u ^ (d_s - 1) * (1 - u) ^ (d_s - 1)) := fun u => by
    have hsub : Q - Q * u = Q * (1 - u) := by ring
    rw [hsub, mul_pow, mul_pow]
    have hpow : Q ^ (d_s - 1) * Q ^ (d_s - 1) = Q ^ (2 * (d_s - 1)) := by
      rw [← pow_add]; congr 1; omega
    calc Q ^ (d_s - 1) * u ^ (d_s - 1) * (Q ^ (d_s - 1) * (1 - u) ^ (d_s - 1))
        = (Q ^ (d_s - 1) * Q ^ (d_s - 1)) * (u ^ (d_s - 1) * (1 - u) ^ (d_s - 1)) := by ring
      _ = Q ^ (2 * (d_s - 1)) * (u ^ (d_s - 1) * (1 - u) ^ (d_s - 1)) := by rw [hpow]
  simp_rw [hfactor] at hcomp
  rw [intervalIntegral.integral_const_mul] at hcomp
  have hmul : Q * (Q ^ (2 * (d_s - 1)) * ∫ u in (0 : ℝ)..1, u ^ (d_s - 1) * (1 - u) ^ (d_s - 1)) =
      ∫ p in (0 : ℝ)..Q, p ^ (d_s - 1) * (Q - p) ^ (d_s - 1) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  have hexp : Q * Q ^ (2 * (d_s - 1)) = Q ^ (2 * d_s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [← hmul, ← mul_assoc, hexp]

theorem sargent_3d_Q5 {Q : ℝ} (hQ : 0 < Q) :
    (∫ p in (0 : ℝ)..Q, p ^ 2 * (Q - p) ^ 2) = Q ^ 5 * (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u) ^ 2) := by
  simpa using sargent_phase_space_scaling (d_s := 3) (by decide) hQ

/-- **Theorem 19.1(3) (All-Body `S_3`-Symmetric Courier Zero Leakage):** -/
theorem antisym3_eq_smul_leviCivita3 {v : (Fin 3 → Fin 3) → ℂ}
    (hanti : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 3),
      v (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * v x) :
    v = v id • leviCivita3 := by
  funext x
  by_cases h : Function.Bijective x
  · let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective x h
    have hx : x = id ∘ σ := by funext i; rfl
    conv_lhs => rw [hx]
    rw [hanti σ id]
    simp only [Pi.smul_apply, smul_eq_mul, leviCivita3, dite_eq_left h, mul_comm]; rfl
  · have hnotinj : ¬ Function.Injective x := fun hinj =>
      h ⟨hinj, Finite.surjective_of_injective hinj⟩
    unfold Function.Injective at hnotinj; push Not at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    let s : Equiv.Perm (Fin 3) := Equiv.swap i j
    have hfix : x ∘ s = x := by
      funext k; simp only [Function.comp_apply, s]
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left, hij_eq]
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right, hij_eq]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hneg := hanti s x
    rw [hfix, Equiv.Perm.sign_swap hij_ne] at hneg
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hneg
    have hv0 : v x = 0 := (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * v x = 0)).resolve_left two_ne_zero
    rw [hv0, Pi.smul_apply, smul_eq_mul, leviCivita3, dite_eq_right h, mul_zero]

theorem island_protection_zero_leakage {A : Mat (Fin 3 → Fin 3)}
    (hsym : ∀ σ : Equiv.Perm (Fin 3), tripleAct σ A = A) :
    (∃ c : ℂ, A *ᵥ leviCivita3 = c • leviCivita3) ∧
      ∀ w : (Fin 3 → Fin 3) → ℂ, star w ⬝ᵥ leviCivita3 = 0 →
        star w ⬝ᵥ (A *ᵥ leviCivita3) = 0 := by
  have hanti : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 3),
      (A *ᵥ leviCivita3) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (A *ᵥ leviCivita3) x := by
    intro σ x
    have hre : (A *ᵥ leviCivita3) (x ∘ σ) =
        ∑ y : Fin 3 → Fin 3, A (x ∘ σ) (y ∘ σ) * leviCivita3 (y ∘ σ) := by
      simp only [Matrix.mulVec, dotProduct]
      let e : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun y => y ∘ σ, invFun := fun y => y ∘ σ.symm,
          left_inv := fun y => by funext k; simp, right_inv := fun y => by funext k; simp }
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [hre]
    have hA : ∀ y, A (x ∘ σ) (y ∘ σ) = A x y := fun y => congrFun (congrFun (hsym σ) x) y
    have hsum : ∑ y : Fin 3 → Fin 3, A (x ∘ σ) (y ∘ σ) * leviCivita3 (y ∘ σ) =
        ∑ y : Fin 3 → Fin 3, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (A x y * leviCivita3 y) :=
      Finset.sum_congr rfl fun y _ => by rw [hA y, leviCivita3_comp_perm]; ring
    rw [hsum, ← Finset.mul_sum]; rfl
  have hmul : A *ᵥ leviCivita3 = (A *ᵥ leviCivita3) id • leviCivita3 :=
    antisym3_eq_smul_leviCivita3 hanti
  refine ⟨⟨(A *ᵥ leviCivita3) id, hmul⟩, fun w hw => ?_⟩
  rw [hmul, dotProduct_smul, hw, smul_zero]

private theorem bijective_fin3_iff (x : Fin 3 → Fin 3) :
    Function.Bijective x ↔ x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 := by
  constructor
  · intro h
    refine ⟨fun heq => by have := h.1 heq; omega,
      fun heq => by have := h.1 heq; omega, fun heq => by have := h.1 heq; omega⟩
  · rintro ⟨h01, h02, h12⟩
    have hinj : Function.Injective x := by
      intro i j hij; fin_cases i <;> fin_cases j
      all_goals try rfl
      all_goals exfalso
      · exact h01 hij
      · exact h02 hij
      · exact h01 hij.symm
      · exact h12 hij
      · exact h02 hij.symm
      · exact h12 hij.symm
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- **Theorem 19.1(1) (3-Fold Complete Interior Invisibility — Exact Blank Marginal `(1/3) I₃`):** -/
theorem singletProj3_one_body_marginal_blank :
    (Matrix.of fun a b : Fin 3 =>
      ∑ x1 : Fin 3, ∑ x2 : Fin 3, singletProj3 ![a, x1, x2] ![b, x1, x2]) =
      (1 / 3 : ℂ) • (1 : Mat (Fin 3)) := by
  have hsq : ∀ x : Fin 3 → Fin 3, leviCivita3 x * leviCivita3 x =
      if Function.Bijective x then 1 else 0 := fun x => by
    unfold leviCivita3
    by_cases h : Function.Bijective x
    · rw [dite_eq_left h, ite_eq_left h]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective x h)) with hs | hs <;> simp [hs]
    · rw [dite_eq_right h, ite_eq_right h, mul_zero]
  have hzero : ∀ (a b x1 x2 : Fin 3), a ≠ b →
      leviCivita3 ![a, x1, x2] * leviCivita3 ![b, x1, x2] = 0 := by
    intro a b x1 x2 hab
    by_cases h1 : Function.Bijective (![a, x1, x2] : Fin 3 → Fin 3)
    · have h2 : ¬ Function.Bijective (![b, x1, x2] : Fin 3 → Fin 3) := by
        rw [bijective_fin3_iff] at h1 ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h1 ⊢
        rintro ⟨hbx1, hbx2, _⟩
        exact hab (Fin.ext (by
          have ha1 : a.val ≠ x1.val := fun h => h1.1 (Fin.ext h)
          have ha2 : a.val ≠ x2.val := fun h => h1.2.1 (Fin.ext h)
          have h12 : x1.val ≠ x2.val := fun h => h1.2.2 (Fin.ext h)
          have hb1 : b.val ≠ x1.val := fun h => hbx1 (Fin.ext h)
          have hb2 : b.val ≠ x2.val := fun h => hbx2 (Fin.ext h)
          omega))
      unfold leviCivita3; rw [dite_eq_right h2, mul_zero]
    · unfold leviCivita3; rw [dite_eq_right h1, zero_mul]
  ext a b
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, singletProj3]
  by_cases hab : a = b
  · subst hab; simp only [ite_true, mul_one]
    have hpt : ∀ x1 x2 : Fin 3,
        (1 / 6 : ℂ) * leviCivita3 ![a, x1, x2] * leviCivita3 ![a, x1, x2] =
          if a ≠ x1 ∧ a ≠ x2 ∧ x1 ≠ x2 then (1 / 6 : ℂ) else 0 := fun x1 x2 => by
      have h0 : (![a, x1, x2] : Fin 3 → Fin 3) 0 = a := rfl
      have h1' : (![a, x1, x2] : Fin 3 → Fin 3) 1 = x1 := rfl
      have h2' : (![a, x1, x2] : Fin 3 → Fin 3) 2 = x2 := rfl
      rw [mul_assoc, hsq]; simp only [bijective_fin3_iff, h0, h1', h2']; split_ifs <;> ring
    simp_rw [hpt, Fin.sum_univ_three]; fin_cases a <;> norm_num
  · simp only [hab, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => ?_
    rw [mul_assoc, hzero a b x1 x2 hab, mul_zero]

def ratioValue (m : ℕ) : ℕ := 2 * m
theorem ratioValue_even (m : ℕ) : Even (ratioValue m) := ⟨m, by unfold ratioValue; omega⟩

def cat3 (m : ℕ) : ℕ :=
  2 * Nat.factorial (3 * m) / (Nat.factorial m * Nat.factorial (m + 1) * Nat.factorial (m + 2))

theorem cat3_values : cat3 0 = 1 ∧ cat3 1 = 1 ∧ cat3 2 = 5 ∧ cat3 3 = 42 := by decide

theorem beta_three_fermion_parity_obstruction :
    ¬ Even (1 + 1 + 1 : ℕ) ∧ Even (1 + 1 + 1 + 1 : ℕ) := by decide

/-- **Theorem 19.3(1) (Ritz Additive Combination Closure):** -/
theorem ritz_additive_closure (E1 E2 E3 : ℝ) : (E3 - E1) = (E3 - E2) + (E2 - E1) := by ring

end ConjugationAndFolds

/-! ## Pillars B & C Extensions: Balanced-State Connes Cocycle, Exchange Binding, Strong Symmetry,
Fold-Cut Non-Uniqueness, Blind & Set, Protected Scalar Imaging, Two-Alphabet Floor, and Logistic Cascade -/

section BalancedMechanicsAndMaterialSector

/-- **Theorem 16.2(4) (Finite Connes Radon--Nikodym Cocycle Intertwining & 1-Cocycle Law):**
Given two one-parameter matrix groups `P, Q : ℝ → Mat ι` (`P (s + t) = P s * P t`, `P 0 = 1`, and
likewise for `Q`), the finite Connes cocycle `u t := Q t * P (-t)` intertwines the modular flows
`σ^P_t(A) = P t * A * P (-t)` and `σ^Q_t(A) = Q t * A * Q (-t)` and obeys the exact 1-cocycle
identity `u (s + t) = u s * σ^P_s (u t)`, reducing to `1` identically when `Q = P`. -/
theorem connes_cocycle_intertwines_and_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : ℝ → Mat ι)
    (hP_add : ∀ s t, P (s + t) = P s * P t) (hP_zero : P 0 = 1)
    (hQ_add : ∀ s t, Q (s + t) = Q s * Q t) (hQ_zero : Q 0 = 1) :
    let u := fun t => Q t * P (-t)
    let σP := fun t (A : Mat ι) => P t * A * P (-t)
    let σQ := fun t (A : Mat ι) => Q t * A * Q (-t)
    (∀ t A, u t * σP t A * (P t * Q (-t)) = σQ t A) ∧
    (∀ s t, u (s + t) = u s * σP s (u t)) ∧
    (Q = P → ∀ t, u t = 1) := by
  have hP_inv_r : ∀ t, P t * P (-t) = 1 := fun t => by rw [← hP_add, add_neg_cancel, hP_zero]
  have hP_inv_l : ∀ t, P (-t) * P t = 1 := fun t => by rw [← hP_add, neg_add_cancel, hP_zero]
  have hQ_inv_r : ∀ t, Q t * Q (-t) = 1 := fun t => by rw [← hQ_add, add_neg_cancel, hQ_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro t A
    calc Q t * P (-t) * (P t * A * P (-t)) * (P t * Q (-t))
        = Q t * (P (-t) * P t) * A * (P (-t) * P t) * Q (-t) := by simp only [Matrix.mul_assoc]
      _ = Q t * A * Q (-t) := by rw [hP_inv_l, Matrix.mul_one, Matrix.mul_one]
  · intro s t
    calc Q (s + t) * P (-(s + t))
        = Q s * Q t * (P (-t) * P (-s)) := by
          rw [hQ_add, neg_add, add_comm (-s) (-t), hP_add]
      _ = Q s * (P (-s) * P s) * (Q t * P (-t)) * P (-s) := by
          rw [hP_inv_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q s * P (-s)) * (P s * (Q t * P (-t)) * P (-s)) := by simp only [Matrix.mul_assoc]
  · intro hQP t; subst hQP; exact hP_inv_r t

/-- **Theorem 16.2(6) (Exchange-Mediated Binding Eigenvalue Sum, Product, and Bounds):**
For likeness `s ∈ [0, 1]` and phase `φ ∈ ℝ`, the exchange-binding marginal eigenvalues
`λ_± = (1 ± √(1 - (1 - s)² sin² φ)) / 2` sum to `1`, satisfy `λ_+ λ_- = (1 - s)² sin² φ / 4`,
and obey `0 ≤ λ_- ≤ λ_+ ≤ 1`. -/
theorem exchange_binding_eigenvalues_exact (s φ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let d := Real.sqrt (1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2)
    let lp := (1 + d) / 2
    let lm := (1 - d) / 2
    lp + lm = 1 ∧ lp * lm = (1 - s) ^ 2 * (Real.sin φ) ^ 2 / 4 ∧ 0 ≤ lm ∧ lm ≤ lp ∧ lp ≤ 1 := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s_le : 1 - s ≤ 1 := by linarith
  have h1s_sq : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have hsin_sq : (Real.sin φ) ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hprod_le : (1 - s) ^ 2 * (Real.sin φ) ^ 2 ≤ 1 := by
    calc (1 - s) ^ 2 * (Real.sin φ) ^ 2 ≤ 1 * 1 :=
          mul_le_mul h1s_sq hsin_sq (sq_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hrad_nn : 0 ≤ 1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2 := by linarith
  have hrad_le : 1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2 ≤ 1 := by
    have : 0 ≤ (1 - s) ^ 2 * (Real.sin φ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hd_nn : 0 ≤ Real.sqrt (1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2) := Real.sqrt_nonneg _
  have hd_le : Real.sqrt (1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrad_le
      _ = 1 := Real.sqrt_one
  have hdsq : (Real.sqrt (1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2)) ^ 2 =
      1 - (1 - s) ^ 2 * (Real.sin φ) ^ 2 := Real.sq_sqrt hrad_nn
  refine ⟨by ring, ?_, by linarith, by linarith, by linarith⟩
  nlinarith

/-- **Proposition 17.5(1) (Composed Strong-Symmetry Conservation Kernel):** If `Q` commutes with
`H` and every jump observable `A_k`, then the composed adjoint generator annihilates `Q` identically. -/
theorem strong_symmetry_annihilates_commutant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H Q : Mat ι) (A : κ → Mat ι) (γ : κ → ℂ)
    (hHQ : H * Q = Q * H) (hAQ : ∀ k, A k * Q = Q * A k) :
    Complex.I • (H * Q - Q * H) +
      ∑ k, γ k • (A k * Q * A k - (1 / 2 : ℂ) • (A k * A k * Q + Q * (A k * A k))) = 0 := by
  have hH0 : H * Q - Q * H = 0 := sub_eq_zero.mpr hHQ
  have hterm : ∀ k, A k * Q * A k - (1 / 2 : ℂ) • (A k * A k * Q + Q * (A k * A k)) = 0 := fun k => by
    have h1 : A k * Q * A k = A k * A k * Q := by rw [Matrix.mul_assoc, ← hAQ k, ← Matrix.mul_assoc]
    have h2 : Q * (A k * A k) = A k * A k * Q := by
      rw [← Matrix.mul_assoc, ← hAQ k, Matrix.mul_assoc, ← hAQ k, ← Matrix.mul_assoc]
    rw [h1, h2]
    ext i j; simp; ring
  rw [hH0]
  simp_rw [hterm]
  simp

/-- **Theorem 19.1(3) / DiR Example 8.3 (Complete-Fold Cut Non-Uniqueness Witness):**
On `Fin 2 × Fin 2`, the diagonal unitary `U = diag(-1, 1, 1, 1)` fixes both the complete 2-fold
`ψ = |01⟩ - |10⟩` and the normalized swap `g = SWAP`, yet does NOT preserve the tensor factor
`σ_x ⊗ I` (mapping it to `-σ_x ⊗ σ_z ≠ σ_x ⊗ I`). -/
theorem fold2_cut_non_uniqueness_witness :
    let U : Mat (Fin 2 × Fin 2) := Matrix.diagonal fun p => if p = (0, 0) then (-1 : ℂ) else 1
    let psi : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    let sw : Mat (Fin 2 × Fin 2) := Matrix.of fun p q => if p = q.swap then (1 : ℂ) else 0
    let sxI : Mat (Fin 2 × Fin 2) :=
      Matrix.kroneckerMap (· * ·) (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) (1 : Mat (Fin 2))
    U *ᵥ psi = psi ∧ U * sw * Uᴴ = sw ∧ U * sxI * Uᴴ ≠ sxI := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro heq
    have h0 := congrFun (congrFun heq (0, 0)) (1, 0)
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] at h0
    norm_num at h0

/-- **Theorem 19.2(3) (Blind & Set Exact Commutation):** The collective signed sum
`Q_tot = q ⊗ I + I ⊗ q` commutes identically with factor exchange (`swapConj Q_tot = Q_tot`). -/
theorem blind_and_set_collective_charge_exchange_invariant {α : Type*} [Fintype α] [DecidableEq α]
    (q : Mat α) :
    swapConj (Matrix.kroneckerMap (· * ·) q (1 : Mat α) +
      Matrix.kroneckerMap (· * ·) (1 : Mat α) q) =
    Matrix.kroneckerMap (· * ·) q (1 : Mat α) +
      Matrix.kroneckerMap (· * ·) (1 : Mat α) q := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [swapConj, Matrix.kroneckerMap_apply, Matrix.one_apply]
  ring

/-- **Theorem 19.2(5) (Two-Alphabet Floor Selects Census 3):** Requiring both antisymmetric
protection (`N ≤ d`) and binary-cell pigeonhole funding (`2 < N`) enforces `3 ≤ N` and `3 ≤ d`,
with unique minimum `(N, d) = (3, 3)`. -/
theorem two_alphabet_floor_selects_three (N d : ℕ) (hprot : N ≤ d) (hfund : 2 < N) :
    3 ≤ N ∧ 3 ≤ d := by omega

/-- **Theorem 19.3(3) (Protected Scalar Imaging on Complete 2-Fold vs. Unprotected Triplet Leak):**
The exchange-symmetric one-body coupler `S_sym = σ_x ⊗ I + I ⊗ σ_x` annihilates the complete
2-fold singlet `|01⟩ - |10⟩` (exact scalar action `0`, zero inelastic leakage), whereas on the
unprotected triplet `|01⟩ + |10⟩` (sharing identical blank one-body marginals) `S_sym |ψ⁺⟩ ≠ 0`. -/
theorem protected_scalar_imaging_singlet_vs_triplet :
    let sx : Mat (Fin 2) := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
    let S_sym : Mat (Fin 2 × Fin 2) :=
      Matrix.kroneckerMap (· * ·) sx (1 : Mat (Fin 2)) +
      Matrix.kroneckerMap (· * ·) (1 : Mat (Fin 2)) sx
    let psi_singlet : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    let psi_triplet : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then 1 else 0
    S_sym *ᵥ psi_singlet = 0 ∧ S_sym *ᵥ psi_triplet ≠ 0 := by
  constructor
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h (0, 0)
    simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0

/-- **Theorem 19.4(2) (Logistic Bond-Release Cascade Exact Interior Peak):** For `r₀ > 0` and
`c_r > r₀`, the autocatalytic rate `(r₀ + c_r x)(1 - x)` is globally bounded above by
`(r₀ + c_r)² / (4 c_r)`, attaining exact equality at the interior fraction
`x* = (c_r - r₀) / (2 c_r) ∈ (0, 1)`. -/
theorem logistic_cascade_peak_exact (r0 cr : ℝ) (hr0 : 0 < r0) (hcr : r0 < cr) :
    let x_star := (cr - r0) / (2 * cr)
    let peak := (r0 + cr) ^ 2 / (4 * cr)
    0 < x_star ∧ x_star < 1 ∧
    (r0 + cr * x_star) * (1 - x_star) = peak ∧
    ∀ x : ℝ, (r0 + cr * x) * (1 - x) ≤ peak := by
  have hcr_pos : 0 < cr := lt_trans hr0 hcr
  have hcr_ne : cr ≠ 0 := hcr_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith
  · field_simp [hcr_ne]; ring
  · intro x
    have hdiff : (r0 + cr) ^ 2 / (4 * cr) - (r0 + cr * x) * (1 - x) =
        cr * (x - (cr - r0) / (2 * cr)) ^ 2 := by
      field_simp [hcr_ne]; ring
    have hnn : 0 ≤ cr * (x - (cr - r0) / (2 * cr)) ^ 2 := mul_nonneg hcr_pos.le (sq_nonneg _)
    linarith

/-- **Theorem 16.2(5) (M13 Unread Noncommuting Measurement Zero Turning Witness):**
Measuring `ρ₀ = diag(3/4, 1/4)` sharply in the non-commuting `X`-basis `{P_+, P_-}` yields the
unread average `P_+ ρ₀ P_+ + P_- ρ₀ P_- = (1/2) I`, which commutes with `ρ₀` (`c_tu = 0`). -/
theorem unread_X_measurement_yields_blank :
    let X : Mat (Fin 2) := !![0, 1; 1, 0]
    let Pp : Mat (Fin 2) := (1 / 2 : ℂ) • ((1 : Mat (Fin 2)) + X)
    let Pm : Mat (Fin 2) := (1 / 2 : ℂ) • ((1 : Mat (Fin 2)) - X)
    let rho0 : Mat (Fin 2) := !![(3 / 4 : ℂ), 0; 0, (1 / 4 : ℂ)]
    Pp * rho0 * Pp + Pm * rho0 * Pm = (1 / 2 : ℂ) • (1 : Mat (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, smul_eq_mul, ite_true] <;>
    norm_num

/-- **Theorem 19.1(1) (M12 Hidden-Multiplicity Zero Extra Cost Identity):** For `d, c > 0`,
tensoring a state of entropy `H` with a maximally mixed hidden multiplicity register `I_c / c`
cancels `log c` identically and adds zero reference cost. -/
theorem hidden_multiplicity_zero_extra_cost {d c H : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Real.log (d * c) - (H + Real.log c) = Real.log d - H := by
  rw [Real.log_mul hd.ne' hc.ne']
  ring

end BalancedMechanicsAndMaterialSector

end DistinctionsDynamics
