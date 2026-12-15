import DistinctionsDynamics.Part1.Foundations
import Distinctions.Registration
import Distinctions.Classical

/-! # Part II (§§7–11): The Bounded Observer Derived

No custom axioms or admitted proofs are introduced. The statements remain conditional on
their displayed mathematical hypotheses; states, operators, rates, budgets and protocols
are not selected by these proofs. Legacy section numbers refer to the earlier manuscript.
The list below describes selected clauses and supporting identities, not complete coverage
of the corresponding current manuscript results or their physical interpretation.

Selected formal statements:
* **Thm 7.1(2):** Two-Valued Admission Door `1 - (w² + (1-w)²) = 2 w (1 - w) = 0 ↔ w = 0 ∨ w = 1`;
* **Thm 8.1(3):** Pigeonhole existence floor `d_c + 1`;
* **Prop 3.2(1):** Direct bridge to frozen DiR `Registration` (flow ≠ operational reading);
* **Thm 10.1(2):** Doubly-stochastic population circulation & exact `L`-step Trail IFT, plus
  direct bridge to frozen DiR `Distinctions.ClassicalTable.Joint` and non-unital violation witness;
* **Thm 11.1(3),(5):** Cell-aligned Record Covering identity `C_A + C_B - C_R = K_ov - J_corr`
  and bypass commutant equivalence (`W (A ⊗ 1) Wᴴ = A ⊗ 1 ↔ W (A ⊗ 1) = (A ⊗ 1) W`). -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-- **Proposition 3.2(1) (Frozen DiR Bridge):** Flow-inactive operational registration exists. -/
theorem dir_flow_ne_operational_reading :
    ∃ ρ0 ρ1 : State (Fin 2),
      Distinctions.Registration.OperationalReader ⊤ ρ0 ρ0 ρ1 ∧
        ∀ σ : State (Fin 2), ¬ IsReader ⊤ σ :=
  Distinctions.Registration.two_preparations_register_without_activity

/-- **Theorem 7.1(2) (Two-Valued Admission Door):** Both `1 - (w² + (1-w)²) = 2w(1-w)` and the
quadratic variance currency `Q(w) = 1 - (2w - 1)² = 4w(1-w)` vanish iff `w ∈ {0, 1}`. -/
theorem door_deficit (w : ℝ) : 1 - (w ^ 2 + (1 - w) ^ 2) = 2 * w * (1 - w) := by ring

theorem door_variance_identity (w : ℝ) : 1 - (2 * w - 1) ^ 2 = 4 * w * (1 - w) := by ring

theorem door_two_valued (w : ℝ) : 1 - (w ^ 2 + (1 - w) ^ 2) = 0 ↔ w = 0 ∨ w = 1 := by
  rw [door_deficit]
  constructor
  · intro h
    have h1 : w * (1 - w) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

theorem door_variance_two_valued (w : ℝ) : 1 - (2 * w - 1) ^ 2 = 0 ↔ w = 0 ∨ w = 1 := by
  rw [door_variance_identity]
  constructor
  · intro h
    have h1 : w * (1 - w) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- **Theorem 9.2(1) (M3 Generator Non-Sufficiency Witness):** `X` and `Z` generate `M₂(ℂ)`, yet
the distinct faithful states `ρ_± = (1/2)(I ± (1/2) Y)` agree identically on both `X` and `Z`. -/
theorem generator_match_not_algebra_match :
    let X : Mat (Fin 2) := !![0, 1; 1, 0]
    let rhoP : Mat (Fin 2) := (1 / 2 : ℂ) • ((1 : Mat (Fin 2)) + (1 / 2 : ℂ) • pauliY)
    let rhoM : Mat (Fin 2) := (1 / 2 : ℂ) • ((1 : Mat (Fin 2)) - (1 / 2 : ℂ) • pauliY)
    (X * rhoP).trace = (X * rhoM).trace ∧
    (pauliZ * rhoP).trace = (pauliZ * rhoM).trace ∧
    rhoP ≠ rhoM := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, pauliY]
    norm_num
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, pauliY, pauliZ]
    norm_num
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, pauliY,
      Fin.reduceEq, ite_false] at h01
    have hI : (1 / 2 : ℂ) * Complex.I = 0 := by linear_combination -h01
    exact Complex.I_ne_zero ((mul_eq_zero.mp hI).resolve_left (by norm_num))

/-- **Theorem 8.1(3) (Pigeonhole Existence Floor `d_c + 1`):** -/
theorem heldFloor_forces_coincidence {d : ℕ} (f : Fin (d + 1) → Fin d) :
    ∃ i j : Fin (d + 1), i ≠ j ∧ f i = f j :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

/-- Doubly stochastic transition matrices for conservative circulation (Thm 10.1(2)). -/
structure IsDoublyStochastic {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ T i j
  col_sum : ∀ j, ∑ i, T i j = 1
  row_sum : ∀ i, ∑ j, T i j = 1

theorem isDoublyStochastic_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsDoublyStochastic (1 : Matrix ι ι ℝ) where
  nonneg i j := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  col_sum j := by simp [Matrix.one_apply]
  row_sum i := by simp [Matrix.one_apply]

theorem isDoublyStochastic_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (A * B) where
  nonneg i j := Finset.sum_nonneg fun k _ => mul_nonneg (hA.nonneg i k) (hB.nonneg k j)
  col_sum j := by
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    have h1 : ∀ k : ι, ∑ i : ι, A i k * B k j = B k j := fun k => by
      rw [← Finset.sum_mul, hA.col_sum k, one_mul]
    simp_rw [h1]; exact hB.col_sum j
  row_sum i := by
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    have h1 : ∀ k : ι, ∑ j : ι, A i k * B k j = A i k := fun k => by
      rw [← Finset.mul_sum, hB.row_sum k, mul_one]
    simp_rw [h1]; exact hA.row_sum i

theorem isDoublyStochastic_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : IsDoublyStochastic T) : ∀ L : ℕ, IsDoublyStochastic (T ^ L)
  | 0 => by simpa using isDoublyStochastic_one
  | L + 1 => by rw [pow_succ]; exact isDoublyStochastic_mul (isDoublyStochastic_pow hT L) hT

/-- **Theorem 10.1(2) (Conservative Circulation):** Doubly stochastic redistribution conserves
total population stock `∑_i (T *ᵥ s)_i = ∑_i s_i` identically. -/
theorem circulation_conserves_total {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hT : IsDoublyStochastic T) (s : ι → ℝ) :
    ∑ i, (T *ᵥ s) i = ∑ j, s j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hT.col_sum j, one_mul]

/-- Exact `L`-step Doubly-Stochastic Committed-Cost Trail IFT. -/
theorem doubly_stochastic_trail_ift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsDoublyStochastic T) (L : ℕ)
    {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    ∑ iL : ι, ∑ i0 : ι,
      ((T ^ L) iL i0 * p i0) * Real.exp (-(Real.log (p i0) - Real.log (p iL))) = 1 := by
  have hTL := isDoublyStochastic_pow hT L
  have hterm : ∀ iL i0 : ι,
      ((T ^ L) iL i0 * p i0) * Real.exp (-(Real.log (p i0) - Real.log (p iL))) =
        (T ^ L) iL i0 * p iL := fun iL i0 => by
    have hexp : Real.exp (-(Real.log (p i0) - Real.log (p iL))) = p iL / p i0 := by
      rw [show -(Real.log (p i0) - Real.log (p iL)) = Real.log (p iL) - Real.log (p i0) by ring,
        Real.exp_sub, Real.exp_log (hp_pos iL), Real.exp_log (hp_pos i0)]
    rw [hexp]; field_simp [(hp_pos i0).ne']
  simp_rw [hterm]
  have hrow : ∀ iL : ι, ∑ i0 : ι, (T ^ L) iL i0 * p iL = p iL := fun iL => by
    rw [← Finset.sum_mul, hTL.row_sum iL, one_mul]
  simp_rw [hrow]; exact hp_sum

/-- Direct bridge to frozen DiR `Distinctions.ClassicalTable.Joint`. -/
theorem dir_classical_table_isDoublyStochastic {S U : Type*} [Fintype S] [Fintype U]
    (P : Distinctions.ClassicalTable.Joint S U) (hunif : ∀ s t : S, P.row s = P.row t) :
    IsDoublyStochastic (Matrix.of P.kernel) where
  nonneg s t := Finset.sum_nonneg fun u _ =>
    mul_nonneg (div_nonneg (P.nonneg s u) (P.row_pos s).le)
      (div_nonneg (P.nonneg t u) (P.col_pos u).le)
  row_sum s := P.kernel_sum s
  col_sum t := by
    have hsym : ∀ s : S, P.kernel s t = P.kernel t s := fun s => by
      have hdb := P.detailed_balance s t
      rw [hunif s t] at hdb
      exact mul_left_cancel₀ (P.row_pos t).ne' hdb
    simp only [Matrix.of_apply]; simp_rw [hsym]; exact P.kernel_sum t

/-- Non-unital IFT counterexample (`3/2 ≠ 1`). -/
theorem non_unital_ift_violation :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (∑ i1 : Fin 2, ∑ i0 : Fin 2,
      (T i1 i0 * p i0) * Real.exp (-(Real.log (p i0) - Real.log (p i1)))) = 3 / 2 := by
  have h01 : Real.exp (-(Real.log (1 / 4 : ℝ) - Real.log (3 / 4 : ℝ))) = 3 := by
    rw [show -(Real.log (1 / 4 : ℝ) - Real.log (3 / 4 : ℝ)) =
        Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) by ring,
      Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, neg_zero, Real.exp_zero, h01]
  norm_num

/-- **Theorem 11.1(3) (Cell-Aligned Record Covering Identity):**
`C_A + C_B - C_R = K_ov - J_corr` whenever `log d_A + log d_B - log d_R = log d_O`. -/
theorem record_covering_identity (lndA lndB lndR lndO HA HB HR HO : ℝ)
    (hdim : lndA + lndB - lndR = lndO) :
    (lndA - HA) + (lndB - HB) - (lndR - HR) =
      (lndO - HO) - (HA + HB - HO - HR) := by
  linarith

/-- **Theorem 5.2(4) / Theorem 11.1(5) (Bypass Commutant Equivalence):**
For any unitary boundary transaction `W`, `W A W* = A ↔ W A = A W`. -/
theorem bypass_commutant_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitary (Mat ι)) (A : Mat ι) :
    (W : Mat ι) * A * star (W : Mat ι) = A ↔ (W : Mat ι) * A = A * (W : Mat ι) := by
  constructor
  · intro h
    calc (W : Mat ι) * A
        = ((W : Mat ι) * A * star (W : Mat ι)) * (W : Mat ι) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem W.2, Matrix.mul_one]
      _ = A * (W : Mat ι) := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, Unitary.mul_star_self_of_mem W.2, Matrix.mul_one]

end DistinctionsDynamics
