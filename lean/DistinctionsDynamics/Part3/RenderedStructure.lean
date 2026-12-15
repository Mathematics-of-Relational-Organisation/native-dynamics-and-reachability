import DistinctionsDynamics.Part2.Observer

/-! # Part III (§§12–15): Rendered Structure — Stratum Menu, Finite-Ancilla Born Weights & Field

No custom axioms or admitted proofs are introduced. The statements remain conditional on
their displayed mathematical hypotheses; states, operators, rates, budgets and protocols
are not selected by these proofs. Legacy section numbers refer to the earlier manuscript.
The list below describes selected clauses and supporting identities, not complete coverage
of the corresponding current manuscript results or their physical interpretation.

Selected formal statements:
* **Thm 13.1 (Constant-Rank Stratum Dimension Menu):** `D(n, r) = r (2n - r) - 1`:
  - `stratumDim_ne_one`: NEVER `1` for any `1 ≤ r ≤ n`;
  - `stratumDim_eq_two_iff`: equals `2` ONLY at the non-faithful pure qubit boundary `(2, 1)`;
  - `stratumDim_faithful`: full-rank faithful menu `D(n, n) = n² - 1 ∈ {0, 3, 8, 15, ...}`,
    minimal nonzero faithful dimension `3`;
* **Thm 15.2 (Finite-Ancilla Equal-Amplitude Isometric Squeezing Born Weights & Sorkin `I₃ = 0`):**
  Proves `f = w` EXACTLY for every real `w ∈ [0, 1]` from strictly finite-stage equal-amplitude
  squeezing bounds `(⌊N w⌋)/(M + k) ≤ f ≤ (⌊N w⌋ + 1)/M` for all `N > k` — no additional continuity premise
  or infinite-factor construction in this scalar implication. The squeezing inequalities
  themselves are explicit hypotheses, not derived measurement behavior. Plus exact Sorkin third-order truncation `I₃ = 0`;
* **Thm 15.3 (Complex Field Selection & Real-QM Honesty):** Exact real product completion deficit
  `a(a-1)b(b-1)/4`, real-rebit zero phase leak, `1/2` unphysical real-ancilla weight, AND explicit
  purely real-QM CHSH witness achieving `2 √ 2`. -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-- **Theorem 12.1(2) (M4 Exact Erasure Cost Ledger and Conditional Partner Entropy Toll):**
From conservation `Δc_S + Δc_Z + ΔI = 0` and resetting entropy `H_rec` to purity (`Δc_S = H_rec`),
one obtains `Δ(c_Z + I) = -H_rec`, equivalently `ΔH_Z - ΔI = +H_rec` when `Δc_Z = -ΔH_Z`;
under the correlation hypothesis `0 ≤ ΔI`, this forces `H_rec ≤ ΔH_Z`. -/
theorem erasure_cost_ledger_exact {dcS dcZ dI dHZ Hrec : ℝ}
    (hcons : dcS + dcZ + dI = 0) (hreset : dcS = Hrec) (hZ : dcZ = -dHZ) :
    dcZ + dI = -Hrec ∧ dHZ - dI = Hrec ∧ (0 ≤ dI → Hrec ≤ dHZ) := by
  refine ⟨by linarith, by linarith, fun hI => by linarith⟩

/-! ## §13: Constant-Rank Stratum Dimension Menu (Theorem 13.1) -/

section StratumMenu

/-- Real dimension `D(n, r) = r (2n - r) - 1` of the rank-`r` complex density stratum on `M_n(ℂ)`. -/
def stratumDim (n r : ℕ) : ℕ := r * (2 * n - r) - 1

/-- **Theorem 13.1(1) (Universal Parity Obstruction at Dimension `1`):**
No constant-rank complex density stratum has dimension `1`. -/
theorem stratumDim_ne_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) : stratumDim n r ≠ 1 := by
  unfold stratumDim
  intro h
  have hprod : r * (2 * n - r) = 2 := by
    have hge : 1 ≤ r * (2 * n - r) := Nat.mul_pos hr1 (by omega)
    omega
  have hr_le : r ≤ 2 := by
    have h1 : 1 ≤ 2 * n - r := by omega
    nlinarith
  interval_cases r <;> omega

/-- **Theorem 13.1(2) (Dimension `2` Occurs Strictly at the Pure Qubit Boundary `(2, 1)`):** -/
theorem stratumDim_eq_two_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    stratumDim n r = 2 ↔ n = 2 ∧ r = 1 := by
  unfold stratumDim
  constructor
  · intro h
    have hprod : r * (2 * n - r) = 3 := by
      have hge : 1 ≤ r * (2 * n - r) := Nat.mul_pos hr1 (by omega)
      omega
    have hr_le : r ≤ 3 := by
      have h1 : 1 ≤ 2 * n - r := by omega
      nlinarith
    interval_cases r <;> omega
  · rintro ⟨rfl, rfl⟩; decide

/-- **Theorem 13.1(3) (Faithful Interior Menu `n² - 1`):** Minimal nonzero faithful stratum is `3`. -/
theorem stratumDim_faithful (n : ℕ) : stratumDim n n = n ^ 2 - 1 := by
  unfold stratumDim
  have h : 2 * n - n = n := by omega
  rw [h, pow_two]

theorem faithful_min_nonzero_is_three {n : ℕ} (hn : 2 ≤ n) : 3 ≤ stratumDim n n := by
  rw [stratumDim_faithful]
  have : 4 ≤ n ^ 2 := by nlinarith
  omega

end StratumMenu

/-! ## §15: Finite-Ancilla Equal-Amplitude Isometric Squeezing Born Weights & Sorkin `I₃ = 0` -/

section BornWeightsAndSorkin

/-- **Theorem 15.2 (Squeezing Algebra Lemma — Zero Continuity Axiom):**
For ANY real weight `w ∈ [0, 1]`, ANY finite branch count `k ≥ 1`, and ANY real `f` obeying the
supplied finite-stage squeezing inequalities `(⌊N w⌋)/(M + k) ≤ f ≤ (⌊N w⌋ + 1)/M` for every
finite ancilla size `N > k` (with `N - k < M ≤ N`), one has **`f = w` identically**.
*(Scope note: this formalizes the real-analytic squeezing deduction; deriving the inequalities
from joint branch-preserving isometric refinement is proved in prose in §15.2.)* -/
theorem finite_ancilla_born_squeeze {w f : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hsqueeze : ∀ N : ℕ, k < N →
      ∃ M : ℕ, (N : ℝ) - (k : ℝ) < (M : ℝ) ∧ (M : ℝ) ≤ (N : ℝ) ∧
        ((Nat.floor ((N : ℝ) * w) : ℝ) / ((M : ℝ) + (k : ℝ)) ≤ f) ∧
        (f ≤ ((Nat.floor ((N : ℝ) * w) : ℝ) + 1) / (M : ℝ))) :
    f = w := by
  have hbound : ∀ ε : ℝ, 0 < ε → |f - w| < ε := by
    intro ε hε
    -- Pick finite `N > k` large enough that `(k + 2) / (N - k) < ε`
    obtain ⟨N0, hN0⟩ := exists_nat_gt (((k : ℝ) + 2) / ε)
    let N : ℕ := N0 + k + 1
    have hNk : k < N := by omega
    obtain ⟨M, hMlo, hMhi, hflo, hfhi⟩ := hsqueeze N hNk
    have hNmk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hNk
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans hNmk_pos hMlo
    have hMk_pos : (0 : ℝ) < (M : ℝ) + (k : ℝ) := by positivity
    have hm_le : (Nat.floor ((N : ℝ) * w) : ℝ) ≤ (N : ℝ) * w :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hw0)
    have hm_gt : (N : ℝ) * w - 1 < (Nat.floor ((N : ℝ) * w) : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) * w)
      linarith
    have hNk_eps : ((k : ℝ) + 2) / ((N : ℝ) - (k : ℝ)) < ε := by
      rw [div_lt_iff₀ hNmk_pos]
      have hNge : ((k : ℝ) + 2) / ε < (N : ℝ) - (k : ℝ) := by
        have hcast : (N : ℝ) - (k : ℝ) = (N0 : ℝ) + 1 := by
          simp only [N]; push_cast; ring
        linarith
      have := (div_lt_iff₀ hε).mp hNge
      linarith
    -- Upper bound: `f - w ≤ (N w + 1) / M - w = ((N - M) w + 1) / M < (k + 1) / (N - k) < ε`
    have hup : f - w < ε := by
      have h1 : f ≤ ((N : ℝ) * w + 1) / (M : ℝ) :=
        le_trans hfhi (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
      have h2 : ((N : ℝ) * w + 1) / (M : ℝ) - w = (((N : ℝ) - (M : ℝ)) * w + 1) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      have hnum : ((N : ℝ) - (M : ℝ)) * w + 1 < (k : ℝ) + 2 := by
        have hNM : (N : ℝ) - (M : ℝ) < (k : ℝ) := by linarith
        nlinarith
      have h3 : (((N : ℝ) - (M : ℝ)) * w + 1) / (M : ℝ) < ((k : ℝ) + 2) / ((N : ℝ) - (k : ℝ)) := by
        calc (((N : ℝ) - (M : ℝ)) * w + 1) / (M : ℝ)
            < ((k : ℝ) + 2) / (M : ℝ) := div_lt_div_of_pos_right hnum hM_pos
          _ < ((k : ℝ) + 2) / ((N : ℝ) - (k : ℝ)) :=
              div_lt_div_of_pos_left (by positivity) hNmk_pos hMlo
      linarith
    -- Lower bound: `w - f ≤ w - (N w - 1) / (M + k) = ((M + k - N) w + 1) / (M + k) ≤ (k + 1) / (N - k) < ε`
    have hdn : w - f < ε := by
      have h1 : ((N : ℝ) * w - 1) / ((M : ℝ) + (k : ℝ)) < f :=
        lt_of_lt_of_le (div_lt_div_of_pos_right hm_gt hMk_pos) hflo
      have h2 : w - ((N : ℝ) * w - 1) / ((M : ℝ) + (k : ℝ)) =
          (((M : ℝ) + (k : ℝ) - (N : ℝ)) * w + 1) / ((M : ℝ) + (k : ℝ)) := by
        field_simp [hMk_pos.ne']; ring
      have hnum : ((M : ℝ) + (k : ℝ) - (N : ℝ)) * w + 1 ≤ (k : ℝ) + 1 := by
        have hMN : (M : ℝ) + (k : ℝ) - (N : ℝ) ≤ (k : ℝ) := by linarith
        nlinarith
      have hden : (N : ℝ) - (k : ℝ) < (M : ℝ) + (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith
      have h3 : (((M : ℝ) + (k : ℝ) - (N : ℝ)) * w + 1) / ((M : ℝ) + (k : ℝ)) <
          ((k : ℝ) + 2) / ((N : ℝ) - (k : ℝ)) := by
        calc (((M : ℝ) + (k : ℝ) - (N : ℝ)) * w + 1) / ((M : ℝ) + (k : ℝ))
            ≤ ((k : ℝ) + 1) / ((M : ℝ) + (k : ℝ)) := div_le_div_of_nonneg_right hnum hMk_pos.le
          _ < ((k : ℝ) + 2) / ((M : ℝ) + (k : ℝ)) :=
              div_lt_div_of_pos_right (by linarith) hMk_pos
          _ < ((k : ℝ) + 2) / ((N : ℝ) - (k : ℝ)) :=
              div_lt_div_of_pos_left (by positivity) hNmk_pos hden
      linarith
    exact abs_lt.mpr ⟨by linarith, hup⟩
  by_contra hne
  have hpos : 0 < |f - w| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (hbound |f - w| hpos)

/-- **Theorem 15.2 (Sorkin Third-Order Interference Truncation `I₃ = 0`):**
For arbitrary complex path amplitudes `a₁, a₂, a₃ ∈ ℂ`, the quadratic norm-squared pairing
`P(S) = ‖∑_{j ∈ S} a_j‖²` forces `I₃ = 0` identically. -/
theorem sorkin_I3_zero (a1 a2 a3 : ℂ) :
    Complex.normSq (a1 + a2 + a3)
      - Complex.normSq (a1 + a2) - Complex.normSq (a1 + a3) - Complex.normSq (a2 + a3)
      + Complex.normSq a1 + Complex.normSq a2 + Complex.normSq a3 = 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

end BornWeightsAndSorkin

/-! ## §15.3: Complex Field Selection & Real-QM Tsirelson Honesty (Theorem 15.3) -/

section ComplexFieldSelection

/-- **Theorem 15.3(1) (Exact Real Product-Chart Completion Deficit):**
`dim Sym(ℝ^{ab}) - dim Sym(ℝ^a) * dim Sym(ℝ^b) = (a(a-1)/2) * (b(b-1)/2)` over `ℚ`. -/
theorem real_product_completion_deficit (a b : ℚ) :
    (a * b * (a * b + 1)) / 2 - ((a * (a + 1)) / 2) * ((b * (b + 1)) / 2) =
      ((a * (a - 1)) / 2) * ((b * (b - 1)) / 2) := by
  ring

theorem real_rebit_zero_phase_leak {ρ : Mat (Fin 2)} (hH : ρ.IsHermitian)
    (hreal : conjMat ρ = ρ) : (ρ * pauliY).trace = 0 := by
  have hsym : ρ 1 0 = ρ 0 1 := by
    have h1 : star (ρ 0 1) = ρ 1 0 := by
      have := congrFun (congrFun hH.eq 1) 0; simpa [Matrix.conjTranspose_apply] using this
    have h2 : star (ρ 0 1) = ρ 0 1 := congrFun (congrFun hreal 0) 1
    exact h1.symm.trans h2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliY,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
  ring

theorem local_ancilla_unphysical_half_weight :
    let Pplus : Mat (Fin 2 × Fin 2) := (1 / 2 : ℂ) • ((1 : Mat (Fin 2 × Fin 2)) + (pauliY ⊗ₖ pauliY))
    Pplus * Pplus = Pplus ∧ Pplus.trace = 2 := by
  have hY2 : pauliY * pauliY = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hYY2 : (pauliY ⊗ₖ pauliY) * (pauliY ⊗ₖ pauliY) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hY2, Matrix.one_kronecker_one]
  have htrY : pauliY.trace = 0 := by
    simp [pauliY, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hYY2]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_kronecker, htrY,
      mul_zero, add_zero, Fintype.card_prod, Fintype.card_fin]
    norm_num

/-- **Theorem 15.3(4) (Real-QM Tsirelson Honesty Witness):** Purely real symmetric `2 × 2`
observables on the real singlet attain the exact Tsirelson ceiling `2 √ 2`. -/
theorem real_qm_chsh_tsirelson_witness :
    let s : ℝ := (Real.sqrt 2)⁻¹
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := Z
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := X
    let B0 : Matrix (Fin 2) (Fin 2) ℝ := s • (Z + X)
    let B1 : Matrix (Fin 2) (Fin 2) ℝ := s • (Z - X)
    let ψ : Fin 2 × Fin 2 → ℝ := fun p =>
      if p = (0, 1) then s else if p = (1, 0) then -s else 0
    let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (A0 ⊗ₖ B0) + (A0 ⊗ₖ B1) + (A1 ⊗ₖ B0) - (A1 ⊗ₖ B1)
    (ψ ⬝ᵥ ψ = 1) ∧ |ψ ⬝ᵥ (S *ᵥ ψ)| = 2 * Real.sqrt 2 := by
  intro s Z X A0 A1 B0 B1 ψ S
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnorm : ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ψ]; norm_num; linarith
  have hval : ψ ⬝ᵥ (S *ᵥ ψ) = -(2 * Real.sqrt 2) := by
    have hcalc : ψ ⬝ᵥ (S *ᵥ ψ) = -(4 * s * (s * s)) * 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, S, A0, A1,
        B0, B1, Z, X, ψ, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and,
        ite_true, ite_false]
      ring
    rw [hcalc, hs2]
    have h4s : 4 * s = 2 * Real.sqrt 2 := by
      dsimp only [s]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith
  refine ⟨hnorm, ?_⟩
  rw [hval, abs_neg, abs_of_pos (by positivity)]

end ComplexFieldSelection

end DistinctionsDynamics
