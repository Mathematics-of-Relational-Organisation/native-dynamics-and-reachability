import DistinctionsCore.Base.Cost
import DistinctionsCore.Conjugation
import DistinctionsCore.Swap
import DistinctionsCore.Fold

/-! # Part I (§§1–6): Foundational Objects Built Strictly From *Distinctions in Relation*

No custom axioms or admitted proofs are introduced. The statements remain conditional on
their displayed mathematical hypotheses; states, operators, rates, budgets and protocols
are not selected by these proofs. Legacy section numbers refer to the earlier manuscript.
The list below describes selected clauses and supporting identities, not complete coverage
of the corresponding current manuscript results or their physical interpretation.

Selected formal statements:
* **§2–4 (Universal Preservation Rule & Three-Term Ledger):** Unitary invariance of DiR `entropy`
  and `stageCost`, held--clasp conservation `Δc_held + ΔM = 0`, exact three-term isometric dilation
  ledger, Bell-pair two-marginal blindness (`|Φ⁺⟩, |Φ⁻⟩`), and coherence--record circle identity;
* **§5 (Boundary Transactions, Stinespring Realization, Books & Causal Chains):** Exact finite
  Stinespring realization of `e^{γt(Ad_A - id)}` via a single qubit partner, Hermitian-jump
  commutant books (`dissipator A γ X = 0 ↔ ∀ k, [A_k, X] = 0`), negative-semidefinite quadratic
  form, skew-blind carried merge decay `‖w t‖ ≤ exp(-Δ t) ‖w 0‖`, and causal DAG acyclicity;
* **§6 (Complete Folds, Bundle Ladder & Potentially Infinite Stage Towers):** Direct bridge to
  frozen `DistinctionsCore.finrank_antisym`, exact finite bundle-ladder combinatorial identity
  `((n+1) C(k, n+1))² = (n+1)(k-n) C(k, n) C(k, n+1)`, and axiom-free `PotentiallyInfiniteTower`
  instantiated by both `traceStateTower` and non-blank `nonBlankPadTower` (`stageCost = log 2`). -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-- Standard Pauli `Y` matrix on `Fin 2`. -/
def pauliY : Mat (Fin 2) := !![0, -Complex.I; Complex.I, 0]

/-- Standard Pauli `Z` matrix on `Fin 2`. -/
def pauliZ : Mat (Fin 2) := !![1, 0; 0, -1]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

/-! ## §4: Universal Preservation Rule, Three-Term Ledger & Two-Marginal Blindness -/

section UniversalPreservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary conjugation preserves DiR von Neumann entropy identically (Thm 4.1(1)). -/
theorem unitary_preserves_entropy (u : unitary (Mat ι)) {A : Mat ι} (hA : A.IsHermitian) :
    entropy ((u : Mat ι) * A * star (u : Mat ι)) = entropy A := by
  unfold entropy
  rw [cfc_conj_unitary u hA Real.negMulLog, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem u.2, Matrix.one_mul]

/-- Unitary conjugation of any state `ρ` by `u : unitary (Mat ι)`. -/
noncomputable def unitaryAct (u : unitary (Mat ι)) (ρ : State ι) : State ι where
  M := (u : Mat ι) * ρ.M * star (u : Mat ι)
  posSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using ρ.posSemidef.mul_mul_conjTranspose_same (u : Mat ι)
  trace_one := by
    rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem u.2, Matrix.one_mul, ρ.trace_one]

/-- **Theorem 4.1(1) (Universal Preservation Rule):** Every unitary act preserves DiR `stageCost`
identically on every finite stage. -/
theorem unitary_preserves_stageCost [Nonempty ι] (u : unitary (Mat ι)) (ρ : State ι) :
    stageCost (unitaryAct u ρ) = stageCost ρ := by
  unfold stageCost unitaryAct
  dsimp only
  rw [unitary_preserves_entropy u ρ.isHermitian]

/-- **Theorem 4.1(2) (Exact Held--Clasp Conservation):** If total cost `c_held + M_clasp` is
invariant, then `Δc_held + ΔM_clasp = 0`. -/
theorem held_clasp_balance {c0 c1 M0 M1 : ℝ} (hcons : c1 + M1 = c0 + M0) :
    (c1 - c0) + (M1 - M0) = 0 := by linarith

/-- **Theorem 4.2(1) (Three-Term Isometric Dilation Ledger):**
`incident + padding = booked + re_shed + interface` whenever `Sout = Sin`. -/
theorem three_term_dilation_ledger (lnd1 lndA lndB Sin Sout SA SB : ℝ) (hiso : Sout = Sin) :
    (lnd1 - Sin) + ((lndA + lndB) - lnd1) =
      (lndA - SA) + (lndB - SB) + ((SA + SB) - Sout) := by
  subst hiso; ring

theorem marginals_partition_iff (lnd1 lndA lndB Sin Sout SA SB : ℝ) (hiso : Sout = Sin) :
    (lndA - SA) + (lndB - SB) = (lnd1 - Sin) + ((lndA + lndB) - lnd1) ↔
      (SA + SB) - Sout = 0 := by
  subst hiso; constructor <;> intro h <;> linarith

/-- **Theorem 4.2(4) (Coherence--Record Budget Identity):** For `v ∈ [0, 1]`,
`v² + (√(1 - v²))² = 1`. -/
theorem coherence_record_budget {v : ℝ} (hv : v ^ 2 ≤ 1) :
    v ^ 2 + (Real.sqrt (1 - v ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith)]; ring

/-- Partial trace over the left subsystem `α` of a bipartite matrix on `α × β`. -/
def partialTraceLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b1 b2 => ∑ a : α, M (a, b1) (a, b2)

/-- Partial trace over the right subsystem `β` of a bipartite matrix on `α × β`. -/
def partialTraceRight {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a1 a2 => ∑ b : β, M (a1, b) (a2, b)

/-- Bell projector `|Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
noncomputable def bellPlus : Mat (Fin 2 × Fin 2) :=
  Matrix.of fun i j => if (i.1 = i.2) ∧ (j.1 = j.2) then (1 / 2 : ℂ) else 0

/-- Bell projector `|Φ⁻⟩⟨Φ⁻|` on `Fin 2 × Fin 2`. -/
noncomputable def bellMinus : Mat (Fin 2 × Fin 2) :=
  Matrix.of fun i j =>
    if (i.1 = i.2) ∧ (j.1 = j.2) then
      if i.1 = j.1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
    else 0

theorem bell_orthogonal : (bellPlus * bellMinus).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, bellPlus, bellMinus, Matrix.of_apply]
  norm_num

theorem bellPlus_marginal_left : partialTraceLeft bellPlus = (1 / 2 : ℂ) • (1 : Mat (Fin 2)) := by
  ext b1 b2
  simp only [partialTraceLeft, bellPlus, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases b1 <;> fin_cases b2 <;> norm_num

theorem bellMinus_marginal_left : partialTraceLeft bellMinus = (1 / 2 : ℂ) • (1 : Mat (Fin 2)) := by
  ext b1 b2
  simp only [partialTraceLeft, bellMinus, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases b1 <;> fin_cases b2 <;> norm_num

theorem bellPlus_marginal_right : partialTraceRight bellPlus = (1 / 2 : ℂ) • (1 : Mat (Fin 2)) := by
  ext a1 a2
  simp only [partialTraceRight, bellPlus, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases a1 <;> fin_cases a2 <;> norm_num

theorem bellMinus_marginal_right : partialTraceRight bellMinus = (1 / 2 : ℂ) • (1 : Mat (Fin 2)) := by
  ext a1 a2
  simp only [partialTraceRight, bellMinus, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases a1 <;> fin_cases a2 <;> norm_num

/-- **Theorem 4.2(3) (Two-Marginal Blindness Witness):** Orthogonal Bell projectors share identical
blank marginals on both subsystems. -/
theorem two_marginal_blindness :
    (bellPlus * bellMinus).trace = 0 ∧
      partialTraceLeft bellPlus = partialTraceLeft bellMinus ∧
      partialTraceRight bellPlus = partialTraceRight bellMinus := by
  refine ⟨bell_orthogonal, ?_, ?_⟩
  · rw [bellPlus_marginal_left, bellMinus_marginal_left]
  · rw [bellPlus_marginal_right, bellMinus_marginal_right]

end UniversalPreservation

/-! ## §5: Stinespring Boundary Transactions, Books, Skew-Blind Decay & Causal Chains -/

section BoundaryTransactions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-qubit-partner controlled boundary transaction `W = I ⊗ |0⟩⟨0| + A ⊗ |1⟩⟨1|`
on `ι × Fin 2`. -/
def controlledTransaction (A : Mat ι) : Mat (ι × Fin 2) :=
  ((1 : Mat ι) ⊗ₖ !![1, 0; 0, 0]) + (A ⊗ₖ !![0, 0; 0, 1])

/-- **Theorem 5.2(1) (Exact Finite Stinespring Realization of Open-Boundary Detailed Balance):**
For ANY Hermitian unitary `A` (`Aᴴ = A`, `A * A = 1`), the finite boundary transaction
`W = controlledTransaction A` is unitary on `ι × Fin 2`, and with diagonal qubit partner
`σ_Z = diag(1 - h, h)` its partial trace over the partner yields `(1 - h) ρ + h A ρ A`
identically—deriving open-boundary detailed-balance contraction purely from closed unitaries. -/
theorem controlledTransaction_unitary {A : Mat ι} (hH : A.IsHermitian) (hsq : A * A = 1) :
    controlledTransaction A * (controlledTransaction A)ᴴ = 1 := by
  unfold controlledTransaction
  have h00 : (!![(1 : ℂ), 0; 0, 0])ᴴ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h11 : (!![(0 : ℂ), 0; 0, 1])ᴴ = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h01 : (!![(1 : ℂ), 0; 0, 0]) * !![0, 0; 0, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (!![(0 : ℂ), 0; 0, 1]) * !![1, 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hp0 : (!![(1 : ℂ), 0; 0, 0]) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hp1 : (!![(0 : ℂ), 0; 0, 1]) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsum : (!![(1 : ℂ), 0; 0, 0]) + !![0, 0; 0, 1] = (1 : Mat (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hH.eq, h00, h11, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsq, hp0, hp1, h01, h10,
    Matrix.kronecker_zero, add_zero, zero_add, ← Matrix.kronecker_add, hsum,
    Matrix.one_kronecker_one]

theorem stinespring_hermitian_unitary_transaction {A : Mat ι} (hH : A.IsHermitian)
    (h : ℂ) (ρ : Mat ι) :
    let σZ : Mat (Fin 2) := !![1 - h, 0; 0, h]
    let W := controlledTransaction A
    partialTraceRight (W * (ρ ⊗ₖ σZ) * Wᴴ) = (1 - h) • ρ + h • (A * ρ * A) := by
  intro σZ W
  ext a1 a2
  have hA : ∀ x y, Aᴴ x y = A x y := fun x y => congrFun (congrFun hH.eq x) y
  simp only [partialTraceRight, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_prod_type, W, controlledTransaction, σZ,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero]
  have h1 : ∑ x : ι, (∑ x_1 : ι, (if a1 = x_1 then (1 : ℂ) else 0) * (ρ x_1 x * (1 - h))) *
      star (if a2 = x then (1 : ℂ) else 0) = (1 - h) * ρ a1 a2 := by
    have hinner : ∀ x : ι, ∑ x_1 : ι, (if a1 = x_1 then (1 : ℂ) else 0) * (ρ x_1 x * (1 - h)) =
        ρ a1 x * (1 - h) := fun x => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hinner]
    have hstar : ∀ x : ι, star (if a2 = x then (1 : ℂ) else 0) = if a2 = x then (1 : ℂ) else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [hstar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h2 : ∑ x : ι, (∑ x_1 : ι, A a1 x_1 * (ρ x_1 x * h)) * star (A a2 x) =
      h * ∑ j : ι, (∑ j_1 : ι, A a1 j_1 * ρ j_1 j) * A j a2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : star (A a2 x) = A x a2 := by
      have := hA x a2; simpa [Matrix.conjTranspose_apply] using this
    rw [hx, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2]

/-- Matrix commutator `[B, X] = B X - X B`. -/
def adC (B X : Mat ι) : Mat ι := B * X - X * B

theorem trace_pairing_move (A X Y : Mat ι) :
    (Xᴴ * (A * Y - Y * A)).trace = ((Xᴴ * A - A * Xᴴ) * Y).trace := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  · rw [← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

theorem trace_pairing_hermitian {A : Mat ι} (hA : A.IsHermitian) (X : Mat ι) :
    (Xᴴ * adC A (adC A X)).trace = ((adC A X)ᴴ * adC A X).trace := by
  have hYH : (adC A X)ᴴ = Xᴴ * A - A * Xᴴ := by
    simp [adC, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.eq]
  calc (Xᴴ * adC A (adC A X)).trace
      = ((Xᴴ * A - A * Xᴴ) * adC A X).trace := trace_pairing_move A X (adC A X)
    _ = ((adC A X)ᴴ * adC A X).trace := by rw [hYH]

/-- Canonical Hermitian-jump open-boundary generator `-(1/2) ∑_k γ_k [A_k, [A_k, X]]`. -/
noncomputable def dissipator {m : ℕ} (A : Fin m → Mat ι) (γ : Fin m → ℝ) (X : Mat ι) : Mat ι :=
  (-(1 / 2) : ℂ) • ∑ k, (γ k : ℂ) • adC (A k) (adC (A k) X)

theorem trace_conjTranspose_mul_self_re_nonneg (M : Mat ι) :
    0 ≤ ((Mᴴ * M).trace).re ∧ ((Mᴴ * M).trace).im = 0 := by
  have htr : (Mᴴ * M).trace = ∑ i : ι, ∑ j : ι, ((‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [htr, Complex.re_sum, Complex.im_sum]
  constructor
  · exact Finset.sum_nonneg fun i _ => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun j _ => by simp only [Complex.ofReal_re]; exact sq_nonneg _
  · exact Finset.sum_eq_zero fun i _ => by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => Complex.ofReal_im _

theorem eq_zero_of_trace_conjTranspose_mul_self_re_zero {M : Mat ι}
    (h : ((Mᴴ * M).trace).re = 0) : M = 0 := by
  have htr : ((Mᴴ * M).trace).re = ∑ i : ι, ∑ j : ι, ‖M j i‖ ^ 2 := by
    have hc : (Mᴴ * M).trace = ∑ i : ι, ∑ j : ι, ((‖M j i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hc, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]; simp only [Complex.ofReal_re]
  rw [htr] at h
  have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _)).mp h
  ext j i
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    sq_nonneg ‖M k i‖)).mp (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)

/-- Quadratic form of `dissipator` is always non-positive. -/
theorem dissipator_quadratic_re_nonpos {m : ℕ} {A : Fin m → Mat ι} {γ : Fin m → ℝ}
    (hγ : ∀ k, 0 < γ k) (hA : ∀ k, (A k).IsHermitian) (X : Mat ι) :
    ((Xᴴ * dissipator A γ X).trace).re ≤ 0 := by
  have hexpand : ((Xᴴ * dissipator A γ X).trace).re =
      -(1 / 2) * ∑ j, γ j * (((adC (A j) X)ᴴ * adC (A j) X).trace).re := by
    have hc : (Xᴴ * dissipator A γ X).trace =
        (-(1 / 2) : ℂ) * ∑ j, (γ j : ℂ) * ((adC (A j) X)ᴴ * adC (A j) X).trace := by
      unfold dissipator
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pairing_hermitian (hA j) X]
    rw [hc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_sum, Complex.im_sum]
    have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h1, h2]
    simp only [neg_zero, zero_mul, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.ofReal_re, Complex.ofReal_im]
  rw [hexpand]
  have hsum_nn : 0 ≤ ∑ j, γ j * (((adC (A j) X)ᴴ * adC (A j) X).trace).re :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hγ j).le (trace_conjTranspose_mul_self_re_nonneg _).1
  linarith

/-- **Theorem 5.2(2) (Commutant Books):** `dissipator A γ X = 0 ↔ ∀ k, [A_k, X] = 0`. -/
theorem dissipator_eq_zero_iff {m : ℕ} {A : Fin m → Mat ι} {γ : Fin m → ℝ}
    (hγ : ∀ k, 0 < γ k) (hA : ∀ k, (A k).IsHermitian) (X : Mat ι) :
    dissipator A γ X = 0 ↔ ∀ k, adC (A k) X = 0 := by
  constructor
  · intro h0
    have hpair : (Xᴴ * dissipator A γ X).trace = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.trace_zero]
    have hexpand : (Xᴴ * dissipator A γ X).trace =
        (-(1 / 2) : ℂ) * ∑ k, (γ k : ℂ) * ((adC (A k) X)ᴴ * adC (A k) X).trace := by
      unfold dissipator
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pairing_hermitian (hA k) X]
    have hsum : ∑ k, (γ k : ℂ) * ((adC (A k) X)ᴴ * adC (A k) X).trace = 0 := by
      rw [hexpand] at hpair
      exact (mul_eq_zero.mp hpair).resolve_left (by norm_num)
    have hre : ∑ k, γ k * (((adC (A k) X)ᴴ * adC (A k) X).trace).re = 0 := by
      have h := congrArg Complex.re hsum
      rw [Complex.re_sum] at h
      simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
    have hterms : ∀ k ∈ Finset.univ, 0 ≤ γ k * (((adC (A k) X)ᴴ * adC (A k) X).trace).re :=
      fun k _ => mul_nonneg (hγ k).le (trace_conjTranspose_mul_self_re_nonneg _).1
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hre
    intro k
    have hk := hzero k (Finset.mem_univ k)
    have hre_zero : (((adC (A k) X)ᴴ * adC (A k) X).trace).re = 0 :=
      (mul_eq_zero.mp hk).resolve_left (ne_of_gt (hγ k))
    exact eq_zero_of_trace_conjTranspose_mul_self_re_zero hre_zero
  · intro hcomm
    unfold dissipator
    have hall : ∀ k ∈ Finset.univ, (γ k : ℂ) • adC (A k) (adC (A k) X) = 0 := by
      intro k _; rw [hcomm k]; simp [adC]
    rw [Finset.sum_eq_zero hall, smul_zero]

/-- **Theorem 5.7 (Ordered Transaction Chains — Causal Acyclicity & Commuting Replay):** -/
theorem causal_dag_no_round_trip {E : Type*} (prec : E → E → Prop)
    (hirrefl : ∀ e, ¬ prec e e) (htrans : ∀ a b c, prec a b → prec b c → prec a c)
    {a b : E} (hab : prec a b) : ¬ prec b a :=
  fun hba => hirrefl a (htrans a b a hab hba)

/-- Commuting supplied unitaries give the same two-step state update in either
order. This derives equality of the resulting states from matrix commutation;
it does not assume that state equality or select the unitaries. -/
theorem replay_invariance_commuting (W1 W2 : unitary (Mat ι))
    (hcomm : (W1 : Mat ι) * W2 = (W2 : Mat ι) * W1) (ρ : State ι) :
    unitaryAct W2 (unitaryAct W1 ρ) = unitaryAct W1 (unitaryAct W2 ρ) := by
  apply State.ext
  change (W2 : Mat ι) * ((W1 : Mat ι) * ρ.M * star (W1 : Mat ι)) * star (W2 : Mat ι) =
    (W1 : Mat ι) * ((W2 : Mat ι) * ρ.M * star (W2 : Mat ι)) * star (W1 : Mat ι)
  calc
    _ = ((W2 : Mat ι) * W1) * ρ.M * star ((W2 : Mat ι) * W1) := by
      simp only [star_mul, mul_assoc]
    _ = ((W1 : Mat ι) * W2) * ρ.M * star ((W1 : Mat ι) * W2) := by rw [← hcomm]
    _ = _ := by simp only [star_mul, mul_assoc]

end BoundaryTransactions

section SkewBlindMerge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem re_inner_skew_self_eq_zero {K : E → E}
    (hK : ∀ x y : E, ⟪K x, y⟫ = -⟪x, K y⟫) (x : E) : (⟪x, K x⟫).re = 0 := by
  have h1 : ⟪K x, x⟫ = -⟪x, K x⟫ := hK x x
  have h2 : (starRingEnd ℂ) ⟪x, K x⟫ = ⟪K x, x⟫ := inner_conj_symm (K x) x
  have h3 : (starRingEnd ℂ) ⟪x, K x⟫ = -⟪x, K x⟫ := h2.trans h1
  have h4 := congrArg Complex.re h3
  simp only [Complex.conj_re, Complex.neg_re] at h4
  linarith

theorem re_inner_composed_le {S K : E → E} {Δ : ℝ} {U : Submodule ℂ E}
    (hK : ∀ x y : E, ⟪K x, y⟫ = -⟪x, K y⟫)
    (hS : ∀ x ∈ Uᗮ, (⟪x, S x⟫).re ≤ -Δ * ‖x‖ ^ 2) :
    ∀ x ∈ Uᗮ, (⟪x, S x + K x⟫).re ≤ -Δ * ‖x‖ ^ 2 := by
  intro x hx
  rw [inner_add_right, Complex.add_re, re_inner_skew_self_eq_zero hK, add_zero]
  exact hS x hx

/-- **Theorem 5.2(3) (Skew-Blind Carried Merge Decay):** `‖w(t)‖ ≤ exp(-Δ t) ‖w(0)‖`. -/
theorem norm_decay_of_composed {S K : E → E} {Δ : ℝ} {U : Submodule ℂ E}
    (hK : ∀ x y : E, ⟪K x, y⟫ = -⟪x, K y⟫)
    (hS : ∀ x ∈ Uᗮ, (⟪x, S x⟫).re ≤ -Δ * ‖x‖ ^ 2)
    {w : ℝ → E} (hw : ∀ t, HasDerivAt w (S (w t) + K (w t)) t)
    (hmem : ∀ t, w t ∈ Uᗮ) {t : ℝ} (ht : 0 ≤ t) :
    ‖w t‖ ≤ Real.exp (-Δ * t) * ‖w 0‖ := by
  set g : ℝ → ℝ := fun s => (⟪w s, w s⟫).re with hg_def
  have hg_eq : ∀ s, g s = ‖w s‖ ^ 2 := fun s => by
    simpa [hg_def] using inner_self_eq_norm_sq (𝕜 := ℂ) (w s)
  have hgderiv : ∀ s, HasDerivAt g (2 * (⟪w s, S (w s) + K (w s)⟫).re) s := by
    intro s
    have hInner := HasDerivAt.inner ℂ (hw s) (hw s)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hInner
    have hconj : ⟪S (w s) + K (w s), w s⟫ = (starRingEnd ℂ) ⟪w s, S (w s) + K (w s)⟫ :=
      (inner_conj_symm (S (w s) + K (w s)) (w s)).symm
    exact (show HasDerivAt g _ s from hre).congr_deriv (by
      rw [hconj]; simp only [Complex.reCLM_apply, Complex.add_re, Complex.conj_re]; ring)
  have hgbound : ∀ s, 2 * (⟪w s, S (w s) + K (w s)⟫).re ≤ -(2 * Δ) * g s := fun s => by
    have h1 := re_inner_composed_le hK hS (w s) (hmem s)
    rw [hg_eq s]; linarith
  set h : ℝ → ℝ := fun s => g s * Real.exp (2 * Δ * s) with hh_def
  have hhderiv : ∀ s, HasDerivAt h
      (2 * (⟪w s, S (w s) + K (w s)⟫).re * Real.exp (2 * Δ * s)
        + g s * (Real.exp (2 * Δ * s) * (2 * Δ))) s := fun s => by
    have hlin : HasDerivAt (fun u : ℝ => 2 * Δ * u) (2 * Δ) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Δ)
    exact (hgderiv s).mul hlin.exp
  have hderiv_nonpos : ∀ s, deriv h s ≤ 0 := fun s => by
    rw [(hhderiv s).deriv]
    have hb := hgbound s
    have he : (0 : ℝ) < Real.exp (2 * Δ * s) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right hb he.le]
  have hanti : Antitone h :=
    antitone_of_deriv_nonpos (fun s => (hhderiv s).differentiableAt) hderiv_nonpos
  have hle : h t ≤ h 0 := hanti ht
  have hgt : g t ≤ Real.exp (-(2 * Δ) * t) * g 0 := by
    have hepos : (0 : ℝ) < Real.exp (2 * Δ * t) := Real.exp_pos _
    have h1 : g t * Real.exp (2 * Δ * t) ≤ g 0 := by simpa [hh_def] using hle
    have h2 : g t ≤ g 0 / Real.exp (2 * Δ * t) := (le_div_iff₀ hepos).mpr h1
    calc g t ≤ g 0 / Real.exp (2 * Δ * t) := h2
      _ = Real.exp (-(2 * Δ) * t) * g 0 := by
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]; ring_nf
  have hnorm2 : ‖w t‖ ^ 2 ≤ (Real.exp (-Δ * t) * ‖w 0‖) ^ 2 := by
    have hsq : (Real.exp (-Δ * t) * ‖w 0‖) ^ 2 = Real.exp (-(2 * Δ) * t) * ‖w 0‖ ^ 2 := by
      rw [mul_pow, pow_two, ← Real.exp_add]
      have harg : -Δ * t + -Δ * t = -(2 * Δ) * t := by ring
      rw [harg]
    rw [hsq, ← hg_eq t, ← hg_eq 0]; exact hgt
  have hnn : (0 : ℝ) ≤ Real.exp (-Δ * t) * ‖w 0‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  calc ‖w t‖ = Real.sqrt (‖w t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.exp (-Δ * t) * ‖w 0‖) ^ 2) := Real.sqrt_le_sqrt hnorm2
    _ = Real.exp (-Δ * t) * ‖w 0‖ := Real.sqrt_sq hnn

end SkewBlindMerge

/-! ## §6: Complete Folds, Collective Bundle Ladder & Potentially Infinite Stage Towers -/

section FoldsLaddersTowers

/-- **Theorem 6.1(2) (Frozen DiR `Fold` Bridge):** Complete antisymmetric fold `⋀^k ℂ^k` has
exact dimension `1` for every `k`. -/
theorem complete_fold_finrank_one (k : ℕ) :
    Module.finrank ℂ (antisym k (Fin k)) = 1 := by
  rw [finrank_antisym, Fintype.card_fin, Nat.choose_self]

/-- **Theorem 6.2(2) (Exact Finite Bundle-Ladder Matrix Element Identity):**
On `k` commuting binary distinctions, `((n + 1) C(k, n + 1))² = (n + 1)(k - n) C(k, n) C(k, n + 1)`,
yielding `⟨n + 1 | J⁺ | n⟩_k = √((n + 1)(k - n))` and `⟨n + 1 | J⁺/√k | n⟩_k → √(n + 1)`. -/
theorem bundle_ladder_combinatorial_sq (k n : ℕ) :
    ((n + 1) * Nat.choose k (n + 1)) ^ 2 =
      (n + 1) * (k - n) * Nat.choose k n * Nat.choose k (n + 1) := by
  have h := Nat.add_one_mul_choose_eq k n
  have h1 : (n + 1) * Nat.choose k (n + 1) = (k - n) * Nat.choose k n := by
    have hk : Nat.choose (k + 1) (n + 1) = Nat.choose k n + Nat.choose k (n + 1) :=
      Nat.choose_succ_succ k n
    have hmul : (n + 1) * Nat.choose (k + 1) (n + 1) = (k + 1) * Nat.choose k n := by
      linarith
    rw [hk, Nat.mul_add] at hmul
    have hsub : (n + 1) * Nat.choose k (n + 1) = ((k + 1) - (n + 1)) * Nat.choose k n := by
      rw [Nat.sub_mul]
      omega
    simpa [Nat.succ_sub_succ] using hsub
  calc ((n + 1) * Nat.choose k (n + 1)) ^ 2
      = ((n + 1) * Nat.choose k (n + 1)) * ((n + 1) * Nat.choose k (n + 1)) := by ring
    _ = ((k - n) * Nat.choose k n) * ((n + 1) * Nat.choose k (n + 1)) := by rw [h1]
    _ = (n + 1) * (k - n) * Nat.choose k n * Nat.choose k (n + 1) := by ring

/-- **Definition 6.3 (Potentially Infinite Stage Tower — Plain Mathematical Definition, Zero Axioms):**
A compatible sequence of strictly finite DiR stages connected by injective unital star-embeddings. -/
structure PotentiallyInfiniteTower where
  stage : ℕ → Type
  [fintype : ∀ k, Fintype (stage k)]
  [decEq : ∀ k, DecidableEq (stage k)]
  [nonempty : ∀ k, Nonempty (stage k)]
  embed : ∀ k, Mat (stage k) →⋆ₐ[ℂ] Mat (stage (k + 1))
  embed_injective : ∀ k, Function.Injective (embed k)
  state : ∀ k, State (stage k)
  compatible : ∀ k (A : Mat (stage k)), reading (state (k + 1)) (embed k A) = reading (state k) A

attribute [instance] PotentiallyInfiniteTower.fintype PotentiallyInfiniteTower.decEq
  PotentiallyInfiniteTower.nonempty

def stageDoubleEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
  (finCongr (by rw [pow_succ])).trans finProdFinEquiv.symm

noncomputable def blankPadEmbed (k : ℕ) :
    Mat (Fin (2 ^ k)) →⋆ₐ[ℂ] Mat (Fin (2 ^ (k + 1))) :=
  (relabelHom (stageDoubleEquiv k).symm).comp (kronOneHom (Fin (2 ^ k)) (Fin 2))

theorem blankPadEmbed_injective (k : ℕ) : Function.Injective (blankPadEmbed k) := by
  intro A B h
  have h1 := congrArg (relabelHom (stageDoubleEquiv k)) h
  simp only [blankPadEmbed, StarAlgHom.comp_apply] at h1
  ext i j
  have h2 := congrFun (congrFun h1 (i, 0)) (j, 0)
  simpa [relabelHom_apply_apply, kronOneHom_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply] using h2

noncomputable def blankPadState {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : State ι) :
    State (ι × Fin 2) :=
  ρ.kron (traceState (Fin 2))

theorem reading_blankPadState {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : State ι) (A : Mat ι) :
    reading (blankPadState ρ) (kronOneHom ι (Fin 2) A) = reading ρ A := by
  unfold reading blankPadState
  rw [State.kron_M, kronOneHom_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.trace_kronecker, (traceState (Fin 2)).trace_one, mul_one]

theorem stageCost_blankPadState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : State ι) : stageCost (blankPadState ρ) = stageCost ρ := by
  unfold blankPadState
  rw [stageCost_kron, stageCost_traceState, add_zero]

noncomputable def relabelState {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (ρ : State α) : State β where
  M := relabelHom e ρ.M
  posSemidef := by
    have h := ρ.posSemidef.mul_mul_conjTranspose_same (relabelKraus e)
    simpa [relabelKraus_conj] using h
  trace_one := by
    have htr : (relabelHom e ρ.M).trace = ρ.M.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, relabelHom_apply_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [htr, ρ.trace_one]

theorem stageCost_relabelState {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (e : α ≃ β) (ρ : State α) :
    stageCost (relabelState e ρ) = stageCost ρ := by
  unfold stageCost entropy relabelState
  dsimp only
  have hdim : dim β = dim α := Fintype.card_congr e.symm
  have hφ : Continuous (relabelHom e) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    show Continuous fun X : Mat α => relabelHom e X i j
    simp_rw [relabelHom_apply_apply]
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have hcfc : cfc Real.negMulLog (relabelHom e ρ.M) = relabelHom e (cfc Real.negMulLog ρ.M) :=
    (StarAlgHomClass.map_cfc (relabelHom e) Real.negMulLog ρ.M
      (continuousOn_spectrum _ _) hφ ρ.isHermitian.isSelfAdjoint
      (relabelState e ρ).isHermitian.isSelfAdjoint).symm
  have htr : (relabelHom e (cfc Real.negMulLog ρ.M)).trace = (cfc Real.negMulLog ρ.M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, relabelHom_apply_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [hdim, hcfc, htr]

noncomputable def nonBlankPadSeq : (k : ℕ) → State (Fin (2 ^ (k + 1)))
  | 0 => vecState ![1, 0] (by simp [dotProduct, Fin.sum_univ_two])
  | k + 1 => relabelState (stageDoubleEquiv (k + 1)).symm (blankPadState (nonBlankPadSeq k))

/-- **Proposition 6.4 (Non-Blank Potentially Infinite Tower Witness):** Every stage `k` is strictly
finite (`Fin (2 ^ (k + 1))`) with exact constant `stageCost = log 2 > 0`. -/
noncomputable def nonBlankPadTower : PotentiallyInfiniteTower where
  stage k := Fin (2 ^ (k + 1))
  embed k := blankPadEmbed (k + 1)
  embed_injective k := blankPadEmbed_injective (k + 1)
  state k := nonBlankPadSeq k
  compatible k A := by
    show reading (relabelState (stageDoubleEquiv (k + 1)).symm (blankPadState (nonBlankPadSeq k)))
        (blankPadEmbed (k + 1) A) = reading (nonBlankPadSeq k) A
    unfold reading relabelState blankPadEmbed
    simp only [StarAlgHom.comp_apply]
    have htr : (relabelHom (stageDoubleEquiv (k + 1)).symm (blankPadState (nonBlankPadSeq k)).M *
        relabelHom (stageDoubleEquiv (k + 1)).symm (kronOneHom (Fin (2 ^ (k + 1))) (Fin 2) A)).trace =
        ((blankPadState (nonBlankPadSeq k)).M * kronOneHom (Fin (2 ^ (k + 1))) (Fin 2) A).trace := by
      rw [← map_mul]
      simp only [Matrix.trace, Matrix.diag_apply, relabelHom_apply_apply, Equiv.symm_symm]
      exact Fintype.sum_equiv (stageDoubleEquiv (k + 1)) _ _ (fun _ => rfl)
    rw [htr]; exact reading_blankPadState (nonBlankPadSeq k) A

theorem nonBlankPadTower_stageCost : ∀ k : ℕ, stageCost (nonBlankPadSeq k) = Real.log 2
  | 0 => by
    let v : Fin 2 → ℂ := ![1, 0]
    let hv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_two]
    have hpure := vecState_isPure v hv
    obtain ⟨j, hj⟩ := hpure.exists_eigenvalues_eq_single
    have hent : entropy (vecState v hv).M = 0 := by
      rw [entropy_eq_sum (vecState v hv).isHermitian, hj, Finset.sum_eq_single j]
      · simp [Real.negMulLog]
      · intro b _ hbj; simp [Pi.single_eq_of_ne hbj, Real.negMulLog]
      · intro h; exact absurd (Finset.mem_univ j) h
    show stageCost (vecState v hv) = Real.log 2
    unfold stageCost; rw [hent, sub_zero]; simp [dim]
  | k + 1 => by
    show stageCost (relabelState (stageDoubleEquiv (k + 1)).symm (blankPadState (nonBlankPadSeq k))) =
      Real.log 2
    rw [stageCost_relabelState, stageCost_blankPadState, nonBlankPadTower_stageCost k]

/-- Locally blank potentially infinite tower (`traceState` at every finite stage `2^k`). -/
noncomputable def traceStateTower : PotentiallyInfiniteTower where
  stage k := Fin (2 ^ k)
  embed := blankPadEmbed
  embed_injective := blankPadEmbed_injective
  state k := traceState (Fin (2 ^ k))
  compatible k A := by
    unfold reading
    rw [traceState_M, traceState_M, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have htr : (blankPadEmbed k A).trace = (2 : ℂ) * A.trace := by
      unfold blankPadEmbed; rw [StarAlgHom.comp_apply]
      have hrel : (relabelHom (stageDoubleEquiv k).symm (kronOneHom (Fin (2 ^ k)) (Fin 2) A)).trace =
          (kronOneHom (Fin (2 ^ k)) (Fin 2) A).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, relabelHom_apply_apply, Equiv.symm_symm]
        exact Fintype.sum_equiv (stageDoubleEquiv k) _ _ (fun _ => rfl)
      rw [hrel, kronOneHom_apply, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]; ring
    rw [htr]
    simp only [dim, Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [hne]

/-- Unbounded-dimension predicate for a `PotentiallyInfiniteTower`: stage capacities grow past every
finite integer bound `N` (ruling out constant-dimension towers). -/
def PotentiallyInfiniteTower.IsUnbounded (T : PotentiallyInfiniteTower) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < dim (T.stage k)

theorem nonBlankPadTower_unbounded : nonBlankPadTower.IsUnbounded := by
  intro N
  refine ⟨N, ?_⟩
  show N < Fintype.card (Fin (2 ^ (N + 1)))
  rw [Fintype.card_fin]
  calc N < 2 ^ N := Nat.lt_two_pow_self
    _ < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N)

theorem traceStateTower_unbounded : traceStateTower.IsUnbounded := by
  intro N
  refine ⟨N, ?_⟩
  show N < Fintype.card (Fin (2 ^ N))
  rw [Fintype.card_fin]
  exact Nat.lt_two_pow_self

end FoldsLaddersTowers

/-! ## Pillars A & D Extensions: Anchor Levels, Composite Cost Surplus, Composed-Merge Skewness,
Cut-Straddling Invariance, and v2.2 M2 Peripheral-Spectrum Counterexample -/

section FarForceAndFlows

/-- **Theorem 2.5(2) (Mean Anchor Level Equals Cost):** For positive probability weights
`p : ι → ℝ` (`∑ i, p i = 1`) on a finite stage of positive capacity `n > 0`, the mean anchor level
`∑ i, p i * log (n * p i)` equals `log n + ∑ i, p i * log (p i)`. -/
theorem mean_anchor_level_eq_cost {ι : Type*} [Fintype ι] (n : ℝ) (hn : 0 < n)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i * Real.log (n * p i) = Real.log n + ∑ i, p i * Real.log (p i) := by
  have hterm : ∀ i, p i * Real.log (n * p i) = p i * Real.log n + p i * Real.log (p i) := fun i => by
    rw [Real.log_mul hn.ne' (hp i).ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- **Theorem 3.3(4) (Composite Relative-Entropy Cost Positivity — Arithmetic Lemma):** On any
tensor split `c_PQ = c_P + c_Q + I` with nonnegative local costs and strictly positive mutual
information `I > 0`, the composite cost is strictly positive even when `c_P = c_Q = 0`.
*(Scope note: this proves positive composite cost only; it does not imply exterior interaction.)* -/
theorem unscreenable_far_force_surplus_pos (c_P c_Q I : ℝ)
    (hP : 0 ≤ c_P) (hQ : 0 ≤ c_Q) (hI : 0 < I) :
    0 < c_P + c_Q + I := by linarith

/-- **Theorem 5.2(3) (M2 Peripheral-Spectrum Counterexample):** The CPTP, unital,
Hilbert--Schmidt self-adjoint qubit channel `Φ(ρ) = X ρ X` has period-2 oscillation
`|0⟩⟨0| ↔ |1⟩⟨1|` and never converges to its fixed-point conditional expectation `I/2`, proving
that strict complement contraction `r_⊥(Φ) < 1` is required for discrete convergence. -/
theorem pauliX_channel_oscillates_without_converging :
    let X : Mat (Fin 2) := !![0, 1; 1, 0]
    let p0 : Mat (Fin 2) := !![1, 0; 0, 0]
    let p1 : Mat (Fin 2) := !![0, 0; 0, 1]
    X * p0 * X = p1 ∧ X * p1 * X = p0 ∧ p0 ≠ p1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp at h0

/-- **Theorem 5.2(3) (Composed-Merge Skew Orthogonality):** For any Hermitian Hamiltonian `H`
(`Hᴴ = H`) and any matrix `W`, `Re Tr(Wᴴ (-i [H, W])) = 0`, ensuring that the reversible part
`-i [H, ·]` contributes zero to the instantaneous Hilbert--Schmidt decay rate. -/
theorem composed_merge_skew_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H W : Mat ι) (hH : Hᴴ = H) :
    ((Wᴴ * (-Complex.I • (H * W - W * H))).trace).re = 0 := by
  have htr : (Wᴴ * (H * W - W * H)).trace = star ((Wᴴ * (H * W - W * H)).trace) := by
    calc (Wᴴ * (H * W - W * H)).trace
        = (Wᴴ * H * W).trace - (Wᴴ * W * H).trace := by
          rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((Wᴴ * H * W)ᴴ).trace - ((Wᴴ * W * H)ᴴ).trace := by
          have h1 : (Wᴴ * H * W)ᴴ = Wᴴ * H * W := by
            simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
          have h2 : (Wᴴ * W * H)ᴴ = H * (Wᴴ * W) := by
            simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
          rw [h1, h2, Matrix.trace_mul_comm H (Wᴴ * W)]
      _ = ((Wᴴ * H * W - Wᴴ * W * H)ᴴ).trace := by
          rw [Matrix.conjTranspose_sub, Matrix.trace_sub]
      _ = star ((Wᴴ * (H * W - W * H)).trace) := by
          rw [Matrix.trace_conjTranspose, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  have him : ((Wᴴ * (H * W - W * H)).trace).im = 0 := by
    have h := congrArg Complex.im htr
    simp at h
    linarith
  simp [him]

/-- **Theorem 5.5(2) / DiR Theorem 6.3(e) (Decoupled Outside Cannot Detect Local Unitary Flow):**
For any local unitary `U` on `α` (`Uᴴ * U = 1`) and any exterior observable `1 ⊗ B` on `α × β`,
the expectation `Tr(((U ⊗ 1) ρ (U ⊗ 1)ᴴ) (1 ⊗ B))` equals `Tr(ρ (1 ⊗ B))` identically. -/
theorem local_unitary_invisible_to_outside {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Mat α) (hU : Uᴴ * U = 1) (ρ : Mat (α × β)) (B : Mat β) :
    ((Matrix.kroneckerMap (· * ·) U (1 : Mat β) * ρ *
      (Matrix.kroneckerMap (· * ·) U (1 : Mat β))ᴴ) *
      Matrix.kroneckerMap (· * ·) (1 : Mat α) B).trace =
    (ρ * Matrix.kroneckerMap (· * ·) (1 : Mat α) B).trace := by
  let V : Mat (α × β) := Matrix.kroneckerMap (· * ·) U (1 : Mat β)
  let O : Mat (α × β) := Matrix.kroneckerMap (· * ·) (1 : Mat α) B
  have hV_conj : Vᴴ = Matrix.kroneckerMap (· * ·) Uᴴ (1 : Mat β) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [V, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul', mul_comm (star (U k i))]
    by_cases hjl : j = l
    · subst hjl; simp
    · have hlj : l ≠ j := fun h => hjl h.symm
      simp [hjl, hlj]
  have hV_unit : Vᴴ * V = 1 := by
    rw [hV_conj]
    show Matrix.kroneckerMap (· * ·) Uᴴ (1 : Mat β) * Matrix.kroneckerMap (· * ·) U (1 : Mat β) = 1
    rw [← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hcomm : Vᴴ * O = O * Vᴴ := by
    rw [hV_conj]
    show Matrix.kroneckerMap (· * ·) Uᴴ (1 : Mat β) * Matrix.kroneckerMap (· * ·) (1 : Mat α) B =
      Matrix.kroneckerMap (· * ·) (1 : Mat α) B * Matrix.kroneckerMap (· * ·) Uᴴ (1 : Mat β)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  show (V * ρ * Vᴴ * O).trace = (ρ * O).trace
  calc (V * ρ * Vᴴ * O).trace
      = (V * (ρ * (Vᴴ * O))).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (ρ * (O * Vᴴ))).trace := by rw [hcomm]
    _ = ((V * (ρ * O)) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᴴ * (V * (ρ * O))).trace := Matrix.trace_mul_comm _ _
    _ = ((Vᴴ * V) * (ρ * O)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * O).trace := by rw [hV_unit, Matrix.one_mul]

end FarForceAndFlows

end DistinctionsDynamics
