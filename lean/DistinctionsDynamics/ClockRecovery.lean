import DistinctionsDynamics.NativeRecordTransfer

/-! # Controlled Householder recovery and its actual native realization

Each local reflector is derived from normalized input/target vectors and their
real overlap. Explicit controlled blocks preserve the coherent record algebra.
The full unread-state mean, rather than independently normalized branch means,
determines the supplied native reflection extent. No complete repeated-clock
protocol or restoration of discarded source coherences is assumed here.
-/

namespace DistinctionsDynamics.ClockRecovery
open Matrix DistinctionsCore
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

def compilerReflection (s v : D → ℂ) (β : ℝ) : Mat D :=
  1 - (1 / (1 - (β : ℂ))) • Matrix.vecMulVec (s - v) (star (s - v))

omit [DecidableEq D] in
private theorem compiler_reverse_overlap {s v : D → ℂ} {β : ℝ}
    (hvs : star v ⬝ᵥ s = (β : ℂ)) : star s ⬝ᵥ v = (β : ℂ) := by
  rw [Matrix.star_dotProduct, hvs]
  simp

omit [DecidableEq D] in
theorem compiler_difference_norm {s v : D → ℂ} {β : ℝ}
    (hs : star s ⬝ᵥ s = 1) (hv : star v ⬝ᵥ v = 1)
    (hvs : star v ⬝ᵥ s = (β : ℂ)) :
    star (s - v) ⬝ᵥ (s - v) = 2 * (1 - (β : ℂ)) := by
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hs, hv, hvs, compiler_reverse_overlap hvs]
  ring

theorem compilerReflection_hermitian (s v : D → ℂ) (β : ℝ) :
    (compilerReflection s v β).IsHermitian := by
  unfold compilerReflection
  refine Matrix.isHermitian_one.sub ?_
  refine IsSelfAdjoint.smul ?_ (isHermitian_vecMulVec_self_star (s - v))
  simp [isSelfAdjoint_iff]

theorem compilerReflection_involution {s v : D → ℂ} {β : ℝ}
    (hs : star s ⬝ᵥ s = 1) (hv : star v ⬝ᵥ v = 1)
    (hvs : star v ⬝ᵥ s = (β : ℂ)) (hβ : β ≠ 1) :
    compilerReflection s v β * compilerReflection s v β = 1 := by
  have hb : (1 : ℂ) - (β : ℂ) ≠ 0 := by
    intro h
    have heq : (β : ℂ) = 1 := (sub_eq_zero.mp h).symm
    apply hβ
    exact_mod_cast heq
  let P := Matrix.vecMulVec (s - v) (star (s - v))
  have hP : P * P = (2 * (1 - (β : ℂ))) • P := by
    dsimp only [P]
    rw [Matrix.vecMulVec_mul_vecMulVec, compiler_difference_norm hs hv hvs, Matrix.vecMulVec_smul]
  unfold compilerReflection
  change (1 - (1 / (1 - (β : ℂ))) • P) * (1 - (1 / (1 - (β : ℂ))) • P) = 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
  have hc : (1 / (1 - (β : ℂ))) * (2 * (1 - (β : ℂ))) = 2 := by field_simp
  rw [hc]
  module

theorem compilerReflection_transports {s v : D → ℂ} {β : ℝ}
    (hs : star s ⬝ᵥ s = 1) (hvs : star v ⬝ᵥ s = (β : ℂ)) (hβ : β ≠ 1) :
    compilerReflection s v β *ᵥ s = v := by
  have hb : (1 : ℂ) - (β : ℂ) ≠ 0 := by
    intro h
    have heq : (β : ℂ) = 1 := (sub_eq_zero.mp h).symm
    apply hβ
    exact_mod_cast heq
  have hds : star (s - v) ⬝ᵥ s = 1 - (β : ℂ) := by rw [star_sub, sub_dotProduct, hs, hvs]
  unfold compilerReflection
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    hds, op_smul_eq_smul, smul_smul, one_div_mul_cancel hb, one_smul, sub_sub_cancel]

theorem compilerReflection_distinction {s v : D → ℂ} {β : ℝ}
    (hs : star s ⬝ᵥ s = 1) (hv : star v ⬝ᵥ v = 1)
    (hvs : star v ⬝ᵥ s = (β : ℂ)) (hb0 : -1 < β) (hb1 : β < 1) :
    IsDistinction (compilerReflection s v β) := by
  have ht := compilerReflection_transports hs hvs (ne_of_lt hb1)
  refine ⟨compilerReflection_hermitian s v β,
    compilerReflection_involution hs hv hvs (ne_of_lt hb1), ?_, ?_⟩
  · intro h
    rw [h, Matrix.one_mulVec] at ht
    have hh : (β : ℂ) = 1 := by rw [← hvs, ← ht, hs]
    have hr : β = 1 := by exact_mod_cast hh
    linarith
  · intro h
    rw [h, Matrix.neg_mulVec, Matrix.one_mulVec] at ht
    have hh : (β : ℂ) = -1 := by rw [← hvs, ← ht, star_neg, neg_dotProduct, hs]
    have hr : β = -1 := by exact_mod_cast hh
    linarith


/-- If both compilation vectors lie in a projected active sector, the explicit
reflection preserves that sector and is exactly the identity on its complement. -/
theorem compilerReflection_active_sector (s v : D → ℂ) (β : ℝ) {P : Mat D}
    (hP : IsProj P) (hsP : P *ᵥ s = s) (hvP : P *ᵥ v = v) :
    Commute P (compilerReflection s v β) ∧
      compilerReflection s v β * (1 - P) = 1 - P := by
  let Q := Matrix.vecMulVec (s - v) (star (s - v))
  have hQ : Q.IsHermitian := isHermitian_vecMulVec_self_star (s - v)
  have hPQ : P * Q = Q := by
    dsimp only [Q]
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_sub, hsP, hvP]
  have hQP : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, hQ.eq] using
      congrArg Matrix.conjTranspose hPQ
  constructor
  · change P * (1 - (1 / (1 - (β : ℂ))) • Q) =
      (1 - (1 / (1 - (β : ℂ))) • Q) * P
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hPQ, hQP]
  · change (1 - (1 / (1 - (β : ℂ))) • Q) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_one, hQP, sub_self, smul_zero, sub_zero]

section Mean

variable {B : Type*} [Fintype B] [DecidableEq B]

def nativeDiagonalMean (σ : State B) (β : B → ℝ) : ℝ :=
  ∑ b, (σ.M b b).re * β b

/-- Strict native mean bounds follow from actual state positivity and trace,
with one genuinely occupied nontrivial branch. No independent probability
weights are assumed. Other occupied branches may have beta exactly one. -/
theorem nativeDiagonalMean_bounds (σ : State B) (β : B → ℝ)
    (hβ : ∀ b, 0 < β b ∧ β b ≤ 1)
    (hstrict : ∃ b, 0 < (σ.M b b).re ∧ β b < 1) :
    0 < nativeDiagonalMean σ β ∧ nativeDiagonalMean σ β < 1 := by
  have hw : ∀ b, 0 ≤ (σ.M b b).re := by
    intro b
    exact (Complex.nonneg_iff.mp (σ.posSemidef.diag_nonneg (i := b))).1
  have hsum : ∑ b, (σ.M b b).re = 1 := by
    have ht := congrArg Complex.re σ.trace_one
    simpa [Matrix.trace, Matrix.diag] using ht
  obtain ⟨b₀, hb₀, hβ₀⟩ := hstrict
  have hm : 0 < nativeDiagonalMean σ β := by
    apply Finset.sum_pos'
    · intro b _
      exact mul_nonneg (hw b) (hβ b).1.le
    · exact ⟨b₀, Finset.mem_univ _, mul_pos hb₀ (hβ b₀).1⟩
  have hgap : 0 < ∑ b, (σ.M b b).re * (1 - β b) := by
    apply Finset.sum_pos'
    · intro b _
      exact mul_nonneg (hw b) (sub_nonneg.mpr (hβ b).2)
    · exact ⟨b₀, Finset.mem_univ _, mul_pos hb₀ (sub_pos.mpr hβ₀)⟩
  have htotal : nativeDiagonalMean σ β + ∑ b, (σ.M b b).re * (1 - β b) = 1 := by
    rw [nativeDiagonalMean, ← Finset.sum_add_distrib]
    calc
      ∑ b, ((σ.M b b).re * β b + (σ.M b b).re * (1 - β b)) =
          ∑ b, (σ.M b b).re := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 1 := hsum
  exact ⟨hm, by linarith⟩

/-- A Hermitian involution with an actual strictly intermediate positive mean
cannot be either scalar involution, so it is a genuine DiR distinction. -/
theorem distinction_of_involution_and_mean {G : Mat B} (hG : G.IsHermitian)
    (hGG : G * G = 1) (ρ : State B)
    (hmean : 0 < likeness ρ G ∧ likeness ρ G < 1) : IsDistinction G := by
  refine ⟨hG, hGG, ?_, ?_⟩
  · intro h
    have hm := hmean.2
    simp [h, likeness, reading_one] at hm
  · intro h
    have hm := hmean.1
    norm_num [h, likeness, reading, Matrix.trace_neg, ρ.trace_one] at hm


end Mean

section Controlled

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- An explicit controlled matrix, diagonal only in the recorded branch index. -/
def controlled (H : B → Mat D) : Mat (B × D) := fun x y =>
  if x.1 = y.1 then H x.1 x.2 y.2 else 0

/-- Embed any complete coefficient state into the recorded branch/work space. -/
def branchEmbedding (s : B → D → ℂ) : Matrix (B × D) B ℂ := fun x b =>
  if x.1 = b then s b x.2 else 0

private theorem controlled_hermitian (H : B → Mat D) (hH : ∀ b, (H b).IsHermitian) :
    (controlled H).IsHermitian := by
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases h : b = c
  · subst c
    simpa [controlled, Matrix.conjTranspose_apply] using congrFun (congrFun (hH b).eq i) j
  · simp [controlled, Matrix.conjTranspose_apply, h, Ne.symm h]

private theorem controlled_mul (H K : B → Mat D) :
    controlled H * controlled K = controlled (fun b => H b * K b) := by
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases h : b = c
  · subst c
    simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul]
  · simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul, h]

private theorem controlled_one : controlled (fun _ : B => (1 : Mat D)) = 1 := by
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases h : b = c <;> simp [controlled, Matrix.one_apply, h]

private theorem controlled_embedding (H : B → Mat D) (s : B → D → ℂ) :
    controlled H * branchEmbedding s = branchEmbedding (fun b => H b *ᵥ s b) := by
  ext ⟨b, i⟩ c
  by_cases h : b = c
  · subst c
    simp [controlled, branchEmbedding, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, mul_ite, ite_mul]
  · simp [controlled, branchEmbedding, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, h]

omit [DecidableEq D] in
private theorem branch_cross (s v : B → D → ℂ) :
    (branchEmbedding s)ᴴ * branchEmbedding v =
      Matrix.diagonal (fun b => star (s b) ⬝ᵥ v b) := by
  ext b c
  by_cases h : b = c
  · subst c
    simp [branchEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul, dotProduct]
  · simp [branchEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul, h, Ne.symm h]

omit [DecidableEq D] in
theorem branchEmbedding_isometry (s : B → D → ℂ) (hs : ∀ b, star (s b) ⬝ᵥ s b = 1) :
    (branchEmbedding s)ᴴ * branchEmbedding s = 1 := by
  rw [branch_cross]
  simp only [hs, Matrix.diagonal_one]

/-- Every diagonal record observable commutes with every controlled recovery.
This includes arbitrary joint history projectors and not merely single bits. -/
theorem controlled_preserves_records (H : B → Mat D) (f : B → ℂ) :
    Commute (controlled H) (Matrix.diagonal (fun x : B × D => f x.1)) := by
  change controlled H * Matrix.diagonal _ = Matrix.diagonal _ * controlled H
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases h : b = c
  · subst c
    simp [controlled, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [controlled, Matrix.mul_diagonal, Matrix.diagonal_mul, h]

def compiledRecovery (s v : B → D → ℂ) (β : B → ℝ) : Mat (B × D) :=
  controlled (fun b => compilerReflection (s b) (v b) (β b))

/-- Identity sectors may accompany the active Householders. All transport and
calibration statements are derived from the explicitly constructed blocks. -/
theorem controlled_compiler (s v : B → D → ℂ) (β : B → ℝ)
    (hs : ∀ b, star (s b) ⬝ᵥ s b = 1) (hv : ∀ b, star (v b) ⬝ᵥ v b = 1)
    (hoverlap : ∀ b, star (v b) ⬝ᵥ s b = (β b : ℂ))
    (hcases : ∀ b, β b ≠ 1 ∨ s b = v b) :
    (compiledRecovery s v β).IsHermitian ∧
      compiledRecovery s v β * compiledRecovery s v β = 1 ∧
      compiledRecovery s v β * branchEmbedding s = branchEmbedding v ∧
      (branchEmbedding s)ᴴ * compiledRecovery s v β * branchEmbedding s =
        Matrix.diagonal (fun b => (β b : ℂ)) := by
  have htransport : ∀ b, compilerReflection (s b) (v b) (β b) *ᵥ s b = v b := by
    intro b
    rcases hcases b with hb | hb
    · exact compilerReflection_transports (hs b) (hoverlap b) hb
    · simp [compilerReflection, hb]
  have hinvolution : ∀ b, compilerReflection (s b) (v b) (β b) *
      compilerReflection (s b) (v b) (β b) = 1 := by
    intro b
    rcases hcases b with hb | hb
    · exact compilerReflection_involution (hs b) (hv b) (hoverlap b) hb
    · simp [compilerReflection, hb]
  have hmap : compiledRecovery s v β * branchEmbedding s = branchEmbedding v := by
    rw [compiledRecovery, controlled_embedding]
    simp only [htransport]
  refine ⟨controlled_hermitian _ (fun b => compilerReflection_hermitian _ _ _), ?_, hmap, ?_⟩
  · rw [compiledRecovery, controlled_mul]
    simpa only [hinvolution] using (controlled_one (B := B) (D := D))
  · rw [Matrix.mul_assoc, hmap, branch_cross]
    congr 1
    funext b
    exact compiler_reverse_overlap (hoverlap b)

def recordedState (s : B → D → ℂ) (hs : ∀ b, star (s b) ⬝ᵥ s b = 1)
    (σ : State B) : State (B × D) :=
  AutonomousProgram.embeddedState (branchEmbedding s) (branchEmbedding_isometry s hs) σ

private theorem recordedState_reading (s : B → D → ℂ)
    (hs : ∀ b, star (s b) ⬝ᵥ s b = 1) (σ : State B) (G : Mat (B × D)) :
    reading (recordedState s hs σ) G =
      reading σ ((branchEmbedding s)ᴴ * G * branchEmbedding s) := by
  unfold reading recordedState AutonomousProgram.embeddedState
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (branchEmbedding s)]
  simp only [Matrix.mul_assoc]

/-- The recovery's native mean is computed from the whole unread state. Each
branch contributes its actual diagonal mass times its Householder overlap. -/
theorem compiled_recovery_mean (s v : B → D → ℂ) (β : B → ℝ)
    (hs : ∀ b, star (s b) ⬝ᵥ s b = 1) (hv : ∀ b, star (v b) ⬝ᵥ v b = 1)
    (hoverlap : ∀ b, star (v b) ⬝ᵥ s b = (β b : ℂ))
    (hcases : ∀ b, β b ≠ 1 ∨ s b = v b) (σ : State B) :
    likeness (recordedState s hs σ) (compiledRecovery s v β) = nativeDiagonalMean σ β := by
  rw [likeness, recordedState_reading,
    (controlled_compiler s v β hs hv hoverlap hcases).2.2.2]
  simp [reading, Matrix.trace, Matrix.diag, nativeDiagonalMean]

/-- Actual native recovery of arbitrary mixed coefficient states, with one
global extent derived from the unread mean. Diagonal record observables are
protected at every extent, not just at the calibrated endpoint. -/
theorem native_controlled_recovery (s v : B → D → ℂ) (β : B → ℝ)
    (hs : ∀ b, star (s b) ⬝ᵥ s b = 1) (hv : ∀ b, star (v b) ⬝ᵥ v b = 1)
    (hoverlap : ∀ b, star (v b) ⬝ᵥ s b = (β b : ℂ))
    (hcases : ∀ b, β b ≠ 1 ∨ s b = v b) (σ : State B)
    (hβ : ∀ b, 0 < β b ∧ β b ≤ 1)
    (hstrict : ∃ b, 0 < (σ.M b b).re ∧ β b < 1) :
    actState (StarAlgebra.adjoin ℂ ({compiledRecovery s v β} : Set (Mat (B × D))))
      (recordedState s hs σ) (NativeRecordTransfer.reflectionExtent (nativeDiagonalMean σ β)) =
        recordedState v hv σ ∧
      ∀ (τ : State (B × D)) (f : B → ℂ) (t : ℝ),
        reading (actState
          (StarAlgebra.adjoin ℂ ({compiledRecovery s v β} : Set (Mat (B × D)))) τ t)
          (Matrix.diagonal (fun x : B × D => f x.1)) =
        reading τ (Matrix.diagonal (fun x : B × D => f x.1)) := by
  have hc := controlled_compiler s v β hs hv hoverlap hcases
  have hm := nativeDiagonalMean_bounds σ β hβ hstrict
  have hmean := compiled_recovery_mean s v β hs hv hoverlap hcases σ
  have hg : IsDistinction (compiledRecovery s v β) :=
    distinction_of_involution_and_mean hc.1 hc.2.1 (recordedState s hs σ) (by rwa [hmean])
  constructor
  · apply State.ext
    rw [NativeRecordTransfer.native_reflection_of_likeness hg _ hm.1 hm.2 hmean]
    change compiledRecovery s v β *
      (branchEmbedding s * σ.M * (branchEmbedding s)ᴴ) * compiledRecovery s v β =
      branchEmbedding v * σ.M * (branchEmbedding v)ᴴ
    have ht : (branchEmbedding s)ᴴ * compiledRecovery s v β = (branchEmbedding v)ᴴ := by
      have h := congrArg Matrix.conjTranspose hc.2.2.1
      simpa only [Matrix.conjTranspose_mul, hc.1.eq] using h
    calc
      compiledRecovery s v β * (branchEmbedding s * σ.M * (branchEmbedding s)ᴴ) *
          compiledRecovery s v β =
        (compiledRecovery s v β * branchEmbedding s) * σ.M *
          ((branchEmbedding s)ᴴ * compiledRecovery s v β) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc.2.2.1, ht]
  · intro τ f t
    exact NativeRecordTransfer.native_binary_protects_commuting_reading hg
      (controlled_preserves_records _ f).symm τ t

open scoped Kronecker in
/-- When all active branches have the same target, the work state is exactly
reset and the complete coefficient density appears in the record factor. -/
theorem common_target_reset (v : D → ℂ) (hv : star v ⬝ᵥ v = 1) (σ : State B) :
    (recordedState (fun _ : B => v) (fun _ => hv) σ).M =
      σ.M ⊗ₖ (vecState v hv).M := by
  ext ⟨b, i⟩ ⟨c, j⟩
  simp [recordedState, AutonomousProgram.embeddedState, branchEmbedding, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    vecState_M, Matrix.vecMulVec_apply, apply_ite, ite_mul]
  ring

end Controlled

end

end DistinctionsDynamics.ClockRecovery
