import DistinctionsCore.Compose
import DistinctionsDynamics.NativeRecordTransfer

/-! # The ready-subspace stabilizer obstruction

A state supported in a projection P is fixed by the unitary reflection 2P-I.
Covariance at this one stabilizer forces a selected generator, or a selected
actual native own density, to commute with P. Finite evolution therefore stays
in P. This is a conditional obstruction to starting a fresh record from a
symmetry-preserving selector; it does not derive a selector or global uniqueness
of a nonlinear continuous evolution.
-/

namespace DistinctionsDynamics.RootSelection

open Matrix DistinctionsCore
open scoped Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reflection is unitary even for P=0 or P=I; it need not be a distinction. -/
def supportReflection (P : Mat ι) : Mat ι := (2 : ℂ) • P - 1

private theorem reflection_hermitian {P : Mat ι} (hP : IsProj P) :
    (supportReflection P).IsHermitian :=
  (hP.isHermitian.smul (by rw [isSelfAdjoint_iff]; simp)).sub Matrix.isHermitian_one

private theorem reflection_square {P : Mat ι} (hP : IsProj P) :
    supportReflection P * supportReflection P = 1 := by
  simp only [supportReflection, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    hP.mul_self, one_mul, mul_one]
  module

def supportUnit {P : Mat ι} (hP : IsProj P) : unitary (Mat ι) :=
  ⟨supportReflection P, by
    rw [Unitary.mem_iff, show star (supportReflection P) = supportReflection P from
      (reflection_hermitian hP).eq]
    exact ⟨reflection_square hP, reflection_square hP⟩⟩

private theorem right_support {P : Mat ι} (hP : IsProj P) (ρ : State ι)
    (hs : P * ρ.M = ρ.M) : ρ.M * P = ρ.M := by
  have h := congrArg Matrix.conjTranspose hs
  simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, ρ.isHermitian.eq] using h

/-- The ready-subspace reflection fixes the complete state, without requiring
purity or a rank-one projection on the complete source/apparatus stage. -/
theorem support_reflection_fixes_state {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) : ρ.conj (supportUnit hP) = ρ := by
  apply State.ext
  change supportReflection P * ρ.M * star (supportReflection P) = ρ.M
  rw [show star (supportReflection P) = supportReflection P from (reflection_hermitian hP).eq]
  have hl : supportReflection P * ρ.M = ρ.M := by
    rw [supportReflection, sub_mul, smul_mul_assoc, hs, one_mul]
    module
  rw [hl, supportReflection, mul_sub, mul_smul_comm, right_support hP ρ hs, mul_one]
  module

/-- Invariance under the actual reflection is exactly commutation with P.
This derives the missing off-block-generator constraint from the symmetry. -/
theorem reflection_fixed_iff_commutes {P : Mat ι} (hP : IsProj P) (K : Mat ι) :
    Ad (supportUnit hP) K = K ↔ Commute P K := by
  constructor
  · intro h
    change supportReflection P * K * star (supportReflection P) = K at h
    rw [show star (supportReflection P) = supportReflection P from
      (reflection_hermitian hP).eq] at h
    have hc := congrArg (fun A : Mat ι => A * supportReflection P) h
    simp only [Matrix.mul_assoc, reflection_square hP, Matrix.mul_one] at hc
    have hKR : Commute K (supportReflection P) := hc.symm
    have h2 := hKR.add_right (Commute.one_right K)
    simp only [supportReflection, sub_add_cancel] at h2
    have hhalf := h2.smul_right (2 : ℂ)⁻¹
    norm_num [smul_smul] at hhalf
    exact hhalf.symm
  · intro h
    rw [Ad_apply]
    apply conj_eq_of_commute (supportUnit hP).2
    exact (h.symm.smul_right (2 : ℂ)).sub_right (Commute.one_right K)

/-- Covariance at a single stabilizer already obstructs off-ready couplings.
The covariance equation is a hypothesis about the supplied selector, not an
assumed commutation or future trajectory. -/
theorem covariant_generator_commutes {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) (choose : State ι → Mat ι)
    (hcov : choose (ρ.conj (supportUnit hP)) = Ad (supportUnit hP) (choose ρ)) :
    Commute P (choose ρ) := by
  apply (reflection_fixed_iff_commutes hP _).mp
  rw [← hcov, support_reflection_fixes_state hP ρ hs]

/-- A unitary commuting with P preserves support in P by direct multiplication. -/
theorem commuting_unitary_preserves_support {P : Mat ι} (ρ : State ι)
    (hs : P * ρ.M = ρ.M) (u : unitary (Mat ι)) (hc : Commute P (u : Mat ι)) :
    P * (ρ.conj u).M = (ρ.conj u).M := by
  change P * ((u : Mat ι) * ρ.M * star (u : Mat ι)) =
    (u : Mat ι) * ρ.M * star (u : Mat ι)
  calc
    P * ((u : Mat ι) * ρ.M * star (u : Mat ι)) =
        (P * (u : Mat ι)) * ρ.M * star (u : Mat ι) := by simp only [Matrix.mul_assoc]
    _ = ((u : Mat ι) * P) * ρ.M * star (u : Mat ι) := by rw [hc.eq]
    _ = (u : Mat ι) * ρ.M * star (u : Mat ι) := by rw [Matrix.mul_assoc _ P, hs]

/-- A Hermitian selected generator satisfying stabilizer covariance cannot
leave the ready subspace at any finite exponential extent. -/
theorem covariant_generator_no_start {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) (choose : State ι → Mat ι)
    (hK : (choose ρ).IsHermitian)
    (hcov : choose (ρ.conj (supportUnit hP)) = Ad (supportUnit hP) (choose ρ)) (t : ℝ) :
    P * (ρ.conj ⟨expI (choose ρ) t, expI_mem_unitary hK t⟩).M =
      (ρ.conj ⟨expI (choose ρ) t, expI_mem_unitary hK t⟩).M :=
  commuting_unitary_preserves_support ρ hs _
    (commute_expI (covariant_generator_commutes hP ρ hs choose hcov) t)

/-- Every observable scalar on the ready subspace has a fixed reading for all
supported states. This covers a complete apparatus observable algebra when the
apparatus factor is in a pure ready state. -/
theorem supported_reading_of_compression {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) {A : Mat ι} {c : ℂ}
    (hA : P * A * P = c • P) : reading ρ A = c := by
  have hr := right_support hP ρ hs
  unfold reading
  calc
    (ρ.M * A).trace = (P * (ρ.M * A)).trace := by rw [← Matrix.mul_assoc, hs]
    _ = ((ρ.M * A) * P).trace := Matrix.trace_mul_comm _ _
    _ = (ρ.M * (P * A * P)).trace := by
      simp only [← Matrix.mul_assoc, hr]
    _ = c := by rw [hA, Matrix.mul_smul, hr, Matrix.trace_smul, ρ.trace_one]; simp

/-- Native no-start needs covariance of the actual selected own density. Its
logarithm and exponential then inherit the required commutation. -/
theorem covariant_native_no_start {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M)
    (choose : State ι → StarSubalgebra ℂ (Mat ι))
    (hcov : ownDensity (choose (ρ.conj (supportUnit hP))) (ρ.conj (supportUnit hP)) =
      Ad (supportUnit hP) (ownDensity (choose ρ) ρ)) (t : ℝ) :
    P * (actState (choose ρ) ρ t).M = (actState (choose ρ) ρ t).M := by
  have hc : Commute P (ownDensity (choose ρ) ρ) :=
    covariant_generator_commutes hP ρ hs (fun σ => ownDensity (choose σ) σ) hcov
  have hk : Commute P (slope (choose ρ) ρ) := (hc.symm.cfc_real Real.log).symm
  exact commuting_unitary_preserves_support ρ hs _ (commute_expI hk t)

/-- Covariance of the selected family supplies the previous own-density
covariance through the inherited DiR own-trace transport theorem. -/
theorem covariant_family_no_start {P : Mat ι} (hP : IsProj P)
    (ρ : State ι) (hs : P * ρ.M = ρ.M)
    (choose : State ι → StarSubalgebra ℂ (Mat ι))
    (hcov : choose (ρ.conj (supportUnit hP)) =
      (choose ρ).map (Ad (supportUnit hP)).toStarAlgHom) (t : ℝ) :
    P * (actState (choose ρ) ρ t).M = (actState (choose ρ) ρ t).M := by
  apply covariant_native_no_start hP ρ hs choose
  rw [hcov, ownDensity_map]

/-- One supplied selection with an arbitrary state-dependent extent. -/
def selectedNative (choose : State ι → StarSubalgebra ℂ (Mat ι))
    (extent : State ι → ℝ) (ρ : State ι) : State ι := actState (choose ρ) ρ (extent ρ)

/-- Recomputing the selector and extent at each finite step does not escape the
obstruction when the local covariance condition holds at each supported input. -/
theorem recomputed_native_no_start {P : Mat ι} (hP : IsProj P)
    (choose : State ι → StarSubalgebra ℂ (Mat ι)) (extent : State ι → ℝ)
    (hcov : ∀ σ : State ι, P * σ.M = σ.M →
      choose (σ.conj (supportUnit hP)) = (choose σ).map (Ad (supportUnit hP)).toStarAlgHom)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) (n : ℕ) :
    P * ((selectedNative choose extent)^[n] ρ).M =
      ((selectedNative choose extent)^[n] ρ).M := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact covariant_family_no_start hP _ ih choose (hcov _ ih) _

/-- Every retained apparatus readout scalar on the ready subspace remains at
its ready value under all of these recomputed finite native selections. -/
theorem recomputed_native_no_record {P : Mat ι} (hP : IsProj P)
    (choose : State ι → StarSubalgebra ℂ (Mat ι)) (extent : State ι → ℝ)
    (hcov : ∀ σ : State ι, P * σ.M = σ.M →
      choose (σ.conj (supportUnit hP)) = (choose σ).map (Ad (supportUnit hP)).toStarAlgHom)
    (ρ : State ι) (hs : P * ρ.M = ρ.M) (n : ℕ)
    {A : Mat ι} {c : ℂ} (hA : P * A * P = c • P) :
    reading ((selectedNative choose extent)^[n] ρ) A = c :=
  supported_reading_of_compression hP _
    (recomputed_native_no_start hP choose extent hcov ρ hs n) hA

section FreshQubit

open NativeRecordTransfer
open scoped BigOperators

def readyScalar (A : Mat Bool) : ℂ := (∑ r, ∑ s, A r s) / 2

def readyProjector : Mat Pair := ready * readyᴴ

/-- Every fresh-register observable has a scalar compression on the whole
source-times-ready subspace; no Hermitian restriction is needed. -/
theorem ready_apparatus_compression (A : Mat Bool) :
    readyᴴ * ((1 : Mat Bool) ⊗ₖ A) * ready = readyScalar A • (1 : Mat Bool) := by
  have hnconj : starRingEnd ℂ normalizer = normalizer := by simp [normalizer]
  have hn2 : normalizer ^ 2 = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [pow_two, normalizer, ← mul_inv, hs]
    norm_num
  ext a b
  cases a <;> cases b <;>
    norm_num [ready, readyScalar, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hnconj] <;>
    ring_nf <;> norm_num [hn2] <;> ring

/-- Equivalent projector form, directly usable with support-preservation
arguments and arbitrary input density matrices. -/
theorem ready_apparatus_sandwich (A : Mat Bool) :
    readyProjector * ((1 : Mat Bool) ⊗ₖ A) * readyProjector =
      readyScalar A • readyProjector := by
  unfold readyProjector
  calc
    ready * readyᴴ * ((1 : Mat Bool) ⊗ₖ A) * (ready * readyᴴ) =
      ready * (readyᴴ * ((1 : Mat Bool) ⊗ₖ A) * ready) * readyᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ready_apparatus_compression]; simp


theorem ready_projector_isProj : IsProj readyProjector :=
  AutonomousProgram.embedding_projection ready ready_isometry

/-- A complete fresh-qubit observable algebra remains at its ready restriction,
for arbitrary source mixtures and coherences, under every finite recomputed
selection satisfying the reflection covariance condition. -/
theorem fresh_qubit_no_record
    (choose : State Pair → StarSubalgebra ℂ (Mat Pair)) (extent : State Pair → ℝ)
    (hcov : ∀ σ : State Pair, readyProjector * σ.M = σ.M →
      choose (σ.conj (supportUnit ready_projector_isProj)) =
        (choose σ).map (Ad (supportUnit ready_projector_isProj)).toStarAlgHom)
    (ρ : State Pair) (hs : readyProjector * ρ.M = ρ.M) (n : ℕ) (A : Mat Bool) :
    reading ((selectedNative choose extent)^[n] ρ) ((1 : Mat Bool) ⊗ₖ A) = readyScalar A :=
  recomputed_native_no_record ready_projector_isProj choose extent hcov ρ hs n
    (ready_apparatus_sandwich A)

end FreshQubit

end

end DistinctionsDynamics.RootSelection
