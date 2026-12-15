import DistinctionsDynamics.ClockRecovery

/-! # Binary native activation and present-relation nonuniqueness

The mixed-state criterion uses the actual own density. The explicit qubit
example supplies two admissible active families from the same state and X
relation, with equal native calibration and different receiver readings.
-/

namespace DistinctionsDynamics.NativeActivation
open Matrix DistinctionsCore
open scoped BigOperators ComplexOrder MatrixOrder
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem binary_ownDensity_affine (ρ : State D) {g : Mat D} (hg : IsDistinction g) :
    ownDensity (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ =
      (1/2 : ℂ) • 1 + ((likeness ρ g / 2 : ℝ) : ℂ) • g := by
  rw [ownDensity_adjoin_singleton hg]
  simp only [plusProj, smul_add, smul_smul, smul_neg]
  push_cast
  module

theorem binary_ownDensity_commutator (ρ : State D) {g : Mat D} (hg : IsDistinction g) :
    ρ.M * ownDensity (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ -
      ownDensity (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ * ρ.M =
        ((likeness ρ g / 2 : ℝ) : ℂ) • (ρ.M * g-g * ρ.M) := by
  rw [binary_ownDensity_affine ρ hg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_sub]
  module

/-- Exact activity criterion for arbitrary mixed states. Both a biased actual
mean and a noncommuting source relation are required. -/
theorem binary_active_iff (ρ : State D) {g : Mat D} (hg : IsDistinction g) :
    IsReader (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ ↔
      likeness ρ g ≠ 0 ∧ ρ.M * g ≠ g * ρ.M := by
  have hz : ρ.M * ownDensity (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ =
      ownDensity (StarAlgebra.adjoin ℂ ({g} : Set (Mat D))) ρ * ρ.M ↔
      likeness ρ g = 0 ∨ ρ.M * g = g * ρ.M := by
    rw [← sub_eq_zero, binary_ownDensity_commutator ρ hg, smul_eq_zero]
    simp only [Complex.ofReal_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero,
      or_false, sub_eq_zero]
  rw [isReader_iff_not_commute]
  simpa only [not_or] using (not_congr hz)

/-- Commutation with every accessible matrix rules out every contained
native family. The converse needs additional access hypotheses. -/
theorem no_activity_of_access_commutation (ρ : State D) (A : StarSubalgebra ℂ (Mat D))
    (hcomm : ∀ X ∈ A, Commute ρ.M X) (F : StarSubalgebra ℂ (Mat D)) (hF : F ≤ A) :
    ¬ IsReader F ρ :=
  not_isReader_of_commute (hcomm _ (hF (ownDensity_mem F ρ)))

section Qubit

def scale : ℝ := (Real.sqrt 2)⁻¹
def X : Mat (Fin 2) := !![0,1;1,0]
def Y : Mat (Fin 2) := !![0,-Complex.I;Complex.I,0]
def Z : Mat (Fin 2) := !![1,0;0,-1]

private theorem scale_sq : scale^2 = (1/2 : ℝ) := by
  rw [scale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem scale_bounds : 0 < scale ∧ scale < 1 := by
  have hs : 1 < Real.sqrt 2 := by
    have hp := Real.sqrt_nonneg (2 : ℝ)
    have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr hs⟩

def source : State (Fin 2) where
  M := Matrix.diagonal ![(3/4 : ℂ), 1/4]
  posSemidef := Matrix.PosSemidef.diagonal (by
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff])
  trace_one := by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

def candidate (positive : Bool) : Mat (Fin 2) :=
  (scale : ℂ) • (Z + (if positive then (1 : ℂ) else -1) • Y)

def recovered (positive : Bool) : Mat (Fin 2) :=
  (1/2 : ℂ) • 1 + (if positive then (1/4 : ℂ) else -1/4) • Y

def receiver : Mat (Fin 2) := (1/2 : ℂ) • (1+Y)

theorem receiver_projection : IsProj receiver := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [receiver, Y, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [receiver, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      ring_nf <;> norm_num

theorem receiver_effect : receiver.PosSemidef ∧ (1-receiver).PosSemidef :=
  ⟨receiver_projection.posSemidef,
    (IsProj.one.sub receiver_projection (Matrix.one_mul receiver)).posSemidef⟩

theorem candidate_hermitian (positive : Bool) : (candidate positive).IsHermitian := by
  ext i j
  cases positive <;> fin_cases i <;> fin_cases j <;>
    simp [candidate, Z, Y, Matrix.conjTranspose_apply]

theorem candidate_involution (positive : Bool) : candidate positive * candidate positive = 1 := by
  have hs : (scale : ℂ)^2 = (1/2 : ℂ) := by
    rw [← Complex.ofReal_pow, scale_sq]
    norm_num
  ext i j
  cases positive <;> fin_cases i <;> fin_cases j <;>
    norm_num [candidate, Z, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring_nf <;> norm_num [hs]

theorem candidate_mean (positive : Bool) : likeness source (candidate positive) = scale/2 := by
  cases positive <;> norm_num [likeness, reading, source, candidate, Z, Y,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem candidate_distinction (positive : Bool) : IsDistinction (candidate positive) := by
  apply ClockRecovery.distinction_of_involution_and_mean
    (candidate_hermitian positive) (candidate_involution positive) source
  rw [candidate_mean]
  constructor <;> linarith [scale_bounds.1, scale_bounds.2]

theorem candidate_endpoint (positive : Bool) :
    candidate positive * source.M * candidate positive = recovered positive := by
  have hs : (scale : ℂ)^2 = (1/2 : ℂ) := by
    rw [← Complex.ofReal_pow, scale_sq]
    norm_num
  ext i j
  cases positive <;> fin_cases i <;> fin_cases j <;>
    norm_num [candidate, recovered, source, Z, Y, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> norm_num [hs] <;> ring

theorem actual_native_endpoints (positive : Bool) :
    (actState (StarAlgebra.adjoin ℂ ({candidate positive} : Set (Mat (Fin 2))))
      source (NativeRecordTransfer.reflectionExtent (scale/2))).M = recovered positive := by
  rw [NativeRecordTransfer.native_reflection_of_likeness (candidate_distinction positive)
    source (by linarith [scale_bounds.1]) (by linarith [scale_bounds.2]) (candidate_mean positive)]
  exact candidate_endpoint positive

theorem endpoint_receiver_readings (positive : Bool) :
    (recovered positive * receiver).trace = if positive then (3/4 : ℂ) else 1/4 := by
  cases positive <;> norm_num [recovered, receiver, Y, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> norm_num

theorem actual_native_receiver_readings (positive : Bool) :
    reading (actState (StarAlgebra.adjoin ℂ ({candidate positive} : Set (Mat (Fin 2))))
      source (NativeRecordTransfer.reflectionExtent (scale/2))) receiver =
        if positive then (3/4 : ℂ) else 1/4 := by
  rw [reading, actual_native_endpoints]
  exact endpoint_receiver_readings positive

theorem candidates_active (positive : Bool) :
    IsReader (StarAlgebra.adjoin ℂ ({candidate positive} : Set (Mat (Fin 2)))) source := by
  refine ⟨NativeRecordTransfer.reflectionExtent (scale/2), ?_⟩
  rw [actual_native_endpoints]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  cases positive <;> norm_num [recovered, Y, source, Matrix.one_apply] at h00

theorem candidate_ownCosts_equal :
    ownCost (StarAlgebra.adjoin ℂ ({candidate true} : Set (Mat (Fin 2)))) source =
      ownCost (StarAlgebra.adjoin ℂ ({candidate false} : Set (Mat (Fin 2)))) source := by
  rw [ownCost_adjoin_singleton (candidate_distinction true),
    ownCost_adjoin_singleton (candidate_distinction false), candidate_mean, candidate_mean]

theorem source_Z_identity : Z = (4 : ℂ) • source.M - (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z, source, Matrix.one_apply]

theorem present_relation_Y_identity :
    Y = (-2*Complex.I) • (source.M * X-X * source.M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Y, source, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Access to the complete density matrix is an explicit algebra hypothesis.
The source existing as a state does not itself supply this access. -/
theorem candidates_mem_of_present_access (A : StarSubalgebra ℂ (Mat (Fin 2)))
    (hρ : source.M ∈ A) (hX : X ∈ A) (positive : Bool) : candidate positive ∈ A := by
  have hZ : Z ∈ A := by
    rw [source_Z_identity]
    exact A.sub_mem (A.smul_mem hρ 4) (A.smul_mem A.one_mem 2)
  have hY : Y ∈ A := by
    rw [present_relation_Y_identity]
    exact A.smul_mem (A.sub_mem (A.mul_mem hρ hX) (A.mul_mem hX hρ)) _
  exact A.smul_mem (A.add_mem hZ (A.smul_mem hY _)) _

theorem present_relation_noncommutes : source.M * X ≠ X * source.M := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [X, source, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01

end Qubit
end
end DistinctionsDynamics.NativeActivation
