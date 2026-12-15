import Distinctions.FiniteStageDynamics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! Differentiation of matrix lifts for the actual DiR commutator field.
There is no assumption of differentiability or continuity of the generator. -/
namespace DistinctionsDynamics.RootLift
open DistinctionsCore Distinctions Distinctions.FoundationFlow Distinctions.LocalState
open Distinctions.FiniteStageDynamics Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y : ℝ → Mat ι} {t : ℝ} {K : Mat ι}

theorem product (hx : HasDerivAt X (commutatorField K (X t)) t)
    (hy : HasDerivAt Y (commutatorField K (Y t)) t) :
    HasDerivAt (fun s => X s * Y s) (commutatorField K (X t * Y t)) t := by
  have he : commutatorField K (X t * Y t) =
      commutatorField K (X t) * Y t + X t * commutatorField K (Y t) := by
    simp only [commutatorField, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, smul_sub]
    abel
  rw [he]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun s => (X s * Y s) i j)
    ((commutatorField K (X t) * Y t + X t * commutatorField K (Y t)) i j) t
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  have a : HasDerivAt (fun s => X s i k) (commutatorField K (X t) i k) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hx i) k
  have b : HasDerivAt (fun s => Y s k j) (commutatorField K (Y t) k j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hy k) j
  exact a.mul b

theorem powers (hx : HasDerivAt X (commutatorField K (X t)) t) (m : ℕ) :
    HasDerivAt (fun s => (X s)^m) (commutatorField K (X t ^ m)) t := by
  induction m with
  | zero =>
    simp only [pow_zero, commutatorField, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero]
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hasDerivAt_const t ((1 : Mat ι) i j)
  | succ m ih =>
    simp only [pow_succ]
    exact product ih hx

theorem polynomial (hx : HasDerivAt X (commutatorField K (X t)) t)
    (c : ℕ → ℂ) (S : Finset ℕ) :
    HasDerivAt (fun s => ∑ m ∈ S, c m • (X s)^m)
      (commutatorField K (∑ m ∈ S, c m • (X t)^m)) t := by
  have hj : commutatorField K (∑ m ∈ S, c m • (X t)^m) =
      ∑ m ∈ S, c m • commutatorField K (X t ^ m) := by
    simp only [commutatorField, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, ← Finset.sum_sub_distrib, Finset.smul_sum, smul_sub]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_comm Complex.I (c m), smul_comm Complex.I (c m)]
  rw [hj]
  exact HasDerivAt.fun_sum fun m _ => (powers hx m).const_smul (c m)

variable {n : ℕ} {M : StarSubalgebra ℂ (Mat ι)} {γ : ℝ → Density M}
    {N : Fin n → StarSubalgebra ℂ (Mat ι)} {w : Fin n → ℝ} {s : Set ℝ}

/-- A fixed interpolating polynomial for the positive root transports
the density derivative even at a singular matrix. -/
theorem lift (hγ : IsStageJointActOn M N w γ s)
    (ht : t ∈ s) (c : ℕ → ℂ) (S : Finset ℕ)
    (hroot : ∀ v, X v = ∑ m ∈ S, c m • (γ v).M^m) :
    HasDerivAt X (commutatorField (jointGenerator M N w (γ t)) (X t)) t := by
  rw [funext hroot]
  exact polynomial (X:=fun v => (γ v).M) (hγ t ht) c S

/-- In the opposite direction squaring a lifted solution suffices. -/
theorem descend (hsq : ∀ t, (γ t).M = X t * X t)
    (hd : ∀ t ∈ s, HasDerivAt X (commutatorField (jointGenerator M N w (γ t)) (X t)) t) :
    IsStageJointActOn M N w γ s := by
  intro v hv
  simp only [stageField, hsq]
  exact product (hd v hv) (hd v hv)


/-- All block power sums have zero derivative. The test can be any
matrix commuting with the generator at the comparison point. -/
theorem moment_deriv (hx : HasDerivAt X (commutatorField K (X t)) t)
    (Z : Mat ι) (hz : Z*K=K*Z) (m : ℕ) :
    HasDerivAt (fun v => Matrix.trace (Z * X v^m)) 0 t := by
  let L := (Matrix.traceLinearMap ι ℝ ℂ).comp (LinearMap.mulLeft ℝ Z)
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (powers hx m)
  change HasDerivAt (fun v => Matrix.trace (Z * X v^m))
    (Matrix.trace (Z * commutatorField K (X t ^ m))) t at h
  have he : Matrix.trace (Z * commutatorField K (X t ^ m)) = 0 := by
    rw [commutatorField, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc, hz, Matrix.mul_assoc, Matrix.trace_mul_comm K, Matrix.mul_assoc,
      sub_self, smul_zero]
  rwa [he] at h

/-- In particular each central block of a global DiR trajectory has
constant power sums, without a marginal rank restriction. -/
theorem block_moments (hγ : IsStageJointActOn M N w γ Set.univ)
    (hin : ∀ j, N j ≤ M) (Z : Mat ι) (hz : ∀ A ∈ M, Z*A=A*Z) (m : ℕ) (u v : ℝ) :
    Matrix.trace (Z * (γ u).M ^ m) = Matrix.trace (Z * (γ v).M ^ m) := by
  let f := fun r => Matrix.trace (Z * (γ r).M ^ m)
  have h (r : ℝ) : HasDerivAt f 0 r := by
    exact moment_deriv (X:=fun s => (γ s).M) (hγ r (Set.mem_univ r)) Z
      (hz _ (jointGenerator_mem M N w hin (γ r))) m
  exact is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) u v

end DistinctionsDynamics.RootLift
