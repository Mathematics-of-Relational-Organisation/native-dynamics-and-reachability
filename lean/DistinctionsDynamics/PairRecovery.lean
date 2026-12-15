import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/-! Recover any centered pair matrix from its local commutators.
Matrix units can be read by complex linear extension of Hermitian tests.
The partial-trace hypothesis fixes the otherwise invisible second-site term. -/
namespace DistinctionsDynamics.PairRecovery

open Matrix Finset
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
abbrev Pair (ι κ : Type*) := Matrix (ι × κ) (ι × κ) ℂ

def localUnit (p q : ι) : Pair ι κ :=
  fun i j => if i.1 = p ∧ j.1 = q ∧ i.2 = j.2 then 1 else 0

noncomputable def signal (M : Pair ι κ) (p q : ι) : Pair ι κ :=
  localUnit p q * M - M * localUnit p q

theorem entry (M : Pair ι κ) (p i j : ι) (a b : κ) :
    signal M p i (p,a) (j,b) = M (i,a) (j,b) - if j=i then M (p,a) (p,b) else 0 := by
  rw [signal, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases h : j = i
  · simp [Fintype.sum_prod_type, localUnit, h, ite_mul, mul_ite, ite_and, sum_ite_irrel]
  · simp [Fintype.sum_prod_type, localUnit, h, ite_mul, ite_and, sum_ite_irrel]

def Centered (M : Pair ι κ) : Prop := ∀ a b : κ, ∑ p : ι, M (p,a) (p,b) = 0

theorem recover (M : Pair ι κ) (h : Centered M) (i j : ι) (a b : κ) :
    ∑ p : ι, signal M p i (p,a) (j,b) = Fintype.card ι * M (i,a) (j,b) := by
  simp only [entry, Finset.sum_sub_distrib]
  by_cases hji : j = i <;> simp [hji, h a b, nsmul_eq_mul]

theorem injective [Nonempty ι] (M N : Pair ι κ) (hm : Centered M) (hn : Centered N)
    (hs : ∀ p q, signal M p q = signal N p q) : M = N := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  rw [← recover M hm, ← recover N hn]
  simp only [hs]

end DistinctionsDynamics.PairRecovery
