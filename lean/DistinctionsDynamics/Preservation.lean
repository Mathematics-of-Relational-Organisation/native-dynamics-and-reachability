import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic results for the accompanying research note. This file does not
postulate a dynamics or an occurrence rule. The velocities below are
polynomial expressions in real numbers. The analysis, their interpretation
using D.23, and the constructions of states are separate written arguments.
-/

namespace DoD.PreservationResponse

open Finset

/-- For an antisymmetric scalar transfer, summing over a group leaves
exactly the terms that cross to its complement inside the ambient set. -/
theorem group_balance {ι : Type*} [DecidableEq ι] (U G : Finset ι)
    (h : G ⊆ U) (j : ι → ι → ℝ) (opp : ∀ i k, j i k = -j k i) :
    (∑ i ∈ G, ∑ k ∈ U, j i k) = ∑ i ∈ G, ∑ k ∈ U \ G, j i k := by
  have cancel : (∑ i ∈ G, ∑ k ∈ G, j i k) = 0 := by
    have neg : (∑ i ∈ G, ∑ k ∈ G, j i k) = -(∑ i ∈ G, ∑ k ∈ G, j i k) := by
      calc
        _ = ∑ i ∈ G, ∑ k ∈ G, -j k i :=
          sum_congr rfl fun i _ => sum_congr rfl fun k _ => opp i k
        _ = -(∑ i ∈ G, ∑ k ∈ G, j i k) := by
          simp only [sum_neg_distrib]
          rw [sum_comm]
    linarith
  calc
    _ = ∑ i ∈ G, ((∑ k ∈ U \ G, j i k) + ∑ k ∈ G, j i k) :=
      sum_congr rfl fun i _ => (sum_sdiff h).symm
    _ = _ := by rw [sum_add_distrib, cancel, add_zero]

section Relations
variable {R : Type*} [Ring R]

def bracket (x y : R) : R := x*y - y*x

/-- The commutators of three coherent exchanges agree in cyclic order. -/
theorem cyclic (a b c : R) (ha : a*a = 1) (hb : b*b = 1)
    (hac : a*b*a = c) (hbc : b*a*b = c) :
    bracket b c = bracket a b ∧ bracket c a = bracket a b := by
  constructor
  · unfold bracket
    rw [← hbc, ← mul_assoc b (b*a) b, ← mul_assoc b b a, hb, one_mul,
        mul_assoc (b*a) b b, hb, mul_one]
  · unfold bracket
    rw [← hac, mul_assoc (a*b) a a, ha, mul_one,
        ← mul_assoc a (a*b) a, ← mul_assoc a a b, ha, one_mul]

/-- The double commutator closes on exchange differences. -/
theorem double_bracket (a b c : R) (ha : a*a = 1) (hac : a*b*a = c) :
    bracket (bracket a b) a = (c-b)+(c-b) := by
  unfold bracket
  rw [sub_mul, mul_sub, hac, mul_assoc b a a, ha, mul_one,
      ← mul_assoc a a b, ha, one_mul, ← mul_assoc a b a, hac]
  abel

/-- The generator-side identity for the first exchange. The other two
follow by cyclic relabelling. No assumption about the state is used. -/
theorem response [Algebra ℝ R] (a b c : R) (h : bracket c a = bracket a b)
    (p q r : ℝ) :
    bracket a (p • a + q • b + r • c) = (q-r) • bracket a b := by
  have h' : a*c = c*a - (a*b-b*a) := by
    unfold bracket at h
    rw [← h]
    abel
  simp only [bracket, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    sub_smul, smul_sub, h']
  abel

end Relations

/-- The scalar invariants have zero derivative on the derived vector field. -/
theorem tangent_invariants (x y z p q r t : ℝ) :
    let u := t*(q-r)
    let v := t*(r-p)
    let w := t*(p-q)
    let d := 2*(p*(y-z)+q*(z-x)+r*(x-y))
    u+v+w = 0 ∧ p*u+q*v+r*w = 0 ∧
      2*t*d + 4*(x*u+y*v+z*w) = 0 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Two independently established balances constrain the split. This
identity alone neither selects an interaction nor establishes the balances. -/
theorem split (u v w p q r : ℝ) (hs : u+v+w = 0) (hc : p*u+q*v+r*w = 0) :
    (q-p)*u = (q-r)*(-w) ∧ (q-p)*v = (r-p)*(-w) := by
  constructor
  · linear_combination q * hs - hc
  · linear_combination hc - p * hs


end DoD.PreservationResponse
