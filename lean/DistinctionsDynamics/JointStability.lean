import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Singular-value and comparison estimates. These are scalar and finite sum
theorems. The identifications with matrix singular systems, the stage
reshaping, and existence of differentiable paths are separate obligations. -/

namespace DistinctionsDynamics.JointStability

open Real Finset

theorem cosh_lower (u : ℝ) : 1 + u^2 ≤ cosh u ^ 2 := by
  have h := (Real.self_le_sinh_iff (x := |u|)).mpr (abs_nonneg _)
  have k := pow_le_pow_left₀ (abs_nonneg u) h 2
  rw [sq_abs, Real.sinh_sq, Real.cosh_abs] at k
  linarith

theorem phase_estimate {a b w : ℝ} (hw : 0 ≤ w)
    (hab : a^2+b^2 = w^2) (u : ℝ) :
    a + |u| * |b| ≤ w*cosh u := by
  have he : (a + |u| * |b|)^2 + (|b|-|u| * a)^2 = (1+u^2)*w^2 := by
    rw [← hab]
    calc
      _ = (1+|u|^2)*(a^2+|b|^2) := by ring
      _ = _ := by rw [sq_abs, sq_abs]
  have hm := mul_le_mul_of_nonneg_right (cosh_lower u) (sq_nonneg w)
  have hpos := mul_nonneg hw (Real.cosh_pos u).le
  have hs : (a + |u| * |b|)^2 ≤ (w*cosh u)^2 := by
    rw [mul_pow, mul_comm (w^2)]
    exact le_trans (by linarith [sq_nonneg (|b|-|u| * a)] :
      (a + |u| * |b|)^2 ≤ (1+u^2)*w^2) hm
  nlinarith [sq_nonneg (a + |u| * |b| - w*cosh u)]

/-- No inverse lower bound on the two positive singular values is used. -/
theorem log_pair {s r w a b : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hw : 0 ≤ w) (hab : a^2+b^2 = w^2) :
    2*s*r*|log s - log r| * |b| ≤ w*(s^2+r^2)-2*s*r*a := by
  have hc : 2*s*r*cosh (log s - log r) = s^2+r^2 := by
    rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hs, Real.exp_log hr]
    field_simp
  have h := mul_le_mul_of_nonneg_left (phase_estimate hw hab (log s-log r))
    (show 0 ≤ 2*s*r by positivity)
  calc
    _ = 2*s*r*(a+|log s-log r| * |b|)-2*s*r*a := by ring
    _ ≤ 2*s*r*(w*cosh (log s-log r))-2*s*r*a := by linarith
    _ = w*(2*s*r*cosh (log s-log r))-2*s*r*a := by ring
    _ = _ := by rw [hc]

/-- A finite overlap estimate. The index sets contain positive singular
values only. Either index type can be empty. -/
theorem sum_log_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ) (r : κ → ℝ) (w a b : ι → κ → ℝ)
    (hs : ∀ i, 0 < s i) (hr : ∀ j, 0 < r j)
    (hw : ∀ i j, 0 ≤ w i j)
    (hab : ∀ i j, (a i j)^2+(b i j)^2 = (w i j)^2)
    (row : ∀ i, ∑ j, w i j ≤ 1) (col : ∀ j, ∑ i, w i j ≤ 1) :
    (∑ i, ∑ j, 2*s i*r j*|log (s i)-log (r j)| * |b i j|) ≤
      (∑ i, s i^2)+(∑ j, r j^2)-(∑ i, ∑ j, 2*s i*r j*a i j) := by
  have hrw : (∑ i, ∑ j, w i j*s i^2) ≤ ∑ i, s i^2 := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    simpa using mul_le_mul_of_nonneg_right (row i) (sq_nonneg (s i))
  have hcl : (∑ i, ∑ j, w i j*r j^2) ≤ ∑ j, r j^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    simpa using mul_le_mul_of_nonneg_right (col j) (sq_nonneg (r j))
  calc
    _ ≤ ∑ i, ∑ j, (w i j*(s i^2+r j^2)-2*s i*r j*a i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        log_pair (hs i) (hr j) (hw i j) (hab i j)
    _ ≤ _ := by
      simp only [mul_add, sum_sub_distrib, sum_add_distrib]
      linarith

/-- Global two-sided differential comparison, independent of a chosen
positive direction for the parameter. -/
theorem stability {u v : ℝ → ℝ} (A : ℝ) (hd : ∀ t, HasDerivAt u (v t) t)
    (h : ∀ t, |v t| ≤ A*u t) (t : ℝ) : u t ≤ exp (A*|t|)*u 0 := by
  have der (a x : ℝ) : HasDerivAt (fun y => exp (a*y)*u y)
      (exp (a*x)*a*u x+exp (a*x)*v x) x := by
    simpa using! (((hasDerivAt_id' x).const_mul a).exp.mul (hd x))
  rcases le_total 0 t with hpos|hneg
  · have ha : Antitone (fun x => exp (-A*x)*u x) := by
      apply antitone_of_deriv_nonpos (fun x => (der (-A) x).differentiableAt)
      intro x
      rw [(der (-A) x).deriv]
      have hx := (abs_le.mp (h x)).2
      nlinarith [mul_le_mul_of_nonneg_left hx (exp_pos (-A*x)).le]
    have he := ha hpos
    simp only [mul_zero, exp_zero, one_mul, neg_mul, Real.exp_neg] at he
    rw [abs_of_nonneg hpos]
    exact (inv_mul_le_iff₀ (exp_pos _)).mp he
  · have ha : Monotone (fun x => exp (A*x)*u x) := by
      apply monotone_of_deriv_nonneg (fun x => (der A x).differentiableAt)
      intro x
      rw [(der A x).deriv]
      have hx := (abs_le.mp (h x)).1
      nlinarith [mul_le_mul_of_nonneg_left hx (exp_pos (A*x)).le]
    have he := ha hneg
    simp only [mul_zero, exp_zero, one_mul] at he
    rw [abs_of_nonpos hneg, mul_neg, Real.exp_neg]
    exact (le_inv_mul_iff₀ (exp_pos _)).mpr he

theorem unique_zero {u v : ℝ → ℝ} (A : ℝ) (hd : ∀ t, HasDerivAt u (v t) t)
    (h : ∀ t, |v t| ≤ A*u t) (hn : ∀ t, 0 ≤ u t)
    (h0 : u 0 = 0) (t : ℝ) : u t = 0 := by
  have ht := stability A hd h t
  rw [h0, mul_zero] at ht
  exact le_antisymm ht (hn t)

end DistinctionsDynamics.JointStability
