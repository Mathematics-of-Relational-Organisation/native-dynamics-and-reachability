import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Scalar part of the separation proof. All inequalities needed from the
analytic model are explicit hypotheses. No dynamical axiom is introduced.
-/
namespace DoD.RelationalPrediction

/-- The squared radius in the three-link calculation is constant to first order. -/
theorem radius (a b c t p q r : ℝ) :
    let da := t*(q-r)
    let db := t*(r-p)
    let dc := t*(p-q)
    let dt := 2*(p*(b-c)+q*(c-a)+r*(a-b))
    2*(a*da+b*db+c*dc)+t*dt = 0 := by
  dsimp
  ring

/-- Lower bound for the two cross terms when the full squared sum is at least R. -/
theorem cross_inequality {x y z R : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : R ≤ x+y+z) :
    (y+z)*(R-(y+z)) ≤ x*y+x*z+y*z := by
  nlinarith [mul_nonneg (add_nonneg hy hz) (sub_nonneg.mpr hs), mul_nonneg hy hz]

/-- A continuous function cannot move between the two allowed intervals. -/
theorem barrier (f : ℝ → ℝ) (hf : Continuous f) {R u : ℝ}
    (hu : 2*u < R) (hstart : f 0 < R/2)
    (h : ∀ t : ℝ, f t*(R-f t) ≤ u*(R-u)) (t : ℝ) : f t ≤ u := by
  have small : f t < R/2 := by
    by_contra! ht
    have mid : ∃ s, f s = R/2 := by
      rcases le_total 0 t with h0 | h0
      · obtain ⟨s, _, he⟩ := intermediate_value_Icc h0 hf.continuousOn
          (show R/2 ∈ Set.Icc (f 0) (f t) from ⟨hstart.le, ht⟩)
        exact ⟨s, he⟩
      · obtain ⟨s, _, he⟩ := intermediate_value_Icc' h0 hf.continuousOn
          (show R/2 ∈ Set.Icc (f 0) (f t) from ⟨hstart.le, ht⟩)
        exact ⟨s, he⟩
    obtain ⟨s, hs⟩ := mid
    have hm := h s
    rw [hs] at hm
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  by_contra! htu
  have hp : 0 < R-u-f t := by linarith
  nlinarith [mul_pos (sub_pos.mpr htu) hp, h t]

/-- Rational constants suffice. x, y and z denote squared swap means.
The analytic estimate giving 3/6143 is proved in the working note. -/
theorem uniform_separation (x y z : ℝ → ℝ)
    (hc : Continuous (fun t => y t+z t))
    (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    (h0 : y 0+z 0 < 1/8)
    (hs : ∀ t, 1/4 ≤ x t+y t+z t)
    (hp : ∀ t, x t*y t+x t*z t+y t*z t ≤ 3/6143)
    (t : ℝ) :
    y t+z t ≤ 1/500 ∧ 124/500 ≤ x t ∧ 121*y t < x t ∧ 121*z t < x t := by
  have hb : ∀ s, (y s+z s)*(1/4-(y s+z s)) ≤ (1/500)*(1/4-1/500) := by
    intro s
    exact (cross_inequality (hy s) (hz s) (hs s)).trans
      ((hp s).trans (by norm_num))
  have bound : y t+z t ≤ 1/500 :=
    barrier (fun s => y s+z s) hc (R := 1/4) (u := 1/500)
      (by norm_num) (by linarith) hb t
  exact ⟨bound, by linarith [hs t], by linarith [hs t, hz t], by linarith [hs t, hy t]⟩


end DoD.RelationalPrediction
