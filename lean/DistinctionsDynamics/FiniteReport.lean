import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A finite-extent prediction, conditional on the slope and receiver
estimates in §8.7. The response with positive orientation is measured
downwards and the one with negative orientation upwards. -/
namespace DistinctionsDynamics.FiniteReport
open Set

/-- The four scalar envelopes imply a lower bound on the signed derivative
of a single binary probability, including the factor one half. -/
theorem report_rate {q r v w t : ℝ} (ht : 0 ≤ t) (hq : 67/10000*t ≤ q)
    (hr : |r| ≤ t/100) (hv : 81/1000 ≤ v) (hw : |w| ≤ 44/1000) :
    t/20000 ≤ (q*v+r*w)/2 := by
  have h1 := mul_le_mul hq hv (by norm_num) (by linarith)
  have h2 := mul_le_mul hr hw (abs_nonneg w) (by linarith)
  rw [← abs_mul] at h2
  linarith [(abs_le.mp h2).1]

/-- Integrate the bound on the specified interval, without assuming a
constant sign beyond that interval. -/
theorem integrate {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, t/20000 ≤ g t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t^2/40000 ≤ f t-f 0 := by
  let F := fun s : ℝ => f s-s^2/40000
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt F (g s-s/20000) s := by
    have hi := (hd s hs).sub (((hasDerivAt_id' s).pow 2).div_const 40000)
    unfold F
    convert hi using 1
    norm_num
    ring
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(h s (interior_subset hs)).deriv]
    exact sub_nonneg.mpr (hb s (interior_subset hs))
  have ht' := hm (left_mem_Icc.mpr (by norm_num)) ht ht.1
  simp [F] at ht'
  linarith

/-- Rate comparison on the two branches, given their actual readout
equations and the four bounds after orienting both changes upwards. -/
theorem branch {f q r v w : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f ((q t*v t+r t*w t)/2) t)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, 67/10000*t ≤ q t ∧ |r t| ≤ t/100 ∧
      81/1000 ≤ v t ∧ |w t| ≤ 44/1000)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t^2/40000 ≤ f t-f 0 := by
  apply integrate (g:=fun s => (q s*v s+r s*w s)/2) hd _ ht
  intro s hs
  obtain ⟨h1,h2,h3,h4⟩ := hc s hs
  exact report_rate hs.1 h1 h2 h3 h4

theorem minimax {a b z : ℝ} (ha : 1/40000 ≤ a-1/2) (hb : 1/40000 ≤ 1/2-b) :
    1/20000 ≤ a-b ∧ 1/40000 ≤ max |a-z| |b-z| := by
  constructor
  · linarith
  · rcases le_total z (1/2) with h | h
    · exact le_trans (by linarith [le_abs_self (a-z)]) (le_max_left _ _)
    · exact le_trans (by linarith [neg_le_abs (b-z)]) (le_max_right _ _)

end DistinctionsDynamics.FiniteReport
