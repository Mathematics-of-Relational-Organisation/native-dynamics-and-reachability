import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.Linarith

/-! Inversion of two opposite rate comparisons. This argument allows the
unknown shift of the swap expectation to be different in the two models. -/
namespace DistinctionsDynamics.Identification
open Real

private theorem oriented {m p q r s u v : ℝ}
    (hq : m ≤ q) (hr : m ≤ r)
    (hpq : q ≤ p) (hrs : r ≤ s) (huv : v ≤ u) :
    m * (u-v) ≤ max |p*u-q*v| |r*u-s*v| := by
  rcases le_total 0 u with hu | hu
  · refine le_trans ?_ (le_trans (le_abs_self _) (le_max_left _ _))
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) hu,
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr huv)]
  · refine le_trans ?_ (le_trans (le_abs_self _) (le_max_right _ _))
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (neg_nonneg.mpr (huv.trans hu)),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr huv)]

theorem inverse_bound {m p q r s u v : ℝ}
    (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s)
    (hop : q ≤ p ∧ r ≤ s ∨ p ≤ q ∧ s ≤ r) :
    m * |u-v| ≤ max |p*u-q*v| |r*u-s*v| := by
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases hop with h' | h'
    · exact oriented hq hr h'.1 h'.2 h
    · rw [max_comm]
      exact oriented hs hp h'.2 h'.1 h
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (p*u) (q*v), abs_sub_comm (r*u) (s*v)]
    rcases hop with h' | h'
    · rw [max_comm]
      exact oriented hr hq h'.2 h'.1 h
    · exact oriented hp hs h'.1 h'.2 h

/-- An opposite pair of probes identifies the response even at zero signal.
The constant depends only on the guaranteed positive swap mean. -/
theorem exchange_inverse {l a x y u v : ℝ} (hl : 0 < l)
    (hx : l ≤ a+x ∧ a+x < 1 ∧ l ≤ a-x ∧ a-x < 1)
    (hy : l ≤ a+y ∧ a+y < 1 ∧ l ≤ a-y ∧ a-y < 1) :
    artanh l * |u-v| ≤ max |artanh (a+x)*u-artanh (a+y)*v|
      |artanh (a-x)*u-artanh (a-y)*v| := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨he,hf,hg,hi⟩ := hy
  apply inverse_bound (artanh_le_artanh (by linarith) hb ha)
    (artanh_le_artanh (by linarith) hf he) (artanh_le_artanh (by linarith) hd hc)
    (artanh_le_artanh (by linarith) hi hg)
  rcases le_total y x with h | h
  · exact Or.inl ⟨artanh_le_artanh (by linarith) hb (by linarith),
      artanh_le_artanh (by linarith) hi (by linarith)⟩
  · exact Or.inr ⟨artanh_le_artanh (by linarith) hf (by linarith),
      artanh_le_artanh (by linarith) hd (by linarith)⟩

theorem exchange_identifies {l a x y u v : ℝ} (hl : 0 < l)
    (hx : l ≤ a+x ∧ a+x < 1 ∧ l ≤ a-x ∧ a-x < 1)
    (hy : l ≤ a+y ∧ a+y < 1 ∧ l ≤ a-y ∧ a-y < 1)
    (hp : artanh (a+x)*u = artanh (a+y)*v)
    (hm : artanh (a-x)*u = artanh (a-y)*v) : u = v := by
  have h := exchange_inverse (u:=u) (v:=v) hl hx hy
  rw [hp, hm, sub_self, sub_self, abs_zero, max_self] at h
  have hpos := artanh_pos (x:=l) ⟨hl, hx.1.trans_lt hx.2.1⟩
  by_contra hne
  exact (mul_pos hpos (abs_pos.mpr (sub_ne_zero.mpr hne))).not_ge h

end DistinctionsDynamics.Identification
