import DistinctionsDynamics.Separation
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! From the nonlinear three-exchange ODE to a uniform, strict separation.
The input is the reduced equation on the open binary domain. No trajectory,
equation of motion or empirical identification is added as an axiom. -/
namespace DistinctionsDynamics.PersistentWeb

noncomputable section
open Real Set

def cost (x : ℝ) := ((1+x)*log (1+x)+(1-x)*log (1-x))/2

theorem cost_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt cost (artanh x) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hp : 1+x ≠ 0 := by linarith
  have hm : 1-x ≠ 0 := by linarith
  have f := (hasDerivAt_id' x).const_add 1
  have g := (hasDerivAt_id' x).const_sub 1
  have hd := ((f.mul (f.log hp)).add (g.mul (g.log hm))).div_const 2
  rw [artanh_eq_half_log ⟨hl.le,hu.le⟩, log_div hp hm]
  unfold cost
  convert hd using 1
  field_simp
  ring

def term (v : ℝ) (n : ℕ) := v^(n+1)/((2*(n:ℝ)+1)*(2*((n:ℝ)+1)))

theorem cost_series {x : ℝ} (hx : |x| < 1) : HasSum (term (x^2)) (cost x) := by
  have hf := (hasSum_log_sub_log_of_abs_lt_one hx).mul_left (x/2)
  have hx2 : |x^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs x,abs_nonneg x]
  have hg := (hasSum_pow_div_log_of_abs_lt_one hx2).mul_left (1/2)
  have hc : cost x = x/2*(log (1+x)-log (1-x))-1/2*(-log (1-x^2)) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    rw [show 1-x^2=(1+x)*(1-x) by ring, log_mul (by linarith) (by linarith)]
    unfold cost
    ring
  rw [hc]
  refine (hf.sub hg).congr_fun fun n => ?_
  unfold term
  rw [← pow_mul, show 2*(n+1)=2*n+1+1 by omega, pow_succ x (2*n+1)]
  field_simp
  ring

theorem add_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + y^(n+1) ≤ (x+y)^(n+1) := by
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) n) hx)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (by linarith) n) hy)

theorem add_terms {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    term x n+term y n+term z n ≤ term (x+y+z) n := by
  unfold term
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans (add_le_add (add_powers hx hy n) (le_refl _))
    (add_powers (add_nonneg hx hy) hz n)

theorem sq_lower {x y z : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hz : |z| < 1)
    (hc : cost x+cost y+cost z = cost (1/2)) : 1/4 ≤ x^2+y^2+z^2 := by
  by_contra! ht
  have he := (cost_series (x:=1/2) (by norm_num)).sub
    (((cost_series hx).add (cost_series hy)).add (cost_series hz))
  have h := hasSum_le (g:=fun n => term ((1/2:ℝ)^2) n -
      (term (x^2) n+term (y^2) n+term (z^2) n))
    (fun n => ?_) (hasSum_ite_eq 0 ((1/4-(x^2+y^2+z^2))/2)) he
  · linarith
  · split
    · subst n
      norm_num [term]
      linarith
    · rw [sub_nonneg]
      refine (add_terms (sq_nonneg x) (sq_nonneg y) (sq_nonneg z) n).trans ?_
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) (n+1)) (by positivity)

/-- A power-difference estimate with no division by the increment. -/
theorem power_step {v u : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    v^(n+1)-u^(n+1) ≤ ((n:ℝ)+1)*v^n*(v-u) := by
  have hv := hu.trans huv
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hv
    have g := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu huv (n+1)) (sub_nonneg.mpr huv)
    push_cast
    rw [pow_succ _ (n+1), pow_succ _ (n+1)]
    simp only [pow_succ] at h g ⊢
    linarith

theorem term_step {v u : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    term v n - term u n ≤ ((v-u)/2)*v^n := by
  have hv := hu.trans huv
  unfold term
  rw [← sub_div, div_le_iff₀ (by positivity)]
  refine (power_step hu huv n).trans ?_
  have hb : 0 ≤ (n:ℝ)*((n:ℝ)+1)*v^n*(v-u) := by
    have := sub_nonneg.mpr huv
    positivity
  linarith

theorem overlap_bound {x y z : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hz : |z| < 1)
    (hc : cost x+cost y+cost z = cost (1/2))
    (hmax : x^2+y^2+z^2 ≤ 2049/8192) :
    x^2*y^2+x^2*z^2+y^2*z^2 ≤ 3/6143 := by
  let B : ℝ := 2049/8192
  let c : ℝ := (B-(1/2:ℝ)^2)/2
  let m := (x^2*y^2+x^2*z^2+y^2*z^2)/6
  have hgeom := (hasSum_geometric_of_lt_one (r:=B) (by norm_num [B])
      (by norm_num [B])).mul_left c
  have hser := (((cost_series hx).add (cost_series hy)).add (cost_series hz)).sub
    (cost_series (x:=1/2) (by norm_num))
  have h : m ≤ c*(1-B)⁻¹ := by
    have hl : ∀ n, (if n = 1 then m else 0) ≤ c*B^n -
        (term (x^2) n+term (y^2) n+term (z^2) n-term ((1/2:ℝ)^2) n) := by
      intro n
      have h1 := term_step (u:=(1/2:ℝ)^2) (v:=B) (by positivity) (by norm_num [B]) n
      have h2 : term (x^2+y^2+z^2) n ≤ term B n := by
        unfold term
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hmax (n+1)) (by positivity)
      have h3 : (if n=1 then m else 0) + (term (x^2) n+term (y^2) n+term (z^2) n)
          ≤ term (x^2+y^2+z^2) n := by
        split
        · subst n
          norm_num [term,m]
          exact le_of_eq (by ring)
        · rw [zero_add]
          exact add_terms (sq_nonneg x) (sq_nonneg y) (sq_nonneg z) n
      unfold c
      linarith
    have ht := hasSum_le hl (hasSum_ite_eq 1 m) (hgeom.sub hser)
    rwa [hc, sub_self, sub_zero] at ht
  norm_num [c,B,m] at h
  linarith

/-- A differentiable history of the four actual reduced readings.
All restrictions on the trajectory are part of the statement. -/
structure History (x y z u : ℝ → ℝ) : Prop where
  interior : ∀ t, |x t| < 1 ∧ |y t| < 1 ∧ |z t| < 1
  first : ∀ t, HasDerivAt x (u t*(artanh (y t)-artanh (z t))) t
  second : ∀ t, HasDerivAt y (u t*(artanh (z t)-artanh (x t))) t
  third : ∀ t, HasDerivAt z (u t*(artanh (x t)-artanh (y t))) t
  phase : ∀ t, HasDerivAt u (2*(artanh (x t)*(y t-z t)+artanh (y t)*(z t-x t)+
    artanh (z t)*(x t-y t))) t

variable {x y z u : ℝ → ℝ}

private theorem from_zero_derivative {f : ℝ → ℝ} (hd : ∀ t, HasDerivAt f 0 t)
    (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem cost_constant (h : History x y z u) (t : ℝ) :
    cost (x t)+cost (y t)+cost (z t) = cost (x 0)+cost (y 0)+cost (z 0) := by
  refine from_zero_derivative (f:=fun s => cost (x s)+cost (y s)+cost (z s)) ?_ t
  intro s
  obtain ⟨hx,hy,hz⟩ := h.interior s
  have d := (((cost_deriv hx).comp s (h.first s)).add
      ((cost_deriv hy).comp s (h.second s))).add ((cost_deriv hz).comp s (h.third s))
  convert d using 1
  · rfl
  · ring

theorem radius_constant (h : History x y z u) (t : ℝ) :
    x t^2+y t^2+z t^2+u t^2/2 = x 0^2+y 0^2+z 0^2+u 0^2/2 := by
  refine from_zero_derivative (f:=fun s => x s^2+y s^2+z s^2+u s^2/2) ?_ t
  intro s
  have d := ((((h.first s).pow 2).add ((h.second s).pow 2)).add
    ((h.third s).pow 2)).add (((h.phase s).pow 2).div_const 2)
  convert d using 1
  ring

/-- A comparison slice with one asymmetric relation keeps the squared
strength hierarchy on the entire real line, including negative extents. -/
theorem persistent (h : History x y z u) (hx : x 0 = 1/2) (hy : y 0 = 0)
    (hz : z 0 = 0) (hu : |u 0| ≤ 1/64) (t : ℝ) :
    y t^2+z t^2 ≤ 1/500 ∧ 124/500 ≤ x t^2 ∧
    121*y t^2 < x t^2 ∧ 121*z t^2 < x t^2 := by
  have hc (s : ℝ) : cost (x s)+cost (y s)+cost (z s) = cost (1/2) := by
    rw [cost_constant h, hx, hy, hz, show cost 0 = 0 by simp [cost], add_zero, add_zero]
  have hs (s : ℝ) : x s^2+y s^2+z s^2 ≤ 2049/8192 := by
    have he := radius_constant h s
    rw [hx, hy, hz] at he
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (u s)]
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun s =>
    (h.second s).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun s =>
    (h.third s).continuousAt
  apply DoD.RelationalPrediction.uniform_separation
    (fun s => x s^2) (fun s => y s^2) (fun s => z s^2)
    ((cy.pow 2).add (cz.pow 2)) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  · simp [hy,hz]
  · intro s
    obtain ⟨h1,h2,h3⟩ := h.interior s
    exact sq_lower h1 h2 h3 (hc s)
  · intro s
    obtain ⟨h1,h2,h3⟩ := h.interior s
    exact overlap_bound h1 h2 h3 (hc s) (hs s)

/-- The response can become nonzero without any switch of the acting list. -/
theorem activation (h : History x y z u) (hx : x 0 = 1/2) (hy : y 0 = 0)
    (hz : z 0 = 0) (hu : 0 < u 0) : deriv y 0 < 0 ∧ 0 < deriv z 0 := by
  rw [(h.second 0).deriv,(h.third 0).deriv,hx,hy,hz,artanh_zero,zero_sub,sub_zero]
  have hp : 0 < artanh (1/2) := artanh_pos (by norm_num)
  exact ⟨mul_neg_of_pos_of_neg hu (neg_neg_of_pos hp), mul_pos hu hp⟩

theorem abs_artanh {a : ℝ} (ha : |a| < 1) : |artanh a| = artanh |a| := by
  rcases le_total 0 a with hp | hn
  · rw [abs_of_nonneg hp,abs_of_nonneg (artanh_nonneg hp)]
  · rw [abs_of_nonpos hn,abs_of_nonpos (artanh_nonpos hn)]
    obtain ⟨hl,hu⟩ := abs_lt.mp ha
    rw [artanh_eq_half_log (x:=a) ⟨hl.le,hu.le⟩,
        artanh_eq_half_log (x:= -a) ⟨by linarith, by linarith⟩,
        log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
    simp only [sub_neg_eq_add,← sub_eq_add_neg]
    ring

theorem slope_gap {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (hg : 121*b^2 < a^2) :
    11*|artanh b| < |artanh a| := by
  rw [abs_artanh ha, abs_artanh hb]
  have h1 := abs_nonneg a
  have h2 := abs_nonneg b
  have hba : 11*|b| < |a| := by
    by_contra! bad
    nlinarith [sq_abs a,sq_abs b,pow_le_pow_left₀ h1 bad 2]
  have hl : |b| ≤ |a| := by linarith
  have he := (hasSum_log_sub_log_of_abs_lt_one (x:=|a|) (by rwa [abs_abs])).sub
    ((hasSum_log_sub_log_of_abs_lt_one (x:=|b|) (by rwa [abs_abs])).mul_left 11)
  have h := hasSum_le (fun n => ?_) (hasSum_ite_eq 0 (2*(|a|-11*|b|))) he
  · rw [artanh_eq_half_log (x:=|a|) ⟨by linarith,ha.le⟩,
        artanh_eq_half_log (x:=|b|) ⟨by linarith,hb.le⟩,
        log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
    linarith
  · split
    · subst n
      norm_num
      linarith
    · rw [sub_nonneg, pow_succ, pow_succ]
      have hpow := mul_le_mul (pow_le_pow_left₀ h2 hl (2*n)) hba.le
        (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ 2*(1/(2*(n:ℝ)+1)) by positivity)]

theorem coefficient_gap (h : History x y z u) (hx : x 0 = 1/2) (hy : y 0 = 0)
    (hz : z 0 = 0) (hu : |u 0| ≤ 1/64) (t : ℝ) :
    11*|artanh (y t)| < |artanh (x t)| ∧ 11*|artanh (z t)| < |artanh (x t)| := by
  obtain ⟨_,_,hl,hr⟩ := persistent h hx hy hz hu t
  obtain ⟨h1,h2,h3⟩ := h.interior t
  exact ⟨slope_gap h1 h2 hl, slope_gap h1 h3 hr⟩

end
end DistinctionsDynamics.PersistentWeb
