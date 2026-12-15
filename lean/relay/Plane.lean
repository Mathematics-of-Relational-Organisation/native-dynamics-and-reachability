import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normalize the two visible contrasts to orthogonal axes in the report
plane. The third coordinate is signed. The first two generator components
are g,h after dropping the scalar from the native logarithm. -/
namespace Plane
noncomputable section

def gap (z : ℝ) := (Real.log (1+z) - Real.log (1-z))/2

theorem positive {z : ℝ} (a : 0 < z) (b : z < 1) : 0 < gap z := by
  exact half_pos (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith)))

theorem odd (z : ℝ) : gap (-z) = -gap z := by
  rw [gap,gap,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem sign {z : ℝ} (a : -1 < z) (b : z < 1) (nz : z ≠ 0) : 0 < z * gap z := by
  rcases nz.lt_or_gt with m|m
  · have h := positive (z := -z) (by linarith) (by linarith)
    rw [odd] at h
    exact mul_pos_of_neg_of_neg m (by linarith)
  · exact mul_pos m (positive m b)

variable (s t y g h : ℝ)
def ds := -2*y*h
def dt :=  2*y*g
def dy :=  2*(s*h-t*g)

theorem length_rate :
    2*s*ds y h + 2*t*dt y g + 2*y*dy s t g h = 0 := by
  unfold ds dt dy
  ring

theorem cost_rate : g * ds y h + h * dt y g = 0 := by
  unfold ds dt
  ring

theorem angle : s*dt y g - t*ds y h = 2*y*(s*g+t*h) := by
  unfold ds dt
  ring

theorem no_rotation_without_contrast (zero : y = 0) :
    ds y h = 0 ∧ dt y g = 0 := by simp [zero,ds,dt]

theorem distinguish (z : ℝ) (nz : s*g + t*h ≠ 0)
    (left : ds y h = ds z h) (right : dt y g = dt z g) : y = z := by
  have p := angle s t y g h
  rw [left,right,angle] at p
  exact (mul_right_cancel₀ nz p).symm |> fun e => mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

/-- In the basis with first coordinate along the present report, a
covariant axis is preserved as a line by reflection in that coordinate.
A nonzero native drive excludes the perpendicular choice. -/
theorem choose_axis {r u v : ℝ} (unit : u^2 + v^2 = 1)
    (invariant : u*(-v)-v*u = 0) (active : r*u ≠ 0) :
    v = 0 ∧ (u = 1 ∨ u = -1) ∧ gap (r*u)*u = gap r := by
  have nu : u ≠ 0 := right_ne_zero_of_mul active
  have zv : v = 0 := (mul_eq_zero.mp (show u*v = 0 by linarith)).resolve_left nu
  rw [zv] at unit
  have w : u = 1 ∨ u = -1 := by
    have e : (u-1)*(u+1) = 0 := by linarith
    rcases mul_eq_zero.mp e with h1|h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨zv,w,?_⟩
  rcases w with rfl|rfl
  · simp
  · simp [odd]

theorem radial (c : ℝ) : dy s t (c*s) (c*t) = 0 ∧
    2*s*ds y (c*t) + 2*t*dt y (c*s) = 0 := by
  unfold ds dt dy
  constructor <;> ring

/-- If the accessible measurement is actually performed, a diagonal
report at radius r keeps its visible entries and loses the normal one. -/
theorem read_stops (r : ℝ) :
    ds 0 0 = 0 ∧ dt 0 (gap r) = 0 ∧ dy r 0 (gap r) 0 = 0 := by
  simp [ds,dt,dy]

end
end Plane
