import Distinctions.FiniteStageDynamics
import Distinctions.CounterRegistration
import Distinctions.CounterReliability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Group exchange and the limits of a counter record, using the actual DiR
finite-stage solution and registration definitions. No choice of family,
occurrence, or new clock is postulated. -/

namespace DistinctionsDynamics.RelationalClosure

open DistinctionsCore Distinctions Distinctions.Registration
open Distinctions.LocalState Distinctions.FiniteStageDynamics Distinctions.FiniteStageFlow Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

section Accounting

variable {M : StarSubalgebra ℂ (Mat ι)}
variable (N : Fin n → StarSubalgebra ℂ (Mat ι)) (a : Fin n → ℝ)

noncomputable def transfer (ρ : State ι) (i j : Fin n) : ℝ :=
  a i * (a j * (exchangeRate (N i) (N j) ρ).re)

theorem transfer_opposite (ρ : State ι) (i j : Fin n) :
    transfer N a ρ i j = -transfer N a ρ j i := by
  unfold transfer
  rw [exchangeRate_comm (N j) (N i), Complex.neg_re]
  ring

/-- Internal transfers cancel also for overlapping families. The invariant
being partitioned is the weighted sum, not the cost of the generated algebra. -/
theorem inside_cancels (ρ : State ι) (G : Finset (Fin n)) :
    (∑ i ∈ G, ∑ j ∈ G, transfer N a ρ i j) = 0 := by
  have he : (∑ i ∈ G, ∑ j ∈ G, transfer N a ρ i j) =
      -(∑ i ∈ G, ∑ j ∈ G, transfer N a ρ i j) := by
    calc
      _ = ∑ i ∈ G, ∑ j ∈ G, -transfer N a ρ j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          transfer_opposite N a ρ i j
      _ = _ := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  linarith

/-- Only the receiving members need be faithful, and only at the test point. -/
theorem group_derivative (hNM : ∀ j, N j ≤ M)
    {γ : ℝ → Density M} {s : Set ℝ} (hγ : IsStageJointActOn M N a γ s)
    {t : ℝ} (ht : t ∈ s) (G : Finset (Fin n))
    (hf : ∀ i ∈ G, (familyDensity M (N i) (γ t)).PosDef) :
    HasDerivAt (fun u => ∑ i ∈ G, a i * ownCost (N i) (extend M (γ u)))
      (∑ i ∈ G, ∑ j ∈ Finset.univ \ G, transfer N a (extend M (γ t)) i j) t := by
  have h : HasDerivAt (fun u => ∑ i ∈ G, a i * ownCost (N i) (extend M (γ u)))
      (∑ i ∈ G, ∑ j, transfer N a (extend M (γ t)) i j) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    simpa only [transfer, Finset.mul_sum] using
      (family_cost_derivative M N a hNM hγ ht i (hf i hi)).const_mul (a i)
  have hs : (∑ i ∈ G, ∑ j, transfer N a (extend M (γ t)) i j) =
      ∑ i ∈ G, ∑ j ∈ Finset.univ \ G, transfer N a (extend M (γ t)) i j := by
    rw [← add_zero (∑ i ∈ G, ∑ j ∈ Finset.univ \ G, transfer N a (extend M (γ t)) i j),
      ← inside_cancels N a (extend M (γ t)) G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_sdiff (Finset.subset_univ G)).symm
  rwa [hs] at h

end Accounting

section Record

variable {N : StarSubalgebra ℂ (Mat ι)} {ρ : State ι}
variable {q r : Fin n → Mat ι} {τ : ℝ}

/-- An exact report on every listed label incurs strictly positive
aggregate probability outside the source list. No pure-state assumption. -/
theorem excess_report (hq : IsCounter N ρ q τ) (hr : RegistersCounter N ρ q r) :
    0 < (reading ρ ((1 - ∑ j, q j) * ∑ i, r i)).re ∧
    (reading ρ ((1 - ∑ j, q j) * ∑ i, r i)).re =
      (reading ρ (∑ i, r i)).re - (reading ρ (∑ j, q j)).re := by
  have hn : NeZero n := ⟨by have := hq.two_le; omega⟩
  have hall (i : Fin n) :
      reading ρ ((∑ j, q j) * r i) = reading ρ (q i) := by
    rw [Finset.sum_mul, reading_sum]
    simp only [hr.2.2.2]
    simp
  constructor
  · rw [Finset.mul_sum, reading_sum, Complex.re_sum]
    exact Finset.sum_pos (fun i _ =>
      counter_label_false_positive hq i (hr.1 i) (hr.2.1 i) (fun j => hr.2.2.2 j i))
      Finset.univ_nonempty
  · have hx : reading ρ ((∑ j, q j) * ∑ i, r i) = reading ρ (∑ j, q j) := by
      rw [Finset.mul_sum, reading_sum, reading_sum ρ _ q]
      exact Finset.sum_congr rfl fun i _ => hall i
    rw [sub_mul, one_mul, reading_sub, hx, Complex.sub_re]

/-- A genuine counter can have a pure-state partner that runs in reverse;
that partner still over-reports in the unconditioned comparison. -/
theorem reverse_with_excess (hp : ρ.IsPure) (hq : IsCounter N ρ q τ) :
    (∀ i j, i ≠ j → q i * ownDensity N ρ * q j = 0) ↔
    ∃ r : Fin n → Mat ι, RegistersCounter N ρ q r ∧
      IsCounter (commutant (N : Set (Mat ι))) ρ (fun i => r (-i)) τ ∧
      (reading ρ (∑ i, q i)).re < (reading ρ (∑ i, r i)).re := by
  constructor
  · intro hc
    obtain ⟨r, hr, ht⟩ := exists_reverse_counter hp hq hc
    obtain ⟨hpos, he⟩ := excess_report hq hr
    exact ⟨r, hr, ht, sub_pos.mp (he ▸ hpos)⟩
  · rintro ⟨_, hr, _, _⟩
    exact hr.compression hq

/-- A quantitative aggregate bound, using the DiR reverse report inequality. -/
theorem aggregate_reliability (hq : IsCounter N ρ q τ) (hr : RegistersCounter N ρ q r) :
    let d := 2 * Real.pi / (n * τ)
    let B := n * Real.sinh d / Real.sinh (n * d)
    (1 - B) * (reading ρ (∑ i, r i)).re ≤
      (reading ρ ((1 - ∑ j, q j) * ∑ i, r i)).re := by
  intro d B
  have he (i : Fin n) : (reading ρ (q i)).re ≤ B * (reading ρ (r i)).re := by
    obtain ⟨hp,hb,_⟩ := Distinctions.CounterReliability.reverse_probability_bound hq hr i
    have hh : reading ρ (q i * r i) = reading ρ (q i) := by simpa using hr.2.2.2 i i
    rw [hh] at hb
    exact (div_le_iff₀ hp).mp hb
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [← Finset.mul_sum] at hs
  rw [(excess_report hq hr).2, reading_sum, reading_sum, Complex.re_sum, Complex.re_sum]
  linarith

end Record

end DistinctionsDynamics.RelationalClosure
