import DistinctionsDynamics.Part5.Cosmology

/-! # Legacy Part VI (§§23–24): Structural Witnesses and Scale Identities

This module proves the following selected identities and witnesses. Legacy section numbers
refer to the earlier manuscript organization, not to complete coverage of the current text.
* **Thm 23.1(3):** Weight-`(0, 0)` normalization invariance (`T(κ, s) = T(1, 1)`);
* **Thm 23.2(1):** Anchor-Count Principle (`k < m ⟹ ¬ Surjective` for linear maps `ℝ^k →ₗ ℝ^m`);
* **Thm 23.2(3):** Exact Three-Node / Shared-Stage Anchor Ratio Cancellation (`(u₁ c₁)/(u₁ c₂) = (u₂ c₁)/(u₂ c₂)`);
* **`structural_witnesses_and_identities`:** A conjunction of explicit matrix, scalar and
  existence statements proved below using the imported DiR libraries. This bundle is neither
  a consistency theorem for the framework nor a verification of the entire manuscript. -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder

/-- **Theorem 23.1(3) (Weight-`(0, 0)` Scale-Normalization Invariance):** Any function satisfying
`T(a κ, b s) = T(κ, s)` for all `a, b > 0` is independent of the two positive scale arguments
`(κ, s)` (`T κ s = T 1 1`). *(Scope note: this removes only the two scale normalizations; it does
not rule out dependence on dimensionless state parameters, witnessed below.)* -/
theorem weight_zero_normalization_invariant (T : ℝ → ℝ → ℝ)
    (hinv : ∀ a b κ s : ℝ, 0 < a → 0 < b → 0 < κ → 0 < s → T (a * κ) (b * s) = T κ s)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    T κ s = T 1 1 := by
  have h := hinv κ s 1 1 hκ hs zero_lt_one zero_lt_one
  simpa [mul_one] using h

/-- **Theorem 23.1(3) (M7 Weight-`(0, 0)` State-Dependence Witness):** On a fixed two-qubit cut,
the purity `T(p, κ, s) = p² + (1 - p)²` is strictly scale-invariant (weight `(0, 0)`) yet varies
continuously with state parameter `p` (`T(1/2) = 1/2 ≠ 5/8 = T(3/4)`). -/
theorem weight_zero_state_dependent_purity :
    let T : ℝ → ℝ → ℝ → ℝ := fun p _ _ => p ^ 2 + (1 - p) ^ 2
    (∀ p a b κ s : ℝ, T p (a * κ) (b * s) = T p κ s) ∧
    T (1 / 2) 1 1 ≠ T (3 / 4) 1 1 := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  norm_num

/-- **Theorem 23.2(1) (Linear Parameter-Count Non-Surjectivity Lemma):** No linear map from `k`
real coordinates into `m > k` coordinates is surjective (linear case supporting the Sard bound
on independently variable observables). -/
theorem anchor_count_no_surjection {k m : ℕ} (hkm : k < m)
    (f : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : ¬ Function.Surjective f := by
  intro hsurj
  have hle : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (Fin k → ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_fin_fun] at hle
  omega

/-- **Theorem 23.2(3) (Shared-Stage Agreement & Ratio Cancellation):** Two observers holding
arbitrary distinct positive unit anchors `u₁, u₂ ≠ 0` reading one shared stage obtain identical
dimensionless ratios `(u₁ c₁)/(u₁ c₂) = (u₂ c₁)/(u₂ c₂) = c₁ / c₂`. -/
theorem shared_stage_ratio_cancellation {u1 u2 c1 c2 : ℝ} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) :
    (u1 * c1) / (u1 * c2) = (u2 * c1) / (u2 * c2) := by
  rw [mul_div_mul_left c1 c2 hu1, mul_div_mul_left c1 c2 hu2]

/-- A checked conjunction of the displayed finite witnesses and identities.
Its scope is exactly the proposition below, rather than a consistency claim or an audit
of all manuscript hypotheses and conclusions. -/
theorem structural_witnesses_and_identities :
    -- Part I: Two-marginal blindness + non-blank potentially infinite tower (`stageCost = log 2`)
    ((bellPlus * bellMinus).trace = 0 ∧
      partialTraceLeft bellPlus = partialTraceLeft bellMinus ∧
      stageCost (nonBlankPadSeq 0) = Real.log 2 ∧
      stageCost (nonBlankPadSeq 3) = Real.log 2) ∧
    -- Part II: Operational-reader witness + an exact scalar value
    ((∃ ρ0 ρ1 : State (Fin 2),
        Distinctions.Registration.OperationalReader ⊤ ρ0 ρ0 ρ1 ∧
          ∀ σ : State (Fin 2), ¬ IsReader ⊤ σ) ∧
      (1 - ((1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ)) ^ 2) = 1 / 2)) ∧
    -- Part III: Two stratum dimensions + the scalar witness 2√2 > 2
    (stratumDim 2 2 = 3 ∧ stratumDim 3 3 = 8 ∧
      (∃ s : ℝ, s = 2 * Real.sqrt 2 ∧ s > 2)) ∧
    -- Part IV: Singlet projector sector identities + Catalan and rational values
    (wTriv singletProj3 = singletProj3 ∧ wSign singletProj3 = 0 ∧
      cat3 2 = 5 ∧ (16 : ℚ) / 9 < 2) ∧
    -- Part V: Qubit 1-bit vs qutrit excess + quadratic blank isotropy
    ((∃ H : ℝ, H = (3 / 2) * Real.log 2 ∧ Real.log 2 < H) ∧
      creditCont (-(1 / 2)) = creditCont (1 / 2)) ∧
    -- Part VI: Shared-stage ratio cancellation
    (((3 : ℝ) * 5) / ((3 : ℝ) * 7) = ((11 : ℝ) * 5) / ((11 : ℝ) * 7)) := by
  refine ⟨⟨bell_orthogonal, by rw [bellPlus_marginal_left, bellMinus_marginal_left],
      nonBlankPadTower_stageCost 0, nonBlankPadTower_stageCost 3⟩,
    ⟨dir_flow_ne_operational_reading, by norm_num⟩,
    ⟨by decide, by decide, ⟨2 * Real.sqrt 2, rfl, by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith⟩⟩,
    ⟨singletProj3_sector_weld.1, singletProj3_sector_weld.2.1, by decide, by norm_num⟩,
    ⟨⟨_, qutrit_exceeds_one_bit.1, qutrit_exceeds_one_bit.2⟩, creditCont_even (1 / 2)⟩,
    shared_stage_ratio_cancellation (by norm_num) (by norm_num)⟩

end DistinctionsDynamics
