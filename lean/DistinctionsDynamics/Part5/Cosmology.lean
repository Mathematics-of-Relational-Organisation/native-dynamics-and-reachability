import DistinctionsDynamics.Part4.MechanicsAndMatter

/-! # Part V (§§20–22): Nested Boundaries, Potential-Infinity Trail Regimes & Cosmology

No custom axioms or admitted proofs are introduced. The statements remain conditional on
their displayed mathematical hypotheses; states, operators, rates, budgets and protocols
are not selected by these proofs. Legacy section numbers refer to the earlier manuscript.
The list below describes selected clauses and supporting identities, not complete coverage
of the corresponding current manuscript results or their physical interpretation.

Selected formal statements:
* **Thm 20.1(2):** Finite cost-budget observer lineages (`L ≤ C₀ / δ_min`);
* **Thm 21.1:** Exact binary Pinsker lower squeeze `ε² / 2 ≤ creditCont ε` (`creditCont` on `(-1, 1)`),
  uniform persistence tail divergence (`δ_n ≥ ε > 0 ⇒ ∑ δ_n² → ∞`), symmetric Markov cost-flux
  monotonicity, and 1-bit qubit budget vs. qutrit excess `(3/2) log 2 > log 2`;
* **Thm 21.2(2):** Kronecker irrational-ratio incommensurability (`m α + n β = 0 ⇒ m = n = 0`);
* **Thms 22.1–22.2:** Saturated-rim re-shed floor, isotropic blank wobble symmetry, transitive
  inside-observer tick-rate redshift, MDL break-even threshold, standing-present memory vs.
  non-commutant erasure, and finite-stage Borchers half-sided modular inclusion obstruction. -/

namespace DistinctionsDynamics

open DistinctionsCore Matrix
open scoped ComplexOrder MatrixOrder

/-! ## §20: Finite Cost-Budget Observer Lineages (Theorem 20.1(2)) -/

theorem finite_cost_budget_lineage {L : ℕ} {δ : Fin L → ℝ} {δ_min C0 : ℝ}
    (hmin : 0 < δ_min) (hstep : ∀ k, δ_min ≤ δ k) (hbudget : ∑ k, δ k ≤ C0) :
    (L : ℝ) ≤ C0 / δ_min := by
  have hsum : (L : ℝ) * δ_min ≤ ∑ k, δ k := by
    calc (L : ℝ) * δ_min = ∑ _k : Fin L, δ_min := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k, δ k := Finset.sum_le_sum fun k _ => hstep k
  rw [le_div_iff₀ hmin]; linarith

/-! ## §21: Potential-Infinity Four-Regime Bounds, 1-Bit Budget & Kronecker Dichotomy -/

noncomputable def creditCont (ε : ℝ) : ℝ :=
  ((1 + ε) / 2) * Real.log (1 + ε) + ((1 - ε) / 2) * Real.log (1 - ε)

theorem creditCont_zero : creditCont 0 = 0 := by simp [creditCont]

theorem creditCont_even (ε : ℝ) : creditCont (-ε) = creditCont ε := by
  unfold creditCont; ring_nf

theorem hasDerivAt_creditCont {ε : ℝ} (h1 : -1 < ε) (h2 : ε < 1) :
    HasDerivAt creditCont ((1 / 2) * Real.log ((1 + ε) / (1 - ε))) ε := by
  have hp : 0 < 1 + ε := by linarith
  have hm : 0 < 1 - ε := by linarith
  have hd_p : HasDerivAt (fun x : ℝ => 1 + x) 1 ε := by simpa using (hasDerivAt_id ε).const_add 1
  have hd_m : HasDerivAt (fun x : ℝ => 1 - x) (-1) ε := by simpa using (hasDerivAt_id ε).const_sub 1
  have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / 2 * Real.log (1 + x))
      ((1 / 2) * (Real.log (1 + ε) + 1)) ε :=
    ((hd_p.div_const 2).mul (hd_p.log hp.ne')).congr_deriv (by field_simp [hp.ne'])
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) / 2 * Real.log (1 - x))
      (-(1 / 2) * (Real.log (1 - ε) + 1)) ε :=
    ((hd_m.div_const 2).mul (hd_m.log hm.ne')).congr_deriv (by field_simp [hm.ne']; ring)
  exact (hd1.add hd2).congr_deriv (by rw [Real.log_div hp.ne' hm.ne']; ring)

/-- **Theorem 21.1(1) (Exact Quadratic Lower Squeeze `ε² / 2 ≤ creditCont ε`):** -/
theorem creditCont_ge_half_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ε ^ 2 / 2 ≤ creditCont ε := by
  let h : ℝ → ℝ := fun x => (1 / 2) * Real.log ((1 + x) / (1 - x)) - x
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hm : 0 < 1 - x := by linarith [hx.2]
    have hlog_eq : (fun t => (1 / 2) * Real.log ((1 + t) / (1 - t)) - t) =ᶠ[nhds x]
        (fun t => (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t) := by
      have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) hx.2
      filter_upwards [hopen] with t ht
      rw [Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
    have hd_p : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hd_m : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have hsub : HasDerivAt (fun t : ℝ => (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t)
        ((1 / 2) * (1 / (1 + x) - (-1) / (1 - x)) - 1) x :=
      (((hd_p.log hp.ne').sub (hd_m.log hm.ne')).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id x)
    have hd : HasDerivAt (fun t : ℝ => (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t)
        (x ^ 2 / (1 - x ^ 2)) x := by
      refine hsub.congr_deriv ?_
      have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [hp.ne', hm.ne', hsq]; ring
    exact hd.congr_of_eventuallyEq hlog_eq
  have hh_mono : MonotoneOn h (Set.Ico 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    · intro x hx; exact (hh_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hh_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      exact div_nonneg (sq_nonneg x) (by nlinarith [hx'.1, hx'.2])
  have hh_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ h x := fun x hx => by
    have h0' : h 0 = 0 := by simp [h]
    rw [← h0']; exact hh_mono ⟨le_rfl, zero_lt_one⟩ hx hx.1
  let g : ℝ → ℝ := fun x => creditCont x - x ^ 2 / 2
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (h x) x := fun x hx => by
    have hd1 := hasDerivAt_creditCont (by linarith [hx.1]) hx.2
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x :=
      (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp)
    exact hd1.sub hd2
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    · intro x hx; exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hg_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx; exact hh_nn x (interior_subset hx)
  have hg0 : g 0 = 0 := by simp [g, creditCont_zero]
  have hle : g 0 ≤ g ε := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  rw [hg0] at hle
  linarith [show g ε = creditCont ε - ε ^ 2 / 2 from rfl]

/-- **Theorem 21.1(2) (Unbounded Persistence Tail Divergence):** -/
theorem persistence_tail_diverges {δ : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ n, ε ≤ δ n) (M : ℝ) :
    ∃ N : ℕ, M < ∑ k ∈ Finset.range N, (δ k) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε ^ 2)
  refine ⟨N, ?_⟩
  have h1 : (N : ℝ) * ε ^ 2 ≤ ∑ k ∈ Finset.range N, (δ k) ^ 2 := by
    calc (N : ℝ) * ε ^ 2 = ∑ _k ∈ Finset.range N, ε ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, (δ k) ^ 2 := Finset.sum_le_sum fun k _ => by nlinarith [hfloor k]
  have h2 : M < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
  linarith

theorem qubit_one_bit_conservation (ρ : State (Fin 2)) :
    stageCost ρ + entropy ρ.M = Real.log 2 := by
  unfold stageCost; simp [dim]

theorem qutrit_exceeds_one_bit :
    let H : ℝ := -(1 / 2 * Real.log (1 / 2) + 1 / 4 * Real.log (1 / 4) + 1 / 4 * Real.log (1 / 4))
    H = (3 / 2) * Real.log 2 ∧ Real.log 2 < H := by
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have heq : -(1 / 2 * Real.log (1 / 2) + 1 / 4 * Real.log (1 / 4) + 1 / 4 * Real.log (1 / 4)) =
      (3 / 2) * Real.log 2 := by rw [hlog2, hlog4]; ring
  exact ⟨heq, by rw [heq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

/-- **Theorem 21.2(2) (Kronecker Incommensurable Ratio No-Period):** -/
theorem two_scale_incommensurable_no_period {α β : ℝ} (hβ : β ≠ 0)
    (hirr : Irrational (α / β)) {m n : ℤ} (hrel : (m : ℝ) * α + (n : ℝ) * β = 0) :
    m = 0 ∧ n = 0 := by
  by_cases hm : m = 0
  · subst hm; simp only [Int.cast_zero, zero_mul, zero_add] at hrel
    exact ⟨rfl, Int.cast_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hβ)⟩
  · exfalso
    have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hq : (((-n : ℚ) / (m : ℚ) : ℚ) : ℝ) = α / β := by
      push_cast; rw [div_eq_div_iff hmr hβ]; linarith
    exact hirr ⟨(-n : ℚ) / (m : ℚ), hq⟩

/-! ## §22: Terminal Face, Standing Present Memory vs. Erasure & Finite-Stage Borchers Wall -/

theorem saturated_rim_reshed_floor {incident padding booked reshed iface B_cap I_cap : ℝ}
    (hledger : incident + padding = booked + reshed + iface)
    (hB : booked ≤ B_cap) (hI : iface ≤ I_cap) :
    (incident + padding) - B_cap - I_cap ≤ reshed := by linarith

theorem blank_wobble_isotropy_quadratic {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    creditCont (-ε) = creditCont ε ∧ ε ^ 2 / 2 ≤ creditCont ε :=
  ⟨creditCont_even ε, creditCont_ge_half_sq h0 h1⟩

theorem tick_rate_redshift_transitive {RA RB RC : ℝ} (hB : RB ≠ 0) :
    (RA / RB) * (RB / RC) = RA / RC := by field_simp [hB]

theorem mdl_breakeven_threshold (L1 L2 Ljoint Kmodel : ℝ) :
    Ljoint + Kmodel < L1 + L2 ↔ Kmodel < (L1 + L2) - Ljoint := by
  constructor <;> intro h <;> linarith

/-- **Theorem 22.2(2) (Standing Present Two-Channel Memory vs. Non-Commutant Erasure):** -/
theorem standing_present_memory_vs_erasure {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {A : Fin m → Mat ι} {γ : Fin m → ℝ}
    (hγ : ∀ k, 0 < γ k) (hA : ∀ k, (A k).IsHermitian) (X : Mat ι) :
    (dissipator A γ X = 0 ↔ ∀ k, adC (A k) X = 0) ∧
      ((∃ k, adC (A k) X ≠ 0) → ((Xᴴ * dissipator A γ X).trace).re < 0) := by
  refine ⟨dissipator_eq_zero_iff hγ hA X, ?_⟩
  rintro ⟨k, hk⟩
  have hle := dissipator_quadratic_re_nonpos hγ hA X
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hexpand : ((Xᴴ * dissipator A γ X).trace).re =
        -(1 / 2) * ∑ j, γ j * (((adC (A j) X)ᴴ * adC (A j) X).trace).re := by
      have hc : (Xᴴ * dissipator A γ X).trace =
          (-(1 / 2) : ℂ) * ∑ j, (γ j : ℂ) * ((adC (A j) X)ᴴ * adC (A j) X).trace := by
        unfold dissipator
        rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pairing_hermitian (hA j) X]
      rw [hc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_sum, Complex.im_sum]
      have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [h1, h2]; simp only [neg_zero, zero_mul, sub_zero]
      congr 1; refine Finset.sum_congr rfl fun j _ => by simp [Complex.ofReal_re, Complex.ofReal_im]
    rw [hexpand] at heq
    have hsum0 : ∑ j, γ j * (((adC (A j) X)ᴴ * adC (A j) X).trace).re = 0 := by linarith
    have hterms : ∀ j ∈ Finset.univ, 0 ≤ γ j * (((adC (A j) X)ᴴ * adC (A j) X).trace).re :=
      fun j _ => mul_nonneg (hγ j).le (trace_conjTranspose_mul_self_re_nonneg _).1
    have hkj := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum0 k (Finset.mem_univ k)
    have hre0 : (((adC (A k) X)ᴴ * adC (A k) X).trace).re = 0 :=
      (mul_eq_zero.mp hkj).resolve_left (hγ k).ne'
    exact hk (eq_zero_of_trace_conjTranspose_mul_self_re_zero hre0)

/-- **Finite-Stage Borchers Obstruction (§24.2 Open Problem #1):** No strict half-sided modular
inclusion `Ad_u(N) ⊊ N` can exist on any finite DiR stage. -/
theorem borchers_finite_stage_obstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitary (Mat ι)) (N : StarSubalgebra ℂ (Mat ι))
    (hle : N.map (Ad u).toStarAlgHom ≤ N) :
    N.map (Ad u).toStarAlgHom = N := by
  have hsub_le : (N.map (Ad u).toStarAlgHom).toSubmodule ≤ N.toSubmodule := hle
  let f : Mat ι ≃ₗ[ℂ] Mat ι :=
    { toFun := fun A => (u : Mat ι) * A * star (u : Mat ι)
      invFun := fun A => star (u : Mat ι) * A * (u : Mat ι)
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
      left_inv := fun A => by
        calc star (u : Mat ι) * ((u : Mat ι) * A * star (u : Mat ι)) * (u : Mat ι)
            = (star (u : Mat ι) * (u : Mat ι)) * A * (star (u : Mat ι) * (u : Mat ι)) := by
              simp only [Matrix.mul_assoc]
          _ = A := by rw [Unitary.star_mul_self_of_mem u.2, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun A => by
        calc (u : Mat ι) * (star (u : Mat ι) * A * (u : Mat ι)) * star (u : Mat ι)
            = ((u : Mat ι) * star (u : Mat ι)) * A * ((u : Mat ι) * star (u : Mat ι)) := by
              simp only [Matrix.mul_assoc]
          _ = A := by rw [Unitary.mul_star_self_of_mem u.2, Matrix.one_mul, Matrix.mul_one] }
  have hmap_eq : (N.map (Ad u).toStarAlgHom).toSubmodule = N.toSubmodule.map f.toLinearMap := by
    ext X; constructor <;> (rintro ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩)
  have hfin : Module.finrank ℂ (N.map (Ad u).toStarAlgHom).toSubmodule =
      Module.finrank ℂ N.toSubmodule := by
    rw [hmap_eq]; exact LinearEquiv.finrank_map_eq f N.toSubmodule
  have hsub_eq : (N.map (Ad u).toStarAlgHom).toSubmodule = N.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hsub_le hfin
  ext X; exact SetLike.ext_iff.mp hsub_eq X

end DistinctionsDynamics
