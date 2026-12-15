import DistinctionsDynamics.NativeResponse
import DistinctionsCore.WorkBalance

/-! # Native receiving registration and its exact limits

`Registers R ρ σ` means that the actual reading restriction on the fixed
receiver algebra `R` changes between two states. It is equivalent to a change
in the probability of at least one nontrivial binary projection of `R`.
This is an ensemble reading change, not a selected individual outcome or a
durable memory. It is distinct from DiR's scalar `registered` cost.

A native act in a commuting source algebra cannot cause this registration;
nor can a native act change its own reading restriction. Registration therefore
requires an acting algebra that does not lie in the receiver's commutant and
a receiver not contained in the acting algebra. These are necessary conditions,
not sufficient interaction or occurrence laws.

The displacement and cost statements use actual DiR own densities and native
acts. Support containment is stated where needed for positivity. Frame
covariance and a static response match are not themselves receiving events.
-/

namespace DistinctionsDynamics.ReciprocalRegistration

open DistinctionsCore Matrix
open NativeResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R N : StarSubalgebra ℂ (Mat ι)} {ρ σ : State ι}

/-- Change of the complete reading restriction on a fixed receiver algebra. -/
def Registers (R : StarSubalgebra ℂ (Mat ι)) (ρ σ : State ι) : Prop :=
  ownDensity R σ ≠ ownDensity R ρ

/-- Binary projections separate reading restrictions. Equality only on a
specified small collection of binary tests is not enough for this statement. -/
theorem readsSame_of_binary_readings
    (h : ∀ P ∈ R, IsProj P → reading ρ P = reading σ P) : ReadsSame R ρ σ := by
  have hherm : ∀ A ∈ R, A.IsHermitian → reading ρ A = reading σ A := by
    intro A hAR hA
    rw [eq_sum_spectralProj hA]
    simp only [reading, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hP := h (spectralProj hA lam) (spectralProj_mem R hA hAR lam)
      (spectralProj_isProj hA lam)
    simpa only [reading] using congrArg (fun z : ℂ => (lam : ℂ) • z) hP
  intro A hAR
  rw [eq_hermitianPart A, reading_add, reading_add, reading_smul, reading_smul]
  rw [hherm _ (hermitianPart_mem hAR true) (hermitianPart_isHermitian A true),
    hherm _ (hermitianPart_mem hAR false) (hermitianPart_isHermitian A false)]

/-- A changed receiver restriction has a genuine nontrivial binary test
witness, and any such changed reading certifies a changed restriction. -/
theorem registers_iff_binary_reading_changed :
    Registers R ρ σ ↔ ∃ P ∈ R, IsProj P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      reading σ P ≠ reading ρ P := by
  constructor
  · intro hreg
    by_contra hno
    push Not at hno
    apply hreg
    apply readsSame_iff_ownDensity_eq.mp
    apply readsSame_of_binary_readings
    intro P hPR hP
    by_cases h0 : P = 0
    · simp [h0, reading_zero]
    by_cases h1 : P = 1
    · simp [h1, reading_one]
    exact hno P hPR hP h0 h1
  · rintro ⟨P, hPR, _, _, _, hne⟩ heq
    exact hne ((readsSame_iff_ownDensity_eq.mpr heq) P hPR)

/-- Binary projection readings are real, so the witness can equivalently
be stated as a difference of real probabilities. -/
theorem binary_reading_ne_iff_real_ne {P : Mat ι} (hP : IsProj P) :
    reading σ P ≠ reading ρ P ↔ (reading σ P).re ≠ (reading ρ P).re := by
  constructor
  · intro h hreal
    apply h
    apply Complex.ext hreal
    rw [reading_im σ hP.isHermitian, reading_im ρ hP.isHermitian]
  · intro h heq
    exact h (congrArg Complex.re heq)

/-- A native source act cannot change the reading restriction of a commuting
receiver, regardless of correlations in the full state. -/
theorem commuting_source_no_registration
    (hNR : N ≤ commutant (R : Set (Mat ι))) (ρ : State ι) (t : ℝ) :
    ¬ Registers R ρ (actState N ρ t) := by
  intro h
  exact h (readsSame_iff_ownDensity_eq.mp (native_hidden_blind hNR ρ t))

/-- A family does not register its own intrinsic native act as a change of
its own density; neither does any receiver contained in that family. -/
theorem contained_receiver_no_registration (hRN : R ≤ N) (ρ : State ι) (t : ℝ) :
    ¬ Registers R ρ (actState N ρ t) := by
  intro h
  exact h (ownDensity_actState_of_le hRN t)

/-- Actual receiving registration demands both of these nontrivial algebraic
positions. Their satisfaction alone does not force registration. -/
theorem native_registration_requires_crossing (t : ℝ)
    (h : Registers R ρ (actState N ρ t)) :
    ¬ N ≤ commutant (R : Set (Mat ι)) ∧ ¬ R ≤ N :=
  ⟨fun hNR => commuting_source_no_registration hNR ρ t h,
   fun hRN => contained_receiver_no_registration hRN ρ t h⟩

/-- The binary witness must lie outside the acting algebra and fail to
commute with its actual own density. This is a state-dependent necessary
condition, stronger than merely checking the two algebra inclusions. -/
theorem native_registration_binary_witness (t : ℝ)
    (h : Registers R ρ (actState N ρ t)) :
    ∃ P ∈ R, IsProj P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      reading (actState N ρ t) P ≠ reading ρ P ∧
      P ∉ N ∧ ¬ Commute P (ownDensity N ρ) := by
  obtain ⟨P, hPR, hP, hP0, hP1, hread⟩ := registers_iff_binary_reading_changed.mp h
  exact ⟨P, hPR, hP, hP0, hP1, hread,
    fun hPN => hread (reading_actState t hPN),
    fun hc => hread (reading_actState_of_commute hc t)⟩

/-- Simultaneously transporting a state and its test preserves the reading.
This covariance identity does not describe a receiver changing at a fixed test. -/
theorem transported_test_reading (u : unitary (Mat ι)) (ρ : State ι) (P : Mat ι) :
    reading (ρ.conj u) (Ad u P) = reading ρ P := reading_conj_Ad u ρ P

/-- Actual registration is frame covariant when both endpoint states and
the receiver algebra are transported together. -/
theorem registration_transport_iff (u : unitary (Mat ι)) :
    Registers (R.map (Ad u).toStarAlgHom) (ρ.conj u) (σ.conj u) ↔ Registers R ρ σ := by
  unfold Registers
  rw [ownDensity_map, ownDensity_map]
  exact not_congr (Ad u).injective.eq_iff

/-- A static equality of own instances is precisely absence of a change on
that fixed interface; it does not certify an interaction that produced it. -/
theorem no_registration_iff_same_instance :
    ¬ Registers R ρ σ ↔ ReadsSame R σ ρ := by
  rw [Registers, not_not, readsSame_iff_ownDensity_eq]

/-- Under explicit support containment, registration is equivalent to
strictly positive native state displacement. A scalar cost difference alone
is not used as the criterion. -/
theorem native_registration_iff_positive_displacement (t : ℝ)
    (hsupp : spectralProj (ownDensity_isHermitian R ρ) 0 *
      ownDensity R (actState N ρ t) = 0) :
    Registers R ρ (actState N ρ t) ↔
      0 < WorkBalance.stateDisp R ρ (actState N ρ t) := by
  obtain ⟨hnonneg, _, _, hzero⟩ := WorkBalance.stateDisp_nonneg_and_eq_zero_iff hsupp
  change ownDensity R (actState N ρ t) ≠ ownDensity R ρ ↔ _
  constructor
  · intro h
    exact lt_of_le_of_ne hnonneg (fun hz => h (hzero.mp hz.symm))
  · intro h heq
    exact (ne_of_gt h) (hzero.mpr heq)

/-- Exact finite accounting for the actual receiver state under a native
act. The slope-pairing term remains explicit: displacement and receiver cost
change are not interchangeable. -/
theorem native_registration_cost_identity (t : ℝ) :
    ownCost R (actState N ρ t) - ownCost R ρ =
      WorkBalance.stateDisp R ρ (actState N ρ t) +
      (ownTrace R ((ownDensity R (actState N ρ t) - ownDensity R ρ) * slope R ρ)).re := by
  rw [WorkBalance.stateDisp_eq_work_sub_slope]
  ring

/-- A unique solution to a covariant matrix consistency condition depending
only on the full state cannot break that state's stabilizer. Consequently the
solution commutes with the state. No selector or generator is added as an axiom;
this is a conditional obstruction on a proposed uniqueness proof. The statement
does not cover conditions with additional relational/algebraic arguments. -/
theorem unique_covariant_consistency_commutes
    (consistent : State ι → Mat ι → Prop)
    (hcov : ∀ (u : unitary (Mat ι)) (τ : State ι) (K : Mat ι),
      consistent τ K → consistent (τ.conj u) (Ad u K))
    (hunique : ∃! K, consistent ρ K) {K : Mat ι} (hK : consistent ρ K) :
    Commute K ρ.M := by
  apply commute_of_forall_expI_conj ρ.isHermitian
  intro t
  let u : unitary (Mat ι) := ⟨expI ρ.M t, expI_mem_unitary ρ.isHermitian t⟩
  have hstate : ρ.conj u = ρ := by
    ext1
    change expI ρ.M t * ρ.M * star (expI ρ.M t) = ρ.M
    exact conj_eq_of_commute (expI_mem_unitary ρ.isHermitian t)
      (commute_expI (Commute.refl ρ.M) t)
  have hcarried : consistent ρ (Ad u K) := by
    have hc := hcov u ρ K hK
    rwa [hstate] at hc
  obtain ⟨K₀, _, huniq⟩ := hunique
  exact (huniq (Ad u K) hcarried).trans (huniq K hK).symm

/-- Under the same narrow hypotheses, using that unique solution as a
commutator generator gives zero instantaneous motion of the full state. -/
theorem unique_covariant_consistency_zero_tangent
    (consistent : State ι → Mat ι → Prop)
    (hcov : ∀ (u : unitary (Mat ι)) (τ : State ι) (K : Mat ι),
      consistent τ K → consistent (τ.conj u) (Ad u K))
    (hunique : ∃! K, consistent ρ K) {K : Mat ι} (hK : consistent ρ K) :
    Complex.I • (K * ρ.M - ρ.M * K) = 0 := by
  rw [(unique_covariant_consistency_commutes consistent hcov hunique hK).eq,
    sub_self, smul_zero]

end DistinctionsDynamics.ReciprocalRegistration
