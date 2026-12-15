import DistinctionsCore.Compose
import DistinctionsDynamics.ResponseClasses

/-! # Response classes for DiR's state-recomputed native acts

Agreement means equality of every reading in a specified visible algebra `R`.
For an acting algebra contained in `R`, the native own density, slope, and unitary
are determined by those readings. Thus the native act descends to response
classes, despite its dependence on the current full state. An unconditioned
native act contained in the commutant of `R` is the identity on these classes.

The action labels and extents are held fixed when comparing visible responses.
No occurrence selector, unrestricted cross-boundary interaction, postselected
measurement, or physical identification is asserted here. All matrix results
below use the existing DiR `State`, `ownDensity`, and `actState` constructions.
-/

namespace DistinctionsDynamics.NativeResponse

open DistinctionsCore Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R N : StarSubalgebra ℂ (Mat ι)} {ρ σ : State ι}

/-- Equality of the complete reading restriction to a visible algebra. -/
def ReadsSame (R : StarSubalgebra ℂ (Mat ι)) (ρ σ : State ι) : Prop :=
  ∀ A ∈ R, reading ρ A = reading σ A

theorem ReadsSame.refl (R : StarSubalgebra ℂ (Mat ι)) (ρ : State ι) :
    ReadsSame R ρ ρ := fun _ _ => rfl

theorem ReadsSame.symm (h : ReadsSame R ρ σ) : ReadsSame R σ ρ :=
  fun A hA => (h A hA).symm

theorem ReadsSame.trans {τ : State ι} (h₁ : ReadsSame R ρ σ)
    (h₂ : ReadsSame R σ τ) : ReadsSame R ρ τ :=
  fun A hA => (h₁ A hA).trans (h₂ A hA)

/-- The existing DiR own density is a complete representative of the reading
restriction; this does not identify the ambient full states. -/
theorem readsSame_iff_ownDensity_eq :
    ReadsSame R ρ σ ↔ ownDensity R ρ = ownDensity R σ := by
  constructor
  · exact ownDensity_eq_of_reading_eq
  · intro h A hA
    rw [← ownTrace_ownDensity_mul R ρ hA, ← ownTrace_ownDensity_mul R σ hA, h]

theorem ReadsSame.restrict (h : ReadsSame R ρ σ) (hNR : N ≤ R) :
    ReadsSame N ρ σ := fun A hA => h A (hNR hA)

/-- The native generator is recomputed from the state, but cannot depend on
invisible distinctions when the acting algebra is contained in `R`. -/
theorem native_unitary_eq (h : ReadsSame R ρ σ) (hNR : N ≤ R) (t : ℝ) :
    actU N ρ t = actU N σ t :=
  actU_eq_of_reading_eq (h.restrict hNR) t

/-- Native visible actions preserve equality of visible restrictions. This is
proved from DiR's native law, not posited as a transition-law assumption. -/
theorem native_visible_congr (h : ReadsSame R ρ σ) (hNR : N ≤ R) (t : ℝ) :
    ReadsSame R (actState N ρ t) (actState N σ t) := by
  apply readsSame_iff_ownDensity_eq.mpr
  rw [ownDensity_actState_of_ge hNR t, ownDensity_actState_of_ge hNR t]
  simp only [Ad_apply]
  rw [native_unitary_eq h hNR t, readsSame_iff_ownDensity_eq.mp h]

/-- An unconditioned native act in the commutant is invisible on `R`, even when
the full state has correlations across `R` and its commutant. -/
theorem native_hidden_blind (hNR : N ≤ commutant (R : Set (Mat ι)))
    (ρ : State ι) (t : ℝ) : ReadsSame R (actState N ρ t) ρ :=
  readsSame_iff_ownDensity_eq.mpr (ownDensity_actState_of_ge_commutant hNR t)

/-- Either side may undergo its own hidden act, with unrelated extent and
hidden algebra, without breaking equality of visible restrictions. -/
theorem native_hidden_congr {M : StarSubalgebra ℂ (Mat ι)}
    (h : ReadsSame R ρ σ) (hNR : N ≤ commutant (R : Set (Mat ι)))
    (hMR : M ≤ commutant (R : Set (Mat ι))) (s t : ℝ) :
    ReadsSame R (actState N ρ s) (actState M σ t) :=
  (native_hidden_blind hNR ρ s).trans (h.trans (native_hidden_blind hMR σ t).symm)

/-- In this contained-or-commutant action class the visible algebra's own
cost is preserved. This follows from native unitary transport; it is not an
assumed entropy ledger, and it does not imply attraction or recovery. -/
theorem native_ownCost_preserved
    (hNR : N ≤ commutant (R : Set (Mat ι)) ∨ N ≤ R) (ρ : State ι) (t : ℝ) :
    ownCost R (actState N ρ t) = ownCost R ρ := by
  rw [ownCost, ownCost, ownEntropy, ownEntropy,
    ownTrace_cfc_ownDensity_actState hNR t]

/-- Reading classes are an actual quotient of DiR states. -/
def responseSetoid (R : StarSubalgebra ℂ (Mat ι)) : Setoid (State ι) where
  r := ReadsSame R
  iseqv := ⟨ReadsSame.refl R, ReadsSame.symm, ReadsSame.trans⟩

def ResponseClass (R : StarSubalgebra ℂ (Mat ι)) := Quotient (responseSetoid R)

def responseClass (R : StarSubalgebra ℂ (Mat ι)) (ρ : State ι) : ResponseClass R :=
  Quotient.mk (responseSetoid R) ρ

theorem responseClass_eq_iff : responseClass R ρ = responseClass R σ ↔ ReadsSame R ρ σ :=
  Quotient.eq

/-- The induced native action on the quotient requires only a visible algebra
inclusion. No hidden-state representative is selected as extra data. -/
noncomputable def visibleAction (hNR : N ≤ R) (t : ℝ) : ResponseClass R → ResponseClass R :=
  Quotient.map (fun ρ => actState N ρ t) (fun _ _ h => native_visible_congr h hNR t)

theorem visibleAction_responseClass (hNR : N ≤ R) (t : ℝ) (ρ : State ι) :
    visibleAction hNR t (responseClass R ρ) = responseClass R (actState N ρ t) := rfl

theorem hidden_responseClass (hNR : N ≤ commutant (R : Set (Mat ι)))
    (ρ : State ι) (t : ℝ) : responseClass R (actState N ρ t) = responseClass R ρ :=
  responseClass_eq_iff.mpr (native_hidden_blind hNR ρ t)

/-- A visible label fixes both its contained acting algebra and its extent.
This records the scope of comparison; it does not derive a selector. -/
def VisibleLabel (R : StarSubalgebra ℂ (Mat ι)) :=
  {N : StarSubalgebra ℂ (Mat ι) // N ≤ R} × ℝ

/-- A hidden label likewise carries its commutant inclusion proof. -/
def HiddenLabel (R : StarSubalgebra ℂ (Mat ι)) :=
  {N : StarSubalgebra ℂ (Mat ι) // N ≤ commutant (R : Set (Mat ι))} × ℝ

noncomputable def nativeVisible (a : VisibleLabel R) (ρ : State ι) : State ι :=
  actState a.1.1 ρ a.2

noncomputable def nativeHidden (h : HiddenLabel R) (ρ : State ι) : State ι :=
  actState h.1.1 ρ h.2

noncomputable def quotientVisible (a : VisibleLabel R) : ResponseClass R → ResponseClass R :=
  visibleAction a.1.2 a.2

/-- In this explicitly delimited native action class, present full-algebra
reading agreement is exactly continuation response equivalence. -/
theorem readsSame_iff_native_response_equivalent :
    ReadsSame R ρ σ ↔
      ResponseClasses.ResponseEquivalent
        (ResponseClasses.interleavedStep (nativeHidden (R := R)) (nativeVisible (R := R)))
        (ownDensity R) ρ σ := by
  constructor
  · intro h
    apply ResponseClasses.stable_relation_refines_response _ _ (ReadsSame R) _ _ h
    · intro x y hxy
      exact readsSame_iff_ownDensity_eq.mp hxy
    · intro event x y hxy
      cases event with
      | inl h => exact native_hidden_congr hxy h.1.2 h.1.2 h.2 h.2
      | inr a => exact native_visible_congr hxy a.1.2 a.2
  · intro h
    exact readsSame_iff_ownDensity_eq.mpr (h [])

/-- The abstract erasure theorem applies to actual state-recomputed DiR
native acts. It preserves the whole visible-indexed trajectory. Hidden event
counts or physical elapsed times are not readings of this quotient. -/
theorem native_interleaving_descends
    (w : List (HiddenLabel R ⊕ VisibleLabel R)) (ρ : State ι) :
    responseClass R
        (ResponseClasses.run
          (ResponseClasses.interleavedStep nativeHidden nativeVisible) w ρ) =
      ResponseClasses.run quotientVisible (ResponseClasses.visibleWord w) (responseClass R ρ) ∧
    ResponseClasses.visibleTrajectory (responseClass R) nativeHidden nativeVisible w ρ =
      ResponseClasses.trajectory quotientVisible (ResponseClasses.visibleWord w)
        (responseClass R ρ) := by
  apply ResponseClasses.hidden_interleaving_descends
  · intro h s
    exact hidden_responseClass h.1.2 s h.2
  · intro a s
    exact (visibleAction_responseClass a.1.2 a.2 s).symm

/-- Hidden histories and ambient initial states can differ arbitrarily
within the proven class. Equality of visible action words and initial visible
readings suffices for equality of every visible-indexed response class. -/
theorem same_visible_word_same_native_history
    {u v : List (HiddenLabel R ⊕ VisibleLabel R)} (h : ReadsSame R ρ σ)
    (hword : ResponseClasses.visibleWord u = ResponseClasses.visibleWord v) :
    responseClass R
        (ResponseClasses.run
          (ResponseClasses.interleavedStep nativeHidden nativeVisible) u ρ) =
      responseClass R
        (ResponseClasses.run
          (ResponseClasses.interleavedStep nativeHidden nativeVisible) v σ) ∧
    ResponseClasses.visibleTrajectory (responseClass R) nativeHidden nativeVisible u ρ =
      ResponseClasses.visibleTrajectory (responseClass R) nativeHidden nativeVisible v σ := by
  exact ResponseClasses.same_visible_word_same_summary_history (responseClass R)
    nativeHidden nativeVisible quotientVisible
    (fun h s => hidden_responseClass h.1.2 s h.2)
    (fun a s => (visibleAction_responseClass a.1.2 a.2 s).symm)
    hword (responseClass_eq_iff.mpr h)

end DistinctionsDynamics.NativeResponse
