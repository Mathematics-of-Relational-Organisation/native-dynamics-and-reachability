import Mathlib.Tactic

/-! # Response classes, hidden interleavings, and conditional cost accounting

This module concerns deterministic actions on an explicitly specified state
space and the readings supplied for those actions. All finite words are
admissible in the first section. A constrained protocol must first include
its controller, resources and admissibility in its represented state/domain;
free splicing is not inferred from a collection of separately legal words.

Continuation equivalence compares every future reading, rather than only the
present response. Its canonical quotient is constructed below. The module
does not choose the native families, extents, preparations or receiving
interface of DoD. A nonlinear state-recomputed native act can instantiate a
deterministic action, but its summary laws still require proof.

The interleaving theorem erases only actions proved to fix the entire chosen
summary. Its trajectory is indexed by visible actions. If a clock, resource
counter, or hidden-action count is observable, it belongs to the summary and
cannot be erased when it changes. No claim about physical elapsed time or a
joint stochastic record law follows from the deterministic theorem alone.

The final section is an algebraic consequence of explicit real-valued ledger
hypotheses. It neither proves an entropy decomposition nor proves that a
minimum-cost representative exists in an arbitrary native state class.
-/

namespace DistinctionsDynamics.ResponseClasses

section Continuations

variable {S A O Q : Type*}

/-- Execute a finite word in chronological order, recomputing each supplied
state update at the current state. -/
def run (step : A → S → S) : List A → S → S
  | [], s => s
  | a :: w, s => run step w (step a s)

/-- All finite future readings agree. The empty word includes the present
reading. No state-space or algebra isomorphism is imposed by this relation. -/
def ResponseEquivalent (step : A → S → S) (read : S → O) (s t : S) : Prop :=
  ∀ w, read (run step w s) = read (run step w t)

private theorem equivalent_now {step : A → S → S} {read : S → O} {s t : S}
    (h : ResponseEquivalent step read s t) : read s = read t := h []

private theorem equivalent_step {step : A → S → S} {read : S → O} {s t : S}
    (h : ResponseEquivalent step read s t) (a : A) :
    ResponseEquivalent step read (step a s) (step a t) := fun w => h (a :: w)

/-- Every relation preserving the current reading and preserved by every
action refines continuation equivalence. This is its coarsest sound,
action-stable quotient property, not an assumption of native closure. -/
theorem stable_relation_refines_response (step : A → S → S) (read : S → O)
    (R : S → S → Prop)
    (hread : ∀ s t, R s t → read s = read t)
    (hstep : ∀ a s t, R s t → R (step a s) (step a t))
    {s t : S} (h : R s t) : ResponseEquivalent step read s t := by
  intro w
  induction w generalizing s t with
  | nil => exact hread s t h
  | cons a w ih => exact ih (hstep a s t h)

/-- Conversely, continuation equivalence itself supplies such a stable
relation. Thus the criterion is necessary as well as sufficient. -/
theorem response_equivalent_iff_stable_relation (step : A → S → S)
    (read : S → O) (s t : S) :
    ResponseEquivalent step read s t ↔
      ∃ R : S → S → Prop, R s t ∧
        (∀ x y, R x y → read x = read y) ∧
        (∀ a x y, R x y → R (step a x) (step a y)) := by
  constructor
  · intro h
    exact ⟨ResponseEquivalent step read, h,
      fun _ _ hxy => equivalent_now hxy,
      fun a _ _ hxy => equivalent_step hxy a⟩
  · rintro ⟨R, h, hr, hs⟩
    exact stable_relation_refines_response step read R hr hs h

/-- The canonical response relation is an actual equivalence relation. -/
def responseSetoid (step : A → S → S) (read : S → O) : Setoid S where
  r := ResponseEquivalent step read
  iseqv := ⟨fun _ _ => rfl,
    fun h w => (h w).symm,
    fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

/-- An action on canonical response classes, well-defined by future closure. -/
def quotientStep (step : A → S → S) (read : S → O) (a : A) :
    Quotient (responseSetoid step read) → Quotient (responseSetoid step read) :=
  Quotient.map (step a) (fun _ _ h => equivalent_step h a)

/-- The present reading on a canonical response class. -/
def quotientRead (step : A → S → S) (read : S → O) :
    Quotient (responseSetoid step read) → O :=
  Quotient.lift read (fun _ _ h => equivalent_now h)

/-- Computing on response classes preserves every finite future reading. -/
theorem quotient_run_read (step : A → S → S) (read : S → O)
    (w : List A) (s : S) :
    quotientRead step read
      (run (quotientStep step read) w (Quotient.mk _ s)) = read (run step w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (step a s)

/-- A proposed surjective summary has unique induced actions exactly when
its equal-summary fibers are action-stable. Surjectivity avoids pretending
that the behavior on unreachable summary values was determined. -/
theorem unique_descent_iff_fiber_stable (summary : S → Q)
    (step : A → S → S) (hsurj : Function.Surjective summary) :
    (∃! update : A → Q → Q,
      ∀ a s, summary (step a s) = update a (summary s)) ↔
    (∀ a s t, summary s = summary t →
      summary (step a s) = summary (step a t)) := by
  classical
  constructor
  · rintro ⟨update, hupdate, _⟩ a s t hst
    rw [hupdate, hupdate, hst]
  · intro hstable
    let representative : Q → S := fun q => Classical.choose (hsurj q)
    have hrep : ∀ q, summary (representative q) = q :=
      fun q => Classical.choose_spec (hsurj q)
    let update : A → Q → Q := fun a q => summary (step a (representative q))
    have hupdate : ∀ a s, summary (step a s) = update a (summary s) := by
      intro a s
      exact hstable a s (representative (summary s)) (hrep (summary s)).symm
    refine ⟨update, hupdate, ?_⟩
    intro other hother
    funext a q
    obtain ⟨s, rfl⟩ := hsurj q
    exact (hother a s).symm.trans (hupdate a s)

/-- A summary that carries both the reading and each subsequent update is
sufficient for all future readings. Present-reading equality alone is not
the hypothesis. -/
theorem summary_equivalence_is_sound (summary : S → Q) (readout : Q → O)
    (step : A → S → S) (update : A → Q → Q)
    (hupdate : ∀ a s, summary (step a s) = update a (summary s))
    {s t : S} (hst : summary s = summary t) :
    ResponseEquivalent step (readout ∘ summary) s t := by
  apply stable_relation_refines_response step (readout ∘ summary)
    (fun x y => summary x = summary y) _ _ hst
  · intro x y hxy
    exact congrArg readout hxy
  · intro a x y hxy
    rw [hupdate, hupdate, hxy]

/-- Reversible evolution cannot merge distinct response classes when both
directions descend to the same summary. This is an exact finite-step claim;
it excludes neither asymptotic limits nor irreversible operations that use
discarded or freshly prepared resources. -/
theorem reversible_descent_reflects_classes (summary : S → Q)
    (forward backward : S → S) (forwardQ backwardQ : Q → Q)
    (hforward : ∀ s, summary (forward s) = forwardQ (summary s))
    (hbackward : ∀ s, summary (backward s) = backwardQ (summary s))
    (hinverse : Function.LeftInverse backward forward) (s t : S) :
    summary (forward s) = summary (forward t) ↔ summary s = summary t := by
  constructor
  · intro h
    have h' := congrArg backwardQ h
    rw [← hbackward, ← hbackward, hinverse, hinverse] at h'
    exact h'
  · intro h
    rw [hforward, hforward, h]

end Continuations

section Interleavings

variable {S Q R A H : Type*}

/-- The initial state followed by the state after every visible action. -/
def trajectory (step : A → S → S) : List A → S → List S
  | [], s => [s]
  | a :: w, s => s :: trajectory step w (step a s)

/-- Hidden and visible actions have separate labels, but both act on the
same complete state. -/
def interleavedStep (hidden : H → S → S) (visible : A → S → S) :
    H ⊕ A → S → S
  | Sum.inl h => hidden h
  | Sum.inr a => visible a

/-- Erase only the action labels whose invisibility will be explicitly
proved. The definition itself grants no right to erase their effects. -/
def visibleWord : List (H ⊕ A) → List A
  | [] => []
  | Sum.inl _ :: w => visibleWord w
  | Sum.inr a :: w => a :: visibleWord w

/-- Summary trajectory at visible boundaries; hidden actions are executed
but do not contribute an extra recorded position. -/
def visibleTrajectory (summary : S → Q) (hidden : H → S → S)
    (visible : A → S → S) : List (H ⊕ A) → S → List Q
  | [], s => [summary s]
  | Sum.inl h :: w, s => visibleTrajectory summary hidden visible w (hidden h s)
  | Sum.inr a :: w, s =>
      summary s :: visibleTrajectory summary hidden visible w (visible a s)

/-- All finite hidden interleavings implement the same summary computation,
including its entire visible-indexed trajectory, not just its endpoint. -/
theorem hidden_interleaving_descends (summary : S → Q)
    (hidden : H → S → S) (visible : A → S → S) (update : A → Q → Q)
    (hhidden : ∀ h s, summary (hidden h s) = summary s)
    (hvisible : ∀ a s, summary (visible a s) = update a (summary s))
    (w : List (H ⊕ A)) (s : S) :
    summary (run (interleavedStep hidden visible) w s) =
      run update (visibleWord w) (summary s) ∧
    visibleTrajectory summary hidden visible w s =
      trajectory update (visibleWord w) (summary s) := by
  induction w generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons event w ih =>
      cases event with
      | inl h =>
          simpa only [run, interleavedStep, visibleWord, visibleTrajectory, hhidden]
            using ih (hidden h s)
      | inr a =>
          obtain ⟨he, ht⟩ := ih (visible a s)
          constructor
          · simpa only [run, interleavedStep, visibleWord, hvisible] using he
          · simp only [visibleTrajectory, visibleWord, trajectory, ht, hvisible]

/-- Equal visible words and equal initial summaries suffice, even when the
full initial states and all hidden action sequences differ. -/
theorem same_visible_word_same_summary_history (summary : S → Q)
    (hidden : H → S → S) (visible : A → S → S) (update : A → Q → Q)
    (hhidden : ∀ h s, summary (hidden h s) = summary s)
    (hvisible : ∀ a s, summary (visible a s) = update a (summary s))
    {u v : List (H ⊕ A)} {s t : S}
    (hword : visibleWord u = visibleWord v) (hstate : summary s = summary t) :
    summary (run (interleavedStep hidden visible) u s) =
      summary (run (interleavedStep hidden visible) v t) ∧
    visibleTrajectory summary hidden visible u s =
      visibleTrajectory summary hidden visible v t := by
  obtain ⟨hu, htu⟩ := hidden_interleaving_descends summary hidden visible update
    hhidden hvisible u s
  obtain ⟨hv, htv⟩ := hidden_interleaving_descends summary hidden visible update
    hhidden hvisible v t
  constructor
  · rw [hu, hv, hword, hstate]
  · rw [htu, htv, hword, hstate]

/-- Closed summaries compose: a second boundary may summarize the first
without reopening the eliminated internal arrangement. -/
theorem hierarchical_summary_descent (inner : S → Q) (outer : Q → R)
    (step : A → S → S) (innerStep : A → Q → Q) (outerStep : A → R → R)
    (hinner : ∀ a s, inner (step a s) = innerStep a (inner s))
    (houter : ∀ a q, outer (innerStep a q) = outerStep a (outer q))
    (w : List A) (s : S) :
    (outer ∘ inner) (run step w s) = run outerStep w ((outer ∘ inner) s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      simpa only [run, Function.comp_apply, hinner, houter] using ih (step a s)

end Interleavings

section ClassAccounting

variable {S Q : Type*}

/-- An attained class minimum on every occupied summary fiber. This is a
hypothesis to verify, not a definition that ensures minima exist. -/
def IsClassMinimum (summary : S → Q) (nodeCost : S → ℝ) (minimum : Q → ℝ) : Prop :=
  (∀ s, minimum (summary s) ≤ nodeCost s) ∧
    ∀ s, ∃ t, summary t = summary s ∧ nodeCost t = minimum (summary s)

/-- If two proposed class minima satisfy their lower-bound and attainment
obligations, their values agree on every occupied class. -/
theorem class_minimum_unique (summary : S → Q) (nodeCost : S → ℝ)
    (first second : Q → ℝ)
    (hfirst : IsClassMinimum summary nodeCost first)
    (hsecond : IsClassMinimum summary nodeCost second) (s : S) :
    first (summary s) = second (summary s) := by
  obtain ⟨t, ht, hcost⟩ := hfirst.2 s
  obtain ⟨u, hu, hcost'⟩ := hsecond.2 s
  have hle := hfirst.1 u
  have hge := hsecond.1 t
  rw [hu, hcost'] at hle
  rw [ht, hcost] at hge
  exact le_antisymm hle hge

/-- Internal cost in excess of the specified attained class minimum. The
word hidden refers only to the chosen response summary, not zero cost. -/
def hiddenExcess (summary : S → Q) (nodeCost : S → ℝ) (minimum : Q → ℝ)
    (s : S) : ℝ := nodeCost s - minimum (summary s)

/-- The minimum property makes the residual nonnegative and identifies
exactly when a state is a minimum-cost representative of its response class. -/
theorem hidden_excess_nonnegative_and_zero (summary : S → Q)
    (nodeCost : S → ℝ) (minimum : Q → ℝ)
    (hmin : IsClassMinimum summary nodeCost minimum) (s : S) :
    0 ≤ hiddenExcess summary nodeCost minimum s ∧
    (hiddenExcess summary nodeCost minimum s = 0 ↔
      nodeCost s = minimum (summary s)) :=
  ⟨sub_nonneg.mpr (hmin.1 s), sub_eq_zero⟩

/-- UPR accounting across any two represented states. The exact decomposition
and total preservation are explicit hypotheses. The first equality retains
class, hidden, exterior and correlation costs; the second states the sharper
balance when the response class has not changed. No discarded cost vanishes. -/
theorem class_upr_balance (summary : S → Q) (minimum : Q → ℝ)
    (total nodeCost exterior correlation : S → ℝ)
    (hledger : ∀ s, total s = nodeCost s + exterior s + correlation s)
    {s t : S} (hupr : total t = total s) :
    (minimum (summary t) - minimum (summary s)) +
      (hiddenExcess summary nodeCost minimum t -
        hiddenExcess summary nodeCost minimum s) +
      (exterior t - exterior s) + (correlation t - correlation s) = 0 ∧
    (summary t = summary s →
      hiddenExcess summary nodeCost minimum t -
          hiddenExcess summary nodeCost minimum s =
        -((exterior t - exterior s) + (correlation t - correlation s))) := by
  have htotal := hupr
  rw [hledger, hledger] at htotal
  constructor
  · simp only [hiddenExcess]
    linarith
  · intro hclass
    simp only [hiddenExcess, hclass]
    linarith

end ClassAccounting

end DistinctionsDynamics.ResponseClasses
