import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Ker

/-! The least invariant linear space for a family of maps. The same
construction applies to effects and to state differences. The right fold
pulls a terminal effect back through a chronological word. Applying it to
state vectors reverses the word, which preserves the set of all words. -/

namespace DistinctionsDynamics.LinearClosure

variable {K V I A : Type*} [Field K] [AddCommGroup V] [Module K V]
  (T : I → V →ₗ[K] V) (S : Set V)

def along (x : V) (w : List I) : V := w.foldr (fun i y => T i y) x

def generated : Submodule K V :=
  Submodule.span K {y | ∃ x ∈ S, ∃ w : List I, along T x w = y}

theorem word_mem {x : V} (hx : x ∈ S) (w : List I) : along T x w ∈ generated T S :=
  Submodule.subset_span ⟨x, hx, w, rfl⟩

theorem contains {x : V} (hx : x ∈ S) : x ∈ generated T S :=
  word_mem T S hx []

theorem invariant (i : I) {x : V} (hx : x ∈ generated T S) :
    T i x ∈ generated T S := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, w, rfl⟩ := hy
    exact word_mem T S hx (i :: w)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (generated T S).add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using (generated T S).smul_mem r hx

theorem minimal {U : Submodule K V} (seed : ∀ x ∈ S, x ∈ U)
    (closed : ∀ i x, x ∈ U → T i x ∈ U) : generated T S ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, w, rfl⟩
  induction w with
  | nil => exact seed x hx
  | cons i w ih => exact closed i _ ih

theorem singleton_span (x : V) :
    generated T {x} = Submodule.span K (Set.range (along T x)) := by
  unfold generated
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_range, exists_eq_left]

/-- A hidden choice is harmless precisely when the corresponding actions
agree on the full generated space, including the original tests. -/
theorem common_iff (label : I → A) :
    (∀ x ∈ S, ∀ u v : List I, u.map label = v.map label → along T x u = along T x v) ↔
    ∀ i j, label i = label j → generated T S ≤ LinearMap.ker (T i - T j) := by
  constructor
  · intro h i j e
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, w, rfl⟩
    exact sub_eq_zero.mpr (h x hx (i :: w) (j :: w) (by simp only [List.map_cons, e]))
  · intro h x hx u
    induction u with
    | nil =>
      rintro (_|⟨j,v⟩) e
      · rfl
      · cases e
    | cons i u ih =>
      rintro (_|⟨j,v⟩) e
      · cases e
      simp only [List.map_cons, List.cons.injEq] at e
      have eq : T i (along T x v) - T j (along T x v) = 0 :=
        h i j e.1 (word_mem T S hx v)
      exact (congrArg (T i) (ih v e.2)).trans (sub_eq_zero.mp eq)

end DistinctionsDynamics.LinearClosure
