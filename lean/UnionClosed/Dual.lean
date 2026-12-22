import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-!
# Counting unions of edges

`E` is a family of edges, that is, of sets of vertices. The *rows* are the unions of edges. For a
row `W` that contains the vertex `x`, a *blocker* is a vertex `y ≠ x` that lies in every edge `e`
with `x ∈ e ⊆ W`. Then `y` cannot be removed from `W`, because `x` would lose all its edges.
-/

open Finset

namespace UnionClosed

variable {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V))

/-- The unions of edges, including the empty union. -/
def rows : Finset (Finset V) := {W | ∀ x ∈ W, ∃ e ∈ E, x ∈ e ∧ e ⊆ W}

/-- The unions of edges that contain `x`. -/
def rowsAt (x : V) : Finset (Finset V) := {W ∈ rows E | x ∈ W}

/-- The blockers of `W` at `x`. -/
def blockers (x : V) (W : Finset V) : Finset V := {y | y ≠ x ∧ ∀ e ∈ E, x ∈ e → e ⊆ W → y ∈ e}

/-- The inequality at `x` that is contradictory if it holds at every vertex. -/
def Good (x : V) : Prop :=
  #(rows E) + ∑ W ∈ rowsAt E x, #(blockers E x W) < 2 * #(rowsAt E x)

variable {E}

lemma mem_rows {W : Finset V} : W ∈ rows E ↔ ∀ x ∈ W, ∃ e ∈ E, x ∈ e ∧ e ⊆ W := by
  simp [rows]

lemma mem_rowsAt {x : V} {W : Finset V} : W ∈ rowsAt E x ↔ W ∈ rows E ∧ x ∈ W := by
  simp [rowsAt]

lemma mem_blockers {x y : V} {W : Finset V} :
    y ∈ blockers E x W ↔ y ≠ x ∧ ∀ e ∈ E, x ∈ e → e ⊆ W → y ∈ e := by
  simp [blockers]

/-- Adding an edge to a row gives a row. -/
lemma union_mem_rows {W e : Finset V} (hW : W ∈ rows E) (he : e ∈ E) : W ∪ e ∈ rows E := by
  refine mem_rows.2 fun x hx => ?_
  rcases mem_union.1 hx with h | h
  · obtain ⟨f, hf, hxf, hfW⟩ := mem_rows.1 hW x h
    exact ⟨f, hf, hxf, hfW.trans subset_union_left⟩
  · exact ⟨e, he, h, subset_union_right⟩

lemma union_mem_rowsAt {x : V} {W e : Finset V} (hW : W ∈ rowsAt E x) (he : e ∈ E) :
    W ∪ e ∈ rowsAt E x :=
  mem_rowsAt.2 ⟨union_mem_rows (mem_rowsAt.1 hW).1 he, mem_union_left _ (mem_rowsAt.1 hW).2⟩

/-- Among the rows that contain `y`, those from which `y` can be removed are no more than the rows
without `y`. All others have `y` as a blocker at some vertex. -/
lemma deletion (y : V) :
    2 * #(rowsAt E y) ≤ #(rows E) + ∑ x, #{W ∈ rowsAt E x | y ∈ blockers E x W} := by
  have h1 : #{W ∈ rowsAt E y | W.erase y ∈ rows E} ≤ #{W ∈ rows E | y ∉ W} := by
    refine card_le_card_of_injOn (fun W => W.erase y) (fun W hW => ?_) fun W hW W' hW' h => ?_
    · exact mem_filter.2 ⟨(mem_filter.1 hW).2, notMem_erase y W⟩
    · have hy := (mem_rowsAt.1 (mem_filter.1 hW).1).2
      have hy' := (mem_rowsAt.1 (mem_filter.1 hW').1).2
      rw [← insert_erase hy, ← insert_erase hy']
      exact congrArg _ h
  have h2 : {W ∈ rowsAt E y | ¬ W.erase y ∈ rows E} ⊆
      univ.biUnion fun x => {W ∈ rowsAt E x | y ∈ blockers E x W} := by
    intro W hW
    obtain ⟨hWy, hn⟩ := mem_filter.1 hW
    have hWr := (mem_rowsAt.1 hWy).1
    rw [mem_rows] at hn
    push Not at hn
    obtain ⟨x, hx, h⟩ := hn
    obtain ⟨hxy, hxW⟩ := mem_erase.1 hx
    refine mem_biUnion.2 ⟨x, mem_univ x, mem_filter.2 ⟨mem_rowsAt.2 ⟨hWr, hxW⟩,
      mem_blockers.2 ⟨hxy.symm, fun e he hxe heW => ?_⟩⟩⟩
    by_contra hye
    exact h e he hxe (subset_erase.2 ⟨heW, hye⟩)
  have h3 := (card_le_card h2).trans card_biUnion_le
  have h4 := card_filter_add_card_filter_not (s := rowsAt E y) (fun W => W.erase y ∈ rows E)
  have h5 : #(rowsAt E y) + #{W ∈ rows E | y ∉ W} = #(rows E) :=
    card_filter_add_card_filter_not (s := rows E) (fun W => y ∈ W)
  omega

variable (E) in
/-- **The counting principle.** The inequality `Good` fails at some vertex. -/
theorem exists_not_good [Nonempty V] : ∃ x, ¬ Good E x := by
  by_contra! h
  have h1 : ∑ x, (#(rows E) + ∑ W ∈ rowsAt E x, #(blockers E x W)) < ∑ x, 2 * #(rowsAt E x) :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x
  have h2 : ∑ y, 2 * #(rowsAt E y) ≤
      ∑ y, (#(rows E) + ∑ x, #{W ∈ rowsAt E x | y ∈ blockers E x W}) :=
    sum_le_sum fun y _ => deletion y
  have h3 : ∑ y : V, ∑ x, #{W ∈ rowsAt E x | y ∈ blockers E x W} =
      ∑ x, ∑ W ∈ rowsAt E x, #(blockers E x W) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun W _ => ?_
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_add_distrib] at h1 h2
  omega

end UnionClosed
