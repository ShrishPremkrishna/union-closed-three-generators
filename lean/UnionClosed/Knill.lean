import UnionClosed.Local

/-!
# Knill's theorem: edges with at most two vertices
-/

open Finset

namespace UnionClosed

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- If all edges have at most two vertices, then some edge lies in at most half of the rows. -/
theorem knill_dual [Nonempty V] (hd : ∀ e ∈ E, #e ≤ 2) (cover : ∀ x, ∃ e ∈ E, x ∈ e) :
    ¬ Majority E := by
  intro maj
  obtain ⟨x, hx⟩ := exists_not_good E
  apply hx
  obtain ⟨e, he, f, hf, hxe, hxf, hef⟩ := exists_two_edges maj (cover x)
  -- `x` is the only common vertex of `e` and `f`
  have inter : ∀ y, y ∈ e → y ∈ f → y = x := by
    intro y hye hyf
    by_contra hy
    have h2 : #({x, y} : Finset V) = 2 := card_pair (Ne.symm hy)
    have hse : ({x, y} : Finset V) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hxe, hye]) (by rw [h2]; exact hd e he)
    have hsf : ({x, y} : Finset V) = f := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hxf, hyf]) (by rw [h2]; exact hd f hf)
    exact hef (hse.symm.trans hsf)
  refine good_of_average maj (S := {e, f}) (by simp) (by simp [he, hf, hxe, hxf]) ?_
  rw [card_pair hef]
  refine Nat.mul_le_mul_left 2 (sum_le_sum fun W hW => ?_)
  have hB := card_blockers_le hd hW
  by_cases h1 : e ⊆ W
  · by_cases h2 : f ⊆ W
    · -- both edges are present, and there is no blocker
      have : blockers E x W = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hyx, h⟩ := mem_blockers.1 hy
        exact hyx (inter y (h e he hxe h1) (h f hf hxf h2))
      rw [this]
      simp
    · exact hB.trans (card_pos.2 ⟨f, by simp [h2]⟩)
  · exact hB.trans (card_pos.2 ⟨e, by simp [h1]⟩)

end UnionClosed
