import UnionClosed.Dual

/-!
# The inequality at one vertex

Suppose that every edge lies in more than half of the rows. To prove `Good` at `x`, it suffices to
bound the number of blockers, summed over the rows that contain `x`, by twice a weighted average
of the numbers of these rows that miss a given edge.
-/

open Finset

namespace UnionClosed

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

variable (E) in
/-- Every edge lies in more than half of the rows. -/
def Majority : Prop := ∀ e ∈ E, #(rows E) < 2 * #{W ∈ rows E | e ⊆ W}

/-- The rows at `x` that miss an edge through `x`. -/
lemma card_miss (maj : Majority E) {x : V} {e : Finset V} (he : e ∈ E) (hx : x ∈ e) :
    #(rows E) + 2 * #{W ∈ rowsAt E x | ¬ e ⊆ W} + 1 ≤ 2 * #(rowsAt E x) := by
  have h1 := maj e he
  have h2 : {W ∈ rows E | e ⊆ W} = {W ∈ rowsAt E x | e ⊆ W} := by
    ext W
    simp only [mem_filter, mem_rowsAt]
    exact ⟨fun h => ⟨⟨h.1, h.2 hx⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h3 := card_filter_add_card_filter_not (s := rowsAt E x) (fun W => e ⊆ W)
  rw [h2] at h1
  omega

/-- Averaging with equal weights. -/
theorem good_of_average (maj : Majority E) {x : V} {S : Finset (Finset V)} (hS : S.Nonempty)
    (hE : ∀ e ∈ S, e ∈ E ∧ x ∈ e)
    (h : #S * ∑ W ∈ rowsAt E x, #(blockers E x W) ≤
      2 * ∑ W ∈ rowsAt E x, #{e ∈ S | ¬ e ⊆ W}) : Good E x := by
  have h1 : ∑ W ∈ rowsAt E x, #{e ∈ S | ¬ e ⊆ W} = ∑ e ∈ S, #{W ∈ rowsAt E x | ¬ e ⊆ W} := by
    simp_rw [card_filter]
    exact sum_comm
  have h2 : ∑ e ∈ S, (#(rows E) + 2 * #{W ∈ rowsAt E x | ¬ e ⊆ W} + 1) ≤
      ∑ _e ∈ S, 2 * #(rowsAt E x) :=
    sum_le_sum fun e he => card_miss maj (hE e he).1 (hE e he).2
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← h1, sum_const, sum_const, sum_const] at h2
  simp only [smul_eq_mul, mul_one] at h2
  have h3 : #S * (#(rows E) + ∑ W ∈ rowsAt E x, #(blockers E x W) + 1) ≤
      #S * (2 * #(rowsAt E x)) := by
    calc _ = #S * #(rows E) + #S * ∑ W ∈ rowsAt E x, #(blockers E x W) + #S := by ring
      _ ≤ _ := by omega
  have := Nat.le_of_mul_le_mul_left h3 hS.card_pos
  unfold Good
  omega

/-- If the vertices of an edge other than `x` number at most `d - 1`, so do the blockers. -/
lemma card_blockers_le {d : ℕ} (hd : ∀ e ∈ E, #e ≤ d) {x : V} {W : Finset V}
    (hW : W ∈ rowsAt E x) : #(blockers E x W) ≤ d - 1 := by
  obtain ⟨hW, hx⟩ := mem_rowsAt.1 hW
  obtain ⟨e, he, hxe, heW⟩ := mem_rows.1 hW x hx
  have : blockers E x W ⊆ e.erase x := fun y hy =>
    mem_erase.2 ⟨(mem_blockers.1 hy).1, (mem_blockers.1 hy).2 e he hxe heW⟩
  have := card_le_card this
  rw [card_erase_of_mem hxe] at this
  have := hd e he
  omega

/-- A vertex in exactly one edge: that edge lies in at most half of the rows. -/
theorem not_majority_of_unique {x : V} {e : Finset V} (he : e ∈ E) (hx : x ∈ e)
    (huniq : ∀ f ∈ E, x ∈ f → f = e) : ¬ Majority E := by
  intro maj
  have h1 := maj e he
  have h2 : #{W ∈ rows E | e ⊆ W} ≤ #{W ∈ rows E | ¬ e ⊆ W} := by
    -- keep only the other edges
    let g : Finset V → Finset V := fun W => ({f ∈ E | f ⊆ W ∧ f ≠ e}).biUnion id
    have hg : ∀ W ∈ rows E, e ⊆ W → W = g W ∪ e := by
      intro W hW heW
      ext y
      simp only [g, mem_union, mem_biUnion, mem_filter, id]
      constructor
      · intro hy
        obtain ⟨f, hf, hyf, hfW⟩ := mem_rows.1 hW y hy
        by_cases hfe : f = e
        · exact Or.inr (hfe ▸ hyf)
        · exact Or.inl ⟨f, ⟨hf, hfW, hfe⟩, hyf⟩
      · rintro (⟨f, ⟨-, hfW, -⟩, hyf⟩ | hy)
        · exact hfW hyf
        · exact heW hy
    refine card_le_card_of_injOn g (fun W hW => ?_) fun W hW W' hW' h => ?_
    · refine mem_filter.2 ⟨mem_rows.2 fun y hy => ?_, fun h => ?_⟩
      · obtain ⟨f, hf, hyf⟩ := mem_biUnion.1 hy
        exact ⟨f, (mem_filter.1 hf).1, hyf, subset_biUnion_of_mem id hf⟩
      · obtain ⟨f, hf, hxf⟩ := mem_biUnion.1 (h hx)
        obtain ⟨hfE, -, hfe⟩ := mem_filter.1 hf
        exact hfe (huniq f hfE hxf)
    · rw [hg W (mem_filter.1 hW).1 (mem_filter.1 hW).2,
        hg W' (mem_filter.1 hW').1 (mem_filter.1 hW').2]
      exact congrArg (· ∪ e) h
  have h3 := card_filter_add_card_filter_not (s := rows E) (fun W => e ⊆ W)
  omega

/-- A vertex that lies in an edge lies in a second one, if every edge has a majority. -/
lemma exists_two_edges (maj : Majority E) {x : V} (hx : ∃ e ∈ E, x ∈ e) :
    ∃ e ∈ E, ∃ f ∈ E, x ∈ e ∧ x ∈ f ∧ e ≠ f := by
  obtain ⟨e, he, hxe⟩ := hx
  by_contra! h
  exact not_majority_of_unique he hxe (fun f hf hxf => (h e he f hf hxe hxf).symm) maj

end UnionClosed
