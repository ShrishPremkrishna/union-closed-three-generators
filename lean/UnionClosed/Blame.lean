import UnionClosed.Local

/-!
# Sharing the blame

A row `W` with `y ∈ W` and `W \ {y}` not a row has a blocker of `y`. It is enough that all blockers
of `y` together pay one unit. If there are two of them, each pays one half. If `x` is the only one,
then `x` pays one unit, but `W \ {x, y}` is a row to which `x` cannot be added. Such rows were
wasted in the simple counting principle, and here they give `x` a refund.

All numbers in this file are doubled, so that they are integers.
-/

open Finset

namespace UnionClosed

variable {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V))

/-- The rows from which `y` cannot be removed. -/
def stuck (y : V) : Finset (Finset V) := {W ∈ rowsAt E y | W.erase y ∉ rows E}

/-- The rows without `x` to which `x` cannot be added. -/
def closed (x : V) : Finset (Finset V) := {U ∈ rows E | x ∉ U ∧ insert x U ∉ rows E}

/-- The vertices `y` whose only blocker in the row `W` is `x`. -/
def sole (x : V) (W : Finset V) : Finset V :=
  {y ∈ blockers E x W | ∀ z ∈ W, z ≠ x → y ∉ blockers E z W}

variable {E}

lemma mem_stuck {y : V} {W : Finset V} :
    W ∈ stuck E y ↔ W ∈ rowsAt E y ∧ W.erase y ∉ rows E := by simp [stuck]

lemma mem_closed {x : V} {U : Finset V} :
    U ∈ closed E x ↔ U ∈ rows E ∧ x ∉ U ∧ insert x U ∉ rows E := by simp [closed]

lemma mem_sole {x y : V} {W : Finset V} :
    y ∈ sole E x W ↔ y ∈ blockers E x W ∧ ∀ z ∈ W, z ≠ x → y ∉ blockers E z W := by simp [sole]

/-- Removing `y` is a bijection between the rows with `y` that are not stuck and the rows without
`y` that are not closed. So the difference of the two numbers of rows is exact. -/
lemma card_stuck (y : V) : 2 * #(rowsAt E y) + #(closed E y) = #(rows E) + #(stuck E y) := by
  have h1 : #{W ∈ rowsAt E y | W.erase y ∈ rows E} =
      #{U ∈ rows E | y ∉ U ∧ insert y U ∈ rows E} := by
    refine card_nbij' (fun W => W.erase y) (fun U => insert y U) ?_ ?_ ?_ ?_
    · intro W hW
      obtain ⟨h1, h2⟩ := mem_filter.1 hW
      obtain ⟨h3, h4⟩ := mem_rowsAt.1 h1
      exact mem_filter.2 ⟨h2, notMem_erase y W, by rw [insert_erase h4]; exact h3⟩
    · intro U hU
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_rowsAt.2 ⟨h3, mem_insert_self _ _⟩, by
        rw [erase_insert h2]; exact h1⟩
    · intro W hW
      exact insert_erase (mem_rowsAt.1 (mem_filter.1 hW).1).2
    · intro U hU
      exact erase_insert (mem_filter.1 hU).2.1
  have h2 := card_filter_add_card_filter_not (s := rowsAt E y) (fun W => W.erase y ∈ rows E)
  have h3 := card_filter_add_card_filter_not (s := rows E) (fun W => y ∈ W)
  have h4 := card_filter_add_card_filter_not (s := {U ∈ rows E | y ∉ U})
    (fun U => insert y U ∈ rows E)
  rw [filter_filter, filter_filter] at h4
  have h5 : #(rowsAt E y) + #{U ∈ rows E | y ∉ U} = #(rows E) := h3
  have h6 : #(stuck E y) = #{W ∈ rowsAt E y | W.erase y ∉ rows E} := rfl
  have h7 : #(closed E y) = #{U ∈ rows E | y ∉ U ∧ insert y U ∉ rows E} := rfl
  omega

/-- A stuck row has a blocker. -/
lemma exists_blocker {y : V} {W : Finset V} (hW : W ∈ stuck E y) :
    ∃ x ∈ W, y ∈ blockers E x W := by
  obtain ⟨hWy, hn⟩ := mem_stuck.1 hW
  rw [mem_rows] at hn
  push Not at hn
  obtain ⟨x, hx, h⟩ := hn
  obtain ⟨hxy, hxW⟩ := mem_erase.1 hx
  refine ⟨x, hxW, mem_blockers.2 ⟨hxy.symm, fun e he hxe heW => ?_⟩⟩
  by_contra hye
  exact h e he hxe (subset_erase.2 ⟨heW, hye⟩)

/-- The blockers of `y` pay for `y`: two units (that is, twice one unit) in every stuck row. -/
lemma two_mul_card_stuck_le (y : V) : 2 * #(stuck E y) ≤
    ∑ x, (#{W ∈ rowsAt E x | y ∈ blockers E x W} + #{W ∈ rowsAt E x | y ∈ sole E x W}) := by
  have hswap : ∑ x, (#{W ∈ rowsAt E x | y ∈ blockers E x W} + #{W ∈ rowsAt E x | y ∈ sole E x W}) =
      ∑ W ∈ rows E, (#{x ∈ W | y ∈ blockers E x W} + #{x ∈ W | y ∈ sole E x W}) := by
    have : ∀ p : V → Finset V → Prop, ∀ [∀ x W, Decidable (p x W)],
        ∑ x, #{W ∈ rowsAt E x | p x W} = ∑ W ∈ rows E, #{x ∈ W | p x W} := by
      intro p _
      simp_rw [rowsAt, filter_filter, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext x
      simp
    rw [sum_add_distrib, sum_add_distrib, this, this]
  rw [hswap]
  have hsub : stuck E y ⊆ rows E := fun W hW => (mem_rowsAt.1 (mem_stuck.1 hW).1).1
  calc 2 * #(stuck E y) = ∑ _W ∈ stuck E y, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ W ∈ stuck E y, (#{x ∈ W | y ∈ blockers E x W} + #{x ∈ W | y ∈ sole E x W}) := by
        refine sum_le_sum fun W hW => ?_
        obtain ⟨x, hxW, hx⟩ := exists_blocker hW
        have h1 : 0 < #{x ∈ W | y ∈ blockers E x W} := card_pos.2 ⟨x, mem_filter.2 ⟨hxW, hx⟩⟩
        by_cases h : ∀ z ∈ W, z ≠ x → y ∉ blockers E z W
        · have h2 : 0 < #{x ∈ W | y ∈ sole E x W} :=
            card_pos.2 ⟨x, mem_filter.2 ⟨hxW, mem_sole.2 ⟨hx, h⟩⟩⟩
          omega
        · push Not at h
          obtain ⟨z, hzW, hzx, hz⟩ := h
          have : 1 < #{x ∈ W | y ∈ blockers E x W} :=
            one_lt_card.2 ⟨x, mem_filter.2 ⟨hxW, hx⟩, z, mem_filter.2 ⟨hzW, hz⟩, hzx.symm⟩
          omega
    _ ≤ _ := sum_le_sum_of_subset hsub

/-- **The refund.** If `x` is the only blocker of `y` in the row `W`, then `W \ {x, y}` is a row to
which `x` cannot be added. -/
lemma refund {x y : V} {W : Finset V} (hW : W ∈ rowsAt E x) (hy : y ∈ sole E x W) :
    (W.erase x).erase y ∈ closed E x := by
  obtain ⟨hWr, hx⟩ := mem_rowsAt.1 hW
  obtain ⟨hyB, hs⟩ := mem_sole.1 hy
  obtain ⟨hyx, hyB⟩ := mem_blockers.1 hyB
  refine mem_closed.2 ⟨mem_rows.2 fun z hz => ?_, fun h => ?_, fun h => ?_⟩
  · -- `z` has an edge in `W` that avoids `y`, and this edge avoids `x` too
    obtain ⟨hzy, hz⟩ := mem_erase.1 hz
    obtain ⟨hzx, hzW⟩ := mem_erase.1 hz
    have := hs z hzW hzx
    rw [mem_blockers] at this
    push Not at this
    obtain ⟨e, he, hze, heW, hye⟩ := this hzy.symm
    refine ⟨e, he, hze, subset_erase.2 ⟨subset_erase.2 ⟨heW, fun hxe => ?_⟩, hye⟩⟩
    exact hye (hyB e he hxe heW)
  · exact (mem_erase.1 (mem_erase.1 h).2).1 rfl
  · -- an edge through `x` in the remaining set would avoid `y`
    obtain ⟨e, he, hxe, heU⟩ := mem_rows.1 h x (mem_insert_self _ _)
    have heW : e ⊆ W := fun z hz => by
      rcases mem_insert.1 (heU hz) with rfl | h
      · exact hx
      · exact (mem_erase.1 (mem_erase.1 h).2).2
    rcases mem_insert.1 (heU (hyB e he hxe heW)) with h | h
    · exact hyx h
    · exact (mem_erase.1 h).1 rfl

variable (E) in
/-- The inequality at `x` that is contradictory if it holds at every vertex. -/
def Sound (x : V) : Prop :=
  ∑ W ∈ rowsAt E x, (#(blockers E x W) + #(sole E x W)) + 2 * #(rows E) <
    2 * #(closed E x) + 4 * #(rowsAt E x)

variable (E) in
/-- **The counting principle with refunds.** The inequality `Sound` fails at some vertex. -/
theorem exists_not_sound [Nonempty V] : ∃ x, ¬ Sound E x := by
  by_contra! h
  have h1 : ∑ x, (∑ W ∈ rowsAt E x, (#(blockers E x W) + #(sole E x W)) + 2 * #(rows E)) <
      ∑ x, (2 * #(closed E x) + 4 * #(rowsAt E x)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x
  have h2 : ∑ y, 2 * #(stuck E y) ≤
      ∑ x, ∑ W ∈ rowsAt E x, (#(blockers E x W) + #(sole E x W)) := by
    refine (sum_le_sum fun y _ => two_mul_card_stuck_le y).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_add_distrib, sum_add_distrib]
    have : ∀ B : Finset V → Finset V,
        ∑ y, #{W ∈ rowsAt E x | y ∈ B W} = ∑ W ∈ rowsAt E x, #(B W) := by
      intro B
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [this, this]
  have h3 : ∑ y : V, (4 * #(rowsAt E y) + 2 * #(closed E y)) =
      ∑ y, (2 * #(rows E) + 2 * #(stuck E y)) :=
    sum_congr rfl fun y _ => by have := card_stuck (E := E) y; omega
  simp only [sum_add_distrib] at h1 h2 h3
  omega

end UnionClosed
