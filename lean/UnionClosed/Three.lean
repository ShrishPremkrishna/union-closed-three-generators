import UnionClosed.Blame

/-!
# Edges with at most three vertices

If no vertex `y ≠ x` lies in all edges through `x`, then `Sound` holds at `x`. Vertices in only one
edge are excluded by `not_majority_of_unique`.
-/

open Finset

namespace UnionClosed

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- Two edges `e`, `f` through `x` such that a row with both of them has no blockers at `x`. -/
theorem sound_of_pair (maj : Majority E) (hd : ∀ e ∈ E, #e ≤ 3) {x : V} {e f : Finset V}
    (he : e ∈ E) (hf : f ∈ E) (hxe : x ∈ e) (hxf : x ∈ f)
    (hnone : ∀ W, e ⊆ W → f ⊆ W → ∀ y, y ∉ blockers E x W) : Sound E x := by
  -- the pairs `(W, y)` that receive a refund
  let paid : Finset V → Finset V := fun W => {y ∈ sole E x W | e ⊆ W ∨ f ⊆ W}
  have hrefund : ∑ W ∈ rowsAt E x, #(paid W) ≤ 2 * #(closed E x) := by
    rw [← card_sigma]
    refine card_le_mul_card_image_of_maps_to 
      (f := fun p : (_ : Finset V) × V => (p.1.erase x).erase p.2) ?_ 2 ?_
    · rintro ⟨W, y⟩ hp
      obtain ⟨hW, hy⟩ := mem_sigma.1 hp
      exact refund hW (mem_filter.1 hy).1
    · intro U _
      -- at most one `y` completes `e`, and at most one completes `f`
      have key : ∀ g : Finset V, x ∈ g → g ∈ E → ∀ p ∈ (rowsAt E x).sigma paid,
          ∀ q ∈ (rowsAt E x).sigma paid, (p.1.erase x).erase p.2 = U → (q.1.erase x).erase q.2 = U →
          g ⊆ p.1 → g ⊆ q.1 → p = q := by
        rintro g hxg hg ⟨W, y⟩ hp ⟨W', y'⟩ hq hpU hqU hgW hgW'
        obtain ⟨hW, hy⟩ := mem_sigma.1 hp
        obtain ⟨hW', hy'⟩ := mem_sigma.1 hq
        simp only at hW hy hW' hy' hpU hqU hgW hgW'
        obtain ⟨hyB, -⟩ := mem_sole.1 (mem_filter.1 hy).1
        obtain ⟨hyB', -⟩ := mem_sole.1 (mem_filter.1 hy').1
        obtain ⟨hyx, h⟩ := mem_blockers.1 hyB
        obtain ⟨hyx', h'⟩ := mem_blockers.1 hyB'
        have hyg := h g hg hxg hgW
        have hyg' := h' g hg hxg hgW'
        -- `y` is in `g ⊆ W'` but not in `U`
        have hyy : y = y' := by
          by_contra hne
          have : y ∈ (W'.erase x).erase y' := mem_erase.2 ⟨hne, mem_erase.2 ⟨hyx, hgW' hyg⟩⟩
          rw [hqU, ← hpU] at this
          exact (mem_erase.1 this).1 rfl
        subst hyy
        have hWW : W = W' := by
          have e1 : insert x (insert y ((W.erase x).erase y)) = W := by
            rw [insert_erase (mem_erase.2 ⟨hyx, hgW hyg⟩), insert_erase (hgW hxg)]
          have e2 : insert x (insert y ((W'.erase x).erase y)) = W' := by
            rw [insert_erase (mem_erase.2 ⟨hyx, hgW' hyg⟩), insert_erase (hgW' hxg)]
          rw [← e1, ← e2, hpU, hqU]
        rw [hWW]
      by_contra hcard
      push Not at hcard
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1 hcard
      obtain ⟨hp, hpU⟩ := mem_filter.1 hp
      obtain ⟨hq, hqU⟩ := mem_filter.1 hq
      obtain ⟨hr, hrU⟩ := mem_filter.1 hr
      have hp' := (mem_filter.1 (mem_sigma.1 hp).2).2
      have hq' := (mem_filter.1 (mem_sigma.1 hq).2).2
      have hr' := (mem_filter.1 (mem_sigma.1 hr).2).2
      have ke := key e hxe he
      have kf := key f hxf hf
      rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> rcases hr' with hr' | hr'
      · exact hpq (ke p hp q hq hpU hqU hp' hq')
      · exact hpq (ke p hp q hq hpU hqU hp' hq')
      · exact hpr (ke p hp r hr hpU hrU hp' hr')
      · exact hqr (kf q hq r hr hqU hrU hq' hr')
      · exact hqr (ke q hq r hr hqU hrU hq' hr')
      · exact hpr (kf p hp r hr hpU hrU hp' hr')
      · exact hpq (kf p hp q hq hpU hqU hp' hq')
      · exact hpq (kf p hp q hq hpU hqU hp' hq')
  -- the inequality in every row
  have hrow : ∀ W ∈ rowsAt E x, #(blockers E x W) + #(sole E x W) ≤
      2 * ((if ¬ e ⊆ W then 1 else 0) + if ¬ f ⊆ W then 1 else 0) + #(paid W) := by
    intro W hW
    have hB : #(blockers E x W) ≤ 2 := card_blockers_le hd hW
    have hS : #(sole E x W) ≤ #(blockers E x W) := card_le_card (filter_subset _ _)
    have hP : e ⊆ W ∨ f ⊆ W → #(paid W) = #(sole E x W) := fun h =>
      congrArg card (filter_true_of_mem fun _ _ => h)
    by_cases h1 : e ⊆ W <;> by_cases h2 : f ⊆ W
    · have : #(blockers E x W) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        exact hnone W h1 h2
      omega
    · have := hP (Or.inl h1)
      rw [ite_eq_right (not_not.2 h1), ite_eq_left h2]
      omega
    · have := hP (Or.inr h2)
      rw [ite_eq_left h1, ite_eq_right (not_not.2 h2)]
      omega
    · rw [ite_eq_left h1, ite_eq_left h2]
      omega
  have hsum : ∑ W ∈ rowsAt E x, (#(blockers E x W) + #(sole E x W)) ≤
      2 * (#{W ∈ rowsAt E x | ¬ e ⊆ W} + #{W ∈ rowsAt E x | ¬ f ⊆ W}) +
        ∑ W ∈ rowsAt E x, #(paid W) := by
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← card_filter, ← card_filter]
  have m1 := card_miss maj he hxe
  have m2 := card_miss maj hf hxf
  unfold Sound
  omega

/-- A vertex `x` such that no other vertex lies in all edges through `x`. -/
theorem sound_of_no_common (maj : Majority E) (hd : ∀ e ∈ E, #e ≤ 3) {x : V}
    (hx : ∃ e ∈ E, x ∈ e) (hno : ∀ y ≠ x, ∃ e ∈ E, x ∈ e ∧ y ∉ e) : Sound E x := by
  by_cases hsing : {x} ∈ E
  · refine sound_of_pair maj hd hsing hsing (mem_singleton_self x) (mem_singleton_self x)
      fun W h _ y hy => ?_
    obtain ⟨h1, h2⟩ := mem_blockers.1 hy
    exact h1 (mem_singleton.1 (h2 {x} hsing (mem_singleton_self x) h))
  -- two edges that meet only in `x`
  have pair : ∀ e ∈ E, ∀ f ∈ E, x ∈ e → x ∈ f → (∀ y, y ∈ e → y ∈ f → y = x) → Sound E x := by
    intro e he f hf hxe hxf h
    refine sound_of_pair maj hd he hf hxe hxf fun W h1 h2 y hy => ?_
    obtain ⟨hyx, hy⟩ := mem_blockers.1 hy
    exact hyx (h y (hy e he hxe h1) (hy f hf hxf h2))
  obtain ⟨e, he, hxe⟩ := hx
  obtain ⟨a, hae, hax⟩ : ∃ a ∈ e, a ≠ x := by
    by_contra! h
    exact hsing (eq_singleton_iff_unique_mem.2 ⟨hxe, h⟩ ▸ he)
  obtain ⟨f, hf, hxf, haf⟩ := hno a hax
  by_cases h1 : ∀ y, y ∈ e → y ∈ f → y = x
  · exact pair e he f hf hxe hxf h1
  push Not at h1
  obtain ⟨b, hbe, hbf, hbx⟩ := h1
  have hab : a ≠ b := fun h => haf (h ▸ hbf)
  have hes : {x, a, b} = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hxe, hae, hbe]) (by
      rw [card_eq_three.2 ⟨x, a, b, hax.symm, hbx.symm, hab, rfl⟩]; exact hd e he)
  obtain ⟨g, hg, hxg, hbg⟩ := hno b hbx
  by_cases h2 : ∀ y, y ∈ e → y ∈ g → y = x
  · exact pair e he g hg hxe hxg h2
  push Not at h2
  obtain ⟨a', ha'e, ha'g, ha'x⟩ := h2
  have hag : a ∈ g := by
    rw [← hes] at ha'e
    simp only [mem_insert, mem_singleton] at ha'e
    rcases ha'e with h | h | h
    · exact absurd h ha'x
    · exact h ▸ ha'g
    · exact absurd (h ▸ ha'g) hbg
  -- a row with `f` and `g` contains `e`, and the three edges have only `x` in common
  refine sound_of_pair maj hd hf hg hxf hxg fun W hfW hgW y hy => ?_
  obtain ⟨hyx, hy⟩ := mem_blockers.1 hy
  have heW : e ⊆ W := by
    rw [← hes]
    simp [insert_subset_iff, hfW hxf, hgW hag, hfW hbf]
  have hye := hy e he hxe heW
  have hyf := hy f hf hxf hfW
  have hyg := hy g hg hxg hgW
  rw [← hes] at hye
  simp only [mem_insert, mem_singleton] at hye
  rcases hye with h | h | h
  · exact hyx h
  · exact haf (h ▸ hyf)
  · exact hbg (h ▸ hyg)

/-- Suppose that all edges have at most three vertices, and that a vertex `x` lies in only one edge if
some other vertex lies in all edges through `x`. Then some edge lies in at most half of the rows. -/
theorem three_dual [Nonempty V] (hd : ∀ e ∈ E, #e ≤ 3) (cover : ∀ x, ∃ e ∈ E, x ∈ e)
    (h : ∀ x y, y ≠ x → (∀ e ∈ E, x ∈ e → y ∈ e) → ∀ e ∈ E, ∀ f ∈ E, x ∈ e → x ∈ f → e = f) :
    ¬ Majority E := by
  intro maj
  obtain ⟨x, hx⟩ := exists_not_sound E
  by_cases hcommon : ∃ y ≠ x, ∀ e ∈ E, x ∈ e → y ∈ e
  · obtain ⟨y, hyx, hy⟩ := hcommon
    obtain ⟨e, he, hxe⟩ := cover x
    exact not_majority_of_unique he hxe (fun f hf hxf => h x y hyx hy f hf e he hxf hxe) maj
  · push Not at hcommon
    exact hx (sound_of_no_common maj hd (cover x) hcommon)

end UnionClosed
