import UnionClosed.Dual

/-!
# From points to edges

Let `𝒢` be a finite family of generators. The vertices of the dual hypergraph are the generators,
and the edge of a point `i` is the set of generators that contain `i`. A union `X` of generators
corresponds to the row of all generators that are not contained in `X`. The point `i` is missing
from `X` exactly if its edge is contained in this row.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α))

/-- The set of generators that contain `i`. -/
def star (i : α) : Finset {A // A ∈ 𝒢} := {A | i ∈ A.1}

/-- The edges of the dual hypergraph. -/
def dualEdges : Finset (Finset {A // A ∈ 𝒢}) := (𝒢.biUnion id).image (star 𝒢)

variable {𝒢}

lemma mem_star {i : α} {A : {A // A ∈ 𝒢}} : A ∈ star 𝒢 i ↔ i ∈ A.1 := by simp [star]

lemma star_mem_dualEdges {i : α} {A : Finset α} (hA : A ∈ 𝒢) (hi : i ∈ A) :
    star 𝒢 i ∈ dualEdges 𝒢 :=
  mem_image_of_mem _ (mem_biUnion.2 ⟨A, hA, hi⟩)

/-- The edges through the vertex `A` are the edges of the points of `A`. -/
lemma mem_dualEdges_through {e : Finset {A // A ∈ 𝒢}} {A : {A // A ∈ 𝒢}} :
    e ∈ dualEdges 𝒢 ∧ A ∈ e ↔ ∃ i ∈ A.1, star 𝒢 i = e := by
  constructor
  · rintro ⟨he, hA⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact ⟨i, mem_star.1 hA, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨star_mem_dualEdges A.2 hi, mem_star.2 hi⟩

/-- The size of an edge is the number of generators that contain the point. -/
lemma card_star (i : α) : #(star 𝒢 i) = #{A ∈ 𝒢 | i ∈ A} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext A
  simp only [mem_map, mem_star, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right, mem_filter]
  exact ⟨fun ⟨h, hi⟩ => ⟨h, hi⟩, fun ⟨h, hi⟩ => ⟨h, hi⟩⟩

/-- Counting edges is the same as counting points up to equality of their sets of generators. -/
lemma card_image_star (S : Finset α) :
    #(S.image (star 𝒢)) = #(S.image fun i => {C ∈ 𝒢 | i ∈ C}) := by
  have h : ∀ i, (star 𝒢 i).map (Function.Embedding.subtype _) = {C ∈ 𝒢 | i ∈ C} := by
    intro i
    ext A
    simp only [mem_map, mem_star, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, mem_filter]
    exact ⟨fun ⟨h, hi⟩ => ⟨h, hi⟩, fun ⟨h, hi⟩ => ⟨h, hi⟩⟩
  have : (S.image fun i => {C ∈ 𝒢 | i ∈ C}) =
      (S.image (star 𝒢)).map (mapEmbedding (Function.Embedding.subtype _)).toEmbedding := by
    rw [map_eq_image, image_image]
    exact image_congr fun i _ => (h i).symm
  rw [this, card_map]

/-- If some edge lies in at most half of the rows, then Frankl's conjecture holds for `F`. -/
theorem frankl_of_dual {F : Finset (Finset α)} (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hsub : 𝒢 ⊆ F) (hgen : ∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id)
    (h : ∃ e ∈ dualEdges 𝒢, 2 * #{W ∈ rows (dualEdges 𝒢) | e ⊆ W} ≤ #(rows (dualEdges 𝒢))) :
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A} := by
  obtain ⟨e, he, hhalf⟩ := h
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  refine ⟨i, ?_⟩
  -- `U` is `F` with the empty set added
  set U := insert ∅ F with hUdef
  have hUgen : ∀ A ∈ U, ∃ S ⊆ 𝒢, A = S.biUnion id := by
    intro A hA
    rcases mem_insert.1 hA with rfl | hA
    · exact ⟨∅, empty_subset _, rfl⟩
    · exact hgen A hA
  have hSU : ∀ S : Finset (Finset α), S ⊆ 𝒢 → S.biUnion id ∈ U := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => mem_insert_self _ _
    | insert A S _ ih =>
      intro hS
      rw [biUnion_insert]
      have hA : A ∈ F := hsub (hS (mem_insert_self _ _))
      rcases mem_insert.1 (ih ((subset_insert _ _).trans hS)) with h0 | hF
      · rw [h0, id, union_empty]
        exact mem_insert_of_mem hA
      · exact mem_insert_of_mem (hU A hA _ hF)
  let φ : Finset α → Finset {A // A ∈ 𝒢} := fun X => {A | ¬ A.1 ⊆ X}
  let ψ : Finset {A // A ∈ 𝒢} → Finset α := fun W => ({A | A ∉ W} : Finset _).biUnion Subtype.val
  have mφ : ∀ {X A}, A ∈ φ X ↔ ¬ A.1 ⊆ X := by simp [φ]
  have mψ : ∀ {W j}, j ∈ ψ W ↔ ∃ A : {A // A ∈ 𝒢}, A ∉ W ∧ j ∈ A.1 := by simp [ψ]
  -- a point is missing exactly if its edge is present
  have hmiss : ∀ X ∈ U, ∀ j, j ∉ X ↔ star 𝒢 j ⊆ φ X := by
    intro X hX j
    constructor
    · exact fun hj A hA => mφ.2 fun h => hj (h (mem_star.1 hA))
    · intro h hj
      obtain ⟨S, hS, rfl⟩ := hUgen X hX
      obtain ⟨B, hB, hjB⟩ := mem_biUnion.1 hj
      exact mφ.1 (h (mem_star.2 hjB : (⟨B, hS hB⟩ : {A // A ∈ 𝒢}) ∈ star 𝒢 j))
        (subset_biUnion_of_mem id hB)
  have hφ : ∀ X ∈ U, φ X ∈ rows (dualEdges 𝒢) := by
    intro X hX
    refine mem_rows.2 fun A hA => ?_
    obtain ⟨j, hj, hjX⟩ := not_subset.1 (mφ.1 hA)
    exact ⟨star 𝒢 j, star_mem_dualEdges A.2 hj, mem_star.2 hj, (hmiss X hX j).1 hjX⟩
  have hψ : ∀ W, ψ W ∈ U := by
    intro W
    have : ψ W = (({A | A ∉ W} : Finset {A // A ∈ 𝒢}).image Subtype.val).biUnion id := by
      rw [image_biUnion]; rfl
    rw [this]
    refine hSU _ fun B hB => ?_
    obtain ⟨A, -, rfl⟩ := mem_image.1 hB
    exact A.2
  have hψφ : ∀ X ∈ U, ψ (φ X) = X := by
    intro X hX
    ext j
    rw [mψ]
    constructor
    · rintro ⟨A, hA, hj⟩
      rw [mφ, not_not] at hA
      exact hA hj
    · intro hj
      obtain ⟨S, hS, rfl⟩ := hUgen X hX
      obtain ⟨B, hB, hjB⟩ := mem_biUnion.1 hj
      exact ⟨⟨B, hS hB⟩, by rw [mφ, not_not]; exact subset_biUnion_of_mem id hB, hjB⟩
  have hφψ : ∀ W ∈ rows (dualEdges 𝒢), φ (ψ W) = W := by
    intro W hW
    ext A
    rw [mφ]
    constructor
    · intro h
      by_contra hA
      exact h fun j hj => mψ.2 ⟨A, hA, hj⟩
    · intro hA h
      obtain ⟨e, he, hAe, heW⟩ := mem_rows.1 hW A hA
      obtain ⟨j, -, rfl⟩ := mem_image.1 he
      obtain ⟨B, hB, hjB⟩ := mψ.1 (h (mem_star.1 hAe))
      exact hB (heW (mem_star.2 hjB))
  have c1 : #U = #(rows (dualEdges 𝒢)) :=
    card_nbij' φ ψ hφ (fun W _ => hψ W) hψφ hφψ
  have c2 : #{X ∈ U | i ∉ X} = #{W ∈ rows (dualEdges 𝒢) | star 𝒢 i ⊆ W} := by
    refine card_nbij' φ ψ (fun X hX => ?_) (fun W hW => ?_)
      (fun X hX => hψφ X (mem_filter.1 hX).1) fun W hW => hφψ W (mem_filter.1 hW).1
    · obtain ⟨h1, h2⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨hφ X h1, (hmiss X h1 i).1 h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hW
      refine mem_filter.2 ⟨hψ W, (hmiss _ (hψ W) i).2 ?_⟩
      rw [hφψ W h1]
      exact h2
  have c3 := card_filter_add_card_filter_not (s := U) (fun X => i ∈ X)
  have c4 : #{X ∈ U | i ∈ X} = #{X ∈ F | i ∈ X} := by
    rw [hUdef, filter_insert, ite_eq_right (notMem_empty i)]
  have c5 : #F ≤ #U := card_le_card (subset_insert _ _)
  omega

end UnionClosed
