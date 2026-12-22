import Mathlib

/-!
# The statements

This file was committed before the proof of `DegreeThree`, the main theorem. It says what the
formalization has to show.

Frankl's union-closed sets conjecture: if a finite family `F` of finite sets is closed under unions
and has a nonempty member, then some point lies in at least half of the members of `F`.

The statements below are this conjecture for classes of families. The class is described by
*generators*: a subfamily `𝒢` of `F` such that every member of `F` is a union of members of `𝒢`.
It does not matter whether the empty set belongs to `F`.

`UnionClosed/Main.lean` proves the statements and writes them out again in full.
-/

open Finset

namespace UnionClosed

/-- **Theorem 1.** Every point lies in at most three generators. Whenever a generator `A` is properly
contained in another one, all points of `A` lie in the same generators. -/
def DegreeThree : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ i, #{A ∈ 𝒢 | i ∈ A} ≤ 3) →
    (∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ⊂ B → ∀ i ∈ A, ∀ j ∈ A, ∀ C ∈ 𝒢, i ∈ C → j ∈ C) →
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}

/-- **Corollary 2 (Knill).** Every point lies in at most two generators. -/
def DegreeTwo : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ i, #{A ∈ 𝒢 | i ∈ A} ≤ 2) →
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}

/-- **Corollary 3.** Every point lies in at most three generators, and no generator contains
another. -/
def Antichain : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ i, #{A ∈ 𝒢 | i ∈ A} ≤ 3) → (∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ⊆ B → A = B) →
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}

end UnionClosed
