# Lean proofs

Lean 4.37.0-rc2 with mathlib v4.37.0-rc2. The theorem and the two corollaries of the [paper](../paper/union-closed.pdf) are proved completely.

```lean
theorem degree_three {α : Type*} [DecidableEq α] (F 𝒢 : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (sub : 𝒢 ⊆ F) (generate : ∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id)
    (degree : ∀ i, #{A ∈ 𝒢 | i ∈ A} ≤ 3)
    (nested : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ⊂ B → ∀ i ∈ A, ∀ j ∈ A, ∀ C ∈ 𝒢, i ∈ C → j ∈ C) :
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}
```

`F` is a finite union-closed family with a nonempty member, and every member of `F` is a union of members of `𝒢 ⊆ F`. Suppose that every point lies in at most three members of `𝒢`, and that whenever a member `A` of `𝒢` is properly contained in another one, every member of `𝒢` with one point of `A` contains all points of `A`. Then some point `i` lies in at least half of the members of `F`. It does not matter whether the empty set belongs to `F`. Everything in the statement is from mathlib.

| Paper | Lean, in [Main.lean](UnionClosed/Main.lean) | Hypotheses on the generators |
| --- | --- | --- |
| Theorem 1 | `degree_three` | as above |
| Corollary 2 (Knill) | `degree_two` | at most two through each point |
| Corollary 3 | `no_nesting` | at most three through each point, and none contains another |

`degree_two` is proved directly, as in Section 3 of the paper, without Theorem 1. The lemma `nested_of_degree_two` shows that Theorem 1 contains it.

- The three statements are in [Statement.lean](UnionClosed/Statement.lean). They were fixed there before the proof of Theorem 1 was written and have not changed. The last theorems in `Main.lean` prove them.
- The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` and nothing else. There is no `sorry`, no added axiom, no `native_decide` and no computation.

## Where each step is

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 4 (generators become vertices) | `frankl_of_dual` | `Primal` |
| Inequality (2) | `card_miss` | `Local` |
| Identity (3) | `card_stuck` | `Blame` |
| Lemma 5 (counting principle) | `deletion`, `exists_not_good` | `Dual` |
| Lemma 6 (at least two edges) | `not_majority_of_unique` | `Local` |
| Section 3 (direct proof of Knill's theorem) | `knill_dual` | `Knill` |
| Inequality (4) (who pays) | `two_mul_card_stuck_le`, `exists_not_sound` | `Blame` |
| Lemma 7 (the refund) | `refund` | `Blame` |
| Lemma 8 (two edges suffice) | `sound_of_pair` | `Three` |
| Lemma 9 (two such edges exist) | `sound_of_no_common` | `Three` |
| Proof of Theorem 1 | `three_dual`, `degree_three` | `Three`, `Main` |

In `Blame` and `Three` all numbers are doubled, so that they are integers.

## Check

With [Elan](https://github.com/leanprover/elan) installed, in this folder:

```sh
lake exe cache get && lake build && lake env lean UnionClosed/Audit.lean | diff - audit.txt && echo VERIFIED
```

It downloads a prebuilt mathlib (several GB), builds the proof and compares the statements and the axioms with [audit.txt](audit.txt). The last
line printed should be `VERIFIED`.

With a prebuilt mathlib elsewhere, a clean build with warnings as errors, the same comparison and a second pass through the kernel, one module
at a time:

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

AI systems wrote these proofs. No person has checked them.
