# Union-closed families with three generators through a point, and a short proof of Knill's theorem

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 6 pages)](paper/union-closed.pdf) · [LaTeX source](paper/union-closed.tex) · [Lean proof](lean/README.md)

**Correction, December 22, 2026.** The main theorem is not new. On December 12, 2026 Mira [posted a proof](https://github.com/Mira-Cult/math/blob/ea28013bc7/notes/combinatorics/union-closed-families/manuscripts/three-generators.md) of a stronger theorem: Frankl's conjecture holds whenever every point lies in at most three generators, with no condition on containment, and even for every increasing probability distribution on the family. We found it only after the first version of this repository was public, and that version wrongly called the general case open. What this repository adds is a different, short proof of a special case, a direct proof of Knill's theorem, and a complete Lean proof of both.

Frankl's union-closed sets conjecture says that in every finite union-closed family with a nonempty member, some point lies in at least half of the members. Every such family consists of all unions of some *generators*. The paper gives a proof of the conjecture when **every point lies in at most three generators and no generator contains another**. There are no conditions on the sizes of the generators or on how they overlap.

More generally, a generator may lie inside another one if all its points lie in the same generators. This is always so when every point lies in at most two generators, so the theorem contains a theorem of Knill (1994).

The paper also gives a direct proof of Knill's theorem, in about one page. We found it while working on the main theorem. We have not seen the full text of El-Zahar (1997) and of Llano, Montellano-Ballesteros, Rivera-Campo and Strausz (2008), who worked on the same statement, so we do not know whether this proof was known.

Besides Mira's theorem, several cases with three generators through each point were known. Bruhn, Charbit, Schaudt and Telle proved the case where each generator has at most three points. There generators may contain each other freely, so the theorem above does not contain theirs. Long ([10 December 2026](https://github.com/long-mathematics/frankl-union-closed-sets/blob/a7afc4485c/generators/two-laws/counting/counting.md), Section 8) posted a proof for the case where any two generators share at most one point, which the theorem above does contain. Two further notes by Long treat generators of similar sizes with larger intersections ([dated 24 November 2026](https://github.com/long-mathematics/frankl-union-closed-sets/blob/4dfacc0354/november-2026/earlier/frankl_conditioned_coverage.tex) and [10 December](https://github.com/long-mathematics/frankl-union-closed-sets/blob/9e9b40bde4/generators/two-laws/prediction/proof.md)), with frequencies above one half. The theorem does not cover a generator inside another one that has two points in different sets of generators. That case is covered by Mira's theorem.

**Formal proof.** Lean checks the theorem and both special cases, Knill's theorem and the one in bold, completely. It uses the three standard axioms and assumes no result from the literature. With [Elan](https://github.com/leanprover/elan) installed, this rebuilds the proof and compares its statements and axioms with the recorded ones:

```sh
cd lean && lake exe cache get && lake build && lake env lean UnionClosed/Audit.lean | diff - audit.txt && echo VERIFIED
```

The last line it prints should be `VERIFIED`. The first step downloads a prebuilt mathlib, several GB.

**Provenance.** AI systems (Anthropic Claude and OpenAI Codex) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](LICENSE-PAPER.txt) for the paper, [MIT](LICENSE-CODE.txt) for the Lean code.
