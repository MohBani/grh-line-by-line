# GRH, line by line

[![DOI](https://zenodo.org/badge/github/1493289856.svg)](https://doi.org/10.5281/zenodo.25108399)

Explorer online: https://MohBani.github.io/grh-line-by-line/map/EXPLORER.html

In 2026 a proof of the generalized Riemann hypothesis for Dirichlet L-functions was completed and checked by the Lean proof assistant. Its last line, `New.grh`, says that for every Dirichlet character χ, the L-function L(s, χ) has no zero with real part greater than 1/2 (apart from the pole at s = 1 when χ is principal). The same project then derives, in a few lines, that all nontrivial zeros of these L-functions lie on the critical line, and in particular the Riemann hypothesis for the zeta function.

The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf). The compact Lean edition used here, grh-compact, is by Sernau and colleagues at Anthropic. "Covolumes and Dirichlet Zeros", a 289-page exposition published by Ulam (https://www.ulam.ai/research/grh_complete.pdf), tells the same argument in ordinary mathematics.

This work puts the two side by side. The formal proof is certain but written for a machine; the exposition is written for people, so it compresses, groups steps and leaves routine ones to the reader. For each declaration of the part of the Lean proof that carries the argument, this work shows where the paper states or proves it. Where the paper uses a step without writing it, the step is written out here. It proves nothing new: it is a map of an existing proof.

## What you will find

- **The paper pinned to the proof.** Of the 1,588 theorems this work maps, 615 are stated or proved in the paper, each pinned to its passage by section, item and line.
- **1,084 implicit steps, written out.** Annex I gives each step the paper uses without stating: a statement in ordinary mathematics (written for this work, or the source's own docstring where that already is one), an argument, the passage it serves and the Lean text that proves it. Together with the paper, every mapped theorem now has a written counterpart. By the form of their conclusion, most of these steps are identities, bounds, memberships, existence statements or positivity facts (COMMENTARY.md, section 4); the form of a conclusion says nothing about how hard the step is.
- **16 substantial steps.** At 16 steps the paper needs a substantial argument or result that it neither gives nor points to where it uses the step. They are listed in [What the paper leaves out](#what-the-paper-leaves-out) below, with what is missing in each.
- **The proof in logical order.** The declarations fall into 57 dependency layers, from 317 foundations up to `New.grh` alone at the top. Read bottom-up, nothing is used before it appears.
- **Everything checkable.** Every record links a Lean file that compiled in the project's toolchain when this work was built, and a validation script checks that the map is consistent, that every mapped theorem has a counterpart, that every declaration of New/ (instances excluded) is mapped, and that this work reproduces no text of the paper.

## The argument in one page

Fix a modulus M divisible by 18480 and a prime d with d ≡ M/2 − 1 (mod M), and let K = Q(√−d). The proof studies one quantity: R(x), the error term in a weighted count of the prime powers up to x that are 1 mod M and do not split in K (paper Section 2). The goal is R(x) ≤ x^(−1/2+η) for every η > 0 (Theorem 1.1).

1. **One volume, two ways.** Over a CM field built from K, take a space of automorphic forms of dimension D and a chain of m theta lifts, with √x ≤ m ≤ 2√x. For a family of n forms, measure its squared covolume after lifting, at every complex embedding, together with its integral index at every prime.
2. **Upper bound: short forms.** `Data.short_forms` (Theorem A of the Lean source, Proposition 5.1 of the paper) produces integral forms whose lifts are short: their squared length is at most e^(H − mR + L), where H is a common main term and L a small error.
3. **Enough of them.** `Data.enough_forms` (Theorem B, Proposition 12.3) shows that translates of these forms span all but a fraction 4/b² of the space at a controlled cost. So there is an independent family of n ≥ (1 − 4/b²)D forms of small index and covolume at most e^(n(H − mR + L)) (Proposition 4.2).
4. **Lower bound: no family is too small.** `Data.integral_forms_long` (Theorem C, Theorem 14.4) applies the product formula to twisted determinants: any such family has covolume at least about e^(DH).
5. **Cancellation.** The main term H cancels between the two bounds, leaving m·R ≤ f·a·(log b)^5 (Proposition 4.3). Because m is about √x, this is R(x) ≤ x^(−1/2+η): the exponent one half is the length of the chain of lifts (Proposition 4.4).
6. **From primes to zeros.** The Mellin transform of R has a pole at each zero ρ of an L(s, ξ), ξ mod M, offset by zeros of the twists L(s, ξχ_d) (Lemma 2.1). Choosing d so that these twists have no zeros in a fixed box (Corollary 21.4) makes the relevant residues nonnegative, and Landau's positivity lemma then rules out any zero to the right of 1/2 (Proposition 22.2). Inducing an arbitrary character to modulus 18480q gives `New.grh` (Theorem 1.1). The functional equation then puts the zeros on the line: grh-compact's Main.lean derives this, and the Riemann hypothesis, from `New.grh` in a few lines, through `New.zeros_on_line` and `New.zeta_zeros_on_line`, which this work pins to the end of the proof in Section 22 (and, for the first, to Theorem 1.1).

The paper uses the classical prime number theorem for a fixed modulus to handle a second cutoff; the Lean edition handles it with a localized estimate instead. Each named declaration is a record here, so you can follow any step down to its foundations.

## What the paper leaves out

These are the 16 Annex I items whose step needs a substantial argument or result that the paper, where it asserts or uses the step, neither gives nor points to (by a reference to another part of the paper or to the literature), so that a reader must supply more than a routine check of what the paper writes. Line numbers refer to the plain-text rendering described in REFERENCE.md. data/ANNEX_I_FLAGGED.tsv describes each in full.

| Item | Declaration | Where the paper uses it | What is missing |
|---|---|---|---|
| A0603 | `LValueData.map_trivialLift` | Proof of Proposition 20.11, lines 17095-17101 | How the Galois action on the trivial lift follows from the semilinear jet law of Section 6.7; the law is cited without that computation. |
| A0787 | `TwistingData.p_dvd_letterMatrix_of_mem_parahoric` | Section 8.4, lines 3824-3828 | That the embeddings send the maximal ideal of W into pO when W is ramified, through the Frobenius congruence taken around the cycle. |
| A0818 | `Data.card_classAut_dvd_chosenGroupOrder` | Lemma 8.12, lines 3997-4019, used in Sections 14, 17 and 19 | One integer, never displayed, divisible by every class stabiliser order and every q_w − 1, together with the bound on its size. |
| A0825 | `Filling.exists_hasSum_cosetAmplitude` | Section 9.1, lines 4591-4601, and Section 10.10 | The description of the nondegenerate terms of a link through a single σ, which turns the link block into a sum over heads. |
| A0852 | `Filling.Fits.poincare_bessel_normal_form` | Section 9.5, lines 5589-5600; Lemma 6.27, lines 2248-2259 | That the stage-0 Poincaré series transforms under the adelic unipotent group by the generic character, as Lemma 6.27 requires of its input; this needs strong approximation for the unipotent group and the left unipotent law of the Bessel function. |
| A0853 | `Filling.Fits.isGeneric_poincare` | Proof of Proposition 6.30, lines 2516-2520 | The base case of the genericity induction, with the normalisation of the grading constant it needs. |
| A0854 | `Filling.amplitudeSum_besselS_one` | Section 11, lines 9086-9087 | The identity K(1) = 1, which rests on block diagonality, a collapse of the partition and Schur orthogonality for the Bessel function. |
| A0855 | `Data.reflectionSum_mul_e₀` | Proof of Proposition 14.10, lines 12146-12155 | That every nonzero-row reflection sum at the marked primes kills the good forms, the hypothesis that Proposition 19.17 needs. |
| A0866 | `AuxPair.FitsParams.exists_isJointHarmonic` | Lemma 13.12, lines 10151-10153 and 10189-10191; proof of Lemma 13.32, lines 11324-11325 | That the coefficient polynomial of the auxiliary pair is, at each infinite place, a joint harmonic for the matched parameters with the right lowest K-type: the Kashiwara-Vergne description of joint harmonics and their uniqueness, neither proved nor cited. |
| A0869 | `IsPartner.mem_matchingPairs` | Section 13.4, lines 10723-10731 | The passage of the partner law from GL_n(O_S) to GL_n(F_S), and the Schwartz-Bruhat property of both data. |
| A0879 | `Data.exists_restrict_bordered` | Section 13.8, lines 11405-11411 | Why pairing R(φ) with a form of the finer principal level gives the shifted period, although R(φ) is only a projection. |
| A0912 | `Data.exists_char_hasWeight` | Section 14.6, lines 12780 and 12846 | The existence of U(1) characters with the prescribed weight and tame part, including the check on roots of unity. |
| A0941 | `not_thick_of_short_arc` | Section 18.4, lines 15045-15048 | How the spacing hypothesis follows from the three-term-free property of the thick places: the squaring step, Proposition 3.4 for odd l, and the case l = 2. |
| A0960 | `SquareLaw.sum_fourier_eq_nextDatum` | Section 13.8, lines 11376-11378 | The absolute value of the primitive matrix Gauss sum over GL_t(R). |
| A0964 | `exists_partner_kernel` | Proposition 13.27, lines 10944-10983 | The pointwise kernel form of the summed identity (13.34) and the two kernel properties used in Lemma 13.33; the kernel itself is not defined in the paper. |
| A0965 | `span_isShort_eq_top` | Lemma 6.37, lines 2881-2920, applied at line 11552 | Lemma 6.37 for an arbitrary determinant exponent, which its application in Proposition 13.34 requires. |

## Where to start

- **map/EXPLORER.html** opens in any browser, with no network access. Search any declaration, see its statement, where the paper states it and its Annex I step, and click through what it depends on and what uses it. Its second tab, also in map/SPINE.svg, draws the spine of the proof: the results the argument below names, in dependency order up to `New.grh`.
- **INDEX.md** follows the paper section by section. Start here if you are reading the paper.
- **INDEX_BY_LAYER.md** follows the proof from the foundations up to `New.grh`.
- **ANNEX_I_IMPLICIT_STEPS.md** holds the 1,084 implicit steps, grouped by paper section.
- **KNOWN_RESULTS.md** states the Lib/ results that the Annex I arguments use most, and every Lib/ result whose Lib form is not the textbook one, as premises => conclusion with a literature reference.
- **records.jsonl** has one JSON record per declaration, for tools and scripts.
- **REFERENCE.md** gives the record fields, the exact sources and versions, what each Lean file proves, and how to recompile and validate.
- **COMMENTARY.md** counts the proof: coverage per paper section, kinds of implicit steps, tactics and Mathlib lemmas used.

## Scope and limits

- The Lean project has two parts. New/ carries the argument of the paper; Lib/ holds about 78,000 lines of known results and general lemmas that New/ relies on (9,631 Lib declarations are used). This work maps New/. Lib/ is listed, with the known result and literature each module names, in data/UNMAPPED_DEPENDENCIES.tsv, but not mapped. Where an Annex I argument uses a Lib/ result, its line "Known results used" names the Lean lemma and its module. KNOWN_RESULTS.md states the most used of these results, and every non-classical Lib form, as premises => conclusion with the literature reference.
- This work now maps every declaration of New/ (instances excluded), which the converse check of the validation enforces. The step from `New.grh` to the critical line and the Riemann hypothesis is mapped: `New.zeros_on_line` and `New.zeta_zeros_on_line` are records with citations of role P.
- The whole Lean project was rebuilt from source at the pinned commit (`lake build`, Lean v4.35.0, Mathlib 56a00585: 9,843 jobs, no errors), and `#print axioms LFunction_eq_zero_re` reports only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`: nothing the theorem depends on uses `sorry` or an added axiom. tools/print_axioms.lean repeats the check (REFERENCE.md, Build and axiom check). The individual Lean files of this work were compiled when this work was built, not recompiled for this release. Most records link a file that carries the declaration's own proof text and imports its module; REFERENCE.md says exactly what each kind of file shows, and lists the small modifications made to the source text. The first line of each Lean file says it is modified "as described in REFERENCE.md": that description is in REFERENCE.md, Fragments.
- The checks against the frozen source tree and the paper text run only when those are given to tools/validate.py (`--source`, `--paper`); a reader without them gets the internal checks only.
- Statements and arguments in Annex I are written prose. The Lean text each item carries is the formal proof; where the prose and the Lean differ, the Lean is right. Some Mathlib lemma names cited in the prose have not been checked one by one.

## How to cite

Bani, M. (2026). GRH, line by line (2026-12-11). Zenodo. https://doi.org/10.5281/zenodo.25108400

The DOI above is this release. To cite every release, use https://doi.org/10.5281/zenodo.25108399, which always resolves to the latest.

## Credits and licence

Proof: Levent Alpöge, with Claude. Compact Lean edition: Sernau and colleagues at Anthropic (grh-compact, commit 72fead1, Apache License 2.0, copyright 2026 Anthropic, PBC). Exposition: "Covolumes and Dirichlet Zeros", published by Ulam, cited by section, item and line only. The Lean files in fragments/ keep grh-compact's licence and notice.

Author: Mohamed Bani, Topology of Thought (mohamed.bani@gmail.com).

Licence: the text, data and tools are licensed under the Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), copyright 2026 Mohamed Bani; see LICENSE. The Lean files in fragments/ keep grh-compact's Apache License 2.0.
