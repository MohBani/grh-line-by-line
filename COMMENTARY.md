# GRH, line by line: commentary

This is the proof in numbers: how the formal proof is written, which Mathlib lemmas it leans on, how much of it the paper states, and what kinds of steps the paper leaves implicit. Sources and credits: README.md.

Every figure below is recomputed from the tables in data/ by tools/build_commentary.py, and tools/validate.py fails if one changes. The bracket after a figure names its table and the filter on its rows. Each table lists, one row per item, exactly what was counted.

## 1. Tactic usage

A tactic occurrence is a word of the tactic vocabulary at a tactic position in the proof of a mapped declaration, read lexically from the grh-compact source; the exact rule is the first line of data/TACTIC_OCCURRENCES.tsv. With this rule the proofs contain 14,610 [data/TACTIC_OCCURRENCES.tsv] tactic occurrences of 87 [data/TACTIC_OCCURRENCES.tsv: distinct tactic] distinct tactics, in 1,513 [data/TACTIC_OCCURRENCES.tsv: distinct declaration] declarations. The most frequent:

- `simp`: 3,497 [data/TACTIC_OCCURRENCES.tsv: tactic=simp]
- `simpa`: 1,327 [data/TACTIC_OCCURRENCES.tsv: tactic=simpa]
- `have`: 1,281 [data/TACTIC_OCCURRENCES.tsv: tactic=have]
- `grw`: 832 [data/TACTIC_OCCURRENCES.tsv: tactic=grw]
- `grind`: 756 [data/TACTIC_OCCURRENCES.tsv: tactic=grind]
- `let`: 702 [data/TACTIC_OCCURRENCES.tsv: tactic=let]
- `obtain`: 655 [data/TACTIC_OCCURRENCES.tsv: tactic=obtain]
- `rw`: 444 [data/TACTIC_OCCURRENCES.tsv: tactic=rw]
- `simp_all`: 437 [data/TACTIC_OCCURRENCES.tsv: tactic=simp_all]
- `choose`: 399 [data/TACTIC_OCCURRENCES.tsv: tactic=choose]

## 2. Mathlib lemmas

The compiled proofs of the mapped declarations (except the 94 records whose fragments are F1000.lean to F1093.lean, which data/MATHLIB_LEMMAS_USED.tsv does not cover; see its first line) use 8,989 [data/MATHLIB_LEMMAS_USED.tsv] distinct Mathlib lemmas, 1,384 [data/MATHLIB_LEMMAS_USED.tsv: instance=true] of them typeclass instances that Lean inserts by itself. The lemmas that are not instances and are used by the most records (the count is the number of records listing the lemma in record_ids):

- `mul_one`: 682 records
- `one_mul`: 583 records
- `Finset.sum_congr`: 508 records
- `map_mul`: 462 records
- `MulZeroClass.mul_zero`: 392 records
- `le_refl`: 364 records
- `add_zero`: 362 records
- `map_one`: 350 records
- `mul_assoc`: 349 records
- `Finset.mem_univ`: 337 records
- `le_imp_le_of_le_of_le`: 337 records
- `MulZeroClass.zero_mul`: 310 records
- `Finset.prod_congr`: 299 records
- `zero_add`: 288 records
- `Nat.cast_one`: 287 records

## 3. Paper coverage per section

Of 2,501 [data/PAPER_COVERAGE.tsv] records, 1,037 [data/PAPER_COVERAGE.tsv: role=P] are stated or proved in the paper (P), 978 [data/PAPER_COVERAGE.tsv: role=Annex I] are steps the paper uses without stating them (Annex I), 458 [data/PAPER_COVERAGE.tsv: role=C] sit in a part of the paper that sets up their objects (C), and 28 [data/PAPER_COVERAGE.tsv: role=none] have no counterpart in the paper.

By paper section (records whose primary role points to the section):

| section | P | C | Annex I |
|---|---|---|---|
| 1 | 4 [data/PAPER_COVERAGE.tsv: section=1; role=P] | 2 [data/PAPER_COVERAGE.tsv: section=1; role=C] | 0 [data/PAPER_COVERAGE.tsv: section=1; role=Annex I] |
| 2 | 7 [data/PAPER_COVERAGE.tsv: section=2; role=P] | 1 [data/PAPER_COVERAGE.tsv: section=2; role=C] | 2 [data/PAPER_COVERAGE.tsv: section=2; role=Annex I] |
| 3 | 64 [data/PAPER_COVERAGE.tsv: section=3; role=P] | 13 [data/PAPER_COVERAGE.tsv: section=3; role=C] | 75 [data/PAPER_COVERAGE.tsv: section=3; role=Annex I] |
| 4 | 19 [data/PAPER_COVERAGE.tsv: section=4; role=P] | 16 [data/PAPER_COVERAGE.tsv: section=4; role=C] | 8 [data/PAPER_COVERAGE.tsv: section=4; role=Annex I] |
| 5 | 17 [data/PAPER_COVERAGE.tsv: section=5; role=P] | 9 [data/PAPER_COVERAGE.tsv: section=5; role=C] | 3 [data/PAPER_COVERAGE.tsv: section=5; role=Annex I] |
| 6 | 118 [data/PAPER_COVERAGE.tsv: section=6; role=P] | 73 [data/PAPER_COVERAGE.tsv: section=6; role=C] | 56 [data/PAPER_COVERAGE.tsv: section=6; role=Annex I] |
| 7 | 17 [data/PAPER_COVERAGE.tsv: section=7; role=P] | 5 [data/PAPER_COVERAGE.tsv: section=7; role=C] | 9 [data/PAPER_COVERAGE.tsv: section=7; role=Annex I] |
| 8 | 47 [data/PAPER_COVERAGE.tsv: section=8; role=P] | 25 [data/PAPER_COVERAGE.tsv: section=8; role=C] | 33 [data/PAPER_COVERAGE.tsv: section=8; role=Annex I] |
| 9 | 115 [data/PAPER_COVERAGE.tsv: section=9; role=P] | 40 [data/PAPER_COVERAGE.tsv: section=9; role=C] | 108 [data/PAPER_COVERAGE.tsv: section=9; role=Annex I] |
| 10 | 225 [data/PAPER_COVERAGE.tsv: section=10; role=P] | 39 [data/PAPER_COVERAGE.tsv: section=10; role=C] | 207 [data/PAPER_COVERAGE.tsv: section=10; role=Annex I] |
| 11 | 25 [data/PAPER_COVERAGE.tsv: section=11; role=P] | 16 [data/PAPER_COVERAGE.tsv: section=11; role=C] | 42 [data/PAPER_COVERAGE.tsv: section=11; role=Annex I] |
| 12 | 6 [data/PAPER_COVERAGE.tsv: section=12; role=P] | 1 [data/PAPER_COVERAGE.tsv: section=12; role=C] | 2 [data/PAPER_COVERAGE.tsv: section=12; role=Annex I] |
| 13 | 107 [data/PAPER_COVERAGE.tsv: section=13; role=P] | 66 [data/PAPER_COVERAGE.tsv: section=13; role=C] | 105 [data/PAPER_COVERAGE.tsv: section=13; role=Annex I] |
| 14 | 89 [data/PAPER_COVERAGE.tsv: section=14; role=P] | 46 [data/PAPER_COVERAGE.tsv: section=14; role=C] | 24 [data/PAPER_COVERAGE.tsv: section=14; role=Annex I] |
| 15 | 3 [data/PAPER_COVERAGE.tsv: section=15; role=P] | 0 [data/PAPER_COVERAGE.tsv: section=15; role=C] | 0 [data/PAPER_COVERAGE.tsv: section=15; role=Annex I] |
| 16 | 0 [data/PAPER_COVERAGE.tsv: section=16; role=P] | 1 [data/PAPER_COVERAGE.tsv: section=16; role=C] | 1 [data/PAPER_COVERAGE.tsv: section=16; role=Annex I] |
| 17 | 18 [data/PAPER_COVERAGE.tsv: section=17; role=P] | 22 [data/PAPER_COVERAGE.tsv: section=17; role=C] | 11 [data/PAPER_COVERAGE.tsv: section=17; role=Annex I] |
| 18 | 86 [data/PAPER_COVERAGE.tsv: section=18; role=P] | 33 [data/PAPER_COVERAGE.tsv: section=18; role=C] | 50 [data/PAPER_COVERAGE.tsv: section=18; role=Annex I] |
| 19 | 27 [data/PAPER_COVERAGE.tsv: section=19; role=P] | 23 [data/PAPER_COVERAGE.tsv: section=19; role=C] | 16 [data/PAPER_COVERAGE.tsv: section=19; role=Annex I] |
| 20 | 40 [data/PAPER_COVERAGE.tsv: section=20; role=P] | 27 [data/PAPER_COVERAGE.tsv: section=20; role=C] | 37 [data/PAPER_COVERAGE.tsv: section=20; role=Annex I] |
| 22 | 3 [data/PAPER_COVERAGE.tsv: section=22; role=P] | 0 [data/PAPER_COVERAGE.tsv: section=22; role=C] | 1 [data/PAPER_COVERAGE.tsv: section=22; role=Annex I] |

The paper leaves the most to the reader where it also states the most: Sections 9, 10 and 13 (the arithmetic density of a rational packet, the pairings through an isotropic flag, the sharp coefficient) hold the most records whose primary role is Annex I, and, with Section 6 (the local theta exponent), the most records stated or proved in the paper. Section 10 alone accounts for 207 [data/PAPER_COVERAGE.tsv: section=10; role=Annex I] of the 978 [data/PAPER_COVERAGE.tsv: role=Annex I] Annex I records.

## 4. Annex I by kind of implicit step

Kind is read from the conclusion of each item's Formal line: the relation or predicate at its head (positivity or nonvanishing, inequality or bound, equality or identity, membership, measurability, continuity or integrability, finiteness or cardinality, existence, other), with the class substantial for the items in data/ANNEX_I_FLAGGED.tsv. The exact rule is the first line of data/ANNEX_I_BY_KIND.tsv. It is a rough guide to the form of a step, not a judgement of difficulty; several of the longest items carry routine-sounding labels.

Annex I has 1,084 [data/ANNEX_I_BY_KIND.tsv] items. By kind:

- equality or identity: 385 [data/ANNEX_I_BY_KIND.tsv: kind=equality or identity]
- other: 255 [data/ANNEX_I_BY_KIND.tsv: kind=other]
- inequality or bound: 115 [data/ANNEX_I_BY_KIND.tsv: kind=inequality or bound]
- membership: 103 [data/ANNEX_I_BY_KIND.tsv: kind=membership]
- existence: 78 [data/ANNEX_I_BY_KIND.tsv: kind=existence]
- finiteness or cardinality: 68 [data/ANNEX_I_BY_KIND.tsv: kind=finiteness or cardinality]
- measurability, continuity or integrability: 33 [data/ANNEX_I_BY_KIND.tsv: kind=measurability, continuity or integrability]
- positivity or nonvanishing: 31 [data/ANNEX_I_BY_KIND.tsv: kind=positivity or nonvanishing]
- substantial: 16 [data/ANNEX_I_BY_KIND.tsv: kind=substantial]

## 5. Known limits

- Tactic counts depend on the detector rule of section 1. It is a lexical rule on the source text, not an elaboration: a tactic called through a macro or a custom tactic is counted under the name written in the source, and words that are both tactic names and lemma names are counted only at tactic positions.
- Mathlib lemmas: the extraction lists the constants of the compiled proof terms, so a lemma used only inside a tactic that leaves no trace in the term (a decision procedure such as omega or norm_num proving a goal by its own certificate) is not listed. Auxiliary declarations that Lean generates are unfolded to a depth of four, as for the dependencies field (REFERENCE.md, Record fields); a lemma reached only through a deeper chain of them is not listed.
- Paper roles (P, C, Annex I): a P passage can be a neighbouring statement rather than the statement itself; a C context points to the part that sets up the objects, by its first line. No paper text is copied beyond item labels and line references.
- Annex I statements and reasons are written prose for steps the paper does not state; they are not formal proofs: the formal proof of each step is the Lean text the item carries.
- Every record links a compiled fragment (exit 0, md5) in the frozen toolchain (Lean v4.35.0, Mathlib 56a00585). Some fragments hold the whole source module rather than one declaration (see REFERENCE.md, Fragments).
- Licence: fragments are Apache 2.0 (grh-compact); the text, data and tools are CC BY 4.0 (LICENSE; README.md, Credits and licence).

## 6. Dependency layers

Each record has a layer (REFERENCE.md, Dependency layers): 0 when it depends on no other record, otherwise one more than the highest layer among the records it depends on. The 2,501 [data/LAYERS.tsv] records fall into 57 [data/LAYERS.tsv: distinct layer] layers. Layer 0 has 317 [data/LAYERS.tsv: layer=0] records: 151 [data/LAYERS.tsv: layer=0; kind=theorem] theorems, 146 [data/LAYERS.tsv: layer=0; kind=def] definitions and 20 [data/LAYERS.tsv: layer=0; kind=structure/inductive] structures. The last layer, 56, has 1 [data/LAYERS.tsv: layer=56] record, New.grh.

Records per layer:

| layer | records |
|---|---|
| 0 | 317 [data/LAYERS.tsv: layer=0] |
| 1 | 252 [data/LAYERS.tsv: layer=1] |
| 2 | 173 [data/LAYERS.tsv: layer=2] |
| 3 | 146 [data/LAYERS.tsv: layer=3] |
| 4 | 123 [data/LAYERS.tsv: layer=4] |
| 5 | 105 [data/LAYERS.tsv: layer=5] |
| 6 | 87 [data/LAYERS.tsv: layer=6] |
| 7 | 75 [data/LAYERS.tsv: layer=7] |
| 8 | 60 [data/LAYERS.tsv: layer=8] |
| 9 | 54 [data/LAYERS.tsv: layer=9] |
| 10 | 51 [data/LAYERS.tsv: layer=10] |
| 11 | 40 [data/LAYERS.tsv: layer=11] |
| 12 | 39 [data/LAYERS.tsv: layer=12] |
| 13 | 29 [data/LAYERS.tsv: layer=13] |
| 14 | 21 [data/LAYERS.tsv: layer=14] |
| 15 | 24 [data/LAYERS.tsv: layer=15] |
| 16 | 19 [data/LAYERS.tsv: layer=16] |
| 17 | 35 [data/LAYERS.tsv: layer=17] |
| 18 | 56 [data/LAYERS.tsv: layer=18] |
| 19 | 57 [data/LAYERS.tsv: layer=19] |
| 20 | 44 [data/LAYERS.tsv: layer=20] |
| 21 | 38 [data/LAYERS.tsv: layer=21] |
| 22 | 42 [data/LAYERS.tsv: layer=22] |
| 23 | 62 [data/LAYERS.tsv: layer=23] |
| 24 | 33 [data/LAYERS.tsv: layer=24] |
| 25 | 25 [data/LAYERS.tsv: layer=25] |
| 26 | 20 [data/LAYERS.tsv: layer=26] |
| 27 | 30 [data/LAYERS.tsv: layer=27] |
| 28 | 25 [data/LAYERS.tsv: layer=28] |
| 29 | 28 [data/LAYERS.tsv: layer=29] |
| 30 | 33 [data/LAYERS.tsv: layer=30] |
| 31 | 45 [data/LAYERS.tsv: layer=31] |
| 32 | 42 [data/LAYERS.tsv: layer=32] |
| 33 | 41 [data/LAYERS.tsv: layer=33] |
| 34 | 33 [data/LAYERS.tsv: layer=34] |
| 35 | 25 [data/LAYERS.tsv: layer=35] |
| 36 | 19 [data/LAYERS.tsv: layer=36] |
| 37 | 27 [data/LAYERS.tsv: layer=37] |
| 38 | 26 [data/LAYERS.tsv: layer=38] |
| 39 | 21 [data/LAYERS.tsv: layer=39] |
| 40 | 19 [data/LAYERS.tsv: layer=40] |
| 41 | 15 [data/LAYERS.tsv: layer=41] |
| 42 | 10 [data/LAYERS.tsv: layer=42] |
| 43 | 6 [data/LAYERS.tsv: layer=43] |
| 44 | 7 [data/LAYERS.tsv: layer=44] |
| 45 | 3 [data/LAYERS.tsv: layer=45] |
| 46 | 3 [data/LAYERS.tsv: layer=46] |
| 47 | 4 [data/LAYERS.tsv: layer=47] |
| 48 | 2 [data/LAYERS.tsv: layer=48] |
| 49 | 1 [data/LAYERS.tsv: layer=49] |
| 50 | 2 [data/LAYERS.tsv: layer=50] |
| 51 | 2 [data/LAYERS.tsv: layer=51] |
| 52 | 1 [data/LAYERS.tsv: layer=52] |
| 53 | 1 [data/LAYERS.tsv: layer=53] |
| 54 | 1 [data/LAYERS.tsv: layer=54] |
| 55 | 1 [data/LAYERS.tsv: layer=55] |
| 56 | 1 [data/LAYERS.tsv: layer=56] |

The Lib declarations that records depend on and that this work does not cover (REFERENCE.md, Scope) number 9,631 [data/UNMAPPED_DEPENDENCIES.tsv], in 573 [data/UNMAPPED_DEPENDENCIES.tsv: distinct module] modules. By what the module docstring of grh-compact says of the module: known result or part of one, 8,497 [data/UNMAPPED_DEPENDENCIES.tsv: status=known result]; general lemma (textbook or folklore), 1,088 [data/UNMAPPED_DEPENDENCIES.tsv: status=general lemma (textbook or folklore)]; neither, 46 [data/UNMAPPED_DEPENDENCIES.tsv: status=not stated in the file head].
