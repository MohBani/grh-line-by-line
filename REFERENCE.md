# GRH, line by line: reference

This file describes the files, sources, record fields and conventions of this work, how to recompile a fragment and how to run the validation. README.md is the introduction.

## Files

| File | What it is |
|---|---|
| README.md | Introduction: what this work is and where to start. |
| REFERENCE.md | This file. |
| records.jsonl | One JSON record per mapped declaration of New/ (2,501 records; see Scope). |
| INDEX.md | Browsable index by paper section, one line per declaration, linking to its record. |
| INDEX_BY_LAYER.md | The same index in dependency order, from layer 0 up to New.grh: no entry uses an entry listed after it (see Dependency layers). |
| ANNEX_I_IMPLICIT_STEPS.md | Annex I: the 1,084 steps the paper uses without stating them. Each has an item ID (A0001, A0002, ...) that the records point to. |
| KNOWN_RESULTS.md | Precise statements (premises => conclusion, with the literature reference) of the Lib/ results that the Annex I arguments use most and of every non-classical Lib form (see Scope). |
| COMMENTARY.md | Counts over the records: tactics, Mathlib lemmas, paper coverage, Annex I kinds, layers. Each count carries a tag naming its table in data/ and its filter. |
| data/ | Tables, one row per item. The first line of each states its selection rule. |
| LICENSE | The licence of the text, data and tools (CC BY 4.0) and what it does not cover. |
| fragments/ | The Lean files the records point to (1,093 files, F0001.lean to F1093.lean), with the LICENSE and NOTICE of grh-compact (see Fragments). |
| map/EXPLORER.html | A self-contained page with every record: statement, formal reading, layer, source, paper citations (part, item and lines, no paper text), Annex I item with its Statement or What it is line, flag, and the records it depends on and that depend on it. Built by tools/build_map.py. |
| map/SPINE.svg | The spine of the proof: the records that README.md's section The argument in one page names, and the records whose P citation is a numbered result that section names, with the dependency order between them (transitive reduction), each with the plain-language caption and group of data/SPINE_CAPTIONS.tsv. Built by tools/build_map.py from map/SPINE.dot with Graphviz. |
| map/SPINE.dot | The Graphviz source of map/SPINE.svg. |
| tools/build_map.py | Recomputes the three map/ files from records.jsonl, data/LAYERS.tsv, data/ANNEX_I_FLAGGED.tsv, ANNEX_I_IMPLICIT_STEPS.md and README.md; the rules are in its first lines. Needs Graphviz (dot). |
| tools/validate.py | The validation script (see Validation). |
| tools/paper_overlap.py | The copied-text check used by validate.py. |
| tools/build_commentary.py | Recomputes COMMENTARY.md from the tables in data/. |
| tools/print_axioms.lean | The axiom check of the main theorem (see Build and axiom check). |
| tools/build_indexes.py | Recomputes INDEX.md, INDEX_BY_LAYER.md, data/PAPER_COVERAGE.tsv and data/ANNEX_I_BY_KIND.tsv from the records, the annex, data/PAPER_PARTS.tsv and data/LAYERS.tsv, by the rules in their first lines. |

The tables in data/:

- Counted by COMMENTARY.md: TACTIC_OCCURRENCES.tsv, MATHLIB_LEMMAS_USED.tsv, PAPER_COVERAGE.tsv, ANNEX_I_BY_KIND.tsv.
- PAPER_PARTS.tsv: the index of paper parts, without paper text.
- FRAGMENT_EVIDENCE.tsv: the evidence class of each record's fragment.
- ANNEX_I_FLAGGED.tsv: the Annex I items whose step needs a substantial argument or result that the paper, where it asserts or uses the step, neither gives nor points to (by a reference to another part of the paper or to the literature), with where the paper uses it and what is missing.
- NEW_WITHOUT_RECORD.tsv: the declarations of New/ that have no record (see Scope), one row per declaration, with the number of records that use it. It has no rows.
- NEW_INSTANCES_WITHOUT_RECORD.tsv: the instances of New/ that have no record (see Scope), one row per instance, with its name (or anonymous), its class and its type.
- SPINE_CAPTIONS.tsv: the plain-language caption, the part of the argument, and the origin (construction-specific or built from classical methods, in the paper's own description, cited by line) of each record of map/SPINE.svg.
- LAYERS.tsv: the dependency layer of each record and the records it depends on.
- UNMAPPED_DEPENDENCIES.tsv: the Lib/ declarations the records depend on that this work does not cover.

## Sources

### Lean

The compact Lean edition of the proof: repository grh-compact (Apache License 2.0, copyright 2026 Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, folder grh-compact/src. Every source file and line number in the records refers to this commit.

Tree check: in grh-compact/src, `find . -name "*.lean" -exec md5sum {} + | sort -k2 | md5sum` prints caaf15cc73ccfb367239d82557af893a.

### Paper

"Covolumes and Dirichlet Zeros", an exposition published by Ulam at https://www.ulam.ai/research/grh_complete.pdf. Its PDF metadata dates it 26 November 2026. It has no named author and follows Alpöge's formal argument and the compact grh-lean development.

Line numbers and part IDs refer to a plain-text rendering of the paper:

- Rendering: `pdftotext -layout` (poppler 22.02.0) applied to the PDF with md5 bb39649526c601f4d355c82c8ead9ac6.
- Result: 17,958 lines (md5 31409be9f82a498cdbbbd37ed38a6be7) on 289 pages.
- Parts: 1,021 numbered parts (sections, numbered items, paragraphs, proofs).

data/PAPER_PARTS.tsv gives each part's line range, its PDF pages and two SHA-256 hashes of its text:

- sha256_raw: over the lines as they are, for information.
- sha256_norm: over the normalised text. The validation uses this one.

Normalisation, in order:

1. Join the part's lines by newlines.
2. Apply Unicode NFKC. This also expands ligatures such as "ﬁ".
3. Remove soft hyphens.
4. Join a hyphen at the end of a line to the next line's word ("exam-" + newline + "ple" gives "example").
5. Collapse all whitespace, form feeds included, to single spaces.
6. Remove leading and trailing spaces.

Given the paper text, tools/validate.py looks for each part's normalised text at its recorded lines. If it is not there, it looks elsewhere in the text, near the previous part. A rendering whose line numbers differ can therefore still be checked part by part.

Renderer: poppler 22.02.0 and 24.02.0 give byte-identical `pdftotext -layout` output; other versions are untested.
Use `-layout`: the default mode orders and breaks the text differently, and most parts are then not found.

This work reproduces no paper text. A paper reference is the part ID, the line range, the item label (for example "Proposition 6.30" or "Section 6 paragraph") and the role.

## Versions

| Component | Version |
|---|---|
| Lean source | grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207 (tree check caaf15cc73ccfb367239d82557af893a, see Sources) |
| Lean | v4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) |
| Mathlib | commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (the grh-compact lake-manifest) |
| Batteries | commit 66e469188fe07963e5cf666c7d4433f45b8131c5 |
| Paper | PDF md5 bb39649526c601f4d355c82c8ead9ac6; plain-text rendering md5 31409be9f82a498cdbbbd37ed38a6be7 (see Sources) |

Project options (lakefile.toml of grh-compact): autoImplicit false, relaxedAutoImplicit false, maxSynthPendingDepth 3, pp.unicode.fun true, maxHeartbeats 4000000, Lean argument --tstack=400000.

## Record fields (records.jsonl)

| Field | Meaning |
|---|---|
| id | Stable ID: "grh:" followed by the full Lean name. A name that occurs twice gets "@file:line" appended to its second record. |
| declaration | Full Lean name. |
| kind | Kind as written in the source (lemma, theorem, definition, structure, instance, ...). |
| lean_kind | Kind of the constant as Lean reports it (theorem, def, structure/inductive). |
| source | File and line in the grh-compact source. When one record covers several declarations, lines lists all their lines. |
| signature | The declaration's signature copied from the source, whitespace normalised, section variables not shown. It runs from the declaration keyword to the end of the statement, and includes the match arms of a declaration proved by pattern matching. It never runs into the next declaration. |
| statement | The complete statement as Lean prints it, section variables included, with nothing elided (pp.proofs and pp.deepTerms on, no limit on pp.maxSteps). No statement contains the elision mark ⋯. |
| dependencies | The project declarations (New.* and Lib.*) used in the statement or proof, as Lean reports them from the compiled project, proof included. Auxiliary declarations that Lean generates are unfolded to a depth of four; a declaration reached only through a deeper chain of them is not listed. |
| fragment | path (in fragments/), md5 and class of a Lean file that compiled with exit code 0 when this work was built and gives evidence for the declaration. The class says what kind of evidence (see Fragments). |
| formal | One line in mathematical notation: for all objects of the given types, hypotheses imply the conclusion. It is a reading aid: many formal lines abbreviate hypotheses or describe a definition's purpose. The statement field is the complete statement. |
| paper | List of paper references: role (P or C), part ID, item label, line range. |
| paper_counterpart | false when no counterpart was found in the paper. |
| annex_i | Annex I item ID, when the paper uses this step without stating it. |

### Counts

- Records: 2,501. Lean kinds: 1,588 theorems, 847 definitions, 66 structure/inductive.
- Primary role (data/PAPER_COVERAGE.tsv): 1,037 P (stated or proved in the paper), 458 C (context), 978 Annex I, 28 no counterpart.
- Citations: 3,073 paper references, 1,195 of role P and 1,878 of role C.
- No counterpart in the paper (paper_counterpart false): 216 records. Of these, 188 have an Annex I item and 28 have neither; all 28 are definitions.
- Annex I: 1,084 items, one per record that points to one.

### Coverage

Every record of Lean kind theorem (1,588) has a citation of role P (a paper passage that states or proves it) or an Annex I item with a written statement and reason. Of the 1,588 theorem records, 615 have a citation of role P, 1,078 an Annex I item, and 105 both. The coverage check of tools/validate.py enforces this, and it passes. Definitions and structures are not covered by this check.

## P, C and Annex I

- P (paper passage): the referenced part of the paper states or proves this declaration.
- C (paper context): the referenced part sets up the objects of this declaration, but the paper does not state the declaration itself.
- Annex I: the Lean proof proves the step and the paper does not write it.

Many Annex I items are short facts (positivity, a bound, an identity, a membership, unfolding a definition); some are substantial results. data/ANNEX_I_FLAGGED.tsv lists the 16 items whose step needs a substantial argument or result that the paper, where it asserts or uses the step, neither gives nor points to (by a reference to another part of the paper or to the literature), with where the paper asserts or uses it and what is missing. The annex opening says what being in Annex I does and does not mean.

Each item in ANNEX_I_IMPLICIT_STEPS.md has a formal statement, the Lean signature, the Lean statement, a statement in ordinary mathematics (written for this work, or the source's own docstring where that already is one), a Reason written for this work, where its Lean proof calls Lib/ declarations from known-result modules a line naming them (Known results used), the paper part it serves (a reference only) and the Lean text from the source. The record's annex_i field gives the item's ID, which appears in the annex as "- Item ID: ...".

What is authoritative:

- The Lean statement, together with the Lean context line, is authoritative. Every item has a Lean statement line, the record's statement field.
- The Lean context line lists, copied from the source, the content-carrying instance binders and autoParam hypotheses of the declaration and of the section variables in force for it. An item with none has no such line.
- The Statement (or, where an item has none, the source's own docstring) is an informal reading. It is read with the hypotheses of the Lean context line in force.

## Dependency layers

data/LAYERS.tsv gives every record a layer:

- Layer 0 holds the records that depend on no other record.
- A record of layer k depends only on records of lower layers, and on at least one of layer k - 1.

A record depends directly on:

- the records its statement or proof uses (the dependencies field), and
- the records reached through project declarations that have no record (instances, structure fields, auxiliary definitions, Lib declarations), followed until a record is reached.

The depends_on column lists these record IDs. The layers come from the dependency graph of the compiled project, so they follow the Lean proof, not the order of the paper.

The 2,501 records fall into 57 layers: 317 records at layer 0, and New.grh alone at the last layer, 56. The graph has no cycles. INDEX_BY_LAYER.md lists the records layer by layer, in the order of INDEX.md within a layer. Read from the top, no entry uses an entry listed after it.

## Scope: New/ and Lib/

This work maps New/, the part of grh-compact that carries the argument of the paper, against the paper. Every record is a declaration of New/. Every declaration of New/ (instances excluded) has a record; data/NEW_WITHOUT_RECORD.tsv, the table of those without one, has no rows. `New.zeros_on_line` and `New.zeta_zeros_on_line`, through which Main.lean derives the zeros on the critical line and the Riemann hypothesis from `New.grh`, are records. The converse check of tools/validate.py enforces that the records cover every declaration of New/ outside instances.

Instances are mapped only in part. The converse check counts 128 instances in New/ (declarations with the keyword instance, 34 named and 94 anonymous). The 19 instances that have records are the named instances whose name the Lean source writes outside the instance declarations of their own file. The other 109 are not mapped; data/NEW_INSTANCES_WITHOUT_RECORD.tsv lists them, with their class and type, and the converse check enforces that list. Several of them state mathematical facts rather than machinery, for example `Fact (D.g j).Prime`, `StablyUnram (P.E s)` and `D.filling.IsAdmissible`, and they are a candidate for a later version.

Lib/ is not covered. It holds results that grh-compact's own module docstrings class as known in the literature or as general lemmas, and the proof relies on many of them. data/UNMAPPED_DEPENDENCIES.tsv lists the 9,631 Lib declarations (in 573 modules) that some record depends on, directly or through other project declarations. For each it gives:

- the number of records that depend on it (for the 94 records whose fragments are F1000.lean to F1093.lean, a lower bound: see the first line of the table);
- for its module, the known result and literature that the module docstring names (500 of the 573 modules), or its description as a general lemma (63); where the declaration's own docstring names a known result, the result column gives that one;
- the source that community_index.md in the source pack gives, where it gives one.

KNOWN_RESULTS.md states 53 of these declarations precisely: the ones that the most Annex I items use, and every one whose own docstring marks it as a known result in a restricted, non-classical form.

Covering Lib/ is not a goal of this work.

Three rules set the boundary between New/ and Lib/ in the written arguments:

1. A known result from the literature that a step relies on, in Lib/ or in Mathlib, is cited, not proved. Where the Lean proof of an Annex I item calls a Lib/ declaration from a module that grh-compact's docstrings class as a known result, the item's line "Known results used" names the Lean lemma with its module, and, for a lemma stated in KNOWN_RESULTS.md, the result it states. KNOWN_RESULTS.md gives a precise premises => conclusion statement, with the literature reference and how the Lib form differs from the textbook one, for the most used of these results and for every non-classical Lib form.
2. A result specific to this proof is argued in full, in the paper or in an Annex I item.
3. Implementation machinery of the Lean development has no paper counterpart: instances, coercions, auxiliary definitions, structure fields, and bookkeeping lemmas with no mathematical content of their own.

## Fragments

Each file in fragments/ compiled with exit code 0 in the toolchain above. The Lean was compiled when this work was built, not recompiled for this release. A record's fragment.class says what its fragment shows about the declaration. Counts are by record, with the number of files in brackets:

- module (805 records, 138 files): the declaration's source module, whole or from its first line through the declaration, compiled without importing that module. The project's lakefile options are repeated as five set_option lines after its imports; some files lack them and compile under the default options. The declaration is at its source line plus the number of lines added at the top of the file. This is a recompilation of the source text.
- copied (1,695 records, 954 files): the declaration's source text, proof included, with the open, namespace and variable lines in force at its line, in a file that imports the declaration's own module.
- probe (1 record, 1 file): a file that imports the declaration's module and checks with `#check` that the declaration exists with its type. It proves nothing new.

data/FRAGMENT_EVIDENCE.tsv lists the class of every record. Every record links a fragment, but only the copied class separates the declaration's own proof text from its module: the module-class records and the probe record are not individually reconstructed.

### The copied class

Every fragment carries only grh-compact's own proof text. In a copied fragment, the original declaration and everything its module proves are in scope through the import, so a successful compile shows that the source proof checks given the rest of its module. It is not an independent recompilation of the module.

The copied declaration is renamed so that it does not clash with the original: its last name component gets the prefix `excerpt_` (for example `foo` becomes `excerpt_foo`), or, in some files, is replaced by a short code after that prefix (for example `excerpt_pdn` for `pow_d_ne_neg_one`); references to it inside the file follow. The validation checks that the proof text of each copied declaration never names the original declaration, by its full or its short name (with the exception for qualified names given under Validation); a copied fragment whose proof text names it is given as a module fragment instead. This does not exclude use of the imported original through automation (simp, grind, instance search) without its name in the text; only an inspection of the elaborated proof terms could settle that.

### Header line and changes to the source text

Every fragment begins with one line naming the source file and the line of the earliest declaration this work takes from it:

`-- Excerpt of grh-compact <file>:<line> at commit 72fead1, modified as described in REFERENCE.md.`

The modifications it refers to are the ones described in this section. Apart from the header line, the added option lines and the `excerpt_` renaming, the text of the fragments is the source text.

## Build and axiom check

The grh-compact tree at the commit above (tree check as in Sources) was rebuilt with `lake build` from its project root under Lean v4.35.0: 9,843 jobs, ending "Build completed successfully", with no errors (the only messages are linter notes). From the same root, `lake env lean tools/print_axioms.lean` (path to this folder's copy) printed:

`'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]`

`LFunction_eq_zero_re` is one of the five theorems stated in grh-compact's Main.lean, derived from `New.grh`. `#print axioms` follows every declaration the theorem depends on, so the output shows that none of them uses `sorry` (which would appear as `sorryAx`) or an axiom beyond Lean's three standard ones.

## Recompiling a fragment

The fragments were not recompiled for this release; to recompile one:

1. Get the grh-compact tree at the commit above, with its .lake build (Mathlib and the other packages at the manifest revisions), and Lean v4.35.0.
2. From the grh-compact project root, run `lake env lean <path to fragment>`, for example `lake env lean GRH_LINE_BY_LINE/fragments/F0001.lean`. The expected result is exit code 0.
3. To check that a fragment is the one recorded: `md5sum <fragment>` must equal the record's fragment.md5.

## Validation

From this folder:

`python3 tools/validate.py --paper <path to the plain-text paper> --source <path to grh-compact/src>`

The paper path can also be set in GRH_PAPER_TXT. Exit code 0 means this work passed. Without `--source` or `--paper`, the checks that need them are skipped, each with a line saying so, and exit code 0 means this work passed the other checks. The first 40 problems are printed (`--all` prints every one), with a count for each named check.

### Records and files

- Every record has all required fields, and ids are unique.
- Every fragment exists and its md5 matches the record.
- Every record has a fragment class, and data/FRAGMENT_EVIDENCE.tsv agrees.
- Every paper reference is complete (role, part, item, lines) and lies inside its part in data/PAPER_PARTS.tsv.
- Every record has a paper reference, an Annex I item or the no-counterpart flag.
- No statement, in records.jsonl or in the annex, contains the elision mark ⋯.
- Every signature starts with its own declaration and contains no other.
- Every record ID in the data/ tables exists, and every item in data/ANNEX_I_FLAGGED.tsv exists.
- Every tagged count in COMMENTARY.md equals the count its table and filter give.

### Text hygiene

- No file contains an em dash, and the annex contains no quoted block.
- No file outside the Lean code of fragments/ contains a label from a fixed list of internal labels (the credit line of README.md excepted).
- Every fragment starts with the header line, has no such label in its comments and no declaration prefix other than `excerpt_`.
- No copied proof names its original declaration. A qualified occurrence of the short name (preceded by a dot, as in `P.E`) is not taken to name it when the record's dependencies field names another constant with that short name, which is then the constant it refers to.

### Dependency layers

- Every record has a row in data/LAYERS.tsv. Its depends_on IDs are records of strictly lower layers. Its layer is 0 when it depends on none, and one above its highest dependency otherwise.
- The depends_on graph has no cycle.
- Every row of data/UNMAPPED_DEPENDENCIES.tsv is a Lib declaration with no record.
- layers graph: every direct edge named in the dependencies field is in data/LAYERS.tsv, and every other edge there is explained by a constant without a record that the dependencies field names; the layers are recomputed from these edges. Both files come from one extraction of the compiled project; the check tests their consistency, not the extraction. For edges through constants without a record it is an internal consistency test only: such an edge is accepted when the dependencies of the records using that constant explain it, so the check cannot establish these edges independently; that would need the dependency chains through those constants, which this release does not include.

### Annex I

- Every Annex I ID in the records exists in ANNEX_I_IMPLICIT_STEPS.md.
- annex correspondence: Annex I items and records correspond one to one. Each item's heading, Formal line, Lean signature line and Serves line agree with its record's declaration, formal, signature and first citation.
- coverage: every record of Lean kind theorem has a citation of role P or an Annex I item.
- known results: every "Known results used" line names only Lib declarations that are rows of data/UNMAPPED_DEPENDENCIES.tsv, that the record's dependencies field names and that the item's Lean fragment names (for a fragment shown in part, or a name not in the part shown, the declaration's own text in its full file in fragments/, the one the item's note names, otherwise the record's fragment; with `--source`, also the declaration's full source text); with `--source`, each occurs in its module's source file, and an entry "in <file>" names that module's file. A lemma that Lean generates from a declaration with the attribute @[simps] does not occur in the source by name; it is accepted when its module's file has a declaration with @[simps] whose name, with a projection suffix (and possibly a projection prefix, as `val_toBesselH_apply_coe` from `toBesselH`), gives the lemma's name, and its entry says so: "in <file>, generated by @[simps] from `<base name>`". Every entry that says "see KNOWN_RESULTS.md" has its entry there, with the same result.
- known results, converse: every Lib theorem from a known-result module (status "known result" and kind theorem in data/UNMAPPED_DEPENDENCIES.tsv) that the item's own Lean fragment names as a whole identifier (the full name, or a trailing part of it after a dot; in the part shown or in the declaration's own text in its full fragment file) and that the record's dependencies field names is listed on the item's Known results used line.
- annex statement: every item has exactly one Lean statement line, right after its Lean signature line; it names the record's declaration and equals the record's statement field, whitespace normalised.
- annex fields: every item has a non-empty statement, Reason, Formal line, Lean signature, Serves line and Lean fragment.
  - The statement is the Statement line, else the declaration's own docstring, else the What it is line of a definition. A What it is line also counts as the Reason.
  - For an item whose record is of Lean kind theorem, the Lean statement line does not count as a statement. For the other items it does.
  - With `--source`, a Docstring line counts only if its text is found in the docstring directly above the declaration in the source.

### With `--source <grh-compact/src>`

- Each record's source line holds its name, and its signature occurs in the source from that line.
- annex fragment source: the Lean fragment of every item occurs verbatim in the record's source file.
- converse: every declaration of New/ in the source (keywords theorem, lemma, def, abbrev, structure, class, class inductive and inductive; instances excluded; comments blanked) is a record, its file and line among the record's source lines, or is a row of data/NEW_WITHOUT_RECORD.tsv. Every row of that table is such a declaration without a record, with its keyword, its full name (read from the namespaces in force) and the number of records whose dependencies field names it. Every instance of New/ (keyword instance, named or anonymous) that is not the source line of a record is a row of data/NEW_INSTANCES_WITHOUT_RECORD.tsv, with its name (or "anonymous"), its class and its type as the source writes them, and every row of that table is such an instance.
- lean context: every Annex I item has the Lean context line that the source gives, recomputed from the declaration and the section variables in force. An item has the line exactly when the list is not empty; it stands right after the Lean statement line and lists exactly those binders.

Without `--source` these checks are skipped with a note.

### With the paper text

- Every part's normalised text (sha256_norm in data/PAPER_PARTS.tsv) is found in it, at its recorded lines or elsewhere.
- No file shares a run of 12 or more consecutive words with the paper (tools/paper_overlap.py). Words are runs of letters and digits, compared in lower case.

Exemptions from the shared-run check:

- fragments/ is not scanned: the excerpts are grh-compact's own text, governed by its licence.
- A shared run counts only if at least 12 of its words, and at least half of them, have two or more letters. A formula written as in the paper (single-letter variables and numbers) therefore does not count.
- In data/UNMAPPED_DEPENDENCIES.tsv, the columns literature and community_index_reference are not scanned. They are bibliographic citations copied from grh-compact's module docstrings and from community_index.md, some of which the paper's bibliography also gives.

## Licences

- fragments/: excerpts of grh-compact (Apache License 2.0, copyright 2026 Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207. fragments/LICENSE and fragments/NOTICE are grh-compact's own, copied unchanged. The changes made to the source text are listed under Fragments. grh-compact's ATTRIBUTION.md lists the declarations that adapt definitions, statements or proofs from Mathlib (Apache License 2.0).
- Everything else (records.jsonl, the Markdown files, data/ and tools/) was written for this work and is licensed under the Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), copyright 2026 Mohamed Bani (LICENSE). Credits are in README.md.
