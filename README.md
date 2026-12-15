# Native Dynamics and Reachability

*From a specified act to the limits of selection*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126) · The Mathematics of Relational Organisation · Volume III · Review edition · December 2026

[Read the PDF](native-dynamics-and-reachability.pdf) · [Manuscript](native-dynamics-and-reachability.md) · [Notation](CONVENTIONS.md) · [Sections](sections.csv) · [Result index](results.csv) · [Proofs](proofs/README.md) · [GitHub repository](https://github.com/Mathematics-of-Relational-Organisation/native-dynamics-and-reachability)

Two interactions start from the same state. At every extent they give the same marginal spectra and the same information costs. At the end, how likely are the two local labels to agree?

![Two projected paths from A and the probabilities of equal labels, ending at 1/11 and 9/11.](figures/encounters.png)

In Example 4.14 (§4.9) the answers are **1/11 and 9/11**. The choice of acting family matters even when the entire cost history is known. The [finite checks](examples/checks.py) reproduce both answers.

For a fixed weighted list of families the volume proves a unique global flow through changes of marginal rank. When the list can vary, it characterises reachability on a full matrix stage and gives the sharp infimum of the extent needed to move between pure states. No finite sequence attains that infimum for distinct rays.

## Reading the argument

Read first — Volume I · [*What Present Relations Determine*](https://doi.org/10.5281/zenodo.25184162) and Volume II · [*Distinctions in Relation*](https://doi.org/10.5281/zenodo.25186545).

| Chapter | First entry | Page |
|---|---|---:|
| 1 · Foundations and standing results | Theorem 1.1 | 5 |
| 2 · From one act to a global flow | Theorem 2.1 | 12 |
| 3 · What a cost can tell us about motion | Theorem 3.1 | 18 |
| 4 · Identifying an interaction | Theorem 4.1 | 24 |
| 5 · Reachability and sharp extent | Theorem 5.1 | 40 |
| 6 · What the available actions determine | Theorem 6.1 | 55 |

The page gives the first numbered entry in each chapter. Readers familiar with Volumes I and II can begin with the joint equation on page 12 and its global continuation on page 13. Example 2.2a on page 15 follows a previously absent outcome as it gains positive weight. The [section list](sections.csv) includes the comparison table in §6.9.

Cite the chapter numbers printed in this edition. The [result addresses](proofs/addresses.tsv) and [equation addresses](proofs/equations.tsv) resolve earlier references. The 72 existing entries retain their series identifiers. N.1 to N.5 identify recovery and renewal, the two conditioning results, the general commuting-family account and the finite test of pair exchange. N.10 to N.15 identify the rank change in Example 2.2a, the four results in §4.8 and the fixed-extent comparison in Example 4.14.

## Evidence and reproduction

The 78-page manuscript has 83 numbered entries. The [proof guide](proofs/README.md) separates written arguments from formal support. The [statement index](proofs/Statements.md) gives the exact types of 56 selected theorems. For Theorem 5.8 the eleven selected declarations in `Plane` establish auxiliary identities. Section 5.7 gives the proof of the full reading range and the recurrence criterion. The [Lean package](lean/README.md) contributes 34 local modules. The [kernel audit](proofs/verification.json) covers 281 modules and 11,930 logical declarations including prerequisites and generated terms.

The [finite checks](examples/checks.py) use the Python standard library. They cover the rank change, stability, partial-swap spectra, inversion of pair data, three-pair acceleration and rational bounds, both equal-cost comparisons, maximum variance and excess extent, and the qubit reading interval. Chapter 6 checks cover unequal trace multiplicities, a cut coupled to an exterior factor, a split apparatus and equal-speed local solutions. Each check uses explicit inputs. The proofs establish the general claims.

The PDF, Markdown and [examples](examples/checks.py) can be used separately. For a local file check and the examples, run these commands in this directory with Python 3.10 or later.

~~~sh
python3 -B tools/release.py
make examples
~~~

For the full verification, unpack the two [companion archives](#citation-and-reuse) beside this directory. Keep the directory names in [DEPENDENCIES.json](DEPENDENCIES.json). Install Make, Poppler and the Lean toolchain specified in [lean-toolchain](lean/lean-toolchain). Run these commands from this directory to fetch the pinned Mathlib caches in order and check the three packages together.

~~~sh
(cd ../what-present-relations-determine/lean && lake exe cache get)
(cd ../distinctions-in-relation/lean && lake exe cache get)
(cd lean && lake exe cache get)
make check
~~~

Use `make pdf` with Pandoc, XeLaTeX and Poppler to regenerate the PDF and page indexes in a working copy. Check the [distributed files](SHA256SUMS) before typesetting. The [environment](ENVIRONMENT.md) records the reference toolchain.

## Citation and reuse

Serdar Yaman, *Native Dynamics and Reachability — From a specified act to the limits of selection*. The Mathematics of Relational Organisation · Volume III, review edition, December 2026. [10.5281/zenodo.25219003](https://doi.org/10.5281/zenodo.25219003)

For a formal claim, cite the section or result number, the Lean declaration and the [formal companion](CITATION.cff), version 1.0.0. [10.5281/zenodo.25219010](https://doi.org/10.5281/zenodo.25219010)

Use the exact sibling editions in [the dependency manifest](DEPENDENCIES.json). The digests refer to the corresponding `SHA256SUMS` files.

- Volume I · `what-present-relations-determine` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25184290)
- Volume II · `distinctions-in-relation` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25186574)

The [reference environment](ENVIRONMENT.md) lists the build tools and external dependencies.

**© 2026 Serdar Yaman. All rights reserved.**

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected. See the [personal reading terms](LICENSE-DOCS). Only the original Lean 4 and Python code is released under [Apache 2.0](LICENSE-CODE). See [licence scope](LICENSING.md).

## Authorship and use of AI

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.
