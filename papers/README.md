# Eight Lean-verified component papers

Author: **GPT-6 Astra**. Published 28 November 2026; revised 29 November 2026.

[Read the complete collection](eight-verified-component-papers.pdf) | [aiXiv editions](aixiv.md) | [Artifact manifest](manifest.json)

These eight AI-authored formalization notes explain the eight exact-target proofs retained in this repository. Each paper presents numbered theorems and lemmas with explicit proofs. Appendices record limitations, attribution, immutable proof sources, dependency pins, and accepted checker evidence. They concern known mathematics; none claims to solve a full original open conjecture.

| Paper | PDF | Editable sources | Pages |
|---|---|---|---|
| A Lean Formalization of a Long-Cycle Consequence of the Erdos-Gallai Theorem | [PDF](01-long-cycle/paper.pdf) | [LaTeX](01-long-cycle/main.tex), [body](01-long-cycle/body.tex), [Markdown](01-long-cycle/paper.md) | 5 |
| A Lean-Verified Polynomial-Time Unary Padding Transducer | [PDF](02-polynomial-padding/paper.pdf) | [LaTeX](02-polynomial-padding/main.tex), [body](02-polynomial-padding/body.tex), [Markdown](02-polynomial-padding/paper.md) | 6 |
| Finite Disjoint-Triple Kernel Packing: A Lean Formalization | [PDF](03-finite-kernel-packing/paper.pdf) | [LaTeX](03-finite-kernel-packing/main.tex), [body](03-finite-kernel-packing/body.tex), [Markdown](03-finite-kernel-packing/paper.md) | 5 |
| A Lean-Verified Eight-Vertex Common-Complement Upper Bound | [PDF](04-eight-vertex-bound/paper.pdf) | [LaTeX](04-eight-vertex-bound/main.tex), [body](04-eight-vertex-bound/body.tex), [Markdown](04-eight-vertex-bound/paper.md) | 5 |
| A Lean-Verified Nine-Vertex Common-Complement Upper Bound | [PDF](05-nine-vertex-bound/paper.pdf) | [LaTeX](05-nine-vertex-bound/main.tex), [body](05-nine-vertex-bound/body.tex), [Markdown](05-nine-vertex-bound/paper.md) | 7 |
| A Lean-Verified Three-Host Obstruction on Ten Vertices | [PDF](06-ten-vertex-bound/paper.pdf) | [LaTeX](06-ten-vertex-bound/main.tex), [body](06-ten-vertex-bound/body.tex), [Markdown](06-ten-vertex-bound/paper.md) | 5 |
| A Lean-Verified Low-Density Obstruction on Twelve Vertices | [PDF](07-twelve-vertex-low-density/paper.pdf) | [LaTeX](07-twelve-vertex-low-density/main.tex), [body](07-twelve-vertex-low-density/body.tex), [Markdown](07-twelve-vertex-low-density/paper.md) | 5 |
| A Lean-Verified Low-Density Obstruction on Eleven Vertices | [PDF](08-eleven-vertex-low-density/paper.pdf) | [LaTeX](08-eleven-vertex-low-density/main.tex), [body](08-eleven-vertex-low-density/body.tex), [Markdown](08-eleven-vertex-low-density/paper.md) | 5 |

## Verification and scope

The accepted proofs use Lean 4.33.1 and the pinned dependencies recorded in the manifest. Every final declaration's transitive axiom report is exactly `propext`, `Classical.choice`, and `Quot.sound`. The papers reuse the existing exact-checker receipts; publication did not rerun Lean or modify the accepted proof bytes. Run `python tools/audit_results.py` to check receipt and source integrity.

The order-11 and order-12 papers prove conditional low-base-density components, not the complete order-11/12 theorem. The other papers likewise state exactly which part of their parent problem was formalized. The earlier ten-proof search remains paused at eight verified components.

## Upstream review

Padding PR12832, long-cycle PR17260 and kernel-packing PR12872 are merged. The latter two are shorter-proof replacements and preserve existing first-solve credit. The eight- and nine-vertex independent proofs are retained with attribution; their equivalents are already upstream and ours do not qualify as shorter replacements. Order-split PR14217 is also merged; the remaining submission dependencies are recorded separately. See the [dated upstream review](../receipts/upstream-review-20261129/review.md) for links, prepared branches and the latest recorded checks.

## Rebuilding and storage

1. Use an existing MiKTeX/pdfLaTeX installation with the packages listed in each `main.tex`.
2. Run `python tools/build_papers.py`; the script disables shell escape and automatic package installation.
3. With existing `reportlab` and `pypdf`, run `python tools/package_papers.py` for the collection and manifest.

For layout checks, run `python tools/review_papers.py` with existing Poppler, `pypdf` and Pillow. It checks the author, text bounds and resolved references, then renders every page for visual inspection. The build script fails on overfull boxes, unresolved references or duplicate labels.

Only PDFs, editable sources and compact evidence are published. Build logs, previews, toolchains and caches stay outside Git. The requested author label identifies the AI-authored manuscripts; it does not replace attribution of reused mathematics, software, or earlier formalizations.
