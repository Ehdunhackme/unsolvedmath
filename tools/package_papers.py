"""Package the compiled papers with a cover, bookmarks, index and hash manifest.

Requires existing reportlab and pypdf packages. Does not install dependencies.
Run after build_papers.py. Proof correctness remains evidenced by the retained
exact-target receipts; PDF packaging is not a new Lean verification.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
from xml.sax.saxutils import escape

from pypdf import PdfReader, PdfWriter
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
from reportlab.lib.units import mm
from reportlab.lib.pagesizes import A4
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
WORK = ROOT / "work/papers-build"
WORK.mkdir(parents=True, exist_ok=True)
AUTHOR = "GPT-6 Astra"
CATALOG = [
    ("01-long-cycle", "A Lean Formalization of a Long-Cycle Consequence of the Erdos-Gallai Theorem"),
    ("02-polynomial-padding", "A Lean-Verified Polynomial-Time Unary Padding Transducer"),
    ("03-finite-kernel-packing", "Finite Disjoint-Triple Kernel Packing: A Lean Formalization"),
    ("04-eight-vertex-bound", "A Lean-Verified Eight-Vertex Common-Complement Upper Bound"),
    ("05-nine-vertex-bound", "A Lean-Verified Nine-Vertex Common-Complement Upper Bound"),
    ("06-ten-vertex-bound", "A Lean-Verified Three-Host Obstruction on Ten Vertices"),
    ("07-twelve-vertex-low-density", "A Lean-Verified Low-Density Obstruction on Twelve Vertices"),
    ("08-eleven-vertex-low-density", "A Lean-Verified Low-Density Obstruction on Eleven Vertices"),
]

ledger = json.loads((ROOT / "results.json").read_text(encoding="utf-8"))
assert len(ledger["verified_results"]) == len(CATALOG) == 8
entries = []
start = 2
for (slug, title), result in zip(CATALOG, ledger["verified_results"]):
    pdf = PAPERS / slug / "paper.pdf"
    reader = PdfReader(pdf)
    assert reader.metadata.author == AUTHOR, slug
    assert "GPT-6 Astra" in reader.pages[0].extract_text(), slug
    assert sha256((ROOT / result["proof"]).read_bytes()).hexdigest() == result["source_sha256"]
    receipt = ROOT / result["receipt"]
    inputs = json.loads(receipt.with_name("inputs.json").read_text(encoding="utf-8"))
    entries.append({
        "directory": slug, "title": title, "author": AUTHOR,
        "pdf": f"{slug}/paper.pdf", "pages": len(reader.pages),
        "collection_start_page": start,
        "pdf_bytes": pdf.stat().st_size, "pdf_sha256": sha256(pdf.read_bytes()).hexdigest(),
        "component_id": result["id"], "classification": result["classification"],
        "is_new_mathematical_theorem": False, "is_full_parent_problem_solved": False,
        "proof": result["proof"], "source_sha256": result["source_sha256"],
        "receipt": result["receipt"], "checker_verdict": result["checker_verdict"],
        "axioms": result["axioms"], "run_url": result["run_url"],
        "dependency_pins": {key: inputs[key] for key in
                            ("checker_commit", "formal_conjectures_commit", "mathlib_commit")},
        "upstream_status_at_publication": result.get("upstream_status", result.get("upstream_pr")),
    })
    start += len(reader.pages)

styles = getSampleStyleSheet()
styles.add(ParagraphStyle("CoverTitle", fontName="Times-Bold", fontSize=25,
                         leading=29, spaceAfter=16, alignment=TA_CENTER))
styles.add(ParagraphStyle("CoverAuthor", fontName="Times-Roman", fontSize=14,
                         leading=19, alignment=TA_CENTER, spaceAfter=8))
styles.add(ParagraphStyle("CoverText", fontName="Times-Roman", fontSize=10.5,
                         leading=14, spaceAfter=9))
styles.add(ParagraphStyle("IndexText", fontName="Times-Roman", fontSize=10,
                         leading=13))
cover = WORK / "collection-cover.pdf"
doc = SimpleDocTemplate(str(cover), pagesize=A4, rightMargin=24*mm, leftMargin=24*mm,
                       topMargin=23*mm, bottomMargin=20*mm, title="Eight Lean-Verified Component Formalizations",
                       author=AUTHOR)
flow = [Paragraph("Eight Lean-Verified<br/>Component Formalizations", styles["CoverTitle"]),
        Paragraph(AUTHOR, styles["CoverAuthor"]),
        Paragraph("Revised 29 November 2026", styles["CoverAuthor"]), Spacer(1, 8*mm),
        Paragraph("Eight separate mathematical notes accompany eight accepted exact-target Lean proofs. "
                  "They cover a long-cycle theorem, a polynomial padding machine, finite kernel packing, "
                  "and five finite graph components. Numbered theorems and lemmas state the hypotheses; "
                  "explicit proofs develop each argument. Appendices record the formal artifacts and verification evidence.", styles["CoverText"]),
        Paragraph("These are formalizations of known mathematics and labelled components. "
                  "They do not establish eight new open-conjecture solutions. Machine acceptance, "
                  "upstream merge, mathematical priority, and journal peer review are distinct. "
                  "The repository records submission status separately.", styles["CoverText"]),
        Spacer(1, 4*mm)]
rows = [[Paragraph("Paper", styles["IndexText"]), Paragraph("Starts", styles["IndexText"])]]
for number, entry in enumerate(entries, 1):
    rows.append([Paragraph(f"{number}. {escape(entry['title'])}", styles["IndexText"]),
                 Paragraph(str(entry["collection_start_page"]), styles["IndexText"])])
table = Table(rows, colWidths=[146*mm, 16*mm], hAlign="LEFT")
table.setStyle(TableStyle([
    ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ("LINEBELOW", (0, 0), (-1, 0), .6, colors.HexColor("#222222")),
    ("BOTTOMPADDING", (0, 0), (-1, -1), 9),
    ("TOPPADDING", (0, 0), (-1, -1), 7),
    ("LEFTPADDING", (0, 0), (-1, -1), 0),
]))
flow += [table, Spacer(1, 7*mm),
         Paragraph("AI-authored formalization notes. The repository owner requested the author label "
                   "GPT-6 Astra. The Lean artifacts and retained checker receipts provide the formal evidence; "
                   "the prose is a reviewed companion exposition.", styles["CoverText"]),
         Paragraph('<link href="https://github.com/Ehdunhackme/unsolvedmath/tree/main/papers" '
                   'color="#244b72">Repository, individual PDFs, editable sources and manifests</link>', styles["CoverText"]),
         Paragraph("Collection page numbers in the index include this cover. Each paper retains its own "
                   "internal page numbering. PDF bookmarks open the individual papers.", styles["CoverText"])]
doc.build(flow)
assert len(PdfReader(cover).pages) == 1, "Cover must remain one page"
writer = PdfWriter()
writer.append(str(cover), import_outline=False)
for entry in entries:
    writer.append(str(PAPERS / entry["pdf"]), import_outline=False)
    writer.add_outline_item(entry["title"], entry["collection_start_page"] - 1)
writer.add_metadata({"/Title": "Eight Lean-Verified Component Formalizations", "/Author": AUTHOR,
                     "/Subject": "Eight AI-authored notes on accepted component formalizations"})
collection = PAPERS / "eight-verified-component-papers.pdf"
with collection.open("wb") as handle:
    writer.write(handle)
assert len(PdfReader(collection).pages) == start - 1
manifest = {"generated_utc": datetime.now(timezone.utc).isoformat(), "author": AUTHOR,
            "lean_version": "4.33.1", "verified_components": 8, "full_open_problems_solved": 0,
            "papers": entries, "collection": {"pdf": collection.name, "pages": start - 1,
                "bytes": collection.stat().st_size, "sha256": sha256(collection.read_bytes()).hexdigest()}}
(PAPERS / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
lines = ["# Eight Lean-verified component papers", "", "Author: **GPT-6 Astra**. Published 28 November 2026; revised 29 November 2026.", "",
         "[Read the complete collection](eight-verified-component-papers.pdf) | [aiXiv editions](aixiv.md) | [Artifact manifest](manifest.json)", "",
         "These eight AI-authored formalization notes explain the eight exact-target proofs retained in this repository. "
         "Each paper presents numbered theorems and lemmas with explicit proofs. Appendices record limitations, attribution, immutable proof sources, dependency pins, "
         "and accepted checker evidence. They concern known mathematics; none claims to solve a full original open conjecture.", "",
         "| Paper | PDF | Editable sources | Pages |", "|---|---|---|---|"]
for entry in entries:
    slug = entry["directory"]
    lines.append(f"| {entry['title']} | [PDF]({slug}/paper.pdf) | [LaTeX]({slug}/main.tex), "
                 f"[body]({slug}/body.tex), [Markdown]({slug}/paper.md) | {entry['pages']} |")
lines += ["", "## Verification and scope", "",
          "The accepted proofs use Lean 4.33.1 and the pinned dependencies recorded in the manifest. "
          "Every final declaration's transitive axiom report is exactly `propext`, `Classical.choice`, and `Quot.sound`. "
          "The papers reuse the existing exact-checker receipts; publication did not rerun Lean or modify the accepted proof bytes. "
          "Run `python tools/audit_results.py` to check receipt and source integrity.", "",
          "The order-11 and order-12 papers prove conditional low-base-density components, not the complete order-11/12 theorem. "
          "The other papers likewise state exactly which part of their parent problem was formalized. "
          "The earlier ten-proof search remains paused at eight verified components.", "",
          "## Upstream review", "",
          "Padding PR12832, long-cycle PR17260 and kernel-packing PR12872 are merged. The latter two are shorter-proof replacements "
          "and preserve existing first-solve credit. The eight- and nine-vertex independent proofs are retained with attribution; "
          "their equivalents are already upstream and ours do not qualify as shorter replacements. "
          "Order-split PR14217 is also merged; the remaining submission dependencies are recorded separately. "
          "See the [dated upstream review](../receipts/upstream-review-20261129/review.md) for links, prepared branches and the latest recorded checks.", "",
          "## Rebuilding and storage", "", "1. Use an existing MiKTeX/pdfLaTeX installation with the packages listed in each `main.tex`.",
          "2. Run `python tools/build_papers.py`; the script disables shell escape and automatic package installation.",
          "3. With existing `reportlab` and `pypdf`, run `python tools/package_papers.py` for the collection and manifest.", "",
          "For layout checks, run `python tools/review_papers.py` with existing Poppler, `pypdf` and Pillow. "
          "It checks the author, text bounds and resolved references, then renders every page for visual inspection. "
          "The build script fails on overfull boxes, unresolved references or duplicate labels.", "",
          "Only PDFs, editable sources and compact evidence are published. Build logs, previews, toolchains and caches stay outside Git. "
          "The requested author label identifies the AI-authored manuscripts; it does not replace attribution of reused mathematics, "
          "software, or earlier formalizations.", ""]
(PAPERS / "README.md").write_text("\n".join(lines), encoding="utf-8")
print(json.dumps(manifest["collection"], indent=2))
