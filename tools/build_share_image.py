"""Create the X attachment from genuine, unmodified PDF excerpts.

Requires existing Pillow and Poppler. Renders stay in ignored work/.
"""
from pathlib import Path
import subprocess

from PIL import Image, ImageDraw, ImageFont, PngImagePlugin

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / 'work/papers-preview/share'
WORK.mkdir(parents=True, exist_ok=True)
OUT = ROOT / 'papers/share/x-launch.png'
PDF = ROOT / 'papers/01-long-cycle/paper.pdf'


def font(size, bold=False):
    candidates = [Path('C:/Windows/Fonts') / ('arialbd.ttf' if bold else 'arial.ttf'),
                  Path('/usr/share/fonts/truetype/dejavu') /
                  ('DejaVuSans-Bold.ttf' if bold else 'DejaVuSans.ttf')]
    return ImageFont.truetype(str(next(p for p in candidates if p.exists())), size)


def excerpt(page, bounds):
    prefix = WORK / f'page-{page}'
    subprocess.run(['pdftoppm', '-f', str(page), '-l', str(page), '-singlefile',
                    '-r', '200', '-png', str(PDF), str(prefix)], check=True, capture_output=True)
    with Image.open(prefix.with_suffix('.png')) as source:
        # Bounds were reviewed on the 703 x 994 pixel, 85 dpi preview.
        xscale, yscale = source.width / 703, source.height / 994
        box = tuple(round(v * (xscale if i % 2 == 0 else yscale))
                    for i, v in enumerate(bounds))
        crop = source.convert('RGB').crop(box)
    crop.thumbnail((744, 245), Image.Resampling.LANCZOS)
    return crop


canvas = Image.new('RGB', (1600, 900), '#fbfaf7')
draw = ImageDraw.Draw(canvas)
ink, muted, accent = '#18201e', '#58615d', '#245b49'
draw.text((76, 64), 'AI-ASSISTED MATHEMATICS', font=font(23, True), fill=accent)
draw.text((68, 112), '8', font=font(218, True), fill=ink)
draw.text((76, 365), 'Lean-verified', font=font(57, True), fill=ink)
draw.text((76, 432), 'component proofs', font=font(57, True), fill=ink)
draw.text((78, 548), '8 papers. Full proof code.', font=font(29), fill=ink)
draw.text((78, 591), 'Axiom-audit receipts.', font=font(29), fill=ink)
draw.text((78, 691), 'Known mathematics, formally checked.', font=font(23), fill=muted)

for top, label, page, bounds in [
    (94, '01  /  THE LONG-CYCLE THEOREM', 1, (82, 383, 622, 535)),
    (443, 'FROM THE SAME PAPER  /  LEMMA + PROOF', 3, (82, 338, 622, 483)),
]:
    draw.rectangle((728, top, 1524, top + 310), fill='white', outline='#d5dad6', width=2)
    draw.text((755, top + 24), label, font=font(19, True), fill=accent)
    crop = excerpt(page, bounds)
    canvas.paste(crop, (754, top + 76))

draw.line((76, 794, 1524, 794), fill='#c8ceca', width=2)
draw.text((78, 824), 'github.com/Ehdunhackme/unsolvedmath', font=font(27), fill=ink)
draw.text((1280, 827), '29 NOV 2026', font=font(22), fill=muted)
info = PngImagePlugin.PngInfo()
info.add_text('Description', 'Eight Lean-verified component formalizations of known mathematics. '
              'Actual excerpts from paper 01, pages 1 and 3. No claim of eight new open-conjecture solutions.')
OUT.parent.mkdir(exist_ok=True)
canvas.save(OUT, optimize=True, pnginfo=info)
print(f'{OUT}: {OUT.stat().st_size:,} bytes')
