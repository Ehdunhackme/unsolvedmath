"""Check PDF text geometry and render compact sheets for human layout review.

Requires existing Poppler, pypdf and Pillow. Outputs stay in ignored work/.
This checks document layout and metadata, not mathematical correctness.
"""
from pathlib import Path
import json
import math
import re
import subprocess
import xml.etree.ElementTree as ET

from PIL import Image, ImageDraw
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'work/papers-preview'
OUT.mkdir(parents=True, exist_ok=True)
records = []
for pdf in sorted((ROOT / 'papers').glob('*/paper.pdf')):
    slug = pdf.parent.name
    dest = OUT / slug
    dest.mkdir(exist_ok=True)
    for old in dest.glob('page-*.png'):
        assert old.resolve().parent == dest.resolve()
        old.unlink()
    reader = PdfReader(pdf)
    assert reader.metadata.author == 'GPT-6 Astra', slug
    text = '\n'.join(page.extract_text() or '' for page in reader.pages)
    assert 'GPT-6 Astra' in text and '??' not in text, slug
    bbox = dest / 'text-bounds.xhtml'
    subprocess.run(['pdftotext', '-bbox', str(pdf), str(bbox)],
                   check=True, capture_output=True)
    # Poppler may emit non-XML control characters for mathematical glyphs.
    # Remove these from the parser input; geometry attributes are unchanged.
    xml_text = bbox.read_text(encoding='utf-8')
    xml_text = re.sub(r'[\x00-\x08\x0b\x0c\x0e-\x1f]', '', xml_text)
    doc = ET.fromstring(xml_text)
    outside = []
    for number, page in enumerate(doc.findall('.//{*}page'), 1):
        width, height = float(page.get('width')), float(page.get('height'))
        # Allow 3pt optical punctuation protrusion from microtype. The source
        # margins are 26mm; ordinary terminal periods protrude about 2.12pt.
        left = 26 * 72 / 25.4 - 3
        right = width - left
        for word in page.findall('.//{*}word'):
            bounds = [float(word.get(key)) for key in ('xMin', 'yMin', 'xMax', 'yMax')]
            if bounds[0] < left or bounds[2] > right or bounds[1] < 0 or bounds[3] > height:
                outside.append({'page': number, 'text': word.text, 'bounds': bounds})
    subprocess.run(['pdftoppm', '-r', '85', '-png', str(pdf), str(dest / 'page')],
                   check=True, capture_output=True)
    pages = sorted(dest.glob('page-*.png'), key=lambda p: int(p.stem.split('-')[-1]))
    assert len(pages) == len(reader.pages)
    canvas = Image.new('RGB', (1240, math.ceil(len(pages) / 2) * 890), (235, 235, 235))
    draw = ImageDraw.Draw(canvas)
    for index, path in enumerate(pages):
        with Image.open(path) as source:
            thumb = source.convert('RGB')
        thumb.thumbnail((600, 850))
        x, y = 15 + (index % 2) * 620, 28 + (index // 2) * 890
        canvas.paste(thumb, (x, y))
        draw.text((x, y - 19), f'{slug} / page {index + 1}', fill='black')
    contact = OUT / (slug + '-contact.jpg')
    canvas.save(contact, quality=90)
    body = pdf.with_name('body.tex').read_text(encoding='utf-8')
    environments = {name: len(re.findall(r'\\begin\{' + name + r'\}', body))
                    for name in ('theorem', 'lemma', 'proposition', 'corollary', 'proof')}
    record = {'paper': slug, 'pages': len(reader.pages), 'bytes': pdf.stat().st_size,
              'author': reader.metadata.author, 'outside_text_margins': outside,
              'environments': environments, 'contact_sheet': str(contact)}
    records.append(record)
    print(json.dumps(record), flush=True)
(OUT / 'render-results.json').write_text(json.dumps(records, indent=2) + '\n', encoding='utf-8')
if any(row['outside_text_margins'] for row in records):
    raise SystemExit('Review text outside the intended page margins before publication.')
