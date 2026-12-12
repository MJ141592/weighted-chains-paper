# /// script
# requires-python = ">=3.10"
# dependencies = ["reportlab>=4,<5"]
# ///
"""Build the standalone cycle note with ReportLab and pdfLaTeX."""
from pathlib import Path
import shutil
import subprocess

from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WORK = ROOT / ".context/tmp/lift/cycles"
NAME = "cycle-formulation"


def diagram():
    """The directed costs for the three words on the first page."""
    pdf = canvas.Canvas(str(WORK / "triangle.pdf"), pagesize=(176, 116), invariant=1)
    ink = HexColor("#162F47")
    sea = HexColor("#006C64")
    words = ["001", "122", "200"]
    centres = [(26, 99), (150, 99), (88, 16)]
    for word, (x, y) in zip(words, centres):
        pdf.setFillColor(HexColor("#E6F5F2"))
        pdf.roundRect(x - 25, y - 14, 50, 28, 5, fill=1, stroke=0)
        pdf.setFillColor(ink)
        pdf.setFont("Helvetica-Bold", 15)
        pdf.drawCentredString(x, y - 5, word)

    for j, (x, y) in enumerate(centres):
        u, v = centres[(j + 1) % 3]
        dx, dy = u - x, v - y
        length = (dx * dx + dy * dy) ** 0.5
        dx, dy = dx / length, dy / length
        gap = 29 if dy == 0 else 22
        end = length - gap
        pdf.saveState()
        pdf.transform(dx, dy, -dy, dx, x, y)
        pdf.setStrokeColor(sea)
        pdf.setLineWidth(1.7)
        pdf.line(gap, 0, end - 6, 0)
        arrow = pdf.beginPath()
        arrow.moveTo(end, 0)
        arrow.lineTo(end - 8, 3.6)
        arrow.lineTo(end - 8, -3.6)
        arrow.close()
        pdf.setFillColor(sea)
        pdf.drawPath(arrow, fill=1, stroke=0)
        pdf.circle(length / 2, 0, 10, fill=1, stroke=0)
        pdf.restoreState()
        drops = sum(a > b for a, b in zip(words[j], words[(j + 1) % 3]))
        pdf.setFont("Helvetica-Bold", 12)
        pdf.setFillColor(HexColor("#FFFFFF"))
        pdf.drawCentredString((x + u) / 2, (y + v) / 2 - 4, str((drops + 1) // 2))
    pdf.save()


if __name__ == "__main__":
    WORK.mkdir(parents=True, exist_ok=True)
    diagram()
    # The second pass reads the PDF bookmarks written by the first.
    for _ in range(2):
        subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", HERE / f"{NAME}.tex"],
            cwd=WORK, check=True,
        )
    output = ROOT / "output/pdf"
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(WORK / f"{NAME}.pdf", output / f"{NAME}.pdf")
