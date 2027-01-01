"""Add running headers, footers and bookmarks after compiling height.tex."""
from io import BytesIO
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
titles=['Decision procedure', 'An unbounded family', 'The role of abc', 'I   /   Uniform power bound', 'Divisibility and coefficients', 'Laurent supports', 'Curve through the center', 'Independence on the curve', 'Final order comparison', 'II   /   Effective descent', 'Cubic gap', 'Slow growth', 'Laurent identity', 'Regular triples', 'Complex phases', 'Pell reduction', 'Common seed', 'Mixed reduction', 'Growing smaller entry', 'Middle entries', 'Odd indices', 'Repeated seed', 'Exceptional ratio', 'Separated entries', 'Scope of the result', 'Search radius', 'Real feasibility test']
src=PdfReader('height.pdf')
assert len(src.pages)==len(titles)
out=PdfWriter()
for i,(page,title) in enumerate(zip(src.pages,titles),1):
    w,h=map(float,(page.mediabox.width,page.mediabox.height))
    buf=BytesIO()
    c=Canvas(buf,pagesize=(w,h))
    c.setFillColor(HexColor('#006863'))
    c.setFont('Helvetica-Bold',9)
    c.drawString(68,h-40,'NUMBER THEORY     /     RESEARCH DRAFT')
    c.setFillColor(HexColor('#536375'))
    c.setFont('Helvetica',9)
    c.drawRightString(w-68,h-40,title)
    c.setStrokeColor(HexColor('#B1C6CB'))
    c.setLineWidth(0.65)
    c.line(68,h-50,w-68,h-50)
    c.line(68,53,w-68,53)
    c.setFillColor(HexColor('#536375'))
    c.setFont('Helvetica',9)
    label='Problem 1.8     /     Height algorithm'
    c.drawString(68,37,label)
    c.setFillColor(HexColor('#006863'))
    c.setFont('Helvetica-Bold',9)
    c.drawRightString(w-68,37,f'{i:02}   /   {len(titles):02}')
    c.save()
    pg=PdfReader(buf).pages[0]
    page.merge_page(pg)
    out.add_page(page)
    out.add_outline_item(title,i-1)
out.add_metadata({'/Title':'Problem 1.8     /     Height algorithm in Z[√−2]','/Subject':'A proposed effective criterion for D(z)-quadruples'})
out.write('Problem_1_8_Height_Algorithm.pdf')
