"""Check extraction, references, bounds and render every page for inspection."""
from pathlib import Path
from PIL import Image
import pdfplumber
from pypdf import PdfReader
from art import ROOT,T,OUT
import re,subprocess


def inspect():
    path=OUT/"diffraction-twins.pdf"
    reader=PdfReader(path)
    sources=[item for page in reader.pages[-3:] for item in page.get("/Annots",[])]
    if len(reader.pages)!=50:raise ValueError("second-edition page count")
    front=[a.get_object()["/A"]["/URI"] for a in reader.pages[0].get("/Annots",[])]
    if len(set(front))!=3 or not all(a.startswith("https://") for a in front):
        raise ValueError("cover resources")
    if len(sources)!=38:raise ValueError("external links")
    if len({a.get_object()["/A"]["/URI"] for a in sources})!=38:
        raise ValueError("duplicate reference or resource link")
    if [reader.get_destination_page_number(mark) for mark in reader.outline]!=list(range(50)):
        raise ValueError("bookmark destinations")
    with pdfplumber.open(str(path)) as doc:
        words=[]
        for j,p in enumerate(doc.pages,1):
            lines=p.extract_text() or ""
            words.append(lines)
            if len(lines)<360:raise ValueError(("short extraction",j))
            if any(u in lines for u in ("\ufffd","(cid:","\u0000")):
                print("Check glyph extraction on",j)
            if min(c["x0"]for c in p.chars)<30 or max(c["x1"]for c in p.chars)>584:
                raise ValueError(("horizontal margin",j))
            if not 605<p.width<615 or not 785<p.height<795:raise ValueError("paper size")
            if j not in (1,len(doc.pages)):
                body=[c for c in p.chars if 58<c["top"]<743]
                if max(c["bottom"] for c in body)>744:raise ValueError(("footer",j))
        text="\n\n".join(words)
        (T/"extracted.txt").write_text(text,"utf-8")
        if re.search("LAYOUT[ ]*ONLY|PLACEHOLDER|XXXX+|@@|NOT DATA",text):
            raise ValueError("unexpected draft material")
        captions=[int(n) for n in re.findall(r"(?m)^Figure\s*(\d+)\.",text)]
        if captions!=list(range(1,24)):raise ValueError(("check caption sequence",captions))
        if "Diffraction twins" not in text or "The 54-site pair" not in text:raise ValueError("text")
    if len(reader.outline)!=len(reader.pages):raise ValueError("outlines")
    dest=T/"page"
    subprocess.run(["pdftoppm","-png","-scale-to","1024",str(path),str(dest)],check=True)
    for start in range(1,len(reader.pages)+1,6):
        count=min(6,len(reader.pages)-start+1)
        sheet=Image.new("RGB",(413*3,535*((count+2)//3)),(197,207,210))
        for j in range(count):
            page=Image.open(T/f"page-{start+j:02}.png").convert("RGB")
            page.thumbnail((405,525),Image.Resampling.LANCZOS)
            sheet.paste(page,((j%3)*413+4,(j//3)*535+4))
        sheet.save(T/f"check-{start:02}.png")
    print("Rendered and extracted",len(reader.pages),"pages,",len(text),"characters.")


if __name__=="__main__":
    inspect()
