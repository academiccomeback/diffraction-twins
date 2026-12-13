"""Build one annotated, bookmarked PDF. Run via python -B reproduce.py paper."""
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.lib.utils import simpleSplit
from pypdf import PdfReader,PdfWriter
import re, subprocess
from art import (Plate,register,figures,heat,EXAMPLES,T,OUT,ROOT,INK,TEAL,SUB,
                 MUT,PAPER,WHITE,SOFT,LINE,NIGHT,MINT,HONEY,WARM)
from typeset import typeset

TITLE="Diffraction twins"
SUBTITLE="Equal Fourier intensities, different electrical paths"
REFS=[
 ("J. Rosenblatt and P. D. Seymour  ·  1982","The Structure of Homometric Sets",
  "https://epubs.siam.org/doi/10.1137/0603035"),
 ("U. Grimm and M. Baake  ·  2008","Homometric Point Sets and Inverse Problems",
  "https://arxiv.org/abs/0808.0094"),
 ("Y. Jiao, F. H. Stillinger and S. Torquato  ·  2010","Geometrical Ambiguity of Pair Statistics. II. Heterogeneous Media",
  "https://arxiv.org/abs/1007.1374"),
 ("M. Fernández and F. Fritzen  ·  2020","On the Generation of Periodic Discrete Structures with Identical Two-Point Correlation",
  "https://arxiv.org/abs/2002.01234"),
 ("E. R. Cluff, R. L. Weber, C. G. Nyborg, B. A. Jensen, S. G. Baird and D. T. Fullwood  ·  2026",
  "Quantifying Degeneracy in Two-Point Statistics for Small Two-Phase Composite Structures",
  "https://www.mdpi.com/2504-477X/10/3/119"),
 ("D. A. Barmherzig, J. Sun, T. J. Lane, P.-N. Li and E. J. Candès  ·  2019",
  "Holographic Phase Retrieval and Reference Design",
  "https://arxiv.org/abs/1901.06453"),
 ("H. W. Levinson and V. A. Markel  ·  2020","Binary Discrete Fourier Transform and its Inversion",
  "https://arxiv.org/abs/2011.10130"),
 ("H. W. Levinson, V. A. Markel and N. Triantafillou  ·  2021",
  "Inversion of Band-Limited Discrete Fourier Transforms of Binary Images",
  "https://arxiv.org/abs/2112.05855"),
 ("H. W. Levinson and I. Viviano  ·  2025","Recovery of Integer Images from Minimal DFT Measurements",
  "https://arxiv.org/abs/2510.11949"),
 ("Lean project  ·  version 4.33.1","Lean 4 release and kernel version used for the formal checks",
  "https://github.com/leanprover/lean4/releases/tag/v4.33.1"),
 ("G. Averkov and B. Langfeld  ·  2014","Homometry and Direct-Sum Decompositions of Lattice-Convex Sets",
  "https://arxiv.org/abs/1412.7676"),
 ("H. Ohlsson and Y. C. Eldar  ·  2013","On Conditions for Uniqueness in Sparse Phase Retrieval",
  "https://arxiv.org/abs/1308.5447")
]


def frame(p,number,tag):
    p.rect(55,32,6,6,TEAL,1)
    p.label(69,38,"DIFFRACTION TWINS",8.4,"Bold",INK)
    p.label(557,38,tag.upper(),8.45,"Mono",TEAL,"right")
    p.line(55,48,557,48,LINE,.6)
    p.line(55,750,557,750,LINE,.6)
    p.label(55,766,"Computational preprint    /    December 2026",8.65,"UI",MUT)
    p.label(557,766,str(number).rjust(2,"0"),9.2,"Bold",INK,"right")


def cover():
    p=Plate("front",792,612)
    p.rect(0,0,612,792,PAPER)
    p.line(49,48,563,48,INK,1.1)
    p.label(50,37,"INVERSE PROBLEMS    /    DISCRETE GEOMETRY",8.9,"Bold",TEAL)
    p.label(563,37,"DECEMBER 2026",9,"Mono",SUB,"right")
    p.label(46.5,117,TITLE,49,"SerifB",INK)
    p.label(50,150,SUBTITLE,17.5,"UI",SUB)
    p.rect(49,178,514,258,NIGHT,7)
    p.label(81,207,"A   /   CLOSED",9,"Bold",HONEY)
    p.label(306,207,"SHARED INTENSITY",9,"Bold",WHITE,"center")
    p.label(530,207,"B   /   OPEN",9,"Bold",MINT,"right")
    p.board(EXAMPLES["plane"],0,80,224,18,dark=True,routing=True)
    p.board(EXAMPLES["plane"],1,423,224,18,dark=True)
    p.put(222,221,168,168,heat(EXAMPLES["plane"],N=560))
    p.label(134,412,"Two disjoint paths",10,"UI",HONEY,"center")
    p.label(306,412,"All frequencies agree",10,"UI",WHITE,"center")
    p.label(477,412,"No crossing",10,"UI",MINT,"center")
    p.label(50,471,"ABSTRACT",9.5,"Bold",TEAL)
    material=[
     "Two binary circuits can have the same aperiodic diffraction at every frequency, touch the same electrodes at the same sites and still carry current differently. We find a minimum planar pair of area 54 for which a single cell change cannot reverse either crossing state. The full intensity grid can identify every change of up to three cells in this pair. Four edits per mask can restore the ambiguity.",
     "We construct larger pairs for arbitrary defect budgets and prove an order-optimal area bound with a quantitative noise margin. For a separate 26 × 9 design at a material contrast of one million to one, rational trial fields bound the continuum conductance ratio between 52,657 and 52,772. These are predictions of idealized models."
    ]
    top=496
    for paragraph in material:
        for s in simpleSplit(paragraph,"Serif",11.6,510):
            p.label(50,top,s,11.6,"Serif",INK);top+=16.2
        top+=7
    if top>690:raise ValueError(("cover",top))
    p.line(50,697,562,697,LINE)
    p.label(50,718,"Published by Saarang Panth",10.4,"Bold",TEAL)
    p.label(562,718,"Paper   /   Code   /   Interactive experiment",9.5,"UI",SUB,"right")
    p.label(50,741,"AI-assisted mathematical and computational study. Independent review remains open.",10.25,"UI",SUB)
    p.finish()


def overview():
    p=Plate("overview",282,824)
    p.rect(0,0,824,282,NIGHT)
    p.label(135,36,"A    /    CLOSED",13,"Bold",HONEY,"center")
    p.label(412,36,"SHARED DIFFRACTION",13,"Bold",WHITE,"center")
    p.label(689,36,"B    /    OPEN",13,"Bold",MINT,"center")
    p.board(EXAMPLES["plane"],0,78,56,19,dark=True,routing=True)
    p.board(EXAMPLES["plane"],1,632,56,19,dark=True)
    p.put(325,54,174,174,heat(EXAMPLES["plane"],N=696))
    for x,label,color in [(135,"Two disjoint paths",HONEY),(412,"All frequencies agree",WHITE),
                          (689,"No crossing",MINT)]:
        p.label(x,257,label,14.8,"UI",color,"center")
    p.finish()
    subprocess.run(["pdftoppm","-singlefile","-r","144","-png",str(T/"overview.pdf"),
                    str(OUT.parent/"overview")],check=True)


def headers(n):
    p=Plate("frames",792,612)
    groups=[(4,"The finite experiment"),(8,"Scaling and lower bounds"),
            (10,"Continuum transport"),(12,"Three-dimensional geometry"),
            (14,"Recovering phase information"),(18,"Enumeration and proof checks"),
            (20,"Changing the sample"),(24,"Arbitrary defect budgets"),
            (25,"Constrained returns"),(26,"Prior work and limits")]
    for num in range(2,n+2):
        frame(p,num,next(name for last,name in groups if num<=last))
        p.c.showPage()
    p.c.save()


def back(page):
    p=Plate("back",792,612)
    frame(p,page,"Sources")
    p.label(54,87,"References and software",23.1,"SerifB",INK)
    p.label(55,112,"Select any entry to open its source. Preprint dates refer to the first posted version.",10.25,"UI",SUB)
    for j,(authors,title,url) in enumerate(REFS):
        y=146+j*47.2
        p.line(55,y-17,557,y-17,LINE,.44)
        p.label(55,y+1,f"[{j+1}]",10.3,"Mono",TEAL)
        def fit(x,top,word,size,font,col):
            while pdfmetrics.stringWidth(word,font,size)>446:size-=.1
            if size<8.1:raise ValueError(("font size",word,size))
            p.label(x,top,word,size,font,col)
        fit(90,y,title,10.7,"Bold",INK)
        fit(90,y+15.6,authors,9.7,"UI",SUB)
        p.line(554,y-5,548,y+1,TEAL,1.05)
        p.line(554,y-5,554,y,TEAL,1.05);p.line(554,y-5,549,y-5,TEAL,1.05)
        p.c.linkURL(url,(55,792-y-23,558,792-y+15),relative=0,thickness=0)
    p.line(55,696,557,696,LINE,.44)
    p.label(55,716,"The exact Mathlib revision and the lists of logical dependencies are in the archive.",9.8,"UI",SUB)
    p.label(55,732,"Lean reference manual   /   Axioms",9.6,"Bold",TEAL)
    p.c.linkURL("https://lean-lang.org/doc/reference/latest/Axioms/",(55,54,245,71),thickness=0)
    p.finish()


def build():
    T.mkdir(exist_ok=True,parents=True);OUT.mkdir(exist_ok=True,parents=True)
    register();figures();titles,n,log=typeset()
    if n!=len(titles) or n!=25 or re.search("Overfull|Missing character|free=-",log):
        raise RuntimeError("inspect pagination or missing glyphs")
    cover();back(n+2);headers(n);overview()
    writer=PdfWriter()
    writer.add_metadata({"/Title":TITLE+" — "+SUBTITLE,
                         "/Subject":"Homometric binary masks, defect recovery and electrode conductance",
                         "/Author":"Saarang Panth",
                         "/Keywords":"homometry, diffraction, inverse problems, phase retrieval"})
    front,frames,body,last=[PdfReader(T/(x+".pdf"))for x in ("front","frames","body","back")]
    writer.add_page(front.pages[0])
    for i,framepage in enumerate(frames.pages):
        framepage.merge_page(body.pages[i])
        writer.add_page(framepage)
    writer.add_page(last.pages[0])
    for i,t in enumerate([TITLE]+titles+["References and software"]):
        writer.add_outline_item(t,i)
    writer.page_mode="/UseNone"
    dest=OUT/"diffraction-twins.pdf"
    with dest.open("wb") as f:writer.write(f)
    check=PdfReader(dest)
    if len(check.pages)!=n+2 or len(check.outline)!=n+2:raise ValueError("pagination")
    links=[o.get_object()["/A"]["/URI"] for o in check.pages[-1]["/Annots"]]
    if len(links)!=13 or any(url not in links for _,_,url in REFS):raise ValueError("missing links")
    print(dest.name,len(check.pages),"pages,",len(links),"links,",dest.stat().st_size,"bytes")


if __name__=="__main__":
    build()
