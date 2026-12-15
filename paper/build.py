"""Build one annotated, bookmarked PDF. Run via python -B reproduce.py paper."""
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.lib.utils import simpleSplit
from pypdf import PdfReader,PdfWriter
import re, subprocess
from art import (Plate,register,figures,heat,EXAMPLES,T,OUT,ROOT,INK,TEAL,SUB,
                 MUT,PAPER,WHITE,SOFT,LINE,NIGHT,MINT,HONEY,WARM)
from typeset import typeset
from wafer import render as wafer_study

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
 ("H. W. Levinson, V. A. Markel and N. Triantafillou  ·  2021  ·  version 3",
  "Inversion of Band-Limited Discrete Fourier Transforms of Binary Images — Uniqueness and Algorithms",
  "https://arxiv.org/abs/2112.05855v3"),
 ("H. W. Levinson and I. Viviano  ·  2025  ·  version 3","Recovery of Integer Images from Minimal DFT Measurements — Uniqueness and Inversion Algorithms",
  "https://arxiv.org/abs/2510.11949v3"),
 ("Lean project  ·  version 4.33.1","Lean 4 release and kernel version used for the formal checks",
  "https://github.com/leanprover/lean4/releases/tag/v4.33.1"),
 ("G. Averkov and B. Langfeld  ·  2014","Homometry and Direct-Sum Decompositions of Lattice-Convex Sets",
  "https://arxiv.org/abs/1412.7676"),
 ("H. Ohlsson and Y. C. Eldar  ·  2013","On Conditions for Uniqueness in Sparse Phase Retrieval",
  "https://arxiv.org/abs/1308.5447"),
 ("E. Bunel Horriere  ·  Homometric polyominoes and extremal permanents  ·  2026",
  "The original 41-cell counterexample and its signed factorization",
  "https://github.com/isaack31/oeis-lean-proofs/blob/300d8e0a51d0aebf0369b3dad4b80218a4fe49dd/notes/en/first-pair.md"),
 ("National Institute of Standards and Technology  ·  updated 2026","Optical grating scatterometry",
  "https://www.nist.gov/programs-projects/optical-grating-scatterometry"),
 ("C. M. Roberts, N. Olivier, W. P. Wardley, S. Inampudi, W. Dickson, A. V. Zayats and V. A. Podolskiy  ·  2016",
  "Interscale mixing microscopy — far-field imaging beyond the diffraction limit",
  "https://doi.org/10.1364/OPTICA.3.000803"),
 ("T. A. White, A. S. Eggeman and P. A. Midgley  ·  Ultramicroscopy 110, 763–770  ·  2010",
  "Is precession electron diffraction kinematical? Part I — Phase-scrambling multislice simulations",
  "https://doi.org/10.1016/j.ultramic.2009.10.013"),
 ("P. A. Midgley and A. S. Eggeman  ·  IUCrJ 2, 126–136  ·  2015",
  "Precession electron diffraction — a topical review",
  "https://doi.org/10.1107/S2052252514022283"),
 ("W. Jin  ·  Simulation software  ·  version 0.1.2","grcwa — rigorous coupled-wave analysis in Python",
  "https://github.com/weiliangjinca/grcwa"),
 ("W. Jin, W. Li, M. Orenstein and S. Fan  ·  ACS Photonics 7  ·  2020",
  "Inverse Design of Lightweight Broadband Reflector for Relativistic Lightsail Propulsion",
  "https://doi.org/10.1021/acsphotonics.0c00768"),
 ("W.-J. Chen and coauthors  ·  Nanomaterials 15, 958  ·  2025",
  "Silicon nitride films with different nitrogen–oxygen ratios  ·  §3.2, Figure 4",
  "https://www.mdpi.com/2079-4991/15/13/958"),
 ("S. Kumar and coauthors  ·  Journal of Theoretical and Applied Physics 13, 299–304  ·  2019",
  "Memory effect in silicon nitride deposition using ICPCVD technique",
  "https://link.springer.com/article/10.1007/s40094-019-00354-4"),
 ("KLA Filmetrics  ·  Refractive index database",
  "Optical constants of a typical sample of silicon at 632.8 nm",
  "https://www.kla.com/products/instruments/refractive-index-database/si/silicon"),
 ("M. A. Green  ·  Solar Energy Materials and Solar Cells 92, 1305–1310  ·  2008",
  "Self-consistent optical parameters of intrinsic silicon at 300 K including temperature coefficients",
  "https://doi.org/10.1016/j.solmat.2008.06.009"),
 ("L. Li  ·  Journal of the Optical Society of America A 14, 2758–2767  ·  1997",
  "New formulation of the Fourier modal method for crossed surface-relief gratings",
  "https://doi.org/10.1364/JOSAA.14.002758"),
 ("K. S. Yee  ·  IEEE Transactions on Antennas and Propagation 14, 302–307  ·  1966",
  "Numerical solution of initial boundary value problems involving Maxwell’s equations in isotropic media",
  "https://doi.org/10.1109/TAP.1966.1138693"),
 ("J. A. Roden and S. D. Gedney  ·  Microwave and Optical Technology Letters 27, 334–339  ·  2000",
  "Convolution PML (CPML) — An efficient FDTD implementation of the CFS-PML for arbitrary media",
  "https://onlinelibrary.wiley.com/doi/abs/10.1002/1098-2760%2820001205%2927%3A5%3C334%3A%3AAID-MOP14%3E3.0.CO%3B2-A"),
 ("Teledyne FLIR  ·  Blackfly S BFS-U3-51S5C-BD  ·  Sony IMX250",
  "EMVA 1288 imaging performance  ·  Red quantum efficiency, temporal noise and capacity",
  "https://www.eureca.de/files/pdf/optoelectronics/flir/BFS-U3-51S5-BD2-EMVA-Imaging.pdf"),
 ("Teledyne FLIR  ·  Blackfly S BFS-U3-51S5C-BD2",
  "Camera specifications  ·  Pixel size and color sensor format",
  "https://www.teledynevisionsolutions.com/products/blackfly-s-board-level/?model=BFS-U3-51S5C-BD2"),
 ("A. Minenkov and coauthors  ·  ACS Applied Materials & Interfaces 16, 9517–9531  ·  2024",
  "Indium tin oxide electrodes  ·  Wafer resistivity, thickness and vertical grading",
  "https://pmc.ncbi.nlm.nih.gov/articles/PMC10895603/"),
 ("M. Schiek, S. Hollweger, A. Hertwig, E. Ermilova, M. Weise and O. Erdene-Ochir  ·  Zenodo 2024  ·  CC BY 4.0",
  "Complex refractive index of indium tin oxide thin films  ·  Graded wafer data, version 1",
  "https://zenodo.org/records/10790102"),
 ("S. Alam, A. Pandey, S. Bhattacharya, S. Mandal and V. K. Komarala  ·  Thin Solid Films  ·  2024",
  "Tin-doped indium oxide and contact resistivity with a silver film",
  "https://doi.org/10.1016/j.tsf.2024.140398"),
 ("M. White, L. Lolli, G. Brida, J. Gran and M. Rajteri  ·  Journal of Applied Physics 113, 243509  ·  2013",
  "Thermally grown oxide on silicon photodiodes  ·  Table IV",
  "https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=911553#page=4")
]


def frame(p,number,tag):
    p.rect(55,32,6,6,TEAL,1)
    p.label(69,38,"DIFFRACTION TWINS",8.4,"Bold",INK)
    p.label(557,38,tag.upper(),8.45,"Mono",TEAL,"right")
    p.line(55,48,557,48,LINE,.6)
    p.line(55,750,557,750,LINE,.6)
    p.label(55,766,"Computational preprint    /    Second edition    /    December 2026",8.65,"UI",MUT)
    p.label(557,766,str(number).rjust(2,"0"),9.2,"Bold",INK,"right")


def cover():
    p=Plate("front",792,612)
    p.rect(0,0,612,792,PAPER)
    p.line(49,48,563,48,INK,1.1)
    p.label(50,37,"INVERSE PROBLEMS    /    DISCRETE GEOMETRY",8.9,"Bold",TEAL)
    p.label(563,37,"SECOND EDITION    /    DECEMBER 2026",9,"Mono",SUB,"right")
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
    p.label(306,412,"Equal scalar powers",10,"UI",WHITE,"center")
    p.label(477,412,"No crossing",10,"UI",MINT,"center")
    p.label(50,471,"ABSTRACT",9.5,"Bold",TEAL)
    material=[
     "Two binary masks can touch the same electrodes at the same sites and have identical scalar Fourier intensities at every frequency, yet disagree on whether a conducting path exists. In a rectangle, 54 sites are necessary and sufficient if a change at any one site must preserve the crossing state of either mask. The same change that leaves the circuit state intact can identify the mask and the altered site.",
     "We prove six exact minima, give conductance bounds and construct pairs for arbitrary edit budgets. A single exact reading can even locate a fault among finitely many copies. Lean checks the mathematical results. Numerical experiments separate the pristine masks with vector waves and test a simulated camera on silicon. In a conducting film model, just 2 nm of lateral growth can close an open circuit."
    ]
    top=496
    for paragraph in material:
        for s in simpleSplit(paragraph,"Serif",11.6,510):
            p.label(50,top,s,11.6,"Serif",INK);top+=16.2
        top+=7
    if top>690:raise ValueError(("cover",top))
    p.line(50,697,562,697,LINE)
    p.label(50,718,"Published by Saarang Panth",10.4,"Bold",TEAL)
    for label,x,url in (
        ("Proof guide",370,"https://diffraction.academiccomeback.com/proofs/"),
        ("Code",425,"https://github.com/academiccomeback/diffraction-twins/tree/v2.0.1"),
        ("Interactive experiment",562,"https://diffraction.academiccomeback.com/experiment/")):
        width=pdfmetrics.stringWidth(label,"Bold",9.5)
        p.label(x,718,label,9.5,"Bold",TEAL,"right")
        p.c.linkURL(url,(x-width-2,792-722,x+2,792-707),thickness=0)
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
    for x,label,color in [(135,"Two disjoint paths",HONEY),(412,"Equal scalar powers",WHITE),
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
            (25,"Constrained returns"),(26,"Prior work and limits"),
            (28,"Locating one edit"),(30,"Finite panels"),(31,"Vector wave simulation"),
            (34,"Dielectric patterns on silicon"),(36,"Illuminating a finite panel"),
            (39,"Counting the light"),(42,"Testing the decoder"),
            (43,"A conductive optical material"),(45,"Electrical contacts"),(47,"Conducting sidewalls")]
    for num in range(2,n+2):
        frame(p,num,next(name for last,name in groups if num<=last))
        p.c.showPage()
    p.c.save()


def back(page):
    p=Plate("back",792,612)
    repo="https://github.com/academiccomeback/diffraction-twins"
    for side,(start,end) in enumerate(((0,10),(10,20),(20,len(REFS)))):
        frame(p,page+side,"Sources and reproduction")
        heading=["References and software","Related experiments and reproduction","Materials, wave propagation and imaging"][side]
        p.label(54,87,heading,22.6,"SerifB",INK)
        p.label(55,112,"Select a source to open it. Some entries are abbreviated. Preprint dates give the first posting.",10.25,"UI",SUB)
        step=39 if end-start>11 else 42 if end-start>10 else 47
        for j in range(start,end):
            authors,title,url=REFS[j]
            y=146+(j-start)*step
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
        y=146+(end-start)*step-17
        p.line(55,y,557,y,LINE,.44)
        p.label(55,y+32,["CHECKING THE MATHEMATICS","REPRODUCING THE EXPERIMENT","TESTING THE OPTICAL MODEL"][side],9.6,"Bold",TEAL)
        lines=(["The second edition includes the paper, experiment, sources, numerical inputs and validation records.",
                "The inspection notes give the optical assumptions and show how to reproduce the photon trials."] if side else
               ["The Lean source includes a page-by-page selection of exact statements. The project pins Mathlib.",
                "The audit records the logical dependencies of every public theorem in the proof index."])
        if side==2:
            lines=["The wafer study gives optical and electrical inputs and the full attribution for the data in [30].",
                   "We interpolate two rows of the graded ITO data. Each fabricated specimen would need calibration."]
        for j,s in enumerate(lines):p.label(55,y+54+15*j,s,9.9,"UI",INK)
        links=([("Research repository",repo),("Inspection notes",repo+"/blob/v2.0.1/INSPECTION.md")] if side else
               [("Proof guide",repo+"/blob/v2.0.1/PROOFS.md"),("Lean reference manual   /   Axioms","https://lean-lang.org/doc/reference/latest/Axioms/")])
        if side==2:
            links=[("Wafer study and controls",repo+"/blob/v2.0.1/WAFER.md"),
                   ("Data license   /   CC BY 4.0","https://creativecommons.org/licenses/by/4.0/")]
        for j,(label,url) in enumerate(links):
            x=55+226*j
            p.label(x,y+94,label,10.1,"Bold",TEAL)
            p.c.linkURL(url,(x,792-y-103,x+210,792-y-80),thickness=0)
        if side:
            p.label(55,719,"The paper is AI-assisted. Independent mathematical review and experimental validation remain open.",9.9,"UI",SUB)
        p.c.showPage()
    p.c.save()


def build():
    T.mkdir(exist_ok=True,parents=True);OUT.mkdir(exist_ok=True,parents=True)
    register();figures();wafer_study();titles,n,log=typeset()
    if n!=len(titles) or n!=46 or re.search("Overfull|Missing character|free=-",log):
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
    for ref in last.pages:
        writer.add_page(ref)
    for i,t in enumerate([TITLE]+titles+["References and software","Related experiments and reproduction","Materials, wave propagation and imaging"]):
        writer.add_outline_item(t,i)
    writer.page_mode="/UseNone"
    dest=OUT/"diffraction-twins.pdf"
    with dest.open("wb") as f:writer.write(f)
    check=PdfReader(dest)
    if len(check.pages)!=n+4 or len(check.outline)!=n+4:raise ValueError("pagination")
    links=[o.get_object()["/A"]["/URI"] for q in check.pages[-3:] for o in q["/Annots"]]
    if len(links)!=len(REFS)+6 or any(url not in links for _,_,url in REFS):raise ValueError("missing links")
    print(dest.name,len(check.pages),"pages,",len(links),"links,",dest.stat().st_size,"bytes")


if __name__=="__main__":
    build()
