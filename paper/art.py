"""Original vector diagrams generated from the integer masks.

ReportLab draws text and geometry. Heat maps are direct evaluations of the
wave sum on the indicated frequency square, with no underlying photographs.
"""
from pathlib import Path
from io import BytesIO
import math, os, sys, json, csv
import numpy as np
from PIL import Image
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import letter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from masks import EXAMPLES,points,sites,path,require

T=ROOT/"tmp"/"pdfs"
OUT=ROOT/"output"/"pdf"
W=502
INK="#122635"; SUB="#446071"; MUT="#637C89"; SOFT="#E9F0F2"; LINE="#C4D2D6"
TEAL="#006C68"; COPPER="#AE501D"; TINT="#DDF2EF"; WARM="#B65318"; COOL="#027970"
NIGHT="#0F2230"; HONEY="#FFB977"; MINT="#6BE4CD"; WHITE="#FFFFFF"; PAPER="#F7F8F5"

def register():
    win=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
    system=Path("/usr/share/fonts/truetype/dejavu")
    for name,windows,nix in [("UI","segoeui.ttf","DejaVuSans.ttf"),
                             ("Bold","segoeuib.ttf","DejaVuSans-Bold.ttf"),
                             ("Serif","georgia.ttf","DejaVuSerif.ttf"),
                             ("SerifB","georgiab.ttf","DejaVuSerif-Bold.ttf"),
                             ("Mono","consola.ttf","DejaVuSansMono.ttf")]:
        filename=win/windows if (win/windows).exists() else system/nix
        pdfmetrics.registerFont(TTFont(name,str(filename)))

class Plate:
    """Typesetting coordinates are in PDF points, measured from top left."""
    def __init__(self,f,h,w=W):
        self.c=canvas.Canvas(str(T/(f+".pdf")),pagesize=(w,h),invariant=1,pageCompression=1)
        self.w=w;self.h=h

    def label(self,x,y,s,size=10,font="UI",color=INK,align="left"):
        c=self.c
        c.setFillColor(HexColor(color));c.setFont(font,size)
        f={"left":c.drawString,"right":c.drawRightString,"center":c.drawCentredString}[align]
        f(x,self.h-y,str(s))

    def line(self,x,y,X,Y,color=LINE,sw=.7,dashed=False):
        c=self.c;c.setLineWidth(sw);c.setStrokeColor(HexColor(color))
        c.setDash([3,2] if dashed else [])
        c.line(x,self.h-y,X,self.h-Y)
        if dashed:c.setDash([])

    def rect(self,x,y,w,h,color=SOFT,r=0):
        c=self.c;c.setFillColor(HexColor(color));c.roundRect(x,self.h-y-h,w,h,r,stroke=0,fill=1)

    def dot(self,x,y,r,color):
        c=self.c;c.setFillColor(HexColor(color));c.circle(x,self.h-y,r,stroke=0,fill=1)

    def put(self,x,y,w,h,im):
        self.c.drawImage(ImageReader(im),x,self.h-y-h,width=w,height=h)

    def finish(self):
        self.c.showPage();self.c.save()

    def board(self,example,side,x,y,s,z=0,dark=False,routing=False,rails=True,tiles=False):
        n,a,b=example
        w,h,d=n
        char=(a,b)[side]
        color=(HONEY,MINT)[side] if dark else (WARM,COOL)[side]
        empty="#223B4E" if dark else "#E4ECEF"
        gap=min(.42,s*.05)
        for row in range(h):
            for col in range(w):
                bit=char[(z*h+row)*w+col]=="#"
                l=x+s*col;t=y+s*row
                self.rect(l+gap,t+gap,s-2*gap,s-2*gap,color if bit and not tiles else empty,min(1.2,s/15))
                if tiles and bit:
                    self.rect(l,t+s/3,s,s/3,color)
                    self.rect(l+s/3,t,s/3,s,color)
        if rails:
            for x0 in (x-2.3,x+w*s+2.3):
                self.line(x0,y,x0,y+h*s,color,1.4)
        if routing:
            route=path(points(char,n),n)
            for j,(u,v,k) in enumerate(route):
                if k!=z:continue
                cx=x+(u+.5)*s;cy=y+(v+.5)*s
                if not j:self.line(x-2,cy,cx,cy,WHITE,1.25)
                if j+1==len(route):self.line(cx,cy,x+w*s+2,cy,WHITE,1.25)
                if j and route[j-1][2]==z:
                    a0,b0,_=route[j-1]
                    self.line(x+(a0+.5)*s,y+(b0+.5)*s,cx,cy,WHITE,1.25)
                if (j and route[j-1][2]!=z) or (j+1<len(route) and route[j+1][2]!=z):
                    self.dot(cx,cy,s*.28,WHITE);self.dot(cx,cy,s*.155,NIGHT)

def heat(example,kind="clean",N=450):
    n,a,b=example
    w,h,d=n
    def intensity(word):
        grid=np.array([c=="#" for c in word],float).reshape(d,h,w).sum(0)
        if kind=="negative":grid=1-grid
        k=np.arange(N)/N-.5
        X=np.exp(2j*np.pi*np.outer(np.arange(w),k))
        Y=np.exp(2j*np.pi*np.outer(k,np.arange(h)))
        wave=Y@grid@X
        if kind=="pin":wave+=np.exp(-2j*np.pi*k)
        return np.abs(wave)**2
    A,B=intensity(a),intensity(b)
    if kind=="clean":
        require(np.max(abs(A-B))<1.e-8,"diffraction mismatch")
        z=np.log1p(2*A)/np.log1p(2*A.max())
    else:
        # The same nonlinear scale is used for both difference maps.
        z=np.log1p(abs(A-B))/np.log1p(256)
    colors=np.array([[6,13,24],[12,36,64],[26,85,106],[28,162,160],[127,222,188],[255,197,104],[255,255,232]])
    return Image.fromarray(np.dstack([np.interp(z,np.linspace(0,1,len(colors)),colors[:,i])
                                     for i in range(3)]).astype(np.uint8))

def finite():
    p=Plate("finite",154)
    p.rect(0,0,W,154,"#EFF4F4",5)
    for j,title in enumerate(("A   /   Two wires","B   /   No crossing")):
        x=18+j*131
        p.label(x,17,title,9.5,"Bold",(WARM,COOL)[j])
        p.board(EXAMPLES["plane"],j,x+13,26,12,routing=not j)
    p.line(264,11,264,142,LINE)
    p.label(284,18,"ROW INTEGERS",8.6,"Mono",SUB)
    for i,(h,v) in enumerate([("A",["63   12   63   12   21","34   17   34   17"]),
                              ("B",["51    0   51    0   29","46   29   46   21"])]):
        y=39+i*41;p.label(284,y,h,10,"Bold",(WARM,COOL)[i])
        for j,q in enumerate(v):p.label(304,y+13*j,q,10.1,"Mono")
    p.line(284,106,482,106,LINE)
    p.label(284,120,"Leftmost cell = low bit",9,"Bold",SUB)
    p.label(284,135,"Read each list from the top row down.",9,"UI",SUB)
    p.finish()

def detector():
    p=Plate("detector",108)
    read=json.loads((ROOT/"results/measurements.json").read_text())["detectors"]["plane"]
    def x(v):return 51+(int(v)-36)*15.3
    p.rect(0,0,W,108,"#F2F6F6",4)
    p.line(x(49),15,x(49),94,SUB,.85,True)
    for j,tag in enumerate(("A","B")):
        y=(32,77)[j];k=(WARM,COOL)[j]
        p.label(12,y+3,tag,11,"Bold",k)
        p.line(36,y,490,y,LINE,1)
        for v,c in read[tag]["one"].items():
            p.dot(x(v),y,3.6,k)
            p.label(x(v),y+(-10 if not j else 18),v,9.5,"Mono",k,"center")
            p.label(x(v),y+(15 if not j else -8),"×"+str(c),7.3,"Mono",SUB,"center")
    p.rect(x(49)-31,17,62,19,"#F2F6F6")
    p.label(x(49),29,"49   clean",9,"Bold",INK,"center")
    p.finish()

def gapfig():
    p=Plate("three-gaps",127)
    for j in (0,1):
        x=6+254*j;tag=("A    3 intact rows","B    3 empty columns")[j]
        p.label(x,13,tag,10.4,"Bold",(WARM,COOL)[j])
        p.board(EXAMPLES["repeater"],j,x,24,8.88)
        if j:
            for k in (5,12,19):
                t=x+(k+.5)*8.88
                p.line(t,24,t,108,INK,.85,True)
                p.label(t,120,""+str(k),8.6,"Mono",SUB,"center")
        else:p.label(x,120,"26 columns, 9 rows, 135 occupied cells",8.9,"UI",SUB)
    p.finish()

def symbols():
    p=Plate("symbols",79)
    p.label(0,10,"Column type",9,"Bold",SUB)
    p.label(0,37,"B",12,"Bold",TEAL)
    p.label(0,67,"Count",9,"Bold",SUB)
    for j in range(8):
        x=84+j*55
        p.label(x,10,j,9,"Mono",INK,"center")
        for i in range(3):
            p.rect(x-6,15+12*i,12,11,TEAL if j>>i&1 else SOFT,.7)
        p.label(x,67,("g","n₁","k","n₃","n₄","g","n₆","k")[j],10.2,"UI",TEAL if j in [0,2,5,7] else INK,"center")
    p.finish()

def layers():
    p=Plate("layers",119)
    for i in (0,1):
        for z in (0,1):
            x=6+z*119+258*i
            p.label(x,13,("A" if not i else "B")+"    z = "+str(z),9.7,"Bold",(WARM,COOL)[i])
            p.board(EXAMPLES["forced"],i,x,23,14.2,z,routing=not i)
    p.line(249,6,249,101)
    p.label(6,111,"White rings mark the same (x, y) at a layer change.",9,"UI",SUB)
    p.finish()

def tiles():
    p=Plate("tiles",134)
    p.rect(0,0,W,134,"#F0F5F4",4)
    p.board(EXAMPLES["plane"],1,16,12,12,rails=False)
    p.board(EXAMPLES["plane"],1,120,12,12,tiles=True,rails=False)
    p.label(104,70,"›",19,"Bold",TEAL,"center")
    p.line(210,10,210,124)
    for j in range(2):
        x=229+j*92
        p.label(x,21,["Face neighbors","Diagonal neighbors"][j],9,"Bold",INK)
        n=(2,2,1)
        m="##.." if not j else "#..#"
        p.board((n,m,m),1,x,36,31,rails=False,tiles=True)
    p.label(229,118,"Arm ends meet.",9,"UI",SUB)
    p.label(321,118,"A gap remains.",9,"UI",SUB)
    p.label(460,21,"3D tile",9,"Bold",INK,"center")
    for i,z in enumerate([0,1,2]):
        for v in range(3):
            for u in range(3):
                active=(u==1)+(v==1)+(z==1)>=2
                p.rect(448+u*8,30+i*31+v*8,7.5,7.5,TEAL if active else "#DCE6E8",.4)
    p.finish()

def comparefig():
    p=Plate("reference",152)
    for i,(label,k) in enumerate([("Clean intensity","clean"),("Reference difference","pin"),("Complement difference","negative")]):
        x=3+170*i;p.put(x,0,138,127,heat(EXAMPLES["plane"],k,380))
        p.label(x,143,label,9.6,"Bold",INK)
    p.finish()

def enclosure():
    p=Plate("enclosure",145)
    data=list(csv.DictReader((ROOT/"results/enclosures.csv").open()))
    data=[i for i in data if i["design"]=="repeater" and i["epsilon_den"]=="1000000"]
    p.label(3,13,"Certified interval for the 26 × 9 pair",10.5,"Bold",INK)
    p.label(498,13,"Material contrast 1,000,000×",9.2,"UI",SUB,"right")
    def x(r):return 72+409*(r-46000)/15400
    for value in [46000,50000,54000,58000,61000]:
        p.line(x(value),24,x(value),122,"#D3E0E4",.65)
        p.label(x(value),138,f"{value:,}",8.6,"Mono",SUB,"center")
    for i,m in enumerate(data):
        a,b=x(float(m["lower"])),x(float(m["upper"]))
        y=31+i*16.5
        p.label(2,y+3,"m = "+m["mesh"],8.8,"Mono",SUB)
        p.line(a,y,b,y,TEAL,2.25)
        p.line(a,y-4,a,y+4,TEAL,1.4);p.line(b,y-4,b,y+4,TEAL,1.4)
        if i==5:p.label(b+11,y+3,"52,657.716 to 52,771.199",9,"Bold",TEAL)
    p.finish()

def return_figure():
    dim,a,b=EXAMPLES["plane"]
    edits=((2,3,27,32),(20,21,45,50))
    def changed(s,where):
        return "".join("#" if (v=="#")!=(i in where) else "." for i,v in enumerate(s))
    pair=dim,changed(a,edits[0]),changed(b,edits[1])
    p=Plate("return",143)
    p.rect(0,0,W,143,NIGHT,5)
    for j,x in enumerate((48,382)):
        p.board(pair,j,x,12,12,dark=True)
        for idx in edits[j]:
            px=x+12*(idx%6)+6;py=12+12*(idx//6)+6
            p.dot(px,py,4.45,WHITE)
            p.dot(px,py,3.35,NIGHT)
        p.label(x+36,133,("A  /  Still on","B  /  Still off")[j],9.2,"Bold",(HONEY,MINT)[j],"center")
    p.put(197,9,108,108,heat(pair))
    p.label(251,133,"Shared intensity",9.3,"Bold",WHITE,"center")
    p.finish()

def margin_diagram():
    p=Plate("margin",112)
    p.rect(0,0,W,112,SOFT,6)
    for j in range(3):
        x=(42,251,460)[j]
        p.label(x,19,("Edited A","Equal distance","Edited B")[j],9.5,"Bold",(WARM,INK,TEAL)[j],"center")
        p.label(x,98,("0","√2","√8")[j],10,"Bold",INK,"center")
    p.line(42,57,460,57,MUT,.8)
    for j in range(2):
        x=(42,251)[j];c=(WARM,TEAL)[j]
        p.line(x,57,x+209,57,c,2.4)
        p.label(x+104,48,("Decide A","Decide B")[j],9.2,"Bold",c,"center")
        p.dot((42,460)[j],57,5,c)
    p.line(251,24,251,82,MUT,.9,True)
    p.dot(251,57,5,INK);p.dot(251,57,2.8,WHITE)
    p.finish()

def code_diagram():
    p=Plate("coding",119)
    p.rect(0,0,W,119,SOFT,5)
    for idx,(name,color) in enumerate((("A",WARM),("B",COOL))):
        x=14+idx*250
        p.label(x,16,name+"   /   "+("Extra blocks below","Extra blocks above")[idx],9.4,"Bold",color)
        for k in range(3):
            y=23+k*29
            for j in range(8):
                p.rect(x+j*27.7,y,26.4,27,"#DFE8EC",1)
                if k!=1:
                    p.rect(x+j*27.7,y+9.3,26.4,8.4,color,.65)
                    if (7-j if idx else j) in (1,2,5):
                        p.rect(x+j*27.7,y+(.4 if idx else 18.3),26.4,8.3,color,.65)
        p.line(x-1.8,22,x-1.8,108,INK,1)
        p.line(x+222,22,x+222,108,INK,1)
    p.finish()

def few():
    p=Plate("few",126)
    p.rect(0,0,W,126,SOFT,5)
    p.board(EXAMPLES["plane"],0,20,9,12,rails=False)
    for k,mark in [(15,"X"),(16,"Y"),(21,"Z")]:
        i=k-1
        require(EXAMPLES["plane"][1][i]=="#","marked site")
        x,y=20+12*(i%6),9+12*(i//6)
        p.rect(x+.4,y+.4,11.2,11.2,NIGHT,1)
        p.label(x+6,y+9,mark,8.4,"Bold",WHITE,"center")
    p.label(114,20,"A   /   Remove just one square",10.5,"Bold",INK)
    raw=json.loads((ROOT/"results/coupon/positions.json").read_text(encoding="utf-8"))
    fields=[(270,"Horizontal"),(342,"Vertical"),(414,"Diagonal +"),(486,"Diagonal −")]
    for x,caption in fields:p.label(x,43,caption,8.85,"Bold",SUB,"right")
    p.label(114,43,"Outcome",8.85,"Bold",SUB)
    for j,(k,mark) in enumerate([(15,"X"),(16,"Y"),(21,"Z")]):
        y=65+22*j
        p.line(114,y-14,486,y-14,LINE,.6)
        p.label(114,y,f"{mark}     {k}   /   ({(k-1)%6}, {(k-1)//6})",9.1,"Bold",INK)
        for m,((x,_),(a,b)) in enumerate(zip(fields,raw["quadratic_powers"][k])):
            z=a+b*math.sqrt(3)
            color=TEAL if (m==0 and k in (15,21)) or (m==1 and k in (15,16)) else INK
            p.label(x,y,f"{z:.4f}",10.1,"Mono",color,"right")
    p.finish()


def copy_phase():
    p=Plate("copy_phase",134)
    p.rect(0,0,W,134,SOFT,5)
    cols=[COPPER,TEAL,"#5747A2"]
    x0,y0,s=15,11,3.35
    p.rect(x0-5,y0-4,30*s+10,33*s+8,WHITE,3)
    for j in range(3):
        for i in range(3):
            x,y=x0+12*i*s,y0+12*j*s
            p.board(EXAMPLES["plane"],0,x,y,s,rails=False)
            if not j:
                ox,oy=x+2.5*s,y+2.5*s
                p.dot(ox,oy,5.65,WHITE);p.dot(ox,oy,4.5,cols[i]);p.dot(ox,oy,1.6,WHITE)
    p.label(144,22,"One step across the array",10.3,"Bold",INK)
    p.label(144,42,"A shift of 12 cells adds",9.55,"UI",SUB)
    p.label(144,56,"one turn at 1/12 and",9.55,"UI",SUB)
    p.label(144,70,"1.2 turns at 1/10.",9.55,"UI",SUB)
    for j in range(3):
        p.dot(149+49*j,101,3.8,cols[j])
        p.label(157+49*j,104,f"i = {j}",8.7,"Mono",INK)
    p.line(295,13,295,121,LINE)
    for j,den in enumerate((12,10)):
        x,y=350+97*j,61
        p.dot(x,y,30.8,LINE);p.dot(x,y,30,WHITE)
        p.line(x-25,y,x+25,y,LINE,.45);p.line(x,y-25,x,y+25,LINE,.45)
        p.label(x,18,"1/"+str(den),10,"Bold",INK,"center")
        for k in reversed(range(3)):
            a=math.tau*(12*k/den)
            end=x+30*math.cos(a),y-30*math.sin(a)
            p.line(x,y,*end,cols[k],1.1)
            p.dot(*end,(2.1+2.2*k) if not j else 3.7,cols[k])
        p.dot(x,y,1.9,INK)
        p.label(x,114,("All coincide","72° apart")[j],9.65,"Bold",TEAL,"center")
    p.finish()


def relief():
    p=Plate("relief",136)
    p.rect(0,0,W,136,SOFT,5)
    p.label(13,19,"Periodic relief   /   cross-section",9.8,"Bold",INK)
    p.label(13,39,"Air",9.2,"UI",SUB)
    p.rect(14,74,173,25,"#C7D9DC")
    # First occupied row, motif A, with a three-cell rim at each end.
    step=173/12
    p.rect(14+3*step,74-.8*step,6*step,.8*step,WARM)
    p.label(14+6*step,55,"80 nm",9.1,"Bold",WARM,"center")
    p.label(100.5,90,"Substrate   n = 1.46",9.15,"UI",INK,"center")
    p.line(14,112,187,112,INK,.65)
    for x in (14,187):p.line(x,108,x,116,INK,.9)
    p.rect(68,105,65,15,SOFT)
    p.label(100.5,116,"1,200 nm",9.25,"Mono",INK,"center")
    p.line(202,12,202,124,LINE)
    p.label(218,19,"Clean reflected power ratio   /   B divided by A",9.85,"Bold",INK)
    data=list(csv.DictReader((ROOT/"results/coupon/sweep.csv").open(encoding="ascii")))[:16]
    atx=lambda n:257+224*(n-1)/.6
    aty=lambda z:96-82*(z-1)
    for z in (1.,1.25,1.5,1.75):
        p.line(257,aty(z),481,aty(z),LINE,.55)
        p.label(247,aty(z)+3,f"{z:.2f}",8.7,"Mono",SUB,"right")
    prev=None
    for a,b in zip(data[::2],data[1::2]):
        n=float(a["ridge_n"]);z=float(b["R2"])/float(a["R2"])
        require(a["label"]=="0" and b["label"]=="109" and int(a["h"])==9,"sweep")
        xy=atx(n),aty(z)
        if prev:p.line(*prev,*xy,TEAL,1.5)
        p.dot(*xy,2.55,TEAL);prev=xy
    for n in (1.,1.2,1.4,1.6):p.label(atx(n),110,f"{n:.1f}",8.8,"Mono",SUB,"center")
    p.label(369,127,"Ridge refractive index",9.1,"UI",SUB,"center")
    p.finish()


def figures():
    for f in (finite,detector,gapfig,symbols,layers,tiles,comparefig,enclosure,return_figure,margin_diagram,code_diagram,few,copy_phase,relief):f()

if __name__=="__main__":
    T.mkdir(parents=True,exist_ok=True);register();figures()
