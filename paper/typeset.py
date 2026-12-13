"""Typeset the mathematics as transparent bodies for the ReportLab pages."""
import subprocess
from pathlib import Path
import re,sys
from art import ROOT,T
from pypdf import PdfReader


def typeset():
    T.mkdir(parents=True,exist_ok=True)
    paper=ROOT/"paper"
    chunks=[p.read_text("utf-8") for p in sorted(paper.glob("[0-9][0-9]-*.tex"))]
    content="\n".join(chunks)
    titles=re.findall(r"\\topic\{([^}]+)\}",content)
    text=(paper/"style.tex").read_text("utf-8")+"\n"+content+"\n"+r"\end{document}"
    text=text.replace(r"\newpage",r"\par\typeout{TWINS page=\thepage, used=\the\pagetotal, free=\the\dimexpr\pagegoal-\pagetotal\relax}\newpage")
    (T/"body.tex").write_text(text,"utf-8")
    result=subprocess.run(["tectonic","--keep-logs","body.tex"],cwd=T,capture_output=True,text=True,
                          errors="replace")
    (T/"compile.txt").write_text(result.stdout+"\n"+result.stderr,"utf-8")
    if result.returncode:
        print(result.stderr[-1000:])
        raise RuntimeError("mathematics failed to typeset")
    log=(T/"body.log").read_text("utf-8",errors="ignore")
    for line in log.splitlines():
        if re.search("TWINS page=|Overfull|Missing character|undefined references|Warning: Font shape",line):
            print(line)
    count=len(PdfReader(T/"body.pdf").pages)
    print(count,"pages for",len(titles),"headings")
    return titles,count,log


if __name__=="__main__":typeset()
