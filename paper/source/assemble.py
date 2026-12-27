from pathlib import Path as P
import re,sys
root=P(__file__).parent
main='front common profiles hand transfer external local squares finite current reach declarations'
sup='poleproof handproof cutoffs links coverage extraCA currentproof replay'
def join(names):return '\n'.join((root/(k+'.tex')).read_text(encoding='utf8') for k in names.split())
a,b,e=map(join,[main,sup,'end'])
def save(name,s):
 p=root/(name+'.tex')
 if '--write' in sys.argv:p.write_bytes(s.encode())
 assert p.read_bytes()==s.encode()
save('referee',a+'\n'+b+'\n'+e)
if '--full' in sys.argv:sys.exit()
aux=(root/'referee.aux').read_text(encoding='utf8') if (root/'referee.aux').exists() else (root/'numbers.txt').read_text(encoding='utf8')
refs=dict(re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}',aux))
def standalone(t):
 labels=set(re.findall(r'\\label\{([^}]+)\}',t))
 def sub(m):
  if m[2] in labels:return m[0]
  x=refs[m[2]]
  return '('+x+')' if m[1]=='eqref' else x
 return re.sub(r'\\(eqref|ref)\{([^}]+)\}',sub,t)
save('contact_deficits',standalone(a+'\n'+e))
save('supplement',standalone(a.split(r'\title[')[0].replace('pdftitle={','pdftitle={Proof supplement. ')+r'''
\title[Proof supplement]{Proof supplement\hb Contact deficits in finite sphere packings\hb in three dimensions}
\author*[1]{\fnm{Joshua} \sur{Smandych}}\email{joshua.smandych@etud.polymtl.ca}
\affil*[1]{\orgname{Polytechnique Montr\'eal}, \orgaddress{\city{Montr\'eal}, \state{Qu\'ebec}, \country{Canada}}}
\maketitle
\noindent Online Resource 1 for the article \emph{Contact deficits in finite sphere packings in three dimensions}, prepared for \emph{Discrete \& Computational Geometry}. This supplement is part of the proof.
\par\medskip\noindent Unlettered references point to the accompanying article. The section letters and table numbers here agree with the combined version.
\par\medskip\noindent\textbf{Analytical proof.} A proves the strict pole estimate. B proves the estimates of Section 3 of the article. C derives five further constant entries of the first profile. These arguments require no interval program.
\par\medskip\noindent\textbf{Assisted proof.} D classifies the local cases and proves the net tables. E gives the shell integrals, the vector-area estimate, the rows of the finite panels and the panel data. F describes the programs.
'''+b.removeprefix('\\clearpage')+'\n'+r'\end{document}'))

