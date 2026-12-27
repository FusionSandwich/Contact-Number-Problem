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
\par\medskip\noindent Unlettered references point to the article. The section letters and table numbers agree with the combined version.
\par\bigskip\noindent\textbf{Guide to the proofs}\par\medskip
\noindent The first three supplements give the analytical proof. The last three give the computer-assisted arguments. The page numbers below refer to this supplement.
\par\medskip
\noindent\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}lr@{}}
\toprule
 & Topic & Page\\\midrule
\ref{app:pole} & Why twelve contacts cover every direction at $r=16/9$ & \pageref{app:pole}\\
\ref{ana:extra} & Estimates for the analytical proof & \pageref{ana:extra}\\
\ref{hand:winding} & The winding argument for six contacts & \pageref{hand:winding}\\
\ref{hand:trials} & Endpoint tests and integer extensions & \pageref{hand:trials}\\
\ref{hand:cutoffs} & Five improvements to the first profile & \pageref{hand:cutoffs}\\
\ref{app:links} & Bounds on payments & \pageref{app:links}\\
\ref{link:example} & A worked example with nine contacts & \pageref{link:example}\\
\ref{link:coverageproof} & Why the tables cover every deficient site & \pageref{link:coverageproof}\\
\ref{ca:details} & Estimates for the assisted proofs & \pageref{ca:details}\\
\ref{ca:programs} & Parameters for the finite comparisons & \pageref{ca:programs}\\
\ref{ca:current} & Rectangle contacts and the flow & \pageref{ca:current}\\
\ref{sec:replay} & Reproducing the computations & \pageref{sec:replay}\\
\bottomrule
\end{tabular*}
\clearpage
'''+b.removeprefix('\\clearpage')+'\n'+r'\end{document}'))

