// Monte Carlo check of Q=(1/2)int|w| for the two-square opening. w(y)=c*int_F u.N(y-x)dA, N(z)=z(1/|z|^3-1/l^3), c=4/(3 pi l)
#include <bits/stdc++.h>
using namespace std; typedef double D; const D pi=M_PI;
int main(int c_,char**v){D h=atof(v[1]);D R=1.588,l=R/h,tau=acos(1/3.);
 // patch quadrature
 vector<array<D,7>> P; D A=0,V=0;int nx=70,np=70;
 for(int i=0;i<nx;i++){D x=-1+(i+.5)*2/nx,ax=fabs(x);D om=acos((2-ax)/sqrt(3*(R*R-x*x)));D ps=pi-tau-om;
  for(int j=0;j<np;j++){D f=-ps+(j+.5)*2*ps/np;D s=sqrt(R*R-x*x);D w=R*(2./nx)*(2*ps/np);P.push_back({s*cos(f),s*sin(f),x,w,0,0,0});A+=w;V+=w*s*cos(f)/R;}}
 // integrate |w| over y: radial log-stratified, random directions
 mt19937_64 g(1);uniform_real_distribution<D>U(0,1);D tot=0;D c=4/(3*pi*l);
 int nr=160;int nd=5000;vector<D> ed;for(int i=0;i<=20;i++)ed.push_back(R*2.*i/20);D a=log(2*R),b=log(l+R);for(int i=1;i<=nr;i++)ed.push_back(exp(a+(b-a)*i/nr));
 D var=0;
 for(size_t i=0;i+1<ed.size();i++){D v3=4*pi/3*(pow(ed[i+1],3)-pow(ed[i],3));D s=0,s2=0;
  for(int d=0;d<nd;d++){D rr=cbrt(pow(ed[i],3)+U(g)*(pow(ed[i+1],3)-pow(ed[i],3)));D z=1-2*(d+U(g))/nd,ph=2*pi*fmod(d*0.6180339887498949+U(g)*.01,1.);D q=sqrt(1-z*z);D y[3]={rr*z,rr*q*cos(ph),rr*q*sin(ph)};
   D w=0;for(auto&p:P){D e0=y[0]-p[0],e1=y[1]-p[1],e2=y[2]-p[2];D n2=e0*e0+e1*e1+e2*e2;if(n2>=l*l)continue;D n=sqrt(n2+1e-4);w+=p[3]*(p[0]*e0+p[1]*e1+p[2]*e2)/R*(1/(n*n*n)-1/(l*l*l));}
   w=fabs(w*c);s+=w;s2+=w*w;}
  s/=nd;s2/=nd;tot+=v3*s;var+=v3*v3*(s2-s*s)/nd;}
 D Q=tot/2;printf("h %.5f A %.6f V %.6f Q %.5f +- %.5f  (Q-V)/h %.3f  chordlimit %.5f\n",h,A,V,Q,sqrt(var)/2,(Q-V)/h,A-A*A/(4*pi*R*R));}
