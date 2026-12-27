#include "caps.h"
#include "data.h"
static_assert(sizeof(double)==8 && sizeof(unsigned long long)==8);
struct Cell{
    V c;
    double rad; // chord upper bound
    int face,level;
    double x,y,t;
};
static V ray(int f,double x,double y){
    double z=f%2?-1:1;
    return unit(f<2?V{z,x,y}:f<4?V{y,z,x}:V{x,y,z});
}
static Cell make(int f,int l,double x,double y,double t){
    V c=ray(f,x,y);
    double m=1;
    for(int i=-1;i<=1;i+=2)for(int j=-1;j<=1;j+=2)
        m=mn(m,dot(c,ray(f,x+i*t,y+j*t)).l);
    require(m>0);
    return {c,root(2*(I(1)-m)).h,f,l,x,y,t};
}
struct Obj{
    Cell c;
    int idx;
    double lo,hi; // exact dyadics in 1/10000 units
};
static Cell roots[96];
static int nf,J,K,idx,part,parts;
static double target;
static Obj st[16];
static Cap caps[16];
static bool usable[16];
static V pole;
static Block cache[16][16];
static long long nodes,leaves,limit;
static double worst;
static int path[256],skip[256],ns;
static const int bands[]={10000,10515,10900,11300,11900,12600};
static void init(int row){
    idx=row;
    auto &t=cases[row];
    nf=t.n;J=t.j;K=t.k;
    target=(I(123000*(12-J)-t.s)/100000).l;
    require(nf>0 && J>=nf && J+K<=16);
    for(int i=0;i<nf;i++){
        auto p=stars[t.cls][i];
        V v=unit({p[0],p[1],p[2]});
        st[i]={{v,0,-1,0,0,0,0},-1,10000,10000};
        if(!i)pole=v*I(-1);
        caps[i].init(v,(I(250)/397).h,pole);
        for(int j=0;j<i;j++){
            cache[i][j]=block(caps[i],caps[j]);
            cache[j][i]=block(caps[j],caps[i]);
        }
    }
    for(int a=0;a<96;a++)
        roots[a]=make(a/16,0,(a/4%4)*.5-.75,(a%4)*.5-.75,.25);
}
// Separation via minimum possible dot, using the chord triangle inequality.
// Outward dyadic operations also for the reverse, possible-incidence test.
static I span(const Cell& a,const Cell& b){
    I d=dot(a.c,b.c);
    I len=root(2*(1-d));
    double h=up(a.rad+b.rad);
    I x= len+I(-h,h);
    x.l=mx(0,x.l);
    return 1-x*x*.5;
}
static bool compat(Obj &o,int i,int n){
    for(int j=0;j<n;j++)if(i!=j){
        Obj &p=st[j];
        I d=span(o.c,p.c);
        if(i<J && j<J){
            if(d.l>.5)return false;
        }else if(i<J || j<J){
            if(d.l>(I(i<J?p.hi:o.hi)/20000).h)return false;
        }else{
            bool ok=false;
            for(int a=0;a<2;a++)for(int b=0;b<2;b++){
                I x=a?o.lo:o.hi,y=b?p.lo:p.hi;
                if((x*x+y*y-2*x*y*d.l).h>=100000000)ok=true;
            }
            if(!ok)return false;
        }
    }
    return true;
}
static void place(int i,int n){
    Obj &o=st[i];
    usable[i]=false;
    // cos(alpha-rho), rho chosen with chord c.rad
    I h=I(250)*o.hi/3970000;
    I cr=1-sq(o.c.rad)*.5;
    if(cr.l<=h.h)return;
    double b=(h*cr+root(1-h*h)*root(1-cr*cr)).h;
    if(b>=.999)return;
    caps[i].init(o.c.c,b,pole);
    usable[i]=true;
    for(int j=0;j<n;j++)if(j!=i && (j<nf||usable[j])){
        cache[i][j]=block(caps[i],caps[j]);
        cache[j][i]=block(caps[j],caps[i]);
    }
}
static I objective(int n){
    int N=nf;
    int fee=1285*(J+K-(n>J?n:J));
    for(int i=nf;i<n;i++){
        Obj &o=st[i];
        if(i>=J){
            int g=0;
            for(int j=0;j<J;j++){
                I d=span(o.c,st[j].c)*20000;
                if(d.h>=o.lo && d.l<=o.hi)g++;
            }
            int top=o.lo>=10515?4:5;
            if(g>top)g=top;
            int m=0;
            for(int a=0;a<NF;a++)if(fees[a][0]>=o.lo &&
                (!a||fees[a-1][0]<=o.hi) && fees[a][1]>m)m=fees[a][1];
            fee+=g*m;
        }
    }
    // Same omission rule as before: a cap is dropped if too small or nearly coincident with a retained one.
    int id[16];
    for(int i=0;i<nf;i++)id[i]=i;
    for(int i=nf;i<n;i++){
        if(!usable[i])continue;
        bool omit=false;
        for(int j=0;j<N;j++)if(dot(caps[id[j]].c,caps[i].c).h>.999)omit=true;
        if(!omit)id[N++]=i;
    }
    I y=area(caps,N,cache,id);
    I t=2*pi;
    I x(mn(t.l,mx(0,y.l)),mn(t.h,y.h));
    // monotone envelope, evaluate endpoints separately
    I u=x.h,v=x.l;
    I cost=(I(double(LAM))*fee)/2000000000;
    I R2=I(157609)/62500;
    return I((R2*v*(1-v/(4*pi))).l,(R2*u*(1-u/(4*pi))).h)+cost;
}
static void frontier(const char *status,int depth,int n){
    printf("%s %d %d %d %lld %lld %.17g ",status,idx,part,parts,nodes,leaves,worst);
    for(int i=0;i<depth;i++)printf("%d,",path[i]);
    printf("\n");
    if(status[0]=='U'){
        for(int i=nf;i<n;i++){
            auto &o=st[i];
            printf("cell %d %d %.17g %.17g %.17g %.17g %.17g\n",
                i,o.c.face,o.c.x,o.c.y,o.c.t,o.lo,o.hi);
        }
    }
}
static void visit(int n,int depth,unsigned hash,bool assigned,bool replay){
    require(depth<250 && (!replay||depth<=ns));
    if(depth==ns)replay=false;
    if(!replay && nodes>=limit){frontier("MORE",depth,n);exit(2);}
    if(!replay)nodes++;
    I v=objective(n);
    if(v.h<=target){
        require(!replay);
        worst=mx(worst,v.h);
        leaves++;
        return;
    }
    // Fixed only: allow for rounding each fixed cap height upward.
    double lower=dn(v.l-0x1p-36);
    if(n==nf && J+K==nf && lower>up(target+0x1p-40)){
        printf("FALSE %d %.17g %.17g %.17g\n",idx,target,lower,v.h);exit(1);
    }
    double r=0;
    int i=-1;
    for(int j=nf;j<n;j++){
        double w=mx(st[j].c.rad,(st[j].hi-st[j].lo)/10000);
        if(w>r){r=w;i=j;}
    }
    bool add=n<J+K && r<.155;
    if(add)i=n;
    require(i>=nf);
    Obj old=st[i];
    Cap oldcap; bool oldu=false; Block row[16],col[16];
    if(!add){oldcap=caps[i];oldu=usable[i];for(int j=0;j<n;j++){row[j]=cache[i][j];col[j]=cache[j][i];}}
    bool radial=!add && old.hi-old.lo>old.c.rad*10000;
    if(!add && !radial && old.c.level>=14){
        frontier("UNRESOLVED",depth,n);exit(3);
    }
    bool extra=i>=J;
    int nb=extra?5:1;
    int first=(add && i>nf && i!=J)?st[i-1].idx:0;
    int last=add?96*nb:radial?2:4;
    if(replay){
        require(first<=skip[depth] && skip[depth]<last);
        first=skip[depth];
    }
    for(int a=first;a<last;a++){
        unsigned h=(hash^unsigned(a+1))*16777619u;
        bool split=!assigned && add && i==nf+(J+K-nf>=3?2:1);
        if(split && int(h%parts)!=part){require(!replay);continue;}
        Obj q=old;
        if(add){
            q.c=roots[a/nb];q.idx=a;
            q.lo=extra?bands[a%nb]:10000;
            q.hi=extra?bands[a%nb+1]:10000;
        }else if(radial){
            (a?q.lo:q.hi)=(old.lo+old.hi)/2;
        }else{
            Cell &c=old.c;
            double t=c.t/2;
            q.c=make(c.face,c.level+1,c.x+((a&1)?t:-t),c.y+((a&2)?t:-t),t);
        }
        if(!compat(q,i,n)){require(!replay);continue;}
        path[depth]=a;
        st[i]=q;
        place(i,n+add);
        visit(n+add,depth+1,h,assigned||split,replay);
        replay=false;
        st[i]=old;
    }
    if(!add){caps[i]=oldcap;usable[i]=oldu;for(int j=0;j<n;j++){cache[i][j]=row[j];cache[j][i]=col[j];}}
    require(!replay);
}
static int number(const char *s){
    int n=0; require(*s!=0);
    for(;*s;s++){
        require(*s>='0' && *s<='9' && n<100000000);
        n=n*10+(*s-'0');
    }
    return n;
}
static void selftest(){
    Cap C[4];
    V z{0,0,1};
    C[0].init(z,.625,z*(-1));
    C[1].init(z*(-1),.625,z*(-1));
    C[2].init(unit({1,0,0}),.625,z*(-1));
    auto check=[&](int n,I v){
        int id[4]={0,1,2,3};
        for(int p=0;p<n;p++)for(int q=0;q<n;q++)if(p!=q)cache[p][q]=block(C[p],C[q]);
        I y=area(C,n,cache,id);
        require(y.l<=v.h && y.h>=v.l && y.h-y.l<.0001);
        printf("area %d %.15g %.15g\n",n,y.l,y.h);
    };
    check(1,3.25*pi);check(2,2.5*pi);
    // Two caps tangent, then containment, and a meridian through the gauge pole.
    C[1].init({2*.625*root(1-I(.625)*.625),0,2*.625*.625-1},.625,z*(-1));
    check(2,2.5*pi);
    C[1].init(z,.75,z*(-1));
    check(2,3.25*pi);
    C[1].init({root(1-I(.625)*.625),0,.625},.625,z*(-1));
    int id[2]={0,1};cache[0][1]=block(C[0],C[1]);cache[1][0]=block(C[1],C[0]);
    I y=area(C,2,cache,id);
    require(y.l>7.8 && y.h<10.3 && y.h-y.l<.0001);
    printf("PASS controls\n");
}
int main(int argc,char **argv){
    if(argc==1){selftest();return 0;}
    require(argc>=5 && argc<=255);
    int row=number(argv[1]);
    require(row<NC);
    init(row);
    limit=number(argv[2]); part=number(argv[3]);parts=number(argv[4]);
    require(limit>0 && part<parts && (parts==1 || J+K>=nf+2));
    ns=argc-5;
    for(int i=0;i<ns;i++)skip[i]=number(argv[i+5]);
    visit(nf,0,2166136261u,parts==1,ns>0);
    frontier("DONE",0,0);
}
