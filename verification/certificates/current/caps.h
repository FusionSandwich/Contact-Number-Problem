// Binary64 enclosure kernel. Compile without fast math, contraction or excess precision.
#if defined(__FAST_MATH__) || __DBL_MANT_DIG__ != 53 || __FLT_EVAL_METHOD__ > 0
#error Require strict binary64
#endif
extern "C" int printf(const char*,...);
extern "C" void exit(int);
static void require(bool b){if(!b){ printf("NUMERIC OR INPUT ERROR\n"); exit(4); }}
static inline double mn(double a,double b){return a<b?a:b;}
static inline double mx(double a,double b){return a>b?a:b;}
static inline double ab(double a){return __builtin_fabs(a);}
static inline double rt(double a){return __builtin_sqrt(a);}
// One representable step outward, including at zero.
static inline double up(double x){
    require(__builtin_isfinite(x));
    unsigned long long u;
    if(x==0) return 0x1p-1022;
    __builtin_memcpy(&u,&x,8);
    u+=x<0?-1:1;
    __builtin_memcpy(&x,&u,8);
    return x;
}
static inline double dn(double x){return -up(-x);}
struct I{
    double l,h;
    I():l(0),h(0){}
    I(double x):l(x),h(x){}
    I(double a,double b):l(a),h(b){}
};
static inline I operator-(I a){return {-a.h,-a.l};}
static inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
static inline I operator-(I a,I b){return a+(-b);}
static inline I operator*(I a,I b){
    double x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,t=a.h*b.h;
    return {dn(mn(mn(x,y),mn(z,t))),up(mx(mx(x,y),mx(z,t)))};
}
static inline I operator/(I a,I b){
    require(b.l>0);
    return a*I(dn(1/b.h),up(1/b.l));
}
static inline I root(I a){
    require(a.h>=0);
    return {a.l<=0?0:dn(rt(a.l)),up(rt(a.h))};
}
static inline I around(double x,double e){return {dn(x-e),up(x+e)};}
static constexpr double pl=0x1.921fb54442d18p+1;
static const I pi(pl,0x1.921fb54442d19p+1);
static inline I sq(I x){return x*x;}
static inline double mag(I a){return mx(ab(a.l),ab(a.h));}
// atan on [0,1], half-angle reduction. Taylor remainder plus roundoff,
// see PROOF.md. Scalar polynomials NEVER used without enclosure.
static I small(double x){
    require(x>=0 && x<=1);
    double t=x/(1+rt(1+x*x)),v=-t*t,p=1./31;
    for(int k=29;k>=1;k-=2) p=1./k+v*p;
    return around(2*t*p,0x1p-38);
}
static I atPos(double y,double x){
    require(y>=0 && x>=0 && (x>0||y>0));
    return y<=x?small(y/x):pi*0.5-small(x/y);
}
// atan2(y,x) for nonnegative y. Monotonic slices, split sign of x.
static I angle(I y,I x){
    require(y.h>=0);
    y.l=mx(y.l,0);
    if(x.h<0)return pi-angle(y,-x);
    if(x.l<=0 && y.l==0)return {0,pi.h};
    if(x.l<0)return {atPos(y.l,x.h).l,(pi-atPos(y.l,-x.l)).h};
    return {atPos(y.l,x.h).l,atPos(y.h,x.l).h};
}
// A lift, continuous across the negative real axis.
static I bearing(I y,I x){
    if(x.l>0 && y.l<0 && y.h>0)return {-atPos(-y.l,x.l).h,atPos(y.h,x.l).h};
    if(x.h<0 && y.l<0 && y.h>0)return pi-bearing(-y,-x);
    if(y.l>=0)return angle(y,x);
    if(y.h<=0)return -angle(-y,x);
    return {-pi.h,pi.h};
}
struct V{I x,y,z;};
static inline V operator*(V a,I t){return {a.x*t,a.y*t,a.z*t};}
static inline V operator-(V a,V b){return {a.x-b.x,a.y-b.y,a.z-b.z};}
static inline I dot(V a,V b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static inline V cross(V a,V b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
static inline V unit(V a){return a*(I(1)/root(dot(a,a)));}
struct Cap{
    V c,e,f;
    I h,s,a,w,D;
    bool flat;
    void init(V v,double height,V o){
        c=v; h=height; s=root(1-h*h); a=dot(o,c);
        w=root(1-a*a);
        flat=w.l<0x1p-10;
        e=flat?unit(cross(v,mag(v.x)<0.8?V{1,0,0}:V{0,1,0})):(o-c*a)*(I(1)/w);
        f=cross(c,e);
        D=1+h*a+s*w;
    }
    I phase(double t,I b)const{
        // sin,cos of t/2 by Taylor recurrence, abs error <2^-38.
        double x=t*.5,r=-x*x,v=1,u=1;
        for(int k=20;k>=2;k-=2){
            v=1+r*v/(k*(k-1));
            u=1+r*u/(k*(k+1));
        }
        I y=around(ab(x*u),0x1p-38)*b,z=around(v,0x1p-38)*D;
        z.l=mx(z.l,0); z.h=mx(z.h,0);
        I g=angle(y,z);
        return t<0?-g:g;
    }
    I arc(double l,double r)const{
        I len=I(r)-l,b=h+a;
        if(flat)return (h-b/(1+h*a+I(-w.h,w.h)*s))*len;
        if(mag(b)<0x1p-16)return (h+I(-3,3)*mag(b))*len;
        if(b.l<=0 && b.h>=0)return I(-3,3)*len;
        bool neg=b.h<0;
        if(neg)b=-b;
        return h*len-(neg?-2:2)*(phase(r,b)-phase(l,b));
    }
};
// Covered arc of cap i from cap j, padded. err bounds extra covered length.
struct Block{double l,r,err;};
static Block block(const Cap& c,const Cap& q){
    I d=dot(c.c,q.c);
    I g=q.h-c.h*d;
    if(g.l>c.s.h)return {0,0,0};
    I radius=c.s*root(1-d*d);
    if(g.l>=radius.h)return {0,0,0};
    if(g.h<=-radius.h)return {-10,10,0};
    if(radius.l<=0)return {-10,10,7};
    I h=radius*radius-g*g;
    I z=root(I(mx(0,h.l),mx(0,h.h)));
    I f=bearing(dot(c.f,q.c),dot(c.e,q.c));
    I w=angle(z,g);
    I l=f-w,r=f+w;
    return {l.l,r.h,up(up(l.h-l.l)+up(r.h-r.l))};
}
struct Segment{double l,r;};
static I area(const Cap *D,int n,const Block cache[][16],const int *id){
    I sum;
    for(int ii=0;ii<n;ii++){
        const Cap &Ci=D[id[ii]];
        Segment s[48];
        int k=0;
        double err=0;
        bool hidden=false;
        for(int jj=0;jj<n;jj++)if(ii!=jj){
            const Block &t=cache[id[ii]][id[jj]];
            if(t.l==t.r)continue;
            if(t.l==-10 && !t.err){hidden=true;break;}
            // Domain [-pl,pl], with at most one turn of translation.
            if(t.l < -7 || t.r>7 || t.err>1){err=7;break;}
            for(int a=-1;a<=1;a++){
                I shift=pi*(2*a);
                double l=dn(t.l+shift.l),r=up(t.r+shift.h);
                if(l>=pl||r<=-pl)continue;
                err=up(err+up(t.err+0x1p-44));
                int m=k++;
                while(m>0 && s[m-1].l>l){s[m]=s[m-1];m--;}
                s[m]={l,r};
            }
        }
        if(hidden)continue;
        if(err>=7){sum=sum+I(-21,21);continue;}
        double pos=-pl;
        for(int a=0;a<k;a++){
            if(pos<s[a].l)sum=sum+Ci.arc(pos,s[a].l);
            pos=mx(pos,s[a].r);
        }
        if(pos<pl)sum=sum+Ci.arc(pos,pl);
        sum=sum+I(-3,3)*up(err+0x1p-48);
    }
    require(sum.h>=0 && sum.l<13 && sum.l<=sum.h);
    return sum;
}
