from verify import *
g=Q('.3491')
dn,dx=Q('1.68'),Q('1.75')
assert 9*PL*A*A/2>7**3
assert dn**3*64**2>(8*r/3)**3
assert Q('.90')**3 < 4*PL/(3*(A+cp*Q('2.33')/64))
assert Q('.94')**3 > 4*PH/(3*(A-cp*Q('.410')/64))
assert Q('.912')**3 > 4*PH/(3*A)
assert Q('.94')*cp*Q('2.33')/64+Q(2,3)*(g*dx**2+cp*Q('2.081')/dn)/16<Q('.6')
for L,b,J,key in R:
    assert -Q('.410')<L<Q('2.33') and -Q('2.081')<J<Q('1.831') and b<=B
    if b==B:
        assert key==(9,0,0,1,0) and Q('.912')*cp*L/4<Q('2.52') and 27*g*(cm*J)**2>4*Q('2.88')**3
    if key==(6,0,1,1,1):
        assert cm*J>2*g*dx**3
        assert (cm*b+(g*dx**2+cm*J/dx)/16-Q('.0015'))**3>9*PH*(A+cm*L/64)**2/2
    if key[3]==0:
        assert b<Q('1.153') and L<0 and J<=0
    elif key[0]==11:
        assert b<Q('1.38') and J<Q('.16')
    else: assert min(L,J)>0
t=Q('.1392')
assert 9*PL*(A-cp*Q('.410')*t**3)**2/2>(cp*Q('1.38')+(g*dx**2+cp*Q('.16')/dn)*t*t)**3
for idx,(a,s) in enumerate(zip(real,starts)):
    name,j,N,dl,t=a[:5]; t,dl=map(Q,(t,dl)); dh=dl if j=='7' else dl+Q('.0001')
    cl,ch=(bracket(old(PL),3)[0],bracket(old(PH),3)[1]) if name=='C_o' else (Q(name),Q(name))
    assert int(s[2].split(',')[0])*t**9>1
    eps=Q(a[7])
    for L,b,J,key in R:
        if key[3] and key[0]!=11:
            assert 2*(g*dl**2/cp+J/dh)>3*Q('.912')*L*t
        if key==(int(j),0,0,1,int(j!='9')):
            if j=='7': assert dl==dx and dl**3*2*g<cl*J
            else: assert dn<=dl<dh<=dx and dl**3*2*g<cl*J<=ch*J<dh**3*2*g
            assert 2*b*64/3>L>0
        elif key[3] and key[0]!=11:
            assert 9*PL*(A+cl*L*t**3)**2/2>(max(ch*b,cl*b)+(g*dh**2+ch*J/dl)*t**2+eps)**3,(idx,key)
print("All 66 endpoints, log derivative, active-row and join tests, and all competing rows for five permanent thresholds pass.")
for n in range(2,28):
    e=min(n*(n-1)//2,(1000*n+40825)*n//16066)
    assert (9*(6*n-e))**3>=49**3*n*n
print("Hand prefix through 27 passes.")

