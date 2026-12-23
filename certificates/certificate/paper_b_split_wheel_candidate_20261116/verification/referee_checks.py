"""Fresh source-bound exact checks and adversarial controls for the revision."""
from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
import copy
import hashlib
import importlib.util
import io
import json
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'code'))
import pb_interval as iv
import pb_geometry as g


def require(ok,message):
    if not ok: raise RuntimeError(message)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    report={'scope':'Exact numerical/certificate checks; analytical geometry reviewed separately',
            'controls':[]}
    cert=ROOT/'certificates/face_duals_20261115.json'
    original=cert.read_bytes()
    checker=load('referee_admission',ROOT/'verify_actual_scalar_admission.py')
    scratch=ROOT/'checks/scalar'
    (scratch/'certificates').mkdir(parents=True,exist_ok=True)
    test_cert=scratch/'certificates/face_duals_20261115.json'
    checker.ROOT=scratch
    test_cert.write_bytes(original)
    with redirect_stdout(io.StringIO()):
        positive=checker.main()
    report['scalar']=positive
    baseline=json.loads(original)

    def reject(label,mutator,message):
        altered=copy.deepcopy(baseline)
        mutator(altered)
        test_cert.write_text(json.dumps(altered))
        try:
            with redirect_stdout(io.StringIO()): checker.main()
        except Exception as exc:
            require(message in str(exc),f'{label}: failed for unexpected reason {exc}')
            report['controls'].append({'name':label,'rejected':True,'reason':str(exc)})
        else:
            raise RuntimeError(f'Incorrect certificate accepted: {label}')

    reject('omitted_global',lambda a:a['global_and_wheel_rows'].pop(),'Missing or duplicate')
    reject('duplicate_global',lambda a:a['global_and_wheel_rows'].append(a['global_and_wheel_rows'][0]),'Missing or duplicate')
    reject('omitted_facial_row',lambda a:a['rows'].pop(),'Missing/duplicate degree-shape')
    reject('short_coordinate',lambda a:a['rows'][0]['caps'].pop(),'Coordinate vectors')
    reject('wrong_target',lambda a:a['rows'][0].update(target='0'),'Wrong common B')
    reject('negative_multiplier',lambda a:a['rows'][0]['cases'][0].update(q='-1'),'Invalid shared multiplier')
    reject('false_empty_product',lambda a:a['rows'][0]['cases'][0].update(empty=True),'False empty product')
    reject('missing_piece_product',lambda a:a['rows'][0]['cases'].pop(),'Piece products missing')

    def unpaid(a):
        row=a['rows'][0]
        case=next(x for x in row['cases'] if not x['empty'])
        case.update(q='0',intercepts=['0']*len(row['shape']),bill='0')
    reject('unpaid_endpoint_with_valid_bill',unpaid,'Unpaid actual endpoint')

    def gap(a):
        for row in a['rows']:
            for pieces in row['pieces']:
                if len(pieces)>1:
                    pieces[1][0]=str(F(pieces[0][1])+F(1,10**6))
                    return
        raise RuntimeError('No piece boundary for gap control')
    reject('gap_in_piece_cover',gap,'Gap in piece coverage')

    def bad_slope(a):
        key=str((4,'affine'))
        a['coefficients'][key][0]='0'
    reject('wrong_envelope_slope',bad_slope,'Slope/sign')
    test_cert.write_bytes(original)

    # Exact interval arithmetic adversarial sign/domain cases.
    x=iv.Iv.of(F(-3,2))+iv.Iv(0) # exact rational constructor, including negative values
    x=iv.Iv(x.lo,iv.Iv.of(F(2,3)).hi)
    y=iv.Iv(iv.Iv.of(F(-5,4)).lo,iv.Iv.of(F(-1,3)).hi)
    prod=x*y
    quotient=x/y
    for a in [x.lower(),x.upper()]:
        for b in [y.lower(),y.upper()]:
            require(prod.lower()<=a*b<=prod.upper(),'Signed multiplication failed enclosure')
            require(quotient.lower()<=a/b<=quotient.upper(),'Negative-denominator quotient failed enclosure')
    for name,fn in [('zero_denominator',lambda:x/iv.Iv(-1,1)),
                    ('negative_square_root',lambda:iv.Iv.of(-1).sqrt()),
                    ('acos_outside_domain',lambda:iv.acos(1))]:
        try: fn()
        except ArithmeticError:
            report['controls'].append({'name':name,'rejected':True})
        else: raise RuntimeError(f'Invalid interval operation accepted: {name}')
    pi=iv.pi()
    require(pi.gt(F('3.14159265358979323846')) and pi.lt(F(22,7)),'Wheel pi gates not established')
    require(g.EPS.gt(0) and g.EPS.lt(pi/2),'Wrong epsilon domain')
    require(F(2)<g.R0**2<F(8,3) and g.R0<F(12,7),'Wrong radius domain')
    lo=F('4.034777783447775947286097')
    hi=F('4.034777783447775947286098')
    B=F('1.9026161')
    require(lo**3<144*pi.lower()/B**3 and 144*pi.upper()/B**3<hi**3,'Final coefficient enclosure failed')
    report['coefficient']={'lower':str(lo),'upper':str(hi),'exact_cubing_pass':True}

    wheel=load('referee_wheel',ROOT/'wheel/verify_wheel_gates.py')
    report['wheel']=wheel.run()
    # Optimized execution must not silently bypass the inherited assert checks.
    for name,script in [('optimized_scalar','verify_actual_scalar_admission.py'),
                        ('optimized_native','verify_native_six_exact.py')]:
        proc=subprocess.run([sys.executable,'-O',str(ROOT/script)],capture_output=True,text=True,timeout=10)
        require(proc.returncode!=0 and 'require enabled assertions' in proc.stderr,
                f'{name}: missing deliberate optimized-execution rejection')
        report['controls'].append({'name':name,'rejected':True,'exit_code':proc.returncode})

    native_path=ROOT/'certificates/native6_exact_referee_receipt.json'
    native=json.loads(native_path.read_text())
    require(native['status']=='PASS_EXACT_NATIVE_SIX','Missing native exact pass')
    for name,expected in native['source_sha256'].items():
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==expected,'Stale native source receipt')
    for row in native['results']:
        require(row['subsets']==924 and row['cells']==24576 and F(row['price_upper_fraction'])<F(1811,1000),
                'Native exact data does not support threshold')
    report['native']=native
    # Protect all original certificate bytes during adversarial tests.
    require(cert.read_bytes()==original,'Original certificate changed')
    paths=[cert,ROOT/'verify_actual_scalar_admission.py',ROOT/'verify_native_six_exact.py',Path(__file__)]
    paths+=sorted((ROOT/'code').glob('*.py'))
    paths+=[ROOT/'wheel/verify_wheel_gates.py']
    report['source_sha256']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    report['status']='PASS_REFEREE_EXACT_CHECKS'
    report['negative_control_count']=len(report['controls'])
    (ROOT.parent/'REFEREE_VALIDATION.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'negative_controls':len(report['controls']),
                      'scalar_rows':positive['facial_rows'],'native_subsets_per_shell':924},indent=2))


if __name__=='__main__': main()
