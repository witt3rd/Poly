import json, os, subprocess, sys, time
from pathlib import Path
root=Path.cwd(); out=root/'.bump-v4.34.1'
env=os.environ.copy(); env['PATH']='/home/shivansg/.elan/bin:'+env.get('PATH','')
env.pop('ELAN_HOME',None)
def run(name,args,extra=None):
    e=env.copy(); e.update(extra or {})
    start=time.time(); log=out/(name+'.log')
    print('START '+name+': '+' '.join(args),flush=True)
    with log.open('w') as f:
        result=subprocess.run(args,env=e,stdout=f,stderr=subprocess.STDOUT)
    elapsed=time.time()-start
    (out/(name+'.exit')).write_text(str(result.returncode)+'\n')
    lines=log.read_text().splitlines()
    (out/(name+'.json')).write_text(json.dumps({'command':args,'exit_code':result.returncode,'elapsed_seconds':round(elapsed,2),'toolchain_environment':'ordinary elan registration; ELAN_HOME unset','warnings':[s for s in lines if s.startswith('warning:')],'completion':[s for s in lines if 'Build completed successfully' in s]},indent=2)+'\n')
    print('\n'.join(lines[-40:]),flush=True)
    print('END '+name+' exit='+str(result.returncode)+' seconds='+str(round(elapsed,2)),flush=True)
    if result.returncode: sys.exit(result.returncode)
phase=sys.argv[1]
if phase=='dev-clean':
    run('final-clean',['lake','-Kenv=dev','clean','Poly'])
    run('final-clean-dev-build',['lake','-Kenv=dev','build','Poly','Poly.UvPoly.UPFan','Poly.Widget.CommDiag','checkdecls'])
elif phase=='default':
    run('final-default-update',['lake','-R','update'],{'MATHLIB_NO_CACHE_ON_UPDATE':'1'})
    run('final-supplemental-build',['lake','build','Poly.UvPoly.UPFan','Poly.Widget.CommDiag','checkdecls'])
    run('final-default-build',['lake','build'])
else: raise ValueError(phase)
