import json, os, subprocess
from pathlib import Path
root=Path.cwd(); out=root/'.bump-v4.34.1'
name='leanprover--lean4---v4.34.1'
source=out/'elan'/'toolchains'/name
dest=Path('/data/user_data/shivansg/lean-toolchains')/name
registration=Path('/home/shivansg/.elan/toolchains')/name
assert source.is_dir() and not source.is_symlink(), source
assert not dest.exists() and not dest.is_symlink(), dest
assert registration.is_symlink() and os.readlink(registration)==str(source), registration
dest.parent.mkdir(parents=True,exist_ok=True)
source.rename(dest)
try:
    source.symlink_to(dest,target_is_directory=True)
except BaseException:
    dest.rename(source)
    raise
temporary=registration.parent/('.poly-v4.34.1-'+str(os.getpid()))
temporary.symlink_to(dest,target_is_directory=True)
temporary.replace(registration)
env=os.environ.copy();env.pop('ELAN_HOME',None)
lean=subprocess.check_output(['/home/shivansg/.elan/bin/lean','--version'],env=env,text=True).strip()
lake=subprocess.check_output(['/home/shivansg/.elan/bin/lake','--version'],env=env,text=True).strip()
assert '4.34.1' in lean
result={'installation':str(dest),'global_registration':str(registration),'global_target':os.readlink(registration),'legacy_task_path':str(source),'legacy_target':os.readlink(source),'lean':lean,'lake':lake,'reason':'Keep compiler available after evidence-folder cleanup; move only this task-owned installation and retain previous task path as a compatibility symlink.'}
(out/'stable-toolchain-registration.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
