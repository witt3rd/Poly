import hashlib, json, tarfile
from pathlib import Path
out=Path.cwd()/'.bump-v4.34.1'
archive=out/'verification-evidence.tar.gz'
index=out/'artifact-index.json'
files=sorted(p for p in out.iterdir() if p.is_file() and not p.is_symlink() and p not in (archive,index))
entries=[{'file':p.name,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]
index.write_text(json.dumps(entries,indent=2)+'\n')
with tarfile.open(archive,'w:gz') as tf:
    for p in files+[index]:
        tf.add(p,arcname=p.name,recursive=False)
print(json.dumps({'archive':str(archive),'bytes':archive.stat().st_size,'files':len(files)+1,'sha256':hashlib.sha256(archive.read_bytes()).hexdigest()},indent=2))
