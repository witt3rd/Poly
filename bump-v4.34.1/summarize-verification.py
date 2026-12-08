import collections, json, re
from pathlib import Path
out=Path.cwd()/'.bump-v4.34.1'
names=['final-clean','final-clean-dev-build','final-default-update','final-supplemental-build','final-default-build']
summary={}
for name in names:
    data=json.loads((out/(name+'.json')).read_text())
    if data['exit_code'] != 0: raise RuntimeError(name+' failed')
    lines=(out/(name+'.log')).read_text().splitlines()
    w=[s for s in lines if s.startswith('warning:')]
    data['warning_count']=len(w)
    data['sorry_warning_count']=sum('declaration uses' in s and 'sorry' in s for s in w)
    data['other_warnings']=[s for s in w if not ('declaration uses' in s and 'sorry' in s)]
    data['fresh_Poly_modules']=[m.group(1) for s in lines if (m:=re.search(r'\] Built (Poly(?:\.[^ ]+)?) \(',s))]
    summary[name]=data
summary['source_coverage']=json.loads((out/'final-coverage.json').read_text())
summary['patch_check']=(out/'patch-check.txt').read_text()
(out/'verification-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
for name in names:
    d=summary[name]
    print(name, 'exit',d['exit_code'],'completion',d['completion'],'warnings',d['warning_count'],'sorry',d['sorry_warning_count'],'fresh modules',len(d['fresh_Poly_modules']))
