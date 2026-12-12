import json,hashlib,pathlib,base64,gzip
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
j=json.load(open(str(_CLT / 'ellipsoid_clt_critical_center_handoff.json')))
root=pathlib.Path('ellipsoid_clt_audit'); root.mkdir(exist_ok=True)
for a in j['text_assets']:
 p=root/a['path']; p.parent.mkdir(parents=True,exist_ok=True)
 b=a['content'].encode('utf-8'); assert hashlib.sha256(b).hexdigest()==a['sha256']; p.write_bytes(b)
for a in j.get('binary_assets',[]):
 b=base64.b64decode(a['base64']); b=gzip.decompress(b) if a['encoding']=='gzip+base64' else b
 assert hashlib.sha256(b).hexdigest()==a['sha256']; p=root/a['path']; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(b)
print([(w['id'],w['title']) for w in j['work_packages']])