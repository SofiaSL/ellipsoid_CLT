"""Recheck the supplied rational witnesses without invoking any SDP solver."""
import json,gzip
from pathlib import Path
from rational_certificates import verify_witness

ROOT=Path(__file__).resolve().parent

def main():
    out=[]
    for path in sorted(ROOT.glob('exact_witness_*.json.gz')):
        with gzip.open(path,'rt') as stream:witness=json.load(stream)
        result=verify_witness(witness)
        result['witness_file']=path.name
        out.append(result)
        print(json.dumps({'file':path.name,'verified':result['verified']}),flush=True)
    (ROOT/'reverified_certificates.json').write_text(json.dumps(out,indent=2)+'\n')
    if not out or not all(a['verified'] for a in out):raise SystemExit(1)

if __name__=='__main__':main()
