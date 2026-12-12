"""Extract the self-contained numerical fragment from itself or a parent JSON.

Usage: python extract_fragment.py research_handoff.json output_directory
Only standard-library modules are needed. Replotting uses NumPy/Matplotlib.
"""
from pathlib import Path
import sys,json,gzip,base64,hashlib

def find_fragment(value):
    if isinstance(value,dict):
        if value.get('schema')=='ellipsoid-clt-independent-numerical-audit/v1':return value
        for child in value.values():
            found=find_fragment(child)
            if found is not None:return found
    elif isinstance(value,list):
        for child in value:
            found=find_fragment(child)
            if found is not None:return found
    return None

def main():
    payload=json.loads(Path(sys.argv[1]).read_text())
    fragment=find_fragment(payload)
    if fragment is None:raise ValueError('No matching numerical fragment found')
    out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
    for name,record in fragment['source_files'].items():
        if Path(name).name!=name:raise ValueError('Unexpected nested source path')
        data=record['source'].encode()
        if hashlib.sha256(data).hexdigest()!=record['sha256']:raise ValueError('Source hash mismatch')
        (out/name).write_bytes(data)
    for name,value in fragment['executed_and_superseded_plans'].items():
        (out/name).write_text(json.dumps(value,indent=2)+'\n')
    for name,value in fragment.get('small_json_files',{}).items():
        (out/name).write_text(json.dumps(value,indent=2)+'\n')
    (out/'summary.json').write_text(json.dumps(fragment['results'],indent=2)+'\n')
    (out/'README.md').write_text(fragment['readme_markdown'])
    blob=fragment['compact_observations']
    plain=gzip.decompress(base64.b64decode(blob['data']))
    if hashlib.sha256(plain).hexdigest()!=blob['uncompressed_sha256']:raise ValueError('Observation hash mismatch')
    (out/'compact_observations.json').write_bytes(plain)
    for asset in fragment['validation']['exact_certificate_binary_assets']:
        data=base64.b64decode(asset['data'])
        if hashlib.sha256(data).hexdigest()!=asset['sha256']:raise ValueError('Witness hash mismatch')
        (out/asset['path']).write_bytes(data)
    print(json.dumps({'output_directory':str(out),'observations':blob['record_count'],
                      'source_files':len(fragment['source_files'])}))

if __name__=='__main__':main()
