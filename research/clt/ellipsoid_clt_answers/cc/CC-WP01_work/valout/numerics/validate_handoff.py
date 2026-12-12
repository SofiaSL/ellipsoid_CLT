"""Check the exported evidence and reproduce every reported aggregate from it."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
import sys,json,base64,gzip,hashlib
from reconstruct_compact import reconstruct
from analyze_experiment import summarize
from extract_fragment import find_fragment

ROOT=Path(__file__).resolve().parent

def main():
    p=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'handoff_fragment.json'
    container=json.loads(p.read_text())
    fragment=find_fragment(container)
    if fragment is None:raise ValueError('No numerical audit fragment found')
    blob=fragment['compact_observations']
    plain=gzip.decompress(base64.b64decode(blob['data']))
    assert hashlib.sha256(plain).hexdigest()==blob['uncompressed_sha256']
    rows=json.loads(plain)
    assert len(rows)==blob['record_count']==fragment['results']['raw_record_count']
    for name,record in fragment['source_files'].items():
        assert hashlib.sha256(record['source'].encode()).hexdigest()==record['sha256'],name
    for asset in fragment['validation']['exact_certificate_binary_assets']:
        payload=base64.b64decode(asset['data'])
        assert len(payload)==asset['byte_length']
        assert hashlib.sha256(payload).hexdigest()==asset['sha256']
        witness=json.loads(gzip.decompress(payload))
        assert witness['type'] in ['primal_existence','dual_infeasibility']
    scratch=ROOT/'roundtrip_validation';scratch.mkdir(exist_ok=True)
    raw=scratch/'raw_reconstructed.jsonl'
    with raw.open('w') as stream:
        for r in rows:stream.write(json.dumps(reconstruct(r),separators=(',',':'))+'\n')
    fresh=summarize(raw)
    compared=['raw_record_count','diagnostics','tables','R_minus_H','shared_radial_comparisons',
              'angular_inverse_rank_diagnostic','errors','duplicate_keys']
    for key in compared:
        assert fresh[key]==fragment['results'][key],key
    report={'verified':True,'fragment_sha256':hashlib.sha256(p.read_bytes()).hexdigest() if container is fragment else None,
            'input_json_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
            'numerical_fragment_is_top_level':container is fragment,
            'canonical_fragment_sha256':hashlib.sha256(json.dumps(fragment,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
            'fragment_bytes':p.stat().st_size if container is fragment else None,'record_count':len(rows),
            'source_hashes_checked':len(fragment['source_files']),
            'exact_witness_asset_hashes_checked':len(fragment['validation']['exact_certificate_binary_assets']),
            'all_scientific_aggregate_fields_reproduced_exactly':True,'aggregate_keys_compared':compared,
            'raw_full_record_sha256':fragment['results']['raw_sha256'],
            'note':'Reconstructed log omits redundant solver-detail fields and has a different raw byte hash; all reported scientific aggregates match exactly.'}
    (ROOT/'handoff_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
