"""Join fresh radial and rank-one decisions to the two lower-dimensional checkpoints."""
from pathlib import Path
import argparse
import json
from ellipsoid_search.experiment import read_records, trial_id


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('actual', nargs='+', type=Path)
    args=parser.parse_args()
    base=args.directory
    actual={row['trial_id']:row for row in read_records(args.actual)}
    pairs={}
    def insert(row):
        k=(row['d'],row['n'],row['rep'])
        if k in pairs:
            for field in ('status_actual','status_radial'):
                if pairs[k][field]!='unknown' and pairs[k][field]!=row[field]:
                    raise ValueError(f'Conflict for {k} {field}')
        pairs[k]=row
    for line in (base/'pairs.jsonl').read_text().splitlines():
        insert(json.loads(line))
    for line in (base/'radial_160.jsonl').read_text().splitlines():
        row=json.loads(line)
        k=trial_id(70163413,row['d'],row['n'],row['rep'])
        if row['actual_id']!=k:
            raise ValueError(k)
        row['status_actual']=actual[k]['status']
        insert(row)
    expected={(d, int(d*d/4+t*d),rep) for d in (96,128,160) for t in (-.5,-.25,0,.25,.5) for rep in range(30)}
    if set(pairs)!=expected:
        raise ValueError(f'Expected {len(expected)} pairs, found {len(pairs)}')
    tmp=base/'all_pairs.tmp'
    with tmp.open('w') as out:
        for key in sorted(pairs):
            out.write(json.dumps(pairs[key])+'\n')
    tmp.replace(base/'all_pairs.jsonl')

if __name__=='__main__':
    main()
