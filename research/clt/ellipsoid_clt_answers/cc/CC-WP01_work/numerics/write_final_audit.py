"""Append final, data-driven numerical findings to the intermediate audit note."""
from pathlib import Path
import json,math
ROOT=Path(__file__).resolve().parent
AUDIT=ROOT.parent/'numerics_deep_audit.md'
MARKER='\n## Final independent numerical results\n'

def fmt(v,n=4):return f'{v:.{n}f}'

def main():
    data=json.loads((ROOT/'summary.json').read_text())
    exact=json.loads((ROOT/'exact_certificate_summary.json').read_text()) if (ROOT/'exact_certificate_summary.json').exists() else []
    cap=json.loads((ROOT/'capacity_proxy_validation.json').read_text()) if (ROOT/'capacity_proxy_validation.json').exists() else None
    out=[MARKER,'These are newly generated samples from the independent implementation, not the supplied WP01 data.\n',
         'The SDPs compute the trace-normalized contrast-kernel margin directly. They do not implement or benchmark the proposed new Douglas–Rachford iteration.\n',
         '### Actual Gaussian points and the Haar benchmark\n',
         '| d | Model | n | q at mu | Wilson 95% | q at d²/4 | Wilson 95% | Mean zeta at mu | SD zeta |\n',
         '|---:|:---|---:|---:|:---|---:|:---|---:|---:|\n']
    for r in data['tables']:
        if r['ensemble'] not in ['R','H']:continue
        a=r['fixed']['haar'];b=r['fixed'].get('square');pa=a['fitting_probability_among_resolved']
        ca=', '.join(fmt(x) for x in pa['wilson95'])
        pb=b['fitting_probability_among_resolved'] if b else None
        cb=('['+', '.join(fmt(x) for x in pb['wilson95'])+']') if pb else 'not sampled'
        qb=fmt(pb['estimate']) if pb else 'not sampled'
        out.append(f"| {r['d']} | {r['ensemble']} | {r['n']} | {fmt(pa['estimate'])} | [{ca}] | {qb} | {cb} | {fmt(a['zeta']['mean'])} | {fmt(a['zeta']['sd'])} |\n")
    out += ['\n### Two-probability finite-d diagnostic\n',
            'The model q(alpha)=Phi((alpha+b)/s) is fitted to precisely two probabilities, at alpha=0 and 1/4. The estimates are b=s Phi^-1(q(0)) and s=(1/4)/(Phi^-1(q(1/4))-Phi^-1(q(0))). Their uncertainty uses the empirical paired event table, not two independent-binomial errors. This is a descriptive finite-d transform and does not establish a limiting Gaussian profile.\n',
            '| d | Model | b | Paired bootstrap 95% | width s | Paired bootstrap 95% |\n',
            '|---:|:---|---:|:---|---:|:---|\n']
    for r in data['tables']:
        if r['ensemble'] not in ['R','H']:continue
        p=r['two_probability_finite_d_profile']
        if not p or not p.get('identified'):continue
        cb=', '.join(fmt(x) for x in p['bootstrap_percentile95_b']);cs=', '.join(fmt(x) for x in p['bootstrap_percentile95_width'])
        out.append(f"| {r['d']} | {r['ensemble']} | {fmt(p['fitted_b'])} | [{cb}] | {fmt(p['fitted_width'])} | [{cs}] |\n")
    out += ['\n### Sequential thresholds with exact Haar calibration\n',
            '| d | Model | n | (mean N−mu−1/2)/d | SE | median displacement | IQR normal-width diagnostic |\n',
            '|---:|:---|---:|---:|---:|---:|---:|\n']
    for r in data['tables']:
        p=r.get('threshold_shift_against_exact_Haar_mean')
        if not p:continue
        q=r['threshold_quantile_diagnostics']
        out.append(f"| {r['d']} | {r['ensemble']} | {p['n']} | {fmt(p['mean'])} | {fmt(p['se'])} | {fmt(q['median_shift_against_exact_Haar_mean'])} | {fmt(q['normal_width_from_interquartile_range'])} |\n")
    out += ['\nThe exact identity E N_H=mu+1/2 removes Monte Carlo uncertainty from the comparison baseline. Quantiles remain discrete, with normalized grid spacing 1/d. No threshold N is assigned to capacity-derived records because their coupling across m is not a nested stream.\n',
            '### Conditional Gaussian profiles and angular interventions\n',
            '| d | Model | n | q at mu | Mean zeta at mu | SE of mean |\n',
            '|---:|:---|---:|---:|---:|---:|\n']
    for r in data['tables']:
        if r['ensemble'] in ['R','H']:continue
        a=r['fixed']['haar'];p=a['fitting_probability_among_resolved'];z=a['zeta']
        out.append(f"| {r['d']} | {r['ensemble']} | {r['n']} | {fmt(p['estimate'])} | {fmt(z['mean'])} | {fmt(z['se'])} |\n")
    out += ['\nB uses one independent radius vector for each independent H capacity. Eminus/Eplus use the Gaussian trace vector associated with that capacity; the capacity is independent of the full trace vector. Their analytic limiting shifts are respectively −32/(9 pi²), −16/(9 pi²), and +16/(9 pi²). These are separate auxiliary ensembles, and their shifts do not automatically transfer to actual rank-one data.\n',
            'K2/K4/J share the R radii but use independent angular randomness. J signs only the angular feature. K and J data are a predeclared finite-d diagnostic, not proof of a cumulant expansion. Mixed angular third-moment terms can scale as 1/sqrt(k), so fitting only a 1/k center term is unjustified without a cancellation theorem.\n']
    for pair in data.get('shared_radial_comparisons',[]):
        if pair['left'] not in ['J','K2','K4']:continue
        a=pair['fixed']['haar']['paired_margin_mean_difference']
        out.append(f"At d={pair['d']}, paired {pair['left']}−{pair['right']} mean-margin difference at mu is {fmt(a['mean'])} ± {fmt(a['se'])} SE (n={a['n']}).\n")
    dg=data['diagnostics']
    out += ['\n### Numerical and exact verification status\n',
            f"The main record contains {data['raw_record_count']} independent-replicate or capacity-derived records, {dg['actual_sdp_solve_count']} directly solved queried margins and {dg['derived_margin_count']} capacity-derived queried margins. There are {len(data['errors'])} recorded job errors, {len(data['duplicate_keys'])} duplicate keys, {dg['ambiguous_sign_count']} unresolved queried signs, and {dg['negative_checked_gap_count']} negative numerical enclosure widths.\n",
            f"The largest checked zeta enclosure width is {dg['max_checked_zeta_gap']:.3g}; the largest original equality residual is {dg['max_original_equality_residual_l2']:.3g}. There are {dg['crosscheck_count']} selected in-batch cross-solver checks, with {dg['crosscheck_nonoverlap_count']} nonoverlapping numerical enclosures. These figures exclude the separate analytic-validation corpus and selected exact-witness solves.\n",
            'All population Monte Carlo results retain floating-point numerical status. The repaired primal/dual formulas are exact-arithmetic bounds, but the general evaluations use float64 QR, eigenvalues, and heuristic roundoff guards. They are not directed interval certificates.\n']
    if cap:
        checks=cap['direct_sdp_validations']
        out.append(f"The capacity reduction was additionally checked by {len(checks)} explicit Householder-coupled direct SDPs. Maximum absolute objective discrepancy: {max(abs(a['objective_difference']) for a in checks):.3g}. All paired numerical intervals overlap: {all(a['checked_intervals_overlap'] for a in checks)}.\n")
    out.append(f"Selected exact dyadic certificates: {sum(a.get('verified',False) for a in exact)} of {len(exact)} attempted witnesses passed integer-only acceptance. They certify the represented rational point sets, not a Gaussian population probability. Complete witnesses and a re-verifier are embedded in the numerical handoff.\n")
    for a in exact:
        out.append(f"- d={a['d']}, m={a['m']}, {a['type']}: verified={a['verified']}; seed={a['seed']}; file={a['witness_file']}.\n")
    out += ['\n### Interpretation\n',
            'The new actual-point computations reproduce a substantial negative finite-dimensional displacement relative to the Haar benchmark. They do not establish that the conjectured asymptotic center is false. In particular, the supplied claim of a rigorously disproved asymptotic centering law is stronger than the available evidence.\n',
            'The independent medium-dimensional data temper extrapolation toward the particular value b=−1/4. Mean-margin displacement, exact-Haar-calibrated threshold mean, and the two-probability finite-d location are different statistics; their empirical agreement or disagreement is useful, but their limiting equivalence for actual data must be proved. No alternative exact centering constant is asserted here.\n',
            'Finite-dimensional widths also differ between actual data and Haar data. A one-point probability translated using the Haar limiting variance can therefore give a different apparent displacement from a fit that estimates both location and width. The two-point diagnostic and sequential quantiles make this limitation visible.\n',
            'The completed conditional-Gaussian profile calculations provide exact auxiliary examples, while the remaining actual-model issue is an angular transfer theorem at O(d) precision. The J/B comparison is especially focused: the two models agree through full-row moment order three and differ by an explicit fourth angular tensor.\n',
            'All initial main and angular counts were fixed before those outcomes. Larger-d timing pilots, if run, are excluded from probability summaries, and any optional sample count is chosen from timing only. The raw seeds, per-instance observations, programs, exact witness data, and fixed plans are available in one self-contained JSON fragment.\n']
    prior=AUDIT.read_text().split(MARKER)[0]
    AUDIT.write_text(prior+''.join(out))
    print(str(AUDIT))

if __name__=='__main__':main()
