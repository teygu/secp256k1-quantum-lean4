#!/usr/bin/env python3
"""Recompute the finite CSS and resource checks stated in the paper.

Python 3.10+, standard library only. No GPU or research repository required.
This checker does not certify a complete ECDLP circuit or a hardware attack.
"""

import argparse
import json
from fractions import Fraction
from pathlib import Path

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
A = ((29, 21, 31, 15, 37, 25, 27),
     (13, 25, 19, 26, 11, 18, 29),
     (31, 2, 27, 32, 41, 41, 18))


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def css_check(ell):
    """Expand exactly the indexed supports of Section 3 into binary rows."""
    def left(j1, j2, t):
        return (7*j1 + j2)*ell + t % ell

    def right(i1, i2, t):
        return 49*ell + (3*i1 + i2)*ell + t % ell

    hx, hz = [], []
    for i in range(3):
        for j2 in range(7):
            for s in range(ell):
                support = [left(j1, j2, s-A[i][j1]) for j1 in range(7)]
                support += [right(i, i2, s-A[i2][j2]) for i2 in range(3)]
                assert len(set(support)) == 10
                hx.append(sum(1 << c for c in support))
    for j1 in range(7):
        for i2 in range(3):
            for s in range(ell):
                support = [left(j1, j2, s+A[i2][j2]) for j2 in range(7)]
                support += [right(i, i2, s+A[i][j1]) for i in range(3)]
                assert len(set(support)) == 10
                hz.append(sum(1 << c for c in support))
    assert all((x & z).bit_count() % 2 == 0 for x in hx for z in hz)
    rx, rz = binary_rank(hx), binary_rank(hz)
    n = 58*ell
    k = n-rx-rz
    return dict(ell=ell, n=n, k=k, rank_x=rx, rank_z=rz,
                row_weight=10, tested_row_pairs=len(hx)*len(hz),
                commutes=True, memory_atoms=n+(n-k)//2,
                assumed_other_atoms=1774,
                allocated_atoms=n+(n-k)//2+1774,
                distance_established=False,
                logical_gate_failure_established=False)


def selection_check(c, accepted):
    modulus = 2**256
    epsilon = modulus-N
    assert epsilon % 2 == 1
    assert 0 < c < Fraction(1, 2)
    side = c.numerator*modulus//c.denominator
    keep = 2*side
    rate = Fraction(keep, modulus-1)
    # Uniform nonzero proposal residues; not a measured device yield.
    for bits in range(3, 10):
        m = 2**bits
        e = epsilon % m
        kept = sum(min((e*j) % m, m-((e*j) % m))*c.denominator
                   <= c.numerator*m for j in range(1, m))
        assert kept == 2*(c.numerator*m//c.denominator)
    return dict(threshold=str(c), proposal_model="uniform nonzero j; exact rational gate",
                accepted_records=accepted, retained_residues=str(keep),
                all_proposal_residues=str(modulus-1),
                acceptance_approx=float(rate),
                expected_proposals_approx=float(accepted/rate),
                realized_rejection_count_available=False,
                physical_yield_established=False)


def evidence():
    css = [css_check(ell) for ell in (49, 50)]
    assert [(x['n'], x['k'], x['rank_x'], x['rank_z']) for x in css] == [
        (2842, 808, 1017, 1017), (2900, 824, 1038, 1038)]
    qrom = lambda w: 3*2**(w-1)+512
    t_mul = 256*7858+255*6512
    qadd = lambda tick: 4*1756*tick+4*(1280+768)+8*t_mul+21426
    u, f = qadd(229621), qadd(47202)
    window_u = 2**14+23*(u+qrom(11))+(u+qrom(5))
    window_f = 2**16+15*(f+qrom(17))
    assert (u, f, window_u, window_f) == (
        1642265186, 360954130, 39414463840, 5417334286)
    assert 2*3**439 > 2**439*3*P
    return {
        "scope": "finite matrix checks, conditional accounting, uniform proposal selection",
        "full_point_adder_formally_verified": False,
        "end_to_end_attack_established": False,
        "css": css,
        "counted_toffoli_equivalents": {
            "mul": t_mul, "add_u": u, "add_f": f,
            "window_u": window_u, "window_f": window_f,
            "sampling_widths": [808, 823], "L_a": 256, "ell": 16,
            "input_subblock_costs_assumed": True},
        "selection": [selection_check(Fraction(7, 50), 18),
                      selection_check(Fraction(1, 5), 13)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare with bundled JSON')
    parser.add_argument('--write', action='store_true', help='write deterministic JSON beside script')
    args = parser.parse_args()
    result = evidence()
    path = Path(__file__).with_name('PUBLIC_EVIDENCE.json')
    if args.write:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    if args.check:
        assert result == json.loads(path.read_text()), 'Bundled evidence differs from recomputation'
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
