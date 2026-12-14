#!/usr/bin/env python3
"""Compare the Mojo vector battery (kernel/vectors.mojo) with the Python oracle.

Usage: cross_check.py MOJO_OUTPUT

Recomputes every line of the battery with `reference/sadic_reference` and
fails closed on any difference, missing line or extra line.
"""

from __future__ import annotations

import sys
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "reference"))

from sadic_reference.brun_spectral import spectral_certificate as brun_spectral_certificate
from sadic_reference.brun_block import certificate as brun_block_certificate, window_certificate as brun_window_certificate
from sadic_reference.ar_mass import mass_certificate, permutation_capture, carrier_certificate, signed_carrier  # noqa: E402
from sadic_reference.ar4_dual import balance_certificate as ar4_balance, capture_certificate as ar4_capture, capture_prefix  # noqa: E402
from sadic_reference.ar_block_coincidence import certificate, length_ratio, offset_candidates  # noqa: E402
from sadic_reference.periodic import brun_full_classes, brun_unordered, is_pip, periodic_verdict, periodic_words  # noqa: E402
from sadic_reference.overlap import morphic_balance_bound, positive_suffix_ratio, return_overlap_bound, window_overlap_bound  # noqa: E402
from sadic_reference.spectrum import Inconclusive, charpoly, disc_zero_count, irreducibility_verdict, pisot_verdict, primitivity_exponent  # noqa: E402
from sadic_reference import (  # noqa: E402
    arnoux_rauzy,
    brun3,
    selmer4,
    compose_all,
    cross_ratio_bound,
    first_positive_prefix,
    image_balance,
    is_positive,
    positive_blocks,
    prefix_matrix,
)

MAX_LEN = 5
SPECTRAL_LEN = 4
PERIODIC_LEN = 6
BRUN5_LEN = 6
BRUN5_CLASS_LEN = 7
POLYNOMIALS = (
    (-1, 5, -10, 10, -6, 1),
    (1, 0, 0, 0, 1),
    (1, -4, 6, -5, 1),
    (-1, -1, -1, -1, 1),
    (1, 1, 1, -1, -1, -1, 1),
    (1, -6, 16, -24, 20, -9, 1),
)
BPA_STATES = 20000
BPA_LENGTH = 2000


def spectral_lines(key: str, word: str, m) -> list[str]:
    f = charpoly(m)
    verdict, witness = irreducibility_verdict(f)
    out = [f"{key}|charpoly|{word}|" + ",".join(map(str, f)),
           f"{key}|primitivity|{word}|{primitivity_exponent(m)}",
           f"{key}|irreducible|{word}|{verdict},{witness}"]
    if verdict == 1:
        out.append(f"{key}|pisot|{word}|{pisot_verdict(f)}")
    return out


def polynomial_lines(f) -> list[str]:
    word = ",".join(map(str, f))
    verdict, witness = irreducibility_verdict(f)
    try:
        disc = str(disc_zero_count(f))
    except Inconclusive:
        disc = "inc"
    out = [f"poly|irreducible|{word}|{verdict},{witness}", f"poly|disc|{word}|{disc}"]
    if verdict == 1:
        out.append(f"poly|pisot|{word}|{pisot_verdict(f)}")
    return out


def ar_mass_vectors() -> list[str]:
    out = []
    for dim in range(2,7):
        th,di,op,pr,C = mass_certificate(dim)
        out.append(f"ar-mass|cone|{dim}|{th.numerator}/{th.denominator},{di.numerator}/{di.denominator},{op},{pr},{C}")
    w = "012332102013130201233210201313020123"
    R,F,G = permutation_capture(tuple(map(int,w)),(88,-302,-119,537),1)
    out.append(f"ar-mass|capture|{w}|{R},{F},{G}")
    states,orbits,edges,rows = carrier_certificate()
    out.append("ar-mass|carrier|radius10|" + ",".join(map(str,(states,orbits,edges,*rows))))
    for dim in (4,5):
        ss,oo,ee,rr = signed_carrier(dim)
        out.append(f"ar-mass|signed-carrier|{dim}|" + ",".join(map(str,(ss,oo,ee,*rr))))
    return out


def ar4_dual_vectors() -> list[str]:
    # Keep the older cone receipt in its own scope. In particular neither
    # its digit bound nor its operator count is an AR4/AR5 carrier statistic.
    theta,digit,operators,prefixes = ar4_balance()
    faces,failures = ar4_capture()
    return [
        f"ar4-dual|balance||{theta.numerator}/{theta.denominator},{digit.numerator}/{digit.denominator},{operators},{prefixes}",
        f"ar4-dual|capture||{faces},{failures}",
    ]


def battery() -> list[str]:
    ratio = length_ratio()
    out = [f"brun-block|radius|{k}|" + ",".join(map(str,brun_block_certificate(k))) for k in (1,2,3)] + ["brun-block|window||" + ",".join(map(str,brun_window_certificate()))] + ["brun-block|spectral||" + ",".join(map(str,brun_spectral_certificate()))] + ar_mass_vectors() + ar4_dual_vectors()
    for w, center, target in (("AAAAAAAB", (-430,563,-603,291), 2), ("ABABABABA", (217,506,494,-2028), 0)):
        _, f, g = capture_prefix(w, center, target)
        out.append(f"ar4-dual|prefix|{w}|{f},{g}")
    out += [f"ar-block|ratio||{ratio.numerator}/{ratio.denominator}", f"ar-block|offsets||{len(offset_candidates())}"]
    for depth in (11, 12):
        for row in certificate(depth):
            word = "".join(map(str,row.word))
            out.append(f"ar-block|window-{depth}|{word}|{row.candidates},{row.failures},{row.top_sum},{row.bottom_sum}")
    out += [f"balance|morphic-{d}-{c}-{j}||{morphic_balance_bound(d, c, j)}"
           for d in range(1, 5) for c in range(4) for j in range(1, 5)]
    out.append(f"anchor-ar3|window||{window_overlap_bound(prefix_matrix(arnoux_rauzy(3), (0, 1, 2)), 3, 2, 9)}")
    # Lemma P: compare the complete properizing images, not only incidence
    # matrices or a shared final letter. Letters and labels here are 0-based.
    for a, image in enumerate(compose_all(selmer4(), (1, 0, 0, 1, 0, 0, 1))):
        out.append(f"selmer-4|proper-image-{a}|1001001|" + ",".join(map(str, image)))
    for shift in (arnoux_rauzy(2), arnoux_rauzy(3), brun3()):
        key = shift.name
        for n in range(MAX_LEN + 1):
            for w in product(range(shift.labels), repeat=n):
                digits = "".join(map(str, w))
                m = prefix_matrix(shift, w)
                out.append(f"{key}|matrix|{digits}|" + ",".join(str(x) for row in m for x in row))
                out.append(f"{key}|first-positive|{digits}|{first_positive_prefix(shift, w)}")
                if is_positive(m):
                    r = cross_ratio_bound(m)
                    out.append(f"{key}|cross-ratio|{digits}|{r.numerator}/{r.denominator}")
                    suffix = positive_suffix_ratio(m)
                    out.append(f"{key}|suffix-ratio|{digits}|{suffix.numerator}/{suffix.denominator}")
                    for c in range(4):
                        out.append(f"{key}|return-overlap-{c}|{digits}|{return_overlap_bound(m, c)}")
                        for window in range(3):
                            out.append(f"{key}|window-overlap-{c}-{window}|{digits}|{window_overlap_bound(m, c, 2, window)}")
                for a in range(shift.size):
                    out.append(f"{key}|image-balance-{a}|{digits}|{image_balance(shift, w, a)}")
        out += [f"{key}|positive-block|{''.join(map(str, w))}|1" for w in positive_blocks(shift, MAX_LEN)]
    for shift in (arnoux_rauzy(3), brun3(), selmer4()):
        for n in range(1, SPECTRAL_LEN + 1):
            for w in product(range(shift.labels), repeat=n):
                out += spectral_lines(shift.name, "".join(map(str, w)), prefix_matrix(shift, w))
    for shift in (brun_unordered(4), selmer4()):
        for n in range(1, PERIODIC_LEN + 1):
            for w in periodic_words(shift, n):
                verdict = periodic_verdict(shift, w, BPA_STATES, BPA_LENGTH)
                out.append(f"{shift.name}|periodic|" + ",".join(map(str, w)) + f"|{verdict}")
    for f in POLYNOMIALS:
        out += polynomial_lines(f)
    shift = brun_unordered(5)
    for n in range(1, BRUN5_LEN + 1):
        for w in periodic_words(shift, n):
            out += spectral_lines(shift.name, ",".join(map(str, w)), prefix_matrix(shift, w))
    for n in range(1, BRUN5_CLASS_LEN + 1):
        classes = brun_full_classes(5, n)
        out.append(f"brun5|classes|{n}|{len(classes)},{sum(is_pip(shift, w) for w in classes)}")
    return out


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__)
        return 2
    mojo = [line for line in Path(argv[1]).read_text(encoding="utf-8").splitlines() if "|" in line]
    oracle = battery()
    if mojo == oracle:
        print(f"OK: {len(oracle)} facts agree between the Mojo kernel and the Python oracle")
        return 0
    only_mojo = sorted(set(mojo) - set(oracle))
    only_oracle = sorted(set(oracle) - set(mojo))
    print(f"cross-language disagreement: {len(only_mojo)} Mojo-only, {len(only_oracle)} oracle-only lines")
    for line in only_mojo[:10]:
        print("  mojo:  ", line)
    for line in only_oracle[:10]:
        print("  oracle:", line)
    if not only_mojo and not only_oracle:
        print("  same facts in a different order")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
