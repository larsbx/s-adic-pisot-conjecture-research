"""Exact projected-cone and complete four-letter dual-face certificates."""
from fractions import Fraction
from sadic_reference.ar4_dual import (
    balance_certificate, capture_certificate, radius_bound,
    direct_ancestor, ar_prefix_data, projective_bound,
)

def test_projected_cone_certificate():
    theta, digit, operator_cases, prefix_cases = balance_certificate()
    assert theta == Fraction(27,40)
    assert digit == Fraction(193,208)
    assert operator_cases == 96
    assert prefix_cases == 784
    assert 4*digit/(1-theta) == Fraction(1930,169) < 12

def test_complete_dual_capture():
    rows = ar_prefix_data(4, (0,1,2,3)*8)[1]
    assert rows[-1] == (1439975216,1335666256,1134604271,747044834)
    assert projective_bound(rows[-1], 12) == Fraction(98667308,2726441)
    assert radius_bound(rows[-1], 12) == 38
    c = capture_certificate()
    assert c == (1172674,0)

def test_dual_half_open_and_negative():
    assert direct_ancestor(4, (), (0,0,0,0), 2) == ((0,0,0,0),2)
    for y in ((-1,0,0,0),(1,0,0,0)):
        try:
            direct_ancestor(4, (), y, 0)
        except ValueError:
            pass
        else:
            raise AssertionError("nonface accepted")
    origins = [direct_ancestor(4, (0,1,2,3)*8, (0,0,0,0), j) for j in range(4)]
    assert origins == [((0,0,0,0), j) for j in range(4)]
    assert sum(a != ((0,0,0,0),1) for a in origins) == 3
