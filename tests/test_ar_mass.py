"""Exact signed-mass cone bounds and a four-permutation cylinder."""
from fractions import Fraction
from itertools import permutations

import pytest

from sadic_reference.ar_mass import mass_certificate, permutation_capture

EXPECTED = (
    (2, Fraction(3,7), Fraction(5,8), 4, 20, 4),
    (3, Fraction(3,5), Fraction(37,44), 54, 306, 8),
    (4, Fraction(41,57), Fraction(75,68), 576,4704,15),
    (5, Fraction(119,143), Fraction(1165,904),6000,77400,30),
    (6, Fraction(2595,2923), Fraction(1051,716),64800,1386720,52),
)


@pytest.mark.parametrize("d,theta,digit,ops,prefixes,C", EXPECTED)
def test_perm_mass_certificate(d,theta,digit,ops,prefixes,C):
    assert mass_certificate(d) == (theta,digit,ops,prefixes,C)


def test_bounds_and_capture():
    for d in (1,7):
        with pytest.raises(ValueError):
            mass_certificate(d)
    w = tuple(map(int,"012332102013130201233210201313020123"))
    assert permutation_capture(w, (88,-302,-119,537),1) == (44,1815738,0)
    with pytest.raises(ValueError):
        permutation_capture((0,0,1,2), (0,0,0,0),0)
    with pytest.raises(ValueError):
        permutation_capture(w, (88,-302,-119,537),1,face_cap=1)
    with pytest.raises(ValueError):
        permutation_capture(w, (88,-302,-119,537),1,grid_cap=1)


def test_complete_four_letter_carrier():
    from sadic_reference.ar_mass import carrier_certificate, ratio_slab_possible
    assert carrier_certificate() == (330384,15202,166332,(15201,10461,10247,10195,10026,9041,4753,173,0))
    assert ratio_slab_possible((0,0,0,0),0)
    assert not ratio_slab_possible((-1,0,0,0),0)
    assert not ratio_slab_possible((1,0,0,0),0)  # right boundary


def test_strict_erosion_controls():
    from sadic_reference.ar_mass import strict_erosion
    assert strict_erosion({0:{0},1:{2},2:{0}},0,3) == (2,1,0,0)
    assert strict_erosion({0:{0},1:{1}},0,3) == (1,1,1,1)
    with pytest.raises(ValueError):
        strict_erosion({0:{1},1:{0}},0,3)
    with pytest.raises(ValueError):
        strict_erosion({0:{0},1:{2}},0,3)


@pytest.mark.parametrize("d,expected", [
    (4,(16976,869,7362,(868,553,537,489,354,69,0,0,0,0))),
    (5,(2429225,26805,892409,(26804,14528,14356,14324,14240,13900,12004,5111,362,0))),
])
def test_signed_mass_carrier(d,expected):
    from sadic_reference.ar_mass import signed_carrier
    assert signed_carrier(d) == expected
