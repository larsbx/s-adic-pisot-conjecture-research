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


def test_mixed_cube_and_caps():
    from sadic_reference.ar4_dual import capture_prefix
    assert capture_prefix("AAAAAAAB", (-430,563,-603,291), 2) == (37,1085412,0)
    assert capture_prefix("ABABABABA", (217,506,494,-2028), 0) == (37,1085387,0)
    import pytest
    for kwargs in ({"grid_cap":1}, {"face_cap":1}):
        with pytest.raises(ValueError):
            capture_prefix("AAAAAAAB", (-430,563,-603,291), 2, **kwargs)
    with pytest.raises(ValueError):
        capture_prefix("AX", (0,0,0,0), 0)


def test_variable_window_correspondence():
    from itertools import product
    from sadic_reference.ar4_dual import partition_ancestor, _slab_faces
    w = (0,1,2,3,0,1,3,2)
    row = ar_prefix_data(4,w)[1][-1]
    for y,j in _slab_faces(row,(0,0,0,0),2):
        expected = direct_ancestor(4,w,y,j)
        for cuts in ((0,8),(0,4,8),(0,1,5,8),tuple(range(9))):
            assert partition_ancestor(4,w,y,j,cuts) == expected
    import pytest
    for cuts in ((0,4,4,8),(1,8),(0,7),(0,9,8)):
        with pytest.raises(ValueError):
            partition_ancestor(4,w,(0,0,0,0),0,cuts)


def test_prefix_catalogue_is_complete_and_bound_to_native_test():
    from pathlib import Path
    from itertools import product
    root = Path(__file__).resolve().parents[1]
    rows = (root / "tests/data/ar4-prefix8-candidates.txt").read_text().splitlines()
    native = (root / "kernel/tests/test_ar4_prefix8.mojo").read_text()
    words = []
    for row in rows:
        w, r_tag, r, c_tag, a,b,c,d, t_tag,target,n_tag,count = row.split()
        assert (r_tag,c_tag,t_tag,n_tag) == ("R","center","target","count")
        words.append(w)
        word = tuple(x for k in w for x in ((0,1,2,3) if k=="A" else (0,1,3,2)))
        assert int(r) == radius_bound(ar_prefix_data(4,word)[1][-1],12)
        digits = ",".join("0" if k=="A" else "1" for k in w)
        assert native.count(f"    check([{digits}], [{a},{b},{c},{d}], {target}, {count})") == 1
    assert set(words) == {"A"+"".join(xs) for xs in product("AB",repeat=7)}
    assert len(words) == 128
    assert native.count("    check([") == 128
