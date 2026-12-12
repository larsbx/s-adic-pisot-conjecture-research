"""Finite controls for the dimension-independent Lean proof (not its proof).

Use the existing independent literal-prefix oracle and literal incidence
columns rather than reimplementing its hierarchical selected-height map.
"""
from itertools import product

import pytest

from sadic_reference import arnoux_rauzy, brun3, compose_all, incidence
from sadic_reference.ar4_dual import ar_prefix_data, direct_ancestor


def _rank(v, j):
    p = sum(max(a, 0) for a in v)
    n = sum(max(-a, 0) for a in v)
    positive_label = v[j] > 0
    phase = (2 if positive_label else 3) if p > n else (1 if positive_label else 0)
    return 4 * (min(p, n) - int(positive_label)) + phase


def _live(v, j):
    p = any(a > 0 for a in v)
    n = any(a < 0 for a in v)
    return p and (n or v[j] == 0)


def _protected(v, j):
    phase = _rank(v, j) % 4
    if phase in (1, 3):
        return {j}
    return {i for i, a in enumerate(v) if (a < 0 if phase == 2 else a > 0)}


def _mv(m, v):
    return tuple(sum(a * b for a, b in zip(row, v)) for row in m)


def test_rank_literal_occurrences_and_equal_rank_protection():
    # Every literal child, including those not selected by any row. This
    # deliberately checks a larger domain than the actual slab transitions.
    branches = equal_live = 0
    for d in range(2, 6):
        for s, sigma in enumerate(arnoux_rauzy(d).substitutions):
            m = incidence(sigma)
            for v in product(range(-2, 3), repeat=d):
                z = _mv(m, v)
                for j, image in enumerate(sigma):
                    before = _rank(v, j)
                    for r, child in enumerate(image):
                        x = tuple(a - image[:r].count(i) for i, a in enumerate(z))
                        after = _rank(x, child)
                        branches += 1
                        assert after <= before
                        if before == after and _live(v, j):
                            protected = _protected(v, j)
                            assert protected and s not in protected
                            assert protected <= _protected(x, child)
                            equal_live += 1
    assert branches == 160150
    assert equal_live == 68596


def test_materialized_word_occurrence_correspondence():
    checked = 0
    for d in range(2, 8):
        word = (0, 0, *range(1, d), 0)
        images = compose_all(arnoux_rauzy(d), word)
        m = incidence(images)
        for y in product((-1, 0, 1), repeat=d):
            z = _mv(m, y)
            height = sum(z)
            for j, image in enumerate(images):
                if 0 <= height < len(image):
                    expected = (tuple(a-image[:height].count(i)
                                      for i, a in enumerate(z)), image[height])
                    assert direct_ancestor(d, word, y, j) == expected
                    checked += 1
    assert checked == 3764


def test_complete_variable_windows_with_long_unfinished_tail():
    # The theorem itself has no bounded-window assumption. Use the stated
    # sufficient bound in exact arbitrary-precision integer arithmetic.
    counts = []
    for d in range(2, 8):
        windows = []
        for k in range(4*d+4):
            order = tuple((i+k) % d for i in range(d))
            if k % 2:
                order = order[::-1]
            windows.append((order[0],)*(k % 9) + order)
        word = tuple(a for block in windows for a in block) + (0,)*71
        row = ar_prefix_data(d, word)[1][-1]
        checked = 0
        for y in product((-1, 0, 1), repeat=d):
            height = sum(a*b for a, b in zip(row, y))
            for j in range(d):
                if 0 <= height < row[j]:
                    x, label = direct_ancestor(d, word, y, j)
                    assert x == (0,)*d and 0 <= label < d
                    checked += 1
        counts.append(checked)
    assert counts == [4, 18, 65, 230, 775, 2555]


def test_incomplete_window_and_brun_rank_obstructions():
    # Equality at the first-child boundary selects the second literal child.
    assert direct_ancestor(2, (0,), (1,0), 1) == ((1,-1),0)
    assert direct_ancestor(2, (0,), (0,0), 1) == ((0,0),1)
    with pytest.raises(ValueError, match="half-open slab"):
        direct_ancestor(2, (0,), (2,0), 1)
    # Repeating only label 0 is not a complete window. Actual slab ancestry
    # can remain nonzero, even for a unit cube.
    assert direct_ancestor(2, (0,)*40, (1,0), 1) == ((1,-1),0)
    # BST19 beta_1 acts by adding coordinate 1 to coordinate 2.
    # The literal child is the unchanged image of label 0 at height zero.
    sigma = brun3().substitutions[0]
    y, j = (-2,1,0), 0
    z = _mv(incidence(sigma), y)
    h = sum(z)
    assert 0 <= h < len(sigma[j]) and sigma[j][h] == 0
    assert z == (-2,1,1)
    assert (_rank(y,j), _rank(z,0)) == (4,8)
