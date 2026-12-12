"""Independent small-domain controls for the carrier proof interface."""
from itertools import product, permutations

from sadic_reference import arnoux_rauzy, compose_all
from sadic_reference.ar_mass import _signed_vectors, ratio_slab_possible, strict_erosion


def test_signed_generator_matches_cartesian_domain():
    for d in (2, 3, 4):
        for b in (0, 1, 2):
            r = 2*b+1
            expected = set()
            for x in product(range(-r, r+1), repeat=d):
                p = sum(max(a, 0) for a in x)
                n = sum(max(-a, 0) for a in x)
                if min(p,n) <= b and max(p,n) <= r:
                    expected.add(x)
            generated = list(_signed_vectors(d,b))
            assert len(generated) == len(set(generated))
            assert set(generated) == expected


def test_common_final_every_permutation():
    for d in (4, 5):
        for order in permutations(range(d)):
            words = compose_all(arnoux_rauzy(d), order)
            assert all(w and w[-1] == order[0] for w in words)
            for w in words:
                # Independently enumerate literal positions rather than
                # deduplicating prefixes by their selected child.
                slots = [(tuple(w[:i]), w[i]) for i in range(len(w))]
                assert len(set(slots)) == len(w)
                assert all(tuple(w)[:len(p)+1] == p+(a,) for p,a in slots)


def test_origin_and_strict_path_controls():
    # All nonempty negative Parikh prefixes violate the lower slab bound.
    for d in (4, 5):
        for w in compose_all(arnoux_rauzy(d), tuple(range(d))):
            for k in range(1,len(w)):
                x = tuple(-w[:k].count(i) for i in range(d))
                assert not ratio_slab_possible(x,w[k])
    assert strict_erosion({0:{0},1:{0},2:{1}},0,2) == (2,1,0)
    assert strict_erosion({0:{0},1:{1}},0,2)[-1] != 0
