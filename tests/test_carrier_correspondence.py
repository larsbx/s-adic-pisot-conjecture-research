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


def test_relabel_both_literal_edge_endpoints():
    """Independent matrix/literal-prefix and orbit checks over all AR4/AR5 blocks."""
    from sadic_reference import incidence
    from sadic_reference.ar_mass import _orbit, _small_mass

    # Asymmetric coordinates and repeated values guard the distinguished label.
    for d, budget in ((4, 4), (5, 8)):
        standard = tuple(range(d))
        images = compose_all(arnoux_rauzy(d), standard)
        matrix = incidence(images)
        # Include zero, signed vectors and both slab-filter boundary cases.
        vectors = [(0,) * d, (1, -1) + (0,) * (d-2),
                   (2, -2, 1, -1) + (0,) * (d-4),
                   (1,) + (0,) * (d-1), (-1,) + (0,) * (d-1)]
        for order in permutations(standard):
            p = dict(enumerate(order))  # relabel standard to this literal block
            relabeled = compose_all(arnoux_rauzy(d), order)
            m2 = incidence(relabeled)
            for j in standard:
                assert tuple(p[i] for i in images[j]) == relabeled[p[j]]
            def reindex(x):
                out = [0] * d
                for i in standard:
                    out[p[i]] = x[i]
                return tuple(out)
            for x in vectors:
                xx = reindex(x)
                z = tuple(sum(a*b for a,b in zip(row,x)) for row in matrix)
                zz = tuple(sum(a*b for a,b in zip(row,xx)) for row in m2)
                assert zz == reindex(z)
                for j in standard:
                    assert _orbit(x,j) == _orbit(xx,p[j])
                    assert ratio_slab_possible(x,j) == ratio_slab_possible(xx,p[j])
                    for k,i in enumerate(images[j]):
                        pre = images[j][:k]
                        pre2 = relabeled[p[j]][:k]
                        y = tuple(a-pre.count(aid) for aid,a in enumerate(z))
                        yy = tuple(a-pre2.count(aid) for aid,a in enumerate(zz))
                        assert yy == reindex(y)
                        assert _orbit(y,i) == _orbit(yy,p[i])
                        assert _small_mass(y,budget) == _small_mass(yy,budget)
                        assert ratio_slab_possible(y,i) == ratio_slab_possible(yy,p[i])
