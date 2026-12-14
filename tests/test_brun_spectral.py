from sadic_reference.brun_spectral import spectral_certificate

def test_projected_bracket():
    assert spectral_certificate() == (1,5,1,1,27,831,3,3125,18)

def test_controls():
    from sadic_reference.brun_spectral import projected_mass
    # Nonnegative prefix displacement and arbitrary signed column difference.
    assert projected_mass((0,0,0),(60,41,28)) == 0
    assert projected_mass((1,-1,0),(60,41,28)) == 1
    # The q=1/5 bound cannot be tightened to 1/6.
    assert projected_mass((32,22,15),(28,19,13)) == __import__('fractions').Fraction(1,5)

def test_mirror_and_admissible_seams():
    from fractions import Fraction
    from sadic_reference.brun_spectral import projected_mass
    # Same incidence, different literal prefix order: D=1 does not transfer.
    mirror=[(0,),(1,),(2,)]
    for i,j in ((0,1),(1,2),(2,0))*4:
        mirror[j]=mirror[j]+mirror[i]
    cols=[tuple(w.count(i) for i in range(3)) for w in mirror]
    assert cols==[(60,41,28),(28,19,13),(41,28,19)]
    assert max(projected_mass(tuple(w[:k].count(i) for i in range(3)),c)
               for w in mirror for k in range(len(w)) for c in cols)==Fraction(16,15)
    assert [w[0] for w in mirror]==[0,1,2]
    from sadic_reference.periodic import brun_unordered
    shift=brun_unordered(3)
    b=(0,3,4)*4
    windows=[b*5+(0,),b*5+(4,)]
    for a in windows:
        for c in windows:
            assert shift.admits_somewhere(a+c)
    assert not shift.admits_somewhere(b*5+(1,)+b*5)
