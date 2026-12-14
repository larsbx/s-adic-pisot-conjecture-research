from std.testing import assert_equal
from mojo_smoke.claims import require_claim
from sadic.brun_spectral import spectral_certificate

def main() raises:
    var r = spectral_certificate()
    var expected: List[Int] = [1,5,1,1,27,831,3,3125,18]
    assert_equal(len(r),len(expected))
    for i in range(len(r)):
        assert_equal(r[i],expected[i])
    require_claim("BrunWindowSpectralClosure")
