from std.testing import assert_equal, assert_raises
from mojo_smoke.claims import require_claim
from sadic.brun_block import brun_block_certificate, brun_window_certificate, brun_supported

def main() raises:
    for k in range(1,4):
        var r = brun_block_certificate(k)
        assert_equal(r[0],277)
        assert_equal(r[1],54)
        assert_equal(r[2],30)
        assert_equal(r[3],54)
        assert_equal(r[4],[18,53,115][k-1])
        assert_equal(r[5],[0,0,1][k-1])
    with assert_raises():
        _ = brun_block_certificate(0)
    with assert_raises():
        _ = brun_block_certificate(4)
    var w = brun_window_certificate()
    assert_equal(w[0],14)
    assert_equal(w[1],22)
    assert_equal(w[2],3072)
    assert_equal(w[3],3125)
    assert_equal(brun_supported([-1,0,0],1),False)
    assert_equal(brun_supported([1,0,0],0),False)
    assert_equal(brun_supported([-20,1,0],0),True)
    require_claim("BrunBlockRadiusCertificate")
