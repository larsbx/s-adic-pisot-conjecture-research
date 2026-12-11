"""Exhaustive 12-window certificate and shorter-window negative controls."""

from std.testing import assert_equal, assert_true, assert_raises
from mojo_smoke.claims import require_claim, require_contract
from sadic.ar_block_coincidence import block_windows, offset_candidates, length_ratio, window_census, certificate


def main() raises:
    assert_equal(len(block_windows(11)), 48)
    assert_equal(len(block_windows(12)), 64)
    assert_equal(len(offset_candidates()), 1013)
    var ratio = length_ratio()
    assert_equal(ratio.num, 7)
    assert_equal(ratio.den, 3)
    var good = certificate(12)
    var bad = certificate(11)
    var good_total = 0
    var good_fail = 0
    var bad_total = 0
    var bad_fail = 0
    for row in good:
        good_total += row.candidates
        good_fail += row.failures
    for row in bad:
        bad_total += row.candidates
        bad_fail += row.failures
    assert_equal(len(good), 64)
    assert_equal(good_total, 65376)
    assert_equal(good_fail, 0)
    assert_equal(len(bad), 48)
    assert_equal(bad_total, 48456)
    assert_equal(bad_fail, 12)
    var control: List[Int] = [1,2,0,1,2,0,1,2,0,2,1]
    assert_true(window_census(control).failures > 0)
    with assert_raises():
        _ = block_windows(10)
    with assert_raises():
        _ = block_windows(13)
    var invalid: List[Int] = [0,0,0,0,0,0,0,0,0,0,0,0]
    with assert_raises():
        _ = window_census(invalid)
    assert_equal((2*7*4096)//3,19114)
    require_claim("ArBlockUniformWindowCensus")
    require_contract("ArBlockUniformMismatch")
    require_contract("ArBlockFiniteUniformBPA")
    print("AR block uniform coincidence: all assertions passed")
