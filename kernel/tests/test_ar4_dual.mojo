"""Complete finite cone certificate; exact half-open dual capture."""
from std.testing import assert_equal, assert_true, assert_raises
from mojo_smoke.claims import require_claim, require_contract
from sadic.ar4_dual import balance_certificate, capture_certificate, ar_length_rows, radius_bound, ar_ancestor, capture_cube, capture_prefix

def main() raises:
    var b = balance_certificate()
    assert_equal(b.theta_num,27)
    assert_equal(b.theta_den,40)
    assert_equal(b.digit_num,193)
    assert_equal(b.digit_den,208)
    assert_equal(b.operator_cases,96)
    assert_equal(b.prefix_cases,784)
    var word = List[Int]()
    for _ in range(8):
        for a in range(4):
            word.append(a)
    var rows = ar_length_rows(4,word)
    assert_equal(rows[32][0],1439975216)
    assert_equal(rows[32][1],1335666256)
    assert_equal(rows[32][2],1134604271)
    assert_equal(rows[32][3],747044834)
    assert_equal(radius_bound(rows[32],12),38)
    var c = capture_certificate()
    assert_equal(c.faces,1172674)
    assert_equal(c.failures,0)
    var origin: List[Int] = [0,0,0,0]
    var a = ar_ancestor(4, List[Int](), origin, 2)
    assert_equal(a.label,2)
    var wrong = capture_cube(4,word,origin,0,1,100,100)
    assert_equal(wrong.faces,4)
    assert_equal(wrong.failures,3)
    var invalid: List[Int] = [1,0,0,0]
    with assert_raises():
        _ = ar_ancestor(4,List[Int](),invalid,0)
    with assert_raises():
        _ = capture_cube(4,word,origin,38,1,100,100)
    var mixed = capture_prefix([0,0,0,0,0,0,0,1], [-430,563,-603,291], 2)
    assert_equal(mixed.faces,1085412)
    assert_equal(mixed.failures,0)
    var variable = capture_prefix([0,1,0,1,0,1,0,1,0], [217,506,494,-2028], 0)
    assert_equal(variable.faces,1085387)
    assert_equal(variable.failures,0)
    with assert_raises():
        _ = capture_prefix([0,2], origin, 0)
    require_claim("AR4ProjectedConeCertificate")
    require_claim("AR4DualCubeCertificate")
    require_contract("AR4GeometricCoincidence")
    print("AR4 dual cube and projected cone: complete exact checks passed")
