"""Check all relative permutation pairs, and a cylinder beyond A/B."""
from std.testing import assert_equal, assert_raises
from mojo_smoke.claims import require_claim, require_contract
from sadic.ar_mass import mass_certificate, permutation_capture, carrier_certificate, ratio_slab_possible, strict_erosion, signed_carrier

def check(d: Int, tn: Int, td: Int, dn: Int, dd: Int, ops: Int, prefixes: Int, C: Int) raises:
    var r = mass_certificate(d)
    assert_equal(r.theta_num, tn)
    assert_equal(r.theta_den, td)
    assert_equal(r.digit_num, dn)
    assert_equal(r.digit_den, dd)
    assert_equal(r.operator_cases, ops)
    assert_equal(r.prefix_cases, prefixes)
    assert_equal(r.balance, C)

def check_counts(actual: List[Int], expected: List[Int]) raises:
    assert_equal(len(actual),len(expected))
    for i in range(len(expected)):
        assert_equal(actual[i],expected[i])

def main() raises:
    check(2,3,7,5,8,4,20,4)
    check(3,3,5,37,44,54,306,8)
    check(4,41,57,75,68,576,4704,15)
    check(5,119,143,1165,904,6000,77400,30)
    check(6,2595,2923,1051,716,64800,1386720,52)
    with assert_raises():
        _ = mass_certificate(7)
    var w: List[Int] = [0,1,2,3,3,2,1,0,2,0,1,3,1,3,0,2,0,1,2,3,3,2,1,0,2,0,1,3,1,3,0,2,0,1,2,3]
    var r = permutation_capture(w,[88,-302,-119,537],1)
    assert_equal(r.radius,44)
    assert_equal(r.faces,1815738)
    assert_equal(r.failures,0)
    with assert_raises():
        _ = permutation_capture([0,0,1,2],[0,0,0,0],0)
    with assert_raises():
        _ = permutation_capture(w,[88,-302,-119,537],1,1000000,1)
    with assert_raises():
        _ = permutation_capture(w,[88,-302,-119,537],1,1,2000000)
    var car = carrier_certificate()
    assert_equal(car.states,330384)
    assert_equal(car.orbits,15202)
    assert_equal(car.edges,166332)
    check_counts(car.strict_counts,[15201,10461,10247,10195,10026,9041,4753,173,0])
    assert_equal(ratio_slab_possible([0,0,0,0],0),True)
    assert_equal(ratio_slab_possible([-1,0,0,0],0),False)
    assert_equal(ratio_slab_possible([1,0,0,0],0),False)
    check_counts(strict_erosion([True,True,True],[0,1,2],[0,2,0],0,3),[2,1,0,0])
    check_counts(strict_erosion([True,True],[0,1],[0,1],0,3),[1,1,1,1])
    with assert_raises():
        _ = strict_erosion([True,True],[0,1],[1,0],0,3)
    var d4 = signed_carrier(4)
    assert_equal(d4.states,16976)
    assert_equal(d4.orbits,869)
    assert_equal(d4.edges,7362)
    check_counts(d4.strict_counts,[868,553,537,489,354,69,0,0,0,0])
    var d5 = signed_carrier(5)
    assert_equal(d5.states,2429225)
    assert_equal(d5.orbits,26805)
    assert_equal(d5.edges,892409)
    check_counts(d5.strict_counts,[26804,14528,14356,14324,14240,13900,12004,5111,362,0])
    require_claim("AR45SignedCarrierCertificate")
    require_contract("AR5PermutationGeometricFiniteness")
    require_claim("AR4PermutationCarrierCertificate")
    require_contract("AR4PermutationGeometricFiniteness")
    require_claim("ARPermutationMassCertificate")
    require_claim("AR4PermutationCylinderCertificate")
    require_contract("ARCompleteWindowBalance")
    print("Permutation mass cones d=2..6 and mixed four-letter cylinder passed")
    print("d=4 carrier radius-10: 330384 states, 15202 orbits, 166332 arcs; no strict 8-edge path")
    print("d=4 signed carrier: 16976 states, 869 orbits, 7362 arcs; no strict 6-edge path")
    print("d=5 signed carrier: 2429225 states, 26805 orbits, 892409 arcs; no strict 9-edge path")
