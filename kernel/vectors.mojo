"""Print the cross-language battery that tools/cross_check.py recomputes with
the Python oracle. One line per fact, `shift|kind|word|value`, words as
digit strings; any disagreement fails closed."""

from sadic.brun_spectral import spectral_certificate as brun_spectral_certificate
from sadic.brun_block import brun_block_certificate, brun_window_certificate
from sadic.ar_mass import mass_certificate, permutation_capture, carrier_certificate, signed_carrier
from sadic.ar4_dual import balance_certificate as ar4_balance, capture_certificate as ar4_capture, capture_prefix
from sadic.ar_block_coincidence import certificate, length_ratio, offset_candidates
from sadic.balance import image_balance
from sadic.cocycle import cross_ratio_bound, first_positive_prefix, is_positive, positive_blocks, prefix_matrix
from sadic.directive import DirectiveShift, arnoux_rauzy, brun3, selmer4, words_of_length
from sadic.overlap import morphic_balance_bound, positive_suffix_ratio, return_overlap_bound, window_overlap_bound
from sadic.periodic import brun_classes, brun_unordered, is_pip, periodic_verdict, periodic_words, primitivity_exponent
from sadic.spectrum import charpoly, disc_zero_count, irreducibility_verdict, pisot_verdict

comptime MAX_LEN = 5
comptime SPECTRAL_LEN = 4
comptime PERIODIC_LEN = 6
comptime BRUN5_LEN = 6
comptime BRUN5_CLASS_LEN = 7
comptime BPA_STATES = 20000
comptime BPA_LENGTH = 2000


def digits(w: List[Int]) -> String:
    var s = String("")
    for x in w:
        s += String(x)
    return s


def joined(m: List[Int]) -> String:
    var s = String("")
    for i in range(len(m)):
        if i > 0:
            s += ","
        s += String(m[i])
    return s


def emit(shift: DirectiveShift) raises:
    var d = shift.size()
    for n in range(MAX_LEN + 1):
        for w in words_of_length(shift.labels(), n):
            var m = prefix_matrix(shift, w)
            var key = shift.name + "|"
            print(key + "matrix|" + digits(w) + "|" + joined(m))
            print(key + "first-positive|" + digits(w) + "|" + String(first_positive_prefix(shift, w)))
            if is_positive(m):
                var r = cross_ratio_bound(m, d)
                print(key + "cross-ratio|" + digits(w) + "|" + String(r.num) + "/" + String(r.den))
                var suffix = positive_suffix_ratio(m, d)
                print(key + "suffix-ratio|" + digits(w) + "|" + String(suffix.num) + "/" + String(suffix.den))
                for c in range(4):
                    print(key + "return-overlap-" + String(c) + "|" + digits(w) + "|" + String(return_overlap_bound(m, d, c)))
                    for window in range(3):
                        print(key + "window-overlap-" + String(c) + "-" + String(window) + "|" + digits(w) + "|" + String(window_overlap_bound(m, d, c, 2, window)))
            for a in range(d):
                print(key + "image-balance-" + String(a) + "|" + digits(w) + "|" + String(image_balance(shift, w, a)))
    for w in positive_blocks(shift, MAX_LEN):
        print(shift.name + "|positive-block|" + digits(w) + "|1")


def emit_spectral(shift: DirectiveShift) raises:
    var d = shift.size()
    for n in range(1, SPECTRAL_LEN + 1):
        for w in words_of_length(shift.labels(), n):
            var m = prefix_matrix(shift, w)
            var key = shift.name + "|"
            var f = charpoly(m, d)
            print(key + "charpoly|" + digits(w) + "|" + joined(f))
            print(key + "primitivity|" + digits(w) + "|" + String(primitivity_exponent(m, d)))
            var irr = irreducibility_verdict(f)
            print(key + "irreducible|" + digits(w) + "|" + String(irr.verdict) + "," + String(irr.witness))
            if irr.verdict == 1:
                print(key + "pisot|" + digits(w) + "|" + String(pisot_verdict(f)))


def emit_polynomial(f: List[Int]) raises:
    """Exact facts on one monic polynomial (coefficients lowest first)."""
    var key = "poly|"
    var irr = irreducibility_verdict(f)
    print(key + "irreducible|" + joined(f) + "|" + String(irr.verdict) + "," + String(irr.witness))
    var disc = String("inc")
    try:
        disc = String(disc_zero_count(f))
    except:
        pass
    print(key + "disc|" + joined(f) + "|" + disc)
    if irr.verdict == 1:
        print(key + "pisot|" + joined(f) + "|" + String(pisot_verdict(f)))


def emit_periodic_spectral(shift: DirectiveShift, max_period: Int) raises:
    """Budget-free facts on the periodic composites: no balanced pairs."""
    var d = shift.size()
    for n in range(1, max_period + 1):
        for w in periodic_words(shift, n):
            var m = prefix_matrix(shift, w)
            var key = shift.name + "|"
            var f = charpoly(m, d)
            print(key + "charpoly|" + joined(w) + "|" + joined(f))
            print(key + "primitivity|" + joined(w) + "|" + String(primitivity_exponent(m, d)))
            var irr = irreducibility_verdict(f)
            print(key + "irreducible|" + joined(w) + "|" + String(irr.verdict) + "," + String(irr.witness))
            if irr.verdict == 1:
                print(key + "pisot|" + joined(w) + "|" + String(pisot_verdict(f)))


def emit_periodic(shift: DirectiveShift) raises:
    for n in range(1, PERIODIC_LEN + 1):
        for w in periodic_words(shift, n):
            print(shift.name + "|periodic|" + joined(w) + "|" + periodic_verdict(shift, w, BPA_STATES, BPA_LENGTH))


def main() raises:
    for k in range(1,4):
        print("brun-block|radius|" + String(k) + "|" + joined(brun_block_certificate(k)))
    print("brun-block|window||" + joined(brun_window_certificate()))
    print("brun-block|spectral||" + joined(brun_spectral_certificate()))
    for d in range(2,7):
        var r = mass_certificate(d)
        print("ar-mass|cone|" + String(d) + "|" + String(r.theta_num) + "/" + String(r.theta_den) + "," + String(r.digit_num) + "/" + String(r.digit_den) + "," + String(r.operator_cases) + "," + String(r.prefix_cases) + "," + String(r.balance))
    var perm = permutation_capture([0,1,2,3,3,2,1,0,2,0,1,3,1,3,0,2,0,1,2,3,3,2,1,0,2,0,1,3,1,3,0,2,0,1,2,3],[88,-302,-119,537],1)
    print("ar-mass|capture|012332102013130201233210201313020123|" + String(perm.radius) + "," + String(perm.faces) + "," + String(perm.failures))
    var car = carrier_certificate()
    print("ar-mass|carrier|radius10|" + String(car.states) + "," + String(car.orbits) + "," + String(car.edges) + "," + joined(car.strict_counts))
    for d in range(4,6):
        var sk = signed_carrier(d)
        print("ar-mass|signed-carrier|" + String(d) + "|" + String(sk.states) + "," + String(sk.orbits) + "," + String(sk.edges) + "," + joined(sk.strict_counts))
    var ar4b = ar4_balance()
    print("ar4-dual|balance||" + String(ar4b.theta_num) + "/" + String(ar4b.theta_den) + "," + String(ar4b.digit_num) + "/" + String(ar4b.digit_den) + "," + String(ar4b.operator_cases) + "," + String(ar4b.prefix_cases))
    var ar4c = ar4_capture()
    print("ar4-dual|capture||" + String(ar4c.faces) + "," + String(ar4c.failures))
    var mixed = capture_prefix([0,0,0,0,0,0,0,1], [-430,563,-603,291], 2)
    print("ar4-dual|prefix|AAAAAAAB|" + String(mixed.faces) + "," + String(mixed.failures))
    var variable = capture_prefix([0,1,0,1,0,1,0,1,0], [217,506,494,-2028], 0)
    print("ar4-dual|prefix|ABABABABA|" + String(variable.faces) + "," + String(variable.failures))
    var ar_ratio = length_ratio()
    print("ar-block|ratio||" + String(ar_ratio.num) + "/" + String(ar_ratio.den))
    print("ar-block|offsets||" + String(len(offset_candidates())))
    for depth in [11,12]:
        for row in certificate(depth):
            print("ar-block|window-" + String(depth) + "|" + digits(row.word) + "|" + String(row.candidates) + "," + String(row.failures) + "," + String(row.top_sum) + "," + String(row.bottom_sum))
    for d in range(1, 5):
        for c in range(4):
            for j in range(1, 5):
                print("balance|morphic-" + String(d) + "-" + String(c) + "-" + String(j) + "||" + String(morphic_balance_bound(d, c, j)))
    var anchor_word: List[Int] = [0, 1, 2]
    print("anchor-ar3|window||" + String(window_overlap_bound(prefix_matrix(arnoux_rauzy(3), anchor_word), 3, 3, 2, 9)))
    # Lemma P: complete images for the right-proper block baabaab (0-based).
    var proper_word: List[Int] = [1, 0, 0, 1, 0, 0, 1]
    var proper_sigma = selmer4().composite(proper_word)
    for a in range(4):
        print("selmer-4|proper-image-" + String(a) + "|1001001|" + joined(proper_sigma.images[a]))
    emit(arnoux_rauzy(2))
    emit(arnoux_rauzy(3))
    emit(brun3())
    emit_spectral(arnoux_rauzy(3))
    emit_spectral(brun3())
    emit_spectral(selmer4())
    emit_periodic(brun_unordered(4))
    emit_periodic(selmer4())
    # the polynomial battery: a reducible quintic and sextic refuted only by
    # the factor search, z^4 + 1 (zeros on the circle), irreducible quartics,
    # and a sextic whose Schur-Cohn recursion overflows 64 bits
    var polys: List[List[Int]] = [
        [-1, 5, -10, 10, -6, 1],
        [1, 0, 0, 0, 1],
        [1, -4, 6, -5, 1],
        [-1, -1, -1, -1, 1],
        [1, 1, 1, -1, -1, -1, 1],
        [1, -6, 16, -24, 20, -9, 1],
    ]
    for f in polys:
        emit_polynomial(f)
    emit_periodic_spectral(brun_unordered(5), BRUN5_LEN)
    # brun_witness `pip`: classes using every letter, and the PIP ones
    var brun5 = brun_unordered(5)
    for n in range(1, BRUN5_CLASS_LEN + 1):
        var classes = brun_classes(5, n)
        var kept = 0
        for w in classes:
            if is_pip(brun5, w):
                kept += 1
        print("brun5|classes|" + String(n) + "|" + String(len(classes)) + "," + String(kept))
