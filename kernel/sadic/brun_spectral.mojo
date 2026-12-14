"""Complete projected-column vertex and literal prefix checks for left-Brun B."""
from finite_exact.checked_int import checked_add, checked_sub, checked_mul
from finite_exact.integer_gcd import gcd_int
from sadic.periodic import brun_unordered
from sadic.cocycle import prefix_matrix
from sadic.ar4_dual import _sum
from sadic.ar_mass import _positive_mass_numerator

def spectral_certificate() raises -> List[Int]:
    var shift = brun_unordered(3)
    var word: List[Int] = [0,3,4,0,3,4,0,3,4,0,3,4]
    if not shift.admits(word):
        raise Error("fixed block not admissible")
    var m = prefix_matrix(shift,word)
    var sigma = shift.composite(word)
    var cols = List[List[Int]]()
    for i in range(3):
        var c: List[Int] = [m[i],m[3+i],m[6+i]]
        for x in c:
            if x <= 0:
                raise Error("nonpositive block column")
        cols.append(c^)
    var expected: List[Int] = [60,28,41,41,19,28,28,13,19]
    for i in range(9):
        if m[i] != expected[i]:
            raise Error("incidence mismatch")
    var theta_n = 0
    var theta_d = 1
    var digit_n = 0
    var digit_d = 1
    var op_count = 0
    var prefix_count = 0
    for c in cols:
        var den = _sum(c)
        for a in cols:
            for b in cols:
                var v = List[Int]()
                for i in range(3):
                    v.append(checked_sub(a[i],b[i]))
                var n = _positive_mass_numerator(v,c,den)
                if checked_mul(n,theta_d) > checked_mul(theta_n,den):
                    theta_n = n
                    theta_d = den
                op_count = checked_add(op_count,1)
        for image in sigma.images:
            if len(image) == 0 or image[0] != 0:
                raise Error("missing common initial letter")
            var pre: List[Int] = [0,0,0]
            for a in image:
                var n = _positive_mass_numerator(pre,c,den)
                if checked_mul(n,digit_d) > checked_mul(digit_n,den):
                    digit_n = n
                    digit_d = den
                prefix_count = checked_add(prefix_count,1)
                pre[a] = checked_add(pre[a],1)
    var gt = gcd_int(theta_n,theta_d)
    var gd = gcd_int(digit_n,digit_d)
    theta_n = theta_n // gt
    theta_d = theta_d // gt
    digit_n = digit_n // gd
    digit_d = digit_d // gd
    var qn = 3
    var qd = 1
    for _ in range(5):
        qn = checked_mul(qn,theta_n)
        qd = checked_mul(qd,theta_d)
    var gq = gcd_int(qn,qd)
    return [theta_n,theta_d,digit_n,digit_d,op_count,prefix_count,qn//gq,qd//gq,18]
