"""Exact fixed Brun block certificate; all literal prefixes regenerated."""
from finite_exact.checked_int import checked_add, checked_sub, checked_mul
from sadic.periodic import brun_unordered
from sadic.cocycle import prefix_matrix
from sadic.ar4_dual import _matvec

def brun_supported(a: List[Int], i: Int) raises -> Bool:
    if len(a) != 3 or i < 0 or i >= 3:
        raise Error("invalid Brun face")
    var pos = False
    var neg = False
    for v in a:
        pos = pos or v > 0
        neg = neg or v < 0
    return (pos and neg) or (not neg and a[i] == 0)

def brun_block_certificate(k: Int) raises -> List[Int]:
    if k < 1 or k > 3:
        raise Error("small cube must be 1..3")
    var shift = brun_unordered(3)
    var w: List[Int] = [0,3,4,0,3,4,0,3,4,0,3,4]
    if not shift.admits(w):
        raise Error("invalid fixed Brun block")
    var m = prefix_matrix(shift,w)
    var expected: List[Int] = [60,28,41,41,19,28,28,13,19]
    for q in range(9):
        if m[q] != expected[q]:
            raise Error("fixed block incidence mismatch")
    var sigma = shift.composite(w)
    var out: List[Int] = [0,0,0,0,0,0]
    for img in sigma.images:
        var p: List[Int] = [0,0,0]
        for i in img:
            out[0] = checked_add(out[0],1)
            out[1] = max(out[1],abs(checked_sub(checked_mul(28,p[0]),checked_mul(41,p[1]))))
            out[2] = max(out[2],abs(checked_sub(checked_mul(13,p[0]),checked_mul(28,p[2]))))
            out[3] = max(out[3],abs(checked_sub(checked_mul(28,p[1]),checked_mul(41,p[2]))))
            for x in range(-k,k+1):
                for y in range(-k,k+1):
                    for z in range(-k,k+1):
                        var a = _matvec(m,[x,y,z])
                        for j in range(3):
                            a[j] = checked_sub(a[j],p[j])
                        if brun_supported(a,i):
                            out[4] = checked_add(out[4],1)
                            for v in a:
                                out[5] = max(out[5],abs(v))
            p[i] = checked_add(p[i],1)
    return out^

def brun_window_certificate() raises -> List[Int]:
    var shift = brun_unordered(3)
    var accepted = 0
    for position in range(6):
        for gap in range(6):
            var w = List[Int]()
            for t in range(6):
                if t == position:
                    w.append(gap)
                else:
                    for _ in range(4):
                        w.append(0)
                        w.append(3)
                        w.append(4)
            if shift.admits(w):
                accepted = checked_add(accepted,1)
    return [accepted,checked_sub(36,accepted),3072,3125]
