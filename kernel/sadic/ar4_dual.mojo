"""Exact AR dual ancestry and a four-letter projected-cone/capture certificate.

Proof bridge: docs/ar4-variable-dual-coincidence-2026-12-11.md.
Generic dimension AR face descent uses integer lengths, half-open slabs and
actual child ordinals. Caps, invalid inputs and overflow refuse the witness.
The finite cone certificate is specialized to 0123/0132 block selections.
"""
from finite_exact.checked_int import checked_add, checked_sub, checked_mul, checked_neg, checked_abs
from finite_exact.integer_gcd import gcd_int
from sadic.cocycle import matmul, prefix_matrix
from sadic.directive import arnoux_rauzy

def _sum(x: List[Int]) raises -> Int:
    var a = 0
    for v in x:
        a = checked_add(a,v)
    return a

def _dot(x: List[Int], y: List[Int]) raises -> Int:
    if len(x) != len(y):
        raise Error("dot dimension mismatch")
    var s = 0
    for i in range(len(x)):
        s = checked_add(s,checked_mul(x[i],y[i]))
    return s

def _matvec(M: List[Int], x: List[Int]) raises -> List[Int]:
    var d = len(x)
    if len(M) != checked_mul(d,d):
        raise Error("matrix dimension mismatch")
    var out = List[Int]()
    for i in range(d):
        var s = 0
        for j in range(d):
            s = checked_add(s,checked_mul(M[i*d+j],x[j]))
        out.append(s)
    return out^

def _projected_numerator(v: List[Int], col: List[Int], den: Int) raises -> Int:
    var total = _sum(v)
    var hi = 0
    for i in range(len(v)):
        hi = max(hi,checked_abs(checked_sub(checked_mul(den,v[i]),checked_mul(total,col[i]))))
    return hi

@fieldwise_init
struct BalanceResult(Copyable, Movable):
    var theta_num: Int
    var theta_den: Int
    var digit_num: Int
    var digit_den: Int
    var operator_cases: Int
    var prefix_cases: Int

def balance_certificate() raises -> BalanceResult:
    var blocks: List[List[Int]] = [[0,1,2,3],[0,1,3,2]]
    var shift = arnoux_rauzy(4)
    var out = BalanceResult(0,1,0,1,0,0)
    for w in blocks:
        var sigma = shift.composite(w)
        var M = prefix_matrix(shift,w)
        for nxt in blocks:
            var MN = matmul(M,prefix_matrix(shift,nxt),4)
            for j in range(4):
                var col = List[Int]()
                for i in range(4):
                    if MN[4*i+j] <= 0:
                        raise Error("frequency cone column must be positive")
                    col.append(MN[4*i+j])
                var den = _sum(col)
                for a in range(4):
                    for b in range(a+1,4):
                        var v = List[Int]()
                        for i in range(4):
                            v.append(1 if i == a or i == b else -1)
                        var n = _projected_numerator(_matvec(M,v),col,den)
                        if checked_mul(n,out.theta_den) > checked_mul(out.theta_num,den):
                            out.theta_num = n
                            out.theta_den = den
                        out.operator_cases = checked_add(out.operator_cases,1)
                for i in range(4):
                    var p: List[Int] = [0,0,0,0]
                    for a in sigma.images[i]:
                        var n = _projected_numerator(p,col,den)
                        if checked_mul(n,out.digit_den) > checked_mul(out.digit_num,den):
                            out.digit_num = n
                            out.digit_den = den
                        out.prefix_cases = checked_add(out.prefix_cases,1)
                        p[a] = checked_add(p[a],1)
    var g = gcd_int(out.theta_num,out.theta_den)
    out.theta_num //= g
    out.theta_den //= g
    g = gcd_int(out.digit_num,out.digit_den)
    out.digit_num //= g
    out.digit_den //= g
    return out^

def ar_length_rows(d: Int, word: List[Int]) raises -> List[List[Int]]:
    if d < 2:
        raise Error("AR alphabet must have at least two letters")
    var rows = List[List[Int]]()
    var row = List[Int]()
    for _ in range(d):
        row.append(1)
    rows.append(row.copy())
    for a in word:
        if a < 0 or a >= d:
            raise Error("invalid AR label")
        var h = row[a]
        for i in range(d):
            if i != a:
                row[i] = checked_add(row[i],h)
        rows.append(row.copy())
    return rows^

def radius_bound(row: List[Int], C: Int) raises -> Int:
    if C < 0 or len(row) < 2:
        raise Error("invalid balance or dimension")
    var lo = Int.MAX
    var hi = 0
    for x in row:
        if x <= 0:
            raise Error("nonpositive length")
        lo = min(lo,x)
        hi = max(hi,x)
    var H = checked_mul(len(row)//2,C)
    var n = checked_add(checked_add(checked_mul(C,lo),hi),checked_mul(H,checked_sub(hi,lo)))
    var q = n//lo
    if n%lo != 0:
        q = checked_add(q,1)
    return checked_add(q,1)

@fieldwise_init
struct Face(Copyable, Movable):
    var coords: List[Int]
    var label: Int

def _ancestor_with_height(word: List[Int], rows: List[List[Int]], x: List[Int], label: Int, height: Int) raises -> Face:
    var coords = x.copy()
    var a = label
    var h = height
    var k = len(word)
    while k > 0:
        var s = word[k-1]
        if h < 0 or h >= rows[k][a]:
            raise Error("outside upper half-open slab")
        # M_s acts by replacing row s by the coordinate sum.
        coords[s] = _sum(coords)
        if a != s and h >= rows[k-1][a]:
            # The second literal child starts after the first letter a.
            h = checked_sub(h,rows[k-1][a])
            coords[a] = checked_sub(coords[a],1)
            a = s
        k -= 1
        if h < 0 or h >= rows[k][a]:
            raise Error("child height outside half-open slab")
    if h != 0 or _sum(coords) != 0:
        raise Error("ancestor outside base hyperplane")
    return Face(coords^,a)

def ar_ancestor(d: Int, word: List[Int], x: List[Int], label: Int) raises -> Face:
    if len(x) != d or label < 0 or label >= d:
        raise Error("invalid face dimension or label")
    var rows = ar_length_rows(d,word)
    var h = _dot(rows[len(word)],x)
    if h < 0 or h >= rows[len(word)][label]:
        raise Error("face outside slab")
    return _ancestor_with_height(word,rows,x,label,h)

def _floor_div(a: Int, b: Int) raises -> Int:
    if b <= 0:
        raise Error("nonpositive divisor")
    if a >= 0:
        return a//b
    var x = checked_neg(a)
    var q = x//b
    if x%b != 0:
        q = checked_add(q,1)
    return checked_neg(q)

def _ceil_div(a: Int, b: Int) raises -> Int:
    return checked_neg(_floor_div(checked_neg(a),b))

@fieldwise_init
struct CaptureResult(Copyable, Movable):
    var faces: Int
    var failures: Int

def capture_cube(d: Int, word: List[Int], center: List[Int], radius: Int, target: Int,
                 grid_cap: Int, face_cap: Int) raises -> CaptureResult:
    if d < 2 or len(center) != d or radius < 0 or target < 0 or target >= d or grid_cap <= 0 or face_cap <= 0:
        raise Error("invalid capture request")
    var rows = ar_length_rows(d,word)
    var row = rows[len(word)].copy()
    var m = 0
    for j in range(1,d):
        if row[j] > row[m]:
            m = j
    var h0 = _dot(row,center)
    if h0 < 0 or h0 >= row[m]:
        raise Error("center must be a face start")
    var width = checked_add(checked_mul(2,radius),1)
    var grid = 1
    for _ in range(d-1):
        grid = checked_mul(grid,width)
        if grid > grid_cap:
            raise Error("grid cap exceeded; inconclusive")
    var axes = List[Int]()
    for j in range(d):
        if j != m:
            axes.append(j)
    var digits = List[Int]()
    for _ in axes:
        digits.append(checked_neg(radius))
    var x = center.copy()
    var out = CaptureResult(0,0)
    var done = False
    while not done:
        var h = 0
        for p in range(len(axes)):
            var j = axes[p]
            x[j] = checked_add(center[j],digits[p])
            h = checked_add(h,checked_mul(row[j],x[j]))
        for j in range(d):
            var lo = max(_ceil_div(checked_neg(h),row[m]),checked_sub(center[m],radius))
            var hi = min(_floor_div(checked_sub(checked_sub(row[j],1),h),row[m]),checked_add(center[m],radius))
            var v = lo
            while v <= hi:
                x[m] = v
                var height = checked_add(h,checked_mul(row[m],v))
                if height < 0 or height >= row[j]:
                    raise Error("enumerated point not in slab")
                out.faces = checked_add(out.faces,1)
                if out.faces > face_cap:
                    raise Error("face cap exceeded; inconclusive")
                var a = _ancestor_with_height(word,rows,x,j,height)
                var equal = a.label == target
                for p in a.coords:
                    if p != 0:
                        equal = False
                if not equal:
                    out.failures = checked_add(out.failures,1)
                if v == hi:
                    break
                v = checked_add(v,1)
        var p = len(axes)
        done = True
        while p > 0:
            p -= 1
            if digits[p] < radius:
                digits[p] = checked_add(digits[p],1)
                done = False
                break
            digits[p] = checked_neg(radius)
    if out.faces == 0:
        raise Error("empty cube certificate")
    return out^

def capture_certificate() raises -> CaptureResult:
    var word = List[Int]()
    for _ in range(8):
        for i in range(4):
            word.append(i)
    var row = ar_length_rows(4,word)
    var center: List[Int] = [267,-361,657,-867]
    return capture_cube(4,word,center,radius_bound(row[32],12),1,1000000,2000000)

def capture_prefix(blocks: List[Int], center: List[Int], target: Int,
                   grid_cap: Int = 1000000, face_cap: Int = 2000000) raises -> CaptureResult:
    """Sufficient-radius capture for a literal nonempty A/B block prefix."""
    var word = List[Int]()
    for b in blocks:
        if b != 0 and b != 1:
            raise Error("invalid A/B block")
        word.append(0)
        word.append(1)
        word.append(2 if b == 0 else 3)
        word.append(3 if b == 0 else 2)
    if len(word) == 0:
        raise Error("empty block prefix")
    var rows = ar_length_rows(4,word)
    return capture_cube(4,word,center,radius_bound(rows[len(word)],12),target,grid_cap,face_cap)
