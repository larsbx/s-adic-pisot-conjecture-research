"""Complete finite-window witness census for 012/021 AR block concatenations.

Only depths 11 and 12 are accepted. The finite arithmetic domain and the
infinite coverage argument are in docs/ar-block-uniform-coincidence-2026-12-11.md.
No arbitrary-depth or geometric-coincidence claim is supplied by this module.
"""
from std.collections import Set
from finite_exact.checked_int import checked_add, checked_mul, checked_sub
from sadic.cocycle import Ratio, prefix_matrix
from sadic.directive import arnoux_rauzy, words_of_length
from sadic.overlap import positive_suffix_ratio
from substitution_dynamics.symmetry import sort_words

# Composition of at most 12 nonerasing AR maps has image length <= 4096.
# Each prefix coordinate lies in 0..4096. A key encodes 3 such digits and
# two alphabet digits; it is < 9 * 4097^3 < 2^40.
comptime PREFIX_CAP = 4096
comptime RADIX = 4097


def _window_key(word: List[Int]) -> Int:
    # A fixed-length word in ternary, at most 12 digits, is injective.
    var key = 0
    for a in word:
        key = 3 * key + a
    return key


def block_windows(depth: Int) raises -> List[List[Int]]:
    if depth != 11 and depth != 12:
        raise Error("certificate supports only depths 11 and 12")
    var seen = Set[Int]()
    var out = List[List[Int]]()
    # Every length-12 window starts at phase 0, 1, or 2 and is contained
    # in at most five whole 3-letter blocks. Enumerate even if redundant.
    for bits in words_of_length(2, 5):
        var whole = List[Int]()
        for bit in bits:
            whole.append(0)
            whole.append(1 if bit == 0 else 2)
            whole.append(2 if bit == 0 else 1)
        for start in range(3):
            var w = List[Int]()
            for i in range(depth):
                w.append(whole[start+i])
            var key = _window_key(w)
            if key not in seen:
                seen.add(key)
                out.append(w^)
    sort_words(out)
    return out^


def offset_candidates() -> List[List[Int]]:
    var out = List[List[Int]]()
    for x in range(-9, 10):
        for y in range(-9, 10):
            for z in range(-9, 10):
                var q = x+y+z
                var neg = max(-x,0)+max(-y,0)+max(-z,0)
                var pos = max(x,0)+max(y,0)+max(z,0)
                if q >= -6 and q <= 6 and ((q >= 0 and neg <= 3) or (q <= 0 and pos <= 3)):
                    out.append([x,y,z])
    return out^


def length_ratio() raises -> Ratio:
    var shift = arnoux_rauzy(3)
    var best = Ratio(1,1)
    var blocks: List[List[Int]] = [[0,1,2],[0,2,1]]
    # Actual initial prefixes of length 1 or 2.
    for block in blocks:
        var partial = List[Int]()
        for k in range(2):
            partial.append(block[k])
            var M = prefix_matrix(shift, partial)
            var lo = Int.MAX
            var hi = 0
            for j in range(3):
                var length = checked_add(checked_add(M[j],M[3+j]),M[6+j])
                lo = min(lo,length)
                hi = max(hi,length)
            if checked_mul(hi,best.den) > checked_mul(lo,best.num):
                best = Ratio(hi,lo)
    # Complete positive block immediately before a partial next block.
    for left in blocks:
        for right in blocks:
            var w = left.copy()
            for k in range(3):
                var r = positive_suffix_ratio(prefix_matrix(shift,w),3)
                if checked_mul(r.num,best.den) > checked_mul(best.num,r.den):
                    best = r^
                if k < 2:
                    w.append(right[k])
    return best^


def _tag_key(x: Int, y: Int, z: Int, label: Int, image: Int) -> Int:
    return ((((x*RADIX+y)*RADIX+z)*3+label)*3+image)


@fieldwise_init
struct WindowResult(Copyable, Movable):
    var word: List[Int]
    var candidates: Int
    var failures: Int
    var top_sum: Int
    var bottom_sum: Int


def window_census(word: List[Int]) raises -> WindowResult:
    var allowed = False
    # Validate labels before the fixed-width key is computed.
    for a in word:
        if a < 0 or a > 2:
            raise Error("non-AR directive label")
    var allowed_windows = block_windows(len(word))
    var key = _window_key(word)
    for w in allowed_windows:
        if _window_key(w) == key:
            allowed = True
            break
    if not allowed:
        raise Error("directive outside the complete window domain")
    var shift = arnoux_rauzy(3)
    var sigma = shift.composite(word)
    var M = sigma.incidence()
    for m in M:
        if m <= 0 or m > PREFIX_CAP:
            raise Error("window matrix not positive or exceeds length cap")
    var prefix = List[List[Int]]()
    var index = Dict[Int,Int]()
    for i in range(3):
        if len(sigma.images[i]) > PREFIX_CAP:
            raise Error("literal image exceeds the fixed certificate cap")
        var coords = List[Int]()
        var p: List[Int] = [0,0,0]
        for r in range(len(sigma.images[i])):
            var a = sigma.images[i][r]
            coords.append(p[0])
            coords.append(p[1])
            coords.append(p[2])
            var k = _tag_key(p[0],p[1],p[2],a,i)
            if k in index:
                raise Error("duplicate full-tag occurrence")
            index[k] = r
            p[a] += 1
        prefix.append(coords^)
    var result = WindowResult(word.copy(),0,0,0,0)
    for v in offset_candidates():
        var z = List[Int]()
        for a in range(3):
            var t = 0
            for b in range(3):
                t = checked_add(t,checked_mul(M[3*a+b],v[b]))
            z.append(t)
        for i in range(3):
            for j in range(3):
                # If positive lengths w are possible, both strict overlap
                # forms must have a positive coefficient. Because their
                # coordinatewise sum is positive this is also sufficient;
                # sufficiency is not needed for conservative coverage.
                var left = False
                var right = False
                for a in range(3):
                    if checked_add(z[a],M[3*a+j]) > 0:
                        left = True
                    if checked_sub(M[3*a+i],z[a]) > 0:
                        right = True
                if not left or not right:
                    continue
                result.candidates = checked_add(result.candidates,1)
                var found = False
                for r in range(len(sigma.images[i])):
                    var a = sigma.images[i][r]
                    var x = checked_sub(prefix[i][3*r],z[0])
                    var y = checked_sub(prefix[i][3*r+1],z[1])
                    var t = checked_sub(prefix[i][3*r+2],z[2])
                    if x < 0 or y < 0 or t < 0 or x > PREFIX_CAP or y > PREFIX_CAP or t > PREFIX_CAP:
                        continue
                    var k = _tag_key(x,y,t,a,j)
                    if k in index:
                        var s = index[k]
                        # Recheck actual occurrence ordinals and full coordinates.
                        if sigma.images[j][s] != a or prefix[j][3*s] != x or prefix[j][3*s+1] != y or prefix[j][3*s+2] != t:
                            raise Error("literal witness index contradiction")
                        result.top_sum = checked_add(result.top_sum,r)
                        result.bottom_sum = checked_add(result.bottom_sum,s)
                        found = True
                        break
                if not found:
                    result.failures = checked_add(result.failures,1)
    return result^


def certificate(depth: Int) raises -> List[WindowResult]:
    var out = List[WindowResult]()
    for word in block_windows(depth):
        out.append(window_census(word))
    return out^
