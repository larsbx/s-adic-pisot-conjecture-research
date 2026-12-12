"""Exact projected positive-mass contraction of complete right-AR blocks."""
from finite_exact.checked_int import checked_add, checked_sub, checked_mul
from finite_exact.integer_gcd import gcd_int
from substitution_dynamics.symmetry import permutations
from substitution_dynamics.substitution import Substitution
from sadic.directive import arnoux_rauzy
from sadic.cocycle import prefix_matrix, matmul
from sadic.ar4_dual import _sum, _matvec, ar_length_rows, radius_bound, capture_cube

@fieldwise_init
struct MassResult(Copyable, Movable):
    var theta_num: Int
    var theta_den: Int
    var digit_num: Int
    var digit_den: Int
    var operator_cases: Int
    var prefix_cases: Int
    var balance: Int

def _positive_mass_numerator(v: List[Int], col: List[Int], den: Int) raises -> Int:
    var total = _sum(v)
    var mass = 0
    for i in range(len(v)):
        var n = checked_sub(checked_mul(den,v[i]),checked_mul(total,col[i]))
        mass = checked_add(mass,max(0,n))
    return mass

def mass_certificate(d: Int) raises -> MassResult:
    """Complete relative-permutation cone domain; normalize the first block."""
    if d < 2 or d > 6:
        raise Error("permutation enumeration restricted to dimension 2..6")
    var standard = List[Int]()
    for i in range(d):
        standard.append(i)
    var shift = arnoux_rauzy(d)
    var M = prefix_matrix(shift,standard)
    var sigma = shift.composite(standard)
    var swaps = List[List[Int]]()
    for i in range(d):
        for j in range(i+1,d):
            var v = List[Int]()
            for k in range(d):
                v.append(1 if k == i else (-1 if k == j else 0))
            swaps.append(_matvec(M,v))
    var prefixes = List[List[Int]]()
    for img in sigma.images:
        var p = List[Int]()
        for _ in range(d):
            p.append(0)
        for a in img:
            prefixes.append(p.copy())
            p[a] = checked_add(p[a],1)
    var out = MassResult(0,1,0,1,0,0,0)
    for nxt in permutations(d):
        var MN = matmul(M,prefix_matrix(shift,nxt),d)
        for j in range(d):
            var col = List[Int]()
            for i in range(d):
                if MN[i*d+j] <= 0:
                    raise Error("frequency cone must be positive")
                col.append(MN[i*d+j])
            var den = _sum(col)
            for v in swaps:
                var n = _positive_mass_numerator(v,col,den)
                if checked_mul(n,out.theta_den) > checked_mul(out.theta_num,den):
                    out.theta_num = n
                    out.theta_den = den
                out.operator_cases = checked_add(out.operator_cases,1)
            for p in prefixes:
                var n = _positive_mass_numerator(p,col,den)
                if checked_mul(n,out.digit_den) > checked_mul(out.digit_num,den):
                    out.digit_num = n
                    out.digit_den = den
                out.prefix_cases = checked_add(out.prefix_cases,1)
    if out.theta_num >= out.theta_den:
        raise Error("no strict mass contraction certificate")
    var g = gcd_int(out.theta_num,out.theta_den)
    out.theta_num //= g
    out.theta_den //= g
    g = gcd_int(out.digit_num,out.digit_den)
    out.digit_num //= g
    out.digit_den //= g
    # Coordinate discrepancy is integer, so the floor is sufficient.
    var upper = checked_mul(checked_mul(4,out.digit_num),out.theta_den)
    var denom = checked_mul(out.digit_den,checked_sub(out.theta_den,out.theta_num))
    out.balance = upper//denom
    return out^

@fieldwise_init
struct PermutationCapture(Copyable, Movable):
    var radius: Int
    var faces: Int
    var failures: Int

def permutation_capture(word: List[Int], center: List[Int], target: Int,
                        grid_cap: Int = 1000000, face_cap: Int = 2000000) raises -> PermutationCapture:
    if len(word) == 0 or len(word)%4 != 0:
        raise Error("expected nonempty full permutation blocks")
    for k in range(0,len(word),4):
        var seen: List[Bool] = [False,False,False,False]
        for j in range(k,k+4):
            var a = word[j]
            if a < 0 or a >= 4:
                raise Error("invalid letter")
            if seen[a]:
                raise Error("duplicate letter in block")
            seen[a] = True
    var b = mass_certificate(4)
    var rows = ar_length_rows(4,word)
    var R = radius_bound(rows[len(word)],b.balance)
    var result = capture_cube(4,word,center,R,target,grid_cap,face_cap)
    return PermutationCapture(R,result.faces,result.failures)

def ratio_slab_possible(x: List[Int], j: Int) raises -> Bool:
    if len(x) < 2 or j < 0 or j >= len(x):
        raise Error("invalid labelled face")
    var P = 0
    var N = 0
    for a in x:
        if a >= 0:
            P = checked_add(P,a)
        else:
            N = checked_sub(N,a)
    if checked_mul(2,P) < N:
        return False
    # Strict upper endpoint: use the actual difference x - e_j.
    var q = x.copy()
    q[j] = checked_sub(q[j],1)
    P = 0
    N = 0
    for a in q:
        if a >= 0:
            P = checked_add(P,a)
        else:
            N = checked_sub(N,a)
    return P < checked_mul(2,N)

def _orbit_index(x: List[Int], j: Int) raises -> Int:
    # Distinguished label coordinate, then sorted remaining coordinates.
    # All coordinates are in [-10,10]; fixed radix 21 is injective.
    var tail = List[Int]()
    for k in range(4):
        if k != j:
            tail.append(x[k])
    for a in range(1,3):
        var b = a
        while b > 0 and tail[b] < tail[b-1]:
            var t = tail[b]
            tail[b] = tail[b-1]
            tail[b-1] = t
            b -= 1
    var idx = checked_add(x[j],10)
    for a in tail:
        idx = checked_add(checked_mul(21,idx),checked_add(a,10))
    return idx

@fieldwise_init
struct CarrierResult(Copyable, Movable):
    var states: Int
    var orbits: Int
    var edges: Int
    var strict_counts: List[Int]

def carrier_certificate() raises -> CarrierResult:
    """Complete overapproximation of every four-letter permutation block.

    Edges use actual proper prefix Parikh vectors, and only necessary slab
    conditions. Orbit quotient may add paths; excluding all strict paths in
    it is sound. The radius is justified separately by the mass recurrence.
    """
    var shift = arnoux_rauzy(4)
    var word: List[Int] = [0,1,2,3]
    var sigma = shift.composite(word)
    var M = prefix_matrix(shift,word)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                if M[4*i+j] <= 0 or M[4*i+j] > 2*M[4*i+k]:
                    raise Error("row ratio bound failed")
    var size = 194481 # 21^4
    var seen = List[Bool](length=size,fill=False)
    var from_edges = List[Int]()
    var to_edges = List[Int]()
    var states = 0
    var orbits = 0
    var zero = _orbit_index([0,0,0,0],0)
    var zero_edge = False
    for a in range(-10,11):
        for b in range(-10,11):
            for c in range(-10,11):
                for e in range(-10,11):
                    var y: List[Int] = [a,b,c,e]
                    var z = _matvec(M,y)
                    for j in range(4):
                        if not ratio_slab_possible(y,j):
                            continue
                        states = checked_add(states,1)
                        var source = _orbit_index(y,j)
                        if not seen[source]:
                            seen[source] = True
                            orbits = checked_add(orbits,1)
                        var x = z.copy()
                        for i in sigma.images[j]:
                            var bounded = True
                            for v in x:
                                if v < -10 or v > 10:
                                    bounded = False
                            if bounded and ratio_slab_possible(x,i):
                                var target = _orbit_index(x,i)
                                if source == zero:
                                    if target != zero:
                                        raise Error("nonabsorbing origin")
                                    zero_edge = True
                                from_edges.append(source)
                                to_edges.append(target)
                            x[i] = checked_sub(x[i],1)
    if not seen[zero] or not zero_edge:
        raise Error("missing origin")
    var counts = strict_erosion(seen,from_edges,to_edges,zero,8)
    return CarrierResult(states,orbits,len(from_edges),counts^)

def strict_erosion(seen: List[Bool], from_edges: List[Int], to_edges: List[Int],
                   zero: Int, rounds: Int) raises -> List[Int]:
    var size = len(seen)
    if zero < 0 or zero >= size or rounds < 0 or len(from_edges) != len(to_edges):
        raise Error("invalid graph")
    if not seen[zero]:
        raise Error("missing absorbing origin")
    var zero_edge = False
    for i in range(len(from_edges)):
        var f = from_edges[i]
        var t = to_edges[i]
        if f < 0 or f >= size or t < 0 or t >= size:
            raise Error("edge out of bounds")
        if not seen[f] or not seen[t]:
            raise Error("edge outside carrier")
        if f == zero:
            if t != zero:
                raise Error("origin escapes")
            zero_edge = True
    if not zero_edge:
        raise Error("missing origin loop")
    var active = seen.copy()
    active[zero] = False
    var initial = 0
    for x in active:
        if x:
            initial = checked_add(initial,1)
    var counts: List[Int] = [initial]
    for _ in range(rounds):
        var next_active = List[Bool](length=size,fill=False)
        var count = 0
        for i in range(len(from_edges)):
            var f = from_edges[i]
            var t = to_edges[i]
            if active[f] and active[t] and not next_active[f]:
                next_active[f] = True
                count = checked_add(count,1)
        counts.append(count)
        active = next_active^
    return counts^

def _budget_slab(x: List[Int], j: Int, budget: Int) raises -> Bool:
    var P = 0
    var N = 0
    for a in x:
        if a >= 0:
            P = checked_add(P,a)
        else:
            N = checked_sub(N,a)
    if min(P,N) > budget or max(P,N) > 2*budget+1:
        return False
    if 2*P < N:
        return False
    # Use the exact signed masses after subtracting the actual label unit.
    if x[j] > 0:
        return P-1 < 2*N
    return P < 2*(N+1)

def _mass_key(x: List[Int], j: Int, R: Int) raises -> Int:
    var rest = List[Int]()
    for k in range(len(x)):
        if k != j:
            rest.append(x[k])
    for k in range(1,len(rest)):
        var b = k
        while b > 0 and rest[b] < rest[b-1]:
            var t = rest[b]
            rest[b] = rest[b-1]
            rest[b-1] = t
            b -= 1
    var key = checked_add(x[j],R)
    for a in rest:
        key = checked_add(checked_mul(2*R+1,key),checked_add(a,R))
    return key

def _mass_id(x: List[Int], j: Int, R: Int, mut index: Dict[Int,Int],
             mut seen: List[Bool]) raises -> Int:
    var key = _mass_key(x,j,R)
    if key not in index:
        index[key] = len(seen)
        seen.append(False)
    return index[key]

def _walk_signed(sigma: Substitution, M: List[Int], budget: Int,
                 k: Int, P: Int, N: Int, mut y: List[Int],
                 mut index: Dict[Int,Int], mut seen: List[Bool],
                 mut from_edges: List[Int], mut to_edges: List[Int],
                 mut states: Int) raises:
    var R = 2*budget+1
    var d = sigma.size
    if k == d:
        var z = _matvec(M,y)
        for j in range(d):
            if not _budget_slab(y,j,budget):
                continue
            states = checked_add(states,1)
            var src = _mass_id(y,j,R,index,seen)
            seen[src] = True
            var x = z.copy()
            for i in sigma.images[j]:
                if _budget_slab(x,i,budget):
                    var tgt = _mass_id(x,i,R,index,seen)
                    from_edges.append(src)
                    to_edges.append(tgt)
                x[i] = checked_sub(x[i],1)
        return
    # All coordinates with P,N <= R and min(P,N) <= budget; both
    # masses are nondecreasing along the generated coordinate prefix.
    for a in range(N-R,R-P+1):
        var pp = P+max(0,a)
        var nn = N+max(0,-a)
        if min(pp,nn) <= budget:
            y[k] = a
            _walk_signed(sigma,M,budget,k+1,pp,nn,y,index,seen,from_edges,to_edges,states)

def signed_carrier(d: Int) raises -> CarrierResult:
    if d != 4 and d != 5:
        raise Error("signed carrier restricted to dimensions 4,5")
    var r = mass_certificate(d)
    var den = checked_mul(r.digit_den,checked_sub(r.theta_den,r.theta_num))
    var B = checked_add(checked_mul(r.digit_num,r.theta_den)//den,1)
    var standard = List[Int]()
    var y = List[Int]()
    for i in range(d):
        standard.append(i)
        y.append(0)
    var shift = arnoux_rauzy(d)
    var sigma = shift.composite(standard)
    var M = prefix_matrix(shift,standard)
    for i in range(d):
        for j in range(d):
            for k in range(d):
                if M[d*i+j] <= 0 or M[d*i+j] > 2*M[d*i+k]:
                    raise Error("row ratio bound failed")
    var index = Dict[Int,Int]()
    var seen = List[Bool]()
    var from_edges = List[Int]()
    var to_edges = List[Int]()
    var states = 0
    var zero = _mass_id(y,0,2*B+1,index,seen)
    _walk_signed(sigma,M,B,0,0,0,y,index,seen,from_edges,to_edges,states)
    for s in seen:
        if not s:
            raise Error("target not enumerated in signed carrier")
    var counts = strict_erosion(seen,from_edges,to_edges,zero,9)
    return CarrierResult(states,len(seen),len(from_edges),counts^)
