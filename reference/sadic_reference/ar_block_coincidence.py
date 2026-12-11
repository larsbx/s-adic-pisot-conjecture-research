"""Independent exact oracle for the finite AR block-window certificate.

Domain: arbitrary concatenations of 012/021 on three letters. No infinite
directive is sampled. Witness indices refer to the actual composed words.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product

from . import arnoux_rauzy, compose_all, incidence

BLOCKS = ((0,1,2), (0,2,1))
LETTERS = range(3)


@lru_cache(maxsize=None)
def block_windows(depth):
    if depth not in (11, 12):
        raise ValueError("certificate supports only 11 and 12")
    return tuple(sorted({
        word[start:start+depth]
        for blocks in product(BLOCKS, repeat=5)
        for word in [sum(blocks, ())]
        for start in LETTERS
    }))


@lru_cache(maxsize=None)
def offset_candidates():
    answer = []
    for v in product(range(-9,10), repeat=3):
        q = sum(v)
        if abs(q) > 6:
            continue
        if (q >= 0 and sum(-x for x in v if x < 0) <= 3
                or q <= 0 and sum(x for x in v if x > 0) <= 3):
            answer.append(v)
    return tuple(answer)


def length_ratio():
    # At early depths, use the actual row of word lengths. Otherwise a
    # terminal complete block followed by a partial one controls every row.
    shift = arnoux_rauzy(3)
    def ratio(row):
        return Fraction(max(row), min(row))
    rows = [(1,1,1)]
    for block in BLOCKS:
        for cut in (1,2):
            rows.append(tuple(map(len, compose_all(shift, block[:cut]))))
    for left, right in product(BLOCKS, repeat=2):
        for cut in (0,1,2):
            matrix = incidence(compose_all(shift, left + right[:cut]))
            assert all(min(row)>0 for row in matrix)
            rows.extend(matrix)
    return max(map(ratio, rows))


def _prefix_tags(word):
    p = [0,0,0]
    answer = []
    for a in word:
        answer.append((tuple(p), a))
        p[a] += 1
    return answer


def _feasible(x, y):
    """Exact open positive orthant intersection of the convex hull of
    coordinate pairs. A zero weight solution may be perturbed to positive
    weights, since both inequalities must be strict."""
    if any(a>0 and b>0 for a,b in zip(x,y)):
        return True
    return any(x[i]>0 and y[i]<=0 and y[j]>0 and x[j]<=0
               and x[i]*y[j]>x[j]*y[i]
               for i,j in product(LETTERS, repeat=2))


@dataclass(frozen=True)
class WindowResult:
    word: tuple
    candidates: int
    failures: int
    top_sum: int
    bottom_sum: int


@lru_cache(maxsize=None)
def window_census(word):
    if word not in block_windows(len(word)):
        raise ValueError("word outside the certified window domain")
    # Independently reconstruct literal images; compute one tag dictionary
    # per bottom row, preserving the original occurrence ordinal.
    images = compose_all(arnoux_rauzy(3), word)
    M = incidence(images)
    assert all(min(row)>0 for row in M)
    tags = [_prefix_tags(w) for w in images]
    index = [{tag:s for s,tag in enumerate(t)} for t in tags]
    candidates = failures = top_sum = bottom_sum = 0
    for v in offset_candidates():
        z = tuple(sum(a*b for a,b in zip(row,v)) for row in M)
        for i,j in product(LETTERS, repeat=2):
            x = tuple(z[a]+M[a][j] for a in LETTERS)
            y = tuple(M[a][i]-z[a] for a in LETTERS)
            if not _feasible(x,y):
                continue
            candidates += 1
            for r,(p,a) in enumerate(tags[i]):
                q = tuple(p[t]-z[t] for t in LETTERS)
                s = index[j].get((q,a))
                if s is not None:
                    assert images[i][r] == images[j][s] == a
                    assert tags[j][s] == (q,a)
                    assert all(z[t]+q[t]==p[t] for t in LETTERS)
                    top_sum += r
                    bottom_sum += s
                    break
            else:
                failures += 1
    return WindowResult(word,candidates,failures,top_sum,bottom_sum)


def certificate(depth):
    return tuple(window_census(w) for w in block_windows(depth))
