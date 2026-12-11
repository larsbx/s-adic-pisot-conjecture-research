"""Exact complete finite witness domain, not finite-prefix sampling."""

from fractions import Fraction

from sadic_reference.ar_block_coincidence import (
    block_windows, offset_candidates, length_ratio, window_census, certificate,
)


def test_complete_window_and_offset_domains():
    assert len(block_windows(11)) == 48
    assert len(block_windows(12)) == 64
    assert len(offset_candidates()) == 1013
    assert len(set(offset_candidates())) == 1013
    assert (-3, 7, 0) in offset_candidates()
    assert (-4, 8, 0) not in offset_candidates()
    assert length_ratio() == Fraction(7, 3)


def test_uniform_12_windows_and_11_control():
    rows = certificate(12)
    assert len(rows) == 64
    assert sum(r.candidates for r in rows) == 65376
    assert sum(r.failures for r in rows) == 0
    short = certificate(11)
    assert len(short) == 48
    assert sum(r.candidates for r in short) == 48456
    assert sum(r.failures for r in short) == 12
    assert window_census((1,2,0,1,2,0,1,2,0,2,1)).failures > 0


def test_window_refusals():
    for n in (0, 10, 13):
        try:
            block_windows(n)
        except ValueError:
            pass
        else:
            raise AssertionError("unsupported depth accepted")
    try:
        window_census((0,)*12)
    except ValueError:
        pass
    else:
        raise AssertionError("outside finite window class accepted")
