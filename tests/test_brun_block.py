from sadic_reference.brun_block import certificate, window_certificate
import pytest

def test_literal_block():
    assert [certificate(k) for k in (1,2,3)] == [
        (277,54,30,54,18,0),(277,54,30,54,53,0),(277,54,30,54,115,1)]
    for k in (0,4):
        with pytest.raises(ValueError):
            certificate(k)

def test_window_certificate():
    assert window_certificate() == (14,22,3072,3125)
