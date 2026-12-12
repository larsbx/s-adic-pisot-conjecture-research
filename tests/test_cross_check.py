"""Regression for independently scoped vector-receipt fields."""
import importlib.util
from pathlib import Path


def test_mass_then_dual_receipts():
    path = Path(__file__).resolve().parents[1] / "tools" / "cross_check.py"
    spec = importlib.util.spec_from_file_location("cross_check", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    # Run the actual exact oracle emitters in the same order as the battery.
    lines = module.ar_mass_vectors() + module.ar4_dual_vectors()
    assert "ar4-dual|balance||27/40,193/208,96,784" in lines
    assert "ar4-dual|capture||1172674,0" in lines
    assert "ar4-dual|balance||27/40,5/1,15202,784" not in lines
    assert len([s for s in lines if s.startswith("ar4-dual|balance|")]) == 1
