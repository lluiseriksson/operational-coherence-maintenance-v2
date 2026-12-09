"""Pytest suite for ARR-2025-13JDAZFXPP81EBY4 v2 exact zero-float verification."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_zero_float_ast_audit() -> None:
    errors = ast_zero_float_audit.audit_directories([ROOT / "src", ROOT / "tests"])
    assert errors == []


def test_suite_1_support_regularity_and_stroboscopic() -> None:
    res = exact_verify.verify_support_regularity_and_stroboscopic()
    assert res["status"] == "PASS"
    assert res["pure_state_log_blowup_coeff"] == "1/2"


def test_suite_2_secular_breakdown_and_crossover() -> None:
    res = exact_verify.verify_secular_breakdown_and_crossover()
    assert res["status"] == "PASS"
    assert res["overdamped_9x9_exact_eigenvalues"]["-1/5"] == 2


def test_suite_3_combes_thomas_buffer_chain() -> None:
    res = exact_verify.verify_combes_thomas_buffer_chain()
    assert res["status"] == "PASS"
    assert res["eps_20_G_1N_sq_lt_1e_14"] is True


def test_suite_4_secular_delocalization() -> None:
    res = exact_verify.verify_secular_delocalization()
    assert res["status"] == "PASS"
    assert res["ring_outside_weight"]["10"] == "9/10"
    assert res["open_chain_N10"] == "19/22"


def test_suite_5_finite_temp_thermal_floor() -> None:
    res = exact_verify.verify_finite_temp_thermal_floor()
    assert res["status"] == "PASS"
    assert res["discriminant_identity_verified"] is True


def test_suite_6_proxy_pathologies() -> None:
    res = exact_verify.verify_proxy_pathologies()
    assert res["status"] == "PASS"
    assert res["d3_rates"]["ceiling_to_floor_ratio"] == "10001"


def test_suite_7_dimensional_and_envelope_audit() -> None:
    res = exact_verify.verify_dimensional_and_envelope_audit()
    assert res["status"] == "PASS"
    assert res["v1_rhs_dim"] != res["power_dim"]
    assert res["v2_rhs_dim"] == res["power_dim"]
