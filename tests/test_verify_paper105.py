"""
Adversarial pytest test suite for Paper 105 (55+ tests).
Author: Lluis Eriksson (MIT License)
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import pathlib
import sys
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))
import verify_paper105 as vp  # noqa: E402


@pytest.fixture(scope="module")
def certs() -> dict[str, dict]:
    cdir = ROOT.joinpath("certificates")
    if not cdir.joinpath("MANIFEST.json").is_file():
        vp.build_all_certificates(cdir)
    out = {}
    for i in range(1, 17):
        cid = f"C{i:02d}"
        out[cid] = json.loads(cdir.joinpath(f"{cid}.json").read_text(encoding="utf-8"))
    return out


def test_01_ast_zero_float_self_audit():
    res = vp.audit_zero_float_ast(ROOT.joinpath("verification", "verify_paper105.py"))
    assert res["passed"] is True
    assert res["violations"] == []


def test_02_ast_catches_float_literal(tmp_path):
    bad = tmp_path.joinpath("bad_float.py")
    bad.write_text("x = 1.5\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_03_ast_catches_div_op(tmp_path):
    bad = tmp_path.joinpath("bad_div.py")
    bad.write_text("x = 1 / 2\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_04_ast_catches_pow_op(tmp_path):
    bad = tmp_path.joinpath("bad_pow.py")
    bad.write_text("x = 2 ** 3\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_05_ast_catches_banned_import(tmp_path):
    bad = tmp_path.joinpath("bad_imp.py")
    bad.write_text("import math\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_06_ast_catches_string_fraction(tmp_path):
    bad = tmp_path.joinpath("bad_frac.py")
    bad.write_text("from fractions import Fraction\nx = Fraction('1/2')\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_07_ast_catches_builtins_import(tmp_path):
    bad = tmp_path.joinpath("bad_b.py")
    bad.write_text("import builtins\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_08_ast_catches_eval_call(tmp_path):
    bad = tmp_path.joinpath("bad_eval.py")
    bad.write_text("x = eval('1')\n", encoding="utf-8")
    res = vp.audit_zero_float_ast(bad)
    assert res["passed"] is False


def test_09_manifest_sha256_integrity():
    cdir = ROOT.joinpath("certificates")
    man = json.loads(cdir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert man["certificate_count"] == 16
    for fname, digest in man["certificates"].items():
        raw = cdir.joinpath(fname).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest


def test_10_all_16_certs_verified(certs):
    for i in range(1, 17):
        assert certs[f"C{i:02d}"]["status"] == "VERIFIED"


def test_11_c01_pcl2_and_stab2(certs):
    c = certs["C01"]
    assert c["pcl2_order"] == 11520
    assert c["lagrangian_subgroups"] == 15
    assert c["stab2_vertices_count"] == 60
    assert 11520 % c["aut_ppt2_order"] == 0


def test_12_c02_ppt2_252_vertices(certs):
    c = certs["C02"]
    assert c["orbit1_count"] == 60
    assert c["orbit2_count"] == 192
    assert c["total_vertices"] == 252
    assert c["orbit1_pcl2_transitive"] is True
    assert c["orbit2_pcl2_transitive"] is True
    assert c["orbit2_pcl2_stabilizer_order"] == 60
    assert len(c["c5_support"]) == 6
    assert len(c["c5_neg5_eigenvalues"]) == 5


def test_13_c03_balinski_motzkin_burger_completeness(certs):
    c = certs["C03"]
    assert c["total_certified_vertices"] == 252
    assert c["aut_ppt2_orbit_reps_checked"] >= 2
    for rep in c["rep_reports"]:
        assert rep["all_neighbors_in_V252"] is True
        assert rep["exact_extreme_rays_of_tangent_cone"] >= 15


def test_14_c04_eb2_strict_separation(certs):
    c = certs["C04"]
    assert c["c5_nonidentity_l1_norm"] == "5"
    assert c["eb2_cauchy_schwarz_ceiling"] == "3"
    assert c["supp_p_size"] == 6
    assert c["supp_q_size"] == 6


def test_15_c05_stab2_22320_facets(certs):
    c = certs["C05"]
    assert c["num_orbits"] == 8
    assert c["total_facets"] == 22320
    sizes = sorted(o["orbit_size"] for o in c["orbits"])
    assert sizes == [192, 240, 1920, 2304, 2304, 3840, 5760, 5760]
    for o in c["orbits"]:
        assert o["rank"] == 15
        assert o["saturating_vertices"] >= 15


def test_16_c06_b2_equals_stab2_1536_ldlt(certs):
    c = certs["C06"]
    assert c["total_matrices_certified_psd"] == 1536
    assert len(c["orbit_psd_results"]) == 8
    tight_orbits = [r["facet_orbit"] for r in c["orbit_psd_results"] if r["tight_boundary_channels"] > 0]
    assert len(tight_orbits) == 2
    for r in c["orbit_psd_results"]:
        assert r["all_psd"] is True
        assert r["channels_checked"] == 192


def test_17_c07_stab3_1080_exhaustive_witness(certs):
    c = certs["C07"]
    assert c["stab3_vertices_checked"] == 1080
    assert c["minimum_expectation"] == "0"
    assert c["tight_zero_vertices"] > 0


def test_18_c08_odd_n_table(certs):
    tbl = certs["C08"]["odd_n_table"]
    assert [row["n"] for row in tbl] == [3, 5, 7, 9, 11]
    assert tbl[0]["flag_count"] == 21
    assert tbl[0]["lambda_flag"] == "1/3"
    assert tbl[1]["flag_count"] == 465
    assert tbl[1]["lambda_flag"] == "1/15"


def test_19_c09_arf_collapse_n2(certs):
    c = certs["C09"]
    assert c["n"] == 2
    assert c["invertible_alternating_forms"] == 1
    assert c["arf0_states_count"] == 3
    assert c["arf1_states_count"] == 1
    assert c["exact_matrix_equality_phi_plus_equals_arf0_avg"] is True
    assert c["exact_matrix_equality_phi_minus_equals_arf1_avg"] is True


def test_20_c10_arf_collapse_n4(certs):
    c = certs["C10"]
    assert c["n"] == 4
    assert c["invertible_alternating_forms"] == 28
    assert c["arf0_states_count"] == 280
    assert c["arf1_states_count"] == 168
    assert c["flag_paulis_count"] == 105
    assert c["exact_matrix_equality_phi_plus_equals_arf0_avg"] is True
    assert c["exact_matrix_equality_phi_minus_equals_arf1_avg"] is True


def test_21_c11_n4_ppt_spectra(certs):
    c = certs["C11"]
    assert c["f4_eigenvalue_multiplicities"] == {"1": 1, "1/7": 105, "0": 150}
    assert c["fz4_eigenvalue_multiplicities"] == {"1": 2, "1/3": 42, "0": 212}
    assert c["all_odd_y_eigenvalues_zero"] is True


def test_22_c12_g4_full_rank_and_nonfactorizable(certs):
    c = certs["C12"]
    assert c["exact_rank_G4_one_third"] == 16
    assert c["max_nonidentity_pauli_expectation"] == ["2/3", "0"]
    assert c["max_nonidentity_pauli_achiever"] == "ZZZZ"


def test_23_c13_delta_crit_monotone_table(certs):
    c = certs["C13"]
    assert c["delta_crit_inf_qs2"] == ["4/3", "-2/3"]
    tbl = c["even_n_table"]
    assert [row["n"] for row in tbl] == [4, 6, 8, 10, 12, 16, 20]
    assert tbl[0]["p_comm_size"] == 42
    assert tbl[0]["p_flag_size"] == 105


def test_24_c14_s4_invariance_and_marginal(certs):
    c = certs["C14"]
    assert c["s4_permutations_verified"] == 24
    assert c["s4_exact_invariant"] is True
    assert c["red3_trace"] == ["1", "0"]


def test_25_c15_witness_algebraic_margins(certs):
    c = certs["C15"]
    assert c["case1_margins"][0]["d"] == 1
    assert c["case1_margins"][0]["excess"] == 0
    for row in c["case1_margins"][1:]:
        assert row["excess"] > 0
    assert c["zi_norm2_elements_checked"] == 4


def test_26_qs2_arithmetic_and_sign():
    s2 = (vp.q(0), vp.q(1))
    assert vp.qs2_mul(s2, s2) == (vp.q(2), vp.q(0))
    inv_s2 = vp.qs2_inv(s2)
    assert vp.qs2_mul(s2, inv_s2) == (vp.q(1), vp.q(0))
    assert vp.qs2_sign((vp.q(3), vp.q(-2))) == 1   # 3 > 2*sqrt(2) (9 > 8)
    assert vp.qs2_sign((vp.q(4), vp.q(-3))) == -1  # 4 < 3*sqrt(2) (16 < 18)
    assert vp.qs2_sign((vp.q(0), vp.q(0))) == 0


def test_27_ldlt_rejects_indefinite_matrix():
    # Negative eigenvalue matrix [[1, 2], [2, 1]] has det = -3 < 0
    M = [[vp.q(1), vp.q(2)], [vp.q(2), vp.q(1)]]
    ok, _, _ = vp.exact_symmetric_psd_pivoted_ldlt(M)
    assert ok is False


def test_28_ldlt_rejects_zero_diag_nonzero_offdiag():
    M = [[vp.q(0), vp.q(1)], [vp.q(1), vp.q(0)]]
    ok, _, _ = vp.exact_symmetric_psd_pivoted_ldlt(M)
    assert ok is False


def test_29_ldlt_accepts_rank_deficient_psd():
    M = [[vp.q(1), vp.q(1)], [vp.q(1), vp.q(1)]]
    ok, rk, pivs = vp.exact_symmetric_psd_pivoted_ldlt(M)
    assert ok is True and rk == 1 and pivs == [vp.q(1)]


def test_30_adversarial_c5_slightly_above_threshold_fails_psd():
    # Scaling E_{C5} by 101/100 violates facet F1 (which is tight at lambda_max = 1)!
    # F1 rep: [1, 1, 1, 1, -1, -1, -1, 0, ...]
    f1 = [vp.q(x) for x in (1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0)]
    # Check at least one Orbit-2 channel fails PSD when scaled by 101/100!
    # Pick a channel in Orbit 2 from C02 + PCl_2
    c5_supp = {vp.P2_MAP[(0, 0)], vp.P2_MAP[(0, 2)], vp.P2_MAP[(2, 0)], vp.P2_MAP[(2, 1)], vp.P2_MAP[(3, 0)], vp.P2_MAP[(3, 3)]}
    c5_lam = tuple(vp.q(sum(1 if vp.symp_pair(vp.P2_IDX[a], vp.P2_IDX[b]) == 0 else -1 for b in c5_supp), 6) for a in range(1, 16))
    chan_cl2 = vp.build_exact_channel_clifford()
    orb2 = {vp.apply_perm_frac(p, c5_lam) for p in chan_cl2}
    failed = 0
    for lam in orb2:
        H = [[vp.QI_ONE if r == c else vp.QI_ZERO for c in range(4)] for r in range(4)]
        for k in range(15):
            coeff = vp.q(101, 100) * lam[k] * f1[k]
            if coeff == 0:
                continue
            Pk = vp.P2_MATS[k + 1]
            for r in range(4):
                for c in range(4):
                    if Pk[r][c] != vp.QI_ZERO:
                        H[r][c] = vp.qi_sub(H[r][c], vp.qi_scale(coeff, Pk[r][c]))
        ok, _, _ = vp.exact_symmetric_psd_pivoted_ldlt(vp.realify_hermitian(H))
        if not ok:
            failed += 1
    assert failed > 0


@pytest.mark.parametrize("n", [2, 3, 4, 5, 6, 7, 8, 9, 10])
def test_31_to_39_flag_cardinality_formula(n):
    even_y = vp.i_pow2(n - 1) * (vp.i_pow2(n) + 1)
    assert even_y - 2 * vp.i_pow2(n) + 1 == (vp.i_pow2(n) - 1) * (vp.i_pow2(n - 1) - 1)


@pytest.mark.parametrize("m", [2, 3, 4, 5, 6, 7, 8])
def test_40_to_46_even_commutant_normalization(m):
    n = 2 * m
    p_comm = 2 * (vp.i_pow2(n - 1) - 1) * (vp.i_pow2(n - 2) - 1)
    alpha = vp.q(1, vp.i_pow2(n))
    beta = vp.q(1, vp.i_pow2(n) * (vp.i_pow2(n - 2) - 1))
    assert 2 * alpha + p_comm * beta == 1


@pytest.mark.parametrize("m", [1, 2, 3, 4, 5, 6])
def test_47_to_52_arf_partition_sum_and_diff(m):
    n0 = vp.i_pow2(m - 1) * (vp.i_pow2(m) + 1)
    n1 = vp.i_pow2(m - 1) * (vp.i_pow2(m) - 1)
    assert n0 + n1 == vp.i_pow2(2 * m)
    assert n0 - n1 == vp.i_pow2(m)


def test_53_delta_crit_inf_exact_brackets():
    dc_inf = (vp.q(4, 3), vp.q(-2, 3))
    assert vp.qs2_gt(dc_inf, (vp.q(3, 8), vp.q(0)))
    assert vp.qs2_lt(dc_inf, (vp.q(2, 5), vp.q(0)))
    assert vp.qs2_gt(dc_inf, (vp.q(1, 3), vp.q(0)))


def test_54_qi_unitary_pauli_squares():
    for idx in range(16):
        P = vp.P2_MATS[idx]
        P2 = vp.matmul_qi(P, P)
        for r in range(4):
            for c in range(4):
                assert P2[r][c] == (vp.QI_ONE if r == c else vp.QI_ZERO)


def test_55_is_strict_int_rejects_bool():
    assert vp.is_strict_int(True) is False
    assert vp.is_strict_int(False) is False
    assert vp.is_strict_int(1) is True


def test_56_lean_file_zero_sorry_zero_classical():
    lean_txt = ROOT.joinpath("lean", "BoundMagicSharp.lean").read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ... before checking for sorry/axiom
    import re
    stripped = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    assert "sorry" not in stripped
    assert "axiom " not in stripped
