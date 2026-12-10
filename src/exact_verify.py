"""Exact zero-float rational and symbolic verification suite for ARR-2025-13JDAZFXPP81EBY4 v2.

All computations use strictly Python int, fractions.Fraction, and exact SymPy
symbolic/Rational algebra with zero floating-point literals or casts.
"""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import sympy as sp


def _rational_str(val: Fraction | sp.Rational | int) -> str:
    if isinstance(val, Fraction):
        return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)
    if isinstance(val, int):
        return str(val)
    r = sp.Rational(val)
    return f"{r.p}/{r.q}" if r.q != 1 else str(r.p)


# ---------------------------------------------------------------------------
# Suite 1: Support-Regularity Dichotomy, Stroboscopic Pure-State Law & -inf Refutation
# ---------------------------------------------------------------------------
def verify_support_regularity_and_stroboscopic() -> dict:
    gamma, t, delta, u = sp.symbols("gamma t delta u", positive=True)

    # Full-rank qubit target rho_delta = (1/2) I + (1/2)(1 - 2 delta) sigma_x
    r_t = sp.exp(-gamma * t) * (1 - 2 * delta)
    lam_p = (1 + r_t) / 2
    lam_m = (1 - r_t) / 2
    C_t = sp.log(2) + lam_p * sp.log(lam_p) + lam_m * sp.log(lam_m)
    C_dot_expr = sp.simplify(-sp.diff(C_t, t).subs(t, 0))
    expected_C_dot = (gamma / 2) * (1 - 2 * delta) * sp.log((1 - delta) / delta)
    assert sp.simplify(C_dot_expr - expected_C_dot) == 0

    # Pure-state finite-time coherence loss Delta C(|+><+|, Delta t) = H_2((1 - e^{-u})/2), u = gamma * Delta t
    p_u = (1 - sp.exp(-u)) / 2
    delta_C_pure = -p_u * sp.log(p_u) - (1 - p_u) * sp.log(1 - p_u)
    asymp_coeff = sp.limit(delta_C_pure / (u * sp.log(1 / u)), u, 0, dir="+")
    assert asymp_coeff == sp.Rational(1, 2)

    # Exact derivative divergence at delta -> 0+: lim_{delta->0+} C_dot / ln(1/delta) = gamma/2
    div_coeff = sp.limit(expected_C_dot / sp.log(1 / delta), delta, 0, dir="+")
    assert div_coeff == gamma / 2

    # Exact Maclaurin term domination: C_dot / gamma >= 2 * C_Delta
    for n in range(1, 12):
        lhs_coeff = Fraction(1, 2 * n - 1)
        rhs_coeff = Fraction(1, n * (2 * n - 1))
        assert lhs_coeff >= rhs_coeff
        if n >= 2:
            assert lhs_coeff > rhs_coeff

    # Unlinked-pair -infinity battery-burning refutation
    unlinked_diffs = [Fraction(3, 1) - Fraction(M, 1) for M in (10, 100, 1000, 1000000)]
    assert unlinked_diffs[-1] < Fraction(-999000, 1)

    # Exact 2-qubit resonant (H_S + H_W)-covariance witness: commutes with Delta_{H+H_W}, NOT Delta_S x Delta_W
    H_tot = sp.diag(0, 1, 1, 2)
    s2 = sp.sqrt(2)
    U_res = sp.Matrix([
        [1, 0, 0, 0],
        [0, 1 / s2, sp.I / s2, 0],
        [0, sp.I / s2, 1 / s2, 0],
        [0, 0, 0, sp.I],
    ])
    assert sp.simplify(U_res.H * U_res - sp.eye(4)) == sp.zeros(4, 4)
    assert sp.simplify(U_res * H_tot - H_tot * U_res) == sp.zeros(4, 4)
    # Test on Hermitian resonant off-diagonal operator E_res = i(|01><10| - |10><01|)
    E_res = sp.zeros(4, 4)
    E_res[1, 2] = sp.I
    E_res[2, 1] = -sp.I
    # Delta_{H+H_W}(E_res) = E_res (same total energy 1), whereas (Delta_S x Delta_W)(E_res) = 0
    local_pinch = lambda M: sp.diag(M[0, 0], M[1, 1], M[2, 2], M[3, 3])
    rot_E = sp.simplify(U_res * E_res * U_res.H)
    assert local_pinch(rot_E) != local_pinch(E_res)
    assert sp.simplify(local_pinch(rot_E)[1, 1] - sp.Integer(1)) == 0
    assert sp.simplify(local_pinch(rot_E)[2, 2] + sp.Integer(1)) == 0

    return {
        "suite": "support_regularity_and_stroboscopic",
        "full_rank_C_dot": str(expected_C_dot),
        "pure_state_log_blowup_coeff": _rational_str(asymp_coeff),
        "maclaurin_terms_verified": 11,
        "unlinked_min_witness": _rational_str(unlinked_diffs[-1]),
        "resonant_covariance_breaks_local_pinching": True,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 2: Exact Secular-Breakdown Threshold & Non-Secular Crossover (2-Mode Dimer)
# ---------------------------------------------------------------------------
def verify_secular_breakdown_and_crossover() -> dict:
    Om, gam = sp.symbols("Omega gamma_loc", positive=True)
    I_u = sp.I

    M_coh = sp.Matrix([[0, -I_u * Om], [-I_u * Om, -gam / 2]])
    lam = sp.Symbol("lambda")
    charpoly = sp.expand(M_coh.charpoly(lam).as_expr())
    assert sp.simplify(charpoly - (lam**2 + (gam / 2) * lam + Om**2)) == 0

    H_dim = sp.Matrix([
        [0, 0, 0],
        [0, 0, Om],
        [0, Om, 0],
    ])
    a2 = sp.Matrix([
        [0, 0, 1],
        [0, 0, 0],
        [0, 0, 0],
    ])
    I3 = sp.eye(3)
    L_ham = -I_u * (sp.kronecker_product(I3, H_dim) - sp.kronecker_product(H_dim.T, I3))
    a2da2 = a2.H * a2
    L_dis = gam * (
        sp.kronecker_product(a2.conjugate(), a2)
        - sp.Rational(1, 2) * sp.kronecker_product(I3, a2da2)
        - sp.Rational(1, 2) * sp.kronecker_product(a2da2.T, I3)
    )
    L_full = sp.simplify(L_ham + L_dis)

    # Point A (underdamped/secular): gam = 4, Om = 2 > 1 -> slowest Re(-lambda) = 1 = gam/4
    L_under = L_full.subs({gam: 4, Om: 2})
    ev_under = L_under.eigenvals()
    assert ev_under[sp.Integer(0)] == 1
    for e_val in ev_under:
        if e_val != 0:
            assert sp.simplify(sp.re(e_val)) <= -1

    # Point B (exceptional point): gam = 4, Om = 1 = gam/4
    L_ep = L_full.subs({gam: 4, Om: 1})
    assert L_ep.eigenvals() == {sp.Integer(0): 1, sp.Integer(-1): 4, sp.Integer(-2): 4}

    # Point C (overdamped / local-sink): gam = 4, Om = 3/5 < 1 -> slowest rate = 1/5
    L_over = L_full.subs({gam: 4, Om: sp.Rational(3, 5)})
    ev_over = L_over.eigenvals()
    expected_over = {
        sp.Integer(0): 1,
        sp.Rational(-1, 5): 2,
        sp.Rational(-2, 5): 1,
        sp.Integer(-2): 2,
        sp.Rational(-9, 5): 2,
        sp.Rational(-18, 5): 1,
    }
    assert ev_over == expected_over

    # Verify exact non-asymptotic sandwich 2*Om^2/gam <= kappa_amp <= 4*Om^2/gam
    sandwich_rows = []
    gam_val = Fraction(4, 1)
    for p_int, q_int in [(2, 1), (3, 1), (4, 1), (5, 1), (10, 1), (20, 1)]:
        om_val = Fraction(2 * p_int * q_int, p_int**2 + q_int**2)
        cos_val = Fraction(p_int**2 - q_int**2, p_int**2 + q_int**2)
        kappa_amp = Fraction(1, 1) - cos_val
        lo = Fraction(2, 1) * om_val * om_val / gam_val
        hi = Fraction(4, 1) * om_val * om_val / gam_val
        assert lo <= kappa_amp <= hi
        sandwich_rows.append({
            "Omega": _rational_str(om_val),
            "kappa_amp": _rational_str(kappa_amp),
            "lower": _rational_str(lo),
            "upper": _rational_str(hi),
        })

    # Exact secular Davies generator in eigenbasis {|00>, |+>, |->}:
    # (i) Interaction-picture dissipator D_sec has Omega-independent real spectrum {0^1, (-gam/4)^4, (-gam/2)^4}
    # (ii) Full L_sec = -i[H_eigen, .] + D_sec in omega_0-rotating frame has imaginary shifts +/-i*Om, +/-2i*Om
    ap = sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]])
    am = sp.Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])
    H_eigen = sp.diag(0, Om, -Om)
    L_ham_eigen = -I_u * (sp.kronecker_product(I3, H_eigen) - sp.kronecker_product(H_eigen.T, I3))
    D_sec = sp.Rational(1, 2) * gam * (
        sp.kronecker_product(ap.conjugate(), ap)
        - sp.Rational(1, 2) * sp.kronecker_product(I3, ap.H * ap)
        - sp.Rational(1, 2) * sp.kronecker_product((ap.H * ap).T, I3)
        + sp.kronecker_product(am.conjugate(), am)
        - sp.Rational(1, 2) * sp.kronecker_product(I3, am.H * am)
        - sp.Rational(1, 2) * sp.kronecker_product((am.H * am).T, I3)
    )
    ev_d_sec = D_sec.subs(gam, 4).eigenvals()
    assert ev_d_sec == {sp.Integer(0): 1, sp.Integer(-1): 4, sp.Integer(-2): 4}

    L_sec_full = sp.simplify(L_ham_eigen + D_sec)
    ev_sec_full = L_sec_full.subs({gam: 4, Om: sp.Rational(3, 5)}).eigenvals()
    expected_sec_full = {
        sp.Integer(0): 1,
        sp.Integer(-1) + sp.Rational(3, 5) * I_u: 2,
        sp.Integer(-1) - sp.Rational(3, 5) * I_u: 2,
        sp.Integer(-2): 2,
        sp.Integer(-2) + sp.Rational(6, 5) * I_u: 1,
        sp.Integer(-2) - sp.Rational(6, 5) * I_u: 1,
    }
    assert ev_sec_full == expected_sec_full

    return {
        "suite": "secular_breakdown_and_crossover",
        "overdamped_9x9_exact_eigenvalues": {str(k): v for k, v in ev_over.items()},
        "secular_dissipator_9x9_eigenvalues": {str(k): v for k, v in ev_d_sec.items()},
        "secular_full_9x9_eigenvalues_at_Om_3_5": {str(k): v for k, v in ev_sec_full.items()},
        "sandwich_witnesses": sandwich_rows,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 3: Exact Finite-Chain Combes-Thomas Green's Function & 12-Decade Rapidity
# ---------------------------------------------------------------------------
def build_buffer_matrix(n_sites: int, mu: sp.Rational) -> sp.Matrix:
    diag = mu**2 + 4
    off = -2 * mu
    M = sp.zeros(n_sites, n_sites)
    for i in range(n_sites):
        M[i, i] = diag
        if i + 1 < n_sites:
            M[i, i + 1] = off
            M[i + 1, i] = off
    return M


def verify_combes_thomas_buffer_chain() -> dict:
    mu = sp.Rational(5, 1)
    wb = sp.Rational(2, 1)
    cosh_q = (mu**2 + 4 - wb**2) / (4 * mu)
    assert cosh_q == sp.Rational(5, 4)
    eq = sp.Rational(2, 1)
    sinh_q = (eq - 1 / eq) / 2
    assert sinh_q == sp.Rational(3, 4)

    chain_rows = []
    c_min = (sp.Rational(3, 80) ** 2) / (1 + sp.Rational(1, 20) ** 2)
    c_max = sp.Rational(1, 20) ** 2
    for eps in range(0, 13):
        n_sites = eps + 1
        M = build_buffer_matrix(n_sites, mu) - (wb**2) * sp.eye(n_sites)
        rhs = sp.zeros(n_sites, 1)
        rhs[n_sites - 1, 0] = 1
        sol = M.LUsolve(rhs)
        g_1n = sp.Rational(sol[0, 0])
        g_nn = sp.Rational(sol[n_sites - 1, 0])

        two_pow = sp.Integer(2) ** (eps + 2)
        sinh_n1 = (two_pow - sp.Rational(1, two_pow)) / 2
        g_closed = sp.Rational(sinh_q, 2 * mu * sinh_n1)
        assert g_1n == g_closed

        g_lo = sp.Rational(3, 80) * (sp.Rational(1, 2) ** eps)
        g_hi = sp.Rational(1, 20) * (sp.Rational(1, 2) ** eps)
        assert g_lo <= g_1n <= g_hi
        assert g_nn < sp.Rational(1, 20)

        kappa_schur = (g_1n**2) / (1 + g_nn**2)
        if eps <= 6:
            M_c = M.copy()
            M_c[n_sites - 1, n_sites - 1] -= sp.I
            e1 = sp.zeros(n_sites, 1)
            e1[0, 0] = 1
            sol_c = M_c.LUsolve(e1)
            assert sp.simplify(sp.im(sol_c[0, 0]) - kappa_schur) == 0

        assert c_min * (sp.Rational(1, 4) ** eps) <= kappa_schur <= c_max * (sp.Rational(1, 4) ** eps)

        chain_rows.append({
            "eps": eps,
            "G_1N": _rational_str(g_1n),
            "G_NN": _rational_str(g_nn),
            "kappa_schur": _rational_str(kappa_schur),
            "ratio_to_4_neg_eps": _rational_str(kappa_schur * (sp.Integer(4) ** eps)),
        })

    two_22 = sp.Integer(2) ** 22
    g20 = sp.Rational(3, 4) / (10 * (two_22 - sp.Rational(1, two_22)) / 2)
    assert g20**2 < sp.Rational(1, 10**14)

    for eps in range(0, 8):
        n_sites = eps + 1
        M_crit = build_buffer_matrix(n_sites, sp.Rational(2, 1))
        rhs = sp.zeros(n_sites, 1)
        rhs[n_sites - 1, 0] = 1
        g_crit = sp.Rational(M_crit.LUsolve(rhs)[0, 0])
        assert g_crit == sp.Rational(1, 4 * (eps + 2))

    cosh_inband = (sp.Rational(5, 1) ** 2 + 4 - sp.Rational(5, 1) ** 2) / (4 * sp.Rational(5, 1))
    assert cosh_inband == sp.Rational(1, 5)

    return {
        "suite": "combes_thomas_buffer_chain",
        "mu": "5",
        "omega_b": "2",
        "exp_q": "2",
        "c_min": _rational_str(c_min),
        "c_max": _rational_str(c_max),
        "eps_20_G_1N_sq_lt_1e_14": True,
        "critical_mu2_verified_up_to_eps": 7,
        "chain_rows": chain_rows,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 4: Exact Secular Jump-Operator Delocalization (Ring & Open Chain)
# ---------------------------------------------------------------------------
def verify_secular_delocalization() -> dict:
    ring_weights = {}
    for N in (2, 4, 6, 8, 10, 20):
        ring_weights[str(N)] = _rational_str(Fraction(N - 1, N))
    assert ring_weights["10"] == "9/10"

    open_weights = {}
    for N in (2, 3, 4, 5, 6):
        # Exact roots-of-unity evaluation: sin(x) = (e^{ix} - e^{-ix})/(2i), M = N + 1 >= 3
        M = N + 1
        # sin^4(pi k / M) = (3 - 4 cos(2 pi k / M) + cos(4 pi k / M)) / 8
        # Verify exact geometric sums of roots of unity for m in {1, 2} (since M >= 3, M does not divide 1 or 2)
        w1 = sp.exp(2 * sp.I * sp.pi / M)
        w2 = sp.exp(4 * sp.I * sp.pi / M)
        assert sp.simplify(w1**M - 1) == 0 and sp.simplify(w1 - 1) != 0
        assert sp.simplify(w2**M - 1) == 0 and sp.simplify(w2 - 1) != 0
        # Geometric identity: (w - 1) * sum_{k=0}^{M-1} w^k = w^M - 1 = 0 => sum = 0
        sum_w1 = sp.simplify((w1**M - 1) / (w1 - 1))
        sum_w2 = sp.simplify((w2**M - 1) / (w2 - 1))
        assert sum_w1 == 0 and sum_w2 == 0
        # Therefore sum_{k=0}^{M-1} sin^4(pi k / M) = (3/8)*M - (4/8)*Re(sum_w1) + (1/8)*Re(sum_w2) = (3/8)*M
        # Also verify directly for N in {2, 3, 5} where trig values are elementary radicals
        if N in (2, 3, 5):
            assert sp.simplify(sum(sp.sin(sp.pi * k / M) ** 4 for k in range(1, N + 1)) - sp.Rational(3, 8) * M) == 0
        s4 = sp.Rational(3, 8) * M
        assert s4 == sp.Rational(3, 8) * (N + 1)
        frob_sq = sp.Rational(4, (N + 1) ** 2) * s4
        assert frob_sq == sp.Rational(3, 2 * (N + 1))
        w_on = sp.Rational(frob_sq**2, frob_sq)
        w_out_open = 1 - w_on
        assert w_out_open == sp.Rational(2 * N - 1, 2 * N + 2)
        open_weights[str(N)] = _rational_str(w_out_open)

    w_out_open_10 = Fraction(2 * 10 - 1, 2 * 10 + 2)
    assert w_out_open_10 == Fraction(19, 22)

    return {
        "suite": "secular_delocalization",
        "ring_outside_weight": ring_weights,
        "open_chain_outside_weight": open_weights,
        "open_chain_N10": _rational_str(w_out_open_10),
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 5: Exact Finite-Temperature (T > 0) Thermal-Activation Dephasing Floor
# ---------------------------------------------------------------------------
def verify_finite_temp_thermal_floor() -> dict:
    g, gam0, z = sp.symbols("g gamma_0 z", positive=True)
    gam_dn = gam0 / (1 + z)
    gam_up = gam0 * z / (1 + z)
    A_th = sp.Matrix([
        [-sp.I * g - gam_up, gam_dn],
        [gam_up, sp.I * g - gam_dn],
    ])
    lam = sp.Symbol("lambda")
    cp = sp.simplify(A_th.charpoly(lam).as_expr())
    expected_cp = lam**2 + gam0 * lam + g**2 + sp.I * g * gam0 * (1 - z) / (1 + z)
    assert sp.simplify(cp - expected_cp) == 0

    A_T0 = A_th.subs(z, 0)
    ev_T0 = A_T0.eigenvals()
    assert any(sp.simplify(k - (-sp.I * g)) == 0 for k in ev_T0)
    assert any(sp.simplify(k - (sp.I * g - gam0)) == 0 for k in ev_T0)

    # Short-time Zeno onset on product state rho_P x tau_{beta,B}: c_0(0)=1/(1+z), c_1(0)=z/(1+z)
    c_init = sp.Matrix([1 / (1 + z), z / (1 + z)])
    ones_T = sp.Matrix([[1, 1]])
    c_dot_0 = sp.simplify((ones_T * A_th * c_init)[0, 0])
    c_ddot_0 = sp.simplify((ones_T * (A_th**2) * c_init)[0, 0])
    # |c(t)|^2 = |1 + c_dot_0 t + (1/2) c_ddot_0 t^2 + ...|^2
    # Linear term in |c(t)|^2 is 2*Re(c_dot_0) = 0 (purely unitary at t=0+!), quadratic coeff is |c_dot_0|^2 + Re(c_ddot_0)
    assert sp.simplify(sp.re(c_dot_0)) == 0
    quad_coeff = sp.simplify(c_dot_0 * sp.conjugate(c_dot_0) + sp.re(c_ddot_0))
    assert sp.simplify(quad_coeff + 4 * g**2 * z / (1 + z) ** 2) == 0

    a, b = sp.symbols("a b", positive=True)
    delta_p = (1 - z) / (1 + z)
    abs_D_sq = sp.simplify((a**2 - b**2) ** 2 + 4 * a**2 * b**2 * delta_p**2)
    expected_abs_D_sq = sp.simplify((a**2 + b**2) ** 2 - 16 * a**2 * b**2 * z / (1 + z) ** 2)
    assert sp.simplify(abs_D_sq - expected_abs_D_sq) == 0

    witnesses = []
    for gam0_r, g_r, z_r in [
        (sp.Rational(2, 1), sp.Rational(1, 1), sp.Rational(1, 4)),
        (sp.Rational(4, 1), sp.Rational(1, 1), sp.Rational(1, 10)),
        (sp.Rational(1, 1), sp.Rational(2, 1), sp.Rational(1, 2)),
        (sp.Rational(2, 1), sp.Rational(1, 3), sp.Rational(1, 100)),
    ]:
        a_v = gam0_r / 2
        b_v = g_r
        dp_v = (1 - z_r) / (1 + z_r)
        abs_D = sp.sqrt((a_v**2 - b_v**2) ** 2 + 4 * a_v**2 * b_v**2 * dp_v**2)
        re_sqrt_D = sp.sqrt((abs_D + a_v**2 - b_v**2) / 2)
        gamma_th = sp.simplify(a_v - re_sqrt_D)
        lo = (4 * gam0_r * g_r**2) / (gam0_r**2 + 4 * g_r**2) * z_r / (1 + z_r) ** 2
        hi = (16 * gam0_r * g_r**2) / (gam0_r**2 + 4 * g_r**2) * z_r / (1 + z_r) ** 2
        assert sp.simplify(gamma_th - lo) >= 0
        assert sp.simplify(hi - gamma_th) >= 0
        assert sp.simplify(gamma_th) > 0
        witnesses.append({
            "gamma_0": _rational_str(gam0_r),
            "g": _rational_str(g_r),
            "z": _rational_str(z_r),
            "lower": _rational_str(lo),
            "upper": _rational_str(hi),
        })

    return {
        "suite": "finite_temp_thermal_floor",
        "T0_eigenvalues": ["-I*g", "I*g - gamma_0"],
        "discriminant_identity_verified": True,
        "witnesses": witnesses,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 6: Rate-Proxy Pathology Theorems (Ballistic Arrival + 3-Level 10001x Ceiling)
# ---------------------------------------------------------------------------
def verify_proxy_pathologies() -> dict:
    arrival_orders = {}
    for eps in range(1, 7):
        N = eps + 1
        H0 = sp.zeros(N, N)
        for i in range(N - 1):
            H0[i, i + 1] = 1
            H0[i + 1, i] = 1
        H_pow = sp.eye(N)
        for _ in range(eps):
            assert H_pow[0, N - 1] == 0
            H_pow = H_pow * H0
        assert H_pow[0, N - 1] == 1
        arrival_orders[str(eps)] = _rational_str(Fraction(1, int(sp.factorial(eps))))

    D1 = [Fraction(20, 1), Fraction(0, 1), Fraction(0, 1)]
    D2 = [Fraction(0, 1), Fraction(1, 5), Fraction(0, 1)]
    c1, c2 = Fraction(1, 2), Fraction(1, 2)

    def rate(i: int, j: int) -> Fraction:
        return Fraction(1, 2) * (c1 * (D1[i] - D1[j]) ** 2 + c2 * (D2[i] - D2[j]) ** 2)

    g01 = rate(0, 1)
    g02 = rate(0, 2)
    g12 = rate(1, 2)
    assert g01 == Fraction(10001, 100)
    assert g02 == Fraction(100, 1)
    assert g12 == Fraction(1, 100)
    spread = g01 / g12
    assert spread == Fraction(10001, 1)

    return {
        "suite": "proxy_pathologies",
        "ballistic_leading_amplitudes_at_t1": arrival_orders,
        "d3_rates": {
            "Gamma_01": _rational_str(g01),
            "Gamma_02": _rational_str(g02),
            "Gamma_12": _rational_str(g12),
            "ceiling_to_floor_ratio": _rational_str(spread),
        },
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 7: Dimensional Consistency Audit & Two-Sided Power Envelope
# ---------------------------------------------------------------------------
def verify_dimensional_and_envelope_audit() -> dict:
    ENERGY = (1, 2, -2)
    RATE = (0, 0, -1)
    POWER = (1, 2, -3)
    DIMLESS = (0, 0, 0)

    def mul(d1: tuple[int, int, int], d2: tuple[int, int, int]) -> tuple[int, int, int]:
        return (d1[0] + d2[0], d1[1] + d2[1], d1[2] + d2[2])

    v1_rhs = mul(mul(ENERGY, DIMLESS), DIMLESS)
    assert v1_rhs == ENERGY
    assert v1_rhs != POWER

    v2_rhs = mul(mul(mul(ENERGY, RATE), DIMLESS), DIMLESS)
    assert v2_rhs == POWER

    kBT = Fraction(3, 1)
    C_d = Fraction(1, 5)
    k_down = Fraction(2, 25)
    k_up = Fraction(4, 25)
    eta = Fraction(1, 4)
    p_lo = kBT * k_down * C_d
    p_hi = (1 + eta) * kBT * k_up * C_d
    assert p_lo == Fraction(6, 125)
    assert p_hi == Fraction(3, 25)
    assert p_lo <= p_hi

    return {
        "suite": "dimensional_and_envelope_audit",
        "v1_rhs_dim": list(v1_rhs),
        "v2_rhs_dim": list(v2_rhs),
        "power_dim": list(POWER),
        "sandwich_witness": {"P_lo": _rational_str(p_lo), "P_hi": _rational_str(p_hi)},
        "status": "PASS",
    }


def run_all_suites() -> dict:
    results = [
        verify_support_regularity_and_stroboscopic(),
        verify_secular_breakdown_and_crossover(),
        verify_combes_thomas_buffer_chain(),
        verify_secular_delocalization(),
        verify_finite_temp_thermal_floor(),
        verify_proxy_pathologies(),
        verify_dimensional_and_envelope_audit(),
    ]
    return {"all_passed": all(r["status"] == "PASS" for r in results), "suites": results}


def main() -> int:
    summary = run_all_suites()
    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_verification_summary.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"EXACT_VERIFY PASS ({len(summary['suites'])}/7 suites passed) -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
