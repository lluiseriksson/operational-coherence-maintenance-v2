"""Generate publication-quality vector PDF figures for ARR-2025-13JDAZFXPP81EBY4 v2.

Reads verified exact rational outputs from data/exact_verification_summary.json
and renders 3 clean two-panel vector PDF figures under figures/.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA = json.loads((ROOT / "data" / "exact_verification_summary.json").read_text(encoding="utf-8"))

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})

NAVY = "#143466"
CRIMSON = "#b22222"
TEAL = "#1b7870"
AMBER = "#c27803"
SLATE = "#4a5568"


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Stroboscopic finite-time maintenance power P_cyc^* / (k_B T gamma)
    u = np.logspace(-5, 0, 400)  # u = gamma * Delta t
    p_u = 0.5 * (1.0 - np.exp(-u))
    H2_u = -(p_u * np.log(p_u) + (1.0 - p_u) * np.log(1.0 - p_u))
    P_pure = H2_u / u
    ax1.semilogx(u, P_pure, color=CRIMSON, lw=2.2, label=r"Pure $|+\rangle\langle+|$ ($\delta=0$): $\sim \frac{1}{2}\ln(1/\gamma\Delta t)$")
    ax1.semilogx(u, 0.5 * np.log(1.0 / u), color=CRIMSON, lw=1.2, ls=":", alpha=0.8, label=r"Leading asymptote $\frac{1}{2}\ln(1/\gamma\Delta t)$")

    colors = [NAVY, TEAL, AMBER]
    for delta, col in zip([1e-1, 1e-2, 1e-3], colors):
        r0 = 1.0 - 2.0 * delta
        rt = r0 * np.exp(-u)
        C0 = math.log(2.0) + 0.5 * (1 + r0) * math.log(0.5 * (1 + r0)) + 0.5 * (1 - r0) * math.log(0.5 * (1 - r0))
        Ct = math.log(2.0) + 0.5 * (1 + rt) * np.log(0.5 * (1 + rt)) + 0.5 * (1 - rt) * np.log(0.5 * (1 - rt))
        P_mix = (C0 - Ct) / u
        lim_val = 0.5 * r0 * math.log((1.0 - delta) / delta)
        exp_lab = int(round(math.log10(delta)))
        ax1.semilogx(u, P_mix, color=col, lw=1.8, label=rf"Full-rank $\delta=10^{{{exp_lab}}}$ (limit {lim_val:.2f})")

    ax1.set_xlabel(r"Dimensionless stroboscopic cycle time $u = \gamma \Delta t$")
    ax1.set_ylabel(r"Normalized cycle power $P_{\mathrm{cyc}}^{\min} / (k_B T \gamma)$")
    ax1.set_title(r"(a) Pure-State Logarithmic Divergence vs. Full-Rank Plateau")
    ax1.set_ylim(0, 6.8)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Secular-vs-local crossover on 2-mode hybridized probe-sink
    # gam_loc = 1, Delta_0 = 2, r = 1/2 -> Omega(eps) = 2 * 2^{-eps}, eps_sec = log_2(4*2/1) = 3
    eps = np.linspace(0, 10, 400)
    gam_loc = 1.0
    Om = 2.0 * (0.5 ** eps)
    kappa_exact = np.where(
        Om >= gam_loc / 4.0,
        gam_loc / 4.0,
        gam_loc / 4.0 - np.sqrt(np.maximum(0.0, (gam_loc / 4.0) ** 2 - Om**2)),
    )
    kappa_sec = np.full_like(eps, gam_loc / 4.0)
    mask_over = eps >= 3.0
    lo_sand = 2.0 * (Om[mask_over] ** 2) / gam_loc
    hi_sand = 4.0 * (Om[mask_over] ** 2) / gam_loc

    ax2.semilogy(eps, kappa_sec, color=CRIMSON, lw=1.9, ls="--", label=r"Secular Davies plateau $\gamma_{\mathrm{loc}}/4$")
    ax2.fill_between(eps[mask_over], lo_sand, hi_sand, color=NAVY, alpha=0.18, label=r"Exact sandwich $[2\Omega^2/\gamma_{\mathrm{loc}},\,4\Omega^2/\gamma_{\mathrm{loc}}]$")
    ax2.semilogy(eps, kappa_exact, color=NAVY, lw=2.3, label=r"Exact non-secular $\kappa_{\mathrm{amp}}(\epsilon)$")
    ax2.axvline(3.0, color=AMBER, lw=1.6, ls="-.", label=r"Secular breakdown $\epsilon_{\mathrm{sec}}=\log_2(4\Delta_0/\gamma_{\mathrm{loc}})=3$")
    ax2.scatter([3.0], [0.25], color=AMBER, s=42, zorder=5)

    ax2.set_xlabel(r"Collar separation $\epsilon$ (with $\Omega(\epsilon)=2\cdot 2^{-\epsilon}$, $\gamma_{\mathrm{loc}}=1$)")
    ax2.set_ylabel(r"Probe amplitude decay rate $\kappa_{\mathrm{amp}}(\epsilon)/\gamma_{\mathrm{loc}}$")
    ax2.set_title(r"(b) Exact Secular-Breakdown & Overdamped Zeno Crossover")
    ax2.set_ylim(1e-5, 1.0)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig1_stroboscopic_secular_crossover.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Exact Combes-Thomas 12-decade rate inheritance vs criticality
    mu = 5.0
    eps_arr = np.arange(0, 21)
    # Exact closed form for mu=5, wb=2 (e^q = 2):
    G1N = np.array([(0.75) / (10.0 * (2.0**(e + 2) - 2.0**(-(e + 2))) / 2.0) for e in eps_arr])
    GNN = np.array([((2.0**(e + 1) - 2.0**(-(e + 1))) / 2.0) / (10.0 * (2.0**(e + 2) - 2.0**(-(e + 2))) / 2.0) for e in eps_arr])
    kappa_schur = (G1N**2) / (1.0 + GNN**2)
    c_min = (3.0 / 80.0) ** 2 / (1.0 + (1.0 / 20.0) ** 2)
    c_max = (1.0 / 20.0) ** 2
    lo_env = c_min * (0.25 ** eps_arr)
    hi_env = c_max * (0.25 ** eps_arr)

    # Criticality mu=2, wb=0: G_{1,eps+1} = 1/(4(eps+2)), G_{NN} = (eps+1)/(4(eps+2))
    G1N_crit = 1.0 / (4.0 * (eps_arr + 2.0))
    GNN_crit = (eps_arr + 1.0) / (4.0 * (eps_arr + 2.0))
    kappa_crit = (G1N_crit**2) / (1.0 + GNN_crit**2)

    ax1.fill_between(eps_arr, lo_env, hi_env, color=NAVY, alpha=0.22, label=r"Uniform sandwich $[c_{\min}4^{-\epsilon},\,c_{\max}4^{-\epsilon}]$")
    ax1.semilogy(eps_arr, kappa_schur, "o-", color=NAVY, ms=3.8, lw=1.8, label=r"Sub-gap ($\mu=5,\omega_b=2$): exact $\kappa_{\mathrm{Schur}}(\epsilon)$")
    ax1.semilogy(eps_arr, kappa_crit, "s--", color=CRIMSON, ms=3.5, lw=1.7, label=r"Critical ($\mu=2,\omega_b=0$): algebraic $\Theta(\epsilon^{-2})$")
    ax1.set_xlabel(r"Buffer separation $\epsilon = N - 1$")
    ax1.set_ylabel(r"Exact Schur-complement decay rate $\kappa_{\mathrm{Schur}}(\epsilon)$")
    ax1.set_title(r"(a) Exact 12-Decade Combes--Thomas Law vs. Critical Control")
    ax1.set_ylim(1e-16, 1e-1)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Exact T > 0 thermal fluctuator floor vs beta * Delta_gap
    x = np.linspace(0.2, 10.0, 400)  # x = beta * Delta_gap
    z = np.exp(-x)
    gam0, g = 2.0, 1.0
    a, b = gam0 / 2.0, g
    dp = (1.0 - z) / (1.0 + z)
    abs_D = np.sqrt((a**2 - b**2) ** 2 + 4.0 * a**2 * b**2 * dp**2)
    re_sqrt_D = np.sqrt(0.5 * (abs_D + a**2 - b**2))
    Gamma_th = a - re_sqrt_D
    pref = (4.0 * gam0 * g**2) / (gam0**2 + 4.0 * g**2)
    lo_th = pref * z / ((1.0 + z) ** 2)
    hi_th = 4.0 * pref * z / ((1.0 + z) ** 2)
    P_floor = Gamma_th / x  # k_B T * Gamma_th / Delta_gap = Gamma_th / (beta * Delta_gap)

    ax2.fill_between(x, lo_th, hi_th, color=TEAL, alpha=0.18, label=r"Non-perturbative sandwich $[1,\,4]\cdot \frac{4\gamma_0 g^2}{\gamma_0^2+4g^2}\frac{z}{(1+z)^2}$")
    ax2.semilogy(x, Gamma_th, color=TEAL, lw=2.2, label=r"Exact thermal dephasing floor $\Gamma_{\mathrm{th}}(\beta)$")
    ax2.semilogy(x, P_floor, color=AMBER, lw=2.0, ls="--", label=r"Thermal power scale $k_B T\Gamma_{\mathrm{th}}/\Delta_{\mathrm{gap}}=\Gamma_{\mathrm{th}}/(\beta\Delta_{\mathrm{gap}})$")
    ax2.set_xlabel(r"Inverse thermal gap ratio $x = \beta \Delta_{\mathrm{gap}}$ ($\gamma_0=2,\,g=1$)")
    ax2.set_ylabel(r"Separation-independent rate / power scale")
    ax2.set_title(r"(b) Finite-Temperature ($T>0$) Thermal-Activation Floor")
    ax2.set_ylim(1e-6, 2.0)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig2_combes_thomas_and_thermal.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # Panel (a): Exact secular zero-frequency jump-operator delocalization outside site N
    N_vals = np.arange(2, 21)
    w_ring = (N_vals - 1.0) / N_vals * 100.0
    w_open = (2.0 * N_vals - 1.0) / (2.0 * N_vals + 2.0) * 100.0

    ax1.plot(N_vals, w_ring, "o-", color=NAVY, lw=2.0, ms=4.2, label=r"Periodic ring: $w_{\mathrm{out}}^{\mathrm{ring}}(N) = 1 - 1/N$")
    ax1.plot(N_vals, w_open, "s-", color=TEAL, lw=2.0, ms=4.2, label=r"Open chain: $w_{\mathrm{out}}^{\mathrm{open}}(N) = \frac{2N-1}{2N+2}$")
    ax1.axhline(90.0, color=CRIMSON, lw=1.3, ls="--", label=r"$90\%$ delocalization benchmark ($N=10$ ring; $N=14$ open)")
    ax1.scatter([10], [90.0], color=CRIMSON, s=48, zorder=5)
    ax1.scatter([10], [19.0 / 22.0 * 100.0], color=TEAL, s=48, zorder=5)
    ax1.set_xlabel(r"Chain / ring size $N$")
    ax1.set_ylabel(r"Secular $S(0)$ weight outside coupling site $N$ (\%)")
    ax1.set_title(r"(a) Exact Finite-Size Secular Jump-Operator Delocalization")
    ax1.set_ylim(45, 100)
    ax1.set_xticks([2, 4, 6, 8, 10, 12, 14, 16, 18, 20])
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Proxy pathology diagnostics (ballistic false positive + d=3 ceiling vs floor)
    eps_b = np.arange(1, 11)
    amp_ballistic = np.array([1.0 / math.factorial(int(e)) for e in eps_b])
    ax2.semilogy(eps_b, amp_ballistic, "D-", color=CRIMSON, lw=2.0, ms=4.5, label=r"Gapless unitary ($\gamma_s=0$): $|U_{1,\epsilon+1}(1)| \sim 1/\epsilon!$")
    ax2.semilogy(eps_b, 0.5 ** (eps_b - 1), ":", color=SLATE, lw=1.5, label=r"Monotone upper bound $2^{-(\epsilon-1)}$ (no gap, no bath!)")

    # Inset bar comparison for d=3 ceiling vs floor
    inset = ax2.inset_axes([0.14, 0.14, 0.44, 0.38])
    bars = inset.bar([0, 1], [0.01, 100.01], color=[TEAL, AMBER], width=0.55)
    inset.set_xticks([0, 1])
    inset.set_xticklabels(["Floor\n$\\Gamma_{12}$", "Ceiling\n$\\Gamma_{01}$"])
    inset.set_yscale("log")
    inset.set_ylim(3e-3, 4e2)
    inset.set_title(r"$d=3$ spread: $10{,}001\times$", fontsize=8.0, pad=2)
    inset.tick_params(labelsize=7.5)
    for bar, txt in zip(bars, ["1/100", "10001/100"]):
        inset.text(bar.get_x() + bar.get_width() / 2.0, bar.get_height() * 1.25, txt, ha="center", va="bottom", fontsize=7.0)

    ax2.set_xlabel(r"Separation $\epsilon$ (unitary hopping $J=1$, fixed window $t=1$)")
    ax2.set_ylabel(r"Spurious arrival amplitude $|U_{1,\epsilon+1}(1)|$")
    ax2.set_title(r"(b) Rate-Proxy Pathologies: Arrival Artifact \& Ceiling Spread")
    ax2.set_ylim(1e-7, 5.0)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig3_secular_deloc_and_proxies.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    assert DATA["all_passed"] is True
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED 3 VECTOR PDF FIGURES in", FIG_DIR)


if __name__ == "__main__":
    main()
