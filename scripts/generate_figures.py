"""
Generate 3 publication-quality 300-DPI figures for Paper 105:
  fig1_ppt2_orbit_geometry_and_facets.png
  fig2_arf_parity_dichotomy_and_odd_witness.png
  fig3_even_n_irreducible_bound_magic_phase.png
Author: Lluis Eriksson (CC-BY-4.0)
"""

from __future__ import annotations

import json
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
CERT_DIR = ROOT / "certificates"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
})


def make_fig1() -> None:
    # Panel (a): Max eigenvalue lambda_max(E(A_j)) across all 192 Orbit-2 channels for all 8 STAB_2 facet orbits
    # Panel (b): Non-identity Pauli l_1 norm separation EB_2 <= 3 vs Orbit-2 PPT_2 (||lambda||_1 = 5)
    orbits = [
        ("F1\n(240)", 1.00000000, True),
        ("F2\n(192)", math.sqrt(5) / 3.0, False),
        ("F3\n(3840)", 0.86351051, False),
        ("F4\n(5760)", 0.85931182, False),
        ("F5\n(1920)", 1.00000000, True),
        ("F6\n(2304)", 0.72963369, False),
        ("F7\n(5760)", 0.86819753, False),
        ("F8\n(2304)", 0.81275791, False),
    ]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.45, 1.0]})

    labels = [o[0] for o in orbits]
    vals = [o[1] for o in orbits]
    colors = ["#c0392b" if o[2] else "#2980b9" for o in orbits]
    bars = ax1.bar(range(len(orbits)), vals, color=colors, edgecolor="#1a252f", linewidth=0.9, width=0.62)
    ax1.axhline(1.0, color="#1a252f", linestyle="--", linewidth=1.3, label=r"$\mathrm{STAB}_2$ boundary ($\lambda_{\max} = 1$)")
    for b, v, (_, _, tight) in zip(bars, vals, orbits):
        lbl = "1.000\n(tight)" if tight else f"{v:.3f}"
        ax1.text(b.get_x() + b.get_width() / 2.0, v + 0.018, lbl, ha="center", va="bottom", fontsize=7.8,
                 fontweight="bold" if tight else "normal", color="#922b21" if tight else "#1f3a52")
    ax1.set_xticks(range(len(orbits)))
    ax1.set_xticklabels(labels)
    ax1.set_ylim(0.0, 1.18)
    ax1.set_ylabel(r"$\max_{\mathcal{E} \in \mathcal{O}_2}\,\lambda_{\max}(\mathcal{E}(A_j))$")
    ax1.set_title(r"(a) Exact Certification of $I - \mathcal{E}(A_j) \succeq 0$ (8 Orbits $\times$ 192)")
    ax1.legend(loc="lower right", framealpha=0.95)

    # Panel (b): Pauli l_1 norm hierarchy for n=2 Pauli channels
    cats = ["Orbit 1\n(60 dephasing)\n$\\in \\mathrm{EB}_2$", "All $\\mathrm{EB}_2$\nCauchy-Schwarz\nceiling", "Orbit 2 ($\\mathcal{E}_{C_5}$)\n(192 bound ent.)\n$\\in \\mathrm{PPT}_2 \\setminus \\mathrm{EB}_2$"]
    heights = [3.0, 3.0, 5.0]
    bcols = ["#27ae60", "#7f8c8d", "#8e44ad"]
    b2 = ax2.bar(range(3), heights, color=bcols, edgecolor="#1a252f", linewidth=0.9, width=0.52)
    ax2.axhline(3.0, color="#27ae60", linestyle="--", linewidth=1.3, label=r"$\mathrm{EB}_2$ ceiling: $\sum_{a\neq II}|\lambda_a| \leq 2^2-1=3$")
    ax2.text(0, 3.12, "3.0", ha="center", va="bottom", fontsize=9, fontweight="bold")
    ax2.text(1, 3.12, "$\\leq 3.0$", ha="center", va="bottom", fontsize=9, fontweight="bold")
    ax2.text(2, 5.12, "5.0 ($>3$)", ha="center", va="bottom", fontsize=9, fontweight="bold", color="#6c3483")
    ax2.annotate(
        "PPT bound-entangled\nyet magic-breaking!",
        xy=(2.0, 4.45), xytext=(0.65, 4.55),
        arrowprops=dict(arrowstyle="->", color="#6c3483", lw=1.2),
        fontsize=8.3, color="#6c3483", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.3", facecolor="#f5eef8", edgecolor="#8e44ad", lw=0.8),
    )
    ax2.set_xticks(range(3))
    ax2.set_xticklabels(cats, fontsize=8.3)
    ax2.set_ylim(0.0, 5.85)
    ax2.set_ylabel(r"Non-identity Pauli $\ell_1$ norm $\sum_{a \neq II} |\lambda_a(\mathcal{E})|$")
    ax2.set_title(r"(b) Strict Separation $\mathrm{EB}_2 \subsetneq \mathrm{PPT}_2 \subseteq \mathrm{MB}_2$")
    ax2.legend(loc="lower left", framealpha=0.95, fontsize=8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_ppt2_orbit_geometry_and_facets.png")
    plt.close(fig)


def make_fig2() -> None:
    # Panel (a): Even/Odd Arf-Invariant Parity Dichotomy (witness value 2^n * Tr(W_n F_n(|phi_+><phi_+|)) for n=2..10)
    # Panel (b): Universal odd-n witness margin and depolarizing noise threshold p_depol(n) for odd n=3..15
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    ns = list(range(2, 11))
    # For odd n: 2^n Tr(W_n rho_B) = 2 - 3/sqrt(2) = -0.12132034 (bound magic!)
    # For even n: rho_B = F_n(|phi_+><phi_+|) is IN STAB_n! Compute its expectation on W_n (which is >= 0 on STAB_n for odd n,
    # and on even n for |0^n><0^n| + |+^n><+^n| - (|0^n><+^n|+|+^n><0^n|) = 2(1-t)|phi_-><phi_-|, wait:
    # better plot the exact scaled witness violation for odd n vs Arf-0 stabilizer weight fraction N_+(2m)/2^{2m}!)
    odd_ns = [3, 5, 7, 9, 11, 13]
    p_depol_vals = []
    for n in odd_ns:
        num = 3.0 * math.sqrt(2.0) - 4.0
        den = 3.0 * math.sqrt(2.0) - 3.0 * (2.0 ** (-(n - 1) / 2.0))
        p_depol_vals.append(num / den)
    p_inf = (3.0 * math.sqrt(2.0) - 4.0) / (3.0 * math.sqrt(2.0))

    # Panel (a): Arf-0 vs Arf-1 exact stabilizer fractions for even n=2m (m=1..6)
    ms = [1, 2, 3, 4, 5, 6]
    even_ns = [2 * m for m in ms]
    f_arf0 = [(2 ** (m - 1) * (2 ** m + 1)) / (2 ** (2 * m)) for m in ms]
    f_arf1 = [(2 ** (m - 1) * (2 ** m - 1)) / (2 ** (2 * m)) for m in ms]
    x = np.arange(len(even_ns))
    w = 0.36
    ax1.bar(x - w / 2, f_arf0, width=w, color="#2980b9", edgecolor="#1a252f", label=r"Arf $=0$ fraction $\frac{1}{2}(1+2^{-m})$ ($\mathcal{F}_{2m}(\phi_+)$)")
    ax1.bar(x + w / 2, f_arf1, width=w, color="#e67e22", edgecolor="#1a252f", label=r"Arf $=1$ fraction $\frac{1}{2}(1-2^{-m})$ ($\mathcal{F}_{2m}(\phi_-)$)")
    ax1.axhline(0.5, color="#1a252f", linestyle=":", linewidth=1.2, label=r"Asymptotic balance $1/2$")
    ax1.annotate("n=2: 3 vs 1", xy=(0 - w / 2, 0.75), xytext=(0.45, 0.84),
                 arrowprops=dict(arrowstyle="->", lw=1.0), fontsize=8.3, fontweight="bold")
    ax1.annotate("n=4: 280 vs 168", xy=(1 - w / 2, 0.625), xytext=(1.55, 0.72),
                 arrowprops=dict(arrowstyle="->", lw=1.0), fontsize=8.3, fontweight="bold")
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"n={n}" for n in even_ns])
    ax1.set_ylim(0.0, 0.96)
    ax1.set_ylabel("Fraction of nondegenerate quadratic forms")
    ax1.set_title(r"(a) Even-$n$ Collapse $\mathcal{F}_{2m}(|\phi_\pm\rangle\langle\phi_\pm|) \in \mathrm{STAB}_{2m}$")
    ax1.legend(loc="lower right", framealpha=0.95, fontsize=7.8)

    # Panel (b): Odd-n depolarizing noise threshold p_depol(n)
    ax2.plot(odd_ns, [100.0 * v for v in p_depol_vals], "o-", color="#c0392b", linewidth=2.0, markersize=6.5,
             label=r"Exact $p_{\mathrm{depol}}(n)$ via universal $W_n$")
    ax2.axhline(100.0 * p_inf, color="#2c3e50", linestyle="--", linewidth=1.3,
                label=rf"Asymptotic floor $1 - \frac{{2\sqrt{{2}}}}{{3}} \approx {100*p_inf:.2f}\%$")
    for n_v, pv in zip(odd_ns[:4], p_depol_vals[:4]):
        dx = 0.25 if n_v == 5 else 0.0
        dy = 0.42 if n_v == 5 else 0.35
        ax2.text(n_v + dx, 100.0 * pv + dy, f"{100*pv:.2f}%", ha="center", va="bottom", fontsize=8.0, color="#922b21")
    ax2.set_xticks(odd_ns)
    ax2.set_ylim(4.5, 10.3)
    ax2.set_xlabel("Odd qubit number $n$")
    ax2.set_ylabel("Certified depolarizing robustness $p_{\\mathrm{depol}}(n)$ (%)")
    ax2.set_title(r"(b) Odd-$n$ Bound-Magic Witness Robustness ($c = \frac{3}{2\sqrt{2}}$)")
    ax2.legend(loc="upper right", framealpha=0.95)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_arf_parity_dichotomy_and_odd_witness.png")
    plt.close(fig)


def make_fig3() -> None:
    # Panel (a): Exact even-n critical mixing threshold delta_crit(n) vs universal floor 2(2-sqrt(2))/3
    # Panel (b): Scaled witness 2^n Tr(W_n G_n^(delta)) and non-factorizability ceiling 1-delta across delta in [0, 0.6]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    even_ns = [4, 6, 8, 10, 12, 14, 16, 18, 20]
    dc_vals = []
    for n in even_ns:
        t = 2.0 ** (-(n - 1) / 2.0)
        vz = 4.0 - 3.0 * math.sqrt(2.0)
        vf = ((5.0 - 3.0 * math.sqrt(2.0)) + (6.0 - 4.5 * math.sqrt(2.0)) * t) / (2.0 * (1.0 + t))
        dc_vals.append(-vz / (vf - vz))
    dc_inf = 2.0 * (2.0 - math.sqrt(2.0)) / 3.0

    ax1.fill_between(even_ns, 0.0, dc_vals, color="#d4efdf", alpha=0.75, label=r"Certified irreducible bound magic ($\rho_B^{(n)}(\delta) \in B_n \setminus \mathrm{STAB}_n$)")
    ax1.plot(even_ns, dc_vals, "s-", color="#1e8449", linewidth=2.0, markersize=6.0, label=r"Exact threshold $\delta_{\mathrm{crit}}(n)$")
    ax1.axhline(dc_inf, color="#1a5276", linestyle="--", linewidth=1.4, label=rf"Universal floor $\frac{{2(2-\sqrt{{2}})}}{{3}} \approx {dc_inf:.4f}$")
    ax1.axhline(1.0 / 3.0, color="#8e44ad", linestyle=":", linewidth=1.5, label=r"Canonical choice $\delta = 1/3$ (all even $n \geq 4$)")
    ax1.annotate(f"n=4: {dc_vals[0]:.4f}", xy=(4, dc_vals[0]), xytext=(6.0, 0.545),
                 arrowprops=dict(arrowstyle="->", lw=1.0), fontsize=8.3, fontweight="bold", color="#145a32")
    ax1.set_xticks(even_ns)
    ax1.set_ylim(0.0, 0.62)
    ax1.set_xlabel("Even qubit number $n$")
    ax1.set_ylabel(r"Mixing weight $\delta$ in $\mathcal{G}_n^{(\delta)} = (1-\delta)\mathcal{F}_Z^{(n)} + \delta \mathcal{F}_n$")
    ax1.set_title(r"(a) Universal Irreducible Even-$n$ Bound-Magic Phase Region")
    ax1.legend(loc="lower left", framealpha=0.95, fontsize=7.6)

    # Panel (b): Witness value 2^n Tr(W_n G_n^(delta)) vs delta for n=4, 6, inf
    ds = np.linspace(0.0, 0.60, 200)
    vz = 4.0 - 3.0 * math.sqrt(2.0)
    for n_lbl, t, col, ls in [
        (r"$n = 4$ ($t = 2^{-3/2}$)", 2.0 ** (-1.5), "#c0392b", "-"),
        (r"$n = 6$ ($t = 2^{-5/2}$)", 2.0 ** (-2.5), "#e67e22", "--"),
        (r"$n \to \infty$ ($t = 0$)", 0.0, "#2c3e50", "-."),
    ]:
        vf = ((5.0 - 3.0 * math.sqrt(2.0)) + (6.0 - 4.5 * math.sqrt(2.0)) * t) / (2.0 * (1.0 + t))
        ys = (1.0 - ds) * vz + ds * vf
        ax2.plot(ds, ys, linestyle=ls, color=col, linewidth=2.0, label=n_lbl)
    ax2.axhline(0.0, color="#1a252f", linewidth=1.2)
    ax2.axvline(1.0 / 3.0, color="#8e44ad", linestyle=":", linewidth=1.5, label=r"$\delta = 1/3$ ($\max_{P\neq I}|\mathrm{Tr}(P\rho)| = 2/3$)")
    ax2.axvspan(0.0, dc_inf, color="#d4efdf", alpha=0.35)
    ax2.set_xlim(0.0, 0.60)
    ax2.set_ylim(-0.28, 0.16)
    ax2.set_xlabel(r"Mixing weight $\delta$")
    ax2.set_ylabel(r"Scaled witness $2^n \mathrm{Tr}(W_n\,\mathcal{G}_n^{(\delta)}(|\phi_+^{(n)}\rangle\langle\phi_+^{(n)}|))$")
    ax2.set_title(r"(b) Certified Negative Witness Value Across $\delta$")
    ax2.legend(loc="upper left", framealpha=0.95, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_even_n_irreducible_bound_magic_phase.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_P105")
