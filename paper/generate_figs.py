#!/usr/bin/env python3
"""Generate 3 publication-grade vector PDF figures for the rescoped gravity positivity paper."""
import json
import math
import os
from fractions import Fraction
import numpy as np
from scipy.special import eval_legendre, eval_jacobi
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(BASE, "paper", "figs")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.4,
    "axes.labelsize": 10.0,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GOLD = "#E69F00"
C_DARK = "#222222"
C_GRAY = "#666666"


def save_fig(fig, name):
    pdf_path = os.path.join(FIG_DIR, f"{name}.pdf")
    fig.savefig(pdf_path, metadata={"Creator": "", "Producer": "", "Title": name, "CreationDate": None})
    plt.close(fig)
    print(f"Saved {pdf_path}")


# ==============================================================================
# FIGURE 1: All-D >= 5 Uncut Certificate & Pure 4D Einstein (R^4, R^3, D^4R^4)
# ==============================================================================
def make_fig1():
    d5 = json.load(open(os.path.join(BASE, "certs", "lean_pkg_sharp_D5.json")))
    fr = lambda p: float(Fraction(p[0], p[1]))
    c_lead = fr(d5["c_lead"])
    fu_c = [fr(c) for c in d5["fu_coeffs"]]

    # Exact Region II slice ratios from the 18 certified tau-slices (900 boxes)
    t_mids, t_lo_arr, t_hi_arr, ratios = [], [], [], []
    for sl in d5["region2"]["slices"]:
        tlo, thi = fr(sl["t_lo"]), fr(sl["t_hi"])
        acc = sum((fr(b["u_hi"]) - fr(b["u_lo"])) * fr(b["M_up"]) * fr(b["d_bar"]) for b in sl["boxes"])
        t_lo_arr.append(tlo)
        t_hi_arr.append(thi)
        t_mids.append(0.5 * (tlo + thi))
        ratios.append(acc / c_lead)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.05))

    # Left panel: D >= 5 Region II certified slice ratios + smearing profile inset
    widths = [hi - lo for lo, hi in zip(t_lo_arr, t_hi_arr)]
    ax1.bar(t_mids, ratios, width=[0.92 * w for w in widths], color="#B7DDF2",
            edgecolor=C_BLUE, linewidth=0.7, label=r"Certified box upper sum $\rho(\tau)/c_{\mathrm{lead}}$")
    ax1.axhline(27.0, color=C_ORANGE, ls="--", lw=1.6, label=r"Region II threshold $b_0 = 27$")
    ax1.axhline(max(ratios), color=C_BLUE, ls=":", lw=1.2,
                label=rf"Max slice ratio $= {max(ratios):.4f} < 27$")

    ax1.annotate(r"Strict margin across all" + "\n" + r"18 $\tau$-slices ($900$ boxes)",
                 xy=(t_mids[-1], ratios[-1]), xytext=(0.14, 28.1),
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0),
                 fontsize=8.0, color=C_BLUE, fontweight="bold")
    ax1.set_xlabel(r"Rescaled mass variable $\tau = r^2 M^2 / m^2 \in [0, (24/25)^2]$")
    ax1.set_ylabel(r"Region II envelope ratio $\rho(\tau) / c_{\mathrm{lead}}$")
    ax1.set_title(r"(a) All-$D\geq 5$ Uncut Region II Closure ($g_2 M^2 / (8\pi G_N) > -31.3296$)")
    ax1.set_xlim(0.0, (24.0 / 25.0) ** 2 + 0.02)
    ax1.set_ylim(0.0, 31.8)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="lower left", fontsize=7.5, frameon=True, framealpha=0.94)

    # Inset: degree-15 smearing profile f_u(u)
    ax_in1 = ax1.inset_axes([0.10, 0.29, 0.42, 0.31])
    ug = np.linspace(0.0, 1.0, 300)
    fval = np.zeros_like(ug)
    for k, ck in enumerate(fu_c):
        fval += ck * (ug ** k)
    ax_in1.axhline(0.0, color=C_GRAY, lw=0.7, ls=":")
    ax_in1.plot(ug, fval, "-", color=C_BLUE, lw=1.5)
    ax_in1.set_title(r"Degree-15 smearing $f_u(u)$", fontsize=7.5, pad=2,
                     bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.85))
    ax_in1.set_xlabel(r"$u = p/r$", fontsize=7.2, labelpad=1)
    ax_in1.set_xticks([0, 0.5, 1.0])
    ax_in1.tick_params(labelsize=7.0)
    ax_in1.grid(True, alpha=0.25)

    # Right panel: Pure 4D Einstein (R^4, R^3) at M/p_min = 10^4 (E_IR = 0) vs CLPS example & optimal SDPB
    L = math.log(1e4)
    eps4 = 1e-4
    R3_cert = 37.804852 * L - 62.767114 + 124.0 * eps4
    R4_cert = 15.794989 * L - 20.940258 + 21.0 * eps4
    c_mix = 0.03883904
    R3_clps_ex = 37.8 * L - 45.4
    R4_clps_ex = 14.1 * L - 15.5
    R3_clps_opt = 24.9 * L - 27.6
    R4_clps_opt = 12.3 * L - 13.5

    g4_top = R4_cert - c_mix * R3_cert
    poly_e = Polygon([(0, 0), (R4_cert, 0), (g4_top, R3_cert), (0, R3_cert)],
                     closed=True, facecolor="#D6EAF8", edgecolor=C_BLUE, lw=1.8, alpha=0.72,
                     label=r"Certified cone ($R^3 \cap R^4$, $E_{\mathrm{IR}}=0$)")
    ax2.add_patch(poly_e)

    # CLPS explicit deg-6 example Eqs. (3.4a)-(3.4b)
    g4_ex_top = R4_clps_ex - 0.04 * R3_clps_ex
    ax2.plot([0, g4_ex_top, R4_clps_ex], [R3_clps_ex, R3_clps_ex, 0], "--", color=C_ORANGE, lw=1.6,
             label="CLPS deg-6 example Eqs. (3.4a)–(3.4b)")
    # CLPS optimal SDPB Eqs. (4.4)-(4.5) rectangle
    ax2.plot([0, R4_clps_opt, R4_clps_opt], [R3_clps_opt, R3_clps_opt, 0], "-.", color=C_GREEN, lw=1.6,
             label="CLPS optimal SDPB Eqs. (4.4)–(4.5)")

    ax2.set_xlim(0, 140)
    ax2.set_ylim(0, 340)
    ax2.set_xlabel(r"Quartic $R^4$ coupling $g_4 M^6 / (8\pi G_N)$")
    ax2.set_ylabel(r"Cubic $R^3$ coupling $|\hat{g}_3|^2 M^8$")
    ax2.set_title(r"(b) Pure 4D Einstein Cone Region ($M/p_{\min}=10^4$, $E_{\mathrm{IR}}=0$)")
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="lower left", fontsize=7.4, frameon=True, framealpha=0.94)

    # Inset: exact sharp BKZ D^4 R^4 interval [-90/11, 6]
    ax_in2 = ax2.inset_axes([0.13, 0.30, 0.44, 0.20])
    ax_in2.axvspan(-90.0 / 11.0, 6.0, color=C_GREEN, alpha=0.35)
    ax_in2.axvline(-90.0 / 11.0, color=C_GREEN, lw=1.8)
    ax_in2.axvline(6.0, color=C_GREEN, lw=1.8)
    ax_in2.set_xlim(-11, 9)
    ax_in2.set_ylim(0, 1)
    ax_in2.set_yticks([])
    ax_in2.set_xticks([-90.0 / 11.0, 0, 6])
    ax_in2.set_xticklabels([r"$-\frac{90}{11}$", "0", "6"], fontsize=7.5)
    ax_in2.set_title(r"Exact $D^4R^4$ moment window $g_6'/g_6$", fontsize=7.4, pad=2)

    fig.tight_layout()
    save_fig(fig, "fig1_d5_and_einstein4d")


# ==============================================================================
# FIGURE 2: Einstein-Maxwell B=0 Obstruction (HMRV Table 2 vs Cancelled Functionals)
# ==============================================================================
def make_fig2():
    pts, wts = np.polynomial.legendre.leggauss(260)
    u = 0.5 * (pts + 1.0)
    w = 0.5 * wts

    hmrv_rows = {
        r"HMRV Table 2 ($\theta=\pi$, Ch. 2)": (11.0348, 33.0782, -14.4261, 199.92585, -507.1523, 273.2191, C_ORANGE, "-"),
        r"HMRV Table 2 ($\theta=\frac{7\pi}{8}$, Ch. 2)": (16.5636, 49.6517, -21.65410, 300.0060, -760.9365, 409.8483, C_PURPLE, "--"),
        r"HMRV Table 2 ($\theta=\frac{\pi}{2}$, Ch. 2)": (58.8508, -95.2201, -166.4664, -855.8213, 3129.6066, -2676.5321, C_GOLD, "-."),
    }

    t_val = 1e-3
    spins_even = sorted(set(
        list(range(2, 42, 2)) +
        list(range(44, 200, 10)) +
        list(range(200, 1000, 40)) +
        list(range(1000, 4100, 120))
    ))
    spins_ch2 = sorted(set(
        list(range(2, 42, 1)) +
        list(range(43, 200, 9)) +
        list(range(201, 1000, 39)) +
        list(range(1000, 4100, 120)) + [4000]
    ))
    z_hmrv = t_val * u**2
    Jl_hmrv = {l: eval_jacobi(l - 2, 0, 4, 1.0 - 2.0 * z_hmrv) for l in spins_ch2}

    def eval_cert(fname):
        c = json.load(open(os.path.join(BASE, "certs", fname)))
        R = float(Fraction(*c["R"]))
        phi1_c = [float(Fraction(*x)) for x in c["phi1_u"]]
        phi0_c = [float(Fraction(*x)) for x in c["phi0_u"]]
        phi1 = sum(ck * (u ** k) for k, ck in enumerate(phi1_c))
        phi0 = sum(ck * (u ** k) for k, ck in enumerate(phi0_c))
        z = t_val * (R * u) ** 2
        v1, v2 = [], []
        for l in spins_even:
            Pl = eval_legendre(l, 1.0 - 2.0 * z)
            k1 = (Pl - z) / (1.0 - z)
            k01 = l * (l + 1) * z**2 / (1.0 - z) - z * (1.0 - Pl) / (1.0 - z) ** 2
            v1.append(R * float(np.sum(w * (phi1 * k1 + phi0 * k01))))
        for l in spins_ch2:
            Jl = eval_jacobi(l - 2, 0, 4, 1.0 - 2.0 * z)
            k2 = Jl + z / (1.0 + z)
            k02 = -l * (l + 1) * z**2 / (1.0 + z) + z * (1.0 + 7.0 * z - (1.0 + z) * Jl) / (1.0 + z)
            v2.append(R * float(np.sum(w * (phi1 * k2 + phi0 * k02))))
        return np.array(v1), np.array(v2)

    glob_ch1, glob_ch2 = eval_cert("cert_em_globalwgc.json")
    mix_ch1, mix_ch2 = eval_cert("cert_em_mixedwgc.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left panel: HMRV Table 2 under s = -1 crossing negative at high spin due to B_flip > 0
    ax1.axvspan(2, 40, color="#FFF3CD", alpha=0.8, label=r"HMRV dense grid ($\ell \leq 40$, Eq. (C.1))")
    ax1.axvline(200, color="#777777", ls=":", lw=1.1, label=r"HMRV max sampled spin ($\ell = 200$)")
    ell_bmax = 0.5 * 40.0 / math.sqrt(t_val)
    ax1.axvline(ell_bmax, color="#1F4E79", ls="--", lw=1.25, label=r"HMRV $B_{\max}=40$ window ($\ell \approx 632$)")
    ax1.axhline(0.0, color="k", lw=1.0)
    for lbl, (c1, c2, c3, d1, d2, d3, col, ls) in hmrv_rows.items():
        phi1 = (1.0 - u) ** 3 * (c1 * u + c2 * u**2 + c3 * u**3)
        phi0 = (1.0 - u) ** 3 * (d1 * u + d2 * u**2 + d3 * u**3)
        vals = []
        for l in spins_ch2:
            Jl = Jl_hmrv[l]
            k2 = Jl + z_hmrv / (1.0 + z_hmrv)
            k02 = -l * (l + 1) * z_hmrv**2 / (1.0 + z_hmrv) + z_hmrv * (1.0 + 7.0 * z_hmrv - (1.0 + z_hmrv) * Jl) / (1.0 + z_hmrv)
            vals.append(float(np.sum(w * (phi1 * k2 - phi0 * k02))))
        ax1.plot(spins_ch2, vals, ls, color=col, lw=1.7, label=lbl)

    ax1.axhspan(-1e-2, 0.0, color="#FADBD8", alpha=0.5)
    ax1.set_xscale("log")
    ax1.set_yscale("symlog", linthresh=1e-4, linscale=0.4)
    ax1.set_yticks([1.0, 1e-1, 1e-2, 1e-3, 1e-4, 0.0, -1e-4, -1e-3])
    ax1.set_xlim(2, 4200)
    ax1.set_ylim(-2.8e-3, 4.5)
    ax1.annotate(r"High-spin negativity (outside $B_{\max}=40$)" + "\n" + r"($-1.29\times 10^{-3}$ at $\ell=4000$, $\theta=\pi$, $bM\approx 253$)",
                 xy=(3700, -1.25e-3), xytext=(3.0, -1.55e-3),
                 bbox=dict(facecolor="white", alpha=0.88, edgecolor="none", pad=1.5),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.1),
                 fontsize=7.2, color="#A04000", fontweight="bold")
    ax1.set_xlabel(r"Heavy spin $\ell$ (fixed $t = M^2/m^2 = 10^{-3}$)")
    ax1.set_ylabel(r"Uncut smeared functional $\mathcal{F}_0(\ell, t)$")
    ax1.set_title(r"(a) HMRV Table 2 ($s=-1$, Ch. 2): $B \neq 0$ Crossing")
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper right", fontsize=6.8, frameon=True, framealpha=0.92)

    # Right panel: Simultaneously cancelled A=B=0 uncut functionals
    ax2.loglog(spins_even, glob_ch1, "-", color=C_BLUE, lw=1.8, label=r"$\beta$-indep. $F^4$ Ch. 1 ($\beta_{\mathrm{hel}}=0$)")
    ax2.loglog(spins_ch2, glob_ch2, "--", color=C_SKY, lw=1.6, label=r"$\beta$-indep. $F^4$ Ch. 2 ($\beta_{\mathrm{hel}}=4$)")
    ax2.loglog(spins_even, mix_ch1, "-", color=C_GREEN, lw=1.8, label=r"Mixed $F^4$–$F^2W$ Ch. 1 ($\beta_{\mathrm{hel}}=0$)")
    ax2.loglog(spins_ch2, mix_ch2, "--", color="#66C2A5", lw=1.6, label=r"Mixed $F^4$–$F^2W$ Ch. 2 ($\beta_{\mathrm{hel}}=4$)")

    sp_arr = np.array(spins_ch2, dtype=float)
    mask_f = (sp_arr * (sp_arr + 1.0) * t_val) > 220.0
    floor_ref = (1.0 / 2000.0) * (t_val**2) * (sp_arr[mask_f] * (sp_arr[mask_f] + 1.0) * t_val - 220.0)
    ax2.loglog(sp_arr[mask_f], floor_ref, ":", color=C_DARK, lw=1.4,
               label=r"$F_{\mathrm{sub}}$ floor ($t^2[\ell(\ell+1)t-220]/2000$)")

    ax2.annotate(r"Exact $A = B = 0$ cancellation" + "\n" + r"$\Rightarrow$ uncut positivity $\forall\ell$",
                 xy=(1400, glob_ch1[-8]), xytext=(75, 2.2),
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.1),
                 fontsize=7.8, color=C_BLUE, fontweight="bold")

    ax2.set_xlabel(r"Heavy spin $\ell$ (fixed $t = M^2/m^2 = 10^{-3}$)")
    ax2.set_ylabel(r"Uncut smeared functional $\mathcal{F}_0(\ell, t) > 0$")
    ax2.set_title(r"(b) Forward-Cancelled ($A = B = 0$) Uncut Functionals")
    ax2.set_xlim(2, 4200)
    ax2.set_ylim(1e-6, 40)
    ax2.grid(True, which="both", alpha=0.25, ls="--")
    ax2.legend(loc="lower left", fontsize=7.2, frameon=True, framealpha=0.94)

    fig.tight_layout()
    save_fig(fig, "fig2_highspin_obstruction")


# ==============================================================================
# FIGURE 3: Certified 4D Einstein-Maxwell Cone Bounds (E_IR = 0 slice)
# ==============================================================================
def make_fig3():
    c_g = json.load(open(os.path.join(BASE, "certs", "cert_em_globalwgc.json")))
    c_m = json.load(open(os.path.join(BASE, "certs", "cert_em_mixedwgc.json")))
    c_f = json.load(open(os.path.join(BASE, "certs", "cert_em_f2wcausality.json")))

    fr = lambda p: float(Fraction(p[0], p[1]))
    Ag, Bg = fr(c_g["A_exact"]), fr(c_g["B_M_exact"])
    Am, Bm, kap = fr(c_m["A_exact"]), fr(c_m["B_M_exact"]), fr(c_m["L1_4p2"])
    Af, Bf, lam = fr(c_f["A_exact"]), fr(c_f["B_M_exact"]), fr(c_f["L1_1"])

    L = math.log(1e5)
    eps = 1e-5

    def delta_A_exact(c_obj, eps_val):
        R_val = fr(c_obj["R"])
        u_val = eps_val / R_val
        return R_val * sum(fr(c_obj["phi1_u"][k]) * (u_val ** (k + 1)) / (k + 1) for k in range(len(c_obj["phi1_u"])))

    dAg = delta_A_exact(c_g, eps)
    dAm = delta_A_exact(c_m, eps)
    dAf = delta_A_exact(c_f, eps)
    Pg = Ag * L - Bg + 121.0 * eps
    Pm = Am * L - Bm + 18.0 * eps
    Pf = Af * L - Bf + 133.0 * eps

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.05))

    g2_min = -Pg / (1.0 - dAg)
    b2_gm = (-Pm - (1.0 - dAm) * g2_min) / kap
    b2_gf = (lam - dAf) * g2_min + Pf
    g2_m0 = -Pm / (1.0 - dAm)
    g2_max = 420.0
    b2_max_right = (lam - dAf) * g2_max + Pf

    poly_pts = [(g2_m0, 0.0), (g2_max, 0.0), (g2_max, b2_max_right), (g2_min, b2_gf), (g2_min, b2_gm)]
    ax1.add_patch(Polygon(poly_pts, closed=True, facecolor="#D6EAF8", edgecolor="none", alpha=0.72,
                          label=r"Certified cone region ($E_{\mathrm{IR}}=0$)"))

    gs = np.linspace(-360, 420, 400)
    ax1.axvline(g2_min, color=C_BLUE, lw=1.9, label=rf"$\beta$-indep. $F^4$: $g_2 M^2 M_P^2 \geq {g2_min:.1f}$")
    ax1.plot(gs, (-Pm - (1.0 - dAm) * gs) / kap, "-", color=C_GREEN, lw=1.9,
             label=rf"Mixed $F^4$–$F^2W$: $g_2 + 0.640\,\beta^2 \geq {g2_m0:.1f}$")
    ax1.plot(gs, (lam - dAf) * gs + Pf, "-", color=C_ORANGE, lw=1.9,
             label=rf"$F^2W$ ceiling: $\beta^2 \leq \frac{{1}}{{3}}g_2 + {Pf:.1f}$")
    ax1.plot(gs[gs >= 0], 0.25 * gs[gs >= 0], "--", color=C_DARK, lw=1.35,
             label=r"Tree spin-2 ray ($\beta^2 M^4 = \frac{1}{4}g_2 M^2 M_P^2$)")

    hmrv_ex2_x = -11.0348 * L + 12.6822
    ax1.scatter([hmrv_ex2_x], [0.0], color=C_ORANGE, marker="x", s=55, zorder=7, lw=1.8)
    ax1.annotate(r"HMRV Ex. 2 ($\beta=0$): " + rf"${hmrv_ex2_x:.1f}$",
                 xy=(hmrv_ex2_x, 0.0), xytext=(-15, -62),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=0.95),
                 fontsize=7.6, color=C_ORANGE)

    ax1.axhline(0, color=C_GRAY, lw=0.7)
    ax1.axvline(0, color=C_GRAY, lw=0.7)
    ax1.set_xlim(-360, 380)
    ax1.set_ylim(-90, 620)
    ax1.set_xlabel(r"$g_2 M^2 M_P^2 = 8(\alpha_1 + \alpha_2) M^2 M_P^2$")
    ax1.set_ylabel(r"$\beta^2 M^4$ ($F^2 W$ coupling squared)")
    ax1.set_title(r"(a) Certified 4D EM Cone Wedge ($M/p_{\min} = 10^5$, $E_{\mathrm{IR}}=0$)")
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper left", fontsize=7.2, frameon=True, framealpha=0.94)

    # Right panel: Log-slope comparison in certified deep-IR domain ln(M/p_min) >= 10.8
    Ls = np.linspace(10.8, 25.0, 200)
    eps_arr = np.exp(-Ls)
    dAg_arr = np.array([delta_A_exact(c_g, float(e)) for e in eps_arr])
    dAm_arr = np.array([delta_A_exact(c_m, float(e)) for e in eps_arr])
    ax2.plot(Ls, -(Ag * Ls - Bg + 121.0 * eps_arr) / (1.0 - dAg_arr), "-", color=C_BLUE, lw=2.0,
             label=r"$\beta$-indep. $F^4$ (cone-certified, $E_{\mathrm{IR}}=0$)")
    ax2.plot(Ls, -(28.0033 * Ls - 42.9433), "--", color=C_SKY, lw=1.4, label=r"HMRV Ex. 1 ($-28.00\ln+42.94$)")
    ax2.plot(Ls, -(24.257 * Ls - 33.328), ":", color=C_BLUE, lw=1.4, label=r"HMRV SDPB global (App. C, $B_{\max}=40$)")
    ax2.plot(Ls, -(Am * Ls - Bm + 18.0 * eps_arr) / (1.0 - dAm_arr), "-", color=C_GREEN, lw=2.1,
             label=r"Mixed $F^4$–$F^2W$ at $\beta=0$ (cone-certified)")
    ax2.plot(Ls, -(11.0348 * Ls - 12.6822), "--", color=C_ORANGE, lw=1.5, label=r"HMRV Ex. 2 ($\theta=\pi$, $-11.03\ln+12.68$)")
    ax2.plot(Ls, -(10.557 * Ls - 11.659), ":", color=C_GREEN, lw=1.4, label=r"HMRV SDPB $\beta=0$ (App. C, $B_{\max}=40$)")

    ax2.set_xlabel(r"Infrared hierarchy $\ln(M / p_{\min})$ (fixed-$p_{\min}$ comparison)")
    ax2.set_ylabel(r"Conditional lower bound on $g_2 M^2 M_P^2$ ($E_{\mathrm{IR}}=0$)")
    ax2.set_title(r"(b) $F^4$ Lower Bounds vs. $\ln(M/p_{\min})$ (Deep-IR Cone)")
    ax2.set_xlim(10.6, 25.2)
    ax2.set_ylim(-820, 40)
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="lower left", fontsize=6.9, frameon=True, framealpha=0.94)

    c3_glob = fr(c_g["cutoff"]["c_imp_cubed"])
    secax = ax2.secondary_xaxis(
        "top",
        functions=(
            lambda x: (2.0 / 3.0) * x + (1.0 / 3.0) * np.log(c3_glob),
            lambda y: 1.5 * (y - (1.0 / 3.0) * np.log(c3_glob)),
        ),
    )
    secax.set_xlabel(r"Certified $\ln(M b_{\max}) = \frac{2}{3}\ln(M/p_{\min}) + \frac{1}{3}\ln c_{\mathrm{imp}}^3$ ($\beta$-indep.)", fontsize=7.8)
    secax.tick_params(labelsize=7.5)

    fig.tight_layout()
    save_fig(fig, "fig3_em_cone_bounds")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("ALL 3 FIGURES GENERATED SUCCESSFULLY.")
