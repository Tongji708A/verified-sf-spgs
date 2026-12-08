import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

EXP_DIR = os.path.dirname(os.path.abspath(__file__))
FIG_DIR = os.path.join(os.path.dirname(EXP_DIR), "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

with open(os.path.join(EXP_DIR, "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

atk = data["attacks"]
bm = data["benchmarks"]
st = data["storage_bytes"]
trials = float(data["trials"])

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.1,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.4,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 6.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.30, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): 1,000-Trial Attack & De-Anonymization Rates (%)
ax = axes[0]
labels_a = [
    "ATK-1a\nSp->Sm",
    "ATK-1b\nSm->Sp",
    "ATK-2a/b\nCorrM()",
    "ATK-3a\nGraft",
    "ATK-3b/d\nQuota",
    "ATK-4b\nV-DeAnon",
]
orig_rates = [
    100.0 * atk["atk1a_sp_to_sm_frame"]["orig"] / trials,
    100.0 * atk["atk1b_sm_to_sp_escal"]["orig"] / trials,
    100.0 * atk["atk2b_corrm_untraceable"]["orig"] / trials,
    100.0 * atk["atk3a_policy_graft"]["orig"] / trials,
    100.0 * atk["atk3b_quota_burn_dos"]["orig"] / trials,
    100.0 * (2.0 * (atk["atk4b_verifier_deanon"]["orig_wins"] / trials - 0.5)),
]
sf_rates = [
    100.0 * atk["atk1a_sp_to_sm_frame"]["sf_spgs"] / trials,
    100.0 * atk["atk1b_sm_to_sp_escal"]["sf_spgs"] / trials,
    100.0 * atk["atk2b_corrm_untraceable"]["sf_spgs"] / trials,
    100.0 * atk["atk3a_policy_graft"]["sf_kagat"] / trials,
    100.0 * atk["atk3b_quota_burn_dos"]["sf_kagat"] / trials,
    100.0 * (2.0 * atk["atk4b_verifier_deanon"]["sf_adv"]),
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w/2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="SPGS / k-AGAT")
b2 = ax.bar(x + w/2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="SF-SPGS / SF-kAGAT")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 2.5, "100%", ha="center", va="bottom", fontsize=6.5, color="#922B21", fontweight="bold")
for rect, val in zip(b2, sf_rates):
    lbl = "0%" if val < 0.5 else f"{val:.1f}%"
    dx = 0.04 if val >= 0.5 else 0.0
    ax.text(rect.get_x() + rect.get_width()/2 + dx, val + 2.5, lbl, ha="center", va="bottom", fontsize=6.5, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_ylabel("Exploit / De-Anon Advantage (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=6.5)
ax.set_title("(a) Falsification vs. SF-SPGS Repair")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=6.5)

# Panel (b): Same-Machine C11 Latency Scaling Across Building Host Count N in {16, 32, 64, 100}
ax2 = axes[1]
Ns = [row["N"] for row in bm]
iss_ms = [row["host_issue_ms"] for row in bm]
ver_ms = [row["verifier_check_ms"] for row in bm]
shw_ms = [row["guest_show_ms"] for row in bm]
ax2.plot(Ns, iss_ms, "o-", color="#1F618D", linewidth=1.6, markersize=4.8, label="Host Issue (4-rel. AOS)")
ax2.plot(Ns, ver_ms, "s--", color="#117A65", linewidth=1.6, markersize=4.6, label="Verifier Check (0 pair.)")
ax2.plot(Ns, shw_ms, "^-", color="#7D3C98", linewidth=1.6, markersize=4.8, label="Guest Show (129 B)")
ax2.set_xticks(Ns)
ax2.set_xlabel("Registered Building Hosts (N)")
ax2.set_ylabel("C11 Latency (ms)")
ax2.set_title("(b) SF-kAGAT Scaling Across Host Count N")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=6.7)

# Panel (c): Persistent Secret/Setup & Guest Show Footprint Comparison (Bytes, log10 scale)
ax3 = axes[2]
cats = ["IM Secret\nState (N=100)", "IM Total\n(N=100)", "Host Setup\nState", "Guest Show\nProof"]
orig_b = [st["orig_im_setup"], st["orig_im_setup"], st["orig_host_setup"], st["orig_guest_show"]]
sf_b = [st["sf_im_secret_key"], st["sf_im_total_N100"], st["sf_host_secret_plus_opkey"], st["sf_guest_show_proof"]]
xc = np.arange(len(cats))
r1 = ax3.bar(xc - w/2, orig_b, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Original k-AGAT")
r2 = ax3.bar(xc + w/2, sf_b, width=w, color="#117A65", edgecolor="#0E6251", linewidth=0.7, label="SF-kAGAT (Ours)")
ax3.set_yscale("log")
ax3.set_ylim(10, 80000)
for rect, v in zip(r1, orig_b):
    ax3.text(rect.get_x() + rect.get_width()/2, v * 1.16, f"{v}", ha="center", va="bottom", fontsize=6.3, color="#922B21", fontweight="bold")
for rect, v in zip(r2, sf_b):
    ax3.text(rect.get_x() + rect.get_width()/2, v * 1.16, f"{v}", ha="center", va="bottom", fontsize=6.3, color="#0E6251", fontweight="bold")
ax3.set_xticks(xc)
ax3.set_xticklabels(cats, fontsize=6.6)
ax3.set_ylabel("Footprint (Bytes, log scale)")
ax3.set_title("(c) Key & Proof Footprint Compression")
ax3.grid(axis="y", linestyle="--", alpha=0.35)
ax3.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.6)

pdf_path = os.path.join(FIG_DIR, "fig_spgs_evaluation.pdf")
png_path = os.path.join(FIG_DIR, "fig_spgs_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_SPGS_FIGURES_OK:", pdf_path, png_path)
