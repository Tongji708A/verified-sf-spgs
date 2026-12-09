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

conf = data["confirmed_simulations"]
bm = data["benchmarks"]
st = data["storage_bytes"]
trials = float(data["trials"])

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 8.9,
    "axes.labelsize": 8.3,
    "xtick.labelsize": 7.3,
    "ytick.labelsize": 7.7,
    "legend.fontsize": 6.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.30, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): 1,000-Trial Local C11 Simulation of Confirmed Findings (N = 16)
ax = axes[0]
labels_a = [
    "ATK-1a\nSp->Sm Frame",
    "ATK-3a\nk-AGAT Graft",
    "ATK-3c\nMsg-Free ZKP",
]
orig_rates = [
    100.0 * conf["atk1a_sp_to_sm_frame"]["sim_orig"] / trials,
    100.0 * conf["atk3a_policy_graft"]["sim_orig"] / trials,
    100.0 * conf["atk3c_repo_msg_omitted_zkp"]["sim_repo"] / trials,
]
sf_rates = [
    100.0 * conf["atk1a_sp_to_sm_frame"]["sf_spgs"] / trials,
    100.0 * conf["atk3a_policy_graft"]["sf_kagat"] / trials,
    100.0 * conf["atk3c_repo_msg_omitted_zkp"]["sf_kagat"] / trials,
]

x = np.arange(len(labels_a))
w = 0.34
b1 = ax.bar(x - w / 2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Simulated Baseline")
b2 = ax.bar(x + w / 2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="Candidate SF-SPGS / kAGAT")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 2.5, "100%", ha="center", va="bottom", fontsize=6.7, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 2.5, "0%", ha="center", va="bottom", fontsize=6.7, color="#154360", fontweight="bold")
ax.set_ylim(0, 150)
ax.set_ylabel("C11 Simulation Rate (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=7.0)
ax.set_title("(a) Confirmed-Issue Simulation (N=16)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=1, frameon=True, framealpha=0.95, fontsize=6.4)

# Panel (b): Same-Machine C11 Latency Scaling Across Registered Host Count N in {16, 32, 64, 100}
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
ax2.set_title("(b) Candidate SF-kAGAT Latency Scaling")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=6.6)

# Panel (c): State vs. O(N) Token Trade-Off at N = 100 (Bytes, log10 scale)
ax3 = axes[2]
cats = ["Server Setup\n(N=100)", "Host Setup\nState", "Guest Show\nProof", "Issued Token\n(N=100)"]
orig_b = [
    st["orig_paper_server_setup_charm_N100"],
    st["orig_paper_host_setup_charm"],
    st["orig_paper_guest_show_charm"],
    st["orig_paper_host_token_json"],
]
sf_b = [
    st["sf_registry_plus_opener_raw_N100"],
    st["sf_host_secret_plus_opkey_raw"],
    st["sf_guest_show_proof_raw"],
    st["sf_host_issue_tok_raw_N100"],
]
xc = np.arange(len(cats))
r1 = ax3.bar(xc - w / 2, orig_b, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Reported k-AGAT [1]")
r2 = ax3.bar(xc + w / 2, sf_b, width=w, color="#117A65", edgecolor="#0E6251", linewidth=0.7, label="Candidate SF-kAGAT")
ax3.set_yscale("log")
ax3.set_ylim(20, 240000)
for rect, v in zip(r1, orig_b):
    ax3.text(rect.get_x() + rect.get_width() / 2, v * 1.16, f"{v}", ha="center", va="bottom", fontsize=6.2, color="#922B21", fontweight="bold")
for rect, v in zip(r2, sf_b):
    ax3.text(rect.get_x() + rect.get_width() / 2, v * 1.16, f"{v}", ha="center", va="bottom", fontsize=6.2, color="#0E6251", fontweight="bold")
ax3.set_xticks(xc)
ax3.set_xticklabels(cats, fontsize=6.6)
ax3.set_ylabel("Size (Bytes, log scale)")
ax3.set_title("(c) State vs. O(N) Token Trade-Off")
ax3.grid(axis="y", linestyle="--", alpha=0.35)
ax3.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.4)

pdf_path = os.path.join(FIG_DIR, "fig_spgs_evaluation.pdf")
png_path = os.path.join(FIG_DIR, "fig_spgs_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_SPGS_FIGURES_OK:", pdf_path, png_path)
