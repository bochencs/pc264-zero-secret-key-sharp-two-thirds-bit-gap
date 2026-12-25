# PC-264: Entangled States with Zero Distillable Secret Key and the Sharp `2/3` Single-Bit Finite-Transcript Secrecy Floor

**Author:** Bo Chen (University of Hong Kong)

## Scope Summary

**Prior-art baseline and new contributions.** The negative answer to Physics Commons **`PC-264`** (*Can every bipartite entangled state yield secret key?*) and zero distillable secret key for the $d = 8$ negative-partial-transpose (NPT) Werner state $\rho_8 = (47 I_8 \otimes I_8 - 6\,\mathrm{SWAP}_8)/2960$ — together with its explicit rational one-copy certificate (coefficients $\frac{2331}{2173}$, $-\frac{3000}{2173}$, $\frac{11573}{4346}$) — were publicly established by **Faisal (`arXiv:2611.34921v2`, Theorem 2(b), Proposition 6, and Section VI)** (with a single-bit finite-transcript trace-norm floor of $\frac{1}{2}$, following OpenAI's September 2026 PPT bound of $\frac{1}{5}$). Moreover, via the crossed-coherence inequality for states admitting this type of certificate, **Gao (`Zenodo, doi:10.5281/zenodo.24663540`, 29 Nov 2026, Theorem 1, Sections 3–4, and Lemma 3)** bounds the root fidelity of the classical key output to an ideal $m$-valued key by $1/\sqrt{m}$, which by the standard trace-distance inequality $D = \frac{1}{2}\|\cdot\|_1 \ge 1 - F$ yields an unhalved trace-norm error of at least $2 - 2/\sqrt{m}$ — i.e., **$2 - \sqrt{2} \approx 0.586$** for one bit ($m = 2$) — and **Blakaj, Horodecki, Poszwa, Theurer, and Winczewski (`arXiv:2611.37775v2`, 21 Dec 2026, Theorems 5.1–5.2 and Eq. (79))** state the same bound explicitly. Building on Faisal's state and rational one-copy certificate and on the crossed-coherence inequality of Gao and Blakaj et al., the new contributions of this package are: (i) a complete **Lean 4.35.0 + Mathlib** machine-checked proof (`submission/Solution.lean`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the official target `exists_entangled_uniform_bit_gap` passing `lake comparator` against `Challenge.lean`, (ii) the **sharp single-bit finite-transcript constant $\gamma_*(2) = \frac{2}{3} \approx 0.667$** with its matching two-transcript ($m = 2$) public-coin protocol, improving the one-bit baseline from $2 - \sqrt{2} \approx 0.586$ to the exact universal maximum $\frac{2}{3}$, and (iii) for **non-square key sizes $d \ge 3$**, the sharper commuting-block lower bound $\mathcal{E}_d \ge \gamma_*(d) > 2 - 2/\sqrt{d}$ together with the matching $m = 2$ protocol attaining $\gamma_*(d)$:

1. **Sharp Non-Commuting Single-Bit Finite-Transcript Secrecy Floor $\gamma_*(2) = \frac{2}{3}$ (`Theorem 1`, `PC000264Proof.finiteTranscriptBitGap_two_thirds_of_oneCopy_certificate`)**:
   Establishes the sharp three-operator Schatten-$1$ inequality
   $$3\|A - S\|_1 + 3\|B - S\|_1 + 4\|\sqrt{A}\sqrt{B}\|_1 \ge \operatorname{tr} A + \operatorname{tr} B + 2\operatorname{tr} S$$
   for arbitrary (non-commuting) finite-dimensional positive semidefinite operators $A, B, S \succeq 0$ (`three_operator_bit_ineq`), and couples it with the $n$-copy crossed-coherence bound of Gao (`doi:10.5281/zenodo.24663540`, Lemma 3) and Blakaj et al. (`arXiv:2611.37775v2`, Theorem 5.1) (`sharp_crossed_coherence_of_oneCopy_certificate`) to prove the uniform single-bit error floor
   $$\mathcal{E}_2(W; X, Y, \sigma) \ge \frac{2}{3}$$
   across all copy counts $n \ge 1$, all purifications $W W^\dagger = \rho^{\otimes n}$, all finite transcript counts $m$, and all non-commuting positive semidefinite reference blocks $\sigma_t \succeq 0$ — improving the prior public one-bit bound from $2 - \sqrt{2} \approx 0.586$ (Gao, `doi:10.5281/zenodo.24663540`; Blakaj et al., `arXiv:2611.37775v2`, Eq. (79); following $\frac{1}{5}$ in OpenAI, 2026, and $\frac{1}{2}$ in Faisal, `arXiv:2611.34921v2`, Proposition 6) to the exact universal maximum $\frac{2}{3} \approx 0.667$ (gain $\sqrt{2} - \frac{4}{3} \approx 0.0809$). *(For $d \ge 3$, pairwise averaging of the $d = 2$ inequality gives only $\mathcal{E}_d \ge \frac{2}{3}$, which is weaker than the unconditional $2 - 2/\sqrt{d}$ bound of Gao and Blakaj et al. — e.g., $2 - 2/\sqrt{3} \approx 0.845$ at $d = 3$ and $1$ at $d = 4$ — and is therefore not an improvement.)*
2. **General-$d$ Two-Transcript Public-Coin Protocol & Commuting Lower Bound for Non-Square $d$ (`Theorem 2`, `PC000264Proof.finiteTranscriptBitGap_le_two_thirds`)**:
   Constructs an explicit two-transcript ($m = 2$) public-coin protocol achieving
   $$\mathcal{E}_d(W; X, Y, \sigma) = \gamma_*(d) := 2 - \frac{2\big(d + k(k + 1)\big)}{d(2k + 1)}, \qquad k := \lfloor \sqrt{d} \rfloor,$$
   with zero slack on **every** normalized bipartite quantum state $\rho_{AB}$ (proving unconditional optimality of $\gamma_*(2) = \frac{2}{3}$ at $d = 2$), and proves the matching lower bound $\mathcal{E}_d \ge \gamma_*(d)$ on commuting per-transcript blocks. Because $d(2k + 1)^2 - \big(d + k(k + 1)\big)^2 = (d - k^2)\big((k + 1)^2 - d\big)$, **when $d = k^2$ is a perfect square**, $\gamma_*(d) = 2 - \frac{2}{\sqrt{d}}$ coincides with the unconditional (non-commuting) bound of Gao (`doi:10.5281/zenodo.24663540`) and Blakaj et al. (`arXiv:2611.37775v2`, Eq. (79)), so $\mathcal{E}_d \ge \gamma_*(d)$ already holds there without the commuting assumption; the new general-$d$ ($d \ge 3$) results are specifically **(i) the sharper commuting lower bound $\mathcal{E}_d \ge \gamma_*(d) > 2 - 2/\sqrt{d}$ for non-square $d$, and (ii) the matching two-transcript protocol attaining $\gamma_*(d)$ for non-square $d$**.
3. **Explicit Rational SOS Presentation & Machine-Verified Lean 4 Formalization of Faisal's Certificate in $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$ (`Theorem 3`, `exists_entangled_uniform_bit_gap`)**:
   Embeds Faisal's $d = 8$ NPT Werner state $\rho_8 = (47 I_8 \otimes I_8 - 6\,\mathrm{SWAP}_8)/2960$ and explicit rational one-copy certificate (`arXiv:2611.34921v2`, Theorem 2(b) and Section VI, with coefficients $\frac{2331}{2173}$, $-\frac{3000}{2173}$, $\frac{11573}{4346}$) into $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$ as $\rho_*$ (together with non-Werner convex mixtures $\tau_\lambda = \lambda \rho_* + (1 - \lambda)|0, 1\rangle\langle 0, 1|$, $\lambda \in (0, 1]$), certifies entanglement via the Peres–Horodecki witness $\langle u_8, \tau_\lambda^{\Gamma_B} u_8 \rangle = -\frac{\lambda}{370} < 0$, and provides an explicit $4$-term $\mathbb{C}[S_3]$ Sum-of-Squares decomposition and $3 \times 3$ rational $\mathrm{LDL}^\top$ outer-product factorizations enabling direct kernel verification of all certificate positivity obligations inside Lean 4.35.0 without spectral diagonalization.

---

## Package Inventory

| File | Description |
|---|---|
| `PROOF.md` | Complete, uncompressed mathematical proof, prior-art comparison table, and verbatim bibliography |
| `paper.tex`, `paper.pdf` | Publication-grade LaTeX manuscript and compiled PDF (zero timestamps/machine metadata, 0 warnings, 0 bad boxes) |
| `paper/main.tex`, `paper/main.pdf` | Canonical manuscript mirror in `paper/` |
| `submission/Solution.lean` | Standalone Lean 4.35.0 + Mathlib formal proof resolving official `exists_entangled_uniform_bit_gap` (via `2/3` sharp theorem) |
| `lean/Challenge.lean`, `lean/Solution.lean` | Unmodified official challenge module and formal solution inside reproducible Lake project |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | Reproducible Lean `v4.35.0` configuration pointing to upstream GitHub `leanprover-community/mathlib4` (`v4.35.0`) |
| `check_lean.sh`, `lean_verification.log` | End-to-end Lean build (`-DwarningAsError=true`), forbidden-token check, `#print axioms` audit, and `lake comparator` verification |
| `verify_pc264.py`, `check_output.txt` | **100% pure Python 3 standard-library** (`python3 -I -B`) exact rational & operator verification suite (Suites 1–4) and execution log |
| `SHA256SUMS` | SHA-256 checksums of all package files |

---

## Clean-Room Reproduction

```bash
# 1. Pure Python 3 standard-library exact rational & operator verification (zero external dependencies)
/usr/bin/python3 -I -B verify_pc264.py

# 2. Lean 4.35.0 compilation (-DwarningAsError=true), #print axioms audit, and lake comparator check
./check_lean.sh
```
