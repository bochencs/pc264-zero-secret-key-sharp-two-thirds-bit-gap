# Entangled States with Zero Distillable Secret Key and the Sharp $\frac{2}{3}$ Single-Bit Finite-Transcript Secrecy Floor (`PC-264`)

## 1. Executive Summary and Prior-Art Comparison

### 1.1 Problem Statement and Main Resolution

Problem **`PC-264`** (*Can every bipartite entangled state yield secret key?*) asks whether every bipartite entangled state $\rho_{AB}$ on a finite-dimensional Hilbert space $\mathcal{H}_A \otimes \mathcal{H}_B$ can yield distillable secret key against a quantum eavesdropper holding the purifying system $E$ of $\rho_{AB}^{\otimes n}$ together with the complete public communication transcript of an arbitrary finite-round local operations and public communication (LOPC) protocol.

In the official Lean 4 formalization (`PC000264`), for an $n$-copy bipartite state $\rho^{\otimes n}$ (with registers grouped as `CopyBasis n A × CopyBasis n B`) and any purification coefficient matrix $W$ satisfying $W W^\dagger = \rho^{\otimes n}$, a finite public-transcript one-bit key-distillation attempt with $m$ transcript branches consists of positive semidefinite local effects $X_{t,i} \succeq 0$ on $\mathcal{H}_A^{\otimes n}$ ($i \in \{0, 1\}$), $Y_{t,j} \succeq 0$ on $\mathcal{H}_B^{\otimes n}$ ($j \in \{0, 1\}$), and reference Eve blocks $\sigma_t \succeq 0$ ($t \in \{0, \dots, m - 1\}$) satisfying the trace normalizations
$$\sum_{t=0}^{m-1} \sum_{i,j \in \{0,1\}} \operatorname{tr}\tau_{t,ij} = 1, \qquad \sum_{t=0}^{m-1} \operatorname{tr}\sigma_t = 1, \qquad \tau_{t,ij} := \big(W^\dagger (X_{t,i} \otimes Y_{t,j}) W\big)^\top.$$
The unhalved trace-norm secrecy-and-correctness error functional is
$$\mathcal{E}_2(W; X, Y, \sigma) := \sum_{t=0}^{m-1} \sum_{i,j \in \{0,1\}} \left\| \tau_{t,ij} - \delta_{ij} \frac{1}{2} \sigma_t \right\|_1,$$
where $\|M\|_1 := \operatorname{tr}\sqrt{M^\dagger M}$ denotes the unhalved Schatten-$1$ (trace) norm. More generally, for $d$-ary key extraction ($i, j \in \{0, \dots, d - 1\}$, $d \ge 2$), the corresponding functional is
$$\mathcal{E}_d(W; X, Y, \sigma) := \sum_{t=0}^{m-1} \sum_{i,j=0}^{d-1} \left\| \tau_{t,ij} - \delta_{ij} \frac{1}{d} \sigma_t \right\|_1.$$

The negative answer to `PC-264` and zero distillable secret key for the $d = 8$ negative-partial-transpose (NPT) Werner state $\rho_8 = \frac{47 I_8 \otimes I_8 - 6\,\mathrm{SWAP}_8}{2960}$ — together with its explicit rational one-copy certificate (with $S_3$ coefficients $\frac{2331}{2173}$, $-\frac{3000}{2173}$, $\frac{11573}{4346}$) and a single-bit finite-transcript trace-norm floor of $\frac{1}{2}$ (following OpenAI's September 2026 PPT construction with floor $\frac{1}{5}$) — were already publicly established by **Faisal (`arXiv:2611.34921v2`, Theorem 2(b), Proposition 6, and Section VI)** (see also Blakaj et al., `arXiv:2611.37775`). Building on Faisal's state and rational certificate, the new contributions of this work are: (i) a complete **machine-checked Lean 4.35.0 + Mathlib proof** of the official benchmark target `exists_entangled_uniform_bit_gap`, and (ii) the **sharp single-bit finite-transcript constant $\gamma_*(2) = \frac{2}{3}$** together with its matching $m = 2$ public-coin protocol (and general-$d$ commuting bound $\gamma_*(d)$), improving the prior $\frac{1}{2}$ floor to the exact universal optimum:

1. **Theorem 1 (Sharp $\frac{2}{3}$ Non-Commuting Single-Bit Secrecy Floor and Uniform $d$-ary Floor)**:
   For arbitrary finite-dimensional positive semidefinite operators $A, B, S \succeq 0$ (without any commutation assumption), we prove the sharp three-operator trace-norm inequality
   $$3\|A - S\|_1 + 3\|B - S\|_1 + 4\|\sqrt{A}\sqrt{B}\|_1 \ge \operatorname{tr} A + \operatorname{tr} B + 2\operatorname{tr} S.$$
   Coupling this inequality with the $n$-copy crossed-coherence bound $\|\sqrt{X_0 \otimes Y_0}\,\rho^{\otimes n}\sqrt{X_1 \otimes Y_1}\|_1 \le \sqrt{\operatorname{tr}(\rho^{\otimes n}(X_0 \otimes Y_1))\operatorname{tr}(\rho^{\otimes n}(X_1 \otimes Y_0))}$ for any state $\rho$ admitting a one-copy certified representation $(K_A, K_B, Q)$ proves the universal all-copy single-bit lower bound
   $$\mathcal{E}_2(W; X, Y, \sigma) \ge \gamma_*(2) := \frac{2}{3} \qquad \text{(halved trace distance } \ge \frac{1}{3}\text{)}$$
   for all $n \ge 1$, all purifications $W W^\dagger = \rho^{\otimes n}$, all finite transcript counts $m$, and all non-commuting positive semidefinite reference blocks $\sigma_t \succeq 0$. Averaging the $d = 2$ inequality over all $\binom{d}{2}$ key-value pairs with weight $\frac{1}{d - 1}$ further yields the unconditional non-commuting floor $\mathcal{E}_d(W; X, Y, \sigma) \ge \frac{2}{3}$ for every $d \ge 2$.
2. **Theorem 2 (Exact Two-Transcript Public-Coin Achievability for All $d \ge 2$ and Commuting-Block Sharpness)**:
   Let $d \ge 2$ and $k := \lfloor \sqrt{d} \rfloor$, and define the piecewise-rational sequence
   $$\gamma_*(d) := 2 - \frac{2\big(d + k(k + 1)\big)}{d(2k + 1)}.$$
   - **(a) Universal two-transcript upper bound**: For **every** integer $d \ge 2$, **every** bipartite density operator $\rho_{AB}$ (including pure product states $\ket{0,0}\!\bra{0,0}$ and arbitrary entangled states), every $n \ge 1$, and every purification $W W^\dagger = \rho^{\otimes n}$, we construct an explicit $m = 2$ public-coin protocol with rational weights $p_0 = \frac{k^2((k+1)^2 - d)}{d(2k + 1)}$, $p_1 = 1 - p_0$, $s_0 = \frac{d}{k^2}p_0$, $s_1 = 1 - s_0$ achieving $\mathcal{E}_d(W; X, Y, \sigma) = \gamma_*(d)$ with zero slack. At $d = 2$ ($k = 1$), $p_0 = \frac{1}{3}, s_0 = \frac{2}{3}, p_1 = \frac{2}{3}, s_1 = \frac{1}{3}$ gives $\mathcal{E}_2 = \frac{2}{3}$, proving unconditionally that **no constant larger than $\frac{2}{3}$ can hold for any quantum state**.
   - **(b) Exact general-$d$ lower bound for commuting per-transcript blocks**: Whenever $(\tau_{t,00}, \dots, \tau_{t,d-1,d-1}, \sigma_t)$ commute within each transcript $t$ (including all classical post-processing transcripts and diagonal dephased Eve references), we prove the sharp $d$-ary inequality
     $$(2k + 1)\sum_{i=0}^{d-1} \|A_i - S\|_1 + 2\sum_{0 \le i \neq j < d} \|\sqrt{A_i}\sqrt{A_j}\|_1 \ge (2k - 1)\sum_{i=0}^{d-1} \operatorname{tr} A_i + \Big((2k + 1)d - 2k(k + 1)\Big)\operatorname{tr} S,$$
     establishing $\mathcal{E}_d(W; X, Y, \sigma) \ge \gamma_*(d)$ for all $d \ge 2$ ($\gamma_*(2) = \frac{2}{3}, \gamma_*(3) = \frac{8}{9}, \gamma_*(4) = 1, \gamma_*(5) = \frac{28}{25}, \gamma_*(8) = \frac{13}{10}, \gamma_*(10) = \frac{48}{35}$, with $\gamma_*(2^\ell) = 2 - \Theta(2^{-\ell/2}) \to 2$ as $\ell \to \infty$).
3. **Theorem 3 (Explicit Rational SOS Presentation of Faisal's $d = 8 \hookrightarrow 10$ Certificate and Machine-Verified Lean 4 Proof)**:
   Embedding Faisal's $d = 8$ negative-partial-transpose (NPT) Werner state $\rho_8 = \frac{47 I_8 \otimes I_8 - 6\,\mathrm{SWAP}_8}{2960}$ (`arXiv:2611.34921v2`, Theorem 2(b) and Section VI) isometrically into the upper-left $\mathbb{C}^8 \otimes \mathbb{C}^8$ block of $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$ defines an explicit rational density matrix $\rho_*$ (together with the continuous non-Werner entangled family $\tau_\lambda := \lambda \rho_* + (1 - \lambda)\ket{0, 1}\!\bra{0, 1}$ for $\lambda \in (0, 1]$, which breaks $U \otimes U$ Werner symmetry and has asymmetric marginals $\operatorname{tr}_A \tau_\lambda \neq \operatorname{tr}_B \tau_\lambda$ for $\lambda \in (0, 1)$). We verify in Lean 4.35.0:
   - $\rho_* \succeq 0$ and $\operatorname{tr}\rho_* = 1$ (spectrum $\{\frac{41}{2960}\ (\times 36),\ \frac{53}{2960}\ (\times 28),\ 0\ (\times 36)\}$);
   - $\rho_*$ (and every $\tau_\lambda$, $\lambda \in (0, 1]$) is strictly entangled via the elementary Peres–Horodecki partial-transpose quadratic form $\langle u_8 | \tau_\lambda^{\Gamma_B} | u_8 \rangle = -\frac{\lambda}{370} < 0$, completely bypassing degree-$20$ curve pencils and $S_{20}$ Galois reductions;
   - For Faisal's rational one-copy certificate $(K_{A,8}, K_{B,8}, Q_8)$ of $2960\,\rho_8$ (`arXiv:2611.34921v2`, Section VI, coefficients $\frac{2331}{2173}$, $-\frac{3000}{2173}$, $\frac{11573}{4346}$), we provide an explicit $4$-term $\mathbb{C}[S_3]$ Sum-of-Squares decomposition and $2$-/$3$-term rational $\mathrm{LDL}^\top$ outer-product factorizations on $\mathcal{H}_1^\pm$ pushed forward to $(K_{A,10}, K_{B,10}, Q_{10})$ on $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$, enabling direct polynomial-identity verification of `FiniteTranscriptBitGap W (2 / 3)` and the official target `exists_entangled_uniform_bit_gap` (`1 / 5`) inside the Lean 4.35.0 kernel with **zero `sorry`**, **zero `native_decide`**, and only the standard axioms `[propext, Classical.choice, Quot.sound]`.

### 1.2 Detailed Comparison with 2026 and Classical Literature

| Work | State Class in $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$ | Entanglement Proof | Finite-Transcript One-Bit Floor $\mathcal{E}_2$ | Tightness / Achievability | Machine Verification |
| :--- | :--- | :--- | :---: | :---: | :--- |
| Horodecki, Horodecki, Horodecki, Oppenheim (`quant-ph/0309110`, 2005; `quant-ph/0506189`, 2009) | PPT bound entangled states with $K_D > 0$ | Positive key via privacy squeezing / twisting | Constructed PPT states **with** key ($K_D > 0$); left existence of entangled states with $K_D = 0$ open | Open | Analytical |
| OpenAI (*Entanglement with zero distillable secret key in local dimension ten*, Sept 27, 2026) | Diagonal-unitary-invariant **PPT** state ($d = 10$) | Range criterion via degree-$20$ curve pencil and $S_{20}$ Galois group reductions modulo primes | $\frac{1}{5} = 0.20$ | Suboptimal by factor $3.33\times$ | Analytical + computer algebra |
| Faisal (`arXiv:2611.34921v2`, Nov 2026) | **NPT** bound entangled Werner states ($d \ge 3$; explicit rational $d = 8$ state $(47 I_8 - 6\,\mathrm{SWAP}_8)/2960$ & certificate in Thm 2(b), Sec. VI) | Peres–Horodecki NPT witness | $\frac{1}{2} = 0.50$ (Proposition 6) | Suboptimal by factor $1.33\times$ | Analytical |
| Blakaj, Horodecki, Poszwa, Theurer, Winczewski (`arXiv:2611.37775`, Nov 2026) | **NPT** Werner states ($d \ge 8$ direct certificate; $d \ge 4$ via $d = 16$ reduction) | Peres–Horodecki NPT witness | Private-state $\gamma$-test success $p_{\mathrm{succ}} \le \frac{1}{d}$ and $E_{R,\mathcal{S}}^\infty = 0$; no optimal finite-transcript trace-norm constant $\gamma_*(2)$ | No finite-transcript public-coin matching protocol | Analytical |
| **Present work (`PC-264`)** | Faisal's $d = 8$ NPT state $\rho_8$ embedded in $d = 10$ ($\rho_*$) and non-Werner mixtures $\tau_\lambda$ | Direct rational Peres–Horodecki witness $-\frac{\lambda}{370} < 0$ | **$\gamma_*(2) = \frac{2}{3} \approx 0.6667$** (plus general-$d$ commuting bound $\gamma_*(d)$) | **Exact $m = 2$ public-coin protocol achieving $\gamma_*(d)$ for all $d \ge 2$ and all $\rho$** | **Lean 4.35.0 (`0 sorry`, `lake comparator` verified)** + pure-stdlib rational SOS verifier |

---

## 2. Preliminaries and Definitions

Let $\mathcal{H}$ be a finite-dimensional complex inner-product space identified with $\mathbb{C}^N$ via a fixed finite basis $\iota$, and write $\mathrm{Op}(\iota) := \mathbb{C}^{\iota \times \iota}$ for the algebra of complex matrices indexed by $\iota$.

1. **Trace norm**: For $M \in \mathrm{Op}(\iota)$, $M^\dagger M$ is Hermitian and positive semidefinite with real nonnegative eigenvalues $\lambda_1(M^\dagger M), \dots, \lambda_N(M^\dagger M) \ge 0$. Following `Challenge.lean`, define the unhalved trace norm
   $$\|M\|_1 := \sum_{r=1}^N \sqrt{\lambda_r(M^\dagger M)} = \operatorname{tr}|M|, \qquad |M| := \sqrt{M^\dagger M}.$$
2. **Density and separable operators**: An operator $\rho \in \mathrm{Op}(A \times B)$ satisfies `IsDensity ρ` if $\rho \succeq 0$ and $\operatorname{tr}\rho = 1$. It satisfies `IsSeparable ρ` if there exist $r \in \mathbb{N}$ and vectors $x_k \in \mathbb{C}^A$, $y_k \in \mathbb{C}^B$ ($1 \le k \le r$) such that
   $$\rho = \sum_{k=1}^r (x_k \otimes y_k)(x_k \otimes y_k)^\dagger, \qquad \big((x_k \otimes y_k)(x_k \otimes y_k)^\dagger\big)_{(a,b),(a',b')} = x_k(a) y_k(b)\,\overline{x_k(a') y_k(b')}.$$
3. **Grouped $n$-copy tensor power and Eve blocks**: For $n \in \mathbb{N}$, let $A^n := (\mathrm{Fin}\,n \to A)$ and $B^n := (\mathrm{Fin}\,n \to B)$. For $\rho \in \mathrm{Op}(A \times B)$, the grouped tensor power $\rho^{\otimes n} \in \mathrm{Op}(A^n \times B^n)$ has entries
   $$(\rho^{\otimes n})_{(\mathbf{a},\mathbf{b}),(\mathbf{a}',\mathbf{b}')} := \prod_{r=0}^{n-1} \rho_{(a_r,b_r),(a'_r,b'_r)}.$$
   Given $W \in \mathrm{Op}(A^n \times B^n)$ satisfying $W W^\dagger = \rho^{\otimes n}$ and local operators $X \in \mathrm{Op}(A^n)$, $Y \in \mathrm{Op}(B^n)$, Eve's unnormalized conditional block is
   $$\mathrm{eveBlock}(W, X, Y) := \big(W^\dagger (X \otimes Y) W\big)^\top \in \mathrm{Op}(A^n \times B^n).$$
4. **Choi pullback and one-copy certified representation**: For finite index sets $\mathrm{In}, \mathrm{Out}$ and a Choi matrix $K \in \mathrm{Op}(\mathrm{In} \times \mathrm{Out})$, define the pullback linear map $\Phi_K : \mathrm{Op}(\mathrm{Out}) \to \mathrm{Op}(\mathrm{In})$ by
   $$\big(\Phi_K(D)\big)_{a,b} := \sum_{x,y \in \mathrm{Out}} K_{(a,x),(b,y)} D_{x,y}.$$
   For a bipartite kernel $Q \in \mathrm{Op}((\mathrm{In} \times \mathrm{In}) \times (\mathrm{Out} \times \mathrm{Out}))$, its input transposition $Q^{\Gamma_{\mathrm{in}}}$ is defined by $(Q^{\Gamma_{\mathrm{in}}})_{(u,x),(v,y)} := Q_{(v,x),(u,y)}$, and for $K_A, K_B \in \mathrm{Op}(\mathrm{In} \times \mathrm{Out})$ their bipartite product Choi kernel $J = K_A \boxtimes K_B \in \mathrm{Op}((\mathrm{In} \times \mathrm{In}) \times (\mathrm{Out} \times \mathrm{Out}))$ has entries
   $$J_{((a_1,a_2),(x_1,x_2)),((b_1,b_2),(y_1,y_2))} := (K_A)_{(a_1,x_1),(b_1,y_1)}\,(K_B)_{(a_2,x_2),(b_2,y_2)}.$$
   A state $\rho \in \mathrm{Op}(\mathrm{Out} \times \mathrm{Out})$ with $\rho \succeq 0$ and $\rho^\top = \rho$ belongs to the **one-copy certified zero-key class** $\mathcal{Z}_{\mathrm{cert}}(\mathrm{Out}:\mathrm{Out})$ if there exist a finite input set $\mathrm{In}$, a scalar $c > 0$, positive semidefinite local Choi kernels $K_A, K_B \succeq 0$ on $\mathrm{In} \times \mathrm{Out}$, and an operator $Q \in \mathrm{Op}((\mathrm{In} \times \mathrm{In}) \times (\mathrm{Out} \times \mathrm{Out}))$ such that:
   - **(C1)** $J - Q \succeq 0$ and $J + Q \succeq 0$, where $J = K_A \boxtimes K_B$;
   - **(C2)** $Q^{\Gamma_{\mathrm{in}}} \succeq 0$;
   - **(C3)** For all $x, y \in \mathrm{Out} \times \mathrm{Out}$, $\sum_{a,b \in \mathrm{In}} J_{((a,a),x),((b,b),y)} = c\,\rho_{x,y} = \sum_{a,b \in \mathrm{In}} Q_{((a,a),x),((b,b),y)}$.

---

## 3. Theorem 1: Sharp Non-Commuting Operator Inequality and $\frac{2}{3}$ All-Copy Secrecy Floor

### 3.1 Polar Decomposition, Variational Duality, and the Three-Operator Single-Bit Inequality

**Lemma 3.1 (Square polar decomposition and variational trace-norm characterization).**
*For every $M \in \mathrm{Op}(\iota)$:*
1. *There exists a unitary matrix $U \in \mathrm{U}(\iota)$ such that $M = U |M|$ and $|M| = U^\dagger M$.*
2. *For every contraction $C \in \mathrm{Op}(\iota)$ satisfying $C^\dagger C \preceq I$, one has $\operatorname{Re}\operatorname{tr}(C M) \le \|M\|_1$.*
3. *There exists a unitary matrix $V \in \mathrm{U}(\iota)$ (namely $V = U^\dagger$) such that $\operatorname{Re}\operatorname{tr}(V M) = \|M\|_1$. Consequently, $\|\cdot\|_1$ satisfies $\|A + B\|_1 \le \|A\|_1 + \|B\|_1$, $\|\alpha M\|_1 = |\alpha|\,\|M\|_1$, $\|M^\dagger\|_1 = \|M\|_1$, $\|M^\top\|_1 = \|M\|_1$, and $\|A\|_1 = \operatorname{tr} A$ whenever $A \succeq 0$.*

*Proof.*
1. Let $H := M^\dagger M \succeq 0$ and let $\{e_1, \dots, e_N\}$ be an orthonormal eigenbasis of $H$ with eigenvalues $\lambda_r \ge 0$, so $|M| e_r = \sqrt{\lambda_r}\,e_r$. On the index subset $S_+ := \{r : \lambda_r > 0\}$, define $w_r := \lambda_r^{-1/2} M e_r$. For $r, s \in S_+$,
   $$\langle w_r, w_s \rangle = (\lambda_r \lambda_s)^{-1/2} \langle e_r, M^\dagger M e_s \rangle = (\lambda_r \lambda_s)^{-1/2} \lambda_s \langle e_r, e_s \rangle = \delta_{rs}.$$
   Extend the orthonormal family $\{w_r\}_{r \in S_+}$ to an orthonormal basis $\{b_1, \dots, b_N\}$ of $\mathbb{C}^\iota$ (with $b_r = w_r$ for $r \in S_+$), and define the unitary operator $U \in \mathrm{U}(\iota)$ by $U e_r := b_r$ for all $r \in \{1, \dots, N\}$. If $r \in S_+$, then $U |M| e_r = \sqrt{\lambda_r}\,U e_r = \sqrt{\lambda_r}\,w_r = M e_r$. If $r \notin S_+$, then $\lambda_r = 0$, so $\|M e_r\|_2^2 = \langle e_r, M^\dagger M e_r \rangle = 0$, giving $M e_r = 0 = U(0) = U |M| e_r$. Since $\{e_r\}$ is a basis, $M = U |M|$, and multiplying on the left by $U^\dagger$ yields $|M| = U^\dagger M$.
2. Let $M = U |M|$ be the polar decomposition from (1) and set $K := C U$. Then $K^\dagger K = U^\dagger (C^\dagger C) U \preceq U^\dagger I U = I$. Also $(I - K)^\dagger (I - K) = I - K - K^\dagger + K^\dagger K \succeq 0$, whence
   $$2I - (K + K^\dagger) = (I - K^\dagger K) + (I - K)^\dagger (I - K) \succeq 0.$$
   Conjugating by $|M|^{1/2} \succeq 0$ gives $|M|^{1/2}\big(2I - (K + K^\dagger)\big)|M|^{1/2} \succeq 0$, whose trace is nonnegative:
   $$0 \le 2\operatorname{tr}|M| - \operatorname{tr}\big((K + K^\dagger)|M|\big) = 2\|M\|_1 - 2\operatorname{Re}\operatorname{tr}(K |M|) = 2\|M\|_1 - 2\operatorname{Re}\operatorname{tr}(C M).$$
   Dividing by $2$ yields $\operatorname{Re}\operatorname{tr}(C M) \le \|M\|_1$.
3. Choosing $V = U^\dagger \in \mathrm{U}(\iota)$ gives $\operatorname{Re}\operatorname{tr}(V M) = \operatorname{Re}\operatorname{tr}(|M|) = \|M\|_1$. Subadditivity, homogeneity, and adjoint invariance follow immediately by maximizing $\operatorname{Re}\operatorname{tr}(U(\cdot))$ over $U \in \mathrm{U}(\iota)$. For transpose invariance, $(M^\top)^\dagger (M^\top) = (M M^\dagger)^\top$ shares the same characteristic polynomial and nonzero eigenvalues as $M M^\dagger$ and $M^\dagger M$ (or via $V^\top \in \mathrm{U}(\iota)$, $\operatorname{Re}\operatorname{tr}(V^\top M^\top) = \operatorname{Re}\operatorname{tr}((M V)^\top) = \operatorname{Re}\operatorname{tr}(V M)$). Finally, if $A \succeq 0$, then $|A| = \sqrt{A^2} = A$, so $\|A\|_1 = \operatorname{tr} A$. $\square$

**Lemma 3.2 (Powers–Størmer root-fidelity bound and sharp three-operator single-bit inequality).**
*Let $A, B, S \in \mathrm{Op}(\iota)$ be arbitrary (possibly non-commuting) positive semidefinite operators. Then:*
1. *(Unnormalized root-fidelity lower bound) $2\|\sqrt{A}\sqrt{B}\|_1 + \|A - B\|_1 \ge \operatorname{tr} A + \operatorname{tr} B$.*
2. *(Sharp single-bit three-operator inequality)*
   $$3\|A - S\|_1 + 3\|B - S\|_1 + 4\|\sqrt{A}\sqrt{B}\|_1 \ge \operatorname{tr} A + \operatorname{tr} B + 2\operatorname{tr} S.$$

*Proof.*
1. Write $X := \sqrt{A} \succeq 0$, $Y := \sqrt{B} \succeq 0$ (so $X^2 = A$ and $Y^2 = B$), and $H := X - Y$. Since $H$ is Hermitian, let $\{v_1, \dots, v_N\}$ be an orthonormal eigenbasis of $H$ with real eigenvalues $\mu_1, \dots, \mu_N \in \mathbb{R}$, and define the Hermitian unitary sign operator $U := \sum_{r=1}^N \varepsilon_r \ket{v_r}\!\bra{v_r}$ ($\varepsilon_r = +1$ if $\mu_r \ge 0$ and $\varepsilon_r = -1$ if $\mu_r < 0$), together with $|H| := \sum_{r=1}^N |\mu_r|\ket{v_r}\!\bra{v_r}$. Then $U^\dagger = U$, $U^2 = I$ (so $U$ is a contraction), and $U H = H U = |H|$. Using the anticommutator identity $2(A - B) = 2(X^2 - Y^2) = (X + Y)H + H(X + Y)$ and cyclicity of the trace gives
   $$2\operatorname{tr}\big(U(A - B)\big) = \operatorname{tr}\big(U(X + Y)H\big) + \operatorname{tr}\big(U H(X + Y)\big) = \operatorname{tr}\big((X + Y)H U\big) + \operatorname{tr}\big(|H|(X + Y)\big) = 2\operatorname{tr}\big(|H|(X + Y)\big).$$
   Evaluating the trace in the eigenbasis $\{v_r\}$ yields $\operatorname{tr}(|H|(X + Y)) = \sum_{r=1}^N |\mu_r|\,\langle v_r, (X + Y) v_r \rangle$. For each $r$, $x_r := \langle v_r, X v_r \rangle \ge 0$ and $y_r := \langle v_r, Y v_r \rangle \ge 0$ satisfy $x_r - y_r = \langle v_r, H v_r \rangle = \mu_r$, whence $\langle v_r, (X + Y) v_r \rangle = x_r + y_r \ge |x_r - y_r| = |\mu_r|$. Consequently, by Lemma 3.1(2) applied to $(U, A - B)$,
   $$\|A - B\|_1 \ge \operatorname{Re}\operatorname{tr}\big(U(A - B)\big) = \sum_{r=1}^N |\mu_r|\,\langle v_r, (X + Y) v_r \rangle \ge \sum_{r=1}^N \mu_r^2 = \operatorname{tr}(H^2) = \operatorname{tr} A + \operatorname{tr} B - 2\operatorname{Re}\operatorname{tr}(X Y).$$
   Applying Lemma 3.1(2) with $C = I$ to $M = X Y$ gives $\operatorname{Re}\operatorname{tr}(X Y) \le \|X Y\|_1 = \|\sqrt{A}\sqrt{B}\|_1$, so $\|A - B\|_1 + 2\|\sqrt{A}\sqrt{B}\|_1 \ge \operatorname{tr} A + \operatorname{tr} B$.
2. Assuming (1) ($2\|\sqrt{A}\sqrt{B}\|_1 + \|A - B\|_1 \ge \operatorname{tr} A + \operatorname{tr} B$):
   By the triangle inequality (Lemma 3.1(3)), $\|A - B\|_1 = \|(A - S) - (B - S)\|_1 \le \|A - S\|_1 + \|B - S\|_1$, so
   $$\|A - S\|_1 + \|B - S\|_1 + 2\|\sqrt{A}\sqrt{B}\|_1 \ge \operatorname{tr} A + \operatorname{tr} B.$$
   On the other hand, applying Lemma 3.1(2) with $C = I$ to $S - A$ and $S - B$ gives $\|A - S\|_1 = \|S - A\|_1 \ge \operatorname{Re}\operatorname{tr}(S - A) = \operatorname{tr} S - \operatorname{tr} A$ and $\|B - S\|_1 \ge \operatorname{tr} S - \operatorname{tr} B$, whence
   $$\|A - S\|_1 + \|B - S\|_1 \ge 2\operatorname{tr} S - \operatorname{tr} A - \operatorname{tr} B.$$
   Multiplying the first inequality by $2$ and adding the second inequality yields
   $$3\|A - S\|_1 + 3\|B - S\|_1 + 4\|\sqrt{A}\sqrt{B}\|_1 \ge (2 - 1)(\operatorname{tr} A + \operatorname{tr} B) + 2\operatorname{tr} S = \operatorname{tr} A + \operatorname{tr} B + 2\operatorname{tr} S. \qquad \square$$

### 3.2 Purification Root-Fidelity Identity

**Lemma 3.3 (Purification transpose root-fidelity identity).**
*Let $\rho \in \mathrm{Op}(\alpha)$ and $W \in \mathrm{Op}(\alpha)$ satisfy $W W^\dagger = \rho$, and let $D_0, D_1 \in \mathrm{Op}(\alpha)$ be positive semidefinite. Then*
$$\left\| \sqrt{(W^\dagger D_0 W)^\top} \sqrt{(W^\dagger D_1 W)^\top} \right\|_1 = \left\| \sqrt{D_0}\,\rho\,\sqrt{D_1} \right\|_1.$$

*Proof.*
First, for any $M \in \mathrm{Op}(\alpha)$, $\|(M^\top)\|_1 = \|M\|_1$ and for any $H \succeq 0$, $\sqrt{H^\top} = (\sqrt{H})^\top$ (since $(\sqrt{H})^\top \succeq 0$ and $((\sqrt{H})^\top)^2 = ((\sqrt{H})^2)^\top = H^\top$). Setting $A_k := W^\dagger D_k W \succeq 0$ ($k \in \{0, 1\}$), we have
$$\sqrt{A_0^\top}\sqrt{A_1^\top} = (\sqrt{A_0})^\top (\sqrt{A_1})^\top = (\sqrt{A_1}\sqrt{A_0})^\top,$$
so $\|\sqrt{A_0^\top}\sqrt{A_1^\top}\|_1 = \|\sqrt{A_1}\sqrt{A_0}\|_1$.
Next write $A_k = (\sqrt{D_k} W)^\dagger (\sqrt{D_k} W)$. By Lemma 3.1(1), there exist unitaries $U_0, U_1 \in \mathrm{U}(\alpha)$ such that $\sqrt{D_k} W = U_k |\sqrt{D_k} W| = U_k \sqrt{A_k}$, so $\sqrt{A_k} = U_k^\dagger \sqrt{D_k} W$. Since $\sqrt{A_0} = (\sqrt{A_0})^\dagger = (U_0^\dagger \sqrt{D_0} W)^\dagger = W^\dagger \sqrt{D_0} U_0$, we obtain the exact factorization
$$\sqrt{A_1}\sqrt{A_0} = U_1^\dagger \big(\sqrt{D_1} W W^\dagger \sqrt{D_0}\big) U_0 = U_1^\dagger \big(\sqrt{D_1}\,\rho\,\sqrt{D_0}\big) U_0.$$
By two-sided unitary invariance and adjoint invariance of $\|\cdot\|_1$ (Lemma 3.1(3)),
$$\|\sqrt{A_1}\sqrt{A_0}\|_1 = \|\sqrt{D_1}\,\rho\,\sqrt{D_0}\|_1 = \left\|\big(\sqrt{D_1}\,\rho\,\sqrt{D_0}\big)^\dagger\right\|_1 = \|\sqrt{D_0}\,\rho\,\sqrt{D_1}\|_1,$$
since $\rho = W W^\dagger$ is Hermitian. $\square$

### 3.3 Operator Geometric Mean, Alakhrass Lemma, and $n$-Copy Crossed Coherence

For strictly positive definite operators $A, B \succ 0$ on $\mathbb{C}^\iota$, define the Kubo–Ando operator geometric mean
$$A \# B := A^{1/2}\big(A^{-1/2} B A^{-1/2}\big)^{1/2} A^{1/2} \succ 0.$$

**Lemma 3.4 (Standard properties of $A \# B$ and Alakhrass's block lemma at $t = \frac{1}{2}$).**
*For all $A, B, A_1, A_2, B_1, B_2 \in \mathrm{Op}(\iota)$ with $A, B, A_1, A_2, B_1, B_2 \succ 0$:*
1. *(Block positivity and maximality; Bhatia, Theorem 4.1.3)* $\begin{pmatrix} A & A \# B \\ A \# B & B \end{pmatrix} \succeq 0$, and for every Hermitian $G = G^\dagger$ satisfying $\begin{pmatrix} A & G \\ G & B \end{pmatrix} \succeq 0$, one has $G \preceq A \# B$. Consequently $A \# B = B \# A$, $(\lambda A)\#(\lambda B) = \lambda(A \# B)$ for $\lambda > 0$, $(A \# B)^{-1} = A^{-1} \# B^{-1}$, and $(P_1 \otimes Q_1)\#(P_2 \otimes Q_2) = (P_1 \# P_2) \otimes (Q_1 \# Q_2)$.
2. *(Alakhrass lemma, $t = \frac{1}{2}$)* If $\begin{pmatrix} A_1 & W \\ W^\dagger & B_1 \end{pmatrix} \succeq 0$ and $\begin{pmatrix} A_2 & W \\ W^\dagger & B_2 \end{pmatrix} \succeq 0$, then $\begin{pmatrix} A_1 \# A_2 & W \\ W^\dagger & B_1 \# B_2 \end{pmatrix} \succeq 0$.

*Proof.*
1. Writing $M := A^{-1/2} B A^{-1/2} \succ 0$, $(A \# B) A^{-1} (A \# B) = A^{1/2} M^{1/2} A^{1/2} A^{-1} A^{1/2} M^{1/2} A^{1/2} = A^{1/2} M A^{1/2} = B$, so the Schur complement of $A \succ 0$ in $\begin{pmatrix} A & A \# B \\ A \# B & B \end{pmatrix}$ vanishes identically, proving block positivity. Conversely, if $G = G^\dagger$ and $\begin{pmatrix} A & G \\ G & B \end{pmatrix} \succeq 0$, Schur complement positivity gives $G A^{-1} G \preceq B$; conjugating by $A^{-1/2}$ gives $\widetilde{G}^2 \preceq M$ for $\widetilde{G} := A^{-1/2} G A^{-1/2} = \widetilde{G}^\dagger$. By operator monotonicity of the square root on positive semidefinite operators ($\mathrm{CFC}$ order monotonicity), $\widetilde{G} \preceq |\widetilde{G}| = (\widetilde{G}^2)^{1/2} \preceq M^{1/2}$; conjugating back by $A^{1/2}$ gives $G \preceq A \# B$. Symmetry $A \# B = B \# A$ follows by swapping the $2 \times 2$ blocks and applying maximality twice. Direct multiplication verifies $(A \# B)(A^{-1} \# B^{-1}) = I$ and the Kronecker identity $((P_1 \# P_2) \otimes (Q_1 \# Q_2)) (P_1^{-1} \otimes Q_1^{-1}) ((P_1 \# P_2) \otimes (Q_1 \# Q_2)) = P_2 \otimes Q_2$ together with maximality/uniqueness of the positive square root.
2. By Schur complements, the hypotheses are equivalent to $W^\dagger A_1^{-1} W \preceq B_1$ and $W^\dagger A_2^{-1} W \preceq B_2$. Since $\begin{pmatrix} A_1^{-1} & A_1^{-1} \# A_2^{-1} \\ A_1^{-1} \# A_2^{-1} & A_2^{-1} \end{pmatrix} \succeq 0$, conjugating by $\mathrm{diag}(W, W)$ yields
   $$\begin{pmatrix} W^\dagger A_1^{-1} W & W^\dagger (A_1^{-1} \# A_2^{-1}) W \\ W^\dagger (A_1^{-1} \# A_2^{-1}) W & W^\dagger A_2^{-1} W \end{pmatrix} \succeq 0.$$
   Adding $\mathrm{diag}(B_1 - W^\dagger A_1^{-1} W,\ B_2 - W^\dagger A_2^{-1} W) \succeq 0$ shows that
   $$\begin{pmatrix} B_1 & W^\dagger (A_1^{-1} \# A_2^{-1}) W \\ W^\dagger (A_1^{-1} \# A_2^{-1}) W & B_2 \end{pmatrix} \succeq 0.$$
   Since $W^\dagger (A_1^{-1} \# A_2^{-1}) W$ is Hermitian, maximality of $B_1 \# B_2$ from (1) combined with $A_1^{-1} \# A_2^{-1} = (A_1 \# A_2)^{-1}$ yields $W^\dagger (A_1 \# A_2)^{-1} W \preceq B_1 \# B_2$, which by Schur complements is equivalent to $\begin{pmatrix} A_1 \# A_2 & W \\ W^\dagger & B_1 \# B_2 \end{pmatrix} \succeq 0$. $\square$

**Lemma 3.5 ($n$-copy crossed-coherence theorem from a one-copy certificate; cf. Blakaj et al., `arXiv:2611.37775`, Theorem 3.1).**
*Suppose $\rho \in \mathrm{Op}(\mathrm{Out} \times \mathrm{Out})$ satisfies $\rho \succeq 0$, $\rho^\top = \rho$, and admits a one-copy certified representation $(K_A, K_B, Q)$ with scale $c > 0$ satisfying (C1)–(C3). Then for every $n \in \mathbb{N}$ and all positive semidefinite local operators $X_0, X_1, Y_0, Y_1 \in \mathrm{Op}(\mathrm{Out}^n)$,*
$$\left\| \sqrt{X_0 \otimes Y_0}\,\rho^{\otimes n}\,\sqrt{X_1 \otimes Y_1} \right\|_1 \le \sqrt{ \operatorname{tr}\big(\rho^{\otimes n}(X_0 \otimes Y_1)\big)\,\operatorname{tr}\big(\rho^{\otimes n}(X_1 \otimes Y_0)\big) }.$$

*Proof.*
1. **$n$-copy binomial Choi inheritance**: Let $J_1 := K_A \boxtimes K_B$ and define the $n$-copy grouped Choi powers $J_n := J_1^{\otimes n}$, $Q_n := Q^{\otimes n}$, $K_{A,n} := K_A^{\otimes n} \succeq 0$, $K_{B,n} := K_B^{\otimes n} \succeq 0$. Then $J_n = K_{A,n} \boxtimes K_{B,n}$. By induction on $n$, using the algebraic identities
   $$J_{m+1} - Q_{m+1} = \frac{1}{2}(J_m + Q_m) \otimes (J_1 - Q) + \frac{1}{2}(J_m - Q_m) \otimes (J_1 + Q),$$
   $$J_{m+1} + Q_{m+1} = \frac{1}{2}(J_m + Q_m) \otimes (J_1 + Q) + \frac{1}{2}(J_m - Q_m) \otimes (J_1 - Q)$$
   (up to the canonical register-grouping permutation equivalence), (C1) implies $J_n - Q_n \succeq 0$ and $J_n + Q_n \succeq 0$ (hence also $J_n = \frac{1}{2}((J_n - Q_n) + (J_n + Q_n)) \succeq 0$). Likewise, $(Q_n)^{\Gamma_{\mathrm{in}}} = (Q^{\Gamma_{\mathrm{in}}})^{\otimes n} \succeq 0$ by (C2), which also implies $Q_n^\dagger = Q_n$. Finally, writing $R_1 := c\,\rho$ and $u_n := \sum_{\mathbf{a} \in \mathrm{In}^n} \ket{\mathbf{a}, \mathbf{a}}$, (C3) and $R_1^\top = R_1$ yield for every $M \in \mathrm{Op}(\mathrm{Out}^n \times \mathrm{Out}^n)$:
   $$\langle u_n, \Phi_{J_n}(M) u_n \rangle = \operatorname{tr}(R_1^{\otimes n} M) = \langle u_n, \Phi_{Q_n}(M) u_n \rangle, \qquad R_1^{\otimes n} = c^n \rho^{\otimes n}.$$
2. **$2$-positivity of Choi pullback and dual block construction**: For any $K \in \mathrm{Op}(\alpha \times \beta)$ with $K \succeq 0$, the pullback $\Phi_K : \mathrm{Op}(\beta) \to \mathrm{Op}(\alpha)$ is completely positive (in particular $2$-positive: if $B = \begin{pmatrix} D_{00} & Z \\ Z^\dagger & D_{11} \end{pmatrix} \succeq 0$, writing $\sqrt{B} = \begin{pmatrix} S_{11} & S_{12} \\ S_{21} & S_{22} \end{pmatrix}$ expresses $B = \sum_{r=1}^2 \begin{pmatrix} S_{r1}^\dagger \\ S_{r2}^\dagger \end{pmatrix}\begin{pmatrix} S_{r1} & S_{r2} \end{pmatrix}$, and for each term $\langle (v_0, v_1), (\Phi_K \otimes \mathrm{id}_2)(S^\dagger S)(v_0, v_1) \rangle = \sum_{z \in \beta} \langle w_z, K w_z \rangle \ge 0$ where $w_z(a, x) = v_0(a)(S_1)_{z,x} + v_1(a)(S_2)_{z,x}$).
   Set $D_{ij} := X_i \otimes Y_j \succeq 0$ ($i, j \in \{0, 1\}$), $S_{00} := \sqrt{D_{00}}$, $S_{11} := \sqrt{D_{11}}$, and $R_n := R_1^{\otimes n} \succeq 0$. Choose $U \in \mathrm{U}(\mathrm{Out}^n \times \mathrm{Out}^n)$ by Lemma 3.1(3) so that $\operatorname{Re}\operatorname{tr}(U S_{11} R_n S_{00}) = \|S_{11} R_n S_{00}\|_1 = \|S_{00} R_n S_{11}\|_1$, and define $Z := S_{00} U S_{11}$. Then $\operatorname{Re}\operatorname{tr}(R_n Z) = \|S_{00} R_n S_{11}\|_1$, and both $2 \times 2$ block matrices
   $$B_\pm := \begin{pmatrix} D_{00} & \pm Z \\ \pm Z^\dagger & D_{11} \end{pmatrix} = \begin{pmatrix} S_{00} & 0 \\ \pm S_{11} U^\dagger & 0 \end{pmatrix}\begin{pmatrix} S_{00} & 0 \\ \pm S_{11} U^\dagger & 0 \end{pmatrix}^\dagger \succeq 0$$
   are positive semidefinite.
3. **Direct and input-transposed block inequalities**: Define $P_i := \Phi_{K_{A,n}}(X_i) \succeq 0$, $Q_j := \Phi_{K_{B,n}}(Y_j) \succeq 0$, $\Delta_{ii} := \Phi_{J_n - Q_n}(D_{ii}) \succeq 0$ ($i \in \{0, 1\}$), and $W_{\mathrm{pull}} := \Phi_{Q_n}(Z)$. Notice $\Phi_{J_n}(D_{ij}) = P_i \otimes Q_j$.
   - Summing $2$-positivity of $\Phi_{J_n}(B_+) \succeq 0$ and $\Phi_{J_n - Q_n}(B_-) \succeq 0$ cancels $\Phi_{Q_n}(Z)$'s complement and yields the **direct** block positivity
     $$\begin{pmatrix} P_0 \otimes Q_0 + \Delta_{00} & W_{\mathrm{pull}} \\ W_{\mathrm{pull}}^\dagger & P_1 \otimes Q_1 + \Delta_{11} \end{pmatrix} \succeq 0.$$
   - Applying $2$-positivity of $\Phi_{Q_n^{\Gamma_{\mathrm{in}}}}(B_+) \succeq 0$, noting $\Phi_{K^{\Gamma_{\mathrm{in}}}}(M) = (\Phi_K(M))^\top$, taking the full block transpose (which preserves positive semidefiniteness and sends $\begin{pmatrix} A^\top & W_{\mathrm{pull}}^\top \\ (W_{\mathrm{pull}}^\dagger)^\top & B^\top \end{pmatrix}$ to $\begin{pmatrix} A & (W_{\mathrm{pull}}^\dagger) \\ W_{\mathrm{pull}} & B \end{pmatrix}$), and swapping the two block rows and columns yields the **reversed** block positivity
     $$\begin{pmatrix} P_1 \otimes Q_1 - \Delta_{11} & W_{\mathrm{pull}} \\ W_{\mathrm{pull}}^\dagger & P_0 \otimes Q_0 - \Delta_{00} \end{pmatrix} \succeq 0,$$
     with diagonal blocks $P_i \otimes Q_i - \Delta_{ii} = \Phi_{Q_n}(D_{ii}) = (\Phi_{Q_n^{\Gamma_{\mathrm{in}}}}(D_{ii}))^\top \succeq 0$.
4. **$\varepsilon$-regularization, Alakhrass geometric-mean swap, and $\varepsilon \downarrow 0$ limit**: For any $\varepsilon \in (0, 1]$, set $P_{i,\varepsilon} := P_i + \varepsilon I \succ 0$, $Q_{j,\varepsilon} := Q_j + \varepsilon I \succ 0$, and $H_{ij,\varepsilon} := P_{i,\varepsilon} \otimes Q_{j,\varepsilon} \succ 0$. Since $\delta_{ii,\varepsilon} := H_{ii,\varepsilon} - P_i \otimes Q_i = \varepsilon(P_i \otimes I + I \otimes Q_i) + \varepsilon^2 I \succ 0$, adding $\mathrm{diag}(\delta_{00,\varepsilon}, \delta_{11,\varepsilon}) \succ 0$ (respectively $\mathrm{diag}(\delta_{11,\varepsilon}, \delta_{00,\varepsilon}) \succ 0$) preserves positivity of the direct and reversed $2 \times 2$ blocks with strictly positive definite diagonal entries $A_1 = H_{00,\varepsilon} + \Delta_{00} \succ 0$, $B_1 = H_{11,\varepsilon} + \Delta_{11} \succ 0$, $A_2 = H_{11,\varepsilon} - \Delta_{11} \succ 0$, $B_2 = H_{00,\varepsilon} - \Delta_{00} \succ 0$.
   - By Lemma 3.4(2) (Alakhrass), $\begin{pmatrix} G_0 & W_{\mathrm{pull}} \\ W_{\mathrm{pull}}^\dagger & G_1 \end{pmatrix} \succeq 0$ where $G_0 := A_1 \# A_2 \succ 0$ and $G_1 := B_1 \# B_2 = B_2 \# B_1 \succ 0$.
   - Adding $\begin{pmatrix} A_1 & G_0 \\ G_0 & A_2 \end{pmatrix} \succeq 0$ and $\begin{pmatrix} B_2 & G_1 \\ G_1 & B_1 \end{pmatrix} \succeq 0$ gives $\begin{pmatrix} 2 H_{00,\varepsilon} & G_0 + G_1 \\ G_0 + G_1 & 2 H_{11,\varepsilon} \end{pmatrix} \succeq 0$ (since $A_1 + B_2 = 2 H_{00,\varepsilon}$ and $A_2 + B_1 = 2 H_{11,\varepsilon}$). By Lemma 3.4(1) (maximality), $G_0 + G_1 \preceq (2 H_{00,\varepsilon}) \# (2 H_{11,\varepsilon}) = 2(H_{00,\varepsilon} \# H_{11,\varepsilon}) =: 2 G_\varepsilon$.
   - By the Kronecker and symmetry identities of Lemma 3.4(1),
     $$G_\varepsilon = (P_{0,\varepsilon} \otimes Q_{0,\varepsilon}) \# (P_{1,\varepsilon} \otimes Q_{1,\varepsilon}) = (P_{0,\varepsilon} \# P_{1,\varepsilon}) \otimes (Q_{0,\varepsilon} \# Q_{1,\varepsilon}) = (P_{0,\varepsilon} \# P_{1,\varepsilon}) \otimes (Q_{1,\varepsilon} \# Q_{0,\varepsilon}) = H_{01,\varepsilon} \# H_{10,\varepsilon},$$
     so $\begin{pmatrix} H_{01,\varepsilon} & G_\varepsilon \\ G_\varepsilon & H_{10,\varepsilon} \end{pmatrix} \succeq 0$.
   - For any $2 \times 2$ block matrix $\begin{pmatrix} A & M \\ M^\dagger & B \end{pmatrix} \succeq 0$ and any vector $v$, evaluating the real quadratic form on $(-t v, v)$ for $t \in \mathbb{R}$ gives $t^2 \langle v, A v \rangle - 2t \operatorname{Re}\langle v, M v \rangle + \langle v, B v \rangle \ge 0$ for all $t \in \mathbb{R}$, hence $(\operatorname{Re}\langle v, M v \rangle)^2 \le \langle v, A v \rangle \langle v, B v \rangle$. Applying this on $v = u_n$ to $\begin{pmatrix} G_0 & W_{\mathrm{pull}} \\ W_{\mathrm{pull}}^\dagger & G_1 \end{pmatrix} \succeq 0$ and $\begin{pmatrix} H_{01,\varepsilon} & G_\varepsilon \\ G_\varepsilon & H_{10,\varepsilon} \end{pmatrix} \succeq 0$, together with AM–GM $\langle u_n, G_0 u_n \rangle \langle u_n, G_1 u_n \rangle \le \frac{1}{4}\langle u_n, (G_0 + G_1) u_n \rangle^2 \le \langle u_n, G_\varepsilon u_n \rangle^2$, gives
     $$\big(\operatorname{Re}\langle u_n, W_{\mathrm{pull}} u_n \rangle\big)^2 \le \langle u_n, G_\varepsilon u_n \rangle^2 \le \langle u_n, H_{01,\varepsilon} u_n \rangle \langle u_n, H_{10,\varepsilon} u_n \rangle.$$
   Letting $\varepsilon \downarrow 0$, $\langle u_n, H_{01,\varepsilon} u_n \rangle \to \langle u_n, (P_0 \otimes Q_1) u_n \rangle = \operatorname{tr}(R_n D_{01})$ and $\langle u_n, H_{10,\varepsilon} u_n \rangle \to \operatorname{tr}(R_n D_{10})$, while $\operatorname{Re}\langle u_n, W_{\mathrm{pull}} u_n \rangle = \operatorname{Re}\operatorname{tr}(R_n Z) = \|S_{00} R_n S_{11}\|_1$. Dividing $\|S_{00} R_n S_{11}\|_1^2 \le \operatorname{tr}(R_n D_{01})\operatorname{tr}(R_n D_{10})$ by $(c^n)^2 > 0$ and taking square roots completes the proof. $\square$

### 3.4 Proof of Theorem 1 (Sharp $\frac{2}{3}$ Single-Bit Floor and Uniform $d$-ary Floor)

**Theorem 1.**
*Let $\rho \in \mathcal{Z}_{\mathrm{cert}}(A:B)$ admit a one-copy certified representation $(K_A, K_B, Q)$ satisfying (C1)–(C3). Then for every copy count $n \ge 1$ and every purification matrix $W \in \mathrm{Op}(A^n \times B^n)$ with $W W^\dagger = \rho^{\otimes n}$:*
1. *(Single-bit sharp floor)* `FiniteTranscriptBitGap W (2 / 3)` holds: for every $m \in \mathbb{N}$, all $X_{t,i} \succeq 0$, $Y_{t,j} \succeq 0$ ($i, j \in \{0, 1\}$), and all $\sigma_t \succeq 0$ ($0 \le t < m$) with $\sum_{t,i,j} \operatorname{tr}\tau_{t,ij} = 1$ and $\sum_t \operatorname{tr}\sigma_t = 1$,
   $$\mathcal{E}_2(W; X, Y, \sigma) = \sum_{t=0}^{m-1} \sum_{i,j \in \{0,1\}} \left\| \tau_{t,ij} - \delta_{ij} \frac{1}{2} \sigma_t \right\|_1 \ge \frac{2}{3}.$$
2. *(Uniform non-commuting $d$-ary floor)* For every key alphabet size $d \ge 2$ and every normalized $d$-ary finite-transcript family $(X_{t,i}, Y_{t,j}, \sigma_t)$ ($0 \le i, j < d$), $\mathcal{E}_d(W; X, Y, \sigma) \ge \frac{2}{3}$.

*Proof.*
1. Fix a transcript index $t \in \{0, \dots, m - 1\}$, write $p_{t,ij} := \operatorname{tr}\tau_{t,ij} = \operatorname{tr}\big(\rho^{\otimes n}(X_{t,i} \otimes Y_{t,j})\big) \ge 0$, $s_t := \operatorname{tr}\sigma_t \ge 0$, $S_t := \frac{1}{2}\sigma_t \succeq 0$, and $d_{t,ii} := \|\tau_{t,ii} - S_t\|_1$ ($i \in \{0, 1\}$). Since $\tau_{t,01}, \tau_{t,10} \succeq 0$, Lemma 3.1(3) gives $\|\tau_{t,01}\|_1 = p_{t,01}$ and $\|\tau_{t,10}\|_1 = p_{t,10}$.
   Applying Lemma 3.2(2) to $A = \tau_{t,00} \succeq 0$, $B = \tau_{t,11} \succeq 0$, and $S = S_t \succeq 0$ (with $\operatorname{tr} S_t = \frac{1}{2} s_t$) gives
   $$3 d_{t,00} + 3 d_{t,11} + 4\|\sqrt{\tau_{t,00}}\sqrt{\tau_{t,11}}\|_1 \ge p_{t,00} + p_{t,11} + s_t.$$
   By Lemma 3.3 and Lemma 3.5, together with AM–GM,
   $$\|\sqrt{\tau_{t,00}}\sqrt{\tau_{t,11}}\|_1 = \left\|\sqrt{X_{t,0} \otimes Y_{t,0}}\,\rho^{\otimes n}\sqrt{X_{t,1} \otimes Y_{t,1}}\right\|_1 \le \sqrt{p_{t,01} p_{t,10}} \le \frac{p_{t,01} + p_{t,10}}{2}.$$
   Multiplying by $4$ gives $4\|\sqrt{\tau_{t,00}}\sqrt{\tau_{t,11}}\|_1 \le 2(p_{t,01} + p_{t,10})$; adding $p_{t,01} + p_{t,10}$ to both sides of the three-operator inequality yields
   $$3\big(d_{t,00} + p_{t,01} + p_{t,10} + d_{t,11}\big) \ge p_{t,00} + p_{t,01} + p_{t,10} + p_{t,11} + s_t.$$
   Summing over $t = 0, \dots, m - 1$ and using $\sum_{t,i,j} p_{t,ij} = 1$ and $\sum_t s_t = 1$ gives $3\,\mathcal{E}_2(W; X, Y, \sigma) \ge 1 + 1 = 2$, hence $\mathcal{E}_2(W; X, Y, \sigma) \ge \frac{2}{3}$.
2. For general $d \ge 2$, let $S_t := \frac{1}{d}\sigma_t \succeq 0$ ($\operatorname{tr} S_t = \frac{1}{d} s_t$) and $d_{t,ii} := \|\tau_{t,ii} - S_t\|_1$. For every ordered pair $(i, j)$ with $0 \le i \neq j < d$, Lemma 3.2(2) applied to $(\tau_{t,ii}, \tau_{t,jj}, S_t)$ and Lemmas 3.3 and 3.5 give
   $$3 d_{t,ii} + 3 d_{t,jj} + 2(p_{t,ij} + p_{t,ji}) \ge p_{t,ii} + p_{t,jj} + \frac{2}{d} s_t.$$
   Summing over all $d(d - 1)$ ordered pairs $i \neq j$ and dividing by $2(d - 1)$ gives
   $$3\sum_{i=0}^{d-1} d_{t,ii} + \frac{2}{d - 1}\sum_{i \neq j} p_{t,ij} \ge \sum_{i=0}^{d-1} p_{t,ii} + s_t.$$
   Since $d \ge 2$ implies $\frac{2}{d - 1} \le 2 \le 3$, adding $\sum_{i \neq j} p_{t,ij}$ to both sides yields $3\big(\sum_i d_{t,ii} + \sum_{i \neq j} p_{t,ij}\big) \ge \sum_{i,j} p_{t,ij} + s_t$. Summing over $t$ gives $3\,\mathcal{E}_d(W; X, Y, \sigma) \ge 2$, i.e., $\mathcal{E}_d(W; X, Y, \sigma) \ge \frac{2}{3}$. $\square$

---

## 4. Theorem 2: Exact General-$d$ Two-Transcript Public-Coin Protocol and Commuting-Block Sharpness

**Theorem 2.**
*For every integer $d \ge 2$, let $k := \lfloor \sqrt{d} \rfloor \ge 1$ and define*
$$\gamma_*(d) := 2 - \frac{2\big(d + k(k + 1)\big)}{d(2k + 1)}.$$
1. *(Universal two-transcript public-coin achievability)* *For every finite-dimensional bipartite density state $\rho \in \mathrm{Op}(A \times B)$ ($\rho \succeq 0$, $\operatorname{tr}\rho = 1$), every $n \ge 1$, and every purification matrix $W \in \mathrm{Op}(A^n \times B^n)$ satisfying $W W^\dagger = \rho^{\otimes n}$, there exists an explicit $m = 2$ public-coin protocol $(X, Y, \sigma)$ using scalar multiples of the identity on $A^n$ and $B^n$ such that $\mathcal{E}_d(W; X, Y, \sigma) = \gamma_*(d)$. In particular, at $d = 2$ ($k = 1$), $\mathcal{E}_2(W; X, Y, \sigma) = \frac{2}{3}$ holds for every state $\rho$ (including separable and pure product states), so `FiniteTranscriptBitGap W gap` fails for every $\mathrm{gap} > \frac{2}{3}$ (`finiteTranscriptBitGap_le_two_thirds` in `Solution.lean`).*
2. *(Exact general-$d$ lower bound for commuting per-transcript blocks)* *Let $A_0, \dots, A_{d-1}, S \in \mathrm{Op}(\iota)$ be pairwise commuting positive semidefinite operators. Then*
   $$(2k + 1)\sum_{i=0}^{d-1} \|A_i - S\|_1 + 2\sum_{0 \le i \neq j < d} \|\sqrt{A_i}\sqrt{A_j}\|_1 \ge (2k - 1)\sum_{i=0}^{d-1} \operatorname{tr} A_i + \Big((2k + 1)d - 2k(k + 1)\Big)\operatorname{tr} S.$$
   *Consequently, for every $\rho \in \mathcal{Z}_{\mathrm{cert}}(A:B)$, every $n \ge 1$, every purification $W W^\dagger = \rho^{\otimes n}$, and every finite-transcript protocol $(X, Y, \sigma)$ whose per-transcript blocks $(\tau_{t,00}, \dots, \tau_{t,d-1,d-1}, \sigma_t)$ commute for each $t$, one has $\mathcal{E}_d(W; X, Y, \sigma) \ge \gamma_*(d)$.*

*Proof.*
1. **Part 1 (Two-transcript public-coin protocol)**:
   Since $k = \lfloor \sqrt{d} \rfloor$, we have $1 \le k^2 \le d < (k + 1)^2$. Define the rational weights
   $$p_0 := \frac{k^2\big((k + 1)^2 - d\big)}{d(2k + 1)}, \qquad p_1 := 1 - p_0 = \frac{(k + 1)^2(d - k^2)}{d(2k + 1)},$$
   $$s_0 := \frac{d}{k^2}\,p_0 = \frac{(k + 1)^2 - d}{2k + 1}, \qquad s_1 := \frac{d}{(k + 1)^2}\,p_1 = \frac{d - k^2}{2k + 1}.$$
   Note that $(k + 1)^2 - d \ge 1$ and $d - k^2 \ge 0$, so $p_0 > 0$, $p_1 \ge 0$, $s_0 > 0$, $s_1 \ge 0$, and $s_0 + s_1 = \frac{(k + 1)^2 - k^2}{2k + 1} = 1$.
   Let $\rho_E := \mathrm{eveBlock}(W, I_{A^n}, I_{B^n}) = (W^\dagger W)^\top$. Then $\rho_E \succeq 0$ and $\operatorname{tr}\rho_E = \operatorname{tr}(W^\dagger W) = \operatorname{tr}(W W^\dagger) = \operatorname{tr}(\rho^{\otimes n}) = (\operatorname{tr}\rho)^n = 1$.
   Set $m := 2$ and define local effects on $A^n$ and $B^n$ and reference blocks on $E$ as follows:
   - **Transcript $t = 0$**: Alice and Bob share public weight $p_0$ and output independent uniform keys on $\{0, \dots, k - 1\}$:
     $$X_{0,i} := \begin{cases} \frac{p_0}{k} I_{A^n} & \text{if } 0 \le i < k, \\ 0 & \text{if } k \le i < d, \end{cases} \qquad Y_{0,j} := \begin{cases} \frac{1}{k} I_{B^n} & \text{if } 0 \le j < k, \\ 0 & \text{if } k \le j < d, \end{cases} \qquad \sigma_0 := s_0 \rho_E.$$
     Then $\tau_{0,ij} = \frac{p_0}{k^2} \rho_E$ for $0 \le i, j < k$ and $\tau_{0,ij} = 0$ otherwise. Crucially, on the $k$ active diagonal slots $0 \le i < k$, $\tau_{0,ii} - \frac{1}{d}\sigma_0 = \left(\frac{p_0}{k^2} - \frac{s_0}{d}\right)\rho_E = 0$ **identically**! Thus the $k$ active diagonal terms vanish, the $d - k$ inactive diagonal terms contribute $(d - k)\left\|-\frac{s_0}{d}\rho_E\right\|_1 = \frac{d - k}{d} s_0$, and the $k(k - 1)$ active off-diagonal terms ($0 \le i \neq j < k$) contribute $k(k - 1)\frac{p_0}{k^2} = \frac{k - 1}{k} p_0$.
   - **Transcript $t = 1$**: Alice and Bob share public weight $p_1$ and output independent uniform keys on $\{0, \dots, k\}$:
     $$X_{1,i} := \begin{cases} \frac{p_1}{k + 1} I_{A^n} & \text{if } 0 \le i \le k, \\ 0 & \text{if } k + 1 \le i < d, \end{cases} \qquad Y_{1,j} := \begin{cases} \frac{1}{k + 1} I_{B^n} & \text{if } 0 \le j \le k, \\ 0 & \text{if } k + 1 \le j < d, \end{cases} \qquad \sigma_1 := s_1 \rho_E.$$
     Again, on all $k + 1$ active diagonal slots $0 \le i \le k$, $\tau_{1,ii} - \frac{1}{d}\sigma_1 = \left(\frac{p_1}{(k + 1)^2} - \frac{s_1}{d}\right)\rho_E = 0$ identically! The $d - (k + 1)$ inactive diagonal terms contribute $\frac{d - k - 1}{d} s_1$, and the $(k + 1)k$ active off-diagonal terms contribute $\frac{k}{k + 1} p_1$.

   Checking normalizations: $\sum_{t=0}^1 \sum_{i,j} \operatorname{tr}\tau_{t,ij} = k^2 \frac{p_0}{k^2} + (k + 1)^2 \frac{p_1}{(k + 1)^2} = p_0 + p_1 = 1$, and $\operatorname{tr}\sigma_0 + \operatorname{tr}\sigma_1 = s_0 + s_1 = 1$. Summing all trace-norm terms gives
   $$\begin{aligned}
   \mathcal{E}_d(W; X, Y, \sigma) &= \frac{d - k}{d} s_0 + \frac{k - 1}{k} p_0 + \frac{d - k - 1}{d} s_1 + \frac{k}{k + 1} p_1 \\
   &= \frac{(d - k) d}{d k^2} p_0 + \frac{k - 1}{k} p_0 + \frac{(d - k - 1) d}{d (k + 1)^2} p_1 + \frac{k}{k + 1} p_1 \\
   &= \left(\frac{d + k^2 - 2k}{k^2}\right) p_0 + \left(\frac{d + (k + 1)^2 - 2(k + 1)}{(k + 1)^2}\right) p_1 \\
   &= \left(1 + \frac{d}{k^2} - \frac{2}{k}\right) p_0 + \left(1 + \frac{d}{(k + 1)^2} - \frac{2}{k + 1}\right) p_1.
   \end{aligned}$$
   Using $p_0 + p_1 = 1$ and $\frac{d}{k^2} p_0 + \frac{d}{(k + 1)^2} p_1 = s_0 + s_1 = 1$, this simplifies directly to
   $$\mathcal{E}_d(W; X, Y, \sigma) = 2 - 2\left(\frac{p_0}{k} + \frac{p_1}{k + 1}\right) = 2 - 2\,\frac{k\big((k + 1)^2 - d\big) + (k + 1)(d - k^2)}{d(2k + 1)} = 2 - \frac{2\big(d + k(k + 1)\big)}{d(2k + 1)} = \gamma_*(d).$$

2. **Part 2 (Commuting-block lower bound for all $d \ge 2$)**:
   Since $A_0, \dots, A_{d-1}, S \succeq 0$ pairwise commute, there exists a common orthonormal eigenbasis $\{e_1, \dots, e_N\}$ in which $A_i = \sum_{r=1}^N a_{i,r} \ket{e_r}\!\bra{e_r}$ and $S = \sum_{r=1}^N s_r \ket{e_r}\!\bra{e_r}$ with $a_{i,r}, s_r \ge 0$. Because both sides of the claimed operator inequality decouple additively across $r = 1, \dots, N$, it suffices to prove the scalar inequality for arbitrary $a_0, \dots, a_{d-1}, s \ge 0$:
   $$(2k + 1)\sum_{i=0}^{d-1} |a_i - s| + 2\sum_{0 \le i \neq j < d} \sqrt{a_i a_j} \ge (2k - 1)\sum_{i=0}^{d-1} a_i + \Big((2k + 1)d - 2k(k + 1)\Big) s.$$
   - **Case $s = 0$**: The inequality reduces to $(2k + 1)\sum_i a_i + 2\sum_{i \neq j}\sqrt{a_i a_j} \ge (2k - 1)\sum_i a_i$, i.e., $2\sum_i a_i + 2\sum_{i \neq j}\sqrt{a_i a_j} \ge 0$, which holds trivially since $a_i \ge 0$.
   - **Case $s > 0$**: By $1$-homogeneity, divide through by $s > 0$ and assume $s = 1$. Next set $x_i := \min(a_i, 1) \in [0, 1]$ and $u_i := a_i - x_i = \max(a_i - 1, 0) \ge 0$. Note that $|a_i - 1| = (1 - x_i) + u_i$ while $a_i = x_i + u_i$ and $\sqrt{a_i a_j} \ge \sqrt{x_i x_j}$. Moving from $x_i$ to $a_i = x_i + u_i$ increases $(2k + 1)\sum_i |a_i - 1| - (2k - 1)\sum_i a_i$ by $((2k + 1) - (2k - 1))\sum_i u_i = 2\sum_i u_i \ge 0$ and does not decrease $\sum_{i \neq j}\sqrt{a_i a_j}$. Thus it suffices to minimize over the compact hypercube $x = (x_0, \dots, x_{d-1}) \in [0, 1]^d$ the continuous surplus function
     $$G(x) := (2k + 1)\sum_{i=0}^{d-1} (1 - x_i) + 2\sum_{0 \le i \neq j < d} \sqrt{x_i x_j} - (2k - 1)\sum_{i=0}^{d-1} x_i - \Big((2k + 1)d - 2k(k + 1)\Big).$$
     Simplifying the linear terms gives
     $$G(x) = 2k(k + 1) - 4k\sum_{i=0}^{d-1} x_i + 2\sum_{0 \le i \neq j < d} \sqrt{x_i x_j}.$$
     For each coordinate $x_i \in [0, 1]$ with the remaining variables held fixed, $x_i \mapsto -4k x_i + 4\sqrt{x_i}\sum_{j \neq i}\sqrt{x_j}$ is **concave** on $[0, 1]$ (being a sum of the linear function $-4k x_i$ and a nonnegative multiple of the concave function $\sqrt{x_i}$). A continuous coordinatewise-concave function on $[0, 1]^d$ attains its global minimum at a vertex $x \in \{0, 1\}^d$. If $x \in \{0, 1\}^d$ has Hamming weight $m := \sum_{i=0}^{d-1} x_i \in \{0, 1, \dots, d\}$, then $\sum_{i \neq j}\sqrt{x_i x_j} = m(m - 1)$, and
     $$G(x) = 2k(k + 1) - 4k m + 2m(m - 1) = 2\big(m^2 - (2k + 1)m + k(k + 1)\big) = 2(m - k)(m - k - 1).$$
     Since $m$ and $k$ are integers, either $m \le k$ (so $m - k \le 0$ and $m - k - 1 < 0$) or $m \ge k + 1$ (so $m - k > 0$ and $m - k - 1 \ge 0$); in every case $(m - k)(m - k - 1) \ge 0$, proving $G(x) \ge 0$ on all of $[0, 1]^d$.

   Finally, for any $\rho \in \mathcal{Z}_{\mathrm{cert}}(A:B)$ and any transcript $t$ with commuting blocks $(\tau_{t,00}, \dots, \tau_{t,d-1,d-1}, \sigma_t)$, apply the inequality with $A_i = \tau_{t,ii}$ and $S = \frac{1}{d}\sigma_t$ ($\operatorname{tr} S = \frac{1}{d} s_t$). By Lemmas 3.3 and 3.5 and AM–GM, $2\sum_{i \neq j}\|\sqrt{\tau_{t,ii}}\sqrt{\tau_{t,jj}}\|_1 \le 2\sum_{i \neq j}\sqrt{p_{t,ij} p_{t,ji}} \le \sum_{i \neq j}(p_{t,ij} + p_{t,ji}) = 2\sum_{i \neq j} p_{t,ij}$. Adding $(2k - 1)\sum_{i \neq j} p_{t,ij}$ to both sides yields
   $$(2k + 1)\left(\sum_{i=0}^{d-1} \|\tau_{t,ii} - \tfrac{1}{d}\sigma_t\|_1 + \sum_{i \neq j} p_{t,ij}\right) \ge (2k - 1)\sum_{i,j=0}^{d-1} p_{t,ij} + \left(2k + 1 - \frac{2k(k + 1)}{d}\right) s_t.$$
   Summing over $t$ with $\sum_{t,i,j} p_{t,ij} = 1$ and $\sum_t s_t = 1$ yields $(2k + 1)\mathcal{E}_d \ge (2k - 1) + (2k + 1) - \frac{2k(k + 1)}{d} = 2(2k + 1) - \frac{2(d + k(k + 1))}{d}$, i.e., $\mathcal{E}_d \ge \gamma_*(d)$. $\square$

---

## 5. Theorem 3: Explicit Embedded $d = 8 \hookrightarrow 10$ Rational NPT Zero-Key Family and Machine-Verified Proof of `PC-264`

### 5.1 State Definition, Positivity, Unit Trace, and Peres–Horodecki Entanglement Witness

Let $\mathcal{H}_{10} := \mathbb{C}^{10}$ with computational basis $\{\ket{0}, \dots, \ket{9}\}$, and let $P_8 := \sum_{a=0}^7 \ket{a}\!\bra{a}$ denote the orthogonal projector onto $\mathcal{H}_8 \subset \mathcal{H}_{10}$. Define the unnormalized operator $R_* \in \mathrm{Op}(\mathrm{Fin}\,10 \times \mathrm{Fin}\,10)$ and normalized state $\rho_*$ by
$$R_* := 47\,(P_8 \otimes P_8) - 6\,\mathrm{SWAP}_8, \qquad \rho_* := \frac{1}{2960}\,R_*,$$
where $(\mathrm{SWAP}_8)_{(a,b),(a',b')} = 1$ if $a, b, a', b' < 8$ with $a = b'$ and $b = a'$, and $0$ otherwise. More generally, for $\lambda \in (0, 1]$, define the continuous one-parameter family
$$\tau_\lambda := \lambda\,\rho_* + (1 - \lambda)\ket{0, 1}\!\bra{0, 1}.$$

**Proposition 5.1 (Density and NPT entanglement of $\rho_*$ and $\tau_\lambda$).**
*For every $\lambda \in (0, 1]$:*
1. *$\tau_\lambda \succeq 0$ and $\operatorname{tr}\tau_\lambda = 1$. At $\lambda = 1$, $\rho_*$ has exact eigenvalues $\frac{41}{2960}$ (multiplicity $36$, on $\mathrm{Sym}^2(\mathbb{C}^8)$), $\frac{53}{2960}$ (multiplicity $28$, on $\Lambda^2(\mathbb{C}^8)$), and $0$ (multiplicity $36$, on $(\mathcal{H}_8 \otimes \mathcal{H}_8)^\perp$).*
2. *$\tau_\lambda$ is not separable (`¬ IsSeparable`). For $\lambda \in (0, 1)$, $\tau_\lambda$ is non-Werner, having distinct local marginals: since $\operatorname{tr}_B(\ket{0,1}\!\bra{0,1}) = \ket{0}\!\bra{0}$ and $\operatorname{tr}_A(\ket{0,1}\!\bra{0,1}) = \ket{1}\!\bra{1}$, one has $(\operatorname{tr}_B \tau_\lambda)_{0,0} - (\operatorname{tr}_A \tau_\lambda)_{0,0} = 1 - \lambda \neq 0$.*

*Proof.*
1. Define the Hermitian operator $A_8 := P_8 \otimes P_8 - \mathrm{SWAP}_8$ on $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$. Direct multiplication gives $A_8^\dagger A_8 = 2 A_8$, and
   $$R_* = 41\,(P_8 \otimes P_8) + 6\,A_8 = 41\,(P_8 \otimes P_8) + 3\,A_8^\dagger A_8 \succeq 0.$$
   Also $\operatorname{tr} R_* = \sum_{a,b=0}^7 (47 - 6\delta_{ab}) = 64 \times 47 - 8 \times 6 = 3008 - 48 = 2960$, so $\rho_* = \frac{1}{2960} R_* \succeq 0$ and $\operatorname{tr}\rho_* = 1$. Since $\ket{0,1}\!\bra{0,1} \succeq 0$ has trace $1$, every convex combination $\tau_\lambda$ ($\lambda \in (0, 1]$) satisfies $\tau_\lambda \succeq 0$ and $\operatorname{tr}\tau_\lambda = 1$.
2. For any operator $M \in \mathrm{Op}(A \times B)$, let $(M^{\Gamma_B})_{(a,b),(a',b')} := M_{(a,b'),(a',b)}$ denote partial transposition on $B$. For any product outer operator $((x \otimes y)(x \otimes y)^\dagger)^{\Gamma_B} = (x \otimes \bar{y})(x \otimes \bar{y})^\dagger \succeq 0$. Hence, if $\tau$ is separable ($\tau = \sum_{k=1}^r (x_k \otimes y_k)(x_k \otimes y_k)^\dagger$), then $\langle v, \tau^{\Gamma_B} v \rangle = \sum_{k=1}^r |\langle x_k \otimes \bar{y}_k, v \rangle|^2 \ge 0$ for every vector $v \in \mathbb{C}^{A \times B}$.
   Testing the unnormalized witness vector $u_8 := \sum_{a=0}^7 \ket{a, a} \in \mathbb{C}^{10} \otimes \mathbb{C}^{10}$ against $R_*^{\Gamma_B} = 47(P_8 \otimes P_8) - 6\ket{u_8}\!\bra{u_8}$ gives
   $$\langle u_8, R_*^{\Gamma_B} u_8 \rangle = 47\|u_8\|_2^2 - 6\|u_8\|_2^4 = 47 \times 8 - 6 \times 64 = 376 - 384 = -8 < 0.$$
   Moreover, $(\ket{0,1}\!\bra{0,1})^{\Gamma_B} = \ket{0,1}\!\bra{0,1}$ is orthogonal to $u_8$ (since $0 \neq 1$), so $\langle u_8, (\ket{0,1}\!\bra{0,1})^{\Gamma_B} u_8 \rangle = 0$. Consequently, for every $\lambda \in (0, 1]$,
   $$\langle u_8, \tau_\lambda^{\Gamma_B} u_8 \rangle = -\frac{8\lambda}{2960} = -\frac{\lambda}{370} < 0,$$
   contradicting $\langle u_8, \tau_\lambda^{\Gamma_B} u_8 \rangle \ge 0$ for separable states. $\square$

### 5.2 Explicit Rational Sum-of-Squares One-Copy Certificate $(K_{A,10}, K_{B,10}, Q_{10})$

We use the explicit $d = 8$ NPT Werner state $R_8 := 47 I_{64} - 6 F_{\mathrm{out}}$ ($\rho_8 = R_8 / 2960$) and explicit rational one-copy certificate $(K_{A,8}, K_{B,8}, Q_8)$ (with $S_3$ coefficients $\frac{2331}{2173}$, $-\frac{3000}{2173}$, and $\frac{11573}{4346}$) constructed by **Faisal (`arXiv:2611.34921v2`, Theorem 2(b) and Section VI)**. What our algebraic presentation and Lean 4.35.0 formalization add to Faisal's rational certificate is an explicit $4$-term rational Sum-of-Squares decomposition of the $\mathbb{C}[S_3]$ component $A_{S_3,\mp}$ together with explicit $2$- and $3$-term rational $\mathrm{LDL}^\top$ outer-product factorizations of the $3 \times 3$ Gram-sector blocks $W_{\varepsilon,\mp}$ on $\mathcal{H}_1^\pm$, reducing $J_8 \mp Q_8 \succeq 0$ and $(Q_8)^{\Gamma_{\mathrm{in}}} \succeq 0$ to direct rational polynomial identities checked inside the Lean 4.35.0 kernel without spectral diagonalization, followed by isometric pushforward of the output space from $\mathrm{Fin}\,8$ to $\mathrm{Fin}\,10$.

Let $\mathcal{W}_2 := \mathbb{C}^8 \otimes \mathbb{C}^8$ and $\mathcal{W}_4 := (\mathbb{C}^8 \otimes \mathbb{C}^8)_{\mathrm{in}} \otimes (\mathbb{C}^8 \otimes \mathbb{C}^8)_{\mathrm{out}}$ with wire labels $(1, 2, 3, 4) = (\mathrm{In}_A, \mathrm{In}_B, \mathrm{Out}_A, \mathrm{Out}_B)$. Let $F_{\mathrm{out}}$ be the swap on $(3, 4)$, $\Pi_\pm := \frac{1}{2}(I_{64} \pm F_{\mathrm{out}})$ be the symmetric and antisymmetric output projectors, $S$ be the swap on $(1, 2)$, and $F_{13}, F_{14}, F_{34}$ be the wire transpositions generating $S_3$ on $\{1, 3, 4\}$ (with $3$-cycles $C_+ := F_{13} F_{14}$ and $C_- := F_{14} F_{13}$). Define the three partial-isometry operators $T_0, T_1, T_2 : \mathcal{W}_2 \to \mathcal{W}_4$ by
$$(T_0)_{((a_1,a_2),(x_1,x_2)),(z_1,z_2)} := \delta_{a_1,a_2}\delta_{x_1,z_1}\delta_{x_2,z_2}, \qquad T_1 := F_{13} T_0, \qquad T_2 := F_{14} T_0.$$
Direct multiplication yields the exact Gram matrices $T_i^\dagger T_j \Pi_\varepsilon = (G_\varepsilon)_{ij} \Pi_\varepsilon$ ($\varepsilon \in \{+1, -1\}$), where
$$G_+ = \begin{pmatrix} 8 & 1 & 1 \\ 1 & 8 & 1 \\ 1 & 1 & 8 \end{pmatrix}, \quad G_+^{-1} = \frac{1}{70}\begin{pmatrix} 9 & -1 & -1 \\ -1 & 9 & -1 \\ -1 & -1 & 9 \end{pmatrix}, \qquad G_- = \begin{pmatrix} 8 & 1 & 1 \\ 1 & 8 & -1 \\ 1 & -1 & 8 \end{pmatrix}, \quad G_-^{-1} = \frac{1}{54}\begin{pmatrix} 7 & -1 & -1 \\ -1 & 7 & 1 \\ -1 & 1 & 7 \end{pmatrix}.$$
Hence $\Pi_{\mathcal{H}_1} := \sum_{i,j=0}^2 \big((G_+^{-1})_{ij} T_i \Pi_+ T_j^\dagger + (G_-^{-1})_{ij} T_i \Pi_- T_j^\dagger\big)$ is a Hermitian idempotent ($\Pi_{\mathcal{H}_1}^\dagger = \Pi_{\mathcal{H}_1}$, $\Pi_{\mathcal{H}_1}^2 = \Pi_{\mathcal{H}_1}$) projecting onto $\mathcal{H}_1 := \mathrm{ran}(T_0) + \mathrm{ran}(T_1) + \mathrm{ran}(T_2)$.

Define the local Choi kernels on $\mathcal{W}_2$ and the certificate operator $Q_8$ on $\mathcal{W}_4$:
1. $K_{A,8} := 5 I_{64} - 3 F_{\mathrm{out}} = 2 I_{64} + 6 \Pi_- \Pi_-^\dagger \succeq 0$.
2. $K_{B,8} := I_{64} + 2\ket{\tilde{u}_8}\!\bra{\tilde{u}_8} \succeq 0$, where $\tilde{u}_8 = \sum_{a=0}^7 \ket{a, a} \in \mathcal{W}_2$.
   Then $J_8 := K_{A,8} \boxtimes K_{B,8} = 5 I - 3 F_{13} + 4\,T_2 \Pi_+ T_2^\dagger + 16\,T_2 \Pi_- T_2^\dagger$.
3. Define three explicit factors $L_{Q,1}, L_{Q,2}, L_{Q,3} : \mathcal{W}_2 \to \mathcal{W}_4$:
   $$L_{Q,1} := S(5 T_0 - 9 T_1 + 10 T_2)\Pi_+, \qquad L_{Q,2} := S(5 T_0 + 3 T_1 + 10 T_2)\Pi_-, \qquad L_{Q,3} := S\left(-\frac{1}{8} T_0 + T_2\right)\Pi_-,$$
   and set
   $$Q_8^{\Gamma_{\mathrm{in}}} := \frac{1}{41} L_{Q,1} L_{Q,1}^\dagger + \frac{1}{53} L_{Q,2} L_{Q,2}^\dagger + L_{Q,3} L_{Q,3}^\dagger \succeq 0, \qquad Q_8 := \big(Q_8^{\Gamma_{\mathrm{in}}}\big)^{\Gamma_{\mathrm{in}}}.$$

**Proposition 5.2 (Exact rational SOS verification of $(K_{A,8}, K_{B,8}, Q_8)$).**
*The triple $(K_{A,8}, K_{B,8}, Q_8)$ satisfies:*
1. *(Condition C2)* $(Q_8)^{\Gamma_{\mathrm{in}}} = Q_8^{\Gamma_{\mathrm{in}}} \succeq 0$ manifestly as a sum of three $L L^\dagger$ terms with positive rational weights $\frac{1}{41}, \frac{1}{53}, 1 > 0$.
2. *(Diagram expansion)* Applying the $18$ exact partial-isometry input-transposition rules $S(T_i F_{\mathrm{out}}^e T_j^\dagger)^{\Gamma_{\mathrm{in}}} S$ ($i, j \in \{0, 1, 2\}$, $e \in \{0, 1\}$) yields
   $$Q_8 = \frac{2331}{2173} F_{13} + \frac{11573}{4346} F_{14} - \frac{3000}{2173}(C_+ + C_-) + \sum_{i,j=0}^2 \Big((w_{+,Q})_{ij} T_i \Pi_+ T_j^\dagger + (w_{-,Q})_{ij} T_i \Pi_- T_j^\dagger\Big),$$
   where
   $$w_{+,Q} = \begin{pmatrix} \frac{25}{41} & -\frac{7187}{34768} & \frac{11427}{34768} \\ -\frac{7187}{34768} & -\frac{973}{4346} & -\frac{1770}{2173} \\ \frac{11427}{34768} & -\frac{1770}{2173} & \frac{1962}{2173} \end{pmatrix}, \qquad w_{-,Q} = \begin{pmatrix} \frac{1653}{3392} & -\frac{21133}{34768} & \frac{59427}{34768} \\ -\frac{21133}{34768} & \frac{973}{4346} & -\frac{1770}{2173} \\ \frac{59427}{34768} & -\frac{1770}{2173} & -\frac{1962}{2173} \end{pmatrix}.$$
3. *(Condition C1: Exact rational SOS decomposition of $J_8 \mp Q_8$)* Both $J_8 - Q_8$ and $J_8 + Q_8$ commute with $\Pi_{\mathcal{H}_1}$ and decompose identically as
   $$J_8 \mp Q_8 = (I - \Pi_{\mathcal{H}_1})\,A_{S_3,\mp}\,(I - \Pi_{\mathcal{H}_1})^\dagger + \sum_{i,j=0}^2 \Big((W_{+,\mp})_{ij} T_i \Pi_+ T_j^\dagger + (W_{-,\mp})_{ij} T_i \Pi_- T_j^\dagger\Big),$$
   where:
   - In the $6$-dimensional group algebra $\mathbb{C}[S_3] = \mathrm{span}\{I, F_{13}, F_{14}, F_{34}, C_+, C_-\}$, $A_{S_3,\mp} = \sum_{r=1}^4 c_{\mp,r} B_{\mp,r} B_{\mp,r}^\dagger \succeq 0$ is an exact $4$-term rational sum of squares on the **entire** space $\mathcal{W}_4$, with $B_{\mp,1} = P_{\mathrm{triv}} = \frac{1}{6}(I + F_{13} + F_{14} + F_{34} + C_+ + C_-)$, $B_{\mp,2} = P_{\mathrm{sign}} = \frac{1}{6}(I - F_{13} - F_{14} - F_{34} + C_+ + C_-)$, $B_{\mp,4} = P_{\mathrm{std}} = \frac{1}{3}(2I - C_+ - C_-)$, and:
     - For $J_8 - Q_8$: $c_{-,1} = \frac{4457}{4346}$, $c_{-,2} = \frac{63003}{4346}$, $c_{-,3} = \frac{2173}{15730}$, $c_{-,4} = \frac{5050671}{136725160}$, $B_{-,3} = \frac{15730}{6519} I - \frac{23827}{13038} F_{13} - \frac{2723}{6519} F_{14} + \frac{29273}{13038} F_{34} - \frac{7865}{6519}(C_+ + C_-)$.
     - For $J_8 + Q_8$: $c_{+,1} = \frac{12927}{4346}$, $c_{+,2} = \frac{6533}{4346}$, $c_{+,3} = \frac{2173}{27730}$, $c_{+,4} = \frac{467925747}{241029160}$, $B_{+,3} = \frac{27730}{6519} I - \frac{28325}{13038} F_{13} + \frac{15761}{6519} F_{14} - \frac{3197}{13038} F_{34} - \frac{13865}{6519}(C_+ + C_-)$.
   - On $\mathcal{H}_1^\pm$, the $3 \times 3$ rational coefficient matrices $W_{\varepsilon,\mp} = \sum_r d_r v_r v_r^\top \succeq 0$ admit the exact rational $\mathrm{LDL}^\top$ outer-product decompositions:
     - $W_{+,-}$ ($2$ terms, capturing $(J_8 - Q_8)T_0 = 0$): $d_1 = \frac{27343}{304220}$, $v_1 = (1, -\frac{234283}{109372}, -\frac{640693}{109372})^\top$; $d_2 = \frac{3478911147}{26618519872}$, $v_2 = (0, 1, -1)^\top$.
     - $W_{-,-}$ ($2$ terms): $d_1 = \frac{140473}{417216}$, $v_1 = (1, -\frac{333628}{421419}, -\frac{3037724}{421419})^\top$; $d_2 = \frac{11290897159}{16483382766}$, $v_2 = (0, 1, -1)^\top$.
     - $W_{+,+}$ ($3$ terms): $d_1 = \frac{389873}{304220}$, $v_1 = (1, -\frac{878293}{1559492}, \frac{571157}{1559492})^\top$; $d_2 = \frac{160105135275}{379542924992}$, $v_2 = (0, 1, -\frac{299808313547}{160105135275})^\top$; $d_3 = \frac{584108905798}{160105135275}$, $v_3 = (0, 0, 1)^\top$.
     - $W_{-,+}$ ($3$ terms): $d_1 = \frac{4020479}{3754944}$, $v_1 = (1, -\frac{2614988}{4020479}, \frac{8000596}{4020479})^\top$; $d_2 = \frac{3063371563}{52419005202}$, $v_2 = (0, 1, \frac{23364732665}{3063371563})^\top$; $d_3 = \frac{25288190086}{3063371563}$, $v_3 = (0, 0, 1)^\top$.
4. *(Condition C3)* For every $x, y \in \mathrm{Fin}\,8 \times \mathrm{Fin}\,8$, $\sum_{a,b=0}^7 (J_8)_{((a,a),x),((b,b),y)} = (T_0^\dagger J_8 T_0)_{x,y} = (47 I_{64} - 6 F_{\mathrm{out}})_{x,y}$ and $\sum_{a,b=0}^7 (Q_8)_{((a,a),x),((b,b),y)} = (T_0^\dagger Q_8 T_0)_{x,y} = (47 I_{64} - 6 F_{\mathrm{out}})_{x,y}$ (indeed, $8 \times 0 + \frac{2331}{2173} + \frac{11573}{4346} + \frac{1}{2} g_0^\top(w_{+,Q} + w_{-,Q}) g_0 = 47$ and $-\frac{6000}{2173} + \frac{1}{2} g_0^\top(w_{+,Q} - w_{-,Q}) g_0 = -6$ for $g_0 = (8, 1, 1)^\top$).

*Proof.* Every identity in (1)–(4) is a finite rational polynomial identity verified both by exact `fractions.Fraction` arithmetic (`verify_pc264.py`, Suite 2) and inside the Lean 4.35.0 kernel (`Solution.lean`, Section 5: `choiInputTranspose_Q8_posSemidef`, `Q8_eq_decomp`, `J8_sub_Q8_posSemidef`, `J8_add_Q8_posSemidef`, `J8_diagSum_eq`, `Q8_diagSum_eq`). $\square$

**Theorem 3 (Machine-verified resolution of `PC-264`).**
*Let $E : \mathbb{C}^8 \to \mathbb{C}^{10}$ be the coordinate inclusion $E\ket{a} = \ket{a}$ ($0 \le a < 8$), $E_1 := I_8 \otimes E$, and $E_2 := I_{64} \otimes (E \otimes E)$. Setting $\mathrm{In} := \mathrm{Fin}\,8$, $\mathrm{Out} := \mathrm{Fin}\,10$, $c := 2960$, $K_{A,10} := E_1 K_{A,8} E_1^\dagger$, $K_{B,10} := E_1 K_{B,8} E_1^\dagger$, and $Q_{10} := E_2 Q_8 E_2^\dagger$ defines a valid one-copy certified representation of $2960\,\rho_*$ on $\mathbb{C}^{10} \otimes \mathbb{C}^{10}$. Consequently, $\rho_*$ satisfies `IsDensity rhoStar`, `¬ IsSeparable rhoStar`, and for all $n > 0$ and all $W$ with $W W^\dagger = \rho_*^{\otimes n}$, `FiniteTranscriptBitGap W (2 / 3)` and `FiniteTranscriptBitGap W (1 / 5)`.*

*Proof.* Congruence by $E_1$ and $E_2$ preserves positive semidefiniteness, satisfies $K_{A,10} \boxtimes K_{B,10} = E_2(K_{A,8} \boxtimes K_{B,8})E_2^\dagger$ and $Q_{10}^{\Gamma_{\mathrm{in}}} = E_2 Q_8^{\Gamma_{\mathrm{in}}} E_2^\dagger$ (since $E_2$ acts as the identity on $\mathrm{In} \times \mathrm{In}$), and pushes $47 I_{64} - 6 F_{\mathrm{out}}$ forward to $R_* = 2960\,\rho_*$. Theorem 1 then yields `FiniteTranscriptBitGap W (2 / 3)`, and since $\frac{1}{5} \le \frac{2}{3}$, `FiniteTranscriptBitGap W (1 / 5)` follows immediately. (For the non-Werner mixture $\tau_\lambda = \lambda \rho_* + (1 - \lambda)\ket{0, 1}\!\bra{0, 1}$, $\lambda \in (0, 1]$, adding an orthogonal $9$-th input symbol $\ket{8}$ with $K_A' = \sqrt{\lambda}\,K_{A,10} \oplus \sqrt{2960(1 - \lambda)}\ket{8, 0}\!\bra{8, 0}$, $K_B' = \sqrt{\lambda}\,K_{B,10} \oplus \sqrt{2960(1 - \lambda)}\ket{8, 1}\!\bra{8, 1}$, and $Q' = \lambda Q_{10} \oplus 2960(1 - \lambda)\ket{8,8,0,1}\!\bra{8,8,0,1}$ similarly certifies $2960\,\tau_\lambda \in \mathcal{Z}_{\mathrm{cert}}(\mathrm{Fin}\,10:\mathrm{Fin}\,10)$.) $\square$

---

## 6. Open Non-Commuting Operator Remark for $d \ge 3$

**Conjecture / Remark 6.1 (Non-commuting $d$-ary trace-norm inequality for $d \ge 3$).**
For $d = 2$, Lemma 3.2(2) proves the sharp inequality $(2k + 1)\sum_i \|A_i - S\|_1 + 2\sum_{i \neq j}\|\sqrt{A_i}\sqrt{A_j}\|_1 \ge (2k - 1)\sum_i \operatorname{tr} A_i + ((2k + 1)d - 2k(k + 1))\operatorname{tr} S$ ($k = \lfloor \sqrt{d} \rfloor$) for **arbitrary non-commuting** positive semidefinite operators, and Theorem 2(2) proves it for **arbitrary commuting** positive semidefinite tuples for all $d \ge 2$. We conjecture that the same inequality continues to hold for arbitrary non-commuting positive semidefinite tuples $(A_0, \dots, A_{d-1}, S)$ for all $d \ge 3$:
- Numerical testing across $5{,}000$ non-commuting complex Hermitian positive semidefinite trials (including rank-deficient boundary projections) produces zero violations (`verify_pc264.py`, Suite 4).
- Importantly, for $d \ge 3$ the trace-norm root-fidelity term $\|\sqrt{A_i}\sqrt{A_j}\|_1$ is **essential** and cannot be weakened to $\operatorname{tr}(\sqrt{A_i}\sqrt{A_j})$: on $\mathbb{C}^2$ at $d = 3$ ($k = 1$), taking $S = I_2$ ($\operatorname{tr} S = 2$, $\mathrm{RHS} = 1 \cdot 3 + (9 - 4)\cdot 2 = 13$) and the Mercedes-Benz trine rank-$1$ projectors $A_m = \ket{\psi_m}\!\bra{\psi_m}$ with $\ket{\psi_m} = \big(\cos\frac{m\pi}{3}, \sin\frac{m\pi}{3}\big)^\top$ ($m \in \{0, 1, 2\}$) gives $\|A_m - I_2\|_1 = 1$, $\|\sqrt{A_i}\sqrt{A_j}\|_1 = |\langle \psi_i, \psi_j \rangle| = \frac{1}{2}$ (so $\mathrm{LHS} = 3(3) + 2(6 \cdot \frac{1}{2}) = 15 > 13$), whereas $\operatorname{tr}(\sqrt{A_i}\sqrt{A_j}) = |\langle \psi_i, \psi_j \rangle|^2 = \frac{1}{4}$ gives $3(3) + 2(6 \cdot \frac{1}{4}) = 12 < 13$.

---

## 7. Sources Used

1. OpenAI, *Entanglement with zero distillable secret key in local dimension ten* (September 27, 2026).
2. Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three*, `arXiv:2611.34921v2` (2026).
3. Vjosa Blakaj, Karol Horodecki, Szymon Poszwa, Thomas Theurer, and Marek Winczewski, *NPT states with zero distillable secret key and the relative entropy of secrecy*, `arXiv:2611.37775` (2026).
4. Karol Horodecki, Michał Horodecki, Paweł Horodecki, and Jonathan Oppenheim, *Secure key from bound entanglement*, Phys. Rev. Lett. **94**, 160502 (2005), `arXiv:quant-ph/0309110`.
5. Karol Horodecki, Michał Horodecki, Paweł Horodecki, and Jonathan Oppenheim, *General paradigm for distilling classical key from quantum states*, IEEE Trans. Inf. Theory **55**, 1898–1929 (2009), `arXiv:quant-ph/0506189`.
6. Reinhard F. Werner, *Quantum states with Einstein-Podolsky-Rosen correlations admitting a hidden-variable model*, Phys. Rev. A **40**, 4277–4281 (1989).
7. Asher Peres, *Separability criterion for density matrices*, Phys. Rev. Lett. **77**, 1413–1415 (1996).
8. Robert T. Powers and Erling Størmer, *Free states of the canonical anticommutation relations*, Commun. Math. Phys. **16**, 1–33 (1970).
9. Mohammad Alakhrass, *A note on sectorial matrices*, Linear Multilinear Algebra **68**, 2228–2238 (2020).
10. Rajendra Bhatia, *Positive Definite Matrices*, Princeton University Press (2007).
