[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An unconditional finite-J constraint on leakage into the *entire* macroscopic colour sector

This acts directly on the ordinary Lorentzian 24-flag transfer \(S_J=\Phi_J/\rho_J\), \(\rho_J=\|\Phi_J\|\ge c_\gamma J^{-48}\), without knowing its true asymptotic pressure. The input projection \(P_{J,K}\) allows **all** physically admissible matching offsets, every input intertwiner and arbitrary entanglement, bounding only the 24 ordinary spin dimensions by \(K\le c_0J\). The output is the entire macroscopic sector \(M_J\) with the 36 true slice dimensions in \([cJ,CJ]\), all dependent/independent colour choices, matching spins, and every invariant tag retained. The conclusion is not that the total Hilbert weight of this rectangle vanishes: it is a uniform bound on its *largest Schmidt coefficients* in a designated true gauge-graph bipartition, which sharply distinguishes coherent low-rank escape from weight spread over many channels.

## 1. A genuine physical bipartition, not independent copies of a colour

On the real flag graph put all twelve even tetrahedra on one side and the twelve odd tetrahedra on the other. Every one of its 36 actual edges is incident to exactly one tetrahedron of each parity. Thus colour matching makes the exact cap space the diagonal block subspace
\[
 \bigoplus_{\mathbf n} H_{\rm even}(\mathbf n)\otimes H_{\rm odd}(\mathbf n)
  \ \subseteq\ (\bigoplus_{\mathbf n}H_{\rm even}(\mathbf n))
           \otimes(\bigoplus_{\mathbf n}H_{\rm odd}(\mathbf n)).
\]
Equivalently, reshape a genuine cap vector into the block-diagonal HS matrix with one physical colour register \(\mathbf n\), not an independent colour sum at both ends. Its singular coefficients are the usual even/odd Schmidt amplitudes. They include classical colour-sector spread; do not interpret the whole bound as entanglement of shape tags *conditioned on one fixed colour*. Parity here is that of the four-bit flag permutation, distinct from the pointwise-reflection half algebra giving positivity of the original transfer. A fixed seam rephasing of the full operator changes only its individual colour block phases and does not change these singular coefficients.

For a unit input \(f\in P_{J,K}\) define \(W=\operatorname{mat}_{\rm even|odd}(M_J S_J f)\). Then for fixed macro ratio bounds and finite real physical \(\gamma\),
\[
 \|W\|_{\rm op}\le C_\gamma K^{80}J^{-6}(1+\log J)^b.       \tag{1}
\]
This is uniform on the *entire* output colour rectangle: there is no factor \(J^{18}\) for its colour count because the norm here is the maximum singular value of the physical block-diagonal matrix. A second, stronger estimate \(C_\gamma K^{80}J^{-8}(1+\log J)^b\) holds on the subrectangle where, for each of the six actual middles, every pair of its four ordinary outgoing colours differs by at least \(\delta J\). In that version take \(K\le c_0 J\) with \(c_0\) also sufficiently small relative to \(\delta\).

## 2. Why both endpoint operators can be used on each of the twelve true pairings

Fix temporarily a genuine physical input colour list and product input tag, a complete outgoing macro colour list, the fourteen actual radial spins, and the 24 normalized unmatched side tags. At each cell \(A\) is the prepared cap, \(B\) the outgoing cap and \(C\) the matched shared side. Its entire remaining tensor is the integrated matrix \(H_t:C\to B\). The actual compact tag identity between the two flags at matched edge \(e\) yields exactly \(H_t U_e H_{t'}^\top\), with its original unitary dual. All other side tags have temporarily been specified, so reshaping the complete outgoing shape vector by even/odd flags produces the tensor product of these twelve matrices. Unlike the Hilbert norm of the outgoing vector, its **matrix operator norm** satisfies
\[
 \Big\|\bigotimes_{e\ {\rm matched}} H_{t(e)} U_e H_{t'(e)}^\top\Big\|_{\rm op}
           \le\prod_{t=1}^{24}\|H_t\|_{\rm op}.
\]
We are not using an impossible operator--operator bound for the *Hilbert–Schmidt* norm of a sewn matrix. The chosen physical output statistic is exactly what allows both real operators to be retained.

Use the true noncompact opposite matching bound of bivalent-macro-vertex-max-norm and low-input-macro-star-norm, with the actual prepared high/low root \(A\): its opposite pairs each contain one large and one small leg, so their genuine coupled spin must be \(\gtrsim J\) regardless of the arbitrary normalized \(A\) tag. In particular its root op factor \(O(J^{-1/2})\) also holds when the input matched spin \(u\) differs from its equator \(h_t\), as allowed by \(|u-h_t|\le O(K)\); exact equality was never needed in this split. In log dimensions \(H=\log_2J\), \(p,t,q\) the two extreme and middle radial logs, the physical \(\|H_t\|_{\rm op}\) gains at least
\[
 3H/2+q+[H+\max(H,p)+\max(p,t)+\max(H,t)]/2
\]
or its \(p,q\) swap, up to bounded log errors. These are genuine integrated four-site rim-max estimates including the third remaining radial edge; large group rapidity tails were already restored.

For radial spins \(O(J)\), use the true conditional counts of the earlier macro estimate: no small radial pair can be adjacent on an ordinary edge since its outgoing \(n_e\asymp J\), its input is small, and the true four-leg polygon must close. A large radial next to a small radial lies within \(C(K+d_{\rm small})\), hence has at most \(C K d_{\rm small}\) possibilities. Book the factor \(K^{14}\) globally and use the same local costs after enumerating all small vertices. Clip the remaining log dimensions at \(H\) with \(O(1)\) errors. If the middle is small, both extremes are \(H+O(1)\); the op gain minus true cost is at least \(9H/2-(4H/3+5t/6)\ge7H/3\). If the middle is macroscopic, write \(M=\max(p,q)\), \(m=\min(p,q)\). The margin is at least
\[
 7H/2+M-[5H/4+(p+q)/3+m/4]
     =9H/4+2M/3-7m/12\ \ge\ 9H/4+M/12 .
\]
In particular every flag pays \(9H/4\), or \(7H/3\) when at least one extreme is macroscopic. For the pairwise-separated output, were two of the four extreme neighbours of a fixed middle small, the true polygons would put both corresponding \(n_e\)'s within \(C(K+d_{\rm small})\) of this *same* middle radial. Pairwise \(\delta J\) separation excludes this for sufficiently small fixed low threshold. Thus at most one of the middle's four distinct extremes can be small and **every** one of its four flags has a macroscopic extreme. In the far radial hierarchy connectedness of the 24 ordinary edges gives all fourteen radial logs comparable to the largest \(R>H\). Their independent true weight/count cost \(H+7R/6\), against op gain \(2H+5R/2\), gives \(7H/3+4(R-H)/3\) per flag, so the full actual infinite tail sums geometrically. These bounds give raw powers \(J^{-54}\) and \(J^{-56}\) respectively after the actual radial sum.

Restore the genuine small-side factors: the 24 small input half-face weights cost \(K^{12}\); radial conditional-count widening \(K^{14}\); summing the 24 temporarily fixed normalized unmatched side tags \(K^{24}\); restoring the entire initially fixed input shape and ordinary colour lists by Hilbert Cauchy costs \(K^{12}\) each. Finally the twelve actual input matching offsets have \(O(K)\) choices each by Gauss, costing \(K^6\) by that same input Cauchy. Total \(K^{80}\). These steps use the triangle inequality only after each finite pair sewing; all signed radial assignments and complete original side identities and hyperbolic integrals are included in the bound. Divide by the original whole lower \(\rho_J\gtrsim J^{-48}\), giving (1). It also bounds the area-scaled transfer \(Z_J\Phi_J\) up to a fixed ratio constant.

## 3. What the true original complement can and cannot do

Let \(s_i(W)\) be the Schmidt amplitudes of the unnormalized complete macro output. From (1), every integer \(D\ge1\) obeys
\[
 \sum_{i=1}^{D}s_i(W)^2
   \le C_\gamma D\,K^{160}J^{-12}(1+\log J)^{2b},
\]
with \(J^{-16}\) in the separated region. Thus when \(K=J^\kappa\), any macro colour/shape preparation of total Schmidt rank \(O(J^d)\) has vanishing direct overlap for \(d+160\kappa<12\), or \(<16\) in the separated region. This includes arbitrary entanglement on each parity half and arbitrary coherent superpositions of colours subjected only to this Schmidt budget, not just product coherent tetrahedra or a one-parameter star path.

In particular, if the total normalized transfer from this low patch into the whole macro rectangle has norm at least a fixed \(w>0\), its normalized conditional output has largest squared Schmidt coefficient \(\le C_w K^{160}J^{-12}\operatorname{polylog}J\). Its even/odd min-entropy is at least \((12-160\kappa)\log J-O_w(\log\log J)\), or \((16-160\kappa)\log J-O_w(\log\log J)\) on the separated region with the same strength premise. This is a dichotomy in the original finite-high-spin operator: significant leakage is possible only spread across many colour/shape modes; no total-rectangle norm upper at the matching pressure scale is asserted.

For an actual later step of the *unmeasured* normalized evolution, decompose its input vector only for this estimate. The norm captured by any chosen \(D\) left or right Schmidt modes in the macro output is at most \(C_\gamma\sqrt D K^{80} J^{-6}\operatorname{polylog}J+\|(I-P_{J,K})v\|\) for a previous unit vector \(v\), because the full \(S_J\) is a contraction. Thus an appreciable few-mode macro signal at that step requires pre-existing weight outside the low-colour subspace; there was no intermediate projective operation on the history. Macro states broadly distributed over colours or entangled across many parity slots, intermediate-growth exterior sectors and unrestricted pressure equality remain open.

**Verification scope.** The actual parity incidence, single-near-middle triangle check, local budgets and exact powers are Lean arithmetic. The integrated operator norms use the previous genuine Lorentzian estimates; the Schmidt/functional-analytic statements are analytic.
