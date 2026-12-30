[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Published alternate hybrid MS Hamiltonian diagonalization: actual regular-background all-mode interface and literature scope

This module adopts the *published* alternate canonical splitting of Elizaga Navascués--Mena Marugán--Thiemann [arXiv:1903.05695v2](https://arxiv.org/html/1903.05695v2), Eqs.(15)--(23),(26)--(29),(37)--(41), and its effective reconstruction in [arXiv:2102.00124v3](https://arxiv.org/html/2102.00124v3). It is distinct from the original normalized gauge-invariant operator of [arXiv:1503.03907v2](https://arxiv.org/html/1503.03907v2), including its inverse geometry terms. The latter's verified common-domain and renormalized signed results are retained. The new gauge-invariant canonical variables purposefully change the quadratic splitting of the background and perturbations *before* quantization; background-dependent transformations are not known to give equivalent full polymeric quantum operators. Here give an exact all-mode construction on regular classical background flow tubes, also the prescribed fixed effective trajectories of 2102.00124. It implements the inherited diagonalization, with a genuine Fock Hilbert-domain result, and does not assume a full joint unbounded operator realization of those new background coefficients.

## 1. The actual published source and alternate canonical variables

Use the homogeneous Hamiltonian and standard masses of 1903.05695v2 Eqs.(2),(5),(6), with \(H_0=[\pi_\phi^2-(4\pi G/3)a^2\pi_a^2+2l_0^6a^6V]/(2l_0^3a^3)\):
\[
 s_t=\frac{16\pi^2G^2\pi_a^2}{9l_0^6a^2}-8\pi Ga^2V,\qquad
 s_s=s_t+a^2\left(V''+48\pi GV-\frac{12\pi_\phi V'}{a\pi_a}
                   -\frac{72l_0^6a^4V^2}{\pi_a^2}\right).
\]
The extensive hybrid review [arXiv:2011.04559v3](https://arxiv.org/html/2011.04559v3) also states the diagonalization directly for the *linear-in-inflaton-momentum* mass of its original gauge-invariant constraint, Eqs.(69)--(72),(124). The connection is exact already classically. Set \(l_0=2\pi\), \(L=l_0^6=64\pi^6\), \(K=\pi G\), \(p=\pi_a\), and \(H=3H_0^{(2)}=4Ka^2p^2-6La^6V\). In the review's notation the scalar mass is \(s^{(s)}+r^{(s)}\pi_\phi\), with
\[
 s^{(s)}=\frac{2H_0^{(2)}}{La^4}\Big(\frac{38K}{3}
                     -\frac{9H_0^{(2)}}{a^2p^2}\Big)
          +a^2(V''-16KV/3),\qquad
 r^{(s)}=-12aV'/p .
\]
Expanding these expressions on the stated regular chart gives exactly \(s_s\) printed above. For example, clearing the nonzero common denominator \(9La^6p^2\), the difference of the nonderivative, nonodd pieces reduces to the polynomial identity
\[
 76KHa^2p^2-18H^2-48KLa^8p^2V
     =16K^2a^4p^4+360KLa^8p^2V-648L^2a^{12}V^2.
\]
The \(V''\) and linear \(-12aV'\pi_\phi/p\) terms agree separately. Thus carrying the published alternate Riccati diagonalization over to the above classical source does **not** discard the original linear momentum contribution or its inverse classical momentum-squared term. It still does not transfer an inverse quantum operator domain.

Here \(V(\phi)=m^2\phi^2/2\) is the actual massive model potential, and the regular chart is \(a>0,\ \pi_a\ne0\). Tensor polarizations use \(s_t\) and no scalar inverse-\(\pi_a\) term. Consider a compact smooth tube of regular conformal-time Hamiltonian trajectories of the real vector field \(a\{\cdot,H_0\}\), around any trajectory segment that stays in that chart. Take a smooth transverse initial section (away from a zero of the vector field). The source masses and their derivatives are bounded on the tube. This uses the actual full background Hamiltonian and its regular local phase-space geometry, not a newly chosen effective mass function.

For each actual nonzero torus wave number \(k=2\pi|\vec n|/l_0\), use the source's annihilation coordinate \(b_{\vec k}=f_k v_{\vec k}+g_k\overline{\pi_{v_{\vec k}}}\), with \(f_k\bar g_k-g_k\bar f_k=-i\). Their background dependence entails the true quadratic changes to the homogeneous canonical variables in Eqs.(15)--(16); these must accompany the perturbative transformation. The source's modified perturbative Hamiltonian includes the corresponding Poisson-bracket corrections (18). With \(h_k=f_k/g_k\), its off-diagonal coefficient is \(g_k^2 (k^2+s+h_k^2-a\{h_k,H_0\})\). Thus the cited diagonalization equation is
\[
 a\{h_k,H_0\}=k^2+s+h_k^2,\qquad \Im h_k<0.
\]
In the source's constant-\(g_k\)-phase convention the diagonal frequency is \(\Omega_k=-\Im h_k\). These identities are exact at the quadratic perturbative order; one must not replace the changed Hamiltonian by an instantaneous squeeze of the old constraint while keeping its homogeneous variables fixed.

The old background-independent massless Fock pair coefficient is \(O(k^{-1})\) for nonzero time-dependent mass and fails the three-dimensional vacuum square condition. The published alternate variables instead require the high-mode relations (11),(21),(22) of 1903.05695v2, including the cancellation of this leading term. Our regular-tube implementation below realizes this condition, and the exact Riccati equation, rather than supposing a possible infinite asymptotic series already converges.

## 2. Exact regular-tube Riccati solution for every physical mode

Parameterize the tube by a transverse label \(z\) and conformal time \(\eta\) starting at \(\eta_0\). On each characteristic solve the **actual** real MS (or tensor) mode equation
\[
 u_k''+(k^2+s)u_k=0,\qquad
 u_k(\eta_0,z)=1,\quad u_k'(\eta_0,z)=-h_{k,0}(z)
\]
for prescribed smooth \(h_{k,0}\) with strictly negative imaginary part. It is a linear finite-time ODE with smooth real coefficient, so has a unique smooth solution on the compact tube. The Wronskian identity
\[
 \Im(\overline{u_k}u_k')=-\Im h_{k,0}>0
\]
is constant along each trajectory by the exact real mode equation. Therefore \(u_k\) never vanishes, even if the actual low-mode \(k^2+s\) is negative during parts of the interval. The expression
\[
 h_k=-u_k'/u_k
\]
solves the stated characteristic Riccati equation with
\(-\Im h_k=(-\Im h_{k,0})/|u_k|^2>0\). This proves existence, no finite-interval Riccati pole, and smooth transverse dependence for every physical mode on the whole regular compact tube. It is not a uniqueness assertion independent of the specified initial transversal data.

The required ultraviolet behavior may be imposed on those initial data without postulating convergence of the infinite formal WKB series. Along the tube use the equivalent direct Riccati expansion \(H_{k,M}=-ik+\sum_{j=1}^M r_j k^{-j}\), with
\[
 r_1=-is/2,\qquad
 r_{j+1}=\frac{\sum_{\ell+m=j,\ \ell,m\ge1}r_\ell r_m-r_j'}{2i}.
\]
Here prime denotes the actual conformal-time derivative along the background Hamiltonian flow. This recursion is obtained simply by equating powers in the original Riccati equation; under inversion \(k/h-i\) it is the same asymptotic prescription as their Eqs.(26)--(27) for \(\gamma_j\), with the stated initial \(\gamma_0=s\). In particular \(r_2=s'/4\); real \(s\) gives the necessary large-\(k\) leading imaginary sign. Direct substitution gives a residual \(H_{k,M}'-k^2-s-H_{k,M}^2=O(k^{-M})\) in every fixed finite background differentiability norm, on any regular compact tube of adequate differentiability.

For any given order choose the initial data to agree with the truncation through one further term. For a *single* collection to every order when the tube is smooth, one may choose a slow diagonal sequence of truncation orders at the initial transversal: take increasing thresholds \(K_j\) such that the \(C^j\) norm of \(r_j(\eta_0,\cdot)\) is bounded by \(2^{-j}K_j\), include that term with a smooth scalar cutoff which is zero for \(k<K_j\) and one for \(k>2K_j\). Only finitely many terms are included at each \(k\). The tail from \(j\ge M+2\) is bounded in fixed \(C^q\) norm (\(M\ge q\)) by \(\sum 2^{-j} k^{-(j-1)}\); each of the finitely many earlier coefficients is eventually included unchanged. This prescribes an honest all-orders asymptotic initial family, not an assertion of convergence of the unrestricted power series. Its imaginary part is strictly negative at sufficiently large \(k\); choose any strictly negative smooth initial \(h\) for the finitely many other modes.

To check propagation of the expansion, put \(d_k=h_k-H_{k,M}\). Its exact equation is
\[
 d_k'=2H_{k,M}d_k+d_k^2-\big(H_{k,M}'-k^2-s-H_{k,M}^2\big).
\]
The integrating factor of the linear part has uniformly bounded modulus on the fixed interval: the leading term of \(H\) is purely imaginary and \(\Re H_{k,M}=O(k^{-2})\). With the chosen initial difference and the actual uniform residual, the integral equation and a small-error bootstrap give \(\sup|d_k|=O(k^{-M})\). One direct bound is to suppose \(|d_k|\le C k^{-M}\) up to a first exit; integrating the residual and initial term with the uniform integrating factor bounds gives at most \(C' k^{-M}+C''k^{-2M}\), strictly below the chosen larger bootstrap constant for high \(k\). The fixed interval works on either side of the initial slice, with the same Wronskian global existence. Differentiating this equation in transverse labels yields the same induction for each finite derivative order: the highest derivative has linear coefficient \(2(H_{k,M}+d_k)\) of uniformly bounded integrating-factor modulus, and lower differentiated products and residuals obey the preceding estimates. Time derivatives may lose powers of \(k\), which are paid by first taking a higher finite \(M\). This realizes the formal prescription to every finite accuracy on the same exact solutions. In particular, uniformly on the tube with first background derivatives,
\[
 h_k=-ik-\frac{i s}{2k}+O(k^{-2}),\qquad
 \partial_z h_k=O(k^{-1}),\qquad
 \partial_\eta h_k=O(k^{-1}),\qquad \Omega_k=k+O(k^{-1}).
\]
No analytic uniqueness from the asymptotic series is assumed; the extra transversal choice remains part of the fixed-background construction.

## 3. Published canonical split with the genuine compact-mode Hilbert properties

Choose the constant phase \(g_k=i/\sqrt{2\Omega_k}\), \(f_k=h_k g_k\). It has \(f_k\bar g_k-g_k\bar f_k=-i\) exactly and the phase prescription of the source (37) up to an allowed constant. The inherited source diagonal Hamiltonian in conformal-time normalization is \(\sum_{\vec k\ne0}\Omega_k\bar b_{\vec k}b_{\vec k}\), with both tensor polarizations included when appropriate. This is the actual new canonical expression, including the changes (15)--(18).

At each fixed background point the ordinary reference annihilator is \(b^0_{\vec k}=\sqrt{k/2}\,v_{\vec k}+i\overline{\pi_{v_{\vec k}}}/\sqrt{2k}\). The Bogoliubov creation coefficient of our variables relative to it is
\[
 \beta_k=\frac{f_k}{\sqrt{2k}}+i g_k\sqrt{k/2}
             =\frac{g_k}{\sqrt{2k}}(h_k+ik)=O(k^{-2}).
\]
Thus the creation coefficient is square summable over the actual complete three-torus spectrum, by \(\sum_{\vec n\ne0}|\vec n|^{-4}<\infty\). The standard bosonic implementability criterion gives unitary equivalence of these **fixed-background** Fock representations of the linear gauge invariants. In particular there is no new Fock-space inequivalence at a specified regular classical trajectory point. This does not implement the homogeneous quantum canonical transformations.

The genuine background correction coefficients in Eqs.(15)--(16) also have finite fixed-background Hilbert pair rows on every finite-occupation vector: the form \(f_k\partial g_k-g_k\partial f_k=-g_k^2\partial h_k\) is \(O(k^{-2})\) for each local background partial derivative, and the number coefficients made of the corresponding \(f,g\) derivatives have the same order from \(f_k=O(k^{1/2})\), \(g_k=O(k^{-1/2})\), \(\partial f_k=O(k^{-3/2})\), \(\partial g_k=O(k^{-5/2})\). Thus every actual pair coefficient sequence for these corrections is square summable. This is a c-number background statement with an ordinary dense finite-occupation domain, not a domain assertion for quantized noncommuting background factors.

For the exact diagonal Hamiltonian on each such fixed background, \(\Omega_k/k\) is uniformly bounded above and below on the compact tube: high \(k\) by the uniform asymptotic, and the finitely many low modes by the strictly positive continuous \(-\Im h_k\). Multiplication on the true Fock occupation basis by \(\sum_k\Omega_k N_k\) is therefore positive selfadjoint with common domain of the genuine free conformal energy \(H_{\mathrm{free}}=\sum kN_k\) and equivalent graph norm. It has the ordinary finite-occupation graph core; the vacuum is in the kernel of this normal-ordered perturbative part. Along a fixed background trajectory the frequencies are scalar time functions, so the commuting propagator is the diagonal phase \(e^{-i\sum N_k\int\Omega_k d\eta}\). It is strongly continuous on Fock space by dominated convergence of the occupation coefficients, preserves the common energy graph, and differentiates therein to the actual Schrödinger equation on that graph by the uniform energy bound. Multiplying by the bounded positive \(a^{-1}\) if the source's corresponding lapse convention is used has the same domain conclusion. This is an exact all-mode Fock Hilbert realization of the published alternate **fixed-background** Hamiltonian rather than a statement about the full quantum background constraint.

## 4. The published effective LQC extension and its limitations

The follow-up 2102.00124v3 Eqs.(17)--(24) uses the same diagonal variables. In its stated effective regime it reconstructs the MS field with coefficients \(\tilde h_k,\tilde g_k\) and proves that standard hyperbolic MS equations in a \(k\)-independent time require \(\tilde\Omega_k=-\Im\tilde h_k\) and \(\tilde h_k'=k^2+\tilde s+\tilde h_k^2\). Its Eqs.(26)--(33) further identify conformal time and the prescription of quantizing the Poisson brackets in the frequency (outside the original mass \(s\)) as operator commutators. In this regime the reconstructed mass is the effective value \([s]^{\rm eff}_\Gamma\). Our exact Wronskian and uniform graph construction applies directly to any regular finite interval of that chosen real smooth effective mass, for scalar or tensor modes. On the actual effective massive bounce, use its regular effective MS mass rather than substituting an ill-defined classical inverse momentum at an effective turning point. This realizes the inherited effective equation with true all-mode Fock Hilbert action. It does not prove that a chosen polymeric background operator has the required commutator on a common domain or that a background state satisfies the paper's effective assumptions.

In particular 2102.00124 explicitly works with separated states \(\Gamma\psi\) and ignores background backreaction for its objectives, Eqs.(10)--(11). Its effective quantities allow expectation values or weaker correspondences. The bare-source ultraviolet issue is avoided by changing the canonical splitting, not by a theorem identifying the selfadjoint completion of the original 1503.03907 massless-Fock signed constraint. The unbounded operator definition of the new \(\Omega_k\) in a polymeric background, its Poisson-bracket/commutator realization, and the signed homogeneous-plus-occupation-sector constraint with physical rigging measure remain separate. None is fixed by positive pointwise classical \(\Omega_k\), nor by the fixed-background Fock unitary equivalence.

## 5. Literature scope and transfer to the ongoing original operator project

The following original papers were checked for the current full operator-domain bottleneck. These are deliberately distinctions between the published physical constructions, not critiques of the papers for failing to solve a different problem.

* [arXiv:1205.1917v1](https://arxiv.org/pdf/1205.1917v1), §IV.C (4.11)--(4.14): massive closed \(S^3\) model uses zeroth and second perturbative orders, determines the second through a sourced homogeneous volume recurrence from minimal volume data, and equips initial data with a reality-condition inner product. It calls its solution construction formal. The stated deparametrized field equivalence is not equivalence of arbitrary joint constraint selfadjoint realizations. The original spatial model differs from the present flat torus.

* [arXiv:1307.5222v2](https://arxiv.org/pdf/1307.5222v2), §IV.B (64): the flat massive torus analogue has the same perturbative volume initial-data mechanism, with a positive scalar--Fock initial norm. The existing original longitudinal-model note `hybrid-inflaton-perturbative-volume-ultraviolet-domain.md` already establishes the precise all-mode negative Fock-energy scale for this finite-volume-band sourced equation. That weak order-by-order method is directly reusable for that quantization. The even inverse \(H_b Q^{-1}H_b\) of the distinct 1503 gauge-invariant ordering is not finite volume band; its source needs separate inverse-domain control on generalized zeroth-order profiles. In neither model does the initial-data norm alone identify a signed operator's spectral zero density.

* [arXiv:1006.2369v2](https://arxiv.org/html/1006.2369), §§III--IV, and [arXiv:1012.3713v1](https://arxiv.org/html/1012.3713), §2: actual scheme-B Bianchi I superselection and well-posed vacuum volume initial data; the interacting Gowdy field recursion is formal/perturbative in its interaction, with the reality-condition physical Fock initial space. Scheme B is not the same as the scheme-A genuine spectral results already established in this project. The field is effectively one-dimensional in its wave numbers, unlike the three-dimensional massive MS modes. [arXiv:1608.05947](https://arxiv.org/html/1608.05947), §2, explicitly separates the assumed scheme-B selfadjointness from the formal data construction.

* [arXiv:1407.0998v2](https://arxiv.org/html/1407.0998), §§IV--V, takes a positive part of a per-\(\phi\) homogeneous operator and assumes a possibly nonunique selfadjoint realization; its BO Schrödinger equation depends on controlled neglect of off-diagonal geometry transitions, the odd perturbative derivative contribution, and second derivatives of the partial perturbation wavefunction. [arXiv:1503.03907v2](https://arxiv.org/html/1503.03907v2), §§5.1--5.3, similarly treats a well-defined/essentially selfadjoint perturbation Hamiltonian as a selection requirement and assumes a homogeneous unitary generator when needed. Its global constraint treatment is approximate. These papers determine the original coefficients and useful effective assumptions, not a unique full signed joint spectral realization.

* [arXiv:1805.04133v2](https://arxiv.org/html/1805.04133), §III and conclusion, and [arXiv:2011.04550v2](https://arxiv.org/html/2011.04550), §§5--6: fermionic Fock uniqueness and ultraviolet improved variable choices, with finite backreaction and dense Fock Hamiltonian statements for the BO/expectation-value fermionic dynamics. The full joint coupling is not solved by those CAR-mode estimates, nor do they provide the bosonic scalar mass inverse domain.

* [arXiv:2612.10143v1](https://arxiv.org/html/2612.10143v1), Appendix A (33)--(39), is the latest review checked (7 Dec 2026). Its effective perturbation reduction specifies negligible backreaction, a kinetic-dominated bounce for the displayed Planck-era equations and neglect of the second scalar-time derivative; it points to the alternate diagonalization and known ordering differences. It contains no new proof of the required unbounded joint signed spectral realization.

Thus the most direct inherited alternate quantization interface is 1903.05695/2102.00124, implemented here on its regular fixed-background domain. This is compatible with the ongoing distinct original operator study: its finite and full renormalized weak-form constructions address the original 1503 ordering rather than silently replacing it by a time-dependent classical canonical diagonalization. No already proved full unbounded mixed massive MS selfadjoint/zero-shell theorem was identified in these specific primary sources.

Verification: the focused Lean leaf checks the exact published transformed pair coefficient and its Riccati cancellation, the exact phase numerator giving the positive frequency, the conserved Wronskian derivative algebra, and the exact denominator-cleared scalar mass match to the 2021 review. Direct Lean 4.37.1 check passed; only the usual foundational axioms were reported. The regular-tube ODE, uniform asymptotic bounds and Fock Hilbert graph are analytic.
