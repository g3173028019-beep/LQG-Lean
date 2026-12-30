[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original normalized gauge-invariant massive MS constraint: full all-mode renormalized distributional realization with genuine background test rows and cutoff graph recovery

The actual unbounded combined normalized MS mass \(a\) of arXiv:1503.03907v2 has now been supplied with a genuinely dense real symmetric weak-output domain on the original volume--scalar Hilbert space, and real selfadjoint extensions. The distinct normalized homogeneous generator \(G_{\rm norm}\) has actual Hilbert action on the same constructed dense domain \(\mathscr D_{\rm joint}\). The exact conditional squeezing of the all-mode perturbation part is therefore available for a chosen true mass extension. The remaining issue is the unbounded, noncommuting homogeneous term. Here construct the full coupled normalized **renormalized distributional operator**, on a dense physical domain and with actual all-cutoff graph recovery and the genuine joint background test rows. No invariance of \(D(G_{\rm norm})\) under mass spectral squeezing, no action of \(a^2\) on the background comparison tests, and no replacement of the background by finite matrices is required for this weak realization. It is not yet a densely defined symmetric Hilbert sum or a physical zero-spectrum theorem.

## 1. Actual selected background realization and exact perturbative cutoff

Let \(\mathscr H_b\) be the full original volume--scalar background Hilbert space after the established normalized weak form reduction. Fix one of the real selfadjoint extensions \(A\) of the actual normalized combined gauge-invariant mass weak operator \(a_0\) on \(\mathscr D_{\rm joint}\), as furnished by the genuine global damped/transport construction. Thus \(A\zeta=a_0\zeta\) on this dense original joint weak domain. In particular that equation is a Hilbert row of the verified original ordered forms, not a formal choice of a finite-background spectral matrix. Let \(B_0=G_{\rm norm}|_{\mathscr D_{\rm joint}}\) denote the actual real symmetric homogeneous Hilbert row on the same background domain, and let \(\mathscr F\) be the complete original perturbative Fock space, retaining all free spectators. These two background operators need not commute. All the following statements are for the chosen \(A\); they do not identify or assert uniqueness of the mass extension.

The exact normal-ordered gauge-invariant source, with the specified logarithmic renormalization and no background projection, has perturbative part at finite interaction cutoff \(R\)
\[
 T_R=1\otimes H_0+
       A\otimes F_R+
       c_R A^2\otimes1,\quad
 F_R=\sum_{\omega_k\le R}\omega_k^{-1}
             (b_k^{\dagger2}+b_k^2+2N_k),\quad
 c_R=\sum_{\omega_k\le R}\omega_k^{-3}.
\]
Here \(b_k\) denotes the Fock annihilator (not the background mass \(a_0\)); the coefficients and counterterm are exactly those obtained by the actual normalized gauge-invariant one-matrix oscillator calculation. The \(\omega_k\)'s are the original real three-torus modes with their multiplicities and zero mode excluded. The direct integral of the exact scalar-fibre finite-mode Hamiltonians in the spectral representation of \(A\) supplies the selfadjoint realization of \(T_R\), including all the ordinary free high spectators. This is the prescribed counterterm choice, not a claim that it was unique or already specified in the original paper.

Under the same spectral decomposition of \(A\), for each real mass value \(\alpha\) the high frequency is exactly \(\Omega_k(\alpha)=\sqrt{\omega_k^2+4\alpha}\). Beyond a fibre stability threshold it is positive and the conditional squeeze parameter is \(r_k(\alpha)=\tfrac14\log(1+4\alpha/\omega_k^2)\). After that squeeze the exact high vacuum-energy shift with counterterm is
\[
 e_k(\alpha)+\alpha^2/\omega_k^3
 =\tfrac12(\Omega_k(\alpha)-\omega_k-2\alpha/\omega_k)
      +\alpha^2/\omega_k^3=O_\alpha(\omega_k^{-5}).
\]
There are finitely many remaining low stable, unstable or zero-frequency oscillators, all taken on their actual signed selfadjoint Schrödinger realizations. The previous genuine perturbation-only spectral proof thus defines the direct-integral full selfadjoint \(T\), with \(T_R\to T\) in strong resolvent. We now need more than that resolvent claim: a dense coupled test pairing and explicit cutoff graph recovery.

## 2. Exact graph recovery with the original unbounded background

On any compact spectral interval \(|\alpha|\le M\), choose a single high threshold \(W\) with \(\omega_k^2>8M\) for all high \(\omega_k>W\). Moving the earlier fibre stability boundary to this fixed \(W\) changes only finitely many ordinary squeezes and gives the same original perturbative operator. In this interval let \(U_R\) conditionally squeeze precisely the modes \(W<\omega_k\le R\), and \(U\) all modes \(\omega_k>W\). There is no truncation of \(A\) inside the chosen spectral interval; it is its spectral restriction. The true estimate
\[
 \sup_{|\alpha|\le M}\sum_{\omega_k>L}|r_k(\alpha)|^2
       \le C_M\sum_{\omega_k>L}\omega_k^{-4}\longrightarrow0
\]
and the exact squeezed-vacuum overlaps give strong \(U_R\to U\) and adjoint convergence on this interval, uniformly on each fixed Fock finite-occupation test. Extend to arbitrary Fock vectors by unitarity. These unitaries commute with the spectral projectors of \(A\).

In the squeezed frame, consider \(\eta\)'s which are finite sums of compact-spectral background sections times a finite-low-mode Schwartz vector and a high finite-occupation vector. All low modes \(\omega_k\le W\) are the actual oscillator coordinates, not a stable approximation for the inverted ones. This is a graph core for the signed *dressed* perturbative operator on that spectral interval: on each fixed \(\alpha\) the low-mode signed selfadjoint quadratic sum has the tensor Schwartz core (including the dilation realization of an inverted oscillator), and the high diagonal number sum has the finite-occupation core. The algebraic tensor product is a graph core for their strongly commuting signed spectral sum, by first truncating each joint spectral coordinate, then approximating the separate graph factors. This argument does not infer finiteness of the individual positive high energy for every vector of the complete signed-sum domain. One can choose a countable algebraic Schwartz/Hermite rational span core common to all \(\alpha\) in this interval; the low quadratic differential coefficients are polynomial continuous in \(\alpha\), and the high number and constant coefficients on a fixed finite-occupation vector are continuous there with uniform tail bounds. To see the direct-integral core rigorously, test orthogonality to the ranges of the dressed operator \(\pm i\) on these tensor-core vectors with arbitrary bounded-spectral background sections. In a separable spectral representation this gives, for almost every \(\alpha\), orthogonality in each background multiplicity space to the corresponding countable fibre core ranges. Each such range is dense by fibre selfadjointness, so the orthogonal vector is zero. The symmetric restriction is therefore essentially selfadjoint and its core is a genuine graph core. Monotone exhaustion by compact mass spectral intervals extends this graph-core statement to the full direct integral.

For each fixed such \(\eta\), the *actual* finite-cutoff dressed operator has the same low quadratic terms (once \(R\ge W\)), the exact high frequencies for \(W<\omega_k\le R\), the original free \(\omega_k N_k\) for its higher spectators, and the finite renormalized vacuum shift. Its action on \(\eta\) converges in Hilbert norm to the full dressed action: the occupation part is eventually identical on the fixed finite set, the low matrices are unchanged, and the high scalar shifts converge uniformly on \(|\alpha|\le M\) by the \(\omega^{-5}\) estimate. Combining with the strong squeeze convergence yields
\[
 \Psi_R=U_R\eta\longrightarrow\Psi=U\eta,\qquad
 T_R\Psi_R\longrightarrow T\Psi
       \quad\text{in }\mathscr H_b\otimes\mathscr F.
\]
Each \(\Psi_R\) has mass spectral support in \([-M,M]\), lies in \(D(A^2\otimes1)\), and at finite \(R\) has the ordinary \(H_0\) and finite \(F_R\) Hilbert rows: only finitely many high oscillators are squeezed, and the bounded mass interval gives bounded finite-mode squeeze factors on this ordinary Schwartz/occupation core. This validates the displayed \(T_R\) action on these recovering vectors with all free spectators, before the limit. No assertion is made that the homogeneous \(G_{\rm norm}\) acts on them in Hilbert norm.

For general \(\Psi\in D(T)\), choose a sequence \(\Psi^{(j)}=U^{(j)}\eta_j\) on the above union core converging to it in the \(T\)-graph. Each \(j\) has its own finite compact mass interval and high threshold and its actual cutoff recovery for all sufficiently large \(R\). Choose increasing \(R_j\) so that its two recovery errors are at most \(1/j\) whenever \(R\ge R_j\), and on \(R_j\le R<R_{j+1}\) use that \(j\)'s actual recovering vector. This gives for **every** \(\Psi\in D(T)\) a sequence of genuine finite-cutoff physical vectors, for the full cutoff family \(R\to\infty\), satisfying the two displayed graph limits. Neither a uniform cutoff-dependent mass truncation imposed on the theory nor a predetermined relationship between the perturbative cutoff and the background spectrum is assumed. The auxiliary compact spectral intervals simply furnish a core of the chosen genuine perturbative operator.

## 3. Full coupled renormalized weak operator with genuine source tests

Let the actual coupled test space be
\[
 \mathscr T=\mathscr D_{\rm joint}\otimes_{\rm alg}\mathscr F_{\rm fin}
     \subset\mathscr H_b\otimes\mathscr F .
\]
It is dense by the previous unbounded background joint-domain theorem and actual finite-occupation Fock density. The real background joint rows \(B_0\zeta\) and \(A\zeta=a_0\zeta\) on this space are the already verified original normalized weak Hilbert outputs. In particular the homogeneous test row \(B_0\otimes1\) is actual, and the same test space permits the prescribed counterterm as a **quadratic form**, whether or not its background vectors lie in \(D(A^2)\).

For a finite-cutoff recovering vector from §2 and any \(\Phi\in\mathscr T\), the exact complete normalized cutoff source has the following weak action (inner product linear in the second variable):
\[
 \begin{split}
 C_R^{\rm dist}(\Phi,\Psi_R)
  ={}&\langle (B_0\otimes1)\Phi,\Psi_R\rangle
      +\langle(1\otimes H_0)\Phi,\Psi_R\rangle\\
    &+\langle(A\otimes F_R)\Phi,\Psi_R\rangle
       +c_R\langle(A\otimes1)\Phi,(A\otimes1)\Psi_R\rangle\\
  ={}&\langle (B_0\otimes1)\Phi,\Psi_R\rangle
      +\langle\Phi,T_R\Psi_R\rangle .
 \end{split}
\]
The equality uses the real source's actual separate weak test rows. In particular the counterterm is transferred only by the first powers of \(A\); it does not presume \(A^2\Phi\) exists. On the recovering side \(T_R\) has the exact Hilbert action proved above. This is the **distributional extension** of the original normalized cutoff rows on these checked joint tests, for the chosen mass extension. It agrees with the ordinary weak form whenever the recovering side also has the relevant original comparison domain and agrees with the actual Hilbert cutoff action whenever both sides lie in that domain. It does not assign the original literal inverse factors separately to arbitrary vectors of the chosen mass extension.

Taking the combined exact graph limits, define for every \(\Psi\in D(T)\)
\[
 \boxed{\quad C^{\rm dist}(\Phi,\Psi)
       =\langle (B_0\otimes1)\Phi,\Psi\rangle
                    +\langle\Phi,T\Psi\rangle,
          \qquad \Phi\in\mathscr T.\quad}
\]
This is a dense physical input domain, not only a projected background/Fock state space. Give \(\mathscr T\) its homogeneous test graph norm
\(\|\Phi\|_{\mathscr T}^2=\|\Phi\|^2+\|(B_0\otimes1)\Phi\|^2\)
and \(D(T)\) its genuine perturbative graph norm. The exact estimate
\[
 |C^{\rm dist}(\Phi,\Psi)|
   \le \|\Phi\|_{\mathscr T}\,(\|\Psi\|^2+\|T\Psi\|^2)^{1/2}
\]
follows by the two-term Cauchy inequality. Thus this coupled operator is a bounded linear map from the complete dense \(T\)-graph into the continuous anti-dual of the homogeneous test graph completion. The finite-cutoff pairings converge in that anti-dual norm, since their difference is bounded by the actual two errors \(\|\Psi_R-\Psi\|\), \(\|T_R\Psi_R-T\Psi\|\). The limit is independent of the recovering sequence whenever those two graph errors tend to zero. Importantly, the unbounded noncommuting homogeneous term is retained via its true Hilbert test action; it is neither a bounded perturbation assumed by fiat nor dropped from the cutoff limit.

The homogeneous test row may also be enlarged by the original finite-geometry smooth scalar tests, including supports through \(\phi=0\), since their true normalized homogeneous Hilbert action exists. On such additional tests use the second line's combined \(T_R\) Hilbert pairing; the separate mass/counterterm test factors need not exist there and are not claimed. The original checked joint tests above already suffice for the coupled graph construction and the next adjoint assertion.

## 4. Exact maximal Hilbert-row condition for weak outputs, and the remaining gap

Let \(S\) be the closure of the actual symmetric homogeneous test operator \(B_0\otimes1\) on \(\mathscr T\). It is dense and closable by symmetry, and \(\mathscr T\) is a core of this chosen minimal restriction by definition. For \(\Psi\in D(T)\), the full coupled distribution \(C^{\rm dist}(\cdot,\Psi)\) is represented by an ordinary Hilbert vector \(h\) if and only if
\[
 \Psi\in D(S^*),\qquad S^*\Psi+T\Psi=h.
\]
Necessity is the genuine adjoint criterion: the equality on the core gives
\(\langle S\Phi,\Psi\rangle=\langle\Phi,h-T\Psi\rangle\) for every \(\Phi\in\mathscr T\), and extends to \(D(S)\) by graph closure. Sufficiency is the adjoint identity. In particular a weak zero of the full UV renormalized constraint must have a true homogeneous Hilbert row in this maximal adjoint sense, with exactly \(S^*\Psi=-T\Psi\). This is not merely a formal distribution cancellation of two divergent terms. The same equivalence holds for the enlarged genuinely symmetric homogeneous test restriction if its additional finite source tests are imposed. The weak zero subspace is closed in the \(T\)-graph by the anti-dual continuity; the Hilbert-valued condition is also closed relative to convergence in the \(T\)-graph and Hilbert output. These statements do not assert existence of nonzero weak zero states.

The result gives a full, original unbounded-background, all-mode renormalized **weak** coupled operator, a common dense physically verified test space, and full-cutoff recovery in that test anti-dual. It supplies a precise route to the homogeneous Hilbert equation at weak solutions without assuming \(A^2\) on the weak tests or preservation of \(G_{\rm norm}\)'s graph after squeezing. It does not show that \(D(T)\cap D(S^*)\) is dense, that a selected homogeneous selfadjoint extension is compatible with the squeezed graph, that their Hilbert sum is symmetric/selfadjoint, or that this weak kernel yields a physical rigging-map density. The original unbounded lapse normalization also remains a distinct domain problem. An actual homogeneous Hilbert realization of the full renormalized operator is the next substantive task, not a consequence of this distributional construction.
