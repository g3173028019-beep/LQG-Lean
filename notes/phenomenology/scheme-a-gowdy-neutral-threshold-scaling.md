[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: genuine neutral zero threshold scaling and precise ordinary-clock divergence criterion

The true zero-eigenparameter set is now proved Lebesgue null for the full original nonzero transverse family, including neutral eigenspaces. Its complement is open dense and full measure, with true ordinary local rigging and arbitrary simultaneous UV/window limits on compact subsets. This suffices for a dense ordinary regular-clock test class and the whole regular physical coarea Hilbert construction by exhausting that full-measure set and the negative clock bands. A stronger assertion, namely finite ordinary unweighted zero readout for arbitrary smooth probes *crossing* any exceptional parameter, still needs analysis. Here identify a precise original-operator obstruction: a genuine neutral kernel has an actual second-order compressed spectral scaling limit, governed by the full-source threshold resolvent with precisely its zero kernel shifted for the proof. If its real negative part or its dissipative width contributes to negative constraint energy, the actual ordinary clock readout diverges logarithmically near that parameter. This statement is conditional on a genuine zero kernel and the explicitly identified matrix, not a claim such a kernel exists or that its width has been numerically evaluated.

## 1. Remove exactly the finite original zero kernel for an auxiliary threshold resolvent

Fix a possible true exceptional \(s_0>0\) for the original complete signed source \(K_s=sT+H_A+s^2D_0\), and let \(P_0=E_{K_{s_0}}(\{0\})\), the entire genuine finite-multiplicity zero eigenspace projection. The prior actual eigenstate localization gives every vector in \(\operatorname{Ran}P_0\) all polynomial volume moments and all corresponding weighted \(H_0,H_{\rm int}\) graph moments. In particular each lies in the common actual separated domain \(D(T)\cap D(H_A)\cap D(D_0)\) and hence in \(D(K_s)\) for every \(s>0\). No common domain for arbitrary vectors at two different transverse parameters is assumed.

Choose a fixed real \(\Lambda\ne0\). For use only in this proof put
\[
 K_s^\#=K_s+\Lambda P_0,\qquad R_s^\#(z)=(K_s^\#-z)^{-1}.
\]
At \(s=s_0\), this shifts exactly the entire genuine zero eigenspace to \(\Lambda\), leaving its orthogonal complement and all other spectral parts unchanged. Thus \(K_{s_0}^\#\) has no zero eigenstate. This bounded finite-rank perturbation is not an alternative physical constraint.

The previous uniform adaptive limiting absorption proof applies to this auxiliary family in a small neighborhood of \(s_0,z=0\), with the **same** actual normalized volume/occupation conjugate \(\mathcal A_*\). Here are the explicit extra requirements. \(P_0\) and its first two commutators with \(\mathcal A_*\) are bounded finite rank: its finite spanning eigenstates have all volume moments, while repeated applications of the genuine finite-neighbor \(\mathcal A_*\) cost only powers of \(1+\log x\). The perturbed family has the actual same graph core and uniform \(x^{-1/3}H_0\) graph estimate (bounded perturbation). The original compact band Mourre calculation has a single added row term \(-\Lambda x^{-1}P_0\) in \(M+aY=R_b\) and the added bounded compact commutator \(i\Lambda[P_0,\mathcal A_*]\) in the first commutator. In the adaptive weight argument \(w x^{-1}P_0\) is genuinely compact because \(w\le1+\log x\); the same true compact-row graph estimates hold otherwise. Thus the exact uniform compact-remainder Mourre estimate carries over; its norm continuity after fixed smooth base cutoffs is the same as before. More explicitly the fixed-volume row formula for \(E_n\chi(K_s^\#)\) has only the additional finite-rank term \(-\Lambda E_nP_0\chi(K_s^\#)\); norm continuity follows from its finite-rank factor and strong-adjoint-strong common-core resolvent convergence. All earlier graph rows and tail bounds then apply. Added finite-rank commutators are themselves norm-continuous after such cutoffs. At \(s_0\) the zero projection is now absent, so shrink the compact interval at zero and eliminate the compact remainder by exactly the earlier strict-Mourre argument. This gives a uniform strict Mourre estimate for \(K_s^\#\) near \(s_0\).

Consequently the previously proved explicit uniform LAP differential estimate yields
\[
 W R_s^\#(z)W,\qquad W=\langle\mathcal A_*\rangle^{-1},
\]
bounded uniformly and norm Hölder to the boundary in a fixed small real energy interval about zero. For \(s\to s_0\) these sandwiched boundary values converge strongly, by fixed-nonreal-energy common-core resolvent convergence followed by the uniform boundary modulus. In particular their pairing between any fixed finite-dimensional collection of vectors in \(D(\mathcal A_*)\) is jointly continuous at \(s=s_0,z=0+i0\). This is an actual regular resolvent for the full complementary interaction: no assertion is made that the original unshifted \(K_{s_0}\) has a finite boundary resolvent at its eigenvalue.

## 2. Exact finite block of the original signed resolvent, without assuming analytic eigenbranches

Put \(\delta=s-s_0\) and write
\[
 L_1=K'_{s_0}P_0=(T+2s_0D_0)P_0,\qquad
 L_2=D_0P_0,\qquad U_s=(K_s-K_{s_0})P_0=\delta L_1+\delta^2 L_2 .
\]
These are actual bounded finite-rank Hilbert maps by the true eigenstate domains. Their images have all volume moments, by the same domain result and the actual source coefficients \(O(x),O(x^{2/3}),O(x^{-2/3})\); hence every image vector is in \(D(\mathcal A_*)\). On the finite \(P_0\mathscr H\) write \(A_0=P_0 L_1\) and \(B_0=P_0 L_2\); both are selfadjoint matrices there, since the separated operators act selfadjointly on this finite set of common-domain vectors. The true pencil slope form from the earlier nullity theorem satisfies \(A_0=-s_0 P_0Q_{s_0}P_0\): indeed \(K_{s_0}P_0=0\) gives \(TP_0=-H_A P_0/s_0-s_0D_0P_0\). In particular the entire neutral eigenspace case is \(A_0=0\). More generally retain its slope-zero subspace \(N_0=\ker A_0\) within \(P_0\mathscr H\).

There is an exact resolvent identity using only the finite set of vectors just described. Since \(K_s^\#P_0=\Lambda P_0+U_s\), selfadjointness gives the corresponding left row \(P_0K_s^\#=\Lambda P_0+U_s^*\) on the actual domain. For \(z\) in the upper half-plane,
\[
\begin{split}
 F_s(z)&=P_0R_s^\#(z)P_0\big|_{P_0\mathscr H}\\
 &=\frac{I_{P_0}}{\Lambda-z}
  -\frac{\delta A_0+\delta^2 B_s(z)}{(\Lambda-z)^2},\\
 B_s(z)&=B_0-(L_1+\delta L_2)^*R_s^\#(z)(L_1+\delta L_2).
\end{split}
\]
Derive it by multiplying \(R_s^\# P_0=(P_0-R_s^\#U_s)/(\Lambda-z)\) on the left by \(P_0\), and substituting \(P_0R_s^\#=(P_0-U_s^*R_s^\#)/(\Lambda-z)\) into that term. This requires no application of a second unbounded source operator to an eigenvector. The auxiliary uniform LAP in §1 and actual \(D(\mathcal A_*)\) images of \(L_1,L_2\) give the finite-matrix limit
\[
 B_s(z)\longrightarrow B=
 B_0-L_1^*R_{s_0}^\#(0+i0)L_1
\]
as \(s\to s_0,z\to0\) from the closed upper side. This limit is an actual full-source matrix pairing, defined by the weighted boundary value; it has \(\Im B\le0\). The value of \(\Lambda\) in the kernel shift affects the auxiliary resolvent but, on \(N_0\), \(P_0L_1 N_0=A_0 N_0=0\), so this compressed second-order matrix depends only on the true original complementary resolvent. In particular it is independent of the chosen nonzero auxiliary shift.

The exact resolvent of the unmodified \(K_s\) is recovered by the finite Schur identity:
\[
 P_0(K_s-z)^{-1}P_0=(F_s(z)^{-1}-\Lambda I_{P_0})^{-1}.
\]
Near \((s_0,z=0)\), \(F_s(z)\) is invertible because it tends uniformly to \(\Lambda^{-1}I_{P_0}\); thus the algebra is valid. It is an exact finite matrix of the **actual infinite** resolvent, not a finite Hamiltonian approximation.

## 3. True slope-zero second-order spectral law

For each fixed \(\zeta\) in the upper half-plane set \(z=\delta^2\zeta\). Expansion of the finite inverse, with the exact formulas above and uniform finite-matrix convergence, gives
\[
 F_s(z)^{-1}-\Lambda
 =\delta A_0+
 \delta^2[B-\zeta I_{P_0}+\Lambda^{-1}A_0^2]+o(\delta^2).
\]
If \(A_0=0\), divide by \(\delta^2\): the limit \(B-\zeta I\) is invertible, its imaginary part bounded above by \(-\Im\zeta I\). In the general case split the finite matrix into its kernel \(N_0\) and its orthogonal complement inside \(P_0\mathscr H\). On the latter \(A_0\) is invertible, its block inverse is \(O(|\delta|^{-1})\); the off-diagonal blocks are \(O(\delta^2)\) since \(A_0\) is zero on the kernel and \(A_0^2\) has no such off-diagonal blocks. Hence their Schur contribution to the \(N_0\) block is \(O(|\delta|^3)\). On \(N_0\), \(A_0^2=0\). Write \(\Pi_N\) for the orthogonal projection onto \(N_0\) and \(B_N=\Pi_N B\Pi_N\) restricted there. In either case we obtain the actual norm limit
\[
 \boxed{\quad
 \delta^2 \Pi_N(K_{s_0+\delta}-\delta^2\zeta)^{-1}\Pi_N
 \ \longrightarrow\ (B_N-\zeta I_N)^{-1} .
 \quad}                                                       \tag{1}
\]
The limit holds as either sign \(\delta\to0\), with \(s_0+\delta>0\). This is an explicit Fermi-level second-order law for the true complete interacting spectral measure, not an assumed embedded eigenvalue branch or a perturbation series for its eigenenergy.

Indeed let \(\mu_\delta(\Delta)=\Pi_N E_{K_{s_0+\delta}}(\delta^2\Delta)\Pi_N\). This is a genuine finite positive matrix spectral measure of total mass \(I_N\) on the real line. Its Stieltjes transform is exactly the left side of (1). The right side is the Stieltjes transform of a positive matrix measure of total mass \(I_N\): \(B_N\) is a bounded dissipative matrix, its upper-half-plane resolvent has positive imaginary part, and its \(iR\) asymptotic gives the full unit mass. The standard scalar Herglotz representation applied to each diagonal pairing gives the measure, with cross entries by polarization; alternatively decompose its selfadjoint reducing real-eigenvalue subspace and use the usual positive Lorentzian density on its finite damped block. Equation (1) therefore proves weak convergence of the actual rescaled spectral measures. To see no mass escapes, apply the imaginary Stieltjes pairing at \(iR\) times \(R\), which tests \(R^2/(t^2+R^2)\); the limiting integral tends to the total mass one as \(R\to\infty\). This gives tightness of every scalar normalized diagonal rescaled probability measure; the transform determines the weak limit and polarization gives all matrix entries.

## 4. When the original ordinary physical clock actually diverges

Write the exact threshold matrix \(B_N=B_{\rm re}-i\Gamma\), with \(\Gamma\ge0\). There are two immediately identifiable types of true second-order **negative-energy** mass:
* if \(\Gamma\ne0\), for every real \(u\) outside the finite real eigenvalues the matrix density of its limiting measure is
\[
 \pi^{-1}(B_N-uI)^{-*}\Gamma(B_N-uI)^{-1}.
\]
It is positive and nonzero there. This follows from the inverse imaginary-part identity and the finite-matrix norm boundary off the real poles. In particular some fixed vector \(\phi\in N_0\) has positive limiting measure on some open negative interval \((-b,-a)\) with \(0<a<b<\infty\).
* if \(\Gamma=0\) and the actual selfadjoint \(B_N\) has a negative eigenvalue, its limiting measure has a nonzero negative atomic component, again giving a vector \(\phi\) and such a finite interval with positive mass.

For such a vector, normalize \(\|\phi\|=1\). By weak convergence and the open interval lower bound, for all sufficiently small nonzero real \(\delta\),
\[
 \big\langle\phi,E_{K_{s_0+\delta}}
           ((-b\delta^2,-a\delta^2))\phi\big\rangle\ge c_\phi>0.
\]
This is real negative constraint-energy mass on a scale \(\delta^2\), from the **actual** original interacting operator at nearby transverse parameters, even though its zero-eigenparameter set has global measure zero.

Choose an ordinary smooth compact transverse profile equal to one in an open neighborhood of \(s_0\), and a smooth compact clock profile equal to one near \(D=0\); their tensor with this fixed genuine Hilbert vector is an original ordinary unweighted test. The two exact sign-branch coarea factors at physical zero use \(\lambda<0,\ D_\sigma=\sigma\sqrt{-2\gamma^2\lambda}\), and Jacobian \(\gamma^2/|D_\sigma|\). For the above true negative spectral interval these clock roots are in the region where the profile is one, when \(|\delta|\) is sufficiently small. Its contribution to the ordinary positive physical readout for a fixed \(s=s_0+\delta\) is therefore bounded below by
\[
 \int_{-b\delta^2}^{-a\delta^2}
 \frac{\gamma^2 }{\sqrt{-2\gamma^2\lambda}}\,
       d\langle\phi,E_\lambda(K_s)\phi\rangle
 \ \ge \frac{c}{|\delta|}.
\]
Moreover the same divergence can be witnessed by one fixed normalized vector \(f\) in the genuine finite-volume, finite-occupation source core, not just by the generally nonfinite \(\phi\). Choose \(f\) sufficiently close in Hilbert norm to \(\phi\) by core density. For every genuine spectral projection \(E\) the difference of their normalized diagonal expectations is at most \(2\|f-\phi\|\). The preceding mass lower bound is independent of \(\delta\), so the same fixed finite-core \(f\) retains at least \(c_\phi/2\) on all sufficiently small negative rescaled intervals. Use this \(f\) with the same smooth scalar profiles and repeat the lower bound. Thus the conditional divergence applies even to ordinary smooth tensor probes with actual finite-core Hilbert values.

The transverse measure is ordinary Lebesgue (the original \(1/2\) is harmless); integrating over either sufficiently small side of \(s_0\) diverges logarithmically. This is also a divergence of the ordinary *Abel zero readout* of that test for the true full source: integrate the positive Poisson kernel first in the original unweighted \(D\), whose pointwise approximate-identity limit at each fixed negative \(\lambda\) in the indicated interval is the honest nonzero-root coarea weight. Fatou in the true spectral measure and the transverse integral then shows the liminf is infinite. No unsupported pointwise boundary density of the original eigenvalue resolvent is used.

Consequently
\[
 \boxed{\quad
 N_0\ne0,\quad
 [\,\Gamma\ne0\ \text{or}\ (\Gamma=0,\ \min\sigma(B_N)<0)\,]
 \ \Longrightarrow\
 \text{an ordinary smooth threshold-crossing test diverges.}
 \quad}
\]
The finite threshold matrix is a precise necessary interface for any claim that *all* ordinary smooth crossing tests are finite at such a genuine neutral exceptional parameter: it would require no second-order negative measure, in particular \(\Gamma=0\) and \(B_N\ge0\). These conditions are not asserted sufficient at smaller scales, and they are not inferred from the previously proved \(K'_s\phi\ne0\) by itself, since a nonzero vector can have vanishing complementary spectral density at the particular energy zero. The original flux-normalized construction and the ordinary compact-good-set physical test class remain fully regular irrespective of this conditional obstruction.

## 5. A second necessary condition for accumulation of true exceptional parameters

The same finite Schur identity at the boundary \(z=0+i0\) shows that a true exceptional \(s_0\) is isolated if \(A_0\) is invertible, and also if \(N_0\ne0\) but \(B_N\) is invertible. Indeed \(I-\Lambda F_s(0+i0)\) is then invertible for all sufficiently small \(\delta\ne0\), by the exact \(\delta A_0+\delta^2 B_s\) expansion and the same finite Schur elimination of the nonneutral block. This rules out an original zero eigenstate there: the auxiliary resolvent is uniformly weighted-LAP regular, and its exact finite-rank resolvent formula with invertible boundary denominator gives bounded weighted limiting absorption for the original resolvent at that fixed nearby \(s\). Any original zero atom would make this weighted imaginary part diverge on some fixed Hilbert probe (since \(W\) has dense range). Hence any accumulation of genuine exceptional parameters requires both a nonzero slope-zero subspace and a nonzero kernel of its genuine second-order threshold matrix \(B_N\). On that kernel, positivity of \(\Gamma\) gives \(\Gamma u=0\) and thus \(B_{\rm re}u=0\) as well. This is a sharper necessary condition than neutrality alone, not a proof of global discreteness.

## Scope

This result does not assume the existence of a neutral zero eigenstate, and it does not compute the actual threshold matrix for a hypothetical one. It rigorously reduces the local obstruction to a finite matrix of the true interacting complementary threshold resolvent and proves its physical consequence if there is negative second-order spectral mass. The global nullity result rules out any positive-measure flat zero eigensector, but by itself cannot suppress the \(1/|\delta|\) ordinary coarea singularity shown here. No arbitrary analytic continuation of embedded eigenbranches, constant-background approximation, truncated Fock Hamiltonian, or replacement flat Fock norm is used.
