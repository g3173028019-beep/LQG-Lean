[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: uniform limiting absorption and complete local ordinary physical rigging outside the actual zero-eigenparameter set

The true full original \(K_s\) has a strict adaptive Mourre estimate modulo compact on every fixed compact spectral band, with \(C^2\) resolvent regularity; see [the adaptive proof](scheme-a-gowdy-adaptive-mourre-spectrum.md). Its absolutely continuous part is complete relative to the actual decoupled occupation channels, also in the physical square-root clock. To go further on the ordinary unweighted group averaging, one needs a bound uniform jointly in the true transverse \(s\), removed Fock-tail cutoff, and zero frequency. This note proves it on **every compact subset of the genuine good parameter set**
\[
 \mathcal G=\{s>0:\ker K_s=0\}.
\]
There is no small-\(s\) or large conserved charge restriction here. The complement consists solely of actual zero eigenparameters, is closed locally by the previous eigenstate compactness theorem, and can include unresolved neutral zero branches. We do not assume it null. The operator on every side is the original all-mode operator or its original interaction-tail-only cutoff retaining all free spectators.

## 1. Joint norm continuity of the actual compact Mourre errors

Fix \(s_*>0\), and let \(K_\alpha\) denote either the true \(K_s\) or the genuinely truncated \(K_{s,M}\), whose parameter approaches the full \(K_{s_*}\) when \(s\to s_*,M\to\infty\). All source coefficient and graph estimates in the adaptive proof are uniform on compact positive transverse intervals, also for those true UV cutoffs. Take as conjugate the fixed \(\mathcal A_*=\mathcal A_{s_*}/s_*\), which is independent of the varying \(s\): all genuine hopping \(a_n(s)\), and thus \(b_n(s)\) and \(\mathcal A_s\), are proportional to \(s\); \(w_n(H_0)\) is independent of \(s,M\). Rescaling the adaptive commutator by \(1/s\) preserves its estimates uniformly on a compact positive interval.

For any compact smooth spectral multiplier \(\chi\), the actual finite-row Hilbert maps
\[
 E_n\chi(K_\alpha),\quad H_0E_n\chi(K_\alpha),\quad
 H_{{\rm int},\alpha}E_n\chi(K_\alpha)
\]
are compact and converge in norm as \(\alpha\to(s_*,\infty)\). To prove the first, the compact \(H_0\) resolvent and the original uniform graph estimate give a fixed bare finite-rank \(Q_L=1_{[0,L]}(H_0)\) with \(\|(1-Q_L)E_n\chi(K_\alpha)\|\le C_n/L\). The finite-rank maps \(Q_L E_n\chi(K_\alpha)\) converge in norm because their adjoints converge strongly by the common-core strong resolvent theorem, and their domain after adjunction is fixed finite dimensional. This proves norm convergence, with the stated uniform tail; the same proof gives compactness for the limit.

For the two graph maps use the actual onsite row and positive shifted inverse:
\[
 (F_{\alpha,n}+d)E_n\chi(K_\alpha)=
 E_n[(K_\alpha+d-c_\alpha)\chi(K_\alpha)]
 -a_{\alpha,n}E_{n+1}\chi(K_\alpha)
 -a_{\alpha,n-1}E_{n-1}\chi(K_\alpha).
\]
The right side is genuinely compact and norm continuous by the previous argument (including the compact energy multiplier at the first term). Here \(F_{\alpha,n}=A_nH_0+B_{\alpha,n}H_{{\rm int},\alpha}\); the exact onsite graph estimates supply uniform \(H_0(F_{\alpha,n}+d)^{-1},H_{{\rm int},\alpha}(F_{\alpha,n}+d)^{-1}\) bounds. These graph inverse maps converge strongly. Indeed the resolvent identity, multiplied on the left by \(H_0\), applies since each onsite operator has the same \(D(H_0)\); the difference of onsite operators tends strongly to zero on each fixed vector in this graph, by the true interaction tail graph convergence and continuous source coefficients. Uniform graph inverse bounds therefore give the first graph convergence. The second follows by the same argument and the uniform interaction graph bounds. Multiplying these strongly convergent uniformly bounded graph inverse maps by the norm-convergent compact right side proves the asserted **norm** convergence of the graph row maps. The same proof works with \(s\to s_*\) without cutoff removal.

Use these facts on the exact adaptive Mourre proof with one fixed base cutoff \(\chi\) supported in a compact energy band and equal to one in a neighborhood of zero. In that proof every compact error after a true band restriction is explicitly a finite-shift decaying coefficient times a row of \(H_0,H_{\rm int}\) or the identity, or the row \(w R_b\), or a product of such a compact factor with the band-bounded factors \(M,Y,J_v\) and their adjoints. After replacing the band by \(\chi(K_\alpha)\), the remainders are compact and norm continuous: for the decaying coefficients use the uniform weighted Fock tail first, then the preceding finite-row norm convergence. When there are \(w_n(E)\) factors to either side of \(H_{\rm int}\), \(w_n\) is bounded at fixed site and commutes \(H_0\). Thus the same graph proof applies even to \(H_{{\rm int},\alpha}w_n E_n\chi(K_\alpha)\), not an assumed interaction/weight commutation. The original coefficient decay, including at most powers of \(\log x\), makes the tail uniformly small. For \(wR_b\chi(K_\alpha)\), use its already exhibited true row \(x^{-1}(K_\alpha-c_\alpha)\) term with \(w\le1+\log x\); its tail vanishes uniformly, and its finite rows are norm-continuous compact energy multipliers. The other \(R_b\) terms are of the same decaying graph class.

The original bounded factors \(Y\chi,J_v\chi\) and adjoints converge strongly. For \(M\chi\) use the exact identity \(M\chi=-aY\chi+R_b\chi\), whose remainder just proved norm-continuous. Its adjoint \(\chi M\) converges strongly first on the common dense finite-support finite-occupation space, since \(M\) is an actual parameter-independent multiplication (or continuous on this core if a common normalization is used), then on the entire Hilbert space by its uniform bound. A compact norm-convergent factor times a bounded strong-and-adjoint-strong convergent factor, in either order, converges in norm. This elementary fact follows by finite-rank approximation. It therefore applies to all products and adjoints in the explicit adaptive error. In particular the proof, with its uniform choice of small bad-\(t\) cutoff \(\delta\), gives
\[
 \chi(K_\alpha) C_\alpha \chi(K_\alpha)
  \ge c\,\chi(K_\alpha)^2+L_\alpha,\qquad
 C_\alpha=i[K_\alpha,\mathcal A_*],\quad c>0,
\]
where \(L_\alpha\) is a genuine compact selfadjoint operator and \(L_\alpha\to L_{s_*}\) in norm. This step depends essentially on the actual finitely resolved Fock graph row, not just strong resolvent convergence of an unrestricted compact projection.

If \(s_*\in\mathcal G\), its genuine spectral projection at zero is zero. Choose real smooth cutoffs \(\theta_\rho\) equal to one on \([-\rho,\rho]\), supported in \([-2\rho,2\rho]\) inside the region where \(\chi=1\), with \(0\le\theta_\rho\le1\). Then \(\theta_\rho(K_{s_*})\to0\) strongly as \(\rho\downarrow0\); compactness gives \(\|\theta_\rho(K_{s_*})L_{s_*}\theta_\rho(K_{s_*})\|\to0\). Fix one sufficiently small \(\rho>0\) so that this is below \(c/4\). At this **fixed** \(\rho\), \(\theta_\rho(K_\alpha)\) converges strong-and-adjoint-strong and \(L_\alpha\) norm, so their compressed product converges in norm. Thus for all nearby \(s\) and sufficiently large \(M\) (including the full family),
\[
 1_{[-\rho,\rho]}(K_\alpha) C_\alpha
 1_{[-\rho,\rho]}(K_\alpha)
 \ge (c/2)\,1_{[-\rho,\rho]}(K_\alpha).
\]
This is a genuine strict Mourre estimate without compact errors, uniform in both parameters. On any compact \(J\subset\mathcal G\) choose finitely many such neighborhoods and the minimum positive radius, constants, and sufficiently large common cutoff \(M_0\). One may use a single \(\mathcal A_*\) throughout by the exact scaling above. The graph and first two commutator estimates already proved are likewise uniform there.

## 2. Explicit uniform weighted limiting absorption principle (and boundary modulus)

For clarity, the uniformity needed here does not require norm-resolvent continuity of the unbounded transverse family. We give the short differential estimate using just the uniform graph commutator and strict estimate of §1. Use \(K=K_\alpha,A=\mathcal A_*,C=i[K,A]\) in this section. Choose a real smooth cutoff \(\theta\) inside the strict interval equal to one on a smaller energy neighborhood \(I\) of zero, with a positive margin between \(I\) and the support of \(1-\theta\). Put \(D=\theta(K)C\theta(K)\), so \(D\) is bounded positive and \(D\ge c'\theta(K)^2\) uniformly. Moreover \([D,A]\) is bounded uniformly. Indeed the prior adaptive result supplies the two genuine graph commutators \(C\) and its next commutator; the compact smooth functional calculus gives \([\theta(K),A]:\mathscr H\to D(K)\) uniformly by the almost-analytic \(R C R\) estimate, including with \(K\) on the left (as proved in the complete scattering note). The ordinary product commutator then has all three terms bounded by those graph maps; the norm estimates and extension follow by the same graph-flow argument. No claim that \(C\) is a bounded operator on the entire unrestricted Hilbert space is made.

For \(\Re z\in I\), \(0<\Im z\le1\), and \(0<e\le1\), define
\[
 G_e(z)=(K-z-i eD)^{-1},\qquad W=\langle A\rangle^{-1},
 \qquad F_e(z)=W G_e(z)W .
\]
The inverse exists: bounded positive \(D\) makes \(K-i eD\) dissipative, and for positive \(\Im z\) the imaginary-part estimate gives a lower bound on the operator and on its adjoint, hence closed and dense range. For \(u=G_e f\), imaginary part gives
\[
 e\|D^{1/2}u\|^2\le|\langle u,f\rangle|.
\]
On the support of \(1-\theta\) the genuine ordinary resolvent of \(K\) is uniformly bounded into its graph domain. Applying it to \((K-z)u=f+i eDu\) supplies
\[
 \|(1-\theta(K))u\|_{D(K)}
   \le C(\|f\|+\sqrt e\,|\langle u,f\rangle|^{1/2}),\qquad
 \|\theta(K)u\|\le C e^{-1/2}|\langle u,f\rangle|^{1/2}.
\]
Combining yields \(\|G_e\|\le C/e\) uniformly (solve the scalar quadratic in \(\|u\|^{1/2}\)). For \(f=Wv\), the same estimates use \(|\langle u,f\rangle|\le\|F_e\|\|v\|^2\), and the adjoint inverse satisfies them too with reversed signs. In particular
\[
 \|G_e W\|_{D(K)}+\|G_e^* W\|_{D(K)}
  \le C(1+e^{-1/2}\|F_e\|^{1/2}),
\]
where the total graph bound also uses \((K-z)G_e W=W+i eD G_eW\); while
\[
 \|(1-\theta)G_e W\|_{D(K)}+\|(1-\theta)G_e^*W\|_{D(K)}
 \le C(1+e^{1/2}\|F_e\|^{1/2}).
\]
Everything on the left uses true graphs at the particular parameter.

Differentiate \(F_e\) in \(e\), obtaining \(iW G_e D G_e W\). In this expression replace \(D\) by \(C\), with error \(C-D=(1-\theta)C+\theta C(1-\theta)\). Each error is bounded in norm by the product of one full graph estimate and one exterior graph estimate above (on the appropriate side, using the adjoint). For the \(C\) term use the exact graph commutator identity
\[
 iG_e C G_e=[G_e,A]-i eG_e[D,A]G_e .
\]
It holds as a bounded operator identity: \(G_e\in C^1(A)\) follows by conjugating the original closed graph resolvent and the bounded \(C^1(A)\) perturbation, using graph invariance and inversion, or directly the resolvent identity differentiated on the proven invariant graph. Since \(AW\) is bounded, the weighted first commutator term is bounded by the sums of the two ordinary one-sided norms of \(G_e W\), and the second by \(e\|G_e W\|\|G_e^*W\|\|[D,A]\|\). Consequently
\[
 \left\|\frac{dF_e}{de}\right\|
 \le C(1+e^{-1/2}\|F_e\|^{1/2}+\|F_e\|).
\]
At \(e=1\) the earlier \(\|G_e\|\le C/e\) gives a uniform finite bound. Using \(\sqrt q\le1+q\) and the integrability of \(e^{-1/2}\), the backward integral Gronwall inequality gives \(\sup_{0<e\le1}\|F_e\|\le C'\) uniformly in \(s\in J,M\ge M_0,z\) in this strip. Return to the derivative estimate: \(\|dF_e/de\|\le C''e^{-1/2}\). Hence
\[
 \|F_e(z)-F_0(z)\|\le C\sqrt e,\qquad
 F_0(z)=W(K-z)^{-1}W .
\]
For the identification at fixed positive \(\Im z\) one can use ordinary bounded perturbation resolvent norm convergence as \(e\downarrow0\); the estimate itself is uniform even towards the real axis.

For two such \(z,z'\) in the same upper strip, the regularized exact resolvent identity and the one-sided estimates now give
\[
 \|F_e(z)-F_e(z')\|\le C|z-z'|/e .
\]
Choose \(e=|z-z'|^{2/3}\) for small differences, combine with the two \(C\sqrt e\) errors, and get the uniform modulus \(C |z-z'|^{1/3}\). Thus the true weighted resolvent has a norm boundary value on the smaller real interval, with a common Hölder modulus for all actual parameters and UV cutoffs under consideration. The lower limit follows by adjunction. This proves the precise required uniform LAP from the earlier actual adaptive estimate, with no uncontrolled parameter dependence of abstract Mourre constants.

## 3. Fixed-volume ordinary full-Fock spectral densities, including UV removal

At each true physical volume \(n\),
\[
 \|\langle A\rangle E_n^*\|\le C(1+\log(n+1))
\]
by the actual finite-neighbor coefficients, uniformly on the full Fock space. Consequently the weighted LAP gives an actual operator norm bound and a norm-continuous boundary for
\[
 E_n r_\eta(K_\alpha-\lambda) E_n^*,\qquad
 r_\eta(t)=\frac{\eta}{\pi(t^2+\eta^2)},\quad\lambda\in I .
\]
The bound is \(C(1+\log(n+1))^2\), with a common boundary modulus for fixed \(n\). Its limit equals the ordinary positive absolutely continuous density on \(I\) of the local operator-valued spectral measure: apply the Poisson approximate identity against scalar smooth tests and use the uniform bounds and norm limits. There is no point or singular measure there because the strict Mourre estimate holds, or directly by the bounded continuous density. At fixed \(\eta>0\), the genuine common-core resolvent theorem gives strong convergence for the true \(s\)-variation and cutoff removal. Combining with the uniform \(\eta\downarrow0\) modulus gives strong continuity through joint \((s,\lambda,M\to\infty)\) at the real boundary.

We need more than this operator norm density to include **all** Fock occupations. Let \(0\le\chi_1\le1\) be one compact smooth energy filter equal to one on a slightly larger real interval than the final \(\lambda\) range. For the fixed-volume positive readouts put
\[
 R_n=E_n\chi_1(K_\alpha)^{1/2} r_\eta(K_\alpha-\lambda)^{1/2}.
\]
The actual recursive row expansion of [the local trace theorem](scheme-a-gowdy-local-trace-rigging.md) now works **pointwise** rather than just after the small-transverse average. In fact the last displayed local bound gives the uniform bare-low-rank Hilbert–Schmidt estimate
\[
 \|Q_T R_j\|_2 \le C(1+\log(j+1))
     \exp(C'\sqrt{T+1})
\]
for all original sites \(j\), where \(Q_T=1_{[0,T]}(H_0)\) and its actual partition-rank bound is as proved there. This follows because the sum of the finite \(Q_T\) diagonal readouts is bounded by the local norm times its rank; inserting \(0\le \chi_1\le1\) only decreases the positive operator. Here \(Q_T\) is a proof projector, not a Fock cutoff in the source.

The exact onsite inverse expansion with depth-\(k\) thresholds \(T_k=C_0(n+k+1)^2\) has all-high coefficient norm product bounded by
\[
 \frac{C^k}{(n+1)\cdots(n+k)}.
\]
A path stopping with a low rank factor at depth \(k\) therefore has Hilbert–Schmidt norm bounded by a constant times that product times \( (n+k+1)(1+\log(n+k+2))\exp(C'(n+k+1))\). The at-most-\(3^{k+1}\) path count is harmless compared with the factorial. Thus the sum is absolutely convergent in Hilbert–Schmidt norm, uniformly in \(\alpha,\eta,\lambda\). To justify it without assuming the initial \(R_n\) is Hilbert–Schmidt, first multiply the output by any fixed finite \(Q_L\). At fixed \(\eta>0\) the all-high error tends to zero with the factorial, giving the uniform low-path bound. Take \(L\to\infty\) by monotone convergence. This proves
\[
 \|R_n\|_2\le C_n,\qquad \|H_0 R_n\|_2\le C_n'
\]
uniformly: the second follows from the genuine onsite graph row times the already bounded neighboring \(R_j\)'s and the shifted inverse graph bound, as in the local trace proof. Consequently the uniform actual bare Fock trace tail is
\[
 \operatorname{Tr}[(1-Q_L)R_nR_n^*(1-Q_L)]
 \le (C'_n/L)^2 .
\]
All statements apply to the whole balanced Fock space and every large cutoff retaining free spectators.

This tail bound upgrades the fixed-\(\eta\) and real-boundary results to the actual local trace density. Indeed on any fixed finite \(Q_L\) the entries converge by the previously proved strong boundary convergence. Inserting \(\chi_1(K_\alpha)\) into the readout changes its boundary from the already controlled unfiltered Poisson boundary by a term of operator norm \(O(\eta)\), because \(1-\chi_1\) is supported a positive constraint-energy distance away. The trace of the **filtered** readout converges by the finite-\(Q_L\) comparison and the uniform \(L^{-2}\) tail. It follows that the actual filtered local trace spectral measure has an ordinary continuous density on \(I\), with convergence uniform on compact \(s,\lambda\) ranges along arbitrary simultaneous \(\eta\downarrow0,\ M\to\infty\). Explicitly, for any sequence \(s_j\to s_*\in J,\lambda_j\to\lambda\) in that interior,
\[
 \operatorname{Tr}[E_n\chi_1(K_{s_j,M_j})r_{\eta_j}(K_{s_j,M_j}-\lambda_j)E_n^*]
 \longrightarrow \rho_{n,s_*}(\lambda),\qquad
 M_j\to\infty,\ \eta_j\downarrow0 .
\]
The modulus of the unfiltered local operator density guarantees the finite trace comparison at fixed \(L\) is uniform in \(\eta,\lambda\), and the finite-rank tail is independent of these. Continuity in \(s,\lambda\) and compactness therefore yield the stated uniform comparison. No unfiltered infinite-Fock trace at arbitrary distant energies is claimed.

## 4. Actual ordinary zero readout for all compact good transverse sets

Use exactly the source's ordinary transverse/clock Lebesgue measure \(\tfrac12\,dS\,dD\), with \(s=|S|\) in a compact subset \(J\subset\mathcal G\) and any compact clock range. For a local trace detector choose a compact smooth energy filter \(\chi\) equal to one on the needed compact negative constraint-energy ranges with a margin, including zero. The above small-energy density theorem applies with this \(\chi\) as well: if necessary insert a second compact smooth filter equal to one near zero; the difference on the compact support is off the small energy interval and its contribution to each local Poisson trace is \(O(\eta)\) times the known uniform compact-band local trace mass. Thus for \(|D|\le2\delta\) and total energy \(E\) in a small fixed neighborhood of zero, the genuine ordinary Abel or sharp-window trace of \(K_{s,M}+D^2/(2\gamma^2)\) is uniformly bounded with total small-clock contribution \(C\delta\), independently of cutoff and narrowing-window parameter. This now follows pointwise in \(s\), not by assuming the earlier positive-pencil small-\(s\) average at large \(s\).

Away from \(|D|\le\delta\), apply the original exact change of variables \(y=D^2/(2\gamma^2)\) separately on the two sign branches, with Jacobian \(\gamma^2/|D|\). The resulting density readout at total energy \(E\) is the trace at true volume of the bounded continuous energy multiplier
\[
 \chi(\lambda)\sum_{\sigma=\pm}
  \frac{\gamma^2\,\eta_{\rm det}(S,D_\sigma)
            \rho_\delta(D_\sigma)}{|D_\sigma|}
 ,\qquad D_\sigma=\sigma\sqrt{2\gamma^2(E-\lambda)}
\]
when \(E-\lambda>0\), and zero otherwise; \(\rho_\delta\) vanishes near zero. The compact-energy local trace tail theorem applies at every compact nonzero transverse set, and the genuine cutoff strong resolvent convergence gives its pointwise and locally uniform integrated density limit at each fixed \(\delta\). The known compact-support detector and cutoff from zero give a common modulus in total \(E\). Then send \(\delta\downarrow0\) using the just established uniform \(C\delta\) small-clock remainder. This yields a continuous true local ordinary physical density near zero and arbitrary simultaneous UV/window limits; multiplication by the original lapse factor \(2\pi\) gives its physical group-averaged local trace. Exactly the same argument with finite local tensor approximations applies to arbitrary continuous compact \(S,D\) sections supported on a fixed finite set of true volume fibres and arbitrary entangled Fock coefficients, as in the earlier local trace proof. No artificial flux factor is inserted, and no small-\(s\) or high-charge restriction remains on such a compact \(J\).

The open exceptional set issue is deliberately precise: \(\mathcal G\) is the complement of the actual closed zero-eigenparameter set, not defined by a formal sign condition or a truncation. The small-\(s\) theorem separately treated its finite exceptional values in an integrated manner; for arbitrary \(s\) possible neutral zero eigenbranches have not been excluded or proved sufficiently thin for the raw ordinary clock measure. This proof gives full ordinary local rigging on every compact set avoiding those genuine zero parameters, and does not assume their Lebesgue measure is zero. It also does not replace the matrix initial-data norm by the independent reality-condition flat Fock norm. All infinite-dimensional estimates and the uniform differential LAP argument here are analytic, using the companion's verified exact current algebra and previously established actual graph/trace bounds.
