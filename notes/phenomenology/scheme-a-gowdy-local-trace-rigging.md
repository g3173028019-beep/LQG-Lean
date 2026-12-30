[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-A Gowdy: actual local trace ideal smoothing and Fock-summed ordinary zero-frequency rigging

Use the same true full-mode original nonzero transverse \(s=|S|\) scheme-A constraint of [arXiv:1005.5654](https://arxiv.org/html/1005.5654), Eq. (29) and §IV–V, as the previous [ordinary unweighted spectral average](scheme-a-gowdy-ordinary-spectral-average.md). There the positive definite transverse pencil provided an average of each fixed finite tensor probe only in \(0<s<s_*\); local volume restrictions on regular bands were previously known to be compact. Here prove a quantitative **local Schatten-class estimate of every positive order** uniformly on arbitrary compact nonzero \(s\) intervals, and exploit it together with the actual small-\(s\) positive pencil to obtain a finite **trace over the entire balanced Fock space at a fixed physical volume** of the ordinary zero-density readout. This trace has a continuous density after the ordinary transverse and clock integration, strictly nonzero for appropriate probes, with the true original UV cutoff/window limits simultaneous at arbitrary rates. The result is for local volume detectors and selected transverse intervals, not a trace of the identity on the complete physical Hilbert space or a fixed-fibre density assertion above the small-\(s\) range.

## 1. Exact original block row and uniform onsite inverse control

The Hilbert fibre of the unique original selfadjoint \(K_s\) is \(\ell^2(\mathbb N_0;\mathcal F_{\rm bal})\). Write \(E_j\) for extraction of the actual volume site \(j\), \(j=0,1,\ldots\), and
\[
 (K_s f)_j=a_j(s) f_{j+1}+a_{j-1}(s)f_{j-1}
          +(F_{s,j}+c_s)f_j,\quad
 F_{s,j}=A_j H_0+B_{s,j}H_{\rm int},\quad a_{-1}=0.
\]
The original coefficients satisfy \(a_j\le C(j+1)\), \(A_j\asymp(j+1)^{2/3}>0\), \(B_{s,j}=O((j+1)^{-2/3})\ge0\), and the ordinary \(H_0=\sum_{m>0}m(N_m^++N_m^-)\). On every fixed compact \(s\)-interval \(J\subset(0,\infty)\) all constants are uniform. The following estimates hold also for each of the genuine source cutoff operators \(K_{s,M}\), which retain all free Fock spectator modes and omit only the actual high \(H_{\rm int}\) tail.

For one \(d\) uniform over these parameters and sites the exact onsite selfadjoint operator satisfies \(F_{s,j}+d\ge1\), and
\[
 \|(F_{s,j}+d)^{-1}\|\le1,\qquad
 \|H_0(F_{s,j}+d)^{-1}\|+\|H_{\rm int}(F_{s,j}+d)^{-1}\|\le C_J.       \tag{1}
\]
For completeness, the original squeeze gives onsite frequencies \(\Omega_m=A_j\sqrt{m^2+2B_{s,j}/A_j}\ge A_j m\) and vacuum shift \(\sum_m(\Omega_m-A_jm-B_{s,j}/m)\), bounded below by \(-C B_{s,j}^2/A_j\sum m^{-3}\). This follows by rationalizing the square root, and hence a uniform shift \(d\) exists. Each true onsite graph is \(D(H_0)\) by the original stable oscillator squeeze theorem of [the canonical Gowdy note](../canonical-gowdy-hybrid-constraint.md). Large volumes have \(C B_{s,j}\le A_j/2\), so the actual relative \(H_0\) bound on \(H_{\rm int}\) proves (1) by absorption there. At the finitely many smaller sites, the exact squeeze graph equivalence is uniform: \(B_{s,j}/A_j\) is bounded on \(J\), the squeeze parameter is \(\frac14\log(1+2B_{s,j}/(A_jm^2))\), and the creation/annihilation graph estimates of that proof have uniform coefficients \(O(m^{-1})\) after multiplying by the free energy weight. Omitting a high interaction tail simply sets its squeeze parameters to zero and retains its exact spectator frequencies; the constants do not enlarge. The asserted inverse bounds follow also for every true cutoff. No products of \(H_0\) and \(H_{\rm int}\) are used.

Let \(Q_T=1_{[0,T]}(H_0)\) in the genuine complete balanced Fock space. It is an actual finite-rank projection independent of all \(s,j,M\). The rank has the bound
\[
 {\rm rank}(Q_T)\le \exp(C\sqrt{T+1}).                            \tag{2}
\]
To see this use the larger unbalanced two-oscillator-per-positive-integer Fock space: its partition generating trace is \(\prod_{m\ge1}(1-e^{-tm})^{-2}\), and the logarithm is \(2\sum_{l\ge1}(l(e^{tl}-1))^{-1}\le2\zeta(2)/t\). Then the dimension below \(T\) is \(\le\exp(tT+2\zeta(2)/t)\); take \(t=(T+1)^{-1/2}\). The balanced restriction cannot increase it.

For any \(T>0\) the **ordered** high part of the actual onsite inverse has bound
\[
 \|(F_{s,j}+d)^{-1}(1-Q_T)\|
 =\|(1-Q_T)(F_{s,j}+d)^{-1}\|\le C_J/T                     \tag{3}
\]
by (1). This is why a fixed bare Fock low projector can be retained in the expansion even though the onsite operators do not commute.

## 2. Original local Schatten smoothing on every compact nonzero transverse interval

Fix a compact real energy interval \(I\) and let \(P=1_I(K_s)\), or the genuine analogue for any cutoff. Write \(R_j=E_j P\). The actual bounded graph row identity is
\[
 R_j=(F_{s,j}+d)^{-1}
       [R_j D_s-a_j R_{j+1}-a_{j-1}R_{j-1}],\qquad
 D_s=(K_s+d-c_s)P .
\]
Here \(D_s\) is bounded uniformly on the parameter/energy intervals, and all the indicated maps are the actual full Hilbert operators: a spectral band is contained in \(D(K_s)\), so the local onsite row is justified by the established domain theorem.

Split each inverse as \((F_{s,j}+d)^{-1}Q_T+(F_{s,j}+d)^{-1}(1-Q_T)\). Iterate the true row \(m\) times from one fixed physical volume \(n\), stopping each path as soon as it takes the low-rank part. On every path the site can change by at most one, or stay and contribute a right \(D_s\). Thus there are at most \(3^k\) paths at depth \(k\). A term that stops at depth \(k<m\) has rank \(\le{\rm rank}(Q_T)\), independent of every surrounding noncommuting factor and of the right bounded source energy multipliers. The total finite-rank approximation at depth \(m\) has rank at most \(3^{m+1}\exp(C\sqrt{T+1})\). The all-high remainder's norm is bounded by
\[
 \left(\frac{C(n+m+1)}{T}\right)^m,
\]
using (3), the actual bound on hopping and the right \(D_s\), and including the three-way path count in \(C\). Terms at the first physical volume have no negative neighbor, only improving the bound.

Take \(m\ge n+1\), \(T=m^2\) (or a fixed large multiple). The finite approximation rank is \(\le\exp(C_1 m)\), error \(\le(C_2/m)^m\), uniformly in all true cutoffs and \(s\in J\). Therefore the singular values of the actual local volume detector obey
\[
 s_\ell(E_n P)\le C\exp[-c\log\ell\ \log\log\ell]
\]
for sufficiently large \(\ell\) (fixed \(n\)); choose \(m\) a sufficiently small fixed multiple of \(\log\ell\) so the above rank is \(<\ell\), then apply the rank approximation characterization of singular values. In particular \(E_nP\in\mathcal S_p\) for every \(p>0\), with uniform Schatten sums for each such \(p\). No finite occupation or volume restriction has been made on \(P\) or on the true Hamiltonian. The finite-rank expansion is a proof of smoothing of a fixed-volume readout from the original entire band.

The actual onsite graph row also gives \(H_0 E_n P\) and \(H_{\rm int} E_n P\) in all these Schatten classes: multiply its right side by the bounded graph maps in (1), and use the corresponding Schatten result for the three neighboring \(E_jP\). In particular replacing \(P\) by any spectral multiplier \(\chi(K_s)^{1/2}\) with \(0\le\chi\le1,\ {\rm supp}\chi\subset I\) retains all these estimates by bounded right multiplication. Denote \(R=E_n\chi(K_s)^{1/2}\). The fixed bare Fock trace tail bound is
\[
 {\rm Tr}\big[(1-Q_L)E_n\chi(K_s)E_n^*(1-Q_L)\big]
 =\|(1-Q_L)R\|_2^2
 \le\|(1-Q_L)R\|\,\|R\|_1\le C_{J,I,n}/L .                      \tag{4}
\]
Here the last step uses the true \(H_0 R\) graph bound, and the trace inequality is the sum of each squared singular value bounded by the largest singular value times itself. This explicitly controls the infinite original Fock tail at a fixed physical volume, uniformly also under each genuine cutoff. In particular bounded continuous energy-multiplier readouts with the \(\chi\) filter have ordinary local traces continuous under the joint strong-resolvent cutoff and compact \(s\)-variation: first retain the fixed finite \(Q_L\), where strong convergence gives trace convergence, then use (4) for the discarded diagonal tail. No trace-norm upgrade of strong convergence is assumed without this tail estimate.

## 3. Ordinary small-transverse spectral average of the entire local Fock trace

Restrict now to a compact interval \(J\subset(0,s_*)\), where the previous exact true transverse-pencil argument proved, with one \(y_0>0\),
\[
 \int_J\langle f,r_\epsilon(K_s+y)f\rangle ds\le C_J\|f\|^2
 \quad(y\ge-y_0,\ \epsilon>0),
 \qquad r_\epsilon(t)=\epsilon/[\pi(t^2+\epsilon^2)].             \tag{5}
\]
This holds unchanged for every actual original UV cutoff. It is a bound for each fixed ordinary Hilbert vector, not an assumed trace bound. We now show that
\[
 \boxed{\quad
 \int_J {\rm Tr}_{\mathcal F_{\rm bal}}
   [E_n\chi(K_s)r_\epsilon(K_s+y)E_n^*]ds\le C_{J,I,n}
 \quad}                                                        \tag{6}
\]
uniformly for the same \(y,\epsilon\) and all those cutoffs.

Use the preceding original row expansion with \(R_j(s)=E_j\chi(K_s)^{1/2}r_\epsilon(K_s+y)^{1/2}\) and the same bounded right \(D_s\) (choose the band projection containing the support of \(\chi\)). It is essential to split by the fixed bare \(Q_T\) as in §2, not by an eigenbasis of \(F_{s,j}\) depending on \(s\). For any volume \(j\), fixed threshold \(T\) and fixed original occupancy basis vectors \(\nu\) below \(T\), (5) gives
\[
 \int_J\|Q_T R_j(s)\|_2^2 ds
 = \sum_{\nu:H_0\nu\le T}\int_J
    \|\chi(K_s)^{1/2}r_\epsilon(K_s+y)^{1/2}E_j^*\nu\|^2 ds
 \le C_J {\rm rank}(Q_T).
\]
The notation for the basis means its ordinary energy eigenvalue. Each \(E_j^*\nu\) is a fixed normalized actual source vector, and \(0\le\chi\le1\); thus the estimate follows from (5) without any \(s\)-dependent test-vector averaging theorem.

In the iterative row expansion starting at \(n\), use a threshold depending only on the depth \(k\), \(T_k=(n+k+1)^2\) times a fixed positive constant. The successive high factors and corresponding branching coefficients have norm product at most
\[
 \frac{C^k}{(n+1)(n+2)\cdots(n+k)}.
\]
A term that stops with a low-rank factor at depth \(k\) contains, on the next actual neighboring fibre, \(Q_{T_k}R_j(s)\). Its \(L^2(J,ds;\mathcal S_2)\) norm is therefore bounded by
\[
 C(n+k+1)\,\frac{C^k}{(n+1)\cdots(n+k)}
 \exp[C'(n+k+1)] .
\]
All operators to its left and right are bounded uniformly in \(s\) by the already counted product of actual hopping, inverse and \(D_s\) norms; the low factor's inverse itself has norm \(\le1\). The exponential is the square root of the rank estimate (2) at \(T_k\). There are at most \(3^{k+1}\) such paths. Their sum over \(k\) converges absolutely in this Hilbert–Schmidt \(L^2\) norm, since the denominator grows at least as a factorial and the remaining growth is only exponential for fixed \(n\).

To justify passing this expansion to infinite depth without first assuming the target is Hilbert–Schmidt, multiply its output by any fixed actual finite \(Q_L\). The all-high remainder after \(k\) steps has \(L^2\) Hilbert–Schmidt norm at most
\[
 \sqrt{|J|\,{\rm rank}(Q_L)}\,
 C_\epsilon\frac{C^k}{(n+1)\cdots(n+k)} ,
\]
where \(C_\epsilon\) is the original fixed-\(\epsilon\) operator bound of the final \(R_j\), and the path count is included in \(C\). Thus it tends to zero at each fixed \(\epsilon,L\). The summed low bound is independent of both. Passing first \(k\to\infty\), then \(L\to\infty\) by monotone convergence of the squared Hilbert–Schmidt norm, proves (6). Importantly the Hilbert–Schmidt estimate extends over *all* Fock occupations, not just a number projector in the Hamiltonian. No diagonalization of the full coupled constraint or nonexisting \(H_0 H_{\rm int}\) products enter.

Equivalently the finite positive measure
\[
 \nu_{n,\chi,J}(\Delta)=
 \int_J{\rm Tr}_{\mathcal F_{\rm bal}}
     [E_n\chi(K_s)1_\Delta(K_s)E_n^*]\,ds
\]
has a bounded ordinary density on \((-\infty,y_0)\). Finiteness uses the earlier uniform local trace estimate; the density follows from (6) by the same genuine Poisson approximate identity against compact smooth energy tests as in the previous proof. This supplies a true Fock-summed local spectral average, including all spectral types in this actual signed fibre, not a selected vacuum channel. It holds uniformly for the true cutoff family too.

## 4. Continuous ordinary zero density of the Fock-summed local physical readout

Use the actual unweighted Lebesgue transverse/clock measure \((1/2)dS\,dD\), \(s=|S|\), on one of the selected sign intervals. Fix a compactly supported nonnegative smooth scalar detector weight \(\eta(S,D)\) supported within \(J\) in \(s\) and a finite clock range in \(D\). Define the true energy measure of a fixed physical-volume \(n\), tracing over its entire balanced Fock fibre, by
\[
 \sigma_{n,\chi,\eta}(\Delta)=\tfrac12\int_J dS\int dD\,\eta(S,D)\,
  {\rm Tr}\Big[E_n\chi(K_s)1_\Delta(K_s+D^2/(2\gamma^2))E_n^*\Big].
\]
It is finite by the uniform local trace bound of §2. The analogous measures for every actual \(K_{s,M}\) have uniformly bounded total mass.

In the energy neighborhood \(|E|<y_0/2\), apply (6) with \(y=D^2/(2\gamma^2)-E\). The part \(|D|\le2\delta\) of the genuine ordinary Abel readout has uniform bound \(C\delta\) at energy \(E\), independent of \(\epsilon\), all UV cutoffs and sign branch; the detector scalar weight is bounded. Exactly as in the previous ordinary-density proof, integrating the Poisson readout against compact energy tests shows this small-clock measure itself has a bounded density \(\le C\delta\) there.

Away from this region choose a smooth \(0\le\rho_\delta(D)\le1\) vanishing for \(|D|\le\delta\) and equal to one for \(|D|\ge2\delta\), monotonically increasing as \(\delta\downarrow0\). For this part the honest change of variables \(y=D^2/(2\gamma^2)\) gives \(dD/dy=\gamma^2/|D|\) on each actual sign branch. Thus its density \(p_{n,\delta}(E)\) is exactly the ordinary coarea trace of the bounded continuous spectral multiplier
\[
 g_{\delta,E,S}(\lambda)=
 \begin{cases}
 \displaystyle\sum_{\sigma=\pm}
 \frac{\gamma^2\,\eta(S,D_\sigma)\rho_\delta(D_\sigma)}
      {|D_\sigma|}, & E-\lambda>0,\quad D_\sigma=\sigma\sqrt{2\gamma^2(E-\lambda)},\\
 0,& E-\lambda\le0,
 \end{cases}
\]
times \(\chi(K_s)\), integrated in \(S\) with its \(1/2\) coefficient. The scalar multiplier is uniformly bounded and uniformly continuous in \(E\) (at fixed \(\delta\)), because of the cutoff from zero and compact clock support. The genuine local spectral measure has uniformly bounded trace mass, so the density is continuous. The same applies to each cutoff \(p_{M,n,\delta}(E)\) with a common modulus of continuity in \(E\).

For fixed \(\delta,E\), actual strong resolvent convergence \(K_{s,M}\to K_s\) gives pointwise convergence of the finite-\(Q_L\) local trace readout with the continuous compact \(\chi g_{\delta,E,S}\) multiplier. We can pass to its entire trace by the uniform (4) tail (for this nonnegative scalar multiplier, the tail is bounded directly by its sup norm times that of the filtered positive \(\chi\) trace). Uniform boundedness then permits dominated \(S\) integration. The common modulus of continuity gives locally uniform convergence in \(E\) for fixed \(\delta\). Finally the uniform \(C\delta\) small-clock bound, together with the monotone cutoff decomposition and continuity of the away-threshold densities, gives their locally uniform limits \(p_n,p_{M,n}\), the actual continuous densities of the complete trace measures near zero. Taking \(\delta\downarrow0\) after the fixed-\(\delta\) comparison yields \(p_{M,n}\to p_n\) locally uniformly. The uniform total trace masses control the off-neighborhood Abel errors \(O(\epsilon)\); consequently
\[
 \text{ordinary sharp or Abel zero-window trace of }\sigma_{M_j,n,\chi,\eta}
 \ \longrightarrow\ p_n(0)
\]
for every simultaneous \(M_j\to\infty,\ \epsilon_j\downarrow0\). In particular no imposed flux weighting and no ordering of the two regulators is needed. With the ordinary lapse group-averaging normalization, the physical local zero readout is \(2\pi p_n(0)\). The auxiliary compact-energy filter \(\chi\) can be chosen equal to one on the compact negative range \(-D^2/(2\gamma^2)\) of the detector support with a margin: then on a neighborhood of the sharp zero window it removes no actual spectral contributions. For the entire unfiltered *trace* of an Abel kernel at all remote energies we do not claim finiteness; the detector's compact-energy filter is part of that trace construction.

The trace pairing is strictly nonzero for suitable detectors, at the true first volume \(n=0\). That whole Fock fibre is cyclic in the reducing-subspace sense for \(K_s\): it contains all local vectors; acting by the genuine tridiagonal \(K_s\) on finite-occupation vectors at a known site, then removing the already known site and left-neighbor components, generates the next site with the actual nonzero scalar link. The onsite terms act into the real full Fock space, which is already contained on each known site. Induction and density of finite occupancies give the entire Hilbert space. The previous original full-wave-channel theorem supplies nonzero negative spectral subspaces on every nontrivial open negative interval, for every such \(s\). By cyclicity the first-volume spectral trace of each one is positive (otherwise its spectral projection annihilates the whole cyclic fibre and hence the entire Hilbert space). Choose \(\chi\) positive there and \(\eta\) positive for the corresponding transverse compact and negative-energy clock branches away from zero. The exact coarea trace is then positive. This is a finite, positive trace readout of all inhomogeneous occupations at a fixed original geometry in the selected ordinary physical pairing, not the dimension of the entire noncompact physical state space.

The same trace average extends the earlier ordinary non-trace rigging beyond its finite tensor test profiles: any continuous compact \(S,D\) section whose Hilbert values are supported in a fixed finite set of true volume fibres, with arbitrary entangled full-Fock coefficients, is uniformly approximable by sections taking values in finite-dimensional Fock subspaces. On the small-clock region, the expectation bound is uniform in the finite-dimensional approximation because its pointwise norm squared times the positive local trace controls its diagonal expectation; for several volume sites use the sum of their local traces (or Cauchy–Schwarz). Away from zero the exact coarea continuity for the finite tensor approximation and the total local trace bound imply uniform density convergence. Off an auxiliary compact \(\chi\) energy window the individual Hilbert expectation has the usual \(O(\epsilon)\|\!F\!\|^2\) tail; no unfiltered infinite trace is needed there. Thus for these continuous local sections the ordinary finite positive zero pairing of the true coupled source exists and arbitrary simultaneous UV/window limits persist. Scalar profiles need no artificial \(|D|^{1/2}\) weight.

The local Schatten/rank results of §2 apply to every compact nonzero transverse interval, but the ordinary averaged spectral trace and zero pairing here still require the previously proved positive-pencil small-\(s\) range. Fixed-\(s\) absolutely continuous density, complete scattering and large-\(s\) ordinary threshold control are not inferred. The Lean companion verifies the exact reciprocal-depth factor, factorial denominator and singular-value trace-tail inequality; the genuine noncommuting onsite and trace/spectral arguments are analytic.
