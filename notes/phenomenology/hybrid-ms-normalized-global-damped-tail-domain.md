[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original normalized massive MS mass coefficient: global decaying right-tail domain by actual physical derivative damping

The actual compact inverse-congruence \(f=Ku\) gives the original normalized gauge-invariant mass weak row
\[
 Lu=i\mathcal B u_t +\mathcal C(t)u,\quad
 \mathcal C(t)=\mathcal C_0+e^{2t}\mathcal C_2-c_4 e^{4t}I,
 \qquad Lu=K^*g
\]
for a genuine physical Hilbert output \(g\). Here all factors are exactly those of the established unbounded geometry reduction, with \(t=\log|\phi|\) on either scalar half-line. The genuine local IV proof produced dense joint-output solutions on finite large-scalar intervals but did not impose the right endpoint. This note solves that endpoint with actual **physical-output derivative damping** and proves a dense symmetric domain of global weak-output vectors supported on each sufficiently large scalar half-line, including the whole normalized mass comparison graph, not just compact scalar testing. All approximations are on the auxiliary actual infinite geometry and pass to the genuine weak equation. This by itself gives density on that half-line, not yet on the full scalar space. A separate exact translation/regularity construction extends it to all nonzero scalar intervals.

## 1. Sharpened interpolation between the true compact odd and inverse-geometry maps

Use the exact compact congruence notation \(K^*=Q^{1/2}Y^{-1}\), \(Y=V^2p\asymp V^{4/3}\), \(D=V^{1/3}\), \(L_2=D K\) bounded, \(C'=\overline{Q^{-1/2}D}\), \(d=D/Y\asymp n^{-1}\), \(\mathcal B=(d_o/(4d_e))(R L_2)^*(C'K)\). Here \(R=\overline{\Lambda_0Q^{-1/2}}\) is genuinely bounded and \(C'K\) is the actual bounded compact extension. We need specifically an estimate in the original physical norm \(\|K y\|\), not just auxiliary operator compactness.

Let \(\chi_N(n)\) be a smooth discrete volume cutoff, equal to one through \(N\), zero beyond \(2N\), with nearest difference \(O(N^{-1})\) and \(0\le\chi_N\le1\). On this finite support the true inverse-half Green identity gives
\[
 \|C'\chi_N\|^2
 \le \sum_{n\le2N} V_n^{2/3}\|Q^{-1/2}e_n\|^2
 =\sum_{n\le2N} V_n^{2/3} \frac{2h_n^{(0)}}{c n}
 \le C N^{2/3}(1+\log N),
\]
where \(h_n^{(0)}=\sum_{j=1}^n(2j-1)^{-1}\) is the actual zero harmonic sequence. This is the trace bound for the true finite-rank form columns, not a finite inverse approximation.

For the tail, the same actual compact factor identity gives
\[
 C'(1-\chi_N)K=(Q^{1/2} d(1-\chi_N) Q^{-1/2})^* .
\]
For clarity this holds first by the original finite-input \(T_1=K^{-1}\) range and testing on finite \(Q^{1/2}h\), and then extends by the bounded energy estimates below and the closed \(C'\) map. It is also the difference of the already defined \(C'K\) and \(C'\chi_N K\). For \(d_N=d(1-\chi_N)\), the exact source bounds give \(|d_N|\le C/N\), \(|\Delta d_N(n)|\le C n^{-2}\) on \(n\ge N-1\) and zero well below \(N\). The latter includes the smooth transition, because the factor \(d(n)=O(1/N)\) multiplies its \(O(1/N)\) cutoff difference. In the actual pure inverse-energy norm of §2 of the compact geometry note, the reduced coordinate obeys \(|\chi_n^{h}|^2\le C(1+\log n)\|Q^{1/2}h\|^2\). Use the exact product difference
\[
 \Delta(d_N\chi^h)_n=d_N(n+1)\Delta\chi_n^h
                       +(\Delta d_N)_n \chi_n^h .
\]
The first factor costs \(C/N^2\) after squaring in the edge norm, and the second costs
\(C\sum_{n\ge N-1} n^{-3}(1+\log n)\le C(1+\log N)/N^2\).
This is the true full geometry form estimate; the smooth cutoff avoids the poorer sharp-jump boundary term. Thus
\[
 \|C'(1-\chi_N)K\|\le C\sqrt{1+\log N}/N .
\]
Combining low and high pieces and using boundedness of \((RL_2)^*\), we obtain
\[
 \|\mathcal B y\|
 \le C\sqrt{1+\log N}
       (N^{1/3}\|K y\|+N^{-1}\|y\|).
\]
For \(\rho=\|K y\|/\|y\|\) small and nonzero choose \(N\) comparable to \(\rho^{-3/4}\), which balances the two terms. For \(\rho\) bounded below use the known boundedness of \(\mathcal B\). Injectivity of \(K\) excludes a nonzero vector with \(\rho=0\). Absorbing the logarithm by any slight power loss gives
\[
 \boxed{\quad
 \|\mathcal B y\|\le C_\theta\|K y\|^\theta\|y\|^{1-\theta},
       \qquad 0<\theta<3/4 .
 \quad}
\]
In what follows choose \(\theta=2/3\). This genuine interpolation, unlike a presumed \(\|\mathcal B y\|\le C\|Ky\|\), is compatible with the true odd inverse-domain obstruction.

## 2. Actual physical damping and the finite-IV estimates on the whole right half-line

Choose \(t_0\) sufficiently large that \(H(t)=-\mathcal C(t)>0\) there, and put \(\tau=e^{4t}/4\), \(\tau_0=e^{4t_0}/4\). On this entire region,
\[
 H(t)=4\tau\,G(\tau),\quad
 G(\tau)=c_4 I-(4\tau)^{-1/2}\mathcal C_2-(4\tau)^{-1}\mathcal C_0
       \ge c I.
\]
Increasing \(t_0\) if necessary, \(G\) is uniformly bounded positive, and its first three derivatives are integrable with
\(\|G'\|=O(\tau^{-3/2})\), \(\|G''\|=O(\tau^{-5/2})\), \(\|G'''\|=O(\tau^{-7/2})\).

Fix any constant \(\alpha>0\). Introduce a derivative term **only in the chosen physical source**, not a changed mass operator:
\[
 Q_d=i\mathcal B-\alpha W,\quad W=K^*K,\qquad
 Q_d u_\tau=G(\tau)u+h(\tau),\qquad u(\tau_0)=0 .
\]
For the eventual physical test take \(h=K^*\widetilde g\) with \(\widetilde g\) smooth compactly supported inside \((\tau_0,\infty)\); all estimates also hold for arbitrary ordinary auxiliary compact smooth \(h\). In the original log coordinate, the exact true undamped row then obeys
\[
 i\mathcal B u_t+\mathcal C(t)u
   = K^*\big[g_{\rm ext}(t)+\alpha Ku_t(t)\big],\qquad
 g_{\rm ext}=4\tau \widetilde g(\tau).
\]
Thus the damping is a physical output \(g_{\rm damp}=\alpha K u_t\), and the problem is to prove it is genuinely Hilbert, while retaining the original comparison factors and right boundary.

Use finite spectral projections of the genuine injective compact \(\mathcal B\) tending strongly to identity. Let \(K_N\) denote its restriction as a map from that subspace into the full Hilbert space (so \(K_N^*K_N=P_N W P_N\)). The compressed \(Q_{d,N}=i\mathcal B_N-\alpha W_N\) is invertible on each finite subspace: its real quadratic part is strictly negative since \(K\) is injective. Solve the actual projected initial equation over the whole future. No estimate dividing by its generally small eigenvalues will be used. These are proof projections, not a geometric truncation of the resulting source.

For a projected solution \(x\) of \(Q_{d,N}x'=G_N x+k\), use the genuine modified energy
\[
 \mathcal E[x,k]=\langle x,G_Nx\rangle+
                   2\Re\langle x,k\rangle+A\|k\|^2
 \asymp\|x\|^2+\|k\|^2
\]
with \(A\) fixed large and the actual uniform positive \(G_N\). Its derivative is exactly
\[
 \mathcal E'=\langle x,G_N'x\rangle+
       2\Re\langle x,k'\rangle+2A\Re\langle k,k'\rangle
       -2\alpha\|K x'\|^2 .
\]
This is the local IV derivative identity with an extra negative term from the real part of \(Q_{d,N}\); it uses selfadjointness of \(\mathcal B_N\) and the true \(\langle x',W_Nx'\rangle=\|Kx'\|^2\). For \(x=u_N,k=h_N\) this yields uniform \(\sup\|u_N\|\) by Gronwall, using the finite initial forcing interval and then integrable \(\|G'\|\) thereafter. For \(v_N=u_N'\) differentiate the actual finite ODE, giving the same equation with \(k_v=G'_N u_N+h_N'\) and \(k_v'=G_N''u_N+G_N'v_N+h_N''\). For \(w_N=v_N'\) the forcing is \(k_w=2G_N'v_N+G_N''u_N+h_N''\), whose derivative is \(2G_N'w_N+3G_N''v_N+G_N'''u_N+h_N'''\). Both new initial values vanish since \(h\) is zero near the initial point. Applying the modified-energy inequality successively yields
\[
 \sup_{\tau\ge\tau_0}
   (\|u_N\|+\|v_N\|+\|w_N\|)
 \le C_{\tau_0,\tau_b}\|h\|_{H^3}
\]
when the forcing is supported before some fixed \(\tau_b\). On the finite interval use ordinary estimates and Gronwall; on the future, each new forcing and its derivative is bounded by \(\|G'\|,\|G''\|,\|G'''\|\) times the previously bounded vectors and the current energy square root, with these coefficients integrable. This proves uniform global bounds directly on finite projections, without invoking a varying-domain evolution theorem. Smooth forcing or \(H^4\) compact forcing is more than sufficient for the derivatives. All estimates are homogeneous in the forcing norm.

Weak compactness on each bounded interval and diagonal extraction give a true infinite-geometry solution with these local derivative bounds and the initial zero trace; the projected equations converge tested against actual fixed smooth Hilbert vectors because \(Q_{d,N},G_N\) converge strongly on such vectors. Uniqueness on each bounded interval follows from the actual positive \(G\) energy for the difference, whose derivative is bounded above by \(C E\) minus the damping. Thus the construction gives a unique local \(H^1\) solution extending over all finite \(\tau\) intervals. No endpoint is artificially set to zero on the right.

## 3. Integrable right-tail energy and the physical output

On the future \(\tau\ge\tau_b\) the forcing vanishes. First normalize \(\|h\|_{H^3}=1\), since linearity gives all bounds homogeneous afterwards. For the projected solution write
\[
 E_N=\langle u_N,G_N u_N\rangle,\qquad
 E_N'=\langle u_N,G_N'u_N\rangle-2\alpha\|K v_N\|^2 .
\]
The actual equation \(G_Nu_N=Q_{d,N}v_N=P_N(i\mathcal B-\alpha W)v_N\) and the proved interpolation with \(\theta=2/3\) give
\[
 \|u_N\|\le C(\|\mathcal B v_N\|+\alpha\|Wv_N\|)
        \le C\|K v_N\|^{2/3}.
\]
Here the uniform \(v_N\) bound was just proved, \(\|Wv_N\|\le\|K^*\|\|K v_N\|\), and the latter norm is itself uniformly bounded. Therefore
\[
 E_N'\le a(\tau)E_N-c E_N^{3/2},\qquad
 a(\tau)=O(\tau^{-3/2})\in L^1 .
\]
The usual integrating factor and separation of this scalar differential inequality give \(E_N(\tau)\le C\tau^{-2}\) on the entire tail, uniformly in the projections. In particular the actual auxiliary norm squared is integrable in \(\tau\), despite the small odd eigenvalues.

Multiply the exact energy derivative by \(\tau\) and integrate from \(\tau_b\) to \(R\):
\[
 2\alpha\int_{\tau_b}^R\tau\|K v_N\|^2d\tau
 =\int_{\tau_b}^R \tau\langle u_N,G_N'u_N\rangle d\tau
   -[\tau E_N]_{\tau_b}^R+\int_{\tau_b}^R E_N\,d\tau .
\]
Since \(\tau\|G'\|\) is bounded and \(E_N\le C\tau^{-2}\), the right side has a uniform bound independent of \(R,N\). The same integrability on the initial finite interval is provided by its uniform derivative bound. Thus
\[
 \int_{\tau_0}^\infty \tau\|K u_\tau\|^2\,d\tau<\infty
\]
in the true limit by weak lower semicontinuity on bounded intervals and monotone exhaustion. The decay estimate for \(u\) also passes by its local weak \(H^1\) traces. Returning to \(t\), the desired **actual physical damping source** is Hilbert:
\[
 \int_{t_0}^\infty\|\alpha K u_t\|^2dt
     =4\alpha^2\int_{\tau_0}^\infty\tau\|K u_\tau\|^2d\tau<\infty .
\]
The physical \(f=K u\) is square integrable and \(u\to0\) in actual auxiliary norm at the right endpoint. No added boundary delta or arbitrary right-end cancellation is imposed.

We also need sufficient decay of the derivative for the true mass comparison graph, since controlling \(K u_t\) alone would not control \(L_2 u_t\) in that graph. This follows from a second energy estimate for \(v_N=u_N'\) on the same homogeneous tail. Put \(k_N=G_N'u_N\) and \(F_N=\mathcal E[v_N,k_N]\). The exact differentiated equation \(Q_{d,N}w_N=G_N v_N+k_N\), together with uniform \(w_N\) and interpolation, gives
\[
 F_N\le C(\|K w_N\|^{4/3}+\|k_N\|^2),\qquad
 \|K w_N\|^2\ge c F_N^{3/2}-C\|k_N\|^3 .
\]
The latter follows by raising a positive scalar sum to power \(3/2\) and rearranging constants. The genuine modified derivative identity and
\(k_N'=G_N''u_N+G_N'v_N\) then give
\[
 F_N'\le a_1(\tau)F_N-c'F_N^{3/2}
         +C\|G''\|E_N+C\|k_N\|^3,\qquad
 a_1=O(\tau^{-3/2}) .
\]
Indeed all cross terms with \(k_N'\) are bounded by constants times \((\|G'\|+\|G''\|)F_N+\|G''\|E_N\), by Young and the genuine positive energy lower bound. Here \(\|G''\|E_N=O(\tau^{-9/2})\) and \(\|k_N\|^3=O(\tau^{-15/2})\). Comparing with \(A_1\tau^{-2}\) for a sufficiently large fixed \(A_1\) yields \(F_N\le C\tau^{-2}\): its derivative \(-2A_1\tau^{-3}\) dominates the right side evaluated at the comparison function once \(c'A_1^{3/2}\) is chosen larger than the linear \(A_1\) constants and the bounded faster-decaying forcing. Start from the actual uniform finite-interval bound and use the differential comparison. Hence the true \(v=u_\tau\) has \(\|v(\tau)\|^2\le C\tau^{-2}\) a.e. after passing to the full geometry. Together with the first weighted damping estimate this gives
\[
 \int_{\tau_0}^\infty \tau^{1/2}\|L_2 u_\tau\|^2d\tau<\infty
\]
since \(L_2\) is truly bounded. All estimates in this section hold with an overall squared \(\|h\|_{H^3}\) factor removed by the harmless normalization: apply them to the forcing divided by its norm and use actual linearity/uniqueness. In particular they give global stability under small compact-forcing changes, not merely local approximation of the endpoint.

## 4. Entire actual normalized mass comparison graph, symmetric weak output and density on the high-scalar physical subspace

Extend \(u,f=K u\) by zero to \(t<t_0\). Their true initial value at \(t_0\) is zero, so the distribution \(i\mathcal B\partial_t\) produces no lower boundary delta; the right tail has genuine decay and is not abruptly cut. We now check the original mass comparison graph, not an auxiliary Hilbert completion. Since \(d t=d\tau/(4\tau)\), \(e^{4t}=4\tau\), and \(\int\|u\|^2 d\tau<\infty\), all local bounded factors \(T_0 f=L_0u,\ Vp f=L_1u,\ V^{1/3} f=L_2u\) are Hilbert on the whole half-line in \(t\), including their factors \(e^t=|\phi|\). The exact inverse form factor is \(T'f=\kappa L_0u-\mu e^{2t}u\), with
\(\int e^{4t}\|u\|^2dt=\int\|u\|^2d\tau<\infty\). This is a genuine closed-map domain statement: approximate \(u\) by compact scalar truncations and finite auxiliary \(T_1\)-range vectors with the bounded factor maps, in the displayed weighted \(L^2\) norms. The local identity then extends on the actual closed comparison maps. The inverse odd factor \(C'\phi f\) is controlled by the bounded \(C'K\) and \(e^t u\).

Finally the actual scalar derivative in log half-density coordinates is \(\pi_\phi=\pm i e^{-t}(\partial_t-1/2)\) on the two sign halves. Thus its normalized odd graph factor \(V^{1/3}\pi_\phi f\) is bounded in norm by \(e^{-t}L_2(u_t-u/2)\) in this representation. The derivative square integral is proportional to
\[
 \int_{\tau_0}^\infty \tau^{1/2}\|L_2 u_\tau\|^2d\tau ,
\]
finite by §3, and the remaining \(u\) contribution is integrable as well. This verifies even the previously separate global odd *form factor*, not a separate Hilbert operator output of the odd term (which is not required and is generally impossible). We do not assert the stronger full homogeneous background comparison graph needed for the eventual inhomogeneous constraint, only the genuine normalized mass graph under construction.

The coupled equation on compact scalar intervals and its now verified global factors give the true weak normalized mass output
\[
 a f=g_{\rm ext}+\alpha K u_t\in L^2(dt;\mathscr H_{\rm grav}).
\]
This is an equality of the actual weak form tested on original finite geometry compact scalar profiles, and extends to the corresponding scalar Schwartz profiles by compact truncation and the global integrable form factors (the constructed inputs vanish below \(t_0\), so no \(\phi=0\) boundary issue). It is not a perturbation of the mass form by a damping operator: the damping determines the **chosen physical source** of the original weak equation.

For two constructed inputs \(f_i=K u_i\) with outputs \(g_i\), the original physical pairings are \(\int\langle u_i,K^*g_j\rangle=\int\langle u_i,L u_j\rangle\). They exist because the actual \(f_i,g_j\) are Hilbert vectors (and alternatively by the proved energy integrability). On every bounded log interval the true volume-congruence row has symmetric bounded even coefficients and the exact first-order boundary term \(i\langle u_i,\mathcal B u_j\rangle\). It vanishes at the initial zero and at the right infinity since both actual auxiliary norms tend to zero. Taking the endpoint limit proves the true physical pairings satisfy symmetry. Thus the resulting linear span is a global symmetric weak-output domain, supported on this large-scalar physical half-line. No right-endpoint extension is assumed.

Its closure in the physical Hilbert norm is the entire subspace of physical \(L^2\) inputs supported on that right half-line. Indeed take any auxiliary smooth compact target \(u_0(\tau)\) inside \((\tau_0,\infty)\). Its desired auxiliary forcing
\(
 h_0=Q_d u_0'-G u_0
\)
is smooth compact, and \(u_0\) is the unique global damped initial solution. Since \(K^*\) is dense range, approximate \(h_0\) in \(H^3\) by smooth forcings \(h_j=K^*\widetilde g_j\) with the same compact scalar support, by growing orthogonal projections onto finite spans of genuine \(K^*\) range vectors and their fixed preimages, exactly as in the local density proof. Then the global solution difference solves the same damped initial equation with forcing \(h_j-h_0\). All the uniform estimates just proved are homogeneous in that compact forcing norm; hence \(u_j\to u_0\) in the true full physical \(K\)-weighted \(L^2(dt)\) norm, including the entire right tail. In particular no approximate terminal control is being disguised as exact: the noncompact continuation is actual, its output Hilbert, and its tail norm controlled. As \(K u_0\) for smooth compact \(u_0\) is dense on this physical right half-line by dense range of \(K\), the global weak-output domain is dense there. Both scalar sign halves have the same result.

The coefficients and all real forcing choices respect the true physical conjugation (\(i\mathcal B\) and the real \(K,W,\mathcal C\) factors); no artificial complex geometry boundary selection was made. The subsequently established exact translation and local geometric range result can promote this high-scalar domain to a dense original domain on all nonzero scalar intervals, but that further step is not inferred simply from right-tail decay here. The present result supplies precisely the genuine global right endpoint control, including actual scalar derivative comparison factors and joint Hilbert output, that the earlier local IV argument lacked. It asserts neither ESA nor a complete inhomogeneous weak constraint with the other unbounded homogeneous/background factors.
