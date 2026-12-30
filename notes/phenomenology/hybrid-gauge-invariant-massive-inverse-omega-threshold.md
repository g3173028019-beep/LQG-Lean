[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original gauge-invariant massive hybrid LQC: exact threshold-neutral finite operator domain of the inverse \(\Omega_0^2\) MS coefficient

The original gauge-invariant construction in [Castelló Gomar et al., arXiv:1503.03907v2, §6, Eqs. (58)–(61c)](https://arxiv.org/html/1503.03907v2#S6) fixes the actual ordered Mukhanov–Sasaki mass coefficient. We resolve its low-geometry-energy inverse domain exactly on the physical positive \(\varepsilon=4\) semilattice, without any high-volume cutoff, replacing \(\Omega_0^{-2}\) by a bounded surrogate, dropping the massive potential, or imposing background Born–Oppenheimer separation. This is a genuine operator-domain obstruction and a dense repair for **finite input sources**, also valid for the canonical positive completion of the same inverse term. We do not claim that the paper's stated dense definition is wrong. Neither the entire MS constraint's selfadjointness nor the odd coefficient's domain is proved here.

## 1. Exact original geometric operator and its true threshold

On the actual semilattice \(v=4n\), \(n=1,2,\ldots\), \(V_n=V_*n\), \(V_*=8\pi G\gamma\sqrt\Delta\). Put \(Q=\Omega_0^2=cJ_0\), \(c=V_*^2/(4\Delta)>0\). Eq. (58) gives the step-two operator on positive orientation as \(V^{1/2}\sin b\,V^{1/2}/\sqrt\Delta\), with the actual two-step holonomy \(\sin b=i(N_{-2}-N_2)/2\). Squaring uses the intermediate positive volume \(V_*(n\pm1/2)\), the zero-volume lower endpoint decouples, and the exact row is

\[
(J_0 f)_n=2n^2f_n-(n+\tfrac12)\sqrt{n(n+1)}f_{n+1}
-(n-\tfrac12)\sqrt{n(n-1)}f_{n-1}.
\]

This is precisely the previously resolved actual source operator in [lqc-massless-original-dual-hahn-scattering.md](lqc-massless-original-dual-hahn-scattering.md), with only the positive scalar normalization changed. That result established its essentially selfadjoint minimal domain, the exact unitary continuous dual Hahn spectral resolution of \(J_0\) by regular polynomials \(P_{n-1}(\nu^2)\), and normalized weight

\[
d\mu(\nu)=\frac{8\nu^3}{\sinh(\pi\nu)}d\nu,\quad \nu>0,\qquad
\Omega_0^2=c\nu^2.
\]

There is no point mass at zero, but the weight is \( (8/\pi)\nu^2[1+O(\nu^2)]\) there. At the exact threshold set \(h_0=0\), \(h_n=\sum_{j=1}^n(2j-1)^{-1}\). The regular zero column is \(P_{n-1}(0)=h_n/\sqrt n\): multiplication of the row by \(\sqrt n\) shows directly that \(\chi_n=\sqrt n P_{n-1}(0)\) has constant edge flux \((2n+1)(\chi_{n+1}-\chi_n)=1\), lower endpoint zero and \(\chi_1=1\). In particular this is not a WDW asymptotic threshold imposed by hand.

Let \(\mathscr H=\ell^2(\mathbb N_{>0})\otimes L^2(\mathbb R,d\phi)\); \(Q\) implicitly acts as \(Q\otimes I\). For an arbitrary finite-volume-support source \(y\) with \(L^2\) scalar coefficients define its threshold charge

\[
q_y(\phi)=\sum_n\frac{h_n}{\sqrt n}y_n(\phi).
\]

In the actual unitary spectral representation, \(Uy=\sum_n P_{n-1}(\nu^2)y_n\) is a finite \(L^2(d\phi)\)-valued polynomial in \(\nu^2\). Division by \(\sqrt c\,\nu\) is always square integrable at zero and at infinity in this measure. Division by \(c\nu^2\) is square integrable near zero **if and only if** its constant coefficient \(q_y\) vanishes in \(L^2(d\phi)\). Necessity follows by the norm estimate \(||Uy(\nu)-q_y||=O(\nu^2)\); sufficiency is exact polynomial divisibility and exponential tail of \(\mu\). Thus

\[
\begin{split}
 y&\in D(Q^{-1/2}) \quad\text{for every finite-volume-support }y,\\
 y&\in D(Q^{-1})\iff q_y=0.
\end{split}
\]

In the second case \(Q^{-1}y\) itself has finite volume support since dividing the polynomial by \(\nu^2\) reduces its degree and the orthonormal \(P\)'s span every finite-degree polynomial exactly.

## 2. Exact inverse-form Green kernel, including the genuinely divergent tail

A direct kernel proof independent of a numerical spectral integral uses the original row's energy identity, for finitely supported \(f\), \(\chi_n=\sqrt n f_n,\ \chi_0=0\),

\[
\langle f,J_0 f\rangle=\sum_{k\ge0}(k+\tfrac12)|\chi_{k+1}-\chi_k|^2.
\]

The finite support gradients form a dense subspace in this weighted edge space. Indeed their only finite-support condition is zero sum of the gradients. To compensate the sum \(S\) of any finitely supported gradient, use a distant disjoint finite interval of edges with weights \(w_k=k+1/2\) and assign \(-S w_k^{-1}/\sum_{\rm interval}w_j^{-1}\). Its squared gradient norm is \(|S|^2/\sum_{\rm interval}w_j^{-1}\to0\) by the divergent harmonic resistance. This proves the density, including the left endpoint \(k=0\). The actual finite-core ESA result above implies it is also the form core of \(Q\); injectivity implies \(\overline{\mathrm{Ran}\,Q^{1/2}}=\mathscr H\).

For scalar finite lattice \(y\), pairing with the reconstructed \(\chi_n\) is exactly pairing the gradients with \(\sum_{n>k}y_n/\sqrt n\). Riesz representation in the edge energy inner product therefore gives the inverse-form pairing (equivalently by the spectral inverse already obtained)

\[
G_{nm}:=\langle Q^{-1/2}e_n,Q^{-1/2}e_m\rangle
=\frac1{c\sqrt{nm}}\sum_{k=0}^{\min(n,m)-1}\frac1{k+1/2}
=\frac{2h_{\min(n,m)}}{c\sqrt{nm}}.
\]

All finite sums of matrix elements also hold for \(L^2(d\phi)\) tensor coefficients. The formal Green response \(g_n=\sum_mG_{nm}y_m\) satisfies the weak row \(Qg=y\) at every physical \(n\): its reduced row's edge flux jumps by the unit source at \(m\), and vanishes beyond \(m\). For \(n\) above the finite support,

\[
g_n(\phi)=\frac{2}{c\sqrt n}q_y(\phi).
\]

In particular \(q_y\ne0\) gives an exact nonsquare-summable tail, not merely a failed estimate. If \(q_y=0\), \(g\) is exactly the spectral \(Q^{-1}y\).

## 3. The actual massive background and even MS coefficient

Put \(b_n=B_n^{1/3}\) with \(B=[1/V]\) the **published regularized** inverse volume in (60), not \(V^{-1}\) substituted. Here
\[
 b_n=\frac{3}{4\pi G\gamma\sqrt\Delta}V_n^{1/3}
 \left[(V_*(n+1/4))^{1/3}-(V_*(n-1/4))^{1/3}\right]>0,
 \qquad b_n\asymp n^{-1/3}.
\]
The one-unit shift in \(v\) gives precisely these \(n\pm1/4\) volumes. Let
\[
 H_b=\kappa Q-\mu V^2\phi^2,\qquad
 \kappa=\frac9{16\pi^2G^2\gamma^2},\quad
 \mu=\frac{3m^2}{4\pi G}.
\]
This is their signed homogeneous operator (59). The genuine even inhomogeneous coefficient (61c) is
\[
\vartheta_e^q=
\frac{4\pi G}{3l_0}\left[19\,bH_b b
 -32\pi^2G^2\gamma^2\,b H_b Q^{-1}H_b b\right]
 +\frac{3m^2}{4\pi G l_0}V^{4/3}(1-\tfrac{8\pi G}{3}\phi^2).
\]
Here \(b=\mathrm{diag}(b_n)\). The nonlocal inverse term's sign in \(\vartheta_e^q\) is negative, so a positive form treatment of that single term does not give a semibounded signed total constraint.

On the actual finite test domain \(\mathscr D_0=c_{00}\otimes_{\rm alg}\mathcal S(\mathbb R)\) take \(y=H_b b f\). Both \(y\) and its charge are finite-volume Schwartz coefficients. Exact finite-row summation, without any surface term at infinity, against the regular threshold column gives \(q_{Qbf}=0\), as the threshold column satisfies the zero row including the left endpoint. It follows that
\[
q_y=-\mu\phi^2 L(f),\quad
 L(f)(\phi)=\sum_{n\ge1}d_n f_n(\phi),\quad
 d_n=\frac{h_n}{\sqrt n}V_n^2 b_n>0.
\]
For \(m>0\), \(\phi^2\) has no \(L^2\) kernel. Consequently the original literal product \(bH_b Q^{-1}H_b b\) acts on \(f\in\mathscr D_0\) **if and only if \(L(f)=0\)**. Sufficiency includes all factors after the inverse, which is itself exactly finite-volume-support on these inputs. All other terms in (61c) are finite-volume-support on \(\mathscr D_0\). Thus this is the exact finite-input operator domain of the displayed literal coefficient, not a restriction inferred just from some matrix-element condition.

A single nonzero finite-site scalar Schwartz input never meets that condition for \(m>0\). There are many nonzero neutral inputs, for example choose two physical sites \(r,s\) and coefficients \(d_s u,-d_r u\), for any Schwartz \(u\). Moreover \(d_n\asymp n^{7/6}\log n\), so this finite neutral domain is **norm dense**: given any fixed finite \(f\), add at a new remote site \(N\) the coefficient \(-L(f)/d_N\), of norm tending to zero. Scalar Schwartz regularity is preserved exactly. This is not a claim of graph-norm density for the full physical constraint.

## 4. The same operator obstruction survives a natural closed positive-form realization

One might alternatively interpret the nonlocal middle factor as the positive form of \(T=Q^{-1/2}H_b b\), which is defined for *all* finite tests by section 1. This is a natural densely defined operator, without a prior choice of an extension of \(H_b\). It is closable: on the dense set of test vectors \(Q^{1/2}h\), \(h\in\mathscr D_0\),
\[
\langle T f,Q^{1/2}h\rangle
=\langle H_b b f,h\rangle
=\langle f,bH_b h\rangle.
\]
The last expression is a bounded functional of \(f\), since the finite row is symmetric on \(\mathscr D_0\) and multiplication by \(\phi^2\) is symmetric there. The density of these test vectors follows from the original geometric form core and injectivity of \(Q\). Hence \(F=\overline T^*\overline T\) is a canonical positive selfadjoint form-operator for **this inverse term alone**.

For \(f\in\mathscr D_0\cap D(F)\), testing \(\langle\overline T g,\overline T f\rangle\) against arbitrary finite one-site scalar Schwartz tests \(g\) computes the actual weak output \(bH_b g^{(y)}\) with \(g^{(y)}_n=\sum_mG_{nm}y_m\) from section 2. All these component pairings are finite; there is no requirement that \(g^{(y)}\) itself be in \(\mathscr H\) in this weak calculation. Outside the finite source support the true \(Qg^{(y)}=0\), and thus every putative output component is forced to be
\[
 (F f)_n=-\frac{2\mu}{c}\frac{b_n V_n^2}{\sqrt n}\,\phi^2 q_y.
\]
If \(q_y\ne0\), Schwartz scalar regularity makes \(\|\phi^2q_y\|_{L^2}>0\) finite, and the forced component norm **grows** as \(n^{7/6}\), by the actual regularized inverse volume. This is incompatible with Hilbert-space output. If \(q_y=0\), \(g^{(y)}\) is a genuine finite Schwartz test, and the same identity holds with a genuine finite vector \(bH_b g^{(y)}\). For all \(g\) in the closure domain it extends by approximating \(g\) in the graph of \(T\), proving \(f\in D(F)\) with that vector as its operator value.

Therefore, even after this closed form realization and not just for the naïve literal product,
\[
D(F)\cap\mathscr D_0=\{f\in\mathscr D_0:L(f)=0\},\qquad m>0.
\]
Adding the remaining finite local differential/diagonal factors in Eq. (61c) cannot cancel a nonzero distant forced \(n^{7/6}\) tail on finite tests. A finite test's form value nevertheless exists, so replacing the original MS equation by a finite expectation of (61c) does not establish its operator action. At \(m=0\) the actual threshold cancellation is automatic and this obstruction is absent.

The proof supplies an original coefficient-specific dense Hilbert domain and an exact condition on its finite probes. It is distinct from the inverse of the geometric density in previous results: the operator here is the *unbounded background kinetic inverse* of the published MS ordering. It does not decide the domain of the separate odd \(|\Omega_0|^{-1}\Lambda_0|\Omega_0|^{-1}\) term in (61a), whether cancellations between full constraint sectors occur outside finite tests, graph-core density or ESA of the signed background+perturbation operator, or its physical zero-energy spectral density. The closed form \(F\) is not proposed as a positive replacement for the signed complete constraint. Those remain genuine interacting-domain issues. The companion Lean leaf verifies the exact reduced finite row's threshold annihilation, the surviving mass potential charge in arbitrary finite inputs, and the exact constant reduced Green tail. The Hilbert-space spectral/domain arguments here are analytic.
