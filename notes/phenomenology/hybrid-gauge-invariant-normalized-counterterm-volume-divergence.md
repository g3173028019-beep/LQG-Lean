[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original gauge-invariant MS normalized background coefficient: projected UV counterterm diverges at true volume removal on the bare core

The actual gauge-invariant massive signed weak form has an exact one-matrix normalized perturbative dressing upon finite background weak projection. Its necessary logarithmic ultraviolet subtraction in that normalized frame is \(a_P^2\sum\omega^{-3}\), with \(a_P=M_P^{-1/2}A_P M_P^{-1/2}\), where \(M=2\vartheta_e>0\), \(A=\tfrac12 J_{\rm src}\) and \(J_{\rm src}\) is the combined true even mass and symmetrized odd scalar weak background form. To promote this construction to an actual unbounded background one needs a selfadjoint realization of \(a=M^{-1/2} A M^{-1/2}\) on an enlarged domain and control of the homogeneous coupling. Here prove a concrete obstruction to a naive promotion on the ordinary finite-volume core: the normalized coefficient still has **no nonzero finite-core Hilbert output**, and the true compressed counterterm form diverges with the physical volume cutoff like \(N^{8/3}\) on any nonneutral fixed bare test with a retained scalar component. Unlike the ultraviolet mode logarithm, this is a polynomial background-domain divergence arising directly from the actual inverse kinetic threshold. No finite matrix replaces the true geometric constraint.

## 1. The actual normalized coefficient and its forced infinite-volume row

Use exactly the weak form of [the original gauge-invariant signed source](hybrid-gauge-invariant-joint-signed-form-domain.md) on \(\varepsilon=4,\ n\ge1,\ V_n=V_* n\):
\[
 Q=cJ_0,\quad H_b=\kappa Q-\mu V^2\phi^2,\quad b_n=[1/V_n]^{1/3},\quad
 \vartheta_e=d_e V^{2/3},
\]
with its positive source constants \(c,V_*,\mu,d_e>0\). The mass form is
\[
 J_{\rm src}
 =d_1 bH_b b-d_2 bH_b Q^{-1}H_b b
     +d_3 V^{4/3}(1-d_4\phi^2)
     +d_o V^{2/3}S V^{2/3}D_\phi ,
 \quad S=Q^{-1/2}\Lambda_0Q^{-1/2},\quad
 D_\phi=i(\phi\partial_\phi+1/2).
\]
These are the actual previous source constants and weak factor orders, not an alternative regularized inverse. For the normalized gauge-invariant oscillator factor use
\[
 M=2d_e V^{2/3},\qquad A=\tfrac12 J_{\rm src},
 \qquad a=M^{-1/2} A M^{-1/2}.
\]
For a fixed finite-volume scalar Schwartz test \(f\), set
\[
 h=M^{-1/2}f=(2d_e)^{-1/2}V^{-1/3}f,\quad
 y=H_b b h,\qquad
 q_y(\phi)=\sum_{n\ge1}\frac{h_n^{(0)}}{\sqrt n}y_n(\phi),
 \quad h_n^{(0)}=\sum_{j=1}^n(2j-1)^{-1}.
\]
This is the genuine regular zero-mode threshold charge of the original \(Q\) inverse; \(h^{(0)}\) is the fixed threshold harmonic sequence, not the input \(h\). The previous exact Green theorem gives beyond the finite support of \(y\) the forced weak response
\(
 (Q^{-1}y)^{\rm weak}_n=2q_y/(c\sqrt n)
\)
and the exact vanishing of its \(Q\) row there. The previous actual finite threshold proof showed \(q_y=-\mu\phi^2\sum_n(h_n^{(0)}/\sqrt n)V_n^2 b_n h_n\), because its finite \(Q b h\) contribution has zero charge.

The nonlocal even weak row of \(a f\) therefore has at all sufficiently large true \(n\) the exact component
\[
 (a_{\rm even} f)_n=
    \frac{d_2\mu}{c\sqrt{2d_e}}\,
           \frac{b_n V_n^{5/3}}{\sqrt n}\,\phi^2 q_y.
\]
The sign is positive because the outer massive term of \(H_b\) acts on the free threshold tail, and the original inverse contribution has coefficient \(-d_2\); the factor \(\tfrac12\) in \(A\) and \(2/c\) of the exact Green row have canceled. The other even terms have finite original volume support. The normalized odd weak row is of the form
\(
 \mathrm{const}\,V_n^{1/3}w_n
\)
where \(w=S V^{2/3}D_\phi h\) is a genuine full Hilbert vector for this finite input, by the earlier exact \(Q^{-1/2}\) inverse-half domain and bounded central form factor. In particular \(\|V_n^{1/3}w_n\|\le C n^{1/3}\), and its total squared norm through \(n\le N\) is at most \(C N^{2/3}\|w\|^2\).

The actual published \(b_n\) has \(n^{1/3}b_n\to b_*>0\) by its exact two fractional shifts \(n\pm1/4\), not by replacing it at finite \(n\). Thus the even component above grows pointwise as a nonzero multiple of \(n^{5/6}\phi^2 q_y\), whereas the odd component has at most order \(n^{1/3}\). If \(q_y\ne0\), the scalar multiplier \(\phi^2\) is injective on \(L^2(d\phi)\), so the even divergent tail cannot be canceled. If \(q_y=0\), the true even inverse response and all other even terms have finite support exactly. The genuine odd domain theorem excludes any positive power of \(V\) on \(S\) applied to a nonzero finite geometry input. This applies at almost every fixed \(\phi\), with exponent \(1/3>0\) after normalization; Tonelli shows that an odd Hilbert row would force \(D_\phi h=0\). The true scalar dilation has no \(L^2(\mathbb R,d\phi)\) kernel (its formal zero solution on either half-line is \(|\phi|^{-1/2}\)). Therefore \(h=f=0\).

In particular the normalized weak combined coefficient \(a\), not just the unnormalized constraint, has no nonzero Hilbert-valued weak row on the original finite-volume scalar Schwartz core. This does not assert that an operator on a nonfinite enlarged domain is impossible.

## 2. Exact polynomial growth of the actual counterterm under background removal

Let \(P_\phi\) be a fixed finite-dimensional orthogonal projection spanned by smooth scalar profiles, and \(P_N=1_{1\le n\le N}\otimes P_\phi\). This is an actual finite background span and commutes with \(M\). For sufficiently large \(N\) it contains the fixed finite source test \(f\) under consideration; we assume \(P_\phi \phi^2 q_y\ne0\). These choices are concrete and plentiful: a single physical volume component with any nonzero Schwartz scalar profile \(u\) in the scalar span gives \(q_y=\mathrm{const}\ \phi^2u\) with nonzero constant, and \(\langle u,\phi^4u\rangle>0\) ensures the retained scalar projection is nonzero.

Define true compressed matrices \(M_N=P_N M P_N\), \(A_N=P_N A P_N\) by the exact genuine weak form entries, and \(a_N=M_N^{-1/2} A_N M_N^{-1/2}\). Although \(a f\) is not a Hilbert vector, the component weak pairings proved in §1 define all these finite matrix rows precisely; \(a_N f\) has exactly those components projected by \(P_\phi\) at the retained true sites. There is no truncation of \(Q^{-1}\) within the weak entries. Put
\[
 C_*=\frac{d_2\mu}{c\sqrt{2d_e}}\,b_*\, V_*^{5/3}>0.
\]
Then the even high component of \(a_N f\) is
\(
 (C_*+o(1)) n^{5/6}\,P_\phi(\phi^2 q_y)
\)
for every actual included \(n\) above the fixed support. Hence its squared norm sum through \(N\) is
\[
 (C_*^2+o(1))\,\|P_\phi(\phi^2 q_y)\|^2
 \sum_{n\le N}n^{5/3}
 =\left(\frac38 C_*^2 \|P_\phi(\phi^2 q_y)\|^2+o(1)\right)N^{8/3}.
\]
The constant follows from the elementary integral comparison for the positive powers. The normalized odd component's norm is \(O(N^{1/3})\) by its genuine Hilbert \(w\) bound, and the local finite terms are \(O(1)\), whereas the even norm is of order \(N^{4/3}\). Their cross terms in the total squared norm are therefore \(o(N^{8/3})\) by Cauchy–Schwarz. Thus the actual normalized combined matrix satisfies the exact leading law
\[
 \boxed{\quad
 \lim_{N\to\infty}N^{-8/3}\|a_N f\|^2
    =\frac38 C_*^2\|P_\phi(\phi^2 q_y)\|^2>0 .
 \quad}
\]

Now set \(g=M^{-1/2}f=h\), a fixed genuine finite-volume scalar Schwartz input. Since \(P_N\) commutes \(M\) and contains \(g,f\), one has exactly
\[
 a_N f=M_N^{-1/2} A_N g,\qquad
 \langle g,A_N M_N^{-1} A_N g\rangle=\|a_N f\|^2 .
\]
This is the actual coefficient of the positive ultraviolet energy counterterm \(\sum\omega_k^{-3}\) required in the previous finite weak background conditional squeeze construction, in its original physical normalization. It thus diverges as the genuine physical volume cutoff is removed, with the displayed nonzero **\(N^{8/3}\)** coefficient on this fixed bare test. Even at a fixed scalar finite span one cannot identify the sequence with a finite value of a counterterm ordinary quadratic form on the true bare core. The divergence concerns the coefficient of the logarithmic Fock-mode subtraction; it is independent of the new choice of ultraviolet threshold and is not itself a statement about the spectrum of the counterterm plus dressed quantum Hamiltonian.

This supplies an obstruction to simply promoting the finite background ultraviolet construction on its fixed finite-volume core. A genuine enlarged nonfinite background domain/dressing might cancel or absorb the divergent coefficient in an actual joint operator; the above says precisely why it cannot be presumed by echoing the finite-c-number subtraction. It does not show that no such enlarged selfadjoint realization exists, nor does divergence of this positive form alone decide the renormalized full signed constraint's physical zero-spectrum.
