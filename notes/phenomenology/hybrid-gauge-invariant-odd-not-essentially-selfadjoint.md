[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine literal odd gauge-invariant MS coefficient is not essentially selfadjoint: proper dissipative extension of its inverse

For the original massive gauge-invariant hybrid LQC coefficient of [arXiv:1503.03907v2, Eq. (61a)](https://arxiv.org/html/1503.03907v2#S6), write \(a=2/3\) and \(A=V^a Q^{-1/2}\Lambda_0Q^{-1/2}V^a\) on the maximal literal factor-by-factor Hilbert domain of that displayed ordering. The prior actual source results establish its [dense symmetric nonfinite domain](hybrid-gauge-invariant-odd-dense-domain.md), [dense range, injectivity and real singular Weyl sequences](hybrid-gauge-invariant-odd-zero-continuous-spectrum.md), and its failure to share a positive higher volume-moment domain. Here prove that **even this full literal operator is not essentially selfadjoint**, not just an arbitrarily chosen smaller finite preparation domain. The proof uses the actual physical parity endpoint and a strict dissipative boundary defect in a genuine extension of \(B=A^{-1}\). It does not assert the deficiency index values, existence of selfadjoint extensions, or an analogous non-ESA theorem for the entire coupled signed MS constraint. The primary paper's separate dense definition of the background coefficient is entirely consistent with this result; a choice of selfadjoint realization remains a substantive mathematical issue.

## 1. True inverse on its full domain, and the finite-output parity extension

Use precisely \(Q=cJ_0,\ V_n=V_*n,\ \chi_n=\sqrt n u_n,\ \chi_0=0\) from the earlier actual \(\varepsilon=4\) source. With the original step-four holonomy,
\[
 (\Lambda_0u)_n=i\sqrt c\,\sqrt n(\chi_{n+1}-\chi_{n-1}),
 \qquad
 \|\overline{\Lambda_0}u\|\le2\|Q^{1/2}u\| \quad(u\in D(Q^{1/2})).
\]
Here \(\overline{\Lambda_0}\) is the actual closed symmetric geometry row; no postulated extension is needed for the form-domain vectors used below. The exact domain and range results imply that \(B=A^{-1}\) is a densely defined symmetric operator on \(\operatorname{Ran}A\), because \(A\) is densely defined, symmetric, injective, and has dense range. For any \(g\) in its **entire** domain, put \(f=B g\), and define the actual intermediate vectors in the literal ordered product:
\[
 h=Q^{-1/2}V^a f,\quad z=\overline{\Lambda_0}h,\quad
 w=Q^{-1/2}z=V^{-a}g .
\]
These are genuine Hilbert vectors; injective inverse spectral calculus gives \(h,w\in D(Q^{1/2})\), with \(Q^{1/2}h=V^a f\) and \(Q^{1/2}w=z\). Thus their true source relation is
\[
 \overline{\Lambda_0}h=Q^{1/2}w,\qquad B g=V^{-a}Q^{1/2}h .
\]
This holds for all literal-domain inputs, not only for the previously constructed dense family.

On the other hand let \(b\) be any finite geometry *output* vector, not necessarily in \(\operatorname{Ran}A\), and set \(w_b=V^{-a}b,\ z_b=Q^{1/2}w_b\). Define its actual parity-tail data
\[
 d_n^{b}=z_{b,n}/(i\sqrt c\sqrt n),\qquad
 L(b)=\sum_{n\ {\rm odd}}d_n^b,\quad M(b)=\sum_{n\ge1}d_n^b .
\]
The earlier true square-root resolvent bounds of the actual odd-domain proof give absolute convergence and the first-difference estimates for every such finite \(w_b\). Use the same decaying parity-tail formula, now *without* imposing \(L(b)=0\):
\[
 \chi^{h_b}_n=-\sum_{\substack{k>n\\k-n\ {\rm odd}}}d_k^b,\quad
 h_{b,n}=\chi^{h_b}_n/\sqrt n,\qquad n\ge1.
\]
This actual vector \(h_b\) belongs to the true \(D(Q^{1/2})\) by the previously proved log-tail and neighboring-difference bounds and smooth finite taper approximation. Dropping the compatibility affects only the finite first bond, whose energy is finite; the upper decaying tails and their true form approximation are unchanged. The formal parity endpoint here is \(\chi^{h_b}_0=-L(b)\); the actual physical operator must, however, retain its original zero endpoint. Consequently
\[
 \overline{\Lambda_0}h_b=z_b-i\sqrt c\,L(b)e_1,\qquad
 h_{b,1}=L(b)-M(b).
\]
This is an exact defect at the first physical site from the given Γ/Λ row, not a free additional lower-volume boundary condition. All remaining rows are exactly the true parity telescope. Define the actual vector-valued map on finite outputs
\[
 B_{\rm raw}b=V^{-a}Q^{1/2}h_b .
\]

The **total** charge \(M\), unlike the odd parity charge \(L\), extends to a bounded linear functional on the whole output Hilbert space. The constant-column pairing of the preceding dense-domain proof gives
\[
 M(b)=\frac1{2i}\langle J_0^{-1/2}e_1,V^{-a}b\rangle .
\]
The geometric vector \(J_0^{-1/2}e_1\) truly lies in \(\ell^2\) by the exact dual Hahn threshold spectral measure, and \(V^{-a}\) is bounded at the original minimum volume. Let \(m_0\) be this functional's Riesz representer, \(M(g)=\langle m_0,g\rangle\), using inner products linear in their second variable. The earlier exact positive-resolvent lower bound additionally proves \(L(e_n)\ne0\) on odd sites; thus there is at least one finite \(b\) with \(L(b)\ne0\).

## 2. Actual dissipative boundary form on finite outputs

For finite \(b\) the original row, selfadjoint \(Q^{1/2}\) and symmetry of the closed \(\Lambda_0\) give
\[
\begin{split}
 \langle b,B_{\rm raw}b\rangle
 &=\langle Q^{1/2}w_b,h_b\rangle
 =\langle z_b,h_b\rangle\\
 &=\langle\overline{\Lambda_0}h_b,h_b\rangle
    -i\sqrt c\,\overline{L(b)}\,h_{b,1}.
\end{split}
\]
The first term is real. Consequently its imaginary part is
\(-\sqrt c|L(b)|^2+\sqrt c\Re(\overline{L(b)}M(b))\), by the exact value \(h_{b,1}=L-M\). The mixed piece can be removed by an actual bounded-direction correction, since \(M\) is represented by a Hilbert vector. Define
\[
 B_{\rm diss}^{\rm fin} b=B_{\rm raw}b-i\sqrt c\,L(b)m_0.
\]
On every finite output the resulting exact signed boundary form is
\[
 \boxed{\quad \Im\langle b,B_{\rm diss}^{\rm fin}b\rangle
 =-\sqrt c\,|L(b)|^2\le0 .\quad}
\]
It is strictly negative for a finite output with nonzero \(L\). Hence this map is not symmetric. On finite \(b\) with \(L(b)=0\), the extra term and defect both vanish and the previous genuine literal-domain construction gives \(B_{\rm diss}^{\rm fin}b=B b\).

This calculation alone on finite outputs would not disprove essential selfadjointness of the **maximal literal** inverse; we must check cross pairings with its actual full domain and their consistency. That check follows from a special spectral identity for the original minimum-volume column.

## 3. Exact cross-domain cancellation for every actual inverse input

Take an arbitrary true \(g\in D(B)\) with its previously defined \(h,w,z\). Let \(v_\sigma=\tfrac12(J_0+\sigma^2)^{-1}e_1\), positive \(\sigma>0\). The original resolvent Green kernel gives \((v_\sigma)_n\to1/\sqrt n\) for every genuine site \(n\), as proved in the earlier exact even/odd threshold results. The spectral inverse-half moment of \(e_1\) also gives the strong Hilbert limit
\[
 Q^{1/2}v_\sigma
 =\tfrac{\sqrt c}{2}J_0^{1/2}(J_0+\sigma^2)^{-1}e_1
 \longrightarrow \tfrac{\sqrt c}{2}J_0^{-1/2}e_1.
\]
Since the actual \(\Lambda_0\) satisfies its true form bound, \(\overline{\Lambda_0}v_\sigma\) is Cauchy in the ordinary geometry norm. Its pointwise limit is determined by the actual row on \(v_n=1/\sqrt n\): the reduced coordinate is constant equal to 1 at every physical site and the true left endpoint is zero. Thus
\[
 \overline{\Lambda_0}v_\sigma\longrightarrow i\sqrt c\, e_1
 \quad\hbox{strongly}.
\]
This is not an application of the unbounded \(\Lambda_0\) to the non-Hilbert generalized column itself; it follows from the Hilbert Cauchy estimate and its component limits.

Since \(z=Q^{1/2}w=\overline{\Lambda_0}h\) and \(h,w\in D(Q^{1/2})\), the two exact identities
\[
 \langle v_\sigma,z\rangle
 =\langle Q^{1/2}v_\sigma,w\rangle
 =\langle\overline{\Lambda_0}v_\sigma,h\rangle
\]
give in the limit
\[
 \tfrac{\sqrt c}{2}\langle J_0^{-1/2}e_1,w\rangle
 =-i\sqrt c\,h_1,\qquad
 \boxed{\,M(g)=-h_1.\,}
\]
This is valid for every actual full \(g\in D(B)\), with \(M\) interpreted by its bounded Hilbert representative, even if ordinary parity sums associated with \(g\) do not converge absolutely.

Now for any finite output \(b\), compare the actual pairings:
\[
\begin{split}
 \langle g,B_{\rm raw}b\rangle
 &=\langle z,h_b\rangle
 =\langle h,\overline{\Lambda_0}h_b\rangle\\
 &=\langle h,z_b\rangle-i\sqrt c\,L(b)\overline{h_1}\\
 &=\langle B g,b\rangle-i\sqrt c\,L(b)\overline{h_1}.
\end{split}
\]
All step identities use \(w,h\in D(Q^{1/2})\), the same true \(\Lambda_0\), and \(Q^{1/2}h=V^a B g\). The correction in \(B_{\rm diss}^{\rm fin}\) contributes \(-i\sqrt c\,L(b)\overline{M(g)}\). By the preceding exact spectral identity the mixed defect cancels:
\[
 \boxed{\quad\langle g,B_{\rm diss}^{\rm fin}b\rangle
             =\langle B g,b\rangle,\qquad g\in D(B),\ b\in c_{00}.\quad}
\]
This is the crucial cross-domain statement, not a calculation only within the earlier dense constructed subfamily.

The two prescriptions agree on \(D(B)\cap c_{00}\). Indeed if \(b\) is both finite and an actual inverse input, its true \(w_b\) is finite, so \(d^b\) is absolutely summable by the square-root tail estimates. The actual recurrence for its true literal \(h\) fixes both parity sequences up to constants. Each such constant at infinity must vanish since \(h\in\ell^2\) and \(\sum_{n\ {\rm of\ each\ parity}}1/n=\infty\). The physical left endpoint then imposes \(L(b)=0\); the decaying parity-tail formula for \(h_b\) is exactly \(h\). Hence \(B_{\rm diss}^{\rm fin}b=B b\) as claimed. In particular the finite outputs with \(L\ne0\) are not already in the full literal inverse domain.

## 4. Proper dissipative extension excludes essential selfadjointness of the original literal operator

Define an operator \(\mathcal B\) on the genuine original Hilbert space, with linear domain \(D(B)+c_{00}\), by
\[
 \mathcal B(g+b)=B g+B_{\rm diss}^{\rm fin} b \quad(g\in D(B),\ b\in c_{00}).
\]
Agreement on the intersection proves it is well-defined; it extends the full \(B=A^{-1}\). Its mixed quadratic terms are real by the exact cross-domain cancellation, and the \(B\) term is real by symmetry. Thus
\[
 \Im\langle g+b,\mathcal B(g+b)\rangle=-\sqrt c\,|L(b)|^2\le0.
\]
It is densely defined since \(B\) is, and is a proper dissipative, strictly nonsymmetric extension of \(B\) on the very same original Hilbert space.

For completeness this is sufficient to exclude essential selfadjointness; maximality of this new dissipative extension is **not** needed. A densely defined dissipative operator is closable: if \(u_j\to0,\ \mathcal B u_j\to k\), apply the sign inequality to \(u_j+\alpha v\) for \(v\) in its dense domain, then take \(j\to\infty\) and choose arbitrarily small complex \(\alpha\); the linear term forces \(\langle v,k\rangle=0\), hence \(k=0\). Its closure remains dissipative. A selfadjoint operator \(T\) is maximally dissipative in this sign convention: for any dissipative extension \(S\) and \(u\in D(S)\), solve \(v=(T-i)^{-1}(S-i)u\); then \((S-i)(u-v)=0\), impossible for a nonzero difference by dissipation. Thus any dissipative extension of \(T\) equals \(T\). If \(B\) were essentially selfadjoint, its selfadjoint closure would be contained in the dissipative closure of \(\mathcal B\); maximality would force equality, contradicting the strictly negative imaginary boundary value on a finite \(b\) with \(L(b)\ne0\). Therefore \(B\) is not essentially selfadjoint.

Finally the graphs of the injective symmetric \(A\) and its dense-domain inverse \(B\) are interchanged by the unitary coordinate swap of \(\mathscr H\oplus\mathscr H\). We already proved \(\ker A^*=\{0\}\), hence its symmetric closure is injective and has dense range. Taking graph closures gives \(\overline B=(\overline A)^{-1}\) as an operator, not a multivalued relation. If the literal \(A\) were essentially selfadjoint, its closure would be selfadjoint, injective and dense-range, whose spectral inverse is again selfadjoint. This contradicts the preceding result for \(B\). Therefore
\[
 \boxed{\quad A=V^{2/3}Q^{-1/2}\Lambda_0Q^{-1/2}V^{2/3}
 \ \text{on its full literal domain is not essentially selfadjoint}.\quad}
\]

This is an actual original-operator extension obstruction, compatible with the real-axis Weyl sequences and dense domain/range already proved. It does not claim that the exhibited dissipative map is an allowed physical evolution or a choice of selfadjoint implementation; it is only used in a mathematical proof of non-ESA. A true selfadjoint realization of this coefficient, if available, would require extra extension work; if its deficiency indices are unequal there will be no such realization in the same Hilbert space. No numerical or finite-cutoff deficiency shortcut has been used. In particular this result says nothing by itself about deficiency indices of the complete signed interacting constraint, whose joint form could have additional cancellations. The Lean companion records the exact lower-endpoint defect and the mixed/strict imaginary-part cancellation. The true form-domain, spectral and extension-obstruction arguments are analytic.
