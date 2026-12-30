[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Literal original odd gauge-invariant MS coefficient has a genuine dense nonfinite domain

The actual fixed massive hybrid coefficient of arXiv:1503.03907v2, Eq. (61a), contains \(A=V^{2/3}Q^{-1/2}\Lambda_0 Q^{-1/2}V^{2/3}\). The [odd-domain result](hybrid-gauge-invariant-odd-omega-domain.md) gave infinitely many literal nonfinite domain vectors and proved no finite support ones. The [weighted result](hybrid-gauge-invariant-trivial-literal-common-domain.md) showed \(D(A)\cap D(V^{2/3+a})=\{0\}\) for every \(a>0\). Here we establish the complementary **norm density** of \(D(A)\) on the original physical \(\varepsilon=4\) lattice. Thus this is a genuine densely defined symmetric operator despite its extreme volume-domain conflict. Its density is not assumed from the primary paper or inferred from formal finite matrix elements. There is no graph-core or essential-selfadjointness assertion for \(A\) or the complete signed constraint.

## 1. Actual inverse-Λ construction and the compatibility functional

Use the same true geometry \(Q=cJ_0,\ V_n=V_*n,\ \chi_n=\sqrt n f_n,\ \chi_0=0,\ w_n=n+1/2\). The original Λ row is \(i\sqrt c\sqrt n(\chi_{n+1}-\chi_{n-1})\). For a finite geometry vector \(w\), set \(z=Q^{1/2}w\), \(\zeta_n=\sqrt n z_n\), and
\[
 d_n=\frac{\zeta_n}{i\sqrt c\, n},\qquad
 \ell(w)=\sum_{n\ {\rm odd}}d_n .
\]
The previous true Green square-root integral gave \(d_n=O((n\log^3 n)^{-1})\) and \(d_{n+1}-d_n=O((n^2\log^3 n)^{-1})\), so these sums are well-defined on all finite \(w\). If \(\ell(w)=0\), define the genuine parity-tail inverse
\[
 \chi^{h}_n=-\sum_{\substack{k>n\\k-n\ {\rm odd}}}d_k,\qquad h_n=\chi^h_n/\sqrt n .
\]
Then \(h\in D(Q^{1/2})\), \(\overline{\Lambda_0}h=Q^{1/2}w\), \(\chi^h_0=0\), by the earlier actual derivative and finite-form-core approximation. Consequently
\[
 f_w=V^{-2/3}Q^{1/2}h \in D(A),\qquad
 A f_w=V^{2/3} w .
\]
This is the same original inverse construction, with no modified endpoint. We now prove precisely the density of this family of \(f_w\).

## 2. Compatibility is continuous in the true \(Q\) graph

Write \(v_n=n^{-1/2}\), \(v^{\rm alt}_n=(-1)^n n^{-1/2}\), so that the odd selector is \((v-v^{\rm alt})/2\). These formal volume columns are not Hilbert vectors. Nevertheless the constant-column pairing with \(z=Q^{1/2}w\) on finite \(w\) is exactly a **bounded** functional of \(w\):
\[
 \sum_{n\ge1}\frac{\zeta_n}{n}
 =\frac{\sqrt c}{2}\langle J_0^{-1/2}e_1,w\rangle.
\]
To prove it without accepting a formal inverse vector, use \(v_\sigma=\tfrac12(J_0+\sigma^2)^{-1}e_1\). The genuine positivity and monotonicity of this original resolvent were proved in the odd-domain packet. Its entrywise limit is exactly \(v\), by the actual inverse-form Green kernel of the even-domain packet, \(G^J_{n1}=2/\sqrt n\); equivalently, dominated spectral convergence of these finite matrix elements at threshold gives the same limit. Thus \(0\le(v_\sigma)_n\le v_n\). For finite \(w\) the preceding estimate \(\zeta_n=O((\log n)^{-3})\) from the true square-root resolvent ensures absolute convergence of \(\sum|\zeta_n|/n\). Dominated convergence therefore gives the displayed pairing as
\[
 \lim_{\sigma\downarrow0}\langle v_\sigma,Q^{1/2}w\rangle
 =\frac{\sqrt c}{2}\lim_{\sigma\downarrow0}
 \langle J_0^{1/2}(J_0+\sigma^2)^{-1}e_1,w\rangle .
\]
The vector in this last pairing converges in \(\ell^2\) to \(J_0^{-1/2}e_1\) by the true spectral inverse moment of the first volume site and domination by the inverse-half multiplier. Hence no generalized vector is being assumed as a usual Hilbert test.

For the alternating column the following *different* bound suffices on the actual form domain \(D(Q^{1/2})\) of \(z\):
\[
 \left|\sum_n(-1)^n\frac{\zeta_n}{n}\right|
 \le C(\|z\|+\|Q^{1/2}z\|).
\]
Group successive terms. Each pair is bounded by \(|\zeta_{n+1}-\zeta_n|/(n+1)+|\zeta_n|/[n(n+1)]\). Their sum is bounded by Cauchy–Schwarz using \(\sum w_n|\Delta\zeta_n|^2\) and \(\sum n^{-3}<\infty\) for the first, and \(\sum|\zeta_n|^2/n=\|z\|^2\) and the same convergent series for the second. The unpaired endpoint vanishes in the infinite limit, as \(\zeta_n/n=z_n/\sqrt n\to0\). Thus the grouped sum is a well-defined continuous functional of \(z\) in the true form graph.

For \(w\in D(Q)\), \(z=Q^{1/2}w\) belongs to \(D(Q^{1/2})\). Combining the constant functional and the alternating functional gives a continuous extension of
\[
 \ell(w)=\frac1{2i\sqrt c}\left(
  \sum_n\frac{\zeta_n}{n}-\sum_n(-1)^n\frac{\zeta_n}{n}\right)
\]
from finite \(w\) to the original \(D(Q)\) graph, where the first sum on general vectors is interpreted by the bounded spectral functional just proved. When \(z\) itself has finite volume support the spectral interpretation agrees exactly with its finite ordinary sum: use \(v_\sigma\) again, whose component limit is \(v\), and the same spectral identity for \(w\in D(Q)\). This applies in particular below.

## 3. Stability of the exact parity inverse in the true form norm

Let \(z\) be a source for which the preceding parity formula for \(h\) has decaying tails and \(\chi^h_0=0\), and for which \(z\in D(Q^{1/2})\). For the finite \(w\) construction these facts all hold. They hold also for the difference of such a source with any source \(\Lambda_0 h_0\) with \(h_0\) finite: its \(\chi^{h_0}\) is precisely the same decaying parity-tail inverse by finite telescoping, including its true lower endpoint.

The adjacent difference of \(\chi^{h}\) is the alternating tail of \(d_k\). Grouping pairs, with the real source \(d_k\) allowed complex-valued as well, bounds its absolute value by \(\sum_{k\ge n+1}|d_{k+1}-d_k|\). This applies also at the first bond \(n=0\) under the compatibility condition. An elementary discrete Hardy estimate for nonnegative \(a_k\), obtained by Cauchy–Schwarz and then interchanging positive sums, is
\[
 \sum_{n\ge1} n\Big(\sum_{k\ge n} a_k\Big)^2
 \le C\sum_{k\ge1}k^3 a_k^2.
\]
Indeed \(\sum_{k\ge n}k^{-2}\le C/n\), so for each summand the prefactor \(n\) cancels this factor, leaving \(\sum_{k\ge n} k^2 a_k^2\). Then summing \(n\) counts \(k\) occurrences. The first bond alone has the same estimate. No continuum approximation is involved. With \(d_k=\zeta_k/(i\sqrt c k)\), exact neighboring subtraction gives
\[
 d_{k+1}-d_k=\frac{\zeta_{k+1}-\zeta_k}{i\sqrt c(k+1)}
              -\frac{\zeta_k}{i\sqrt c\,k(k+1)}.
\]
Thus \(k^3|d_{k+1}-d_k|^2\le C(k|\Delta\zeta_k|^2+|\zeta_k|^2/k)\). The true \(Q\) form row yields the uniform bound
\[
 \|Q^{1/2}h\|\le C(\|Q^{1/2}z\|+\|z\|).
\]
For the sources/differences under consideration this is an actual form norm bound because the earlier parity-tail construction already put \(h\) in the true closed form domain. It is not asserting the infinite-tail formula necessarily yields an \(\ell^2\) solution for arbitrary form-domain source. The uniform estimate on those actual sources is enough for the density argument.

## 4. Density by approximation of the actual true geometric form core

Take any finite \(h_0\). The actual \(z_0=\Lambda_0 h_0\) has finite support, hence \(w_0=Q^{-1/2}z_0\) exists by the true inverse-half spectral domain and lies in \(D(Q)\): \(Qw_0=Q^{1/2}z_0\) is Hilbert. As \(Q^{1/2}w_0=z_0\) and \(z_0\) is finite, the extended compatibility functional gives
\[
 \ell(w_0)=\sum_{n\ {\rm odd}}(\chi^{h_0}_{n+1}-\chi^{h_0}_{n-1})=0,
\]
the exact telescope of even endpoints, zero at the true left boundary and at infinity. The finite source core is a graph core of the genuinely essentially selfadjoint \(Q\), so choose finite \(w_j\to w_0\) in the \(Q\) graph. Then \(\ell(w_j)\to0\) by §2. If this functional is identically zero on the finite core no correction is needed; otherwise fix once a finite \(w_*\) with \(\ell(w_*)\ne0\), and replace
\[
 w_j \ \mapsto\ \widetilde w_j=w_j-\ell(w_j)w_*/\ell(w_*).
\]
These are still finite, exactly \(\ell\)-neutral, and converge to \(w_0\) in the \(Q\) graph. This is a fixed finite direction correction, not a changed endpoint or imposed regularization.

Set \(z_j=Q^{1/2}\widetilde w_j\) and obtain \(h_j\) by the true decaying parity-tail formula. Then \(z_j\to z_0\) in the \(Q^{1/2}\) form graph, since \(Q^{1/2}\) is spectrally controlled by the \(Q\) graph. By the actual Hardy stability estimate applied to the difference source,
\[
 \|Q^{1/2}(h_j-h_0)\|
 \le C(\|Q^{1/2}(z_j-z_0)\|+\|z_j-z_0\|)\to0.
\]
Each \(f_j=V^{-2/3}Q^{1/2}h_j\) lies in the literal original domain of \(A\), with finite \(A f_j=V^{2/3}\widetilde w_j\). As \(V^{-2/3}\) is bounded on the true minimum-volume lattice,
\[
 f_j\ \longrightarrow\ V^{-2/3}Q^{1/2}h_0
\quad\text{in the original Hilbert norm}.
\]
The vectors \(Q^{1/2}h_0\) for finite \(h_0\) are dense in the geometry Hilbert space by its actual form core and injectivity of \(Q\). Applying the bounded injective selfadjoint \(V^{-2/3}\), with dense range, still gives a dense set. This proves the norm density claimed:
\[
 \overline{\{f_w:\ w\in c_{00},\ \ell(w)=0\}}^{\,\ell^2}
 =\ell^2(\mathbb N_{>0}),\qquad
 \boxed{\overline{D(A)}^{\,\ell^2}=\ell^2.}
\]
The resulting operator is symmetric by the genuine factor order and central-sandwich symmetry; hence closable. In particular its scalar multiplier version \(\phi A\) contains a dense product domain of these vectors with scalar Schwartz test functions. The earlier exact no-common-moment result remains intact: these approximants are necessarily nonfinite and need not approximate any positive volume moment. Norm density of two separate coefficient domains therefore does not rescue their common literal operator domain.

The Lean companion records the exact weighted-difference arithmetic, parity telescope and finite correction identity. The full density proof above uses the genuine analytic Green, form, and Hardy estimates. This settles the separate odd coefficient's actual dense definition, not its essential selfadjointness, the simultaneous signed common operator domain or the original physical spectral implementation.
