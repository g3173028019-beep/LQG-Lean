[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual combined normalized gauge-invariant massive MS weak coefficient: no separated compact-scalar product operator core

For the original massive gauge-invariant MS weak background coefficient in arXiv:1503.03907v2, the recent one-matrix all-mode dressing note identifies the normalized mass operator \(a=M^{-1/2} A M^{-1/2}\), with \(M=2d_e V^{2/3}\) and \(A=J_{\rm src}/2\) where \(J_{\rm src}\) is the genuine combined even and symmetrically ordered odd weak coefficient. The required full unbounded selfadjoint realization has not been proved. Here find a specific **joint weak-output domain obstruction beyond finite volume**: on the original normalized comparison graph, no nonzero separated tensor \(f\otimes\psi\) with arbitrary nonfinite geometry \(f\) and nonzero smooth compact scalar profile supported in one nonzero scalar half-line can have a Hilbert-valued complete \(a\)-output. Moreover no nonzero finite Schmidt tensor of compact scalar profiles with all geometry factors having finite \(V^{2/3}\) moment can have such an output, even allowing genuine coefficient cancellations. Thus neither the finite-geometry test domain nor the ordinary separated tensor domain, even extending the latter to nonfinite actual geometry, can serve as the normalized mass operator core. It does not exclude a dense domain of genuinely correlated nonseparated vectors.

## 1. Actual normalized weak form and its exact local \(\phi^2\) term

Write \(p=bV^{-1/3}\) with the **published regularized** \(b=[1/V]^{1/3}\), \(Q=\Omega_0^2\), and \(H_b=\kappa Q-\mu V^2\phi^2\). With the genuine constants of the earlier joint weak form note, the even piece after normalization is
\[
 (4d_e)^{-1}\big[d_1 p H_b p-d_2(T_0\kappa-T_1\mu\phi^2)^*
       (T_0\kappa-T_1\mu\phi^2)
       +d_3 V^{2/3}(1-d_4\phi^2)\big],
\]
where \(T_0=Q^{1/2}p\) and \(T_1=Q^{-1/2}V^2p\) in the actual weak factor sense. The odd coefficient after normalization is \((4d_e)^{-1}d_o V^{1/3}S V^{1/3} D_\phi\), with the actual \(S=Q^{-1/2}\Lambda_0 Q^{-1/2}\), \(D_\phi=i(\phi\partial_\phi+1/2)\).

For precision, take the original positive comparison-graph domain of the homogeneous weak forms, and precompose all its source factors by the bounded \(V^{-1/3}\); the finite-geometry scalar Schwartz tests remain admissible. For a product \(f\otimes\psi\) in this domain with \(\psi\in C_c^\infty((0,\infty))\), the local form requirements give \(V^{1/3}f,Q^{1/2}pf\in\mathscr H_{\rm grav}\). The closed combined inverse form map \(T'=Q^{-1/2}H_b p\) on that tensor has a true Hilbert vector value, and its original closure identity against every \(Q^{1/2}h\otimes\chi\), \(h\) finite geometry, is
\[
 \langle Q^{1/2}h\otimes\chi,
          [\kappa T_0-T'](f\otimes\psi)\rangle
  =\mu\langle h,V^2 p f\rangle\langle\chi,\phi^2\psi\rangle.
\]
Indeed this holds exactly on the original finite test core, and pairing with the fixed Hilbert test \(Q^{1/2}h\otimes\chi\) and the finite source row extends it by the closure of \(T'\). Since \(Q^{1/2}h\) for finite \(h\) is dense, the left vector is of the form \(\mu t_f\otimes\phi^2\psi\), with \(t_f\) the unique Hilbert representative of the weak \(T_1 f\) pairing. This argument does not presume \(V^2p f\) itself is Hilbert. On each finite geometry test \(h\), the two actual cross form identities are
\[
 \langle Q^{1/2}p h,t_f\rangle
   =\langle Vp h,Vp f\rangle,\qquad
 \langle Q^{-1/2}V^2p h,Q^{1/2}pf\rangle
   =\langle Vp h,Vp f\rangle.
\]
The first follows from the preceding weak identity; the second from the true selfadjoint spectral inverse-half and half powers, using the genuine finite-input inverse domain. Thus the local \(\phi^2\) cross term, as a row tested on finite \(h\), is exactly the real multiplication
\[
 c_2(n)=
 \frac{(2d_2\kappa-d_1)\mu V_n^2p_n^2-d_3d_4 V_n^{2/3}}
      {4d_e}.
\]
No unbounded product of the operators is taken on \(f\).

The actual inverse-volume formula from the previous geometric threshold note is
\[
 b_n=\frac{6}{V_*} (V_* n)^{1/3}
 \left[(V_*(n+1/4))^{1/3}-(V_*(n-1/4))^{1/3}\right],
 \quad V_n=V_* n.
\]
The elementary first-order binomial expansion gives \(b_n=V_n^{-1/3}(1+O(n^{-2}))\), and hence \(V_n^2p_n^2=V_n^{2/3}(1+O(n^{-2}))\). The genuine coefficient values are \(d_1=19(4\pi G)/(3l_0)\), \(d_2\kappa=18(4\pi G)/(3l_0)\), \(\mu=3m^2/(4\pi G)\), \(d_3d_4=2m^2/l_0\). Consequently
\[
 c_2(n)=\frac{15m^2}{4d_e l_0}V_n^{2/3}(1+O(n^{-2})).
\]
This coefficient is **strictly nonzero** at large volume for the actual \(m>0\), including all inverse and local \(\phi^2\) terms. Therefore a Hilbert-valued \(c_2 f\) is equivalent to \(f\in D(V^{2/3})\).

For the odd form, the normalized actual weak map is \(C'=\overline{Q^{-1/2}V^{1/3}}\), with \(R=\overline{\Lambda_0 Q^{-1/2}}\) bounded. On the comparison graph in question \(w=V^{1/3}f\) is Hilbert. If the closed \(C'\) map acts on \(f\otimes\phi\psi\), its pairing with \(Q^{1/2}h\otimes\chi\) identifies its geometric representative as the actual spectral \(Q^{-1/2}w\): extend the identity from finite \(h\) to the genuine \(Q^{1/2}\) graph core, giving \(Q^{1/2}(C'f)=w\) by selfadjointness and injectivity. This avoids assuming convergence of an unbounded volume multiplier along a closure sequence. Therefore the two symmetric scalar orderings have equal geometry form value on finite \(h\) by symmetry of the actual \(S=R^*Q^{-1/2}\); integrating the scalar derivative by parts yields the single odd weak row \(d_o(4d_e)^{-1} V^{1/3}S w\,D_\phi\psi\). In particular once the geometry has a positive additional volume moment this is the actual \(S\) action of the preceding weighted-domain theorem, not merely a formal expression.

## 2. No nonzero separated product even if geometry is nonfinite

For any nonzero compact smooth profile \(\psi\) on \((0,\infty)\) the four scalar functions
\[
 \psi,\quad \phi^2\psi,\quad\phi^4\psi,\quad D_\phi\psi
\]
are linearly independent over \(\mathbb C\). Indeed a relation with nonzero derivative coefficient would be a homogeneous first-order ordinary differential equation for \(\psi\) with smooth coefficients on the entire positive half-line. Compact support gives an ordinary zero initial value outside the support, and uniqueness forces \(\psi=0\). Without that derivative coefficient the multiplying polynomial must vanish on a nonempty open interval where \(\psi\ne0\), and hence all coefficients are zero.

The exact joint weak row of \(a(f\otimes\psi)\), tested on finite geometry and arbitrary scalar compact profiles, is a sum of four geometric distribution coefficients with precisely these scalar factors, by the exact expansion of §1. If this entire row has a Hilbert representative, taking four fixed dual scalar test functions in their finite-dimensional span shows that each geometric coefficient is Hilbert. This holds even when none of the separate formal product operators was initially defined: each projection of the assumed full representative is an actual bounded Hilbert partial inner product. In particular \(c_2 f\) is Hilbert, forcing \(f\in D(V^{2/3})\). The actual weighted odd theorem now applies to \(w=V^{1/3}f\): it has a positive further \(V^{1/3}\) moment, and the genuine \(S w\) has **no** positive volume moment for any nonzero such input. But the isolated odd coefficient being Hilbert requires precisely \(S w\in D(V^{1/3})\), as follows from testing its exact component row on each finite geometry site. Contradiction unless \(f=0\).

The same proof works on the negative half-line, which avoids \(\phi=0\) and uses the same scalar differential uniqueness. No finite-support geometry assumption is made here. This is a no-output theorem for the actual *joint weak normalized mass coefficient*, not merely a conflict of domains of separately prescribed operators.

## 3. Finite Schmidt inputs with genuine stronger volume moment

Consider a genuine finite Schmidt vector \(F=\sum_{i=1}^r f_i\otimes\psi_i\) in the same comparison graph, with linearly independent nonzero geometry \(f_i\) and scalar \(\psi_i\) (take a minimal representation), \(\psi_i\in C_c^\infty((0,\infty))\), and \(f_i\in D(V^{2/3})\). The normalized \(T_0\) form values and weak \(T_1\) representatives are well-defined for each \(f_i\): first project the actual \(T_0\) action with dual scalar tests; then the preceding closure identity isolates \(T_1 f_i\) using the independent scalar factors \(\phi^2\psi_i\). The odd action on each \(V^{1/3} f_i\) is defined by the true weighted inverse theorem. Thus its complete weak even row has scalar coefficients in the finite space
\[
 \mathscr U=\operatorname{span}\{\psi_i,\phi^2\psi_i,\phi^4\psi_i:1\le i\le r\},
\]
whether or not the geometric even outputs individually belong to Hilbert space.

Assume the *joint* weak output is an original Hilbert vector. Project against any scalar \(\chi\in C_c^\infty((0,\infty))\cap\mathscr U^\perp\). Only the odd part survives and gives a Hilbert weak output of the true geometric odd coefficient on
\[
 f_\chi=\sum_i \langle\chi,D_\phi\psi_i\rangle f_i.
\]
By the stronger volume-moment hypothesis every such combination still lies in \(D(V^{2/3})\); the same actual weighted \(S\) obstruction forces \(f_\chi=0\). Geometry independence forces all these scalar pairings to vanish. Subtracting the finite smooth \(\mathscr U\)-projection from every compact scalar test preserves compact smoothness; hence \(D_\phi\psi_i\in\mathscr U\) for all \(i\). The vector of scalar functions now solves a finite homogeneous first-order ODE system \(D_\phi\Psi=(A_0+\phi^2 A_2+\phi^4 A_4)\Psi\) for constant matrices \(A_j\). Smooth coefficients on the full half-line and a zero common initial value outside their compact supports again imply \(\Psi=0\), contradiction.

This does not exclude finite Schmidt vectors lacking the stated common stronger volume moment (other than the already excluded simple tensors), nor a genuinely infinitely correlated dense weak operator domain. The needed positive construction must avoid the ordinary separated tensor-domain strategy, not just extend the geometry beyond finite volume. We do not infer that the normalized \(a\) cannot possess a nonseparated selfadjoint realization. The companion checks the actual noncanceling physical coefficient; the Hilbert row and scalar differential arguments are analytic.

