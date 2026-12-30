[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine odd MS normalized geometry: the weighted obstruction holds on the entire adjoint, and even entangled compact-scalar separate weak output fails

The actual odd gauge-invariant coefficient has a densely defined nonfinite literal operator, not ESA, and no literal operator-domain vectors with an additional positive volume moment. The normalized combined gauge-invariant mass uses the smaller outer exponent \(a=1/3\) rather than \(2/3\); ordinary finite-support or separated-scalar tests do not give its needed Hilbert operator. Here strengthen the true weighted obstruction to the **entire adjoint**, including any selfadjoint extension if one exists, and show that even an infinitely entangled compact-scalar input with the stated stronger volume moment cannot have the odd weak coefficient separately Hilbert-valued. The latter uses only the actual weak odd form and not an assumed literal derivative domain. The complete signed even+odd weak output might involve genuine cancellations between non-Hilbert terms; this result does not rule out such a joint domain.

## 1. The actual inverse-family test works against the whole adjoint

Keep the exact physical geometry \(Q=cJ_0\), \(\Lambda_0\), \(S=Q^{-1/2}\Lambda_0 Q^{-1/2}\) and \(V_n=V_*n\) of the earlier genuine odd proofs. Denote \(D=V^a\) for either \(a=1/3\) or \(a=2/3\); set \(A_a=D S D\) on its maximal literal ordered domain. The previous dense inverse construction applies to both exponents because the geometric parity constraint and its estimates are independent of the bounded injective \(D^{-1}\). Specifically, for finite geometry \(w\) with the true compatibility \(\ell(w)=0\), let \(h\in D(Q^{1/2})\) be its exact decaying parity inverse, satisfying
\[
 \overline{\Lambda_0}h=Q^{1/2}w,\qquad
 f_w=D^{-1}Q^{1/2}h,\qquad A_a f_w=Dw .
\]
Both factors are actual Hilbert vectors and the original endpoint is maintained. Let \(A_{\rm fin}\) be the restriction of \(A_a\) to the span of these finite-output, generally nonfinite-input vectors; this label denotes finite output, not finite geometric input. The actual density proof used the following specific approximation. For every true finite geometry test \(h_0\), take \(w_0=Q^{-1/2}\Lambda_0 h_0\in D(Q)\), with compatibility zero. There exist neutral finite \(\widetilde w_j\to w_0\) in the true \(Q\) graph, by the original graph core and one fixed finite compatibility correction. The exact inverse-Hardy graph estimate gives \(Q^{1/2}h_j\to Q^{1/2}h_0\), for their decaying parity inverses. Thus
\[
 f_j=D^{-1}Q^{1/2}h_j\in D(A_{\rm fin}),\quad
 A_{\rm fin} f_j=D\widetilde w_j,\quad
 f_j\to D^{-1}Q^{1/2}h_0 .
\]
Since the genuine \(Q\) form core has dense \(Q^{1/2}\) range, and \(D^{-1}\) is injective with dense range, \(A_{\rm fin}\) is densely defined and symmetric. No graph convergence of \(D\widetilde w_j\) is asserted; indeed that would generally fail for these density approximants. No assertion that \(A_{\rm fin}\) is a graph core for \(A_a\) is needed below.

Let \(f\in D(A_{\rm fin}^*)\cap D(V^{a+\alpha})\) for any \(\alpha>0\), and \(y=A_{\rm fin}^* f\in\mathscr H_{\rm grav}\). Thus \(Df\in D(V^\alpha)\) is an actual positive-moment vector. Use the adjoint testing identities on exactly the above sequence, with products moved only through actual domain factors:
\[
 \langle A_{\rm fin} f_j,f\rangle=\langle f_j,y\rangle,\qquad
 \langle \widetilde w_j,D f\rangle
       =\langle Q^{1/2}h_j,D^{-1}y\rangle .
\]
Unlike \(D\widetilde w_j\) itself, the two pairings converge by the established approximation, since \(Df\) is Hilbert and \(D^{-1}\) bounded. Put \(R=\overline{\Lambda_0Q^{-1/2}}\), the actual bounded operator. For finite \(h_0\), \(w_0=Q^{-1/2}\Lambda_0 h_0=R^*h_0\) by the genuine finite inverse-half domain and the true symmetric geometric row. Thus passage to the limit gives the exact identity
\[
 \langle h_0,R D f\rangle
       =\langle Q^{1/2}h_0,D^{-1}y\rangle
 \qquad\text{for every finite }h_0 .
\]
The finite \(h_0\)'s are a genuine \(Q^{1/2}\) graph core, so by its selfadjointness \(D^{-1}y\in D(Q^{1/2})\) and \(Q^{1/2}D^{-1}y=R D f\). The actual weighted \(S\) theorem for \(Df\in D(V^\alpha)\) gives \(Df\in D(Q^{-1/2})\) and identifies \(R Df=\Lambda_0 Q^{-1/2}D f\). Also \(Q^{-1/2}RDf=D^{-1}y\), by the exact injective \(Q^{1/2}\) spectral inverse. These imply
\[
 S Df=D^{-1}y\in D(V^a),
\]
which is impossible by the true weighted inverse-sandwich theorem for any nonzero \(Df\) with positive moment \(V^\alpha\). Thus
\[
 \boxed{\quad D(A_{\rm fin}^*)\cap D(V^{a+\alpha})=\{0\}
 \quad\text{for all }\alpha>0.\quad}
\]
In particular the same holds on \(D(A_a^*)\) since \(A_{\rm fin}\subset A_a\), and hence for the closure, every symmetric extension, and every selfadjoint extension of the actual literal \(A_a\) if one exists. This is stronger than the previous literal-domain no-positive-moment theorem: an unspecified extension cannot repair the extra volume-moment conflict. The proof never extrapolates density to a graph core for \(A_a\); it tests only the explicit true inverse family against its own entire adjoint.

## 2. Genuine inverse-half graph density for testing the odd weak form

To use these generally nonfinite test vectors in the actual odd weak form, we require genuine approximation for its comparison factors. The finite original geometry kets are a graph core of the actual \(Q^{-1/2}\). Indeed its exact dual Hahn spectral representation on \(\nu>0\) has weight \(\mu(\nu)=8\nu^3/\sinh(\pi\nu)\), and the inverse-half graph measure is
\[
 W_{\rm inv}(\nu)d\nu=(1+c^{-1}\nu^{-2})\mu(\nu)d\nu.
\]
This is integrable at zero and exponentially decaying at infinity, so the actual finite basis polynomials in \(\nu^2\) are in this graph. They are dense: if \(g\in L^2(W_{\rm inv}d\nu)\) is orthogonal to every polynomial in \(\nu^2\), the finite measure \(g W_{\rm inv}d\nu\) has an exponential moment of every rate below \(\pi/2\) by Cauchy–Schwarz. Extend it evenly to \(\mathbb R\). All even moments vanish by the hypothesis and all odd moments by parity. Its Fourier transform is analytic on a nonzero connected strip and has all derivatives zero at the origin, so vanishes identically; uniqueness of the Fourier transform of finite measures gives \(g=0\). Conjugating \(g\) if necessary corresponds to the inner product convention. Thus finite actual \(y_j\)'s approximate any \(y\in D(Q^{-1/2})\) in the inverse-half graph.

For one constructed actual \(f_w\in D(A_{\rm fin})\), put \(y=D f_w=Q^{1/2}h\) and choose such finite \(y_j\) approximating it. Then \(D^{-1}y_j\) are true finite geometry vectors and converge to \(f_w\) simultaneously in the three actual Hilbert graphs
\[
 f_w,\qquad D f_w,\qquad C'f_w,\quad C'=\overline{Q^{-1/2}D}.
\]
In fact \(Q^{-1/2}D(D^{-1}y_j)\to h\) in norm, so this equality identifies \(C'f_w=h\) for the actual comparison-map closure. This is the approximation needed to extend the original odd **weak tests**, not a claim that finite-volume vectors are an operator core for \(A_a\) (they are not even in its literal domain).

## 3. Entangled scalar-geometry input: separate odd weak Hilbert output forces the input to vanish on the stronger weighted graph

Use the genuine compact scalar profiles supported in one half-line away from zero, allowing an arbitrary entangled \(F(\phi)\) of scalar and geometry (not a finite Schmidt assumption). Take \(a=1/3\) for the normalized mass, although the argument applies to \(a=2/3\) as well. Assume \(F\) lies in the actual odd normalized comparison graph, so \(D F\) and \(D\pi_\phi F\) are full Hilbert vectors, and \(C'\phi F\) is the true closed comparison inverse-map value. Assume that \(F\) has compact scalar support in \((0,\infty)\) (the negative half-line is identical), and the stronger volume condition \(F\in L^2(d\phi;D(V^{a+\alpha}))\), any \(\alpha>0\) (in particular \(\alpha=1/3\) for the normalized coefficient and \(V^{2/3}\) moment). Since \(D^{-1}\) is bounded, \(F,\pi_\phi F\) are ordinary Hilbert-valued \(L^2\) functions. On this compact support \(\pi_\phi(\phi F)=\phi\pi_\phi F+iF\) as an ordinary Hilbert-valued weak derivative.

The original normalized odd coefficient's weak form, omitting its fixed nonzero constant only, is
\[
 \mathfrak o(g,F)=\tfrac12[
    \langle C'\phi g,R D\pi_\phi F\rangle
   +\langle R D\pi_\phi g,C'\phi F\rangle ] .
\]
This is exactly the earlier original symmetric scalar ordering on its comparison graph. In particular \(C'\phi F=Q^{-1/2}D\phi F\) in the actual tensor inverse domain: pair its closed comparison graph identity with the dense set \(Q^{1/2}h\otimes\chi\) for finite geometry \(h\) and compact smooth scalar \(\chi\). Since \(D\phi F\) is an actual Hilbert vector by bounded compact scalar support, the core identity extends by the whole \(Q^{1/2}\) graph; selfadjointness and injectivity identify the actual spectral inverse. This is not an assumption of an inverse applied to an arbitrary comparison weak distribution.

Suppose this separated odd **weak output** has a Hilbert representative \(G\):
\(\mathfrak o(g,F)=\langle g,G\rangle\) for all original finite-volume compact scalar tests \(g\). The equality also holds for \(g=f_w\otimes\chi\) where \(f_w\) is from the actual domain of \(A_{\rm fin}\) and \(\chi\) compact smooth. Indeed the finite test approximation of §2 gives convergence of both comparison factors \(C'\phi g\) and \(R D\pi_\phi g\), and of \(g\) itself, with this fixed scalar profile. Thus we can test the original weak form against these actual finite-output inverse vectors.

On these tests the two terms reduce to the genuine single geometric operator \(A_{\rm fin}\). For the first, \(R^* C'f_w=S D f_w\), and \(D S D f_w=A_{\rm fin} f_w\) on its actual literal domain, so move the genuine \(D\) to get
\[
 \langle C'\phi(f_w\otimes\chi),R D\pi_\phi F\rangle
 =\langle A_{\rm fin} f_w\otimes\phi\chi,\pi_\phi F\rangle .
\]
For the second, \(R D f_w\in D(Q^{-1/2})\) and \(Q^{-1/2}R D f_w=S D f_w\). Move this actual selfadjoint spectral inverse off \(D\phi F\), then the actual \(D\), obtaining
\[
 \langle R D\pi_\phi(f_w\otimes\chi),C'\phi F\rangle
 =\langle A_{\rm fin} f_w\otimes\pi_\phi\chi,\phi F\rangle
 =\langle A_{\rm fin} f_w\otimes\chi,\pi_\phi(\phi F)\rangle .
\]
The last equality is ordinary scalar Sobolev integration by parts. Their average is exactly
\[
 \boxed{\quad
 \langle A_{\rm fin} f_w\otimes\chi,D_\phi F\rangle
      =\langle f_w\otimes\chi,G\rangle,\qquad
 D_\phi=i(\phi\partial_\phi+1/2).
 \quad}
\]
There was no requirement that \(D_\phi F\) be in the literal geometric operator domain to obtain this identity.

The derivative \(D_\phi F\) is an ordinary Hilbert-valued \(L^2\) function by the assumed comparison graph and compact scalar support. For each fixed \(f_w\) the scalar distributional pairing above therefore gives the pointwise adjoint identity almost everywhere. The dense restriction's graph is separable as a subspace of \(\mathscr H_{\rm grav}\oplus\mathscr H_{\rm grav}\); take one countable graph-dense test family there and intersect the full-measure scalar sets. The identity extends to every test in \(D(A_{\rm fin})\) by graph norm continuity of these Hilbert pairings. By the actual adjoint definition, for almost every \(\phi\),
\[
 D_\phi F(\phi)\in D(A_{\rm fin}^*),\qquad
 A_{\rm fin}^*D_\phi F(\phi)=G(\phi).
\]
These identities give actual square integrability of the derivative in the **closed adjoint graph norm**, since both members are Hilbert-valued \(L^2\) functions. Measurability in the graph follows from the graph subspace and the pair of measurable functions.

Make the ordinary logarithmic scalar change \(x=\log\phi\) with unitary \(\widetilde F(x)=e^{x/2}F(e^x)\); \(D_\phi\) becomes \(i\partial_x\). Scalar support is now compact in \(x\), and the just proved derivative is \(L^2\) with values in the closed Hilbert graph \(D(A_{\rm fin}^*)\). Integrate that derivative in the graph by the Bochner primitive from a point outside the compact support on the real \(x\) line. Its Hilbert component agrees with the ordinary \(H^1\) representative \(\widetilde F\), since the ordinary derivative and initial zero agree. Hence \(\widetilde F(x)\in D(A_{\rm fin}^*)\) for almost every \(x\) (and its graph representative is continuous locally). The stronger volume condition supplies \(\widetilde F(x)\in D(V^{a+\alpha})\) almost everywhere. By §1, \(\widetilde F=0\) and \(F=0\).

Thus even a genuinely infinitely entangled input with this compact scalar and positive additional volume-moment condition cannot have a **separately Hilbert-valued weak odd coefficient**, in the actual comparison graph. For the normalized massive MS coefficient, any nonzero candidate domain with the stronger \(V^{2/3}\) moment and such scalar support must either allow genuine cancellations of non-Hilbert even and odd weak rows in the full combined operator, or leave this stronger comparison class. This is not a no-go for the full joint output: the key Hilbert representative \(G\) here is assumed for the odd weak form alone; from a Hilbert-valued combined even+odd form one cannot infer its existence. Nor do we exclude noncompact profiles where graph integration from an initial zero is not legitimate. The result closes a separate-term entangled route even using the entire adjoint, not the hoped-for fully joint physical spectrum.

## 4. A genuine fully joint necessary obstruction to scalar-multiplier domain invariance

The preceding entangled result assumed a separately Hilbert-valued odd row. A distinct consequence holds for the **complete joint normalized mass coefficient**, even allowing its physically important even/odd cancellations. Let \(q_a\) be the actual normalized combined scalar-geometry weak form of \(a_{\rm mass}\), with all the original even forms and the symmetrized odd form above (its fixed nonzero coefficient is denoted \(d\)). Assume \(F\) belongs to the normalized comparison graph and has a full joint Hilbert weak representative \(G_F\) on original finite tests. Let \(\chi\) be a real smooth compact scalar multiplier, and suppose \(\chi F\) also has a full joint Hilbert weak representative \(G_{\chi F}\). Multiplication by such a \(\chi\) preserves the comparison graph: the even geometric factors and scalar powers commute with it (including the closed combined inverse map whose finite-core identity then extends by its graph), while the only scalar derivative gains the bounded product-rule term \(i\chi' D F\). Suppose \(F\) has the stronger \(V^{a+\alpha}\) moment on the support of \(\chi'\), for some \(\alpha>0\). The product \(\phi\chi'F\) then has that stronger volume moment globally.

On original finite tests \(g\), every **even** term cancels exactly in
\[
 q_a(g,\chi F)-q_a(\chi g,F).
\]
The genuine even mass depends on \(\phi\) only by multiplication and on the actual geometric weak forms, so there is no scalar derivative in it. In the odd weak form just the two product-rule contributions remain (inner products linear in the second slot):
\[
 \frac{i d}{2}
  \left[\langle C'\phi g,R D\chi' F\rangle+
        \langle \chi' R D g,C'\phi F\rangle\right].
\]
The left side is genuinely represented by the Hilbert vector \(G_{\chi F}-\chi G_F\), even though the even and odd rows individually need not have Hilbert outputs. We now extend just the isolated **commutator** tests, not the complete even form, to \(g=f_w\otimes\xi\) with \(f_w\) in the explicitly constructed \(A_{\rm fin}\) domain and \(\xi\) compact scalar smooth. The same proven inverse-half and \(D\) graph test approximation from §2 is sufficient for these two odd-only expressions, since \(\chi'\) is bounded compact and the right is a Hilbert vector. Using \(R^* C'f_w=Q^{-1/2}R D f_w=S D f_w\) and its genuine final \(D\) domain as before, both terms give the same actual pairing. Hence the exact consequence is
\[
 i d\langle A_{\rm fin} f_w\otimes\xi,\phi\chi'F\rangle
   =\langle f_w\otimes\xi,G_{\chi F}-\chi G_F\rangle .
\]
Here \(C'\phi F=Q^{-1/2}D\phi F\) is used on the region of \(\chi'\); if necessary multiply the original normalized graph input by another smooth compact scalar cutoff equal to one on the region in question. Its closed comparison identity on fixed finite \(Q^{1/2}\) tests then supplies exactly the true local inverse domain as in §3. No scalar support assumption on \(F\) itself is needed in this commutator argument beyond the stated localized stronger moment. As in the preceding adjoint extraction, countable graph-dense geometric tests now show that \(\phi\chi'F\in D(A_{\rm fin}^*)\) almost everywhere, with its adjoint output given by the Hilbert representative of this exact difference. By the true weighted adjoint obstruction (§1), \(\phi\chi'F=0\). Thus
\[
 \boxed{\quad
 \chi F\ \text{and }F\text{ both have full joint Hilbert outputs
 on this graph}\quad\Longrightarrow\quad
 \chi'(\phi)F(\phi)=0\text{ a.e. on }\phi\ne0
 \quad}
\]
where the stated additional volume moment holds on the support of \(\chi'\).

Consequently no nonzero stronger-weight candidate domain of the **full joint normalized mass operator** in this comparison graph can be invariant under every ordinary smooth compact scalar multiplication. Indeed apply the conclusion to a countable choice of real smooth multipliers whose nonzero derivative regions cover each nonzero scalar half-line. If domain vectors have the stronger volume moment there, they are forced to vanish almost everywhere (the singleton \(\phi=0\) is null in the actual scalar Hilbert representation). This new obstruction is about truly entangled joint outputs and allows all even/odd cancellations before subtracting the two actual Hilbert weak equations. It does not assert that an arbitrary selfadjoint operator domain must have this multiplier invariance or stronger volume moment: a genuinely nonlocal correlated domain might fail it and still solve the combined constraint. It shows specifically why a conventional stronger-weight scalar-local core cannot be justified by the weak form even with joint cancellations.
