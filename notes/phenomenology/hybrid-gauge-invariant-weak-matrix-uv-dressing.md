[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original gauge-invariant massive MS weak background forms: exact one-matrix all-mode dressing and its unbounded spectral interface

For the original signed gauge-invariant Mukhanov–Sasaki constraint [arXiv:1503.03907v2, Eqs. (41)–(43), (58)–(61c)](https://arxiv.org/html/1503.03907v2), the existing joint-domain proof establishes its actual weak background forms (including the genuine even inverse and the symmetrized odd scalar coefficient), while its traditional finite-geometry test space has no nonzero joint Hilbert output even at finite mode cutoff. Here give the exact all-mode construction upon projecting **those actual weak forms** to a finite background span, including arbitrary noncommuting geometry/scalar matrices and nonzero odd coefficient. This differs from the longitudinal gauge construction: here one Hermitian mass matrix controls both pair and number corrections, so its entire ultraviolet oscillator can be diagonalized exactly. We also identify an unbounded-background spectral-interface theorem for the normalized perturbation part, conditional on a true selfadjoint realization of the combined normalized weak background coefficient. Neither background projection nor that conditional interface is a full joint signed operator on the original unbounded background.

## 1. Exact projected gauge-invariant source and its operator-valued subtraction

Use the actual weak forms of [the genuine joint domain theorem](hybrid-gauge-invariant-joint-signed-form-domain.md). In the twice-constraint normalization, let \(G_{\rm src}=\pi_\phi^2-H_b\), \(E_{\rm src}=\vartheta_e=d_e V^{2/3}\), and let \(J_{\rm src}\) denote the sum of the genuine even \(\vartheta_e^q\) form and actual symmetrized odd \(d_o V^{2/3}S V^{2/3}D_\phi\) form. These are the exact coefficients of \(Z=\sum(p_k^2+\omega_k^2q_k^2)\) and \(X=\sum q_k^2\) respectively. In particular \(J_{\rm src}\) includes \(-d_2 T^*T\), \(T=Q^{-1/2}H_b b\), and the true paired form of the odd inverse/derivative, not a bounded version of either inverse.

Let \(P\) be any finite-dimensional orthogonal projection onto a span of actual finite-volume scalar Schwartz vectors. Define finite Hermitian matrices by their genuine form entries:
\[
 G=P G_{\rm src}P,\qquad
 M=2P E_{\rm src}P>0,\qquad
 A=\tfrac12 P J_{\rm src}P .
\]
The notation for \(P J_{\rm src}P\) means the **weak form matrix** on this span; no assertion that each unprojected coefficient sends these vectors to a Hilbert vector is made. The already proved genuine form values are finite and Hermitian. \(M,A,G\) need not commute. No scalar parity restriction is necessary, because the odd term here is the actual symmetrized form. Freezing a scalar background or truncating before evaluating the inverse geometric form would instead change these matrices.

With vacuum normal ordering as explicitly chosen in the earlier weak form note, the exact bare mode identities are \(:Z:=2\sum\omega_k N_k\) and \(:X:=\sum (a_k^{\dagger2}+a_k^2+2N_k)/(2\omega_k)\). Retain all original free spectator modes at an interaction cutoff \(R\). The finite-background operator is precisely
\[
 C_R=G\otimes1+M\otimes H_0+
        A\otimes\sum_{\omega_k\le R}\omega_k^{-1}
              (a_k^{\dagger2}+a_k^2+2N_k).
\]
Both the number correction and the pair term contain the **same** combined gauge-invariant matrix \(A\), even with its odd contribution. The noncommuting necessary counterterm in the original compressed background normalization is
\[
 C_R^{\rm ren}=C_R+(A M^{-1}A)\sum_{\omega_k\le R}\omega_k^{-3}.
\]
This is a specified additional renormalization, not claimed already fixed by the source. It is the precise logarithmic term from the exact calculation below. Its uncompressed form need not equal a compression of \(J_{\rm src}M_{\rm src}^{-1}J_{\rm src}\), since the inverse/weak form domains and omitted background excursions are not interchangeable.

## 2. Exact dressing in the normalized finite background, including unstable low modes

Normalize by the positive bounded congruence \(M^{-1/2}\) and put \(a=M^{-1/2} A M^{-1/2}\). The normalized homogeneous \(g=M^{-1/2}GM^{-1/2}\) is bounded Hermitian, and the normalized perturbation is diagonal in the eigenbasis of the single Hermitian \(a\). On one of its eigenvalues \(\alpha\in\mathbb R\), the exact one-mode Hamiltonian is
\[
 \omega N+(\alpha/\omega)(a^\dagger{}^2+a^2+2N)
 =\tfrac12[p^2+(\omega^2+4\alpha)q^2]-\tfrac\omega2-\tfrac\alpha\omega .
\]
Thus the true \(\Omega_\omega^2=\omega^2+4\alpha\), including the number correction (the longitudinal-source pure leading-pair frequency would be different). On \(\omega>W\) large enough to make all these positive, the exact scalar squeeze changes the frequency to \(\Omega_\omega>0\). Its signed squeezing parameters satisfy \(r_\omega=\frac14\log(1+4\alpha/\omega^2)=O(\omega^{-2})\). Since \(\sum_\omega\omega^{-4}<\infty\) for the true real three-torus modes, the conditional Fock unitaries converge strongly with their adjoints, by the exact squeezed-vacuum overlap and finite-occupation density. No bare high Fock energy graph invariance of these squeezes is claimed.

The exact shifted vacuum energy is
\[
 e_{\alpha,\omega}=\tfrac12(\Omega_\omega-\omega-2\alpha/\omega)
       =-\frac{2\alpha^2}{\omega^2(\Omega_\omega+\omega+2\alpha/\omega)},
\]
by rationalizing the square. The counterterm after congruence is \(a^2\sum\omega^{-3}\), so
\[
 e_{\alpha,\omega}+\alpha^2/\omega^3
  =\frac{\alpha^2}{\omega^3}
     \frac{\Omega_\omega-\omega+2\alpha/\omega}
          {\Omega_\omega+\omega+2\alpha/\omega}
  =O_\alpha(\omega^{-5})
\]
at large \(\omega\), summable. Exact diagonalized high frequencies comparable to \(\omega\) give in the dressed frame the true high \(H_0\) graph and a finite scalar vacuum shift. There are only finitely many low modes, including any \(\Omega^2=0\) or \(\Omega^2<0\); their actual free-particle/inverted quadratic Schrödinger operators are selfadjoint on their usual closures of Schwartz: the inverted oscillator \((p^2-\Omega^2q^2)/2\) is the metaplectic image of \(\Omega(QP+PQ)/2\) with \(Q=(p+\Omega q)/\sqrt{2\Omega},\,P=(p-\Omega q)/\sqrt{2\Omega}\) and \([Q,P]=i\), so its two half-line log-coordinate dilation closures give the actual selfadjoint operator; the free-particle and stable oscillator cases are standard Fourier/Hermite closures. Their joint sum with the high oscillator number operator is the tensor spectral sum of strongly commuting factor operators, with the natural finite tensor graph core. This is a signed selfadjoint operator even where a low mode is inverted; no artificial positivity is imposed. For each finite cutoff the same low modes and all spectators are retained, and the dressed high coefficient/frequency/constant convergence on that core gives genuine strong resolvent convergence to the full diagonalized operator.

Taking the finite spectral direct sum over all \(\alpha\)'s includes every original background matrix eigenchannel. The bounded \(g\) becomes a bounded selfadjoint conjugated operator \(U_R^*g U_R\) with genuine strong convergence to \(U^*gU\) (conditional squeeze \(U_R,U\)). Adding it preserves selfadjointness and strong resolvent convergence by the common-core theorem; the high graph and finite low tensor dense cores can be used after dressing. Finally undo the bounded congruence by \(M^{1/2}\). The full renormalized operator on this finite actual background times the whole original Fock space is selfadjoint. One verifies the congruence's strong resolvent convergence, even without semiboundedness, using a common core of the limiting dressed operator and its graph approximation under \(U_R\): \(x_R=M^{-1/2}U_R x\) converges to \(x=M^{-1/2}U x\) and the original-scale outputs converge by bounded \(M^{1/2}\). On the dense range of the genuine limiting nonreal resolvent this graph approximation and the uniform selfadjoint resolvent bound imply strong resolvent convergence. No finite Fock or mode replacement and no simultaneous diagonalization of \(M,A,G\) are used.

## 3. Two actual spectral consequences at finite background — not the full constraint

If the finite normalized mass spectrum obeys \(\omega_{\min}^2+4\alpha>0\) for each \(\alpha\), the genuine renormalized dressed diagonal operator has compact resolvent: each channel is a stable positive frequency sum tending to infinity with its ordinary occupation counting, plus a finite energy shift. The finite direct sum and bounded conjugated \(g\) preserve compactness of the resolvent; the bounded invertible congruence preserves compactness of the graph embedding and hence compact resolvent. Thus the original renormalized finite-background *constraint* has discrete real spectrum in this genuinely stable case.

In the opposite case, suppose some actual eigenvalue \(\alpha\) has a genuine mode \(\omega_0\) with \(\omega_0^2+4\alpha<0\). Then the actual renormalized finite-background constraint has every real \(E\) in its essential spectrum, even when \(G,M,A\) do not commute. We detail the construction to avoid inferring essential spectrum merely from the leading bottom. In the dressed normalized frame the original spectral equation at real \(E\) is \(D_E x=0\), where \(D_E\) is the diagonal oscillator sum plus the bounded matrix operator \(B_E=U^*(g-E M^{-1})U\). Choose the unstable mode's own coordinate \(q\); the high squeeze cutoff is chosen above \(\omega_0\), so \(B_E\) acts independently of \(q\). In each eigenchannel of \(a\), its \(q\)-operator is
\[
 h_\alpha(q)=\tfrac12[-\partial_q^2+(\omega_0^2+4\alpha)q^2]
\]
with its constant included among the remaining oscillator energies. On the degenerate \(\alpha\) background block, the bounded diagonal-block \(B_{E,\alpha\alpha}\) may be included in the selfadjoint spectator operator (it acts on the same high squeeze in that degenerate block). Choose a normalized spectator graph-core vector \(v\) with residual at some real spectral point \(e\) as small as desired. For the inverted frequency \(\Omega=\sqrt{-(\omega_0^2+4\alpha)}>0\), there exist normalized smooth outgoing packets \(f(q)\) supported arbitrarily far out on \(q>0\) with \(\|(h_\alpha+e)f\|\to0\): take
\[
 q^{-1/2}\exp\{i[\Omega q^2/2-(e/\Omega)\log q]\}
\]
times a normalized smooth window in \(\log q\) of length tending to infinity, supported above \(\log R\). Direct derivative substitution leaves \(O(q^{-2})\) times this uncut profile, while the window derivative residual is \(O(1/L)\) in normalized norm for length \(L\). These are actual inverted oscillator Weyl packets.

The off-diagonal bounded \(B_{E,\lambda\alpha}\) to any *other* eigenchannel \(\lambda\ne\alpha\) produces \(f(q)B_{E,\lambda\alpha}v\). Correct it by adding
\[
 q^{-2}f(q)w_\lambda
 \quad\hbox{with}\quad
 w_\lambda\ \text{approximating}\ -
       B_{E,\lambda\alpha}v/[2(\lambda-\alpha)]
\]
in a genuine graph core of the spectator operator of that channel. This graph approximation is essential: the high-squeeze cross block need not preserve the free-energy graph. There are finitely many background eigenchannels, so choose these approximations fixed first. The actual potential difference \(2(\lambda-\alpha)q^2\) times the correction cancels the off-diagonal source up to the chosen norm approximation; all other terms (including derivatives of \(q^{-2}\), the fixed true spectator graph actions, and bounded off-diagonal outputs of the corrections) tend to zero in norm as \(R\to\infty\). In particular the derivative cross term is \(O(q^{-2}) f\) plus the vanishing smooth-window derivative term, since the leading WKB derivative grows only as \(q f\). The corrections themselves tend to zero in norm. First make the fixed spectator and graph-core residuals small, then choose \(R,L\) large, then take a diagonal sequence. This gives actual weakly escaping \(D_E\)-quasimodes with norm tending to one, all in its true dressed domain. Undo the fixed \(U,M^{-1/2}\): \(C^{\rm ren}-E\) of these genuine physical-scale vectors tends to zero because \(M^{1/2}\) is bounded, their norms are bounded below and they still escape weakly. The actual Weyl criterion proves \(\sigma_{\rm ess}(C^{\rm ren})=\mathbb R\). No inference of pure AC or of a zero physical density follows from this essential-spectrum result.

An actual unstable background span exists: the true weak even inverse coefficient has strictly negative \(\phi^4\) leading expectation for a fixed nonzero finite-volume profile and a large scalar translate; the real-profile odd expectation vanishes as established in the weak-domain theorem. The positive free \(M\) expectation is unchanged by this scalar translate. Thus a one-dimensional actual weak background span can give \(\alpha<-\omega_{\min}^2/4\). Any larger actual finite span containing that profile also has such a normalized negative Rayleigh value. These are precise finite-background spectral statements with all Fock modes, not a claim of the original full background spectrum.

## 4. Conditional unbounded background spectral interface, and what is still missing

The one-matrix structure gives a genuine partial unbounded-background construction **if** a true selfadjoint realization \(a\) of the normalized combined weak background coefficient can be supplied on the original homogeneous Hilbert space. No boundedness of that \(a\) would then be needed for the perturbation part: use its spectral decomposition \(a=\int\alpha\,dE_a(\alpha)\), and in each real fibre perform exactly the scalar all-mode construction in §2. The counterterm \(a^2\sum_{\omega_k\le R}\omega_k^{-3}\) is then fixed on the whole spectral decomposition. For any fixed real \(\alpha\), choose the stability threshold \(W(\alpha)\) as a measurable step function of \(|\alpha|\); it is finite on every fibre. The finite stable high squeeze, finite low inverted/critical oscillators and residual energy sum define a measurable selfadjoint scalar fibre (piecewise continuous parameters, common low Schwartz cores). Thus their direct integral is a genuine selfadjoint normalized *perturbation-only* operator. The finite mode-cutoff direct integrals converge strongly in resolvent: for each fixed \(\alpha\) this is the proved true scalar fibre convergence, and the universal selfadjoint nonreal resolvent bound gives dominated convergence for arbitrary direct-integral vectors. This is an unlimited background spectral range, without a uniform squeeze threshold or commuting unrelated coefficients.

What is **not** proved is the required selfadjoint realization of the actual normalized combined inverse/odd weak coefficient \(a\), nor selfadjointness after adding the unbounded original homogeneous constraint that does not commute with it. That sum is not covered by bounded perturbation as in finite background. Undoing the true unbounded free-coefficient congruence likewise requires genuine extra domain work. In particular the above construction cannot be inserted as the full signed operator, and no full physical spectrum or group averaging is asserted. It provides an exact spectral-interface target for that remaining difficult unbounded background problem, rather than a fit to finite Cayley data.
