[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The original full signed gauge-invariant Mukhanov–Sasaki constraint: joint weak-domain obstruction at finite UV and all-mode comparison-form construction

Continue the exact coefficient domain results [even](hybrid-gauge-invariant-massive-inverse-omega-threshold.md), [odd](hybrid-gauge-invariant-odd-omega-domain.md), and [literal separate-term common domain](hybrid-gauge-invariant-trivial-literal-common-domain.md) for the actual [arXiv:1503.03907v2, Eqs. (41)–(43),(58)–(61c)](https://arxiv.org/html/1503.03907v2#S5). We now address the *joint signed form* rather than requiring outputs of every independent product to exist first. There are two complementary results: even allowing true cancellations, every nonzero finite-volume scalar/Fock Schwartz input fails to have a Hilbert-valued output of the **complete finite-mode** constraint; nevertheless an actual weak all-mode signed form after an explicitly specified Fock normal ordering can be constructed on a dense common positive comparison-graph domain. This is not an assertion of a selfadjoint signed representative, a preferred renormalization prescription, or of the physical group-averaging density.

## 1. The actual signed constraint and its true finite-mode weak row

Use their positive \(\varepsilon=4\) gravitational semilattice, \(Q=\Omega_0^2=cJ_0\), \(H_b=\kappa Q-\mu V^2\phi^2\), \(\mu=3m^2/(4\pi G)>0\), \(b=[1/V]^{1/3}\), \(a=2/3\), \(S=Q^{-1/2}\Lambda_0 Q^{-1/2}\), \(\pi_\phi=i\partial_\phi\) in the convention of Eq. (59). In order not to introduce an extraneous normalization, write
\[
 \vartheta_e=d_e V^{2/3},\quad
 \vartheta_e^q=d_1 bH_b b-d_2 bH_b Q^{-1}H_b b+d_3V^{4/3}(1-d_4\phi^2),
\quad\vartheta_o=d_o\phi V^a S V^a
\]
with the positive actual constants
\[
 d_e=3l_0/(4\pi G),\ d_1=19(4\pi G)/(3l_0),\
 d_2=(4\pi G)/(3l_0)\,32\pi^2G^2\gamma^2,\ 
 d_3=3m^2/(4\pi G l_0),\
 d_4=8\pi G/3,\ d_o=4\sqrt{12\pi G}\gamma m^2/l_0 .
\]
These are exactly Eq. (61a–c). For any nonempty finite set \(\mathcal M\) of genuine real MS modes, in their ordinary oscillator representation let
\[
 X=\sum_{k\in\mathcal M}q_k^2,\quad
 Z=\sum_{k\in\mathcal M}(p_k^2+\omega_k^2 q_k^2),
\quad D_\phi=(\phi\pi_\phi+\pi_\phi\phi)/2=i(\phi\partial_\phi+1/2).
\]
Their signs from (41)–(43) give, after multiplying the whole constraint by two only,
\[
2\widetilde H_{\mathcal M}
=\pi_\phi^2-H_b+\vartheta_e Z+\vartheta_e^q X
+d_o V^a S V^a X D_\phi.
\]
In particular the sign of the nonlocal even positive-form component is negative in this signed source. The same reasoning below applies if each oscillator quadratic is vacuum normal ordered, so that \(X\) is replaced by its real multiplication \(X-\sum(2\omega_k)^{-1}\), and \(Z\) loses its scalar vacuum constants. These prescriptions coincide on pair terms; neither removes the actual nonlocal homogeneous factor.

Take the dense test space \(\mathscr D_{\mathcal M}\) of finite-volume support with Schwartz coefficients in all scalar and finite oscillator configuration coordinates. For the nonlocal even term, use the ordinary original form \(T^*T\), \(T=Q^{-1/2}H_b b\) on finite inputs, whose closure was proved in the even packet. For the odd term, use the genuine already defined central sandwich \(S\) inside the two volume factors and symmetric scalar differential form against finite tests. Every pairing between two such finite tests is well-defined; this does not assert an operator value. Define a joint weak row by these pairings, with precisely the coefficients and sign in the displayed actual signed constraint. Any genuine Hilbert vector representing the full row must give these same component pairings against every single-site Schwartz test.

For \(f\in\mathscr D_{\mathcal M}\) the true finite geometry source \(y=H_b b f\) has exact threshold charge \(q_y(\phi,q)=\sum h_n y_n(\phi,q)/\sqrt n\), as in the even packet. Beyond its finite support the even inverse form's output component, up to a fixed nonzero constant, is
\[
 B_n = \frac{b_n V_n^2}{\sqrt n}\,\phi^2 X q_y .
\]
This follows from the genuine Green row \(g_n=2q_y/(c\sqrt n)\), actual \(Qg=0\) there, and multiplication by the massive term of \(H_b\) on that row. It remains the forced component even when there is no separate Hilbert output. If \(\phi^2 Xq_y\) is nonzero, its scalar/Fock \(L^2\) norm is a strictly positive constant, whilst \(b_n V_n^2/\sqrt n\asymp n^{7/6}\).

The joint odd term's weak row is \(d_o V_n^a w_n\) where
\[
 w=S\,V^a X D_\phi f.
\]
The input here is again finite-volume support Schwartz. By the genuine central-sandwich bound on \(D(Q^{-1/2})\), \(w\) is an actual Hilbert vector in the full scalar/Fock tensor product. Indeed the finite geometry inverse-half moment estimate extends componentwise to all \(L^2\) scalar/Fock coefficients and \(S=R^*Q^{-1/2}\) with \(\|R\|\le2\). Thus \(\|d_o V_n^a w_n\|\le C_f n^{2/3}\) uniformly in \(n\). Every other term of the complete joint weak row has finite volume support, even after the actual scalar/Fock differential operators. If \(B_n\ne0\) as above, the \(n^{7/6}\) even growth is strictly dominant over the \(n^{2/3}\) odd bound. Hence their *actual sum* cannot be a Hilbert vector. The two powers differ by \(1/2\); the conclusion does not require an asymptotic of the final odd tail itself. Since \(X\) is multiplication by the nonzero polynomial \(\sum q_k^2\) (or the same polynomial minus a constant), it has no \(L^2\) kernel; \(\phi^2\) has none either. Consequently every putative full Hilbert output from this test space requires \(q_y=0\).

If \(q_y=0\), the genuine inverse \(Q^{-1}y\) has exactly finite support and Schwartz coefficients, by the even result, so the *entire even row* and all remaining local pieces now have finite support. A full Hilbert output would then require the odd row \(V^a w\) itself to be Hilbert. At almost every fixed scalar/oscillator coordinate \((\phi,q)\), the central \(S\) input \(V^a X D_\phi f\) is a finite geometry vector; if it is nonzero then its \(S\) output has no positive volume power by the exact odd-domain theorem. By Tonelli, the joint requirement therefore forces \(X D_\phi f=0\) almost everywhere. The polynomial \(X\) has no kernel, and neither does the actual scalar dilation: its zero distributional solution on each half-line is a multiple of \(|\phi|^{-1/2}\), which is not square integrable unless zero. In the stated Schwartz space this follows immediately also from the ordinary differential equation and continuity at zero. Thus \(f=0\).

**Actual weak-to-Hilbert finite-mode conclusion:** for every nonempty genuine finite MS mode set, the complete joint signed weak row has no nonzero Hilbert-valued output on \(\mathscr D_{\mathcal M}\). This is stronger than the separate literal-product obstruction: even direct component cancellation of the complete original source cannot make this traditional finite-volume test space an operator core. It arises already at finite UV, independent of the infinite Fock divergence. It does not rule out a form-defined representative with a different, nonfinite operator domain.

## 2. Explicit common all-mode weak form after vacuum normal ordering

The source paper selects the ordinary frequency Fock representation within the unitary-equivalence class but leaves regularization/selfadjoint realization to further work (§5.1–5.2). For a definite all-mode form make the explicit additional standard choice of vacuum normal ordering in that ordinary frequency representation. We do not claim the primary paper fixes this choice, or that the resulting form is the unique physical constraint. There is no UV cutoff in the following construction.

Let \(\mathcal F\) be the full original symmetric Fock space of independent real torus modes, frequencies \(\omega_k>0\). The genuine three-dimensional mode counting has \(O(j^2)\) modes per integer radial shell and a positive minimum frequency. Therefore for any \(\epsilon>0\),
\[
 H_{1+\epsilon}=\sum_k \omega_k^{1+\epsilon} N_k,\qquad
 \sum_k\omega_k^{-3-\epsilon}<\infty .
\]
Here \(H_{1+\epsilon}\) is a positive comparison energy, not a new physical Hamiltonian. Write \(Y=D((1+H_{1+\epsilon})^{1/2})\) with its graph norm, also with an arbitrary spectator homogeneous Hilbert factor. For the actual normal ordered \(\sum:q_k^2:\), define its sesquilinear form by
\[
 \mathfrak B(F,G)=\frac12\sum_k\frac1{\omega_k}
 \big(\langle a_k^\dagger F,a_kG\rangle+
      \langle a_k F,a_k^\dagger G\rangle+
      2\langle a_k F,a_kG\rangle\big).
\]
Indeed \(:q_k^2:=(a_k^2+a_k^{\dagger2}+2N_k)/(2\omega_k)\). The crucial gauge-invariant MS mass/odd coefficients multiply this *same* actual configuration quadratic; its pair term has \(1/\omega_k\), not a faster UV power. For \(F,G\in Y\), the Cauchy estimate
\[
 \sum_k\frac{\|a_k^\dagger F\|\|a_k G\|}{\omega_k}
 \le
 \Big(\sum_k\omega_k^{-3-\epsilon}\|a_k^\dagger F\|^2\Big)^{1/2}
 \Big(\sum_k\omega_k^{1+\epsilon}\|a_k G\|^2\Big)^{1/2}
 \le C_\epsilon\|F\|_Y\|G\|_Y
\]
uses \(\|a_k^\dagger F\|^2=\|a_k F\|^2+\|F\|^2\), the frequency minimum, and the convergent genuine lattice sum. The transposed term and the number term have the same bound. Thus \(\mathfrak B\) is an absolutely convergent symmetric form on this domain, including its homogeneous spectator.

We next give a common dense positive comparison graph for the **actual** homogeneous factors. Denote the homogeneous geometric-scalar Hilbert space by \(\mathcal H_b\) and
\[
 C=\overline{Q^{-1/2}V^a},\qquad R=\overline{\Lambda_0 Q^{-1/2}}\ {\rm bounded},
 \qquad T=\overline{Q^{-1/2}H_b b}
\]
where the first closure is from the finite geometry core. Its closability is direct: testing against \(Q^{1/2}h\) with \(h\) finite gives the pairing \(\langle f,V^a h\rangle\), a bounded functional for each test. The tests are dense by the original injective geometric form core. \(T\) is the earlier genuine closed homogeneous scalar-geometric source map.

Use the following actual closed comparison maps on \(\mathcal H_b\):
\[
 I,\ \pi_\phi,\ \sqrt Q,\ V\phi,\ V^{1/3},\
 \sqrt Q\,b,\ V\phi b,\ T,\ V^a,\ V^a\phi,\
 C\phi,\ V^a\pi_\phi .
\]
Here the closed \(C\phi\) is the maximal direct-integral product of separate scalar multiplication and the closed geometry map, and \(V^a\pi_\phi\) the strongly commuting volume/scalar Fourier product. Multiplication maps are closed, and \(\sqrt Q\,b\) is closed because \(b\) is bounded diagonal and \(\sqrt Q\) closed. All the maps contain the true finite-volume scalar Schwartz domain; the exact inverse threshold results, not a bounded replacement for \(Q^{-1/2}\), ensure this for \(T,C\). Tensor each map \(G\) with the closure of \((1+H_{1+\epsilon})^{1/2}\) on the separate Fock factor, defining the product in the diagonal occupation representation, so it is a closed operator \(G\otimes(1+H_{1+\epsilon})^{1/2}\). Intersect their domains and equip the intersection with the norm given by the squared sum of these finitely many graph map norms. It is complete by their closedness, and dense in the original full Hilbert space, since it contains every finite-volume scalar Schwartz input tensored with finite mode/occupation Fock vectors. If desired, take their comparison-norm closure, still complete and Hilbert-dense; this avoids assuming those tests are a core of the entire intersection.

On this common domain the actual free signed homogeneous form is
\[
 \langle\pi_\phi f,\pi_\phi g\rangle-\kappa\langle\sqrt Q f,\sqrt Q g\rangle
 +\mu\langle V\phi f,V\phi g\rangle,
\]
and the true normal ordered oscillator free form is \(2d_e\sum_k\omega_k\langle a_k V^{1/3}f,a_k V^{1/3}g\rangle\). The latter converges absolutely by the stronger positive Fock comparison norm. The complete even MS form is exactly
\[
 d_1\big[\kappa\mathfrak B(\sqrt Q b f,\sqrt Q b g)-\mu\mathfrak B(V\phi b f,V\phi b g)\big]
 -d_2\mathfrak B(T f,T g)
 +d_3\big[\mathfrak B(V^a f,V^a g)-d_4\mathfrak B(V^a\phi f,V^a\phi g)\big].
\]
For the odd form, since \(S=R^*Q^{-1/2}\) and is symmetric on its true domain, the ordering (43) is represented exactly by
\[
 (d_o/2)\big[\mathfrak B(C\phi f,R V^a\pi_\phi g)
              +\mathfrak B(R V^a\pi_\phi f,C\phi g)\big].
\]
Only the \(\phi\)-side inverse map is required in this **form** factorization, while \(R\) on the \(\pi_\phi\) side is truly bounded. For finite tests these expressions coincide with the weak row of §1 and the ordinary mode coefficients (41)–(43) after vacuum normal ordering, by the exact factor identities and the genuine symmetric ordering. Every term extends continuously in the common comparison norm by the above Fock estimate and ordinary Hilbert Cauchy. Thus their signed sum gives a well-defined, symmetric actual all-mode weak form on a dense complete comparison-graph domain. No UV finite approximation is substituted for its definition.

This establishes a natural positive comparison graph supporting the original signed weak form. It **does not** give semiboundedness or the indefinite representation-theorem hypothesis needed for a closed selfadjoint signed operator in the original Hilbert norm. In particular the positive comparison operator associated to the graph norm is not the physical constraint. The exact finite-mode weak-row obstruction in §1 precludes assigning every comparison-core test a Hilbert-valued signed output. Resolvent existence and uniqueness must still be shown on a genuinely different operator domain.

## 3. Why ordinary Fock free-energy form control alone really fails for this original coefficient

For a fixed real single-volume homogeneous factor with a real scalar Schwartz profile localized at large nonzero \(\phi\), the odd expectation vanishes: \(\Lambda_0\) and \(S\) are imaginary antisymmetric on real finite geometry vectors, and the product test separates the real geometry and scalar factors. The genuine even mass form expectation is nonzero for such a profile: its leading \(\phi^4\) term is \(-d_2\mu^2\|\smash{Q^{-1/2}V^2 b f_{\rm grav}}\|^2\int\phi^4|\psi|^2d\phi\), with strictly negative coefficient by injectivity and nonzero input. Other even terms have degree at most two in \(\phi\). A sufficiently large scalar translate therefore yields a fixed normalized homogeneous test with a nonzero real pair coefficient \(\beta\), and positive free coefficient \(\alpha=\langle\vartheta_e\rangle\). This uses the actual gauge-invariant inverse term's finite form value, not an independently chosen frozen mass.

On product tests with that fixed factor, consider the exact Fock vacuum \(\Omega\) perturbed by a two-quanta vector
\[
 v_K=(\log K)^{-1/2}\sum_{\omega_*\le\omega_k\le K}
       \omega_k^{-2}|2_k\rangle
\]
for large \(K\), and choose its sign according to \(\beta\). It has \(\|v_K\|\to0\) because the genuine lattice sum \(\sum\omega^{-4}<\infty\), while its ordinary free energy \(\langle v_K,H_1 v_K\rangle\) stays bounded since \(\sum_{\omega_k\le K}\omega_k^{-3}\asymp\log K\) for the three-dimensional torus; the standard radial shell bound and cubes inside/outside balls give this logarithmic estimate also on independent real modes. The vacuum–two-quanta matrix element of the pair part of \(\mathfrak B\) grows as a nonzero constant times \(\sqrt{\log K}\), because each is \(\sqrt2/(2\omega_k)\). The number term between \(v_K\)'s is \(O(1/\log K)\) and its pair term there vanishes by total particle number. Normalizing \(\Omega\pm v_K\) changes none of these conclusions. Hence the actual unrenormalized normal ordered complete signed form on these product tests takes arbitrarily large opposite values with bounded ordinary Fock free-energy graph norm and Hilbert limit equal to the vacuum. A direct use of the ordinary free-energy form to control this actual coupled pair source is therefore invalid. This is additional to, not a substitute for, the finite-UV geometric-domain obstruction.

A stronger comparison form domain as in §2 does exist. A physical operator with a suitable UV dressing or joint counterterm, as well as its spectral density at zero and physical inner product, is still to be constructed. The Lean companion verifies the exact joint-tail exponent comparison, normal ordered quadratic coefficients, and symmetric scalar algebra. The full operator-domain obstruction, weak all-mode form estimates and genuine torus-shell comparison are analytic.
