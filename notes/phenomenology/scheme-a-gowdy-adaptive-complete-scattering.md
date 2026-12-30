[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy: complete interacting scattering, also in the genuine square-root physical clock

The original all-mode signed scheme-A \(K=K_s\), \(s=|S|>0\), now has actual adaptive Mourre \(C^2(\mathcal A)\) estimates on every compact energy band, and no singular continuous spectrum; see [the adaptive conjugate proof](scheme-a-gowdy-adaptive-mourre-spectrum.md). The previous finite-channel/Cook wave-operator results did not prove completeness: infinitely many growing Fock energies could in principle escape the fixed-occupation channels. Here use the original interaction's actual two-sided smooth factorization, the true untruncated weighted Fock graph bound, and the exact complete volume current to obtain full, ordinary incoming and outgoing wave operators, complete onto the entire original absolutely continuous subspace. Also construct complete wave operators directly in the genuine nonlinear regular physical clock, rather than assuming an unrestricted invariance principle.

## 1. Original interacting and unmodified free-channel operators, common domains

Fix any actual \(s>0\). Write \(K^{(0)}\) for the actual decoupled channel operator (not a finite Fock or volume restriction):
\[
 (K^{(0)}f)_n=a_n f_{n+1}+a_{n-1}f_{n-1}+(A_nH_0+c_s)f_n,\qquad
 K=K^{(0)}+V,\quad V_n=B_nH_{\rm int},\quad x=n+1.
\]
All coefficients are those of the original [scheme-A operator, arXiv:1005.5654](https://arxiv.org/html/1005.5654), with exactly its \(B_n=O(x^{-2/3})\ge0\) and the already verified \(A_n\asymp x^{2/3}\), \(a_n\asymp x\). In \(K^{(0)}\) all free modes are retained. It is essentially selfadjoint on the original finite-volume, finite-occupation domain by the scalar Jacobi Carleman test in each occupation channel, followed by the countable orthogonal direct sum. The original proof that
\[
 \|x^{-1/3}H_0f\|\le C(\|K f\|+\|f\|)
\]
works equally for \(K^{(0)}\) by setting \(B_n=0\). As \(\|H_{\rm int}u\|\le C(\|H_0u\|+\|u\|)\), the actual multiplication/onsite action \(V\) on the finite core has
\[
 \|Vf\|\le C(\|x^{-1/3}H_0 f\|+\|f\|),
 \quad
 \|1_{x>N}Vf\|\le C N^{-1/3}(\|x^{-1/3}H_0 f\|+\|f\|).
\]
Extend on each closed graph by the graph core. The actual onsite row identifies the extensions with the genuine \(V_n f_n\), not a new form ordering. Approximate \(f\in D(K)\) by common core vectors in the \(K\)-graph; \(K^{(0)}f_j=Kf_j-Vf_j\) converges, so closedness gives \(f\in D(K^{(0)})\). Reverse the argument to get \(D(K^{(0)})\subset D(K)\). Thus
\[
 D(K)=D(K^{(0)}),\qquad K-K^{(0)}=V
\]
on that genuine domain. This uses neither relative smallness at the first sites nor a false \(H_0H_{\rm int}\) product.

For a nonreal \(z\), denote the actual resolvents by \(R(z),R^{(0)}(z)\). At each fixed site \(n\), \(E_nR(z)\) is compact: the original graph bound gives a bounded \(H_0 E_nR(z)\), and \(H_0\) has compact resolvent in the true complete balanced Fock space. Thus \(R(z)E_n^*\) is compact by adjunction (with \(\bar z\) in the preceding statement). The same applies to \(K^{(0)}\). From the tail bound, \(1_{x>N}V R^{(0)}(z)=O(N^{-1/3})\) in norm. In the exact resolvent identity
\[
 R(z)-R^{(0)}(z)=-R(z)V R^{(0)}(z),
\]
the finite-site part is compact: each term is \(R(z)E_n^*\) times the bounded local graph map \(E_nV R^{(0)}(z)\). The tail goes to zero in norm. Consequently the true resolvent difference is compact, and hence
\[
 f(K)-f(K^{(0)})\ \text{is compact for every } f\in C_0(\mathbb R).
\]
The last statement follows by the resolvent algebra and uniform approximation, not by an assertion that the full interacting resolvent difference is trace class.

## 2. Actual all-mode smooth factorization

The original \(H_{\rm int}\) is genuinely bounded as a sesquilinear form in the \(H_0+1\) square-root graph. For the positive mode \(m\), the pair creation/annihilation summands have coefficient \(1/m\). For example on the finite occupation domain,
\[
 \sum_{m>0}m^{-1}|\langle a_m u,a_{-m}^\dagger v\rangle|
 \le
 \Big(\sum m\|a_m u\|^2\Big)^{1/2}
 \Big(\sum m^{-3}\|a_{-m}^\dagger v\|^2\Big)^{1/2}
 \le C\|(H_0+1)^{1/2}u\|\|(H_0+1)^{1/2}v\|.
\]
The second bound uses the actual free energy on the two signs and \(\sum m^{-3}<\infty\); it avoids the divergent vacuum estimate \(\sum m^{-1}\). The other pair form follows by adjunction; the diagonal \(m^{-1}N\) is bounded in the same graph. Thus the original operator form has the exact bounded selfadjoint middle factor
\[
 S_F=(H_0+1)^{-1/2}H_{\rm int}(H_0+1)^{-1/2}
\]
where this notation denotes the bounded form representation. Extend it identically at every site, \(S=1\otimes S_F\). Define the genuinely unbounded positive multiplication
\[
 G_n=B_n^{1/2}(H_0+1)^{1/2}.
\]
Then the exact original interaction satisfies \(\langle f,Vg\rangle=\langle Gf,S Gg\rangle\) on \(D(K)=D(K^{(0)})\). This is an equality of the true pairing there; no assumption \(Gf\in D(G)\) after inserting \(S\) is necessary. The original weighted graph estimates give
\[
 \|x^{-1/6}(H_0+1)^{1/2}\chi(K)\|<\infty
\]
for every compactly supported smooth \(\chi\), by the square-root estimate for the actual commuting positive multiplier \(x^{-1/3}(H_0+1)\). The same is true for \(K^{(0)}\). Since \(G\) is bounded by \(C x^{-1/6} [x^{-1/6}(H_0+1)^{1/2}]\) as a multiplication, this controls both the true local form and an extra decaying volume power.

## 3. Correct order of the adaptive LAP weight and actual interaction smoothness

Let \(\mathcal A=(wJ_v+J_vw)/2\) be exactly the adaptive conjugate from the preceding note. It is identical for \(K\) and \(K^{(0)}\), because neither original onsite term contributes to \(J_v=i[K,1+\log x]\). It is a finite-neighbor Jacobi operator with coefficients diagonal in true \(H_0\), bounded by \(C(1+\log x)\). The adaptive \(C^2\), strict Mourre estimate modulo compact, compact-band point finiteness and limiting absorption principle all apply equally to the decoupled operator: their proofs only drop the true \(B_n H_{\rm int}\) commutators and retain the same original weighted graph bound. For both operators, on every compact subinterval avoiding their actual eigenvalues, \(W=\langle\mathcal A\rangle^{-1}\) is locally smooth. Explicitly if \(P_I\) is a smaller band inside such an interval,
\[
 \int_\mathbb R \|W e^{-itK}P_I f\|^2dt\le C_I\|f\|^2.
\]
This is the standard Kato smoothness consequence of the proved sandwiched resolvent bound \(W(K-\lambda-i\eta)^{-1}W\) (bounded density of \(WE_K(d\lambda)W\); spectral representation/Plancherel). The corresponding statement for \(K^{(0)}\) follows by the same proof.

To apply this to the **true** \(G\), the order of the weight is critical. We need \(G\chi(K)\langle\mathcal A\rangle\) bounded, not just \(\mathcal A G\chi(K)\) bounded. First
\[
 G\mathcal A\chi(K):\mathscr H\longrightarrow\mathscr H
\]
has a bounded graph extension: the neighboring shift coefficients commute with \(H_0\), and one factor \(x^{-1/6}\) absorbs every \(1+\log x\) growth, leaving the proved \(x^{-1/6}(H_0+1)^{1/2}\chi(K)\) bounded. The ratio of neighboring \(x\)'s is at most two. No upper bound on Fock occupancy is imposed.

Next \([\chi(K),\mathcal A]\) is bounded as a map from \(\mathscr H\) into the genuine \(D(K)\) graph. Use the almost-analytic functional calculus for compact smooth \(\chi\) and the actual first graph commutator \(C=i[K,\mathcal A]\) of the prior proof. Up to the harmless conventional factors of \(i\), its commutator integrand is \(R(z) C R(z)\). On the compact real support of the almost-analytic extension, each factor
\[
 \|K R(z)\|+\|C R(z)\|\le C(1+|\Im z|^{-1})
\]
is bounded with precisely this order, using the true \(K\)-graph bound on \(C\). Thus multiplying the integrand on the left by \(K\) costs at most \(C(1+|\Im z|^{-2})\), integrable against an almost-analytic extension of sufficiently high order. Since the resolvents are \(C^1(\mathcal A)\), this identifies the actual bounded graph commutator of \(\chi(K)\), and the usual closed-graph integral is valid. The true \(G\) is \(K\)-graph bounded by §2. For \(f\in D(\mathcal A)\), \(\chi(K)f\in D(\mathcal A)\) by its \(C^1\) property, and
\[
 G\chi(K)\mathcal A f
   =G\mathcal A\chi(K) f+G[\chi(K),\mathcal A]f
\]
is therefore bounded in the ordinary Hilbert norm. This establishes the required right-weight statement
\[
 \boxed{\quad G\chi(K)\langle\mathcal A\rangle\ \text{bounded},\qquad
 G\chi(K^{(0)})\langle\mathcal A\rangle\ \text{bounded}.\quad}
\]
For the first inference use the bounded multipliers \(\langle\mathcal A\rangle^{-1}\) and \(\mathcal A\langle\mathcal A\rangle^{-1}\) to bound the corresponding adjoint graph, or equivalently write \(\langle\mathcal A\rangle=U_0+\mathcal A U_1\) with \(U_0=\langle\mathcal A\rangle^{-1}\), \(U_1=\mathcal A\langle\mathcal A\rangle^{-1}\). This proves boundedness with no commutative approximation.

Choose \(\chi\) compactly supported inside a strict Mourre interval; choose a larger compact band \(I\) still in that interval with \(\chi=0\) outside \(I\). Then \(G\chi(K)= [G\chi(K)\langle\mathcal A\rangle] W P_I\) on the actual Hilbert space. Therefore
\[
 \int_\mathbb R \|G\chi(K)e^{-itK}f\|^2dt\le C_\chi\|f\|^2.
\]
The identical argument proves genuine \(G\chi(K^{(0)})\) smoothness. Thus even arbitrarily high paired excitations are included in the same local estimate, rather than a fixed finite occupation comparison.

## 4. Complete original lapse-parameter scattering by actual local Duhamel

Let \(\chi,\chi_0\) be two compact smooth spectral cutoffs supported in a compact interval avoiding the point spectra of both \(K\) and \(K^{(0)}\), on a strict Mourre interval of each. For any \(f,g\), differentiate the weak local comparison
\[
 T_t=e^{itK}\chi(K)\chi_0(K^{(0)})e^{-itK^{(0)}}.
\]
Its derivative pairing is \(i\langle G\chi(K)e^{-itK}g, S\,G\chi_0(K^{(0)})e^{-itK^{(0)}}f\rangle\) for real cutoffs, after using the common true domain and §2. This differentiation is justified on all Hilbert vectors because the compact spectral cutoffs give bounded generator actions. For \(u>t>0\) the exact weak Duhamel identity and Cauchy–Schwarz give
\[
 \|(T_u-T_t)f\|
 \le C_\chi\|S\|
   \left(\int_t^u
     \|G\chi_0(K^{(0)})e^{-irK^{(0)}}f\|^2dr\right)^{1/2}.
\]
Indeed the first time-integrated norm is bounded uniformly over all unit \(g\) by the actual smooth estimate. The second is an integrable true tail, so the expression tends to zero as \(t,u\to+\infty\); the negative-time bound follows identically. Hence both strong local wave limits exist.

Take \(f\) whose free absolutely continuous spectral support is in a smaller compact subinterval on which both cutoffs equal one. Then
\[
 (1-\chi(K))e^{-itK^{(0)}}f
       =[\chi(K^{(0)})-\chi(K)]e^{-itK^{(0)}}f\longrightarrow 0
\]
in norm as \(t\to\pm\infty\). The true compact difference was proved in §1. Absolute continuity gives weak decay by Riemann–Lebesgue, which every compact operator maps to norm decay. Thus the true unmodified strong limits \(e^{itK}e^{-itK^{(0)}}f\) exist; their norm equals that of \(f\). The same reasoning applies interchanging \(K,K^{(0)}\).

The excluded point energies form a locally finite, hence countable, set on each side by the actual adaptive theorem. Both operators have no singular continuous sector. Consequently the span of these smaller compact subinterval AC vectors is dense in each full AC space; smooth cutoffs approximate their spectral mass and no AC mass is supported on the omitted countable set. The unitary comparison extends each strong limit by uniform boundedness to the full AC domain. The resulting isometries
\[
 \Omega_\pm(K,K^{(0)})=
  s\!-\!\lim_{t\to\pm\infty}
     e^{itK}e^{-itK^{(0)}}P_{\rm ac}(K^{(0)})
\]
intertwine the original spectral measures by the standard time-shift identity and spectral calculus, and therefore map into the actual AC space of \(K\). Reversed limits \(\Omega_\pm(K^{(0)},K)\) exist by the identical argument and take the full interacting AC space into the free AC space. They are inverse on their AC domains: for \(g\in\mathscr H_{\rm ac}(K)\), the limit \(f=\Omega_\pm(K^{(0)},K)g\) has \(\|e^{itK}e^{-itK^{(0)}}f-g\|\to0\) by unitarity and the reversed limit; reverse the same argument on the free domain. In particular
\[
 \boxed{\quad \operatorname{Ran}\Omega_\pm(K,K^{(0)})
   =\mathscr H_{\rm ac}(K).\quad}
\]
This is actual asymptotic completeness onto the original complete absolutely continuous coupled geometry/Fock space at every \(s>0\); it does not classify or rule out the finite-multiplicity point eigenstates. The free operator is the orthogonal sum of its **actual scalar occupation channels**, so this result rules out additional hidden continuous channels unrelated to those free channels. Since the same adaptive theorem excludes singular continuous spectrum, the remaining orthogonal complement, if any, is precisely the original point spectrum. No countable free-channel summation is interchanged with an uncontrolled late-time limit: the two actual full-Fock smooth estimates are proved first.

## 5. Complete scattering in the genuine nonlinear physical clock (no unproved invariance principle)

The regular negative-constraint-energy subspace has the original positive-frequency physical generator
\[
 H=\sqrt{-2\gamma^2 K}\quad(K<0),\qquad
 H^{(0)}=\sqrt{-2\gamma^2 K^{(0)}}\quad(K^{(0)}<0).
\]
The operators act on their respective negative spectral Hilbert spaces. Fix cutoffs \(\chi,\chi_0\) as above with compact supports strictly inside \((-\infty,0)\), away from the actual point energies. On each such band the actual map \(\lambda\mapsto\sqrt{-2\gamma^2\lambda}\) is a smooth diffeomorphism, with nonzero derivative bounded above and below in absolute value. The proved \(G\chi(K)\) smooth time norm transfers to the same measurement with \(e^{-itH}\); likewise \(G\chi_0(K^{(0)})\) with \(H^{(0)}\). To see this explicitly, the vector-valued spectral Fourier transform for \(G\chi(K)e^{-itK}f\) has a square integrable density by Plancherel, supported on the cutoff band. Push it forward by the indicated smooth bijection: its square norm is multiplied by at most the supremum of the inverse absolute derivative there. This proves the desired actual square-root-clock bound, rather than approximating the physical lapse. All expressions are ordinary full Hilbert norms and preserve the actual Fock degrees.

Between these band Hilbert spaces let \(J=\chi(K)\chi_0(K^{(0)})\). Define \(D=HJ-JH^{(0)}\). The exact bounded band Sylvester identity is
\[
 HD+DH^{(0)}
 =H^2J-J(H^{(0)})^2
 =-2\gamma^2\chi(K)V\chi_0(K^{(0)}).
\]
Both band generators have strictly positive spectral lower bounds \(h_*,h_*^{(0)}>0\). Therefore the unique bounded band solution is
\[
 D=-2\gamma^2\int_0^\infty
    e^{-rH}\chi(K)V\chi_0(K^{(0)})e^{-rH^{(0)}}dr .
\]
The exponential integral is norm convergent; differentiating its integrand proves the Sylvester equation and uniqueness follows by sending \(r\) to infinity in the homogeneous equation. All generators here are restricted to these regular supported bands, so no undefined square root of positive constraint energy is used.

The weak Duhamel derivative of \(e^{itH}Je^{-itH^{(0)}}\) now factors under the \(r\)-integral through the same **real** \(V=G^*S G\) pairing of §2. For fixed \(r\) the first \(t\)-smooth norm for unit \(g\) is bounded by \(C e^{-rh_*}\), and the second whole-line norm for fixed \(f\) by \(C e^{-rh_*^{(0)}}\|f\|\) by the just proved clock smoothness. Its \(t\)-tail tends to zero for each fixed \(r\). The Cauchy–Schwarz Duhamel bound after integrating \(r\) therefore tends to zero by dominated convergence with \(Ce^{-r(h_*+h_*^{(0)})}\|f\|\) majorant. Thus the local physical-clock comparison has actual strong limits at both signs. No exchange of two uncontrolled infinite limits is made.

Remove the cutoffs on smaller compact negative bands using the same compact difference \(\chi(K)-\chi(K^{(0)})\), because a diffeomorphic pushforward of the band's actual AC spectral measure is still AC and hence gives weak clock decay. If \(P_-=1_{(-\infty,0)}(K)\), the part \((1-P_-)e^{-itH^{(0)}}f\) is controlled by the same cutoff difference, as \(\chi(K)=P_-\chi(K)\). Thus the natural unmodified identification here is the orthogonal projection to the physical negative Hilbert space. Exhaust the negative AC subspaces by compact regular bands avoiding the two countable point sets and zero; no AC spectral mass is lost. The norm-one operators
\[
 \mathcal W_\pm=
 s\!-\!\lim_{t\to\pm\infty}
   e^{itH}P_- e^{-itH^{(0)}}P_{\rm ac}^-
      (K^{(0)})
\]
exist on the entire actual negative free AC space and are isometric. Their inverses are constructed by exchanging the operators and the two negative projections, as in §4: on the relevant evolved comparison states the omitted projection component has norm tending to zero, so the forward/reverse isometries are inverse. In particular their ranges are the full interacting regular-clock AC physical Hilbert space. The negative-frequency sign has the same result with \(t\to-t\). This argument does not assert equality of these clock limits with the lapse limits without a separate invariance argument; it proves physical-clock completeness directly.

The remaining exact edge cases are genuine point eigenstates (including any true zero-eigenparameter and its ordinary unweighted clock readout), and the point branch physics/normalization. These are not hidden additional continuous channels. No full matrix spectral measure is replaced by a flat Fock norm, and no finite-volume or mode cutoff is used in the limiting scattering statements. The proof rests on the actual adaptive Mourre note's analytic commutator and spectral theorem, the original graph estimates, and the actual factorization and Duhamel argument given here; there is no claim that these infinite-dimensional analytic steps have all been kernel formalized.
