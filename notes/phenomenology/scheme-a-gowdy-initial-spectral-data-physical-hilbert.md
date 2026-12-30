[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-A Gowdy: exact first-volume spectral data and the full selected physical Hilbert norm

Continue the actual full signed selfadjoint scheme-A operator of [arXiv:1005.5654](https://arxiv.org/html/1005.5654), and the true ordinary zero-density results in [scheme-a-gowdy-ordinary-spectral-average.md](scheme-a-gowdy-ordinary-spectral-average.md), [scheme-a-gowdy-local-trace-rigging.md](scheme-a-gowdy-local-trace-rigging.md), [scheme-a-gowdy-large-transverse-finite-defect.md](scheme-a-gowdy-large-transverse-finite-defect.md). The primary paper's well-posed volume-initial-data construction assigns a Hilbert norm using observable reality conditions; here construct independently the **exact first-volume matrix-measure representation of the genuine selfadjoint signed constraint and its actual group-averaged physical pairing**. Every physical state in the selected ordinary rigging is determined by, and obtained in completion from, probes of the true first volume, and the genuine local spectral recurrence propagates these data. We distinguish the resulting matrix-measure norm of initial *test data*, and its inverse-density norm of actual weak solution amplitudes, from the paper's independently normalized reality-condition Fock norm. No joint absolute-continuity assumption or equality to that separate normalization is made. Scheme-B initial data are not substituted for the present scheme-A calculation.

## 1. Original operator and precise selected physical sectors

Use precisely the original transverse variables \(S=\omega_\sigma+\omega_\delta,\ D=\omega_\sigma-\omega_\delta\) and Lebesgue normalization \((1/2)dS\,dD\). On a sign of \(S\), \(s=|S|>0\). The true signed constraint is the direct integral of
\[
 C_{S,D}=K_s+\frac{D^2}{2\gamma^2},\qquad
 (K_s f)_n=a_n(s)f_{n+1}+a_{n-1}(s)f_{n-1}
             +(F_{s,n}+c_s)f_n,
 \quad c_s=-s^2/(2\gamma^2),
\]
with \(F_{s,n}=A_n H_0+B_{s,n}H_{\rm int}\) in the actual balanced \(\mathcal F\), scalar \(a_n(s)>0\) for every \(n\ge0\), \(a_{-1}=0\). Here \(n=0\) is the actual strictly positive first physical volume, not the excluded zero-volume state. Genuine onsite \(F_{s,n}\) is selfadjoint on \(D(H_0)\), and \(K_s\) is its already proved unique selfadjoint source. Write \(\mathscr H_s=\ell^2(\mathbb N_0;\mathcal F)\) and \(E_n\) for the bounded extraction map.

For compact \(S\)-support away from zero, select any one of the following actual measurable reducing fields \(R_s\) on \(\mathscr H_s\):
- \(R_s=I\) on a small-nonzero-\(s\) interval where the true ordinary transverse average is established.
- On any other compact nonzero \(s\) range, \(R_s=P_{\rm hi}\), the **fixed** conserved high-charge direct sum of the previous finite-defect theorem. Any fixed subcollection of those charge sectors is also allowed. The ordinary zero-density theorem then holds for the unmodified source, with simultaneous actual UV/window convergence.
- On an arbitrary nonzero compact interval, \(R_s=P_{\rm reg}(s)\), the actual reducing complement of the finite-defect cyclic span, or its further intersection with a conserved charge projection. This field is measurable as proved in the preceding theorem, and the **uncut original** ordinary coarea/trace/density theorem applies there. No UV convergence of these potentially moving reducing projections is presumed.

The earlier trace theorem provides finite local spectral trace mass on bounded \(K_s\) intervals, uniformly on compact \(s\) sets; on the selected fields its ordinary transverse spectral average has bounded density near zero. Thus its local physical coarea weight, proportional to \(|\lambda|^{-1/2}\) on negative \(\lambda\), is integrable near zero, and the averaged measure has no zero atom. By countability of the volume/occupation basis this last statement excludes an additional zero-eigenspace on almost every selected transverse fibre; equivalently no \(D=0,\lambda=0\) endpoint sector needs to be added in these ordinary physical pairings. These facts are not claimed for the unresolved complement of the selected large-\(s\) sectors.

We first formulate the genuine spectral initial data for any such measurable reducing choice. On regular negative bands away from zero the construction of course works for the full \(R_s=I\) at all nonzero \(s\), without invoking threshold regularity.

## 2. First physical volume is an exact cyclic source; no repeated unbounded Fock products

Let \(J_n=E_n^*:\mathcal F\to\mathscr H_s\). The entire first-volume fibre is cyclic for the true \(K_s\) in the reducing-subspace sense. Indeed let \(\mathcal K\) be the smallest reducing subspace containing \(J_0\mathcal F\). For each genuine finite occupation \(\xi\), \(J_0\xi\in D(K_s)\) and its actual action gives precisely \(J_0(F_{s,0}+c_s)\xi+a_0 J_1\xi\). The first component is in \(\mathcal K\) because the whole first fibre is; since \(\mathcal K\) reduces \(K_s\), \(J_1\xi\in\mathcal K\). By the positive nonzero scalar link \(a_0\) and density it contains the entire next fibre. Induct similarly at every \(n\). These operations require only one onsite \(F_{s,n}\) on a finite occupation at a time. Its output may have infinite Fock support but is a true Hilbert vector already in the known fibre. We never assume \(H_0H_{\rm int}\) or \(H_{\rm int}H_0\) has a common domain. For any reducing \(R_s\), projecting this cyclic construction proves \(R_s J_0\mathcal F\) is cyclic in \(R_s\mathscr H_s\).

Fix an orthonormal balanced Fock occupation basis \(\{e_i\}_{i\ge1}\). Define the actual positive operator-valued spectral matrix
\[
 M_s^{ij}(d\lambda)
 =\left\langle R_sJ_0e_i,E_{K_s}(d\lambda)R_sJ_0e_j\right\rangle ,
\quad
 M_s(\Delta)=E_0 R_s E_{K_s}(\Delta)R_s E_0^* .
\]
Here \(\langle\cdot,\cdot\rangle\) is linear in its second argument. It is an exact positive measure on the ordinary real energy variable, not a continuum approximation to the original difference equation. It is measurable in \(s\) by the earlier common-core resolvent measurability and that of \(R_s\).

On finite Fock-vector test functions in \(\lambda\), define their spectral pairing by the matrix measure \(M_s\). The exact map
\[
 \sum_i g_i(\lambda)e_i\ \longmapsto\
 \sum_i g_i(K_s)\,R_sJ_0 e_i
\]
is isometric by the spectral theorem, for bounded Borel \(g_i\) with compact support and then by completion. It is onto \(R_s\mathscr H_s\) by the proved cyclicity. This is the actual operator-valued spectral representation \(L^2(M_s)\) (modulo its null vectors), requiring neither polynomials of \(K_s\) on an invariant finite Fock domain, nor an assumed scalar or absolutely continuous spectral law. The corresponding joint map over compact transverse intervals is onto the selected direct integral: a vector orthogonal to every such section with arbitrary measurable compact scalar \(s\)-coefficients is fibrewise orthogonal to a countable spanning set of first-fibre spectral multiplier tests, hence zero by the same cyclicity. This also provides a direct measurable construction of the spectral representation.

At every volume \(n\), write \(\mathcal P_{n,s}\) for \(J_n\) followed by \(R_s\) and the inverse of this unitary representation, a bounded contraction \(\mathcal F\to L^2(M_s)\). In particular \(\mathcal P_{0,s}\xi\) is the constant function \(\xi\) in that representation. Since \(J_n\xi\in D(K_s)\) for every actual \(\xi\in D(H_0)\), the exact true spectral recurrence in this Hilbert space is
\[
 \lambda\,\mathcal P_{n,s}\xi
 =a_n(s)\mathcal P_{n+1,s}\xi
 +a_{n-1}(s)\mathcal P_{n-1,s}\xi
 +\mathcal P_{n,s}(F_{s,n}+c_s)\xi .                         \tag{1}
\]
It satisfies the original left boundary \(a_{-1}=0\). The onsite vector on the right is a genuine \(\mathcal F\) vector and each \(\mathcal P_j\) is defined on all of \(\mathcal F\). Thus induction using (1) determines the true next volume spectral data on the dense \(D(H_0)\) tests from the first fibre, with division by only the nonzero scalar \(a_n(s)\); bounded extensions are supplied by the actual unitarity construction. We do not need to iterate an unbounded onsite Fock polynomial on a test outside its domain. This is a genuine spectral version of the original volume recurrence, not an assertion that pointwise generalized eigenvectors are normalizable.

A simple exact check on the measure's nontrivial Fock structure is available when \(R_s=I\), or a fixed conserved charge sector with its first fibre restricted accordingly. Then \(M_s(\mathbb R)=I_\mathcal F\) on the corresponding space, and on finite occupation tests \(u,v\),
\[
 \int\lambda\,d\langle u,M_s(\lambda)v\rangle
   =\langle u,(F_{s,0}+c_s)v\rangle,
\]
\[
 \int\lambda^2\,d\langle u,M_s(\lambda)v\rangle
   =\langle (F_{s,0}+c_s)u,(F_{s,0}+c_s)v\rangle
          +a_0(s)^2\langle u,v\rangle .
\]
The second identity is a true quadratic-form moment from \(K_sJ_0\), not an application of \(K_s^2\) to an unspecified domain. The extra actual forward link is compulsory. The onsite term is not scalar on Fock space, so these matrix data genuinely contain coupling information. For the more general defect complement the corresponding moments include its reducing projection; the simplified identities without that projection are not claimed there.

## 3. Positive local trace and operator density in the **actual matrix measure**

Use the local trace theorem to define the locally finite positive scalar measure on the joint \(S,\lambda\) plane
\[
 d\tau(S,\lambda)=dS\ {\rm Tr}_{\mathcal F} M_s(d\lambda).
\]
On compact transverse/energy intervals its mass is finite, uniformly for the applicable cutoffs. It is sigma finite globally (exhaust the energy variable). This \(\tau\) is a genuine spectral trace measure of the original first-volume readout; **it need not be absolutely continuous in the joint variables**. For example moving fibre atoms, if present, would have to be represented as singular components in the joint measure, not erased by the transverse scalar-density conclusion.

The matrix measures \(dS\,M_s^{ij}(d\lambda)\) are absolutely continuous with respect to \(\tau\) by positivity. They therefore have a common measurable positive trace-class density \(G(S,\lambda)\) relative to \(\tau\),
\[
 dS\,M_s^{ij}(d\lambda)
   =\langle e_i,G(S,\lambda)e_j\rangle\,d\tau(S,\lambda).
\]
Here is a direct construction avoiding an assumed operator-valued RN theorem. Take the scalar RN derivatives of the countably many matrix entries. Outside a common null set, every finite principal quadratic form is positive, by first testing rational complex coefficient vectors and then continuity on that finite matrix. Monotone convergence of the diagonal sum gives trace exactly one \(\tau\)-almost everywhere. Consequently each positive finite form is bounded by its trace times the Hilbert norm squared, and the infinite form extends to a bounded positive operator of trace one. Its entries are measurable, and the resulting positive trace-class operator field is measurable by finite matrix approximation (positive trace tail, equivalently standard compact positive approximation). Thus \(0\le G\le I\), while no injectivity or fixed rank is assumed. This is the *density relative to the actual joint trace measure*, not a density relative to Lebesgue \(dS\,d\lambda\).

The joint matrix Hilbert completion can then be identified with
\[
 \mathcal H_G(\tau)=
 \{v\in L^2(\tau;\mathcal F):
       v(S,\lambda)\in\overline{\operatorname{Ran}G(S,\lambda)^{1/2}}
                      \ \text{for a.e. }(S,\lambda)\}
\]
via the isometry \(g\mapsto G^{1/2}g\). Its range from finite-vector measurable compact tests is dense in \(\mathcal H_G\): an orthogonal vector would have \(G^{1/2}v=0\) almost everywhere by testing arbitrary scalar measurable functions and all basis vectors, which forces \(v=0\) on the supported fibre. This identifies the actual spectral multiplicity fibres without assuming the trace normalizing measure is Lebesgue. In particular on the previously established AC scattering part of any fixed charge sector there is countably infinite spectral multiplicity almost everywhere in its AC energies; the local trace matrix representation keeps that true multiplicity, not a scalar evaluation.

## 4. Physical first-volume probes are complete in the actual signed ordinary rigging

For each sign \(\sigma=\pm\) of the clock momentum use the exact negative shell map
\[
 \lambda<0,\qquad D_\sigma(\lambda)=\sigma\sqrt{-2\gamma^2\lambda}.
\]
Define on the actual \((S,\lambda<0)\) spectral base the positive **physical** trace measure
\[
 d\tau_\sigma^{\rm phys}(S,\lambda)
    =\pi\,\frac{\gamma^2}{\sqrt{-2\gamma^2\lambda}}\,d\tau(S,\lambda).
\]
The factor is \(2\pi\) for the ordinary lapse group average times \(1/2\) from the transverse \(S,D\) Jacobian, and the remaining factor is the actual clock coarea Jacobian; \(\tau\) used \(dS\). Equivalently push this measure forward on each branch to the true \((S,D)\) plane. Since its weight is a positive scalar it leaves the matrix density \(G\) unchanged. The preceding ordinary local trace theorem implies finite mass near \(D=0\) on compact selected transverse supports (the inverse square-root of negative \(\lambda\) is integrable against the averaged local trace density). There is no hidden threshold atom on the selected fields. On any regular shell away from zero no threshold estimate is needed.

For ordinary first-volume probes \(g(S,D)=\sum_i g_i(S,D)e_i\), \(h\) with compact smooth scalar profiles and finite Fock values, use the true original embeddings \(R_sJ_0 g(S,D)\) in the signed constraint. The exact coarea group-average pairing proved earlier is now precisely
\[
 \boxed{\quad
 \eta_0(g,h)=\sum_{\sigma=\pm}
   \int_{\lambda<0}
     \langle g(S,D_\sigma(\lambda)),
          G(S,\lambda)\,h(S,D_\sigma(\lambda))\rangle
                       d\tau_\sigma^{\rm phys}(S,\lambda).
 \quad}                                                       \tag{2}
\]
It follows directly from the actual spectral theorem and coordinate Jacobian, and is finite by the selected ordinary local trace estimate. The cutoff-first and zero-window limits that were proved previously on the small-\(s\) and fixed high-charge fields remain valid for these first-volume probes. For the moving defect-complement field the statement is the genuine uncut original pairing, not an assumed UV identification of moving projections.

The candidate physical Hilbert space is the two signed clock branches of \(\mathcal H_G(\tau_\sigma^{\rm phys})\). The map from first-volume tests into these branches is \(g\mapsto G^{1/2}g(S,D_\sigma(\lambda))\), an exact isometry relative to (2) after discarding null tests. It is **dense** in the full selected physical Hilbert, not just an initial-data subset of positive norm. Indeed first restrict to compact regular negative shells and compact transverse support. On either sign, the map \(D_\sigma\) is invertible and continuous with continuous inverse, so compact measurable functions of \(S,\lambda\) correspond to ordinary measurable clock profiles on that shell. Finite-vector continuous compact functions, approximated by smooth scalar functions times finite Fock basis vectors, are dense for the finite Borel (Radon) measure \(\tau_\sigma^{\rm phys}\) there. After applying bounded \(G^{1/2}\) their range is dense in its supported fibres by the preceding orthogonality argument. Exhaust the regular negative shells and the compact transverse supports; on the selected ordinary rigging there is no endpoint atom and the measure is locally finite even as \(D\to0\), so no additional test sector is left out. This proves the density. The two signs can be prepared independently by ordinary profiles away from zero.

The same conclusion is visible from the true cyclic source: bounded spectral multipliers of \(K_s\) applied to first-volume vectors densely generate the full selected fibre, and on the physical shell their coefficient is just the scalar value at \(\lambda=-D^2/(2\gamma^2)\). The matrix-measure construction above makes this exact without evaluating general Hilbert vectors pointwise at a hypothetical energy eigenvector.

Thus the **entire selected physical Hilbert space** of the already established actual signed spectral rigging is unitarily represented by first-volume test data with the matrix-measure norm (2). The physical clock evolution is still the exact two frequencies, i.e. multiplication on the respective branch by \(\exp(-iT D_\sigma(\lambda))\) up to the declared time-sign convention. Nothing in this is a new volume-time unitary transfer.

## 5. Weak solution amplitudes versus test data; the exact data norm

Physical *test* initial data \(g\) in (2) should not be confused with the weak first-volume *solution amplitude*. Let \(v_\sigma\in\mathcal H_G(\tau_\sigma^{\rm phys})\) be any completed physical state. Its unique first-volume weak functional is
\[
 g\longmapsto
 \sum_\sigma\int
 \langle G^{1/2}g(S,D_\sigma),v_\sigma\rangle\,d\tau_\sigma^{\rm phys}.
\]
By density just proved this map determines the state uniquely. Its actual amplitude relative to the genuine physical trace measure is
\[
 \alpha_\sigma(S,\lambda)=G(S,\lambda)^{1/2}v_\sigma(S,\lambda).
\]
It belongs to \(L^2(\tau_\sigma^{\rm phys};\mathcal F)\), since \(G\le I\), and the above pairing is ordinary \(\int\langle g,\alpha_\sigma\rangle\) relative to that measure, not a formal pointwise evaluation of an unavailable distribution. The map from physical states to such amplitudes is injective on the supported fibres.

The actual allowed amplitude space is precisely the fields in the range of \(G^{1/2}\) fibrewise with finite inverse-half norm, and its exact inner product (including the normalization already in the measure) is
\[
 \boxed{\quad
 \langle\alpha,\beta\rangle_{\rm phys}
 =\sum_\sigma\int
    \big\langle G^{-1/2}\alpha_\sigma,
               G^{-1/2}\beta_\sigma\big\rangle
          d\tau_\sigma^{\rm phys}.
 \quad}                                                        \tag{3}
\]
Here \(G^{-1/2}\) denotes the inverse on \(\overline{\operatorname{Ran}G^{1/2}}\) with its true unbounded domain (equivalently the Moore–Penrose inverse after setting the zero-support part to zero). The inverse field is measurable by the bounded approximants \((G+\epsilon I)^{-1/2}\), which converge on exactly this supported inverse graph. For a physical state \(\alpha_\sigma=G^{1/2}v_\sigma\) they converge pointwise to \(v_\sigma\) and in the physical \(L^2\) norm by domination. Conversely such a measurable inverse field is exactly an allowed physical state. Thus (3) is an exact positive norm on the actual weak solution amplitudes, not \(G\) applied twice or its inverse dropped.

This specifies the missing comparison to the primary paper's independently imposed reality-condition Fock norm in initial solution data. Our raw spectral amplitude is defined by the ordinary group-average pairing with true first-volume probes. Its measure is the actual spectral trace measure \(\tau_\sigma^{\rm phys}\), not a chosen flat transverse/occupation measure, and its norm contains the true matrix inverse \(G^{-1/2}\). Even where a joint Lebesgue density happens to exist, the analogous formula uses that operator density for the raw first-volume spectral amplitude (with the exact scalar Jacobian), not an identity Fock metric by assertion. In infinite-rank supported AC fibres the actual \(G\) has finite trace and cannot be a nonzero multiple of the identity on the entire supported infinite-dimensional Fock fibre. Neither the finite local trace nor these identities rule out a distinct unitary normalization of initial data leading to the paper's Fock Hilbert space; indeed (2)–(3) give the concrete half-density transform that must be compared. We make **no equality or inequivalence claim about the paper's independently normalized physical states without that identification of its coordinates and observables**, and no Lebesgue-density assumption for the present joint matrix measure.

## 6. Exact weak volume equations and initial data uniqueness in the actual physical space

For any completed physical state, pair it with ordinary local probes at any true volume \(n\), obtaining a weak amplitude functional there. On compact \(S,D\) support each such functional is continuous in the uniform \(\mathcal F\)-norm of the profile: the true local trace of the ordinary rigging is finite, so the physical norm squared of a single-site test is \(\le C\sup_{S,D}\|g(S,D)\|^2\), and the functional bound follows by physical Cauchy–Schwarz. This holds on the selected reducing fields by their local trace results (and on regular negative shells generally).

Take a genuine finite occupation times compact smooth scalar \(S,D\) test at one site \(n\). Applying the original full constraint gives exactly its two local neighboring profiles and its same-site \(F_{s,n}+c_s+D^2/(2\gamma^2)\) profile. The onsite action on the finite occupation can have infinite Fock support, but is a Hilbert vector and, with the actual smooth scalar coefficient, is a continuous compact profile. The local-probe density/trace theorem just proved earlier includes such profiles. If the selected field uses \(R_s\), insert it after these true local profiles; it commutes with the signed constraint and does not change the local test calculation. Therefore the on-shell spectral calculus gives zero pairing of the physical state with this original full constraint action; no test is illegally taken in a successive \(H_0H_{\rm int}\) graph. This is precisely the original weak finite-difference volume equation, with its scalar onsite and clock terms. It also follows from (1) upon the exact shell evaluation \(\lambda+D^2/(2\gamma^2)=0\).

Conversely, within this genuine physical test topology the initial weak data determine all other local amplitudes by that equation. If first-volume data are zero, continuity makes them zero on every continuous local onsite output of the finite occupation tests. The weak row at \(n=0\) then makes the \(n=1\) pairing with \(a_0(s)\) times any such scalar/occupation test zero. Since \(a_0(s)>0\) with smooth reciprocal on the compact nonzero transverse interval, one may divide just the scalar profile, keeping compact smooth support and the same finite Fock test. Thus all \(n=1\) pairings vanish, and their continuous local extensions vanish too. Repeat the true recurrence by induction. All local amplitudes vanish, including the initial data, and the physical state is zero by the preceding complete initial-data representation. This establishes the first-volume weak-data uniqueness and norm-complete reconstruction on the actual selected signed spectral Hilbert space. It is not a claim that arbitrary weak distributions solving the formal recurrence lie in this physical Hilbert, nor that raw volume transfer is a unitary map of a fixed bare Fock norm.

The Lean leaf records exact on-shell, first-moment/link and recurrence scalar arithmetic. The genuine matrix-measure cyclic representation, positive trace normalization, coarea density and weak operator-domain mapping are the analytical proof. The remaining original questions are the relation to the paper's separate reality-normalization/observable representation, the finite-multiplicity unresolved low-charge defect at large transverse \(s\), and the distinct scheme-B/massive inflaton full signed constraint.
