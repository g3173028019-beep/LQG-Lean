[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A Gowdy at arbitrary nonzero transverse parameter: finite defect, and true ordinary rigging outside finitely many charge sectors

The true scheme-A \(K_s\) of [arXiv:1005.5654](https://arxiv.org/html/1005.5654) has an original ordinary spectral average on each compact interval in \(0<s<s_*\), by its positive transverse pencil, extended to complete local Fock traces in [scheme-a-gowdy-local-trace-rigging.md](scheme-a-gowdy-local-trace-rigging.md). The slope fails to be definite in general at larger \(s\). Here show that on **every compact nonzero transverse interval**, the failure of the actual holomorphic positive pencil can be confined to a single finite-dimensional block of true physical volume and bare Fock energy. After an explicit finite-rank perturbation, the extended spectral average and local trace estimates hold; the original unmodified source is related to it by an exact finite Schur matrix. No approximation of the original UV or geometry is used in this reduction. The original exactly conserved mode-charge decomposition then gives an **unmodified** ordinary large-\(s\) spectral average and Fock-summed local zero density on every sector except finitely many charge words per compact transverse interval. The remaining low-charge sectors require control of the actual finite Schur defect; we do not assert this.

## 1. Exact true two-region complex rescaling

Use the original \(K_s=sT+H_A+s^2D_0\) and notation
\[
 H_A=\operatorname{diag}(A_n H_0),\quad
 D_0=\operatorname{diag}(B_{0,n}H_{\rm int})-c_0 I,\quad
 c_0=1/(2\gamma^2)>0,
\]
where \(T\) has the genuine real nearest-neighbor shifts, \(A_n\asymp(n+1)^{2/3}>0\), \(B_{0,n}\ge0\) and \(B_{0,n}=O((n+1)^{-2/3})\) are the original triad factors. The exact prior uniform form bound on every balanced Fock site is
\[
 \langle u,H_{\rm int}u\rangle\le 2h+2\sqrt{\zeta(3)}\|u\|\sqrt h,\quad
 h=\langle u,H_0u\rangle.
\]
The true original cutoff family retaining free spectators also satisfies this bound; the factor becomes the exact truncated interaction and no Fock projection is imposed.

Fix any compact interval \(J\subset(0,\infty)\), regardless of its position relative to \(s_*\). Cover it by finitely many open diameter intervals \((l,r)\) with \(0<l<r\) sufficiently small relative width that the upper half-disc of diameter \((l,r)\) lies in \(u=\Re z>0,\ 0<v=\Im z<u/2\). Work on a compact \(J'\subset(l,r)\); all constants below can depend on the interval. Choose a fixed real center \(s_0\in(l,r)\). Write \(z=u+iv\), using the holomorphic positive-square-root branch on that disc. Introduce the bounded invertible **complex diagonal congruence**, solely as a resolvent proof technique,
\[
 W(z)_n=\begin{cases} z^{-1},&n\le N,\\ z^{-1/2},&n>N.\end{cases}
\]
The physical source remains the full signed \(K_s\). First work in finite original core subspaces consisting of finitely many true volume sites including \(0,\ldots,N+1\), and finite bare occupation spaces increasing to the whole balanced Fock space; all subsequent inequalities are uniform. Let
\[
 \mathcal L(z)=W(z)[zT+H_A+z^2D_0+y-i\epsilon]W(z)
\]
on this temporary finite proof space, with \(y\ge-y_0\), real \(\epsilon>0\). The core compressions commute with the site diagonal \(W\). This expression is holomorphic and uses the two factors \(W(z)\) (not their adjoints) in order to preserve analyticity; on real \(s\) they are positive selfadjoint.

For \(n>N\), the diagonal imaginary part is exactly
\[
 -v[ A_n H_0/|z|^2-B_{0,n}H_{\rm int}+c_0+y/|z|^2]
 -\epsilon u/|z|^2 .
\]
For any fixed disc, \(A_n/|z|^2\) grows and \(B_{0,n}\) decays. Choose \(N\) sufficiently large that at every \(n>N\),
\[
 A_n H_0/|z|^2-B_{0,n}H_{\rm int}+c_0
 \ge c_1 H_0+3c_0/4
\]
as a form with some \(c_1>0\), uniformly on the disc and for every actual cutoff. This follows by using the true complete Hint upper bound, absorbing its \(2B h\) and square-root term into the growing positive free coefficient by the same completed-square inequality as the small-\(s\) proof. For \(y_0>0\) sufficiently small, uniformly \(y/|z|^2\ge-c_0/4\); the high diagonal therefore supplies strictly negative imaginary part \(-v(c_1H_0+c_0/2)\), plus a negative \(\epsilon\) coefficient bounded below in magnitude.

For \(n\le N\), the diagonal has instead the exact imaginary part
\[
 -\frac{2uv}{|z|^4}(A_nH_0+y)
 -\epsilon\,\frac{u^2-v^2}{|z|^4}.
\]
In particular the actual entire interaction \(D_0\) is *real* in these low rescaled rows (we divided by \(z^2\)), regardless of how large its pair term is. The strict negative free coefficient here is uniform, since \(A_{\min}>0,\ u>l,\ v<u/2\) and \(|z|\le r\). For \(y\ge-y_0\), the only possible positive contribution is a fixed bounded constant times \(v\) on the low sites; a positive \(y\) only improves the inequalities. The epsilon coefficient is uniformly strictly negative as well.

The rescaled hopping between two high sites is exactly real, \(z z^{-1/2}z^{-1/2}=1\). Hopping between two low sites has complex coefficient \(z^{-1}\), and the one crossing \(N,N+1\) coefficient \(z^{-1/2}\). Their imaginary parts are \(O(v)\), uniformly on this disc by the explicit analytic functions and conjugation symmetry about the real axis. All such actual original hopping coefficients occupy finitely many true geometry sites \(n\le N+1\), so their imaginary form is bounded in absolute value by \(C_2 v\sum_{n\le N+1}\|f_n\|^2\), independently of Fock occupation. In particular the high boundary site \(N+1\) must be included among the possible bad sites; its large interaction-slope margin alone is not assumed to dominate an arbitrary true boundary coefficient.

Combining these exact inequalities yields, for fixed \(c,c'>0\) and another \(C>0\),
\[
 \Im\mathcal L(z)
 \ \le\ -c v I - c'\epsilon I +C v P_{\rm bad},              \tag{1}
\]
where
\[
 P_{\rm bad}=1_{\{0,\ldots,N+1\}}\otimes1_{[0,T_0]}(H_0)
\]
for one sufficiently large fixed \(T_0<\infty\). Indeed the positive free-energy coefficient on every one of those finitely many low/boundary rows dominates its bounded constant when \(H_0>T_0\). On the lower-energy remainder choose \(C\) to bound the finite constant, without requiring the true \(H_{\rm int}\) to commute with \(H_0\). The Hint form upper bound has already reduced the relevant inequality to \(H_0\) alone on high rows, and the low Hint imaginary part is exactly zero. Thus \(P_{\rm bad}\) is an actual finite-dimensional physical block by the Fock partition counting of the local-trace proof. It is independent of the temporary proof compression size, \(\epsilon,y\) and true UV cutoffs. The direction cutoff acts only as an explicit bound in (1), not as a discarded physical sector.

## 2. Uniform spectral average for an explicit finite-rank defect correction

Subtract one analytic term,
\[
 \widehat{\mathcal L}(z)=\mathcal L(z)-C(z-s_0)P_{\rm bad}.
\]
By (1) its imaginary part is now \(\le-cv I-c'\epsilon I\) throughout the disc. In particular its inverse on the finite proof space exists, with norm \(\le(cv+c'\epsilon)^{-1}\). As in the original small-transverse proof, \(\Im\langle f,\widehat{\mathcal L}(z)^{-1}f\rangle\) is nonnegative harmonic, uniformly bounded at any chosen interior \(z_0\), and bounded on the disc at each fixed \(\epsilon>0\), including its real diameter. The positive harmonic-measure density on the compact diameter interval \(J'\) is bounded below. Therefore
\[
 \int_{J'}\Im\langle f,\widehat{\mathcal L}(s)^{-1}f\rangle ds
 \le C_{J'}\|f\|^2 .
\]

For real \(s\), this is exactly the congruence of the original full constraint with one bounded finite-rank correction,
\[
 \widehat{\mathcal L}(s)=W(s)[\widehat K_s+y-i\epsilon]W(s),\qquad
 \widehat K_s=K_s+V_s,\quad
 V_s=-C(s-s_0)W(s)^{-2}P_{\rm bad}.                         \tag{2}
\]
The correction is selfadjoint diagonal in the selected true volume×bare energy basis, bounded uniformly in \(s\), and vanishes at \(s=s_0\). It is deliberately part of an auxiliary operator here, not an additional term claimed in the published physical Hamiltonian.

The real congruence inverse is \(W(s)^{-1}(\widehat K_s+y-i\epsilon)^{-1}W(s)^{-1}\). Since \(W(s)\) has just two scalar values on the fixed low/high geometry sets, \(W(s)f=s^{-1}P_{\rm low}f+s^{-1/2}(1-P_{\rm low})f\). Applying positivity and the preceding estimate to these two fixed Hilbert vectors, with uniformly bounded scalar coefficients, gives the actual unweighted spectral average
\[
 \int_{J'}\langle f,r_\epsilon(\widehat K_s+y)f\rangle ds
 \le C'_{J'}\|f\|^2,\qquad y\ge-y_0,\ \epsilon>0.            \tag{3}
\]
To pass beyond the finite proof compression, use the original true common core/ESA of \(K_s\), the bounded selfadjoint correction (2), and the actual finite-mode cutoff core convergence. At real \(s\) the compressed operators converge in graph action on this common core to the full \(\widehat K_s\). Strong resolvent convergence and the uniform fixed-\(\epsilon\) bound justify passing the integral (3), exactly as in the small-transverse argument. Thus (3) is a result for the whole corrected all-mode operator, and for every original cutoff with the same correction and bound. No complex-domain resolvent of the unbounded full operator has been assumed.

The previous local trace recursion also applies to \(\widehat K_s\). The finite-rank correction changes only the onsite finite block \(V_s\), is bounded uniformly, and is supported at finitely many sites. For a fixed additional positive shift on \(F_{s,n}+V_{s,n}\) the genuine graph bounds (with \(H_0\)) remain uniform by the original graph bound and the bounded correction; the square inverse split uses the same fixed bare \(H_0\) projector. Thus the original recurrence, low-rank estimates and factorial bound are unchanged up to constants. Combining these with (3) yields the ordinary fixed-volume, all-Fock traced spectral average and the local zero-density theorem for the **auxiliary corrected** family on \(J'\). This explicit consequence is not a physical result for \(K_s\) unless the finite defect is subsequently removed.

## 3. The exact unmodified-source obstruction is now a finite Schur matrix

For fixed real \(s,y,\epsilon>0\), write \(\widehat R_s=(\widehat K_s+y-i\epsilon)^{-1}\) and \(R_s=(K_s+y-i\epsilon)^{-1}\) on the actual Hilbert space. Both exist by original selfadjointness and bounded perturbation. Let \(P=P_{\rm bad}\), \(D_s=-V_s=C(s-s_0)W(s)^{-2}P\), a finite matrix on \(P\mathscr H\). Then \(K_s=\widehat K_s+D_s\), and the ordinary exact resolvent identity gives
\[
 R_s=\widehat R_s-\widehat R_s P D_s
       [I_{P\mathscr H}+P\widehat R_s P D_s]^{-1}
       P\widehat R_s .
\]
Here the indicated finite-dimensional inverse exists whenever \(\epsilon>0\) because failure would produce a nonzero null vector for \(K_s+y-i\epsilon\); thus the Schur formula is an identity of actual resolvents. It also holds at each true UV cutoff with the same finite block.

The remaining large-\(s\) ordinary-density question is therefore localized to this true finite-rank defect and its exchanges with the rest through \(\widehat R_s\): the exact finite matrix
\[
 I_{P\mathscr H}+P\widehat R_s P D_s
\]
and the corresponding incoming/outgoing cross resolvent elements as the original zero window narrows and the UV cutoff is removed. Uniform invertibility of this Schur matrix and suitable spectral control of the cross maps would allow transfer of the proved average. Neither is automatically implied by positivity of the corrected pencil, by the fact that the defect has finite rank, or by the actual local trace smoothing. In particular it may have genuine resonant threshold behavior; it cannot simply be omitted, fitted, or treated as a bounded inverse uniform in \(\epsilon\) without proof. Were such behavior to yield divergent unweighted zero readouts, it would be a concrete finite local defect of the **unmodified** original pencil, no longer an uncontrolled infinite Fock negative-slope direction.


## 4. True unmodified ordinary rigging on all but finitely many conserved charge sectors

The finite block just isolated has an additional exact consequence for the **unmodified** original model. In its actual complex-mode representation each positive integer mode \(m\) has the conserved integer
\[
 d_m=N_m^+-N_m^- .
\]
The original residual translation constraint restricts \(\sum_{m>0} m d_m=0\). An occupation basis word has finitely many nonzero \(d_m\)'s, so the original balanced Fock Hilbert space is the orthogonal direct sum \(\bigoplus_{\mathbf d}\mathcal F_{\mathbf d}\) of the corresponding closed charge sectors. The true \(H_0\) and the diagonal part of \(H_{\rm int}\) commute with every charge; each actual pair creation \(a_m^\dagger a_{-m}^\dagger\) or annihilation \(a_m a_{-m}\) changes both counts equally. Thus the full original interaction, all its genuine finite-mode truncations, and the geometry hopping preserve every charge sector. The orthogonal projections preserve the true common core, commute on it, and then reduce the unique selfadjoint source operators and cutoffs by graph closure. This is a conservation law of the original infinite model, not an imposed new symmetry or occupation cutoff.

Within one fixed balanced charge word the minimum actual free Fock energy is
\[
 E_{\mathbf d}=\sum_{m>0}m|d_m|.
\]
Indeed at each \(m\), \(N_m^++N_m^-\ge |d_m|\) with equality when only the appropriate sign is occupied; the residual translation condition is already satisfied by this occupation because it depends on the differences alone. There are at most finitely many such balanced charge words with \(E_{\mathbf d}\le T_0\): any such word is realized by some occupation in the actual finite-dimensional projection \(Q_{T_0}=1_{[0,T_0]}(H_0)\). All other words have \(Q_{T_0}\) identically zero on their **entire** Fock sector, including arbitrary higher paired excitations.

For each compact diameter interval in §§1–3, let \(P_{\rm hi}\) project onto the direct sum of all these \(E_{\mathbf d}>T_0\) sectors, tensored with the full original volume lattice. It is a fixed original reducing projection, independent of \(s\), cutoff index, energy or regularization. Because the precise finite-rank defect in (2) contains \(Q_{T_0}\),
\[
 V_s P_{\rm hi}=0,\quad
 K_s|_{P_{\rm hi}}=\widehat K_s|_{P_{\rm hi}},\quad
 K_{s,M}|_{P_{\rm hi}}=\widehat K_{s,M}|_{P_{\rm hi}} .
\]
These are exact equalities of the full original selfadjoint restrictions, not approximate suppression of defect matrix elements. For a general compact \(J\subset(0,\infty)\) cover by the finitely many local discs used above and take the maximum of their finite \(T_0\)'s. Then the same true high-charge direct sum annihilates each corresponding correction. Summing the genuine bounds (3) over the cover now proves the actual unmodified ordinary spectral average, uniformly for every \(y\ge-y_0\) with a common positive \(y_0\) and every true UV cutoff:
\[
 \int_J\langle f,r_\epsilon(K_s+y) f\rangle ds\le C_J\|f\|^2,
 \qquad f\in P_{\rm hi}\mathscr H .
\]
Likewise the fixed-volume, entire Fock trace bound holds with precisely the original high-charge projection inserted:
\[
 \int_J{\rm Tr}\,[E_n P_{\rm hi}\chi(K_s)
                r_\epsilon(K_s+y)P_{\rm hi}E_n^*]ds\le C_{J,I,n}.
\]
This follows either by the full local trace theorem for the corrected source and its positive reducing compression, or by applying the original local recursion to the high-charge trace. No high-charge term of the full Fock interaction is deleted. A direct sum of any subcollection of the high-charge sectors also satisfies the same bounds, with the same constants.

It follows by the exact ordinary \(D^2/(2\gamma^2)\) coarea, small-\(D\) estimate \(O(\delta)\), and locally uniform UV trace convergence of the earlier local-trace theorem that the complete original high-charge sector has **ordinary continuous zero spectral density** after the actual transverse and clock integration on compact \(J\), and its physical pairing and Fock-summed true local-volume trace converge along arbitrary simultaneous UV/window limits. This works at large \(s\) as well as small \(s\), without modifying the Hamiltonian, flux-normalizing \(D\), or restricting the Fock occupations within a charge sector. The high-charge ordinary test class can again include arbitrary locally volume-supported continuous Fock-valued sections rather than only finite tensor sections.

These sectors are genuinely nonempty: for instance choose two distinct modes whose integer charge differences cancel the total weighted translation; scaling both charges makes \(E_{\mathbf d}\) arbitrarily large. Each fixed finite charge word has finite-occupation representatives, and the previously established true full-mode wave channels built from each fixed occupation preserve its charges. Consequently each such sector has a nonzero original negative-energy scattering subspace. The genuine first volume fibre restricted to that charge sector is cyclic, by the same original scalar offdiagonal and onsite-core induction as in the local-trace theorem. Therefore the corresponding ordinary high-charge local spectral trace is nonzero for a suitable compact detector covering an actual negative-energy band and its two physical clock values. This supplies positive **unmodified full interaction** physical sectors even at arbitrary large nonzero transverse parameter.

More generally for each fixed \(s\) let \(\mathscr H_{\rm reg}(s)\) be the orthogonal complement of the reducing cyclic subspace generated by the finite \(P_{\rm bad}\) under the true \(K_s\). By construction its projection \(P_{\rm reg}(s)\) reduces \(K_s\), annihilates \(P_{\rm bad}\), and also reduces \(\widehat K_s\) with exactly the same restriction. It is measurable in \(s\): a countable spanning set of resolvent polynomials at nonreal rational spectral parameters applied to a fixed finite basis of \(P_{\rm bad}\) is jointly measurable by the true common-core strong resolvent convergence, and its closed-span projection can be constructed by measurable Gram--Schmidt. Thus the original regular-complement compressed positive readout satisfies
\[
 P_{\rm reg}(s)r_\epsilon(K_s+y)P_{\rm reg}(s)\le
 r_\epsilon(\widehat K_s+y)
\]
as an operator. The corresponding ordinary spectral average, local trace and ordinary clock density estimates (without UV interchange if this larger projection changes with cutoff) follow. The fixed high-charge projection above avoids that moving-subspace issue completely. We do not assume this more general complement is nonzero beyond its established charge-sector subspace.

### Infinite original scattering multiplicity even outside the defect in each low-charge sector

The preceding measurable reducing complement is not just a possibly empty space for each low-charge word. The genuine modified wave channels of [the original canonical Gowdy construction](../canonical-gowdy-hybrid-constraint.md) intertwine the exact comparison \(J_0^{\rm ref}\otimes I_{\mathcal F_{\rm bal}}\) with \(K_s\), isometrically, at every \(s\ne0\). Their comparison direction and volume phase modifiers are diagonal in finite occupations. Because the original full interaction and these modifiers preserve the charge projections established above, the isometric wave maps restrict to \(\ell^2\otimes\mathcal F_{\mathbf d}\) for **each** balanced charge word independently. The reference scalar Jacobi \(J_0^{\rm ref}\) has absolutely continuous cyclic spectral measure with strictly positive density on the entire real line (the explicit gamma density in the canonical theorem). For each charge word, its Fock fibre is infinite dimensional: within that same charge one may create arbitrarily many matched pairs, no matter the fixed initial differences. Thus the actual \(K_s\) on every such charge sector has absolutely continuous spectral multiplicity at least countably infinite almost everywhere on \(\mathbb R\), hence exactly countably infinite by separability. No completeness of those wave maps is assumed.

On the other hand the reducing cyclic subspace generated by \(P_{\rm bad}\) in any fixed charge sector is generated by at most \(r={\rm rank}(P_{\rm bad})<\infty\) vectors. Its absolutely continuous multiplicity is at most \(r\), by the usual finite cyclic-family spectral theorem (successively take one cyclic span and its reducing orthogonal complement). In the orthogonal reducing decomposition into the defect-generated space and \(\mathscr H_{\rm reg}(s)\), spectral multiplicities add. Consequently removing this finite multiplicity from the already established infinite one leaves, on the actual defect-free complement in **every** charge sector including \(d_m=0\) for all \(m\),
\[
 \text{AC multiplicity of }K_s|_{\mathscr H_{\rm reg}(s)\cap\mathscr H_{\mathbf d}}
       =\aleph_0\quad\text{for Lebesgue-a.e. real energy}.
\]
In particular it has the genuine full negative-energy continuum, not merely the possibility of a nonempty regular complement.

For these original unmodified complement probes the previous compressed positive inequality yields finite ordinary zero density over every compact \(s\) interval. More explicitly take finite tensor probes with smooth compact scalar \(S,D\) profiles and project each Hilbert vector by the actual measurable \(P_{\rm reg}(s)\) (and any fixed charge sector if desired). The compressed spectral Poisson bound of §4 applies to each fixed vector before its scalar profile multiplication; the earlier finite tensor Cauchy argument gives an \(O(\delta)\) small-\(D\) bound. Away from \(D=0\), the honest coarea multiplier is continuous uniformly in energy, with these bounded projected vectors depending measurably on \(s\) but not on energy. Hence the original ordinary density is continuous near zero, with the exact complete coarea expression on this reducing sector. Similarly the true fixed-volume full Fock trace compressed to \(P_{\rm reg}(s)\) satisfies the positive trace inequality with the corrected family, including the compact energy filter. The actual \(O(\delta)\) threshold trace estimate and coarea continuity therefore hold for this uncut original complement as well. Its traces are strictly positive for suitable first-volume detectors even in the zero-charge sector: the first-volume fibre of that sector is cyclic as before, and its projection onto this reducing complement is cyclic there, so an actual nonzero negative spectral subspace cannot be invisible to all projected first-volume probes. Integrate a detector covering an open negative-energy interval and its regular \(D\) branches to obtain a nonzero ordinary physical pairing.

The statement is about the original uncut \(K_s\) on this actual, possibly \(s\)-dependent defect-free reducing subspace. Every cutoff has its own analogous regular complement, but convergence of their projections to the uncut \(P_{\rm reg}(s)\) is not assumed. Only the charge-high fixed projection in the preceding paragraph already gives the arbitrary simultaneous UV/window conclusion without a moving-subspace issue. Thus even in each low-charge sector the unresolved original large-parameter rigging concerns at most a finite cyclic spectral multiplicity carried by the actual defect, while an infinite-multiplicity scattering sector has a genuine ordinary rigging.

In particular on every compact nonzero transverse interval the possible unmodified ordinary-density obstruction is confined to a **finite list of conserved charge sectors**, and within those sectors to the exact finite-rank Schur defect of §3. They include the physically important zero-charge sector (which contains the vacuum and arbitrary paired excitations), so no claim of full arbitrary-\(s\) ordinary group averaging is made. All other sectors are genuine unmodified large-\(s\) riggings.

This is a precise actual-source reduction of the remaining low-charge large-transverse obstacle, not an assertion of the desired final original spectral average. Except at the center \(s_0\) and the proved true defect-free reducing sectors, the auxiliary family is different from \(K_s\); we do not transfer its zero physical pairing directly. The original small-\(s\) theorem and local trace theorem remain unmodified. The Lean companion verifies the exact cleared complex imaginary-part algebra of the two real rescalings; the genuine onsite, boundary, harmonic-measure and Schur assertions are analytic proofs.
