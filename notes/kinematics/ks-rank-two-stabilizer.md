[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Rank-two KS rephasing: the projective normal supplies exactly the missing gauge components

Consider a smooth everywhere-rank-two electric density E on a compact oriented real 3-manifold (in the trivialized bundle and SU(2) normalization of [Campiglia–Varadarajan, (14) and §IV.2](https://arxiv.org/html/1311.6117)). Gauge and orientation-preserving spatial diffeomorphisms may have arbitrary finite size. The result applies to symmetric configurations as well as generic ones. No contact/nonintegrability assumption on the spatial two-plane field is needed.

In each chart let \(n\) be a local unit vector perpendicular to all three internal rows \(E^a\). This is a field of **unoriented** normal lines, the kernel of the rank-two map from internal space to vector densities. If \(w=E^{a}\times E^{b}\) is a nonzero row minor, the local expression
\[
  \mathcal B_c=n\times\partial_c n={w\times\partial_c w\over w\cdot w}
\]
is independent of the sign, the chosen pair, and the spatial volume used to specify the rows. On overlap \(w'=k w\) with smooth nonzero k; the derivative-of-k term vanishes by \(w\times w=0\). Smooth nonzero minors locally cover the field of constant rank two. No orientation of the normal line or global transverse geometric structure need be chosen.

Write \(R=\operatorname{Ad}_g\) and \(\omega_c=g^{-1}\partial_cg\) in the \(\tau_i=e_i/2\) basis. Then
\[
 \partial_c(Rn)=R(\partial_c n+\omega_c\times n),\qquad
 R^{-1}\mathcal B_c(Rn)-\mathcal B_c(n)=\omega_c-n(n\cdot\omega_c).
\]
The missing part is parallel to \(n\). All \(E^c\) are perpendicular to \(n\), so after the actual KS pairing no part of the cocycle is lost:
\[
 (RE^c)\cdot\mathcal B_c(Rn)-E^c\cdot\mathcal B_c(n)=E^c\cdot\omega_c .
\]
Consequently
\[
 H_2(E)=\int_M E^c\cdot(n\times\partial_c n)
\]
is independent of the selected local minors, is invariant under spatial relabelling (a vector density paired with an ordinary 1-form), and satisfies \(H_2((g,\phi)E)-H_2(E)=\alpha((g,\phi),E)\). In particular, **all** stabilizers of every smooth everywhere-rank-two label have exactly zero real phase, including disconnected symmetries. This concerns the vacuum/background character; a finite spin network may still transform under a stabilizer. It does not establish general group averaging or dynamics. It fills the constant-rank-two case without assuming there are no infinitesimal symmetries; it is complementary to [rank three](ks-rank-three-stabilizer.md) and the [rank-one counterexample](ks-rank-drop-obstruction.md). No claim of publication priority.

The local geometry is visibly different in rank one: the internal perpendicular space is now a plane, not a distinguished line. Rotations about the actual electric colour can stabilize E while having nonzero pairing, precisely what the analytic torus family exhibits.

**Verification levels.** Native KSRankTwoNormalPhase checks minor-rescaling with its full first derivative, the true quaternion Maurer–Cartan action for arbitrary unit g and tangent dg, and all three real spatial rows. KSRankTwoPhysicalCharts constructs the normal line of a rank-two matrix from actual minors, proves their proportionality and the spatial Jacobian factor for the scalar density. Smooth patch gluing and compact-manifold integration are the proof above; ordinary analytic adapters are marked separately.
