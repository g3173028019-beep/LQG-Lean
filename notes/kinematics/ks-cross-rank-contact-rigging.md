[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Which KS ranks are superselected? A real rank-two ↔ rank-three intertwiner on spatial S³

## Superselection from compactness of a little group, not from pointwise rank

Use the finite-support KS spin-network domain and the gauge/spatial invariant observable algebra of [Campiglia–Varadarajan, §III.1–3](https://arxiv.org/html/1311.6117), requiring both O and O† to preserve the domain. Let x be a background plus a reduced, finitely coloured graph, not a choice of vector inside its finite-dimensional intertwiner fibre. Let \(H_x\) preserve those geometric labels. If \(O_{yx}\ne0\), the finite-dimensionality of both fibres and the finite supports of O and its adjoint imply that \(L=H_x\cap H_y\) has finite index in **both** \(H_x,H_y\) ([proof](ks-nondegenerate-isometric-rigging.md)). Each little group is closed in the smooth/finite-differentiability ambient group: preserving a given density and a finite set of compact embedded coloured arcs is a closed condition.

If \(H_x\) is a compact Lie group, L is a closed subgroup, hence compact Lie, and \(H_y\) is a finite union of its translates. Conversely interchange x,y. The identity components coincide, so \(H_y\) is also compact Lie. In particular **no admissible observable can couple the union of compact-Lie little-group orbits to its complement**. Unlike the nondegenerate-only truncation, this is a superselected class with respect to the stated full finite-core observable algebra.

On compact semianalytic labels in this class neither rank zero nor rank one has an open region: in any such open patch choose arbitrarily rapidly spatially varying supported internal rotations, about the rank-one colour in a minor patch or in a fixed axis at rank zero. They preserve E and the gauge-invariant spin graph but are not contained in any compact set of smooth/C¹ gauge transformations (unbounded first derivatives; the invariant Abelian one-parameter family itself suffices). If finite matter or graph vertices are marked use a smaller open patch disjoint from them. A semianalytic positive-volume rank set has interior; hence rank ≤1 is null. The [mixed-rank phase proof](ks-mixed-rank-stabilizer.md) gives zero real cocycle on every stabilizer. A choice of orbit transports removes the remaining cocycle on each orbit; when rank is constantly 2 or 3 there is an explicit primitive instead. The finite graph action is trivial on each connected little-group component. Therefore the component-count weights and the positive, adjointness-preserving [isometric rigging construction](ks-nondegenerate-isometric-rigging.md) apply to this whole class. No universal claim about the complement or the Hamiltonian constraint.

## A physical route into this class even when E has rank two everywhere

Suppose the two-plane distribution \(\mathcal D=\mathrm{im}\,E\) of an everywhere-rank-two field is **contact**, not integrable. We give a natural completion to full rank with no auxiliary background left in the result. Choose any positive oriented density µ. Locally choose a unit internal kernel normal n and oriented orthonormal colour basis u,v⊥n. Define horizontal vectors \(X=E(u)/\mu,\; Y=E(v)/\mu\), and \(\alpha_\mu=\iota_{X\wedge Y}\mu\). Changing the horizontal orthonormal pair has no effect; flipping n also flips α. Changing reference density to \(k\mu,\ k>0,\) changes α to α/k. Since \((k^{-1}\alpha)\wedge d(k^{-1}\alpha)=k^{-2}\alpha\wedge d\alpha\),
\[
 \mu_E=\left({|\alpha_\mu\wedge d\alpha_\mu|\over\mu}\right)^{1/3}\mu
\]
is independent of µ. Use this normalized density thereafter. Its α is a contact form with \(|\alpha\wedge d\alpha|=\mu_E\). The Reeb vector is fixed by α(R)=1 and contraction into dα zero; it flips sign with n. Thus
\[
 C(E)(z)=E(z)+\mu_E\langle n,z\rangle R
\]
is an intrinsic full-rank electric density even with a nonorientable internal normal line. Indeed \(\mu_E(X,Y,R)=\alpha(R)=1\). Gauge rotations and spatial diffeomorphisms transport this completed field naturally, including spatially varying internal rotations: the pointwise horizontal area pair and α agree as differential forms after gauge transport. Therefore \(H_E\subset H_{C(E)}\). In the analytic compact setting \(H_E\) is closed in the compact Lie group of the latter; the new [isometry-weighted rigging construction](ks-nondegenerate-isometric-rigging.md) applies without imposing that the rank-two metric lack symmetries.

## An explicit pair with identical automorphism stabilizers as subgroups (not just isomorphic components)

Take spatial \(M=SU(2)\simeq S^3\), oriented left frame \(Y_i\) with \([Y_1,Y_2]=Y_3\) and cyclic, dual σⁱ, and \(\mu_0=\sigma^1\wedge\sigma^2\wedge\sigma^3\).
\[
 E_2(e_1)=2Y_1\mu_0,\quad E_2(e_2)=\tfrac12Y_2\mu_0,\quad E_2(e_3)=0.
\]
Here α=σ³, \(d\alpha=-\sigma^1\wedge\sigma^2\), so the canonical µ_E is µ₀ and the Reeb vector is Y₃. Its completion \(E_3=C(E_2)\) just adds \(Y_3\mu_0\) in colour e₃. Its metric has true orthonormal left frame \(u=(2Y_1,Y_2/2,Y_3)\), with structure constants \((\lambda_1,\lambda_2,\lambda_3)=(1/4,4,1)\). Koszul's formula for this actual left-invariant metric yields the Ricci endomorphism
\[
 64\,{\rm Ric}=\operatorname{diag}(-286,494,-418)
\]
in that frame; stock source explicitly contracts all connection and curvature coefficients. The eigenvalue −418/64 is globally isolated and uniquely identifies the vertical line. Thus the metric orthoprojection onto its orthogonal complement is intrinsic and every isometry of \(E_3\)'s metric preserves that plane. Applying that projection to the spatial vector part of \(E_3\) recovers exactly \(E_2\). Consequently every combined automorphism stabilizing \(E_3\) stabilizes \(E_2\), while natural completion proves the converse. If graph data is also fixed, intersect both groups with the same graph stabilizer. For general left-invariant curvature conventions compare [Milnor, Adv. Math. 21 (1976), §4](https://doi.org/10.1016/S0001-8708(76)80002-3).

**A genuine bounded observable between ranks.** In the rephased bases from the [rank-two](ks-rank-two-stabilizer.md) and [rank-three](ks-rank-three-stabilizer.md) primitives, send \(|s,a E_2\rangle'\) to \(|s,a E_3\rangle'\) for each a, and send all backgrounds outside the first orbit to zero. Equality of the actual stabilizers proves this assignment is independent of representative and bijective between orbits. Its adjoint exchanges the two orbits in the opposite direction. It is an isometric partial isometry, commutes with *every* gauge/spatial automorphism, and it and its adjoint take finite spin-network packets to finite packets. The Hermitian sum with its adjoint has nonzero off-diagonal matrix element between these zero-volume and positive-volume pure KS labels; their Gauss/spatial rigged weights agree because the little groups coincide. Hence **rank 2 versus rank 3 is not itself a superselection rule**, even with the true KS phase included. This is stronger than only noting that a previous necessary support criterion grouped the two ranks together.

This W is an explicit invariant transport between these two global orbits in the specified observable algebra, not an elementary local flux, a dynamical tunnelling rate or a Hamiltonian evolution. We do not infer that every rank-two and every rank-three background communicate.

**Verification levels.** KSRankTwoContactCompletion checks the genuine reference-density law, derivative-of-k cancellation, Reeb equations, nonzero volume and sign ambiguity. KSSpatialSU2RicciRecovery checks the actual Koszul connection and diagonal Ricci tensor (all 9 entries) and invariance of the fixed eigenspaces. Global bundle and Lie-group arguments, compact superselection and transported-operator construction are proved above and by the preceding rigging note, without claiming the full manifold proof was kernel checked.
