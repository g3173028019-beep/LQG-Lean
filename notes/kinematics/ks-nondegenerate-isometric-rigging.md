[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Gauss and spatial rigging with genuine nondegenerate-background isometries

## Precisely scoped statement

Take a connected closed oriented spatial 3-manifold, compact without boundary. Use the smooth transformation category on compatible embedded graph classes, or the original semianalytic category on the automorphism-saturation of globally real-analytic everywhere-invertible regular triads. Consider the algebraic finite-support module of gauge-invariant spin networks on these backgrounds, with the actual transported finite-dimensional intertwiner carriers (not a fixed-label scalar assumption). Restrict the invariant observable algebra to operators and adjoints preserving this module. We construct a positive Gauss/spatial rigging form satisfying the full adjointness test for these observables, with finite weights fixed by actual components of compact stabilizers. The Hamiltonian constraint, mixed-rank domains, and continuation to invariant observables which take states outside the stated sector are not asserted.

The full-rank [Cartan primitive](ks-rank-three-stabilizer.md) changes by the exact KS cocycle. In the rephased basis \(|s,E\rangle'=e^{i\Theta(E)}|s,E\rangle\) the transformation is pure transport of the spin state and the label, including for a nontrivial continuous isometry. It would be invalid simply to discard the original phase without this step.

## Why the physical little groups have usable sizes

For full rank E, \(q_E\) is its actual Riemannian metric. A base diffeomorphism stabilizing E up to an internal rotation must be an orientation-preserving isometry of q. The internal SO(3) matrix is determined *uniquely* by E and that isometry; there is only the constant ± ambiguity in its SU(2) lift on connected M. The [Myers–Steenrod theorem](https://math.uchicago.edu/~farb/papers/isoms.pdf) makes the isometry group compact Lie. Existence of the smooth SU(2) lift is locally constant under a continuous path of isometries by covering-path lifting. Their lifted group is a finite covering of a union of components of the compact Lie group. Intersecting with the admissible identity components still gives a union of components: paths starting at identity in the lift map to paths in the ambient groups. For a real-analytic triad the isometries and their one-parameter Lie flows are real analytic; hence this identity component is also available in the semianalytic setting. Other labels in its semianalytic orbit have conjugate stabilizers. This is stronger than assuming a finite set of symmetries or arbitrarily assigning a weight to a particular regulator graph.

Let x consist of its background plus a minimally coloured graph support, with its finite-dimensional gauge-invariant intertwiner fibre Vₓ. A bivalent trivial cut is not a support marking; an unmarked analytic cycle has the usual class-function fibre. The label subgroup Hₓ is closed inside the background little group: compact edge images and finite vertex/spin data must be preserved up to finitely many permutations and edge reversals. It is compact Lie. A connected piece fixing the graph acts trivially on its intertwiner fibre: it cannot discretely permute genuine vertices, oriented colour supports or slots, and edge reparametrization fixes endpoint holonomies (conjugation of an unbased circle is harmless). Thus the residual finite-dimensional unitary action factors through the **finite** component group \(\pi_0 H_x\). Let \(c_x=|\pi_0H_x|\) and \(P_x\) be the mean of its unitary action, the orthogonal projection onto invariants. This handles graph stabilizers which mix intertwiner vectors, not only fixed spin labels.

## Rigging form and observable adjoints

For v∈Vₓ, w∈Vᵧ set \(\eta(v)[w]=0\) for different G-orbits. If y=gx, put
\[
 \eta(v)[w]=c_x\langle U_g P_x v,w\rangle .
\]
The value is independent of g. For a finite packet, transfer each projected component back to one representative per orbit; the norm form is the sum of \(c_x\) times their squared fibre norms. It is positive semidefinite, genuinely G-invariant in both arguments, and finite. After quotient and completion this gives one invariant intertwiner block per orbit; it is distributional in the label and is not the Hilbert-norm Haar average over a continuously moving embedded graph.

For every invariant O whose action and adjoint take finite packets to finite packets, a nonzero block \(O_{yx}:V_x\to V_y\) forces both
\[
 m=[H_x:H_x\cap H_y]<\infty,\qquad n=[H_y:H_x\cap H_y]<\infty .
\]
Indeed the finitely many basis vectors of Vₓ have a finite union of output supports. All Hₓ translates of y have nonzero blocks by equivariance and therefore belong to that union. Apply the same argument to the adjoint at y. Put L=Hₓ∩Hᵧ. Closed finite-index L contains the identity components of both groups; its own identity component equals theirs. Hence \(c_x=m c_L,\ c_y=n c_L\) and **\(m c_y=n c_x\)**, even if there are continuous isometries.

To check the sesquilinear adjoint condition one may replace v,w by Pₓv,Pᵧw on both sides because O commutes with the group and η is separately invariant. A diagonal orbit of a pair of labels then contributes precisely the same matrix coefficient m times on the \(O v\) side and n times on the \(O^\dagger w\) side; the displayed weight identity makes these equal. Summing the finitely many contributing pair orbits proves \(\eta(Ov)[w]=\eta(v)[O^\dagger w]\). If a relative overall positive factor is constant on every class linked by a nonzero invariant observable it is physically re-normalizable; no Haar measure on the infinite-dimensional full automorphism group was assumed. This is the compact-stabilizer realization of [Campiglia–Varadarajan's (33), (60), and relative-size criterion](https://arxiv.org/html/1311.6117), rather than a statement about their unresolved arbitrary-rank case.

## A true finite-sensitive Wilson comparison on T³

On the flat cubic T³ use constant standard E. An isometry isotopic to identity acts by a translation: its affine linear part lies in O(3,ℤ) and induces its H₁ action. E is unchanged by these translations, and the only gauge lifts are the two constant centres. Take a single fundamental Wilson loop on an x-circle at transverse (y,z), then a product of n identical Wilson loops at all \((y+k/n,z)\) (period one). Use full SU(2) characters; by Haar orthogonality each is normalized and distinct embedded coloured supports are orthogonal. The circular shifts leave the multi-loop label with \(H_n=S^1_x\times C_n^{(y)}\times\{\pm1\}\); the single has \(H_1=S^1_x\times\{\pm1\}\).

An actual equivariant bounded incidence operator takes the single loop to the product configuration whose transverse array contains it, and has adjoint taking that product to the **sum** of its n possible single-loop constructors. Its norm is √n by counting. It extends to the full orbit of the flat translated background by transport; changing the transport only changes it by the translations already respected. Adjointness therefore **forces** \(c_n/c_1=n\). This is a physical comparison of two different embedded gauge-invariant Wilson graph states in the same nondegenerate KS sector, not an arbitrary rescaling chosen after seeing the answer.

## A continuum of radial labels and a bounded dilation

For λ>0 the authentic coframe obeys θ(λE)=√λ θ(E), so Θ(λE)=λ Θ(E). The bounded unitary acting on the original, not rephased, basis by
\[
 D_\lambda|s,E\rangle=e^{i(\lambda-1)\Theta(E)}|s,\lambda E\rangle
\]
commutes with gauge and spatial transport and \(D_\lambda D_\sigma=D_{\lambda\sigma}\). The total background volume \(V(E)=\int\sqrt{|\det E|}\) is a gauge/spatial invariant, and \(V(\lambda E)=\lambda^{3/2}V(E)\); thus strictly different positive λ have genuinely distinct orbits. The bounded functions of this volume and Dλ act on the corresponding pure-background rigged orbit lines. After fixed normalization they are the coordinate multipliers and the regular translations of \(\ell^2(\mathbb R_{>0,\mathrm{disc}})\) for one fixed shape. Dλ has no strongly continuous infinitesimal dilation generator on a sharp volume/scale state. This is an observable on this constrained **sector**; no local classical dilation generator, full Dirac algebra, or Hamiltonian evolution has been inferred.

**Verification levels.** Native KSCovariantVolumeDilation checks actual cofactor, density, primitive and group law; KSTorusWilsonRiggingComparison checks the genuine torus angular support stabilizers for a single and antipodal double Wilson pair and the two distinct incidence entries. The arbitrary-n coset proof, compactness and analytic graph closure arguments above are mathematical proofs; they are not presented as stock-Lean proofs of the global Lie and manifold theorems.
