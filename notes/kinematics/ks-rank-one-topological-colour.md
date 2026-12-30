[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same degenerate metric, different full KS stabilizer character

Use the normalization of [Campiglia–Varadarajan 1311.6117, (14), (49)–(51)](https://arxiv.org/html/1311.6117): τᵢ is half the corresponding imaginary unit quaternion, and their gauge group and spatial diffeomorphism group are connected to the identity (§II.2). A circle-valued stabilizer can have no global **real** angle even when it is connected to identity inside the ambient SU(2) gauge group. Thus the computation for real test angles does not exhaust the stabilizer.

## Compact physical pair, including arbitrary spatial automorphisms

Take M=S¹ₓ×S² with angular period 2π and dμ=(dx/2π) dΩ/(4π). For smooth n:S²→S² and b a nonzero real constant take E=n(p)X, X=b ∂ₓ times this volume density. Thus div X=0. All such E have exactly the same densitized inverse metric \(E^a_iE^b_i=X^a X^b\). As an internal-valued 2-form E is \(B=(b/(2\pi))n(p)\,\omega(p)\) with \(\int_{S^2}\omega=1\).

For any stabilizer (g,φ), the kernel of B as a 2-form defines the S¹ fibre tangent line, so φ maps fibres to fibres and covers a base diffeomorphism ψ. Since φ is isotopic to identity its action on H²(M) is +1 and hence ψ preserves orientation. Taking the internal norm in the transformation law implies ψ preserves ω, and \(R_g n(\psi^{-1}p)=n(p)\). These are exact conditions, not an assumption that φ is an isometry or independent of x.

Pick a fibre reference slice x₀; \(k(p)=g(x₀,p)\), \(h(x,p)=g(x,p)k(p)^{-1}\). Then h fixes n(p), so
\[
 h=(\cos\varphi,\; n\sin\varphi)
\]
for a smooth **circle-valued** angle. Its fibre winding integer \(m\) is the same at every p. Pair the x component of the true Maurer–Cartan form with the old colour. The x-independent k drops out by conjugation, giving \(2\,d_x\varphi\), so \(\alpha((g,\phi),E)=2bm\). A global real angular test would have missed every m≠0.

Now use the actual homotopy class of the gauge map into SU(2)=S³, not merely its endpoint matrix at each point. The oriented unit-sphere volume pulled back by \((\varphi,n)\mapsto(\cos\varphi,n\sin\varphi)\) is \(\sin^2\varphi\,d\varphi\wedge n^*(d\Omega)\). Its integral over S¹×S² divided by 2π² is 2 for the identity n and one winding; in general it is \(2m\,\deg(n)\). This also follows without choosing a real lift, since the closed 1-form \(\sin^2\varphi\,d\varphi\) integrates to π per winding, and \(n\) depends only on the sphere variable. The map k factors through S² and is nullhomotopic as a map to S³: its smooth two-dimensional image misses a point of S³. Hence g=hk is homotopic to h. Since g belongs to the ambient identity component, **\(2m\,\deg(n)=0\)**.

* **Hedgehog colour** n(p)=p, or any n of nonzero degree: this forces m=0. The real phase is zero for **every** allowed combined stabilizer, not merely the connected stabilizers inside the circle, and not just purely internal transformations.
* **Constant colour** n=e₃: for each m the analytic gauge g(x)=cos(mx)+e₃sin(mx) fixes E. It really is in the ambient identity component: contract it through the unit quaternions \((\cos t\cos(mx),\,\sin t\,e₁+\cos t\sin(mx)e₃)\), 0≤t≤π/2, to a constant, then to identity. Thus the stabilizer character is nontrivial iff \(b\notin\pi\mathbb Z\); if \(b\in\pi\mathbb Z\) every allowed stabilizer has unit phase, although some real phases need not vanish. For the concrete comparison b=π/2, m=1 gives the phase **−1**, versus **+1 for every stabilizer** of the hedgehog with the same X, metric and divergence. A gauge-invariant rigging map must annihilate the first vacuum/background label. Absence of this obstruction is not proof that the hedgehog averaging norm is nonzero.

This is a difference in the internal winding, not a different classical degenerate metric or a propagating degree of freedom. Because the connected ambient gauge condition is crucial, a theory explicitly quotienting by every disconnected large gauge has a different answer. Finitely many charged vertices cannot cancel the constant-colour example: multiply the winding map by a zero-winding smooth real phase chosen to be its inverse at all those vertices; the divergence-free KS flux is unchanged and the resulting gauge fixes their local states pointwise.

## General purely internal stabilizer, globally oriented rank-one colour

Let M be a smooth compact closed connected oriented 3-manifold, n:M→S², and E=nX with the two-form β associated to X closed. The map \(f:M\to S^1\) parametrizes every pure internal stabilizer \(g=\Re f+n\,\Im f\). Put \(z=[d\varphi/(2π)]\in H^1(M;\mathbb Z)\) and c=n⁎[dΩ/(4π)]. Then
\[
 \alpha(g,E)=4π\langle z\smile[\beta],[M]\rangle,\qquad
 \deg g=2\langle z\smile c,[M]\rangle.
\]
The first uses the KS pairing and \(d\beta=0\); the second uses the actual pulled-back volume above, since \([\sin²\varphi\,d\varphi]=\frac12[d\varphi]\). In the smooth gauge category, every z is represented by a smooth circle map and the [Hopf degree theorem](https://web.math.ucsb.edu/~bigelow/books/MilnorDiff.pdf) says degree zero is equivalent to belonging to the ambient identity component. Thus only z annihilating c are allowed, and triviality of **all internal** stabilizer characters is exactly integrality of \(2\langle z\smile[\beta],[M]\rangle\) on that sublattice. This last general statement does not classify arbitrary diffeomorphism stabilizers or nonorientable colour lines. The concrete pair above gave the full finite-automorphism comparison independently of the converse of Hopf's theorem and without any regularity assumption on homotopies beyond the source's category.

**Verification levels.** Fresh stock Lean: KSRankOnePhysicalWinding checks the explicit quaternion filling, endpoints and actual Maurer–Cartan density on a winding; KSRankOneGaugeDegree obtains the exact S³ differential volume from four genuine quaternion derivatives and proves vanishing of the three tangential directions of n; KSRankOneFibreAutomorphism checks the nonzero-base-Jacobian/fibre condition and that the finite reference rotation cancels in the real KS charge. The global topology, connected-component and integral arguments are the proofs above, not automatically machine-certified Hopf classification. No priority claim.
