[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine KS rank drop: no continuous extension of full-rank rephasing

Work with smooth oriented electric vector densities on the compact spatial torus, the same internal basis and generator normalization as [the full-rank construction](ks-rank-three-stabilizer.md), and Haar-normalized angular integration. In the chart written using standard angular volume instead of the probability volume, rescale all three rows below by its constant density (2π)⁻³. Only an overall normalization changes.

Write b(x)=2+sin x. Take the three spatial rows, in order,
\[
 E_h^x=b e_3,\qquad E_h^y=h e_1,\qquad E_h^z=h e_2.
\]
For h>0 this is everywhere nondegenerate: det E_h=bh². At h=0 it is everywhere rank one. The ordinary gauge transformation g_t(x)=exp(t cos(x) τ₃) fixes E₀ while rotating the two transverse rows of E_h by t cos x. Thus for every fixed real t both E_h and g_t E_h tend to E₀ in every smooth seminorm, because their deviations from E₀ are h times fixed smooth profiles on the compact torus. For very large t their derivatives need not be small at fixed h; choose h after t. No uniformity in t is needed.

**Exact cocycle, independent of the pinch scale.** The Maurer–Cartan form is −t sin(x) τ₃ dx and the only paired row is E_h^x=b e₃. Thus for every h≥0
\[
 \alpha(g_t,E_h)=\frac{1}{2\pi}\int_{0}^{2\pi}(2+\sin x)(-t\sin x)\,dx=-t/2.
\]
For h>0 this equals the full-rank Cartan primitive difference Θ(g_t E_h)−Θ(E_h). The coframe on the unturned family is (h/√b)e₃ dx+√b e₁ dy+√b e₂ dz: it stays bounded, so the obstruction is not merely a divergent matrix norm. The transverse coframes can have different limiting orientations although the two electric labels approach exactly the same E₀.

**Topological obstruction.** Let H be *any* real full-rank primitive for this cocycle, not necessarily Θ. In every smooth neighborhood of E₀, the values of H on full-rank backgrounds have unbounded oscillation: take t with arbitrarily large magnitude, then h>0 small enough to put both backgrounds in the neighborhood. Their H difference is precisely −t/2. Adding a gauge-invariant function cannot repair this. For a circle-valued rephasing, t=2π gives opposite values at the two backgrounds. If both converged to one value in U(1), it would equal its negative. Varying t realizes every relative phase. This concerns the ordinary smooth topology of background **labels**; it is not convergence in the KS Hilbert norm, where distinct sharp backgrounds are orthogonal.

The conclusion extends to any fixed finite collection of charged endpoints: for coordinates x_v replace cos x by cos(x)|∏ᵥ(exp(ix)−exp(ix_v))|². The gauge is exactly the identity on every site, the smooth-label convergence is unchanged, and the nonzero cocycle slope has magnitude at least 1/2 by [the analytic torus argument](ks-rank-one-matter.md). Even after adding these finite probes there is no continuous full-rank rephasing across this particular rank drop. This is not a classification of arbitrary mixed-rank fields.

**Verification boundary.** Stock Lean KSActuallyPinchingTorus checks the physical determinant, exact adjoint SU(2) rotation and squared displacement of each spatial row, genuine Maurer–Cartan pairing before integration, and recovered coframe by cofactors. KSTorusScreeningPolynomial, KSPhysicalTorusPolynomial and KSTorusUnscreenedLowerBound check the Fourier coefficient and the finite-site endpoint argument. The smooth torus integration and topology argument are given above; ordinary real adapters are marked pending separately. We use the KS cocycle (14) of [Campiglia–Varadarajan 1311.6117](https://arxiv.org/html/1311.6117), not a modification of the representation.
