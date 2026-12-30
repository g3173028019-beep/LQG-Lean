[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual EPRL four-cell source response versus finite marked null holonomy

This comparison can be made without assuming that the four simplex phases at different interior spins line up. Write S_n(theta)=sum_(an<=h<=bn) W_n(h) exp(i h theta) for the complete conditional four-vertex spin band of #155, including the full noncompact vertices, the shared-tetrahedron shape measurements and the true (2h+1) face factor. Use the normalized autocorrelation of this amplitude in its conjugate area source,
  A_n(delta)= <S_n(theta),S_n(theta+delta)>_(circle) / ||S_n||² .
Fourier orthogonality cancels any h-dependent boundary section phase exactly. This is a correlation of the specified physical spin-source amplitude, not an assignment of positive probabilities to coherent EPRL histories before measuring the area.

Let w(x)=4x² C(x)², mu_j=∫_a^b x^j w(x)dx/∫_a^b w(x)dx, where C is the actual four-cell coefficient from #155. Then
  lim A_n(t/n) = ∫ exp(i t x) w(x) dx / ∫ w(x) dx
for every fixed real t, uniformly on compact t intervals. Its modulus is strictly less than one for any t≠0 since w is positive over a nonzero interval. Thus O(1/n), not O(1), is the resolving scale of the phase source for this actual quantum geometry band.

The real rapidity of the material Regge hinge is q_n=2 artanh(k n^-2), k=1/512. Its conventional Immirzi-weighted hinge phase corresponds to shifting this source by gamma q_n. Directly at that physical scale,
 n Im A_n(gamma q_n) → 2k gamma mu_1,
 n²[1-Re A_n(gamma q_n)] → (2k gamma)² mu_2/2,
 n²[1-|A_n(gamma q_n)|²] → (2k gamma)² (mu_2-mu_1²).
For [a,b]=[1/4,3/4] and gamma=4/3 the finite replay evaluates the positive variance coefficient. No unproved O(1/n) rate for the h-profile approximation is needed: Taylor-expand with the exact finite normalized Fourier weights, use h/n bounded and their first two moments converging by #155; for the last formula use two independent copies or the exact finite variance. Nonzero first-order global phase is distinguished from the physically phase-insensitive fidelity loss.

On precisely the associated classical marked star, #111's real observer meanwhile sees an x impulse tending to 1/512 and a hyperbolic-cosh excess tending to 1/524288: the meridian tends to a nonidentity null rotation after the specified lab transport. Thus the quantum band's area-phase response becomes blind to the physical deficit shift while this concrete frame-marked classical transport stays finite. The result concerns adding the actual hinge phase to a fixed quantum amplitude; it does not compare the entire EPRL theories of two different length geometries or assert that all possible quantum holonomy observables miss the marked impulse. It is an explicit finite regulator bridge beyond inspecting the bare product h q: the full physical four-vertex weights, not a flat spin count, determine the response and its measured coefficient.
