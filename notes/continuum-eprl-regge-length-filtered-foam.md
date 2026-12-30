[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The full metric-window insertion loses the leading logarithm: a state-independent length gap on the actual hinge

Choose one actual shared tetrahedron ABCV_i in the original four-vertex foam and its AB edge. All other shape and area sums, Lorentz rapidities and virtual spins are untouched. Insert the spectral projector Π_h of the positive quantum AB squared length onto [aT,bT], for any fixed 0<a<1<b<∞. This is a *length* measurement accepting the target classical geometric AB²=T of the specified boundary (dimensionless unscaled AB=1); it is not a hard cutoff on the face spin h. The projected preparation on the original boundary is unchanged. We do not assume that a quantum boundary length has zero variance.

For the resulting actual complex amplitudes Z^Π_n(h) at fixed physical h,

    Σ_(all admissible h) |Z^Π_n(h)| = O_(a,b)(n^(−137/2)(1+log n)^4).

In contrast the unmeasured subcritical sum through any C sqrt(T) with C>0 has signed modulus and sum of absolute values equivalent to (A/10)n^(−137/2)(log n)^5. In that same entire subcritical region, the complementary actual length outcome I−Π has the SAME leading signed coefficient as the identity, and its sum of absolute fixed-h amplitudes also has the same leading equivalent. Thus a measurement on just ONE internal tetrahedron shows what the extra logarithm is selecting: it is absent in the specified finite positive metric-length band. No hidden cancellation by very large h can reinstate the logarithm in the filtered sum, since the estimate for the latter is absolute in h. The unfiltered full zero-source answer is still not obtained, nor are amplitudes treated as positive probabilities.

## State-independent spectrum rather than a test on selected coherent states

Let the two heavy spins be J=T/2 with areas J_A,J_C; let S and H denote the spin s and h operators and write K=H·J_A for one long edge (exchange A,C for the other). As in the previous length packets the definition is L²=2F X F, F=|Q|_+^(-1/2), X=h(h+1)J(J+1)−K²−K, Q=(J_A×J_C)·S. Every step below is on the FULL invariant shape space. There is no coherent-state ansatz. The zero-volume pseudoinverse convention must be kept; discarding a small positive volume window is unnecessary.

On a total singlet, K=−ℓ²_op/2−S·J_A, where ℓ_op²=(J_A+J_C)². Indeed J_A²=J_C² and J_A·(J_A+J_C)=ℓ_op²/2. Thus

    ||K|| ≤ (h+s)(h+s+1)/2 + (s+1)(J+1).

For the last term use Cauchy-Schwarz on the three operator-vector components or the two-spin Casimir bound. Assume temporarily 16(s+1)≤h≤T/16. The right side divided by hJ is ≤(17/16)^2/16+1/8<1/4. Consequently X≥(1/2)h²J² I, with a fixed margin: hJ≥1 absorbs the linear K correction. This also proves that the positive length's nullspace on this band is EXACTLY ker Q, not an additional low-length sector.

The physical raw four-valent Jacobi formula in the preceding packet, with ℓ=h+m, gives ||Q||≤Th(s+1). Indeed its adjacent element is (Th/4)sqrt((s+m)(s−m+1)) times the three dimensionless Heron factors there. For T≥8 each factor is bounded respectively by 9/8, 6/5 and 9/8 under these conditions; the last uses (2h+m−s)≤2h and 2h+s+1+m≤2h+2s+1. Their product is <2, the ladder square root is ≤s+1, and each row has at most two entries. Combining the two exact operator bounds yields the positive-spectrum exclusion

    spectrum(L²) ⊂ {0} ∪ [ Th/(4(s+1)), ∞ )
                  for 16(s+1)≤h≤T/16.

This follows from the quadratic form on (ker Q)^perp, since F²≥I/||Q|| on that subspace. The zero eigenspace is reducing for L², because F vanishes there and acts on the range. In particular Π_h is IDENTICALLY ZERO throughout this interval whenever h>4b(s+1), for all invariant states and all Lorentz histories. In the strict intermediate asymptotics s/h→0, h/T→0 one can sharpen the intrinsic floor to (1−o(1))Th/s using ||K||/(hJ)→0 and the relative Jacobi comparison ||Q||≤(1+o(1))Ths/2 from its same exact coefficients; no strong spectral gap for the *smallest volume* is needed here.

## Contract the true Lorentzian matrices with the bounded observable

Since s_i/n tends to a fixed finite number, choose one fixed B big enough for the selected corner that h≥Bn implies h≥16(s+1) and h>4b(s+1). Thus from Bn through T/16 the single projector algebraically annihilates the entire contribution. From T/16 through the admissible maximum T+O(n), the existing ultra-hard theorem applies uniformly with, e.g., exponent 5/2+1/4: vertices 2 and 4 are rapidly small in OPERATOR norm before contraction, not merely in the ordinary cyclic trace. Arbitrary orthogonal projectors of norm at most one preserve this bound, with the other matrices, the trace dimension and the number of areas costing only polynomial factors. This also explains why the proof does not extend a Jacobi approximation to the top of the coupling spectrum.

On the remaining 0≤h≤Bn use the previously closed genuine Lorentz-vertex trace-ideal bound, including all four outer equal-spin thresholds and the h=0 transition. After dividing by σ=n^(−71/4)(1+log n), three matrices are bounded in operator norm by constants depending only on B, and a fourth in trace norm by O_B(min(2h+1,sqrt(n))). That estimate was obtained on the actual matrices separately and therefore remains valid with Π anywhere in their cyclic contraction, even if Π mixes all magnetic windows. Restoring the hinge factor 2h+1 and summing yields O_B(n² sqrt(n) σ⁴), exactly the claimed one-less-log scale. Linearity gives Z^(I−Π)=Z−Z^Π at each h, and the triangle inequality also controls the difference of their absolute masses. This establishes BOTH subcritical comparisons without rephasing any spin amplitude.

The finite Lean module checks the numerical norm margins and scalar reductions. The replay constructs the full Jacobi, pair-grasp, inverse and long-edge matrices in small true shape spaces and checks the predicted positive gap including the exact zero. The spectral proof and full-domain amplitude estimate are analytic. The conclusion depends on the specified quantum length ordering. It is an operational, conditional probe of the originally claimed metric, not an enactment of a built-in polygon matching rule or a general no-go theorem for EPRL.
