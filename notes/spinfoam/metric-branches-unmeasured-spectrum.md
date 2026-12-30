[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Both signs of intrinsic curvature are reached by the original complete unmeasured transfer, at exactly the same sixty face colours

Use the fixed-h symmetric all-six-middle-star 36/36 result just established in uniform-middle-star-full-propagation.md. This companion advances from single shape existence to **all 128 pointwise-reflected geometrical branch assignments simultaneously, at one common axis length**; in particular the actual full source-free amplitude reaches both signs of the intrinsic six-hinge curvature at the same spin labels. It also supplies genuine positive spectral support and all-even-depth relative return on these geometric rays. No colour or shape restriction is made on the *propagating* transfer, and none of these statements says the principal eigenvector is a selected branch geometry.

At each of the 12 actual matched edges the physical area equation has both acute and obtuse roots, as proved in star-cap-opposite-curvature.md. They share the same regularity margin on the whole fixed I axis-length interval (with the adjusted uniform lower at the smaller endpoint). A reflected shape assignment is one root choice on each of 7 reflection orbits, hence 128 distinct labeled full metrics. The low/high choices on the shared matched edges are fixed under reflection. The complete all-radial nonnegative half sewing proof of (1) in uniform-middle-star-full-propagation.md works for either geometric ray on each of these edges: it uses congruence of the two tetrahedra at the chosen root, not the sign of their dihedral cosine. The normalized crossing vector and its polynomial do not change when the root changes.

Apply the previous cross-ratio/negative-log proof to both root curves for each of the seven R matched edges. Both curves are compact uniformly nondegenerate, and the same boost uniqueness and moment-map derivative bounds apply independently. There are only fourteen such functions. The log of each actual normalized crossing-ray overlap is ≤0, so a lower on the sum of ALL fourteen with the physical multiplicities provides the same lower for every subset selecting one root per edge. The uniform log-radius sublevel integral proves the complete fourteen-term average is ≥−CJ. Thus at one common ℓ in I EVERY one of the 128 reflected metrics has its genuine full one-way matrix coefficient

    μ_(b,σ)=<z_(b,σ), T_h x₀> ≥ M_J := c_gamma J^-90 exp(−C_gamma J) >0.       (1)

Here x₀ is the actual bivalent mirror source and z_(b,σ) the actual normalized geometric cap ket, vectorized as a rank-one positive half operator in the full pointwise-mirror cone. The actual face weights and whole internal sums are unchanged; in particular the shared cut has the two real nonmatching middle radial excitations but no midway observation. Constants are uniform in the compact b/J and true a_e/J boxes. At the all-acute and all-obtuse assignments, the same sixty external spins have opposite intrinsic Regge deficit signs on every one of the six interior middle hinges, and even the classical intrinsic SO(3) loop traces differ uniformly. Both of those exact metric rays have strict (1), not merely area-block occupancy. This does not identify the physical propagated state with either ray.

## An actual outgoing shape test and spectral interval

For a fixed b, the finite positive operators E_σ=|z_(b,σ)><z_(b,σ)|/128 give a genuine exterior gauge-invariant coherent POVM, with complement I−ΣE_σ≥0, since each rank-one projector is ≤I. This does not assume the 128 metric coherent rays are orthogonal or that the outcomes determine a sharp curvature. In the actual normalized outgoing state ψ=T_h x₀/||T_h x₀|| its corresponding geometric test probability is

    Pr(E_σ)=|<z_(b,σ), T_h x₀>|²/(128 ||T_h x₀||²) ≥ M_J²/(128 ρ_J²) >0,

where ρ_J=||T_h|| is the **full** original norm. This is a legitimate positive external readout (no intermediate cutoff). It differs from an assertion that the outgoing state's sharp simultaneous Casimir-sign observations must reproduce one of the branch bit strings, which has not been shown. At different b the output colour sectors are orthogonal, so these POVMs can also be combined blockwise with the same individual test normalization.

By the genuine reflected CP cone every z_(b,σ) has <z,T_h z>≥0. Full self-adjointness and (1) imply ||T_h z||≥M_J. Let E be the actual spectral measure of S=T_h/ρ_J at such a unit z; it has E[x]≥0 and E[x²]≥(M_J/ρ_J)². Put q_J=(M_J/ρ_J)²/4. For the positive and negative parts of x on [-1,1], E[x_+]≥E[x_-], and E[x²]≤E[x_+]+E[x_-]. Thus E[x_+]≥2q_J. Also E[x_+]≤q_J+Pr(x≥q_J), hence

    ||1_[q_J,1](S) z_(b,σ)||² ≥ q_J >0.                           (2)

This is a bona fide positive spectral interval on the ORIGINAL FULL Hilbert space, not the top of a compressed star model, without needing any bound on a spectral gap. Since b ranges over ≥cJ distinct true area labels, choose one regular metric ray from each. They are mutually orthogonal by actual colours; the trace of the full positive spectral projector compressed solely as an EXTERIOR test to this geometric family is ≥cJ q_J. We do not infer that there are as many independent positive spectral directions as these rays when the trace bound is small.

At every positive integer k, the actual source-free even-depth self-return on any such metric ray satisfies

    <z,(T_h/ρ_J)^(2k) z> = E[(x²)^k] ≥ (E[x²])^k ≥ (4q_J)^k >0

by convexity. For the true adjacent even/odd mean (S^(2k)+S^(2k+1))/2, the spectral integrand is nonnegative and (2) gives lower q_J^(2k+1)/2. These are ordinary unmeasured depth returns with unrestricted intermediate labels. Neither the one-band normalization nor an artificial geometric-source penalty was substituted for ρ_J. The resulting respective scalar bounds can be tiny. The global principal occupancy, physical continuum-time normalization and any 4D vacuum Regge interpretation are still independent open issues.

Verification: MetricBranchesUnmeasuredSpectrum.lean checks the positive spectral mass inequality after the scalar spectral moments, plus actual branch counts. The rest reuses the real original graph, uniform uncut crossing bound, complete half identity and exact paired metric polynomials established in the preceding two companions. No new numerical integration or full build is needed.
