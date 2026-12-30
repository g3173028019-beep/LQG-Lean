[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The first material-rod shear forecasts a later four-dimensional Ricci-scalar difference on the very same central proper-time geodesic

In the inhomogeneous Λ=0 slice of canonical-dust-gauss-reservoir-shear.md the first difference −8H_*/75 is a material-coordinate aspect-ratio rate. It is possible to ask a separate question WITHOUT confusing that rate with a curvature effect: do the two Einstein–matter solutions genuinely produce different scalar geometry on the central normal geodesic, where both dust velocities and both matter stresses initially coincide? Yes. The first difference is quadratic in proper time, with an explicit coefficient independently recovered from the synchronous Hamiltonian constraint. A local actual HLL mass/volume reading has the same ordered continuum-time jet.

## Compare invariant scalars along the center, not coordinate components of two metrics

Use common initial q=δ,K=−H(x)δ and the same normal energy E=3H²/g, momentum j=2H'/g, g=8πG, on the periodic trace-reversed pair of the previous note. Here H(x)=H_*[1+cos(H_*x)/4]. Choose future synchronous normal geodesics from that shared initial slice. The plane x=0 is marked by a strict maximum in the x-direction of the initially measured E; all of its points are equivalent under the unaffected material translations. Reflection and the transverse symmetries force j_i=0 there in each development for as long as it is smooth. Its Brown proper-time worldline and its Gaussian normal proper-time worldline both coincide with the respective central unit normal geodesic. Hence a discrepancy of R^(4) along it is a Lorentzian scalar comparison, not a comparison of coordinate-time derivatives at unequal lapses. Existence here is local before a dust caustic; analytic positive-density Brown dust and Gaussian reference data have the respective regular Einstein–matter developments, as in canonical-dust-common-metric-two-curvature-ranks.md.

In synchronous frames Gaussian material has S^G_ij=0; it can still carry j_i. Brown pressureless timelike matter has S^B_ij=j_i j_j/E identically. On the initial slice their only differing spatial stress is s(x)=j²/E in the xx entry. At x=0, s=s'=0, but s''=2(j')²/E>0. Derivatives on x are ordinary normal-frame length derivatives at this flat initial slice. In particular the difference is NOT a pointwise nonzero pressure term inserted at the center.

Let Θ_ij=q'_ij/2 in synchronous time. Normal-coordinate conservation in either solution gives
    E'=−D_i j^i−tr(Θ)E−Θ_ij S^ij,
    j'_i=−tr(Θ)j_i−D_j S^j_i .
Write Δ for Brown minus Gaussian. At the common initial slice ΔE'=−H s and Δj'_x=−s', with the transverse differences zero. The initial metric, its first derivative, E and j are common AS FUNCTIONS, so when differentiating the divergence at the central point all differing terms reduce to Δ(D_i j^i)'=−s''. At that point ΔE'=0; also Δ(tr Θ)'=0 by normal Raychaudhuri since E, S and Θ coincide there. The spatial stress and its first time derivative at the center vanish in both models, because S_G=0 and the Brown central geodesic has zero j at all times. Thus
    ΔE''(0)=s''(0)=2[j'_spatial(0)]²/E(0).
Here the last j' is the INITIAL spatial derivative of the common momentum; no time derivative of zero central momentum is being squared. The trace Einstein equation at the center is R^(4)=gE in both solutions. We obtain the invariant result

    Δ(d²R^(4)/dτ²)(0) = 2g [∂_x j(0)]²/E(0)
                        = 2g E(0) [Δ(d log(ℓ_x/ℓ_y)/dτ)(0)]²
                        = (8/75) H_*⁴ .
    ΔR^(4)(τ,center) = (4/75) H_*⁴ τ² + O(τ³).

The zeroth and first central scalar derivatives agree. In particular a redefinition of the common initial clock rate cannot generate this result. Reversing the sign of the rod gradient reverses the signed first material shear but leaves this invariant coefficient positive.

## Independent spatial curvature check

The same difference has a separate route using only slice geometry. The synchronous Einstein evolution with the common initial metric/second fundamental form gives
    Δq''_ij(x)=g s(x) diag(1,−1,−1)_ij
at launch: the matter contribution to q'' is 2g(S_ij−q_ij(tr S−E)/2). On the initially flat slice the linearized scalar curvature is ∂_i∂_j h_ij−Δ_flat tr h. Since q' is identical in both developments, its quadratic second-variation terms cancel. Therefore
    Δ(R^(3)_normal)''(0)=2g s''(0)=16H_*⁴/75 .
This is twice the spacetime-scalar coefficient; the two curvatures are not interchangeable. Equivalently differentiating the normal Hamiltonian constraint twice uses Δ(tr Θ)'=Δ(tr Θ)''=0 at the center and the shared isotropic initial Θ, recovering precisely the same number. The slicing used in the spatial comparison is explicitly the common normal proper-time slicing.

## Actual HLL readings and order of the limits

At the marked symmetry point the normal and comoving worldlines coincide in each solution and matter momentum is zero. This also holds in that solution's material slicing: transverse reflections forbid a spatial T-gradient there. The regular physical continuum observables therefore obey h_G/sqrt(q)=E_G and h_B/sqrt(q)=E_B along the marked trajectory. Measure the original local positive physical Hamiltonian density and the original vertex AL volume on identically prepared copies; use bounded calibrated readings equal to their smooth values on the positive regular collar. No joint spectral projection of noncommuting local energy and volume is required.

For this two-time-jet statement use the finite smooth, globally regular periodic preparation with H periodic, exact discrete Gauss and fixed small mesh μ from the preceding note. Every cell has positive timelike and nondegenerate margins initially; for each fixed μ a sufficiently short true principal flow preserves a collar. Local variational consistency of the original full nonlinear stencil, including nested Lorentz terms, and its iteration through two time derivatives are established in canonical-dust-real-graph-normal-volume-acceleration.md. Semiclassical propagation on this finite regular chart identifies the readings from the actual physical unitaries first at fixed μ and fixed sufficiently small normalized τ, then by their forward three-time finite difference. Consequently taking the semiclassical limit for each reading, then the three-time spacing to zero, then μ→0, gives 8H_*⁴/75 for the difference of the central mass/volume scalar second derivatives, with the conventional normalizations above. At fixed microscopic ħ, the alternative normalized large-area scaling requires t_phys proportional to sqrt(J)τ at Λ=0 and the density normalized accordingly; it does not say a single finite-J state agrees for all refinement depths. One can choose finite parameters in that order to distinguish the signals, but no positive n-uniform finite-time nonlinear continuum estimate is claimed here. The compact Gauss extensions preserve any prescribed finite local classical jet, but an exterior with singular cells is not used to assert globally regular quantum propagation for this second-order comparison.

The Lean leaf checks the exact second-jet identities, stress Hessian, independent spatial variation and rational coefficient. Einstein conservation, the normal/worldline identification and actual-graph ordered reading remain the analytic part.
