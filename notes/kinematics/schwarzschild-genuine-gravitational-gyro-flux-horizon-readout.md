[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A gravitational mixed flux–holonomy measurement distinguishes the exactly Wilson-blind Schwarzschild collars

The complete spatial Wilson orbit can agree on an open horizon collar although the future null expansions have opposite signs. Adding the round area or other intrinsic metric scalars does not fix it. Here is a **purely gravitational** remedy, including an actual Gauss-singlet finite AL graph state and its quantum resolution law. The remedy uses a *tangential* triad flux, not external spinor matter. It also works on the exceptional C=1 slices where every contractible holonomy is the identity in a parallel gauge.

## Relational curvature of an oriented flux normal

Use q=dρ²+r²dΩ², s=r'>0, u=n_time(r), γ real nonzero. At a marked sphere point p let N be the oriented unit radial triad flux, T₂ its unit tangential companion dual to a small surface normal to e₂, and e₁ the marked orthogonal tangent direction. Place two nearby radial sites q_± a proper angular arclength ±δ along e₁ on that sphere. Denote by N_± the actual radial-normal flux at each site parallel transported *back* to p with the real connection, in the orientation convention D=d+[A,·]. Then

    N_±=N ± δ(s e₁−γu e₂)/r + O(δ²),
    T₂·(N_+−N_-)/(2δ) → −γu/r.

The same contraction with T₁ returns s/r. These follow directly from the ordinary spherical coframe e=N dρ+r dN and A=γkN dρ+γu dN+(s−1)N×dN. Reversing the convention for an edge reverses the matching parallel-transport convention as well; the displayed formula differentiates the covariantly transported N. With a positive r, γ fixed and s either measured or supplied by q, one recovers both θ_out/in=2(u±s)/r. On the time-reversed constant-C horizon collars the exact gauge equivalence of all A preserves the radial normals everywhere. Thus **any** gauge-invariant observable made only of radial fluxes and holonomy is also identical there; the transverse triad reference in this formula is essential for that family.

## An actual finite SU(2) Gauss sector and actual left fluxes

Use a rooted tree from p to q_+,q_− and a separate self-loop (petal) based at each of the three sites. Tree gauge fixing is an exact isometry from the fully Gauss-invariant graph Hilbert space onto L²(SU(2)³,Haar³)^Ad, where each leaf petal is transported to p. At each site arrange its physical dual disk to cut only the outgoing petal germ transversely, with the other petal germ and the tree connector tangent to the disk (the connector follows the sphere at both radial sites and is tangent to the transverse disk at p). Piecewise analytic petals can be returned outside a small disk and end along it. The selected endpoint flux is the corresponding magnetic generator J on this spin-j loop, up to the known sign/one-half puncture factor which we calibrate out. Choose the petal word orientation giving the left action; exchanging left/right also exchanges the dual-index convention. Transporting a leaf flux to the root multiplies by the independent tree holonomy's adjoint matrix and after reduction gives that petal's left J. There is no independent unphysical color frame at each site, and no borrowed external charge.

In each actual spin-j Peter–Weyl block V_j⊗V_j*, prepare the Hilbert–Schmidt unit vector B_j(n)=|j,n⟩⟨j,n|, represented by its normalized matrix coefficient on SU(2). We use the coefficient convention in which left J acts on the ket index and conjugation takes B_j(n) to B_j(Rn). A convention with conjugate matrix coefficients gives the equivalent dual. The three directions at the root are n₁=T₂, n₂=N_+, n₃=N_− for the given classical connection and triad. Project the tensor product with the actual simultaneous conjugation Haar projector and normalize, giving a **pure singlet**, not a gauge-twirled mixture of charged sectors. Its norm is positive. The two local end contributions to each isolated petal have opposite Gauss expectation, so the preparation is compatible with, but does not replace, this exact projection.

The bounded self-adjoint fixed-spin invariant operator

    Z_j=[J^(1)/j] · [J^(2)/j−J^(3)/j]/2

uses generators on separate loops in each contraction. It measures genuine shared-frame flux data. At small δ the classical value z=n₁·(n₂−n₃)/2 satisfies z/δ→−γu/r.

## Quantum precision and the exact critical state distance

Between any two unit spin directions, the matrix-coefficient packet overlap equals |⟨j,n|j,m⟩|²=[(1+n·m)/2]^(2j), by the 2j-fold symmetric-power realization. The normalized overlap of two projected 3-loop states is therefore exactly

    I_j(n,m)/√[I_j(n,n) I_j(m,m)],
    I_j(n,m)=∫_(SO(3)) ∏_{i=1}³ [(1+n_i·R m_i)/2]^(2j) dR.

Compare the two actual vacuum data with u=±u₀, u₀>0, the same q and the same r. As δ→0,j→∞ the three-point leading directions are (T₂,N,N). Both T₂ and N are present, so they fix a trivial SO(3) stabilizer and the residual rotation bandwidth is j^(-1/2) independently of δ. At √j δ→b in [0,∞) the exact pure-state overlap tends to

    exp[−4 b² γ² u₀²/r²].

In particular no measurement on a single copy of these two prepared singlets distinguishes them at √j δ→0, whereas at finite b the corresponding trace distance is sqrt[1−exp(−8b²γ²u₀²/r²)]. At √j δ→∞ the overlap tends to zero and the single Z_j/δ readout achieves separation. This is a genuine sign-sensitive signal even for spatially flat A; the distinction resides in transported **triad** orientations. We do not infer equal quantum distributions of every Wilson multiplier in these specially prepared flux states from equality of their classical connection centers.

For the critical formula take R=exp((w×)/√j). Each kernel factor is (1−|n−Rm|²/4)^(2j). The order-δ branch differences in the last two labels are ±δ Δ, with Δ=−2γu₀ e₂/r. Their leading squared discrepancies for the two leaf labels sum to 2|w×N|²+2b²|Δ|²; the root adds |w×T₂|² and no shift. The common Haar Gaussian cancels against the self-normalizations, leaving exp(−b²|Δ|²). In coordinates T₂=e₂,N=e₃ the orbit Hessian is 3w₁²+2w₂²+w₃². Outside a fixed neighborhood of identity the product is uniformly exponentially small. Within it the overlap weights are bounded by Gaussians by the two nonparallel limiting axes. For √j δ→∞ the infimum of the joint squared mismatch is ≥c δ²: any rotation making all discrepancies o(δ) would need R=I+O(δ), and its one common w×N cannot cancel the two opposite Δ. Split dist(R,I)≤Cδ and its complement as for the preceding Hall packets. Their unnormalized contributions relative to j^(-3/2) are bounded by O[(√jδ)³ exp(−c jδ²)] and O[exp(−c'jδ²)] respectively.

## One actual flux measurement, not just theoretical distinguishability

Uniformly for these frames, the projected state obeys ⟨(Z_j−z)²⟩≤C/j. To see this, insert Z_j and Z_j² between the unrotated product bra and rotated ket inside their Haar normalization. For a single ket spin-j coherent block normalized by its nonzero overlap, the weak vector J/j equals

    μ(n,m)=[n+m−i(n×m)]/(1+n·m).

This follows by a rank-one Pauli contraction. For a product of two components it is (1−1/(2j)) μ_a μ_b+[δ_ab+i ε_abc μ_c]/(2j), by separating equal/distinct tensor factors. The bra index of B_j(n) supplies the conjugate overlap without a J insertion. Thus around the identity the centered quadratic integrand divided by the uninserted weight is bounded in absolute value by C[dist(R,I)²+1/j], since μ(n,Rn)=n+O(dist(R,I)) and the leading classical value cancels. The far tail still decays exponentially: denominators in the weak values consume only finitely many of the 2j overlap factors near a vanishing overlap. Integrating against the positive self-pair Haar weight proves the bound above. Chebyshev gives Z_j/δ→−γu/r in Born probability when jδ²→∞.

This is a finite graph, calibrated dual-flux measurement of a prescribed spherical classical sector. The large-spin and small-distance comparison is a **semiclassical double limit**; shrinking a geometric disk while raising the spin requires an appropriate Planck-scale limit if its expected absolute area is to match the same smooth metric. This is not an assertion of arbitrarily sharp finite-Planck-area sensors or a continuum physical Hamiltonian construction.

**Native vs analytic.** ALSphericalMixedFluxGyro multiplies actual Pauli/projector matrices to obtain the coherent weak numerator and overlap polynomial; it verifies finite symmetric-power count, Gauss Hessian, sign-sensitive opposite-displacement residual and readout. Tree reduction, Haar asymptotics and the uniform projected-state variance are analytic.
