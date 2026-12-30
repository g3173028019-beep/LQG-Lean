[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine trivalent clock calibrates mass fluctuations even when the ENTIRE AL-volume profile is sharp

The single-contact central limit allowed the true volume phase to separate excitation number from intrinsic mass spread. There is also a positive finite-spin preparation on which no volume shot noise exists in the first place, but the real clock's mass spread is provably nonzero. Every single vertex AL volume is an eigenvalue, the chosen positive material volume is fixed, and the total areas in each of the three material directions are fixed. The construction uses the unmodified HLL scalar on an actual trivalent Gauss network, not a model energy assigned to a graph.

## Two trivalent sites, no AL volume anywhere, a live original clock

Between (0,0,0) and (2,2,2) use three cubical paths with step lists XXYYZZ, YYZZXX and ZZXXYY. They share only their two endpoints. Carry spin 1 on the first and spin 1/2 on the other two; the normalized trivalent singlet exists uniquely at each end. Bivalent sites transmit their fixed representations. The resulting closed gauge-invariant theta network θ is normalized by standard Peter–Weyl contraction. All its AL volumes are EXACTLY zero: each bivalent node has no triple, and at a trivalent singlet the oriented triple grasp is a commutator of pair Casimirs that are scalar on the one-dimensional invariant subspace. The vertices on each bent or straight path between the endpoints have a completely missing axis and all HLL scalar/vector words annihilate them, as proved in canonical-dust-wilson-contact-entanglement.md. At the origin the three positive coordinate axes are all present, unlike a bivalent Wilson bend.

At that vertex use the empty negative-y/negative-z square and put the coframe on ±x. Keep the spin-1 representation as the symmetric pair of half-spins 0,1; labels 2,3 carry the y and z halves and label 4 is the fundamental auxiliary. Coupling 0,1 to spin 1, and 2,3 to spin 1, and then both triplets to total 0 gives the normalized old Gauss tensor. With auxiliary spin up, write its coefficients up to an immaterial common scaling in the magnetic basis of pairs of down-spin labels, ordered lexicographically:

    f = (2,−1,−1,0,−1,−1,0,2,0,0).

For D_a=[P_(a2),P_(23)] let L_±=D₀+D₁±D₄ and X_±=−L_±². The Pauli exchange identity gives the actual AL generators Q±T=iL_±/4, so each relevant shifted volume on this state is a common positive constant times X_±^(1/4). Note the old Q kills its Gauss input; this does NOT allow the old Q to be removed from the rooted shifted operator. The exact checked repeated matrix actions give

    X_+² f=3 X_+ f,         X_-² f=19 X_- f.
    (X_+ f)_(0,4)=−2,       (X_- f)_(0,4)=6.

Hermitian spectral calculus on each cyclic span therefore gives X_+^(1/4)f=3^(−3/4)X_+f and X_-^(1/4)f=19^(−3/4)X_-f. Their difference in the indicated auxiliary-down component is strictly negative (up to the common orientation convention); there is no near-cancellation or fitted eigenvalue. The actual trivalent singlet and its spin-one symmetric realization are essential here. The exterior face contains four Haar-empty links, so the one-plaquette trace over the nonzero traceless coframe component has strictly positive norm. The Gaussian scalar channel survives the full Lorentz term by the one- versus two-plaquette parity rule. The other endpoint admits a rotated version, though one active site suffices for the mass witness.

Thus m_θ=⟨θ,Hθ⟩>0 and d_θ=Var_θ H is finite. This is positive energy under the Gaussian Hamiltonian for every β>0 and every real Λ even though V_wθ=0 at ALL sites. The Brown signed expression at the selected site simplifies to (with B=β²)

    β³⟨T_B⟩=a B²−d B+c(1+B)²,     a=||C₀(1)θ||²>0.

There is no λ term at all here because the initial Vθ is zero. Therefore for all except at most two possible positive β this witness activates the absolute Brown Hamiltonian for ALL real Λ simultaneously, with positive signed expectation for sufficiently large β. The possible zeros are just inconclusive tests; a pure ordinary-sheet state or absence of the exceptional β is not claimed. Neither zero AL volume nor this sector is identified with a classical regular spacetime.

## A matched inactive preparation and a fully volume-sharp positive-volume quantum array

Take another normalized network S made of three disjoint skew hexagonal Wilson loops. Each hexagon traverses +x,+y,+z,−x,−y,−z; place them far enough apart to have disjoint links and sites. Label them 1,1/2,1/2 respectively. Every occupied site misses an axis, so S is exactly stationary, and every local AL volume vanishes on S. The directional spin counts match θ exactly: along EACH material axis BOTH states have two spin-1 links and four spin-1/2 links. Hence the three commuting directional sums of the genuine single-link areas agree on θ and S, as do ALL individual AL volumes. The individual locations of occupied links and the intertwiners differ, as they must. Place θ and S on disjoint parts of one fixed material cell so that they are orthogonal. Both states have finite support.

The coherent normalized half-sum (S+θ)/sqrt(2) has fixed zero volume profile and fixed axial area sums, but its true mass variance is precisely d_θ/2+m_θ²/4≥m_θ²/4>0. This follows without an assumption of superselection: HS=0 exactly and ⟨S,θ⟩=0. Now include, in a disjoint, buffered part of the same cell, the nondegenerate four-valent two-square molecule χ of canonical-dust-local-clock-molecule.md in its FULLY occupied state, not in a vacuum superposition. On all branches the AL volume eigenvalues of the entire cell are exactly v_* at that one reference center and zero at every other vertex. All three area totals, including the reference contribution, remain fixed. Write m_ref,d_ref for the actual clock mean and variance of χ. The first two moments on this single combined cell factor across the disjoint local root patches at launch, hence

    E H_cell = m_ref + m_θ/2,
    Var H_cell = d_ref + d_θ/2 + m_θ²/4 > 0.

This is an intrinsic mass spread of a definite **entire volume profile**, not a stochastic variation in total prepared volume or in the three total areas. The θ/S part is an actual geometric superposition of differing connectivity and local edge spins; it is not asserted that a complete holonomy–flux state has fixed mass.

Place K=k³ independently prepared identical cells on a single connected isotropic periodic lattice, with fixed buffers longer than the original root support radius and a fixed microscopic ħ. Because each initial H-image has support in its own cell, the true first two cumulants above add exactly. The local spin-cap leakage orthogonality, finite cap Duhamel estimate and connected-cumulant argument of canonical-dust-contact-fluctuation.md apply verbatim to this product of finite-spin cell states. They require no independence of later interacting cell dynamics. Therefore the actual, untruncated, centered clock H_K/sqrt(K) has a nondegenerate normal spectral limit of the variance just displayed, with NO smearing whatsoever in any of the initial AL volumes. Every cell is prepared with the same finite positive reference volume v_*, so H_K/(K v_*) concentrates around (m_ref+m_θ/2)/v_*. A volume pulse can no longer remove any of this width: it is a scalar on the prepared state. The fluctuation readout uses true time t=ħu/sqrt(K), not macroscopic finite-time recovery of GR. For Brown dust one uses parameters at which the θ witness is active; the reference need not itself have nonzero mean in order for the width bound to hold.

The targeted Lean file certifies the genuine symmetric-spin magnetic matrix products, the two spectral supports and opposite auxiliary flips, and the exact variance decomposition. The infinite-dimensional spectrum, locality, joint geometry preparation and central-limit argument are analytic.
