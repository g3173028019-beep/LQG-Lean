[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The real middle EPRL kernel changes sign on its native J^(-1/2) normal scale

Keep the same true rank-one axial invariant tensors and proportional physical spins as the surviving middle cell in ideal-tripod-and-balanced-middle-readout.md. This is not a new boundary chosen to manufacture a negative spin-network sign. At coincident normals the earlier exact answer F₀=d_WB/sqrt(∏d_Wv)>0 scales as J^(−3/2). A sufficiently small positive-normal ball has real integral of order J^(−15/2). There are ALSO disjoint normal neighborhoods of the same scale in which the real part of the very SAME normalized physical kernel is negative, with integrated contribution of order −J^(−15/2). Hence its positive compact region cannot be summed over arbitrary nearby normals using monotonicity. This is signed amplitude interference, not a negative probability or a claim of an exactly vanishing full EPRL vertex.

## Full crossover function for four small but independently oriented boosts

Use the nine positive-spin directed edges and the saturated maximal-spin maps of the earlier DAG (A→B,A→X,X→B,B→Y,B→Z,Y→A,Y→X,Z→A,Z→X). Set j_e/J→s_e>0, κ=1+γ². The tenth magnetic-spin-zero edge supplies its usual scalar kernel, tending to one at this scale. In one root, take normal representatives g_v=exp(K·ξ_v/√J), ξ_root=0, fixing any finite real three-vectors at the other nodes. Orient consistently as in the positive flat contraction. Put

    M = Σ_(e:v→w) s_e (ξ_w−ξ_v)(ξ_w−ξ_v)^T,
    U = Σ_(e:v→w) s_e (ξ_v×ξ_w).

Then the true large-spin limit, retaining all the compact group integrations, is

    F({g_v})/F₀ →
       ∫_(S²) exp[−κ(tr M−n^T M n)/4] cos[κ n·U/2] dΩ(n)/(4π).

M is a symmetric positive matrix and U is the oriented area of the actual conserved spin flow on this graph, not an independent phenomenological phase. In particular U is unchanged upon adding a common vector to all kicks, by the exact equal incident spin sums. Switching a global convention conjugates the pre-average exponential and gives the same real expression. If all kicks are along one axis then U=0, and at a=κ Σs_e|Δξ_e|²/4 the answer is e^(−a)∫_0^1 exp(a t²)dt, positive with tail 1/(2a). Arbitrary three-dimensional kicks do not have this positivity property.

## Derivation from the true minimum-K Lorentz representation

For every spinor edge remove the COMMON node rotations about ξ_v of signed angle γ|ξ_v|/√J. They cancel at the genuine invariant vertex maps, unlike an arbitrary spin-dependent phase replacement. On an individual lifted lowest-K magnetic vector Y_j this amounts exactly to using the centered generator D=K−γ L (adjust both signs in the opposite boost convention). Indeed K·ξ and L·ξ commute, and the latter intertwines the compact action via Y. The transformed edge from v to w is therefore the true compression Y† exp(−iD·ξ_v/√J) exp(iD·ξ_w/√J)Y. The distinction between β_j=γj/(j+1) and γ leaves O(1)/√J in the centered generator, not a new macroscopic drift.

In a rest frame with a chosen coherent spin direction n as the north pole, use the actual principal-series basis p=l−j, q=l−m. On every finite (p,q) set, the lowest-type CG coefficients give L_+/√(2j)→a, K_+/√(2j)→γa+i√κ b†, and D_z/√j→0. Here a acts on q and b on p; conjugation gives the other transverse generator. This is the same explicit near-minimal Lorentz Jacobi algebra as virtual-regge-shell-threshold.md and resolved-minimal-K-transport.md; the α_l² factor is (l²−j²)(l²+ρ²)/[l²(4l²−1)], ρ=γj. Thus only the NONMINIMAL oscillator b is displaced by the centered boost, with vacuum transverse variance κ/2 along any unit transverse axis after division by √j. Its limiting transverse commutator on the north ray is −iκ. These are true representation fluctuations, not an assumption of Gaussian coherent damping for the entire network.

The strong finite-excitation limit also holds for the corresponding unitaries: embed the varying (p,q) bases in the fixed two-oscillator space (orthogonal complement extended trivially); convergence of each self-adjoint generator on the common finite-particle core to an essentially self-adjoint real quadrature implies strong resolvent, hence unitary-group convergence. Compress back to p=0 with no restriction on q. For the actual spin-coherent input |j,n> one gets, in norm, a scalar times that same vector, with scalar

    f_e(n) = exp{−κs_e |Π_(n⊥)(ξ_w−ξ_v)|²/4
                    −iκs_e n·(ξ_v×ξ_w)/2}.

The first term is the vacuum overlap of the difference of two displacements; the phase is their Weyl commutator and cannot be discarded separately on different edges. This applies for every fixed set of ξ by SU(2) covariance. No convergence uniform in unbounded ξ or removal of a graph regulator is used.

Cut at B as in the exact positive flat readout. Dividing the full true vertex by F₀ gives a normalized trace on V_WB of a finite composition of norm-one maximal-spin split/join maps and the actual compressed edge maps. The spin-WB identity divided by its dimension is exactly the ordinary average over spin-coherent directions. On each of those global incoming directions the DAG's maximal splits and joins send products of aligned coherent strands into the same aligned products with no damping. Induct over edges: their aforementioned scalar norm-limit on aligned strands thus multiplies through the contracted graph; all propagated remainders tend to zero in norm because the remaining maps are contractions and the graph is finite. The true tenth φ edge tends to one. Dominated convergence of the normalized trace follows from |F/F₀|≤1. Averaging ∏ f_e and pairing n with −n proves the displayed formula. The same proof permits bounded integration over ξ and smooth test functions by domination. A real phase convention is only needed once at the coincident readout.

## Concrete opposite-sign normal patch for the measured spin preparations

One can make M=t²I exactly without forcing U=0. Restrict to the three scalar coordinate functions 1_A,1_B,1_X on the five nodes, with ξ_Y=ξ_Z=0. Their graph-gradient inner product Σs_e(Δf)(Δg) has a positive-definite 3×3 matrix L because the positive-edge graph is connected and the two other vertex values are zero. Choose columns of any inverse Cholesky square root giving Vᵀ L V=I for the three spatial coordinates. Their alternating form Σs_e(f_v g_w−g_v f_w) is nonzero already on (1_A,1_B): it equals the physical equatorial spin ratio h/J>0. An invertible basis change cannot make the restriction zero. Thus the whitened kicks have M=I and area vector U₀≠0, purely from this very spin flow. Scale them all by t. The true limit reduces exactly to

    exp(−κ t²/2) sinc(κ t² |U₀|/2).

Take t²=3π/(κ|U₀|): the sinc is strictly −2/(3π). This sign is exact, not a quadrature observation. In the reference first flag with the first/last charge on vertex 1 and γ=1.2, |U₀|≈0.66695407, t≈2.40653779, giving −0.0001812320 relative to F₀. Choosing vertex 5 or 7 also gives nonzero negative fringes, reproduced separately in the reflected flag. These negative values are small but not disappearing with J. The norm-reduced amplitude has a positive neighborhood at zero kick and a strictly negative neighborhood at these kicks by continuity of the explicit limiting function. Fix a sufficiently small open product of bounded kick balls around either center. One group root is fixed, including for the example (root Y); the other four genuine H³ measures scale as J^(−6) times their ordinary 12-dimensional kick volumes. Integrating the true kernel over either domain and using the bounded trace gives opposite strict real leading signs at the SAME total order J^(−15/2). The spin-zero YZ wedge remains in the integral even when some center kicks coincide.

This result describes the selected true middle input/output **and its neighboring normals**, not a full sum over all states of that tetra or an outward-facing curved 72-cell amplitude. It identifies a concrete noncommuting Lorentz-boost phase that a positive-only approximation would miss. MiddleCelestialFringe.lean checks the centered Lie/area identities, isotropic exponent and counting. middle-celestial-fringe-replay.py reconstructs all six physical spin-ratio choices and whitening data, independent of the analytic proof of the sign. The integral and Fock contraction argument are analytic, not complete Lean verification.
