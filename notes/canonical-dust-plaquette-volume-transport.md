[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original HLL propagation between distinct graph sites: a single launch records definite positive volume on three stationary Wilson receivers

The earlier zero-to-positive volume transition was localized at its launch star. Here the three OTHER corners of its emitted face are independently prepared receivers. Each has zero volume, has an exact zero local physical clock on the input, and is forever inactive if the emitter is not prepared. With the emitter present, one unforced evolution gives a simultaneous definite positive AL-volume reading on all three receivers, including the diagonally opposite site. Both original dust clocks and any β>0 work at sufficiently large but finite |λ| (λ=2Λ/κ), with physical ħ fixed. The actual oscillation frequency depends on the sum of the active receivers' volumes. Uniformity is over larger surrounding graphs, not a continuum or small-cosmological-constant limit.

## A disconnected initial preparation on one connected cubical material graph

Start with the finite three-path Gauss theta of canonical-dust-strong-volume-transfer.md in the positive octant. Its central site c=(0,0,0) has j_x=1,j_y=j_z=1/2 and V_c=0. Its opposite endpoint has the z axis missing; all intermediate sites are bivalent. The original h_c is the only possibly active local root. The negative y,z face has corners c, p=(0,−1,0), r=(0,−1,−1), q=(0,0,−1). Every one of its four links is initially empty.

At any selected subset S⊂{p,r,q}, place an independent fundamental Wilson character on a small closed rectangle passing straight THROUGH the receiver along +x and −x. To exhibit disjoint loops, take at p the x interval [−2,2] and close it at y=−3 (z=0), at r close the same interval at y=−3 (z=−1), and at q close it at z=−3 (y=0). The rectangles share neither vertices nor links with each other or the launch network. They do not use any face link. Take a periodic ambient box large enough not to identify these finitely many nodes. The physical gauge-invariant input χ_S is the normalized product of the launch network and these unit-norm characters. Call ξ_S the competing initial preparation with the same receivers but NO launch network. Both preparations coincide on the incident edges of the diagonal receiver r: in fact their factors on the receiver loops and on the four incident y,z legs there are identical.

Every initially occupied receiver has only the x axis (both orientations) at its marked site. On the whole preparation every other star besides c misses at least one axis too. By the full coframe cancellation in canonical-dust-wilson-contact-entanglement.md, not merely the diagonal value of V, Hλχ_S=h_c,λχ_S and Hλξ_S=0 for both true clocks at any parameters. Every initial volume is exactly zero. Recording at a receiver means measuring an actual AL-volume operator, not an added probe Hamiltonian.

## What one selected outgoing physical scalar component carries through the graph

Denote by φ the normalized nonzero exterior-face state for the old emitter: with C_c the FULL local scalar without λV, including the nested Lorentz word, k=⟨φ,C_cθ⟩>0 and V_cφ=vφ, v=ν√2. These facts follow from the actual six-index contractions in CubicDustSpontaneousVolume.lean. Let Φ_S be this same function times the independent receiver characters. It stays normalized. On the selected single-face spin-parity block, the only contributing term of the full scalar is the Euclidean exterior face. The Lorentz term has two-face parity, the cosmological term has zero-face parity, and the rightmost coframe acts on the launch star only. Integrating disjoint edge factors consequently gives exactly
    ⟨Φ_S,C_cχ_S⟩=k
for EVERY S; no sensor is added to, or removed from, the Hamiltonian.

At a receiver in S the outgoing state has the two straight x legs of the old wire and the two y,z legs of the newly emitted face, all four of spin 1/2. Its closed Gauss tensor is the wire epsilon cup times the face cup. Up to orientation the centered physical grasp is Q=(J₀−J₁)·(J₂×J₃). In the total M=0 four-index basis, D= [P₀₂,P₂₃]−[P₁₂,P₂₃], Q=iD/4. The two independent Gauss basis cups f and g in the accompanying leaf obey −D² f=12 f, −D² g=12 g. Thus the ACTUAL volume is w=ν(3/4)^(1/4)>0, including for the original cup product; its value is independent of which signs the two face edges take. An unoccupied receiver has only the two face legs and stays at exactly zero on Φ_S. Every remaining star has a missing axis. Therefore these are simultaneous commuting physical readings:
    V_cΦ_S=vΦ_S,  V_jΦ_S=wΦ_S (j∈S),  V_jΦ_S=0 (j=p,r,q not in S),
    V_total Φ_S=Ω_S Φ_S,   Ω_S=v+|S|w.
The four readings are at distinct material sites; no recoupling of a single-node basis is counted as spatial propagation.

## The frequency and an actual unconditional receiver signal under the untruncated physical Hamiltonian

Set Gλ=Hλ/|λ|, ε=1/λ and τ=|λ| t_phys/ħ. The root proof in canonical-dust-spontaneous-volume.md applies at c to the actual input and test: it uses A=(h_c,λ/|λ|)^4 on finite-spin vectors, the positive fourth-root spectral inequality on V_c=v, and the zero-volume estimate on χ_S. Since all other roots annihilate the launch state,
    ||Gλχ_S||=O(|ε|^(1/2)),   ⟨Φ_S,Gλχ_S⟩=ε k+O(|ε|^(3/2)).
On Φ_S the only potentially active local roots are at c and at S. Here their local AL volumes are all strictly POSITIVE. For each such site l with eigenvalue u_l, the genuine positive-root inequality
    ||(h_l,λ/|λ|−u_l) Φ_S|| ≤ ||[(h_l,λ/|λ|)^4−u_l⁴] Φ_S||/u_l³=O(|ε|)
uses finite signed word norms only. All sites with a missing axis annihilate Φ_S exactly. Summing the finitely many terms gives ||(Gλ−Ω_S)Φ_S||=O(|ε|). No localization of the full subsequent evolutions onto this handful of sites is assumed.

The domain-vector spectral bound for the testing evolution is ||(exp(iσGλ)−exp(iσΩ_S))Φ_S||≤|σ|O(|ε|). Integrate the launch amplitude once against Gλχ_S. On every compact τ interval this gives
    ⟨Φ_S, exp(−iτGλ)χ_S⟩
      = [k/(λ Ω_S)](exp(−iτΩ_S)−1)+O_T(|λ|^(−3/2)).
This is not the two-state Hamiltonian approximation: the remainder uses the true unitary and allows leakage to arbitrary spins and sites. The order-|λ|^(-2) exclusive probability is 4k² sin²(τΩ_S/2)/(λ²Ω_S²) + O_T(|λ|^(−5/2)). The frequency includes every receiving site with positive volume, not just the emitting star.

In particular choose S={p,r,q} and τ=π/Ω_S. For any sufficiently large fixed |λ| the probability of the simultaneous geometric event
    V_c=v,   V_p=V_r=V_q=w,   V_total=v+3w
is at least k²/(λ²Ω_S²)>0, since its spectral subspace contains Φ_S. Measuring just V_r is even less restrictive. With the emitter absent, the very same local event V_r=w has probability zero at all times, since ξ_S is stationary. This is a concrete sender-to-receiver effect using independent initial preparations and an unconditional local readout. There is no postselection on central spins or on the other receivers, external pulse, repeated measurement or matter–matter coupling. The finite fixed input and testing networks have finite mass moments at that fixed λ and zero/finite initial AL volumes independent of the ambient box side. The argument concerns a regulator-scale one-face transfer at a finite fixed proper time; it gives neither a relativistic speed nor propagation across an arbitrarily long lattice.

The finite Gauss grasps and distinct face geometry are Lean-checked; transfer through the genuine fourth root, finite-time error and Born bound are the accompanying analytic steps.
