[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A truly local finite-mass, finite-volume HLL proper-time signal on arbitrarily large cubic graphs

The previous four-rod tube gave a fixed-volume clock at fixed graph and a fixed mass/volume ratio on increasing graphs. Its volume grew with the period. There is a different, strictly local preparation whose *actual mass and volume scales and whose Wilson measurement range are all uniformly bounded*, even on isotropically growing n×n×n graphs. It permits a genuine positive compact spectral band and an exact finite material-volume event at the same nonzero physical time. The occupied boundary is bivalent and volume-degenerate; only the center carries noncollapsed three-geometry. This is precisely the distinction between a local regular region and a lattice regular at every occupied site.

### Two microscopic ordinary loops

At the origin v draw the square on (+x,+y) and the square on (−x,+z). Both are Wilson loops in the fundamental representation. They share only v; the square on (−y,−z) is still fully empty, sharing only v with them. Their product χ=tr U_(+x,+y) tr U_(−x,+z) is a normalized invariant spin network. Each trace is real and centered unit variance under Haar, and they use distinct edges; the zero-spin vacuum Ω is orthogonal to χ. The bounded pure geometry observable W=M_χ has ||W||≤4 independently of the surrounding lattice and WΩ=χ. There are eight half-spin links and seven occupied sites: six bivalent and one four-valent. The pairing at the latter is exactly (+x,+y)(−x,+z), the previous two-epsilon intertwiner. Therefore the state has **exact**, n-independent eigenvalues

    V_v=V_tot=v_*:=ν sqrt(sqrt(3)/2)>0,
    V_u=0 (u≠v),  and the eight-link spin/area pattern specified above.

The exterior square calculation of canonical-dust-tube-clock-activation.md is unchanged at v: the new loops outside v do not change the local old magnetic singlet, the selected new plaquette, or the AL insertion. Orthogonality by edge center parities does not depend on global winding. HLL's complete Gaussian physical clock at every β>0 and real Λ acts nontrivially there. The Brown signed-mass identity of canonical-dust-tube-brown-wilson.md applies with the local constants of THIS preparation, not by copying numerical Lψ norms from an infinite tube. Its Euclidean a₀ remains strictly positive. The Brown clock is covered whenever that local signed expectation is nonzero, including all but at most two positive β for Λ=0, and all sufficiently large β uniformly in Λ. No ordinary-sheet assertion is obtained from an absolute quantum root alone.

### Uniform physical-time geometry and mass, without any postselection

Use the genuine positive form-sum Hamiltonian H_n on the finite periodic graph. Its star terms are h_w=(T_w†T_w)^(1/4) with the standard local closure, T_w the HLL signed radicand. If all six edges at a site are empty, the rightmost volume insertion kills χ even with one auxiliary edge, so both T_wχ and h_wχ vanish. At the bivalent sites we do NOT assume this. The finite Peter–Weyl words T_wχ and T_w²χ have norms independent of n once the fixed neighborhoods embed without wrap. Define uniform bounds

    m=(||T_vχ||²)^(7/4)/(||T_v²χ||²)^(3/4)>0,
    S=(Σ_(seven sites) ||T_wχ||^(1/2))²<∞.

Spectral Hölder at the one active center gives ⟨H_n⟩≥m, and ||H_nχ||²≤S by the triangle inequality on the initial state and the local fourth moments. These are genuine ħ-fixed finite mass bounds, even as the graph grows without bound in ALL three directions. They are not energy divided by a growing volume. In particular m²≤S. Let P_geom be the exact joint shell of the eight half-spins (all other spins zero) and the stated local AL volumes; P_geom χ=χ. The spectral norm estimate ||(exp(−itH_n/ħ)−1)χ||≤|t|sqrt(S)/ħ gives

    Pr_uncut,t(P_geom) ≥ 1−S t²/ħ².

At a genuine time t=η ħ m/S (0<η≤1), the Wilson protocol uses the two inputs exp(±iπ V_tot/(2v_*))(Ω+χ)/sqrt(2). Half their Wilson-mean difference in the proper sign is ∫sin(tE/ħ) dμχ,n(E). Positivity of E and sin x≥x−x²/2 give an n-independent signal ≥(η−η²/2)m²/S. Simultaneously the uncut occupied branch retains probability ≥1−η²m²/S of its original finite-volume and area pattern. The same physical time and volume work on every sufficiently large graph. This reads an evolving phase relative to a stationary vacuum: it does not claim that the molecule's mean volume expands.

### Strictly positive compact mass window AND a nonvanishing finite-volume event

Choose A=m/2, B=4S/m and I=[A,B]. The first moment of χ below A is ≤m/2; the first moment above B is ≤S/B=m/4. Hence the mass probability p=μχ,n(I) is at least m/(4B)=m²/(16S)>0 uniformly in n. For the normalized positive-band branch χ_I=P_Iχ/sqrt(p), and every t with |t|(B−A)≤πħ, rotate the spectral phase by the middle of the compact band to obtain

    Pr_(χ_I,t)(P_geom)
      ≥ |⟨χ,exp(−itH_n/ħ)χ_I⟩|²
      ≥ p cos²((B−A)t/(2ħ)).

This uses an actual energy measurement followed by the geometry measurement; no simultaneous diagonalization of H and V is presumed. In particular t_*=πħ/(4B)>0 gives a finite-volume, positive-band probability bounded below by p/2. This statement does not require the postselected state to have uniformly bounded *mean* volume; it certifies probability in the exact shell. By contrast the unfiltered input has exactly fixed volume and a bounded second mass moment, as above.

For a genuine measurement comparing the two phases while retaining a uniform hard upper mass cutoff, first make the volume pulses on Ω+χ as before, then use the same spectral filter F=P_{ {0} ∪ I} on each input. Its success probability is (1+q+p)/2≥1/2, q=μχ,n({0}). Other zero-energy states need not be identified or discarded. They add only the real constant q to the vacuum–geometry amplitude. Normalizing the two preparations gives half their signed Wilson difference

    2/(1+q+p) ∫_I sin(tE/ħ) dμχ,n(E).

At t_* this is ≥p A/(2B)>0, uniformly, because sin(t_* E/ħ)≥2t_*A/(πħ) on I. Every successful run is supported in {0}∪I, and a pure positive-band run gives the geometric probability above. The observable has spectrum in [−4,4], not an exponential-in-system-size normalization. This provides a fixed-ħ finite-mass, finite-volume, fixed-proper-time nonzero response at arbitrarily many ambient sites. It is not a claim of a smooth macroscopic background, a unique continuum unitary, or invariance of the spin molecule under H.

The checked Lean leaf verifies the eight-edge/vertex/empty-exterior geometry, the finite moment budget and the analytic inequality's algebraic core. Compact-band spectral support, functional calculus and the geometric Wilson measurement are given as the separate analytic proof above.
