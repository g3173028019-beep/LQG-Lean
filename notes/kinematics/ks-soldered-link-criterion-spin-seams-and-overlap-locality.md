[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive gravitational overlap locality criterion: measure the transported soldering, keep the center seams

The preceding genuine Kasner counterexample disproved a plaquette-only test for the **specified spin-link Wilson kernel**. Here is the corresponding sufficient gauge-invariant criterion, a uniform quantitative gap and an explicit exponential locality bound. It permits arbitrary vertex spin-frame rotations and all flat Z₂ spin seams; it does not secretly require open links to be close to the identity in one gauge.

**Setting.** Start with a marked flat orthonormal cubic triad, represented in arbitrary vertex spin frames, and the same Hermitian kernel H_W=Γ_*D_W with symmetric spin kinetic hopping, Wilson parameter one, negative auxiliary mass m₀∈(0,2). At a directed edge let R_y,R_x be the equally oriented material orthonormal triad frames at its endpoints. Compare the three target vectors with the three source vectors transported by the **actual adjoint spin link**, and sum their scalar products:
C_e=Σₐ e_a(x)·Ad(U_e)e_a(y).
Here the edge orientation is the one transporting y back to x in the hopping operator; for a curved reference replace the target/source identification by the matching reference transporter V_e. C_e is unchanged by arbitrary simultaneous vertex spin gauge transformations. Relative to lifts of the marked frames, write u_e=cos θ I+i sin θ n·σ. Then C_e=1+2cos(2θ), and its exact distance to the *nearer lift* of the identity is
δ_e=min_{s=±1}‖u_e−sI‖,    δ_e²=2−√(1+C_e),    3−C_e=4δ_e²−δ_e⁴.
Keep δ=sup_e δ_e and p=sup_{plaquettes}‖I−U_p‖. A measured sufficient condition is
                    p+4δ<2,        6δ<g₀=min(m₀,2−m₀).
The first datum alone was insufficient even when p=0 on true flat spacetime; the second measures genuine connection–triad compatibility.

## Positive lower gap, including center topology

The second inequality ensures a unique nearer center sign s_e for every edge. Telescope the four ordered unitary link factors around one plaquette. The distance between its product and the product of these four central approximations is ≤4δ. If this product of signs were −I, its distance from +I is exactly 2, contradicting p+4δ<2. Thus s forms a flat Z₂ lattice cocycle, not necessarily a pure gauge on the torus. On the universal lattice cover, integrate edge signs from one base vertex: elementary squares have sign +1, so contractible path deformations do not change the product. The remaining period homomorphism ℤ³→{±1} gives three spin seam signs. Transforming by the resulting vertex signs on a fundamental cell leaves precisely these (periodic/antiperiodic) boundary conditions. A different choice of triad lifts just changes the vertex signs, not the three classes.

For this central reference S_i⁰ the Clifford matrices commute with the links; Fourier modes have momentum possibly shifted by π/N_i. The exact previously checked multiaffine H₀²(k) bounds the free Wilson gap by g₀ for **every** seam class. At every direction ‖S_i−S_i⁰‖≤δ. One symmetrized kinetic difference has norm at most (1/4)·2·2δ=δ and the corresponding Hermitian Wilson difference ≤δ. Therefore
                    gap |H_W| ≥ g=g₀−6δ>0
uniformly in the volume and number of sites. This is an elementary operator inequality, not a small-momentum truncation.

For a general given reference spin geometry use actual intrinsic parallel transport V_e and compare u_e=U_e V_e† in a common frame. If sup_p ‖U_p−V_p‖+4δ<2 then the relative center signs are flat by the same telescoping estimate (each V_p is unitary). If *all* the intrinsic reference kernels with the possible flat center twists have a verified gap g_ref, the perturbation bound transfers g_ref−6δ. No general free-dispersion assertion is made for an arbitrary curved/nonuniform reference metric.

## Uniform exponential locality follows for this actual spin operator

H_W has graph range one and norm ≤B=9 in three dimensions: the three anti-Hermitian kinetic terms cost ≤3, and the Wilson sum has spectrum in [0,6]. Put Q=I−H_W²/B², ‖Q‖≤q=1−g²/B²<1. The norm-convergent expansion
sign H_W=(H_W/B)Σ_{k≥0}[binom(2k,k)/4^k] Q^k
contains terms of range at most 2k+1 and coefficients ≤1. For graph distance D≥1,
‖(sign H_W)_{xy}‖≤ q^ceil((D−1)/2)/(1−q).
Consequently the off-diagonal overlap kernel itself is exponentially local with the same volume-independent length scale, not just an abstract invertible spectral sign. Gauge conjugation does not change the gap or this norm. On a fixed smooth flat initial triad with finite smooth K, δ=O(ℓ‖γK‖), p=O(ℓ²‖F_A‖); sufficiently fine lattices satisfy the criterion. The previous exact zero family requires K growing as 1/ℓ and has an order-one triad discrepancy even though its plaquettes vanish. A global pure-frame rotation or a nontrivial flat central spin structure need not violate the criterion at all.

**Grade.** Stock source checks the exact fundamental-vs-adjoint distance, center plaquette cancellation and normalization algebra. The finite operator perturbation, torus Z₂ path argument and uniform functional-calculus locality bound are analytic. This proves a controlled SU(2) spin-link regularization result on a cubic graph, not that the bare real connection reproduces the true curved fermion Hamiltonian, nor that generic AL configurations obey these hypotheses.