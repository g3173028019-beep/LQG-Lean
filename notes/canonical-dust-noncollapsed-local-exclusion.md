[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A fixed-spin geometry with positive AL volume at EVERY vertex cannot by itself support an exact HLL vacuum

This is an exclusion for an actual graph geometry, not just a criterion awaiting a matrix evaluation. On an explicit connected periodic cube there is a nonempty Gauss subspace R with sharp edge spins and strictly positive AL volume at every vertex. No unit state wholly in R belongs to the Gaussian or joint Gaussian/Brown vacuum. More strongly, the actual Gaussian spectral subspace near zero cannot approach unit concentration in R. The proof measures two independent output rows of one original scalar plaquette; a second remote constraint, a modified density weight or a finite truncation of the physical spectrum is not used. Crucially, this excludes neither a zero state having some R component nor a noncollapsed state with other edge-spin data.

## Forward original coframe on the complete positive-volume local doublet

Take the same five-valent star as in canonical-dust-oriented-singular-channel.md: +x spin 1, −x absent, all four transverse spins 1/2. With auxiliary up, let p,b be the real physical singlets of norm √24 satisfying Lp=8b, Lb=−8p. Their span is the WHOLE positive local AL volume subspace for these spins. Use s=p+b, d=p−b, each of norm √48. In this calculation the unshifted dimensionless Q=iL/4 measures the input (|Q|=2); one must not put that value in the commutator. The actual original coframe difference E_(x,+)−E_(x,−), acting BEFORE the chosen plaquette multiplication, is proportional up to an overall sign to X_+^(1/4)−X_-^(1/4) with X_±=−(L±axis₆)² on the combined physical and auxiliary indices. Conjugating the fundamental x holonomy shifts that old x source by the auxiliary spin. This preserves the true old edge spins and acts only on the origin's source indices, not remote endpoints.

The preceding leaf proved X_+²d=116X_+d−1600d, X_-²d=84X_-d−64d. The new leaf proves the SAME two identities on s. Thus the positive roots are exact AFFINE polynomials on each of these two-dimensional cyclic spaces, with positive slopes

    b_+ = (100^(1/4)−16^(1/4))/84,
    b_− = ((42+10√17)^(1/4)−(42−10√17)^(1/4))/(20√17).

The signed coframe can use either overall convention; all the ensuing bounds use its norm. In the seven-half-spin M=1/2 basis inspect masks 69 and 73 (sets of down labels {0,2,6} and {0,3,6}). Both have the auxiliary DOWN, hence are zero in s,d as prepared with auxiliary UP. The constants of both affine interpolants drop out on these rows. The exact integer matrix columns restricted to these two rows are

                        s                d
    X_+              (56,56)          (−56,56)
    X_-             (−40,−40)          (40,−40).

Writing k=56b_+ +40b_->0, the two rows of the actual root difference on Ss+Dd are k(S−D), k(S+D). Their total squared norm is 2k²(|S|²+|D|²). This holds for complex coefficients and, by the parallelogram law, for arbitrarily entangled *exterior* coefficient vectors as well. Thus a traceless (auxiliary-down/up) component of the true coframe is bounded below on the ENTIRE positive local doublet, including the state d which was dark to the one old trivalent scalar row. No physical singlet or outgoing auxiliary color has been projected away in forming the actual operator norm. These are just two honest orthonormal coordinates in the isometric symmetric half-spin realization giving a lower bound.

## How one unused outer link turns this into an original scalar lower bound

In the (+y,+z) square at c suppose just ONE link not incident at c is empty (spin zero) on input. The two links at c need **not** be empty. At fixed edge spins the original scalar component with the parity change of this one square is a fixed nonzero scalar multiple of tr[(U−U⁻¹)(E_(x,+)−E_(x,−))]. Planar orientation reversal gives U⁻¹. The signed Euclidean coframe is on the right; the finite cosmological volume preserves edge parities and every term of the true nested Lorentzian scalar has an xor of TWO square boundaries, of length 0, 6 or 8 rather than 4 on our sufficiently large cube. Volume operators have no parity toggles and conjugating holonomies in coframes preserve edge parity. Other elementary faces have different boundaries. Consequently the indicated forward output can be orthogonally isolated from the full C_c for this fixed input parity pattern.

Let M denote the matrix-valued coframe action on the given state. It is independent of the unused outer link: the source operators used by this coframe act at c only. Conditional on all other links U is exactly Haar because the chosen outer link occurs once and was empty on input. Write U=u₀I+i Σ_j u_j σ_j with real unit quaternions. Haar second moments are ∫u_i u_j=δ_ij/4. Therefore

    ∫_fresh |tr[(U−U⁻¹)M]|² = Σ_j |tr(σ_j M)|²
                             = 2 ||M−(tr M)I/2||_HS²
                             ≥ 2 |M_(down,up)|².

This conditional identity is why no independence of the two occupied radial edges of the square is needed. Integrating the remaining links is the ordinary Peter–Weyl isometry: on fixed edge spins the invariant at c tensors with the other vertex intertwiners. Thus the lower bound above acts unchanged on every linear combination of the external intertwiners. Restoring the positive AL scale and nonzero regulator coefficient of the selected face proves ||C_c x||≥s₀||x|| for some explicit positive s₀ proportional to k, whenever the stated star, one empty outer link and the fixed spin-parity hypothesis hold and x has the positive doublet at c. This is for the full actual signed scalar with all outputs, not a compressed scalar inside the fixed-spin subspace. It is enough to take one common fixed choice of ALL edge labels below.

## An actual periodic graph with no zero-volume vertex anywhere on input

Take a periodic n×n×n cubic graph, n≥7, with c=(0,0,0). Initially give every x edge spin 1, every y,z edge spin 1/2. Change the following edges to spin zero:

* the single x edge from (−1,0,0) into c;
* the four sides of the single *other* unit (+y,+z) square based at (0,0,1).

The two defects have disjoint vertex sets. The second square removes the edge (0,0,1)→(0,1,1), an outer edge of the (+y,+z) plaquette at c. It does not remove either y or z edge at c. On this original graph all Gauss singlet spaces are nonempty and every vertex has a strictly positive volume eigenvalue available:

* The two endpoints of the deleted x edge are the five-valent star just computed (opposite x sign at the other end). Their two volume eigenvalues on the oriented doublet have the same positive magnitude.
* At each ordinary six-valent star let each opposite pair be in its singlet. For spin j, the three vectors (J_+^a−J_-^a)|singlet⟩=2J_+^a|singlet⟩ are orthogonal with squared norms 4j(j+1)/3. Contracting the three independent pairs in the true Q=ΔJ_x·(ΔJ_y×ΔJ_z) gives ||Qψ||²=6(8/3)·1·1=16, in the same dimensionless cubic normalization. Hence the physical local volume has positive spectral support on the invariant subspace.
* At each of the four removed-square corners the two spin-one x links survive and one half-spin remains on each transverse axis. Pair the x legs to a singlet and the two transverse halves to a singlet. On the latter (J_y×J_z)^a = −iJ_y^a on that input (the remaining material edge signs may contribute an overall sign). Its three component norms squared are 1/4. The other contracted x leg difference has component norm squared 8/3. Thus the invariant product satisfies ||Qψ||²=3(8/3)(1/4)=2: there too a positive physical volume eigenvalue exists.

Choose the positive AL-volume eigenspace at EVERY vertex, not the trial singlets where the signed cubic expectation could vanish. In a fixed finite graph spin block the gauge invariants are the tensor product of the vertex intertwiner spaces, and the true vertex volumes act independently on those factors (left and right on shared links). Their joint all-positive projection R is therefore nonzero. It is a genuinely noncollapsed fixed-volume-range geometry: V_v²/A_v³ admits a positive lower bound on R, since only the three finite spin/star types occur and all positive eigenvalues of each are bounded away from zero. Here R permits all positive eigenvalues rather than imposing a single total eigenvalue; any chosen joint positive-volume eigenprofile is a subspace of it. This finite geometric statement does not assume large spins, a smooth target metric, or a semiclassical limit.

## Quantitative exclusion for the exact and near physical clock kernel

Let R also denote this joint projection in the uncut physical Hilbert space and K₀ any common Gaussian/Brown gravitational kernel. For normalized x∈Ran R, ||C_c x||≥s₀>0. The genuine Gaussian local energy is ≥q_|C_c|(x) so x cannot be Gaussian zero, hence cannot belong to K₀. More than injectivity: put M=sup_R ||C_c x|| and K=sup_R ||C_c* C_c x|| for unit x. These are finite positive numbers on our actual fixed-spin block and include ALL full operator outputs (every fixed finite spin test, its image and adjoint image are legitimate finite tests). From polar pairing with C_c x one gets

    q_HG(x) ≥ ||C_c x||⁴ / q_|C_c*|(C_c x)
             ≥ ||C_c x||³ / ||C_c* C_c x|| ≥ s₀³/K.

This is a positive Gaussian energy lower bound on normalized states supported in the all-vertices-noncollapsed geometry, not a gap in the global Gaussian spectrum.

For P_δ=1_[0,δ](H_G), any normalized y∈Ran P_δ satisfies |⟨C_c* C_c x,y⟩|≤√(MKδ) by the same polar pairing. Thus ||P_δ C_c* C_c x||≤√(MKδ). Decomposing ⟨C_c* C_c x,x⟩ into its two orthogonal energy parts gives

    s₀² ≤ √(MKδ) + K ||(I−P_δ)x||,
    ||R P_δ R|| = ||P_δ R||² ≤ 1 − ([s₀²−√(MKδ)]_+/K)².

The same bound controls maximal R probability in a normalized Gaussian near-zero spectral state, since ||R P_δ||=||P_δ R||. In particular the exact common vacuum projection has compression bounded by 1−s₀⁴/K²<1. This is a concrete application where the earlier CP regular-kernel criterion yields a STRICT nonconcentration estimate, for actual true Hamiltonians and a positive-everywhere geometry. It does not imply the compression is zero. The proof of injectivity and bounds also allows arbitrary buffered spectators not touched by the local words: the exact tensor-extended finite local constants suffice. No full vacuum state with arbitrary spin superpositions has been ruled out, nor is Brown-only positivity inferred from the scalar.

**Verification boundary.** The targeted leaf CubicDustNoncollapsedLocalExclusion verifies the two new bright cyclic identities, the exact two lowering rows, positive radical-slope coefficient algebra, the two-row isometry budget, and singlet norm arithmetic. It imports the targeted oriented-doublet leaf for dark identities. Fourth-root interpolation, locality and conditional Haar integration of the original graph scalar, construction of the invariant all-positive spin block and true physical spectral concentration bound are analytic as set out above.
