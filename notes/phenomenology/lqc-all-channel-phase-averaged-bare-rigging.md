[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All physical flux channels have a single ordinary positive phase-ensemble rigging

This extends the [exact rank-one phase-averaged bare zero response](lqc-phase-averaged-uncalibrated-zero-rigging.md) in a material way. The purpose is not to vary parameters in one more channel, but to pass to the **whole countable physical volume space** while retaining interference between channels and the genuine uncalibrated group-average normalization. Arbitrary finite-dimensional real strict flux subspaces can have their phases rotated coherently. The complete noncommuting Weyl matrix cancels, with error bounds uniform in the number of other channels rotated. A positive generalized spectral measure on the original auxiliary space can then be constructed from these actual self-adjoint realizations. Its ordinary zero rigging for the two genuine control quadratures has physical completion K and norm factor 4a/π. This is an uncalibrated boundary-phase **ensemble**, not an assertion that one particular fixed full-line domain has that same bare density or that a phase average is the only physical interpretation.

## Finite-dimensional flux subspaces and their actual compact-clock probes

Fix the same real reference A_∞ with the strict −I future reflection, any a,q>0. On a fixed compact scalar interval I choose the bounded real causal-control right inverse of the earlier exact observability theorem. For every strict real incident flux x∈T=Dom D^{1/2}, prepare full retarded v_x,w_x by their raw true traces

    v_x : (D^−1/2 x, D^−1/2 x),
    w_x : (iD^−1/2 x, −iD^−1/2 x).

Write k_x=C*v_x, h_x=C*w_x=A_∞w_x. Both source maps and both maximal graph maps are linear after complexification, continuous in T's graph norm, and the source interval is always I. Set κ=4a, now independent of volume because flux, not raw number amplitude, is normalized. Choose any finite-dimensional real subspace J⊂T and a real K-orthonormal basis x_i. Let V,W,K₀,H₀ denote the column maps of v_i,w_i,k_i,h_i. The vector boundary functional on Dom A_∞ is

    ℓ(u)=V* A_∞u−K₀* u,       ℓ(W b)=κ b.

The two strict graph families separately have zero mixed currents (V* K₀ and H₀* W are real symmetric). The restriction B_J=A_∞|_{ker ℓ} is real, dense and closed, with deficiency dimensions m,m where m=dim J: ℓ is graph-surjective by W and the nonreal range of B_J−z has exactly codimension m. Its adjoint domain is Dom A_∞ direct-summed with ran V, by the same defect construction as before. On u+Vb impose ℓ(u)=t b for scalar real t; this is a self-adjoint domain for B_J. It changes the first selected flux subspace J (not necessarily volume-diagonal) from −I to the common phase (t+iκ)/(iκ−t), keeping its complement under −I in the strict law. Every other global freedom is inherited from the reference A_∞ through this restriction. Since J is finite and lies in T, the reflecting law is regular on the strict graph scale. Uniform phase average is again the Cauchy measure α_κ(dt)=κ dt/[π(t²+κ²)].

For G_z=V−R_∞(z)(K₀−zV), M(z)=ℓ(G_z−V), the genuine deficiency and resolvent formula is

    R^J_t(z)=R_∞(z)+G_z(tI−M(z))⁻¹G_conj(z)*,
    Im M(z)=Im z G_z*G_z≥0,
    M(z)^transpose=M(z).

The last equality follows by reality G_conj(z)=conj G_z combined with the mixed Green identity M(conj z)=M(z)*. Thus Im M is real symmetric, and G_conj(z)*G_conj(z)=G_z*G_z. The rank-one proof carries over by using the exact mixed vector boundary form instead of its scalar entry; every G_z is injective on J since the V-coordinate is its input. In particular the finite matrix numerical range is strictly in the upper half-plane for Im z>0. Integrating (tI−M)⁻¹ against α gives −(M+iκI)⁻¹ by the same contour integral in the lower half-plane, now with matrix resolvent and no diagonalization assumption.

## Uniform dimension-independent cancellation

Put z=iε, Z=M+iκI. Let E=z G_conj(z)* V and L=z G_conj(z)* W. The exact formulas for the numerator of the true resolvent correction are

    G_conj(z)*K₀=−M+E,          G_conj(z)*H₀=κI+L.

Also K₀*R_∞K₀=V*K₀+M−E+z V*R_∞K₀ and H₀*R_∞H₀=H₀*W+z H₀*R_∞W. In taking the correction on the left probe, reality gives the transpose of its right matrix, not an adjoint at the same complex energy. The leading sum is therefore

    M−M Z⁻¹ M−κ² Z⁻¹ = iκ I.

This identity keeps the noncommuting inverse in place; M commutes with its own resolvent Z⁻¹ but no commutation with other boundary operators is assumed. At fixed finite J the error obviously tends to zero by the no-atom theorem. The critical improvement is a bound on this error on **fixed probes independent of all other channels in J**.

The Hermitian imaginary part of Z is κI+ε G_z*G_z. For b=Z⁻¹ y,

    κ||b||²+ε||G_z b||² ≤ ||b|| ||y||.

Maximizing the right side minus κ||b||² gives ||G_z Z⁻¹||≤1/(2√(κε)). The same estimate holds with G_conj(z), and also for the adjoint inverse using the negative imaginary part of Z*. Taking b=Z⁻¹G_conj(z)*f and using equality of the two defect Gram norms gives directly

    ||G_z Z⁻¹ G_conj(z)*|| ≤ 1/ε.

These are dimension-independent, with no condition-number assumption for M or its imaginary part. Now let x,y be fixed real flux inputs contained in J (complex pairs follow by polarization). A problematic mixed error E on one side multiplied by the large unknown M on the other reduces exactly to

    (E x)^transpose Z⁻¹ M y
       = z <V_x, G_z Z⁻¹ M y>,
    G_z Z⁻¹ M y = G_z y−iκ G_z Z⁻¹ y.

Thus its absolute value is at most ε||V_x|| (||G_z y||+κ||y||/(2√(κε))), tending to zero uniformly in J because G_z y=v_y−R_∞(z)(k_y−zv_y) is a *fixed original vector formula*, and εR_∞(iε) f→0 strongly. The transposed mixed term is identical with x,y exchanged because M and Z⁻¹ are symmetric. Errors with E on both sides are bounded by ε||V_x||||V_y|| using the two-defect estimate. Mixed H₀ quadrature errors with κI and L are O(√ε)||x||||W_y||; their quadratic terms are O(ε)||W_x||||W_y||. The displayed reference errors have pairings tending to zero uniformly for the same reason. These estimates do not require E or L to tend to zero in all-channel operator norm.

Consequently, for every fixed x,y in J, the following exact-limit sesquilinear identity is uniform over *all* finite real strict subspaces containing those probes:

    ∫ [<k_x,R^J_t(iε)k_y>+<h_x,R^J_t(iε)h_y>] dα_κ(t)
       → <v_x,k_y>+<h_x,w_y>+iκ<x,y>.

For individual real diagonals the two reference terms are real; by complex polarization the averaged **positive spectral sum** therefore has ordinary Abel zero Gram κ<x,y>/π. No raw density of a specified A^J_t is assumed here. The scalar positive Tauberian argument in the rank-one proof yields the same sharp/Gaussian normalization for any fixed J, including the off-diagonal Gram by polarization. In the next step uniform Abel estimates are enough, so no dimension-dependent Tauberian convergence claim is required.

## One all-channel generalized positive spectral measure

Let J_n span the first n actual normalized flux volumes. For each n let Σ_n be the normalized positive operator-valued spectral measure of the above phase average on the full original auxiliary H. For every f in the dense original closed minimum graph Dom C_min,

    ∫ E² d<f,Σ_n(E)f> = ||C_min f||²,

since every averaged self-adjoint realization contains that graph unchanged. Hence their scalar probability measures are uniformly tight on this core. For arbitrary fixed f∈H tightness follows by approximating with core vectors: positive effects are contractions, so the quadratic-measure difference on every Borel set is bounded by ||f−f₀|| (||f||+||f₀||). On a countable dense set of H take a common subsequence on which the complex scalar measures converge weakly, using polarization and tightness. Positivity, the contraction bound and this same difference estimate extend the limits to every pair of H vectors. The resulting bounded sesquilinear measures are represented by a weakly countably additive positive operator-valued measure Σ, with Σ(ℝ)=I. This constructs a single generalized spectral ensemble from real self-adjoint domains of the exact same original constraint. We do not assume the separate unaveraged realizations converge strongly, nor that the ensemble limit is unique away from the physical threshold.

For x,y∈T arbitrary, truncate to x_n=P_{J_n}x, y_n=P_{J_n}y. They converge in the strict graph scale, so all four source/wave maps converge in their actual norms. At each fixed ε the averaged bounded resolvents and the difference of these source pairs converge in all their tested matrix elements to the Σ integrals on the same x,y. The error bounds just proved remain uniform in n for this sequence: the wave and source vectors of x_n,y_n lie in norm-precompact sets, and εR_∞(iε)→0 strongly and uniformly bounded implies uniform convergence on every such set. Thus one can pass n→∞ in those bounds, and only then ε↓0. The signed energy bound and this argument yield the exact all-channel **bare** group averages of Σ, with the two quadratures summed:

    η(x,y) = lim_(r↓0) [<k_x,Σ([-r,r])k_y>+
                      <h_x,Σ([-r,r])h_y>]/(2r)
           = κ<x,y>/π.

The normalized positive Gaussian and Abel operators have precisely this same limit by the positive folded Stieltjes Tauberian argument applied to the limiting Σ diagonal measures. This holds for *all* strict x,y, not only the finite-volume support, and for every ensemble subsequential weak limit. The unknown full-line individual Weyl densities and choice of reference completion do not enter this threshold Gram.

For clarity this generalized spectral measure has an explicit original-constraint operator interpretation. On f∈Dom C_min and compactly supported continuous g,

    Σ_n(g) C_min f=Σ_n(E g(E)) f.

Passing weak limits gives the same equality for Σ. In the minimal Naimark dilation, write J:H→H_dil for its isometry and A_dil for the self-adjoint spectral multiplication. The uniform second-moment bound gives Jf∈Dom A_dil with ||A_dil Jf||≤||C_min f|| by lower semicontinuity. Testing the last identity against the dense cyclic span of g(A_dil)Jh shows A_dil Jf=J C_min f exactly: bounded g with compact support suffice, first on finite-energy spectral sets and then by approximation. Thus the dilation extends the actual original differential/difference graph on the embedded auxiliary H. It is not a replacement fixed-volume operator. The previous true uniform symmetric mass bound O_I(√r) for compact-clock sources and **every** self-adjoint full-line realization implies Σ({0})=0 by testing continuous nonnegative cutoffs supported in [-2r,2r] then density in H. Minimality also gives no zero atom of A_dil itself. This enlargement reflects the averaged reflection experiment and is not asserted to be a unique self-adjoint domain on the unchanged auxiliary H.

One convenient invariant rigging test space takes the doubled dilation with Hamiltonian A_dil⊕A_dil and fixed probe P_x=(Jk_x,Jh_x), x∈T. The two copies are the two explicitly measured quadrature preparations; their positive energy responses are added. Complete the dense invariant smooth test space consisting of the range of A_dil⊕A_dil on its smooth spectral domain plus the smoothed P_x=e^{−A²}P_x on T. Range vectors have zero group-average norm (sharp windows give at most r||v||²/2; Gaussian/Abel versions similarly vanish), including all mixed terms by positivity. Smoothing preserves each physical class because (1−e^{−E²})/E is bounded. Absence of a zero atom makes the range piece dense. The genuine ordinary unrescaled rigging is precisely the displayed positive Gram, whose physical completion is all K up to the fixed factor 4a/π, without energy-dependent calibration. Arbitrary coherent strict flux input pairs retain their inner products. This permits a normalized positive geometric-effect algebra on this phase-ensemble physical completion (for example the actual gated position/volume effects on K established previously), while not identifying its POVM probabilities with an arbitrary bare single-domain group average.

Lean 4.37.1 LQCExponentialAllChannelPhaseAveragedRigging.lean checks the ordered noncommuting Weyl cancellation, sharp squared dissipative bound, two-defect clearing and coherent normalization. Full domain, defect Hilbert estimates, all-channel generalized measure limit and its ordinary rigging are analytic. The fixed-domain uncalibrated signed density and a unique physically preferred reflection law remain distinct open questions.
