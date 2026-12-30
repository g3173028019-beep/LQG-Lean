[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual active-refinement coarse spectral environment and controlled finite positive physical realization at fixed eta

The fixed-eta connected active dipole insertion preserves the old bare volume and cylinder but adds a real nonzero outgoing ordinary QSD channel. Instead of demanding that a static coarse Hamiltonian ignore this, explicitly retain the ACTUAL fine complementary spectral environment coupled to the coarse sources. This gives an exact energy-dependent coarse resolvent and a constructive finite environment approximation of the true positive scalar physical states and original coarse geometry probabilities, with quantitative errors on each specified physical scalar-time interval. The construction is valid for every compatible original-space extension/generalized raw dilation separately; it does not invent unknown fine eigenvalues or assert that all extension-dependent environment weights coincide.

## Exact original coarse block and complementary source

Use the actual coarse/fine insertion I of KSQSDActiveInsertionSpectralObstruction. The new dipole ground source has true zero AL volume; the old coarse completed paths, old gauge factors and true volume wings agree on I. In fact the whole fixed actual old finite raw source chart satisfies I*Θ_f I=Θ_c on its core (the new-site arc output is orthogonal to the unchanged bare inserted z). Choose a finite genuine coarse retained history subspace containing the desired actual sources and enough old outgoing labels for the specified raw finite collar. Include both reflected copies when using the compatible reflected physical rigging. In the corresponding actual fine spectral extension/dilation A with original isometry J, let W=J I be its isometric inclusion of this finite coarse source space. Let P=W W*, Q=I−P (identity here denotes the ambient identity, not the refinement map). Use the normalized physical squared-frequency variable consistently on both sides if a scale is desired; this packet uses the original Θ units at fixed eta.

The true finite coarse matrix D=P A P, the actual outgoing F=Q A P and the complementary operator C=Q A Q are completely specified by this inclusion and the fine spectral extension. D is the compressed ORIGINAL coarse Θ. In particular F is not an artificial source coupling: it includes the genuine extra active-star arc matrix; on the old bare positive-volume x the calculation earlier gives a strictly nonzero F x even when the old coarse outgoing collar is retained.

P is finite rank and contained in the common genuine raw domain. Hence A P is bounded on ambient Hilbert space and the adjoint controls P A on its domain. Removing the bounded self-adjoint cross term F+F* from A gives a self-adjoint operator reducing P and Q; its restrictions are D and a self-adjoint C on Q with the natural domain. This is true for each compatible A, including one on the generalized spectral dilation. No unproved self-adjointness of an arbitrary compressed unbounded operator is assumed. The actual common-core images F x and their first finite C powers can be computed as ordinary original raw words followed by the stated finite-coarse projections (at each step P subtracts finite true core vectors). Their norms are independent of the choice of compatible exterior extension. In particular ||C F|| is finite and available from genuine finite graph words.

For Im z≠0, the exact actual block inverse gives

    P(A−z)^(-1)P = [D−z−Σ(z)]^(-1),
    Σ(z)=F* (C−z)^(-1) F.

Here Σ is the actual energy-dependent correction due to the retained coarse source's real outside geometry, not a fitted scalar counterterm. For reference its positive imaginary part at z=i y, y>0, satisfies

    Im <x,Σ(i y)x>
       = y <F x,(C²+y²)^(-1) F x>
       ≥ y ||F x||^4/(||C F x||²+y²||F x||²)>0

on the specified bare source, by the true nonzero F x and the spectral Cauchy inequality. Both moments in the lower bound are actual raw local data, so this is also a uniform compatible-extension estimate. This records why a frequency-dependent response is physically needed in this coarse projection; the main constructive result below is to represent it by a real environment and retain the proper positive square-root physical evolution.

## Exact minimal real environment and positive scalar spectral measure

Let the true matrix-valued spectral measure of C seen by the coarse coupling be

    Γ(S)=F* E_C(S) F.

It is a positive matrix measure, with total Γ(R)=F*F, and

    Σ(z)= integral Γ(dλ)/(λ−z).

Define the actual environmental subspace ᵊ0 as the closed span of E_C(S)F u over coarse vectors u and Borel S. It reduces C by the spectral theorem and contains range F. Its orthogonal complement decouples exactly from P. Thus the coupled real operator on P tensor-direct-sum ᵊ0 (a direct Hilbert sum, not an independent fictitious tensor factor) with blocks D,F*,F,C|_ᵊ0 already reproduces the entire exact fine evolution/spectral measure from every coarse source. The environment is physically generated by the actual fine local new and exterior graph channels. Equivalently it is the matrix-measure L² realization of Γ, with constant vector functions representing F. No gauge-invariant source outside the specified coarse chart is declared absent from the fine theory; only the true reducing sector generated from these sources is used.

The exact positive scalar physical spectral preparation from a coarse raw vector W x is f(A) W x with f supported in (0,∞), in the established original unit-lapse rigging test convention. Its physical evolution is exp(−iφ sqrt A/eta) on that band. The above real environment reproduces all of these preparations and time-dependent accepted coarse geometry outcomes P O_c P exactly for bounded original coarse O_c. In particular one must take the positive square root of the full coupled coarse-environment squared-frequency operator, not of D or a complex energy-dependent Σ at an arbitrarily chosen eigenvalue. The projected coarse probability generally includes an explicit complement where fine geometry has left the original coarse source range.

## Finite environment from the actual spectral bins, with a controlled tail

Choose a finite spectral radius R>0 and a partition of [−R,R] into intervals I_α of width at most δ, with representative c_α∈I_α. Define the ACTUAL spectral weights and couplings

    F_α=E_C(I_α)F,       Γ_α=F_α*F_α,
    F_R=E_C([−R,R])F,    F_tail=F−F_R.

The finite retained environment is the orthogonal direct sum over α of range F_α, of dimension at most n_P ceil(2R/δ)+n_P. On each such range replace C by the real scalar c_α. The resulting finite self-adjoint coupled block has the usual row/column couplings F_α between coarse and environment; equivalently over abstract finite copies choose Γ_α^(1/2) as coupling on its range. These are positive Gram weights of the REAL fine operator, not independently chosen oscillator frequencies or arbitrary signed kernels. The finite effective self-energy is

    Σ_fin(z)=sum_α Γ_α/(c_α−z).

Using the actual spectral theorem and the scalar difference of two resolvents,

    ||Σ(z)−Σ_fin(z)||≤ ||F_tail||²/|Im z|
                      + δ ||F||²/|Im z|².

The tail is quantitatively controlled by actual finite raw data: since the true F image belongs to Dom C,

    ||F_tail||≤||C F||/R.

Higher common-core C moments can give stronger versions, but are not needed. Hence given any finite spectral tolerance one can choose finite R,δ from the true F and CF norms. The weights Γ_α may be computed from the specified actual extension/dilation's spectral projectors (or from a chosen actual finite original fine chart, where they are finite matrices). This construction does NOT claim that Γ_α are determined by finitely many raw moments independently of self-adjoint extension, or that every compatible extension produces the same weights. Its error guarantees are uniform over compatible extensions once their own actual weights are used, because the tail bound uses the common raw collar norms.

## Uniform physical-state and probability error from the actual finite environment

This spectral-bin construction has a stronger direct unitary estimate, not merely resolvent convergence. On the same actual P⊕Q space first change the coupling F to F_R, leaving C unchanged. This is a bounded self-adjoint perturbation of norm ||F_tail|| (the block off-diagonal norm). Then on E_C([−R,R])Q replace C by its scalar bin multiplication C_R^δ and leave the outside C unchanged. The latter is a bounded self-adjoint perturbation of norm ≤δ. The exterior outside the finite environment now decouples from P: each retained bin acts as a scalar and the only coupled bin subspace is range F_α. Let Ã be this modified operator on the original full spectral space; its reducing finite block is the preceding genuinely finite environment operator A_fin. The exact physical A and Ã therefore satisfy the simple bounded difference estimate

    ||A−Ã||≤ε_Rδ=||CF||/R+δ,

using the actual raw tail norm. The domains are the same. In particular this perturbation estimate does not multiply the unbounded fine exterior norm, and the full finite block's positive spectral part is defined by its own exact spectral theorem.

Let f be smooth compact supported strictly in (0,∞), and k a real smooth compact function equal to sqrt λ on a collar of supp f. Both functions are fixed for the specified measurement band. The standard Fourier unitary Duhamel identity, now for the bounded operator difference above, gives

    ||f(A)−f(Ã)||≤C_f ε_Rδ,
    ||k(A)−k(Ã)||≤C_k ε_Rδ,

where the constants are finite first absolute Fourier derivative integrals of f,k, independent of the fine exterior and the bin dimension. Since k equals the true positive square root on each respective f-support, actual positive scalar states on a coarse input x obey uniformly for |φ|≤T,

    || exp(−iφ sqrt A/eta) f(A) W x
       − exp(−iφ sqrt Ã/eta) f(Ã) W x ||
       ≤[C_f+(T/eta) C_k ||f||∞] ε_Rδ ||x||.

The second physical wave lives in P plus the finite actual binned environment, and can be calculated there using A_fin; the first is the true fine physical wave in its actual compatible raw spectral space. Both belong to the positive scalar physical branch via the established group-average test isometry. The difference formula does not require a chosen positive branch of D or a guessed local lapse; it compares the genuine full square roots on the prepared positive supports.

For a genuine chosen normalized coarse input with true positive physical preparation norm ||f(A)W x||≥n0>0 (e.g. the actual positive-band source witness from the previous active-insertion or ordinary transition moments), choose R,δ so the displayed error e<n0/2. Normalized physical state difference is then at most 2e/n0. For any actual bounded coarse geometry readout effect O=P O_c P with ||O||≤1, the resulting accepted probability differs by at most 4e/n0; the complementary result has the same bound. One may similarly compare any fixed bounded fine effect restricted to the actual binned environment inclusion, without claiming that all environmental geometry is old geometry. Thus for each fixed eta, physical time horizon T and tolerance, this constructs a finite effective environment with an explicit state/probability error budget, using only the true spectral-bin weights plus common raw tail bounds. A convenient sufficient choice is R≥2||CF||/ε, δ≤ε/2 for ε small enough given T,n0,f,k. The environment dimension then obeys the explicit n_P(ceil(2R/δ)+1) bound.

This is a positive active-coarse-geometry spectral realization: the true coarse source has the exact same old gravity block D, the genuine fine-added degrees produce a definite spectral environment, and the finite realization approximates the actual fine positive scalar physical readouts rather than discarding that environment. It does not convert the active insertion into a passive cylindrical refinement, solve a smooth Regge active metric refinement, or guarantee common fine-environment weights for all extension choices. Uniform growing-time/refinement estimates would require controlling the actual CF tail and chosen physical preparation norm/measurement band throughout that sequence. Proper-rate observables additionally require true inverse-volume control; the present state/probability estimate is for the actual positive scalar time and bounded geometry effects.

Lean verifies exact Schur/back-substitution algebra, the finite-factor identities and additive physical state/probability error structure. The true complementary self-adjoint block, positive spectral environment, tail estimate and bounded-difference physical functional calculus approximation are analytical.

