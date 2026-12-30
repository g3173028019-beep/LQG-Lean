[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite causal transport between geometry-selected Weyl Fock spaces, and its Einstein cost

A support-preserving instantaneous anisotropic KS shift cannot transport the true Weyl sea of one static torus into that of another with unchanged local matter. What about an actual *causal* Dirac evolution taking a small but nonzero time? Smooth interpolation makes the two Fock spaces unitarily equivalent **under the transported, not identical, CAR identification**. The sharp zero-time limit has unavoidable T⁻³ particle number and T⁻⁴ excitation energy. There is a separate gravitational obstruction: no smooth spatially homogeneous Bianchi-I Einstein transition between such static ends can satisfy the null energy condition. Neither cost is obtained just by counting the finite-spin Berry phase.

## Exact Dirac evolution and positive result at every fixed duration

Use the same marked T³, initial spatial Euclidean metric, endpoint coframes a_i^− and a_i^+ constant (for the explicit case (1,1,1)→(1,1,1/2)). Let a_i(ξ)>0 be smooth and constant on neighborhoods of ξ=0,1 and outside, ξ=t/T, with uniformly bounded inverse B=diag(1/a_i). The metric is −dt²+Σ a_i(t/T)² dx_i². Treat it first as a prescribed background, not a vacuum Einstein solution. The proper-time massless Weyl Hamiltonian after half-density normalization is exactly σ·B(ξ)p: the spatial spin connection is zero for the constant spatial frames and mean expansion cancels in the physical half-density. Each momentum therefore evolves by the dimensionless two-component Schrödinger equation

    i∂_ξ U(s,n)=s σ·B(ξ)n U(s,n),   U(0 in ξ)=I,
    s=T|p|, n=p/|p|.

Put b(s,n)=||P₊^+(n) U(s,n) P₋^−(n)||²_HS for its final excitation probability. It is continuous in (s,n), 0≤b≤1, b(0,n)=[1−n̂_−·n̂_+]/2. This value is strictly positive on a cone for unequal-shape endpoints. For every fixed integer K, b(s,n)=O_K((1+s)^−K) uniformly in n. An elementary smooth gapped spin proof is as follows. Follow the instantaneous eigenspin frame along ξ by Kato parallel transport (finitely many charts cover n). Its effective generator is sD σ_z plus a smooth bounded term with all off-diagonal coefficients zero on the endpoint collars, D≥d>0 uniformly. For large s rotate to diagonalize that effective matrix pointwise by a near-identity rotation. If the old nondiagonal term is O(s⁻ʲ), the rotation's change from I and needed derivatives are O(s⁻ʲ⁻¹); this follows by the uniformly gapped two-vector formula for its axis. The only remaining off-diagonal term is from the derivative of the change of frame. The rotations are identity at the endpoints. Iterating a fixed number of times and using Duhamel over the unit interval gives arbitrary fixed inverse powers. The ignored scalar phases have no influence on b. No assertion of exponential suppression for a merely smooth metric is needed.

Hence for **every T>0** the physical in/out Fock map is implementable and the outgoing excitation energy above the actual final static vacuum is finite. The underlying one-body transport has causal propagation: a support can enlarge by at most coordinate distance M T with M=sup_ξ||B(ξ)||, by the Dirac characteristic cone (equivalently the conserved causal current). This positive result is consistent with the strict locality obstruction: T>0 does not preserve *every* open set's support, only its causal enlargement.

## Exact short-time asymptotics, positive coefficients, and failure of the zero-time Fock limit

For one complex Weyl species count **pairs**, not both charges. Let V be the coordinate volume and let q be dimensionless momentum. For this fixed rescaled profile, the exact discrete torus sums give

    N(T) ~ V T⁻³/(2π)³ ∫_{R³} b(|q|,q̂) d³q ,
    E_exc(T) ~ 2V T⁻⁴/(2π)³ ∫_{R³} |B_+ q| b(|q|,q̂) d³q .

The factor 2 is the final particle-plus-hole energy at equal physical momentum. The limits are Riemann sums of the actual two-level propagator, not a perturbation in the shape change. A possible finite zero mode changes neither law. The preceding uniform decay controls the tails, continuity away from q=0 controls compact annuli, and boundedness covers the origin. Both coefficients are finite **and strictly positive**, with a profile-independent positive lower bound for fixed anisotropic endpoints and ceiling M: pick a cone with b(0,n)≥h₀>0; Duhamel gives ||U−I||≤Ms, so for s≤√h₀/(2M) one has b(s,n)≥h₀/4 in that cone, regardless of how the smooth path is shaped. This proves the powers cannot be eliminated by a convenient smooth interpolation with bounded light speed.

On every fixed finite momentum state U_T→I as T→0 and hence strongly on the underlying one-particle space. There is **no corresponding unitary limit on the geometry-selected Fock fibers**. Relative to the final static sea the vacuum survival probability is ∏_p(1−b_p)≤exp(−N(T)), tending to zero. More strongly, a norm-convergent subsequence of output vacuum vectors in that final Fock space would produce a normal final-fiber state equal on all CAR tests to the starting vacuum via the identity identification: fixed test vectors converge strongly under U_T and its adjoint. This contradicts the independent disjointness witness by neutral occupations. This is a causal construction showing how the weak-width and infinite-mode limits fail to commute, not merely a static comparison of two sea symbols.

## Independent GR check: when can this background be actual physical gravitational propagation?

The preceding Fock result is conditional on a prescribed smooth metric. In diagonal spatially flat Bianchi I let H_i=ȧ_i/a_i, H=Σ H_i/3, Σ²=Σ_i(H_i−H)², ρ=T_νν and p̄=Σ T_{ii}/3 in an orthonormal basis. Actual Einstein relations give

    κρ+Λ=3H²−Σ²/2,
    2 Ḣ=−κ(ρ+p̄)−Σ² .

The second equality follows also by summing R_00+R_ii over the three physical null directions, so no equation of state or vanishing cosmological constant is assumed. Both static ends require H_i=0. Integrating over the pulse gives the necessary identity

    −∫₀ᵀ (ρ+p̄)dt = (1/κ)∫₀ᵀ Σ² dt
        ≥ [Σ_i (Δ ln(a_i/a_geom))²]/(κT),   a_geom=(a₁a₂a₃)^(1/3).

Cauchy–Schwarz proves the bound in proper time. Thus any unequal-shape transition of this homogeneous static-to-static kind must violate the null energy condition somewhere, even allowing arbitrary anisotropic source stress. For the explicit flat torus pair the lower bound is 2(log 2)²/(3κT). The geometric Einstein tensor of a prescribed smooth interpolation can be used as a conserved source, but not honestly advertised as ordinary NEC-respecting matter. Each endpoint individually is a lawful static vacuum geometry; a kinematical KS background displacement is not a vacuum history connecting the endpoints. The bound is restricted to the homogeneous class, not a claim about every spacetime or every finite region.

An actually source-free time connection with nonstatic shear endpoints was studied separately on compact Taub, where first/second adiabatic corrections of the Weyl sea are necessary. This result does not replace that calculation or infer gravitational backreaction from an externally specified fermion map. The Fock convergence, causal estimate and continuum inequalities are analytic; KSFockShiftTime checks the actual directional Bianchi-I Hamiltonian/null Ricci identities and explicit endpoint log-shear norm. For the scope of cosmological adiabatic states see [Hollands](https://arxiv.org/abs/gr-qc/9906076); our two-level estimates and positive rapid-shift coefficients are specific to the present shape-translation question.
