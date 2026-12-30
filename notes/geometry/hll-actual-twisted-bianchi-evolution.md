[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact finite material time through true homogeneous twist/dust/scalar geometry, including future completeness and anisotropic global winding

The original twisted T² sector admits a particularly clean NONLINEAR solution of the actual four-dimensional signed material-time equations. We solve arbitrary positive homogeneous matrix metric q(t), not just diagonal shape coordinates. This includes genuine nonzero mixed extrinsic twist, exact homogeneous scalar momentum and a physical strictly positive Gaussian-dust mass, and gives the actual global geometric holonomy on a full future-complete continuum trajectory. This is a positive original dynamics result, not the construction of a different Hamiltonian or a fixed-Planck claim.

## 1. True full component original continuum equations

Fix periodic material coordinates of unit coordinate volume, lapse one, shift zero, and convention K=q⁻¹q_t/2. All metric components are spatially constant, with arbitrary SPD initial q0 and q0-self-adjoint initial mixed K0. Hence intrinsic spatial Ricci is exactly zero, full spatial momentum residual D_i=0. An independent original homogeneous real massless scalar has actual momentum P=V φ_t, V=√det q, conserved by the true homogeneous scalar equation. The actual Gaussian dust residual is positive mass M=Vρ_d, constant by the original pointwise material Ward identity. Thus true total comoving stress is ρ=M/V+P²/(2V²), p=P²/(2V²) and j_i=0.

Use κ=16πG. In the original positive regular continuum chart the actual signed C,D give θ²−Tr K²=κρ with θ=Tr K. The independent spatial Einstein equations, or the original regular ADM canonical equations, are
    K_t = −θ K + κ(ρ−p)I/4 = −θ K + κ M I/(4V).
For clarity the full four-dimensional curvature convention yields R_ij raised with q = (K_t+θK)^i_j when R³_ij=0; the trace reversed isotropic source is R^i_j=(κ/2)(p+(ρ−3p)/2)δ=κ(ρ−p)δ/4. Time component uses R_tt=−θ_t−Tr K²=(κ/4)(ρ+3p). The latter follows from the displayed evolution and scalar constraint, so no forward Einstein equation is omitted. All mixed indices here are in the true material coordinate basis. Because K is self-adjoint for q and q_t=2qK, symmetry is preserved. No diagonal ansatz on the original source or external matter equation was introduced.

Trace θ_t=−θ²+3κM/(4V); exact tracefree S=K−θI/3 satisfies S_t=−θ S and thus Σ=V S constant as a matrix. Since V_t=Vθ, we obtain
    V_tt = 3κM/4,
    V_t² = (3κM/2)V + D²,
    D² = (3/2)Tr Σ² + (3κ/4)P².
The scalar stiff pressure cancels from the volume acceleration, not from the scalar constraint. In particular Tr Σ²≥0, since the initial Σ is self-adjoint in a positive metric. Given actual constraint-compatible V0>0, w0=V_t(0)>0 and M>0, the complete solution on the positive volume branch is
    V=V0+w0 t+(3κM/8)t²,
    I(t)=∫_0^t ds/V(s),
    q(t)=(V/V0)^(2/3) q0 exp(2Σ I(t)),
    φ(t)=φ0+P I(t),
    K=V_t/(3V) I_3 + Σ/V.
The matrix exponential is SPD after conjugation by q0^(1/2), determinant one because Tr Σ=0, so its reconstructed √det q indeed equals V. It commutes with Σ, and direct differentiation recovers q_t=2qK and the actual mixed Einstein equation. The initial volume first integral persists identically by the displayed quadratic, so the exact original scalar residual stays M; the momentum residual stays zero. All Einstein equations and source conservation thus hold along this entire trajectory. Existence and uniqueness in the regular homogeneous matrix ODE follow by direct smooth finite-dimensional evolution. This exact continuum proof is valid both for diagonal and true mixed extrinsic data. The solution includes the original gravitational twist sector of the preceding T² reduction, not a test scalar on a prescribed background.

## 2. Actual nonzero twist and a closed finite-time global geometric trajectory

For explicit material q0=I_3, V0=1, choose Σ_xy=Σ_yx=s≠0 and every other entry zero. Then with a=V^(1/3), c=cosh(2s I), d=sinh(2s I),
    q=a² [[c,d,0],[d,c,0],[0,0,1]].
Here c²−d²=1. The true T² block variables are G=diag(a²c,a²), B²=a²√c, γ=diag(√c,1/√c), A=a/√c, 𝒜_x=(d/c,0), exactly by the spatial Schur complement. The actual global geometry W¹=d/c is tanh(2s I), W²=0, for the unit period base. Thus
    W¹_t = 2s/(V c²),
    p_1 = (B⁴/(κ A)) γ_11 W¹_t = 2s/κ, p_2=0 .
This is precisely the same actual conserved gravitational canonical twist charge derived from the original ADM Legendre transform, not an arbitrary parameter identified only at t=0. It gives true nonzero twist curvature at every finite material time, changing the actual global horizontal path (and the physical marked cycle metric) even though every spatial slice has zero intrinsic curvature and identical local field coefficients to a diagonalizing local frame. The nonzero s contributes Tr Σ²=2s² to the true scalar constraint, so its gravitational energy cannot be dropped from the background volume evolution. The scalar independently contributes the strictly nonnegative P² term in D².

For the explicit same trajectory local shape u=log c/2 satisfies u_tt(0)=2s² since I_t(0)=1, and agrees exactly with the genuine twist force κ²p_1²/(2 B0⁶). The marked base cycle has squared length a²c, transverse y length a²c and cross term a²d. These are the actual proper lengths on the universal-cover flat homogeneous metric, with winding in physical material torus. The nonzero true W(t) thus persists for macroscopic clock intervals, not only a local Taylor slope. For any fixed integer phase m with m_1≠0, its measured exp(2πi m·W) has nontrivial variation; a wrapped phase need not be monotone globally.

## 3. Exact long future, bounded holonomy displacement, generalized Kasner end

For M>0, w0>0, κ>0, the quadratic V is positive and increasing for every t≥0. I∞ is finite since V~(3κM/8)t², hence the rescaled positive q/V^(2/3) converges to q0 exp(2Σ I∞)/V0^(2/3), a real asymptotic material shape and global winding, not necessarily the initial shape. When D>0 the actual primitive is
    I(t)= D⁻¹ log[(V_t(t)−D)/(V_t(t)+D) · (w0+D)/(w0−D)].
Indeed V_t²−D²=(3κM/2)V and direct differentiation gives I_t=1/V. The denominators are strictly positive since M V>0. Therefore I∞=D⁻¹ log((w0+D)/(w0−D)); when D=0 the limiting expression is 2/w0. In our explicit s≠0 case D>0, and W¹ converges to tanh(2s I∞), of definite nonzero sign strictly inside (−1,1). This gives the exact total change of true material spatial holonomy. The intrinsic spatial metric remains nondegenerate throughout the future, curvature spatially zero, shear S=O(t⁻²) and expansion θ~2/t.

The actual four-dimensional homogeneous spatial torus spacetime is future causal geodesically complete on this branch. Translations yield conserved covariant P_geo,i=q_ij dx^j/dλ for any affinely parametrized causal geodesic. With ε=1 for unit timelike or 0 for null, future-directed dt/dλ=√(ε+P_geoᵀq⁻¹P_geo). Since q/V^(2/3) stays uniformly SPD and V increases, dt/dλ is bounded above uniformly in the future along each fixed geodesic. At finite t all coefficients are smooth, so a maximal geodesic cannot end at finite proper/material time (spatial torus compact and velocity bounded locally). At t→∞ its affine parameter diverges by the previous bound. This is an actual regular classical continuum completeness result with genuinely nonzero twist and scalar, not an exact quantum spacetime completeness claim.

If D>0 the expanding branch has one past simple root t_b where V_t=D, so V~D(t−t_b). Let σ_i be the actual real eigenvalues of Σ in a q0-orthonormal frame. Then as the past root is approached from above,
    I(t)= D⁻¹ log(t−t_b)+O(1),
    q eigenlengths ∼const (t−t_b)^p_i,
    φ=(P/D) log(t−t_b)+O(1),
    p_i=1/3+σ_i/D .
Since TrΣ=0 and D² as above, Σ_i p_i=1 and Σ_i p_i²+(κ/2)(P/D)²=1. This recovers the actual generalized Kasner exponents for dust plus homogeneous scalar, with nonzero twist as real offdiagonal material geometry. It does not assert that the finite graph or finite Planck source follows this past-degenerate regime, where the regular positive chart breaks down. In particular this is not a claim of a quantum singularity resolution.

## 4. Original state preparation and precise time range of transfer

The data are the full positive regular canonical metric and extrinsic curvature variables of the original source (not separately programmed state derivatives), considered in the genuine original full regular Gauss chart. For small initial signed s,P on an expanding regular positive dust center, all true original residuals are strictly admissible; the initial physical mixed metric and its momentum are captured by the same original covariant Gram/extrinsic detectors as in the preceding twist proof. True regular graph Gauss-physical packet propagation under the full signed source and its actual analytic resolving continuum comparison apply on the common local compact proper-time interval: the scalar clock and mixed metric are now the exact same nonlinear continuum trajectory above. The original true geometric winding and energy/charge pairing do not rely on a freely chosen clock analyzer. The global-in-future solution is proven for the full original continuum symmetry equations; longer fixed compact regular intervals may be approached where the established full comparison estimates are available. We do not extrapolate the local graph-comparison theorem to arbitrarily long time at fixed graph, nor to simultaneous fixed-hbar ultraviolet gravity, nor to the degenerate past endpoint. This is a substantial explicit long-time continuum benchmark for the original non-orthogonal gravity/material sector and its regular finite-time physical readouts.

**Verification:** HLLActualTwistedBianchiEvolution.lean checks actual volume first integral and positive future expansion, signs and normalization of scalar/dust residuals, exact homogeneous mixed metric Schur relation and original twist charge, and generalized Kasner normalization. Actual matrix Ricci/SPD solution, global winding path, future completeness, logarithmic integration and physical source transfer are analytic proofs above.
