[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full homogeneous material dynamics: exact positive dust mass volume-section scattering through true anisotropic shape and scalar

The preceding actual nonzero-twist homogeneous solution converges to a future limiting rescaled SPD metric, scalar and conserved shear charges. Here derive the actual canonical structure of this limit on fixed positive original dust mass. It is a genuine canonical scattering map from a fixed measured spatial volume to infinite spatial volume, not merely convergence of selected classical observables. It retains all five homogeneous unimodular shape directions (including genuine twist), and the independent scalar. This concerns relational volume sections of the ORIGINAL signed material trajectory, without replacing its dust proper time, changing any term in the source, or asserting a new quantum homogeneous model.

## 1. True full canonical split and positive mass shell

On the actual homogeneous regular chart q positive, original ADM momentum π^{ij}=V/κ(K^{ij}−θ q^{ij}), with V=√det q (unit material torus), θ=Tr K and κ=16πG. Write q=V^{2/3}Q, detQ=1 and Σ=V(K−θI/3). The canonical one-form is exactly
    π^{ij}dq_ij+P dφ
      = Tr[(Σ/κ−2Vθ I/3κ) q⁻¹dq]+P dφ
      = p_V dV+Tr[(Σ/κ)Q⁻¹dQ]+P dφ,
    p_V=−4θ/(3κ).
This follows because q⁻¹dq=Q⁻¹dQ+(2/3)dV/V I, Tr(Q⁻¹dQ)=TrΣ=0. The actual unimodular matrix cotangent variable is the Q-self-adjoint tracefree Σ/κ (five position and five momentum coordinates). Under symmetric matrix variations the displayed pairing is nondegenerate; no diagonal representative or fictitious extra internal variable is assumed. The scalar canonical pair is the original φ,P. Thus the full homogeneous physical symplectic form is an exact direct product volume pair plus shape/scalar cotangent form.

The original spatial C has no gradients in this symmetry sector, so the genuine signed material Hamiltonian on it is exactly
    H=−3κ V p_V²/8 + E/V,
    E=TrΣ²/κ+P²/2≥0.
Here E is the actual shape kinetic plus scalar energy numerator. The dust energy is the sign-reversed H=M>0, not a term added to H. The momentum D_i vanishes identically for homogeneous configurations. Positivity E follows from Q-self-adjoint Σ; the actual Hamiltonian preserves E as its dependence on all shape/scalar data is solely via E. The real volume velocity is V_t=−3κ V p_V/4. The expanding positive-dust branch selects p_V<0 and solves the true mass shell
    p_V=−R(V,E), R(V,E)=√[8/(3κ) (MV+E)]/V.
With M>0,V>0 this branch is regular for every E≥0. Its constrained proper-time dynamics is precisely the earlier full nonlinear matrix solution, since V_t²=(3κ/2)(MV+E).

Consider each surface of fixed positive energy M and fixed geometric volume v. Restrict the original canonical symplectic form to the section. Since dV=0 its pullback is exactly the nondegenerate canonical shape/scalar form, with p_V determined smoothly above and no residual gauge direction. This is a transverse section of the actual proper-time Hamiltonian flow (V_t>0). In particular the true section-to-section dynamics consists of actual physical gravity and scalar data, not arbitrary comparisons of different initial clock/matter preparations. The fixed M condition is classical here; it is not a simultaneous exact quantum sharp-volume/sharp-energy state (these actual quantities need not commute).

## 2. Relational generator and exact shape scattering

For any shape/scalar function f independent of V,p_V, its true signed dust-time evolution is df/dt = {f,E}/V. Dividing by the actual strictly positive V_t at fixed M gives its evolution along the measured volume itself:
    df/dV = {f,E}/[V√((3κ/2)(MV+E))] = {f,R(V,E)}.
This identifies the exact true relational generator R (the sign is positive). All such generators for different volumes commute under the actual canonical bracket, being functions solely of E. There is thus no hidden path order or unproven assumed conservation. For initial v0>0, map to v1>v0 equals the ordinary unit-time Hamilton flow of
    G_v1(E)= ∫_v0^v1 [R(v,E)−R(v,0)] dv.
The subtraction is a shape/scalar-independent constant and so leaves all genuine classical physics unchanged; it makes the generator converge at infinite volume. The integrand is explicitly
    √[8/(3κ)] E / [v(√(Mv+E)+√(Mv))].
For bounded E≥0 this is O(v^-3/2), and every needed finite E derivative also converges locally uniformly since v≥v0>0 and M>0. In particular at E=0 there is no singularity. Hence G_v1 and all derivatives on compact E sets converge to a smooth canonical generator G_∞. Direct elementary integration gives, with a= M v0 and c=√[8/(3κ)],
    G_∞(E)=2c[√E arsinh(√(E/a))−√(a+E)+√a].
Its derivative is
    G_∞'(E)= c arsinh(√(E/a))/√E     (E>0),
    G_∞'(0)=c/√a.
This equals the actual proper-time integral I_∞ of 1/V on the expanding mass shell. For E=0 both the shape and scalar charges vanish; the generator is smooth there by the preceding integral formula. Direct differentiation uses d/dE[√E arsinh(√(E/a))] = arsinh(√(E/a))/(2√E)+1/(2√(a+E)), the latter canceled by the square-root term. The finite v1 derivative is the corresponding difference of the two arsinh terms.

The exact Hamiltonian E-flow on the full true cotangent SPD_1 × ℝ has Q_s=Q0 exp(2Σ s), Σ_s=0, φ_s=P, P_s=0 (here subscript s on Σ and P denotes derivative). This follows either directly from the true kinetic canonical one-form or the real proper-time equations after multiplying by V. The flow is complete for all finite real s: tracefree self-adjoint Σ yields an SPD matrix exponential of determinant one; scalar is an affine line. Since E conserves itself, the G_v1-flow equals this exact E-flow for parameter G_v1'(E). Thus the true limit map is globally invertible symplectic (on each fixed M>0 and v0 section):
    (Q,Σ,φ,P) ↦ (Q exp(2Σ G_∞'(E)),Σ, φ+P G_∞'(E),P).
Its inverse uses the same conserved E and the negative flow parameter. The subtle state-dependent finite parameter does not destroy canonicity: it is the Hamiltonian flow of G_∞(E), not an arbitrary function of clock and nonconserved data. Noncommuting offdiagonal variations are included in the genuine Q matrix derivative. This yields an actual finite asymptotic canonical record of the independent scalar plus five gravity modes in the original expanding positive-dust material solution. It is a scattering equivalence, not a concentration of physical shape onto a universal isotropic shape. Future physical expansion rates isotropize; the actual rescaled global torus geometry retains its initial data under this invertible canonical transformation.

## 3. Physical response, original positive states and limits

The exact section scattering has a true symplectic tangent on each regular compact data set. In fixed bounded E ranges G_v1' approaches G_∞' by O(v1^-1/2); G_v1'' by O(v1^-3/2), and higher E derivatives faster. The actual matrix exponential and its derivatives are smooth in the true shape cotangent variables, including noncommuting Σ perturbations, so this is a C^1 (indeed C^r on compact regular data) canonical scattering limit. For a fixed transverse volume detector on a real expanding history its derivative of arrival clock is δt=−δV/V_t; the corresponding actual geometry perturbation is δQ+Q_t δt and similar scalar/momentum components. It agrees with the tangent of the precise section map above, rather than comparing at different uncontrolled dust times. In the true finite original regular canonical source, the same fixed smooth homogeneous profiles and nondegenerate scalar/metric charts give the finite compact interval principal detector comparison and physical Weyl tangent, as in the original conditional scalar-clock packet. The leading shape/scalar covariance for regular localized section data is pushed by this actual symplectic derivative; thus it preserves positivity and the CCR, and has a well-defined infinite-volume limit in this continuum benchmark. The finite-dimensional metaplectic tangent transfer is a normalized unitary for the corresponding true section CCR; this is NOT the exact full finite graph physical Hilbert evolution conditioned on simultaneously sharp dust mass and volume. A physically prepared fixed M, fixed V section can use regular narrowly centered data with their transverse directions separated by the actual positive V_t; no implication of a forbidden sharp quantum joint spectral projection is needed.

The nonzero twist example of the preceding packet is contained in the map: its global W= tanh(2s I) has exact nontrivial limiting response, while the true canonical shape also remembers the conjugate p=2s/κ. The scalar likewise has finite φ shift with conserved P. Generic Q,Σ need not commute in the coordinate basis; the matrix formula already gives the real mixed metric in the original fixed material labels. This is a useful original-source benchmark for late-time comparison of physical gravity states with actual matter and all homogeneous shape degrees, not merely optical data or phase-programmed coefficients.

The exact scattering theorem is classical full continuum on the genuine homogeneous sector. The graph transfer and quantum tangent assertions hold only on the established regular compact finite material intervals with resolving source limits; the asymptotic statement is about the canonical tangent/continuum map after these limits. It neither proves a simultaneous arbitrarily long fixed-graph/fixed-hbar transfer nor asserts a new direct quantization of this homogeneous Hamiltonian equal to the full LQG physical Hilbert space. The inhomogeneous mass/current coupling and cosmological singular endpoint remain separate research problems.

**Verification:** HLLActualHomogeneousVolumeScattering.lean checks the canonical trace momentum and exact source split, positive dust mass shell, true volume-clock derivative including its normalization, original shear/scalar energy invariant, subtracted-root identity and compatible scalar clock composition. The symplectic section construction, exact convergent scattering generator and global matrix evolution are analytic proofs above.
