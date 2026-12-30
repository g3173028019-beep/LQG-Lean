[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Higher-adiabatic original scalar future preparation with finite relative stress and actual homogeneous metric backreaction on the twisted dust center

The prior exact full twisted homogeneous dust background gives a true continuum scalar out scattering theory with finite out particle energy for a specified initial vacuum. That by itself is NOT enough to control all anomalous relative stress terms. Here choose a higher-order genuine initial Gaussian preparation, prove uniform stronger Bogoliubov decay sufficient for the full relative stress, and use it in the ORIGINAL material Einstein/source volume and shear response. The relative scalar source decays as a^-4 and the actual homogeneous relative metric has a convergent rescaled late-time shape. This is a full relative matter/geometry benchmark after the regular continuum limit, not absolute vacuum renormalization or fixed-Planck full gravity scattering.

## 1. Genuine higher-order initial normalization and stronger scattering rate

Use exactly the previous actual future-complete positive Gaussian-dust full homogeneous mixed matrix solution, independent scalar CENTER zero, and actual scalar Hessian in the direction-dependent Liouville variable τ:
    u''+(K²+U_e)u=0,
with K=|k|, uniform U_e^(n)=O((1+τ)^-2-n) for every fixed n. All lower-mode and zero-mode prescriptions remain as in that result; compare two states with the same separate zero mode. For large enough K put
    O=√(K²+U_e),
    W=√[K²+U_e−O''/(2O)+3(O'/O)²/4] .
W positive, uniformly comparable to K. All derivatives here are τ derivatives of the actual directional coefficient. This is a concrete specified high-order initial scalar Gaussian preparation; define normalized initial mode data u(0)=(2W(0))^-1/2 and u'(0)=(-iW(0)−W'(0)/(2W(0)))u(0). The scalar physical canonical variables on the initial slice follow exactly by the previous canonical Wronskian-preserving transformations. Choose regular normalized finite low modes separately. The approximate evolution w=(2W)^-1/2 exp(−i∫W dτ) is used only for proof and initialization; actual evolution satisfies the exact original u equation.

Its exact residual is
    w''+(K²+U_e)w=D w,
    D=K²+U_e−W²−W''/(2W)+3(W'/W)²/4
      =O''/(2O)−W''/(2W)+3[(W'/W)²−(O'/O)²]/4.
Uniformly in directions, O−K=O(K^-1(1+τ)^-2), O^(n)=O(K^-1(1+τ)^-2-n) for n≥1. Consequently W−O=O(K^-3(1+τ)^-4) and its finite derivatives n similarly O(K^-3(1+τ)^-4-n). To verify the last bound subtract the squared definitions first, W−O=[−O''/(2O)+3(O'/O)²/4]/(W+O); the numerator and its derivatives are O(K^-2(1+τ)^-4-n), denominator comparable K, and its differentiated reciprocal bounded accordingly. From the displayed D identity, W''/W−O''/O=O(K^-4(1+τ)^-6), with the squared first-derivative ratio difference even smaller. Thus
    ∫_0^∞ |D|/W dτ ≤ C K^-5 .
No unproven adiabatic asymptotic iteration is required; this explicit one correction is enough.

Express the exact u in the time-dependent Wronskian basis w, conjugate w, using variation of constants with both u and u' matched. The two coefficients obey a linear matrix equation with norm bounded C |D|/W since w solves the real modified equation with frequency squared K²+U_e−D, and |w|²=(2W)^-1. The normalized Wronskian is the exact unit one. Initial coefficients (1,0) by construction. Gronwall and absolute integral bound give convergence and offdiagonal coefficient O(K^-5), uniformly in e. Since W−K integrable, w has genuine outgoing positive-frequency asymptotics as before, so this coefficient is the actual true out Bogoliubov coefficient:
    |β_k|≤C(1+K)^-5 .
This controls the anomalous pair terms, not only |β|². Both actual evolved initial and actual out mode functions have uniform bounds |u|≤C K^-1/2, |u'|≤C K^1/2 for high K at all future τ; the preceding normalized approximate w, variation of constants and its inverse imply this, with constant independent of direction. Finite low K use the actual Volterra outgoing solution and regular finite initial data, hence bounded over the full future. Reverting to conformal v preserves these estimates for nonzero k via the uniform c_e,c_e' bounds.

## 2. Full relative scalar stress and genuine physical comparison domain

Consider the normalized incoming Gaussian state defined above and the true outgoing positive-frequency Gaussian state, comparing their original scalar tangent covariances on regular finite physical slices. They are in the same continuum Fock representation since the previous Hilbert-Schmidt test now holds even faster. In each mode, the exact covariance difference of configuration or derivative products is a sum of occupation terms of size |β|² and anomalous pair terms of size |αβ| times true out mode products; |α|²−|β|²=1. Use the actual physical derivatives on the true homogeneous geometry:
    ψ=v/a, Uψ=(v'−a'/a v)/a²,
    |∇_phys ψ|_q = K c_e |v|/a²
for a single Fourier plane mode. Thus any normal/orthonormal spatial relative stress component is bounded by C a^-4 K (|β|²+|β|) per mode on the whole regular future, since a'/a bounded there. The three-dimensional shell bound now gives
    ∑_k K(|β_k|+|β_k|²)<∞ .
Indeed the linear term is O(j²·j·j^-5)=O(j^-2) per shell. This is the stronger absolute convergence missing from the finite particle energy statement. Both chosen states are translation invariant in their equal sine/cosine covariances, so their relative source is homogeneous, with exactly zero symmetrized spatial momentum (same real quadrature cancellation as before). All homogeneous relative stress components are continuous and bounded by C a^-4, uniformly to infinite continuum future. The true relative matter stress is conserved in the distributional/ordinary integrated weak sense by approximation with finite Fourier sets and the absolute convergence above. No absolute vacuum energy subtraction prescription is asserted.

At the initial slice the signed covariance difference of these two Gaussian states is trace-class on the actual energy Hilbert space H¹×L²: per two-dimensional real mode use the energy norm equivalent to (Kψ,Π) at fixed initial geometry. The exact normalized mode estimates and covariance difference bound show its rank-two block trace norm is O(K(|β|+|β|²)); for the two quadratures merely multiply by a fixed constant. Sum converges absolutely by the previous estimate. This is a self-adjoint signed covariance difference; its positive and negative spectral parts have finite energy trace. Therefore the prior original signed displacement-covariance comparison realizes it exactly at the relative order via TWO positive normalized original finite graph preparation ensembles on the same common physical Gauss and scalar reference. Each separate preparation has its genuine CCR and finite relative energy; the signed quantity is a difference of physical states, not a negative Gaussian probability. This demonstrates that the actual original signed-source relative detector/test does not require an uncontrolled absolute vacuum infinite sum. It reproduces the intended incoming-vs-outgoing covariance stress and its relative gravity source in the established ordered graph limit. We are not claiming that the entire two uncut absolute continuum Gaussian vacua individually equal the finite original graph reference states beyond their specified relative covariance test.

## 3. Actual full homogeneous geometry backreaction and future shape

The true relative stress is spatially homogeneous with zero current, so the original full metric response is homogeneous and genuine D_i=0 at the correction order, by symmetry and the previously established true source Ward and regular physical response. It includes the complete five tracefree components, not a single diagonal Friedmann model. For this source write relative physical normal density ρ_1 and mixed spatial stresses T_1^i_j, S_1=Tr T_1, π_1=T_1−S_1I/3. All are O(a^-4) in the coordinate basis too because the shape eigenvalues stay uniformly bounded above/below; their metric dependence at this order is the actual background. The signed reference density correction is δM/V−M δV/V², with spatially constant conserved true mass correction δM=−ΔH_S(initial) at fixed identical initial geometry/canonical data. This uses D_i=0 and the actual full total scalar Ward, not an artificially fixed background cosmological constant.

For homogeneous actual positive q, Ric³=0. The trace-reversed Einstein spatial equation with arbitrary homogeneous spatial matter stress gives
    K_t=−θ K+(κ/2)[T+(ρ−Tr T)I/2].
The exact volume and shear equations are thus
    V_tt=(κ/4) V(3ρ−Tr T),
    (V S_geom)_t=(κ/2) V π,
where S_geom=K−θI/3 and π=T−Tr T I/3. Reference dust contributes no π and zero spatial stress in the actual material chart. Linearize around our background pure dust+nonzero constant Σ. With the full genuine relative stress, the actual relative equations become
    δV_tt=3κ δM/4+ (κ/4) V(3ρ_1−S_1),
    δΣ_t=(κ/2) V π_1,
    δQ_t=2δQ Σ/V+2Q δΣ/V−2QΣ δV/V².
The last is the derivative of exact true Q_t=2QΣ/V; order of noncommuting matrices is retained. All six actual metric components are thereby determined on every regular compact future interval, with the true initial metric/canonical perturbations zero for this relative state comparison (the reference masses differ as fixed above). These equations and the actual scalar and matter conservation include the full signed constraints: by the original Ward law the initially established residuals propagate, and the spatial matter form is the genuine source, not an independent frozen stress. In particular no actual matter force is dropped from the tracefree or mixed shape equation.

Because V=a³~t² and ρ_1,S_1,π_1=O(a^-4), the inhomogeneous matter terms V stress are O(a^-1)=O((1+t)^-2/3). Integration gives
    δV = (3κ δM/8)t² + O((1+t)^(4/3)),
    δΣ=O((1+t)^(1/3)),
    δV/V→δM/M, δS_geom=δΣ/V−Σ δV/V²=O((1+t)^-5/3).
The actual δQ equation has integrable coefficient Σ/V and integrable forcing δΣ/V and ΣδV/V². Gronwall yields a globally bounded δQ, and absolute integrability of δQ_t gives a finite asymptotic δQ∞ with remainder O((1+t)^-2/3). This includes the true mixed metric connection and rescaled global twist response. The absolute scale changes consistently with the actual distinct dust mass (if masses are chosen equal by also shifting initial gravity data, δM term disappears; no such hidden adjustment was made here). This is an actual matter-induced finite homogeneous gravity scattering correction, not a perturbation whose gravity must stay bounded only because the independent scalar Hessian was prescribed. The result gives no nonperturbative global-in-time quantum gravity stability or nonlinear finite-amplitude control.

The actual regular signed original graph comparison and true smooth/finite-energy relative stress theorem recover this relative geometry after the ordered continuum limit on each available compact proper interval. The infinite future estimates are exact continuum linearized matter/geometry estimates on the actual full nonlinear classical center; they do not interchange an unbounded future interval with fixed-graph/fixed-Planck full source evolution. The stress and its full geometry response are genuinely finite relative quantities, while the separate full absolute renormalization problem remains excluded.

**Verification:** HLLActualTwistedFutureRelativeStress.lean checks the exact higher WKB residual subtraction, conformal physical derivative factor, actual 3D anomalous stress summability shell, true trace volume equation and relative dust mass separation. Actual uniform future derivative, WKB variation of constants, signed energy covariance, complete homogeneous Einstein backreaction, and asymptotic bounds are analytical proofs above.
