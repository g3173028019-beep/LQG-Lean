[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical optical balance of the reached future event horizon: independently resolved gravitational shear flux

The previous full angular horizon metric result yields a genuinely dynamical, nonaffine Raychaudhuri balance on the real future null congruence of the original small analytic Einstein–Gaussian evolution. In particular the electric and magnetic gravitational data produce strictly positive, separately measurable order-b⁶ shear focusing, even in a family with the same initial material mass and physical volume. This is not inferred from a coordinate radius, a horizon guessed from static de Sitter, or an imposed black-hole entropy formula.

## Physical generators and nonaffine equation

Use future conformal time b=e^(−ht), h=√(Λ/3), marked observer endpoint and null-angle label n of the preceding two optical notes. The genuine null front at each t has induced physical two-metric (q^H_{AB}(t,n)), with the generator connecting front points of the same n. Its tangent k=∂t+v^i∂_i is future-directed null with coordinate time component one; the material synchronous lapse is one, shift zero. This is a geodesic tangent with nonaffinity

    ∇_k k=κ_H k,      κ_H=Γ^0_ij v^i v^j
                         =q(Θv,v)=h+O(b²).

Indeed q(v,v)=1 and Θ=hI+O(b²), and the spatial geodesic equation with t as parameter has exactly this coefficient. This κ_H is not an independently specified stationary Killing surface gravity on a time-dependent horizon.

Define physical null expansion and shear endomorphism on the angular screen using the Lie derivative along k,

    Θ_H = (1/2)(q^H)^(-1) ∂_t q^H,
    θ_H = tr Θ_H = ∂_t ln sqrt(det q^H),
    Σ_H = Θ_H−θ_H I/2.

No twist term occurs, as the congruence lies on a regular null hypersurface. Ordinary optical tensor propagation (the commutator of covariant derivatives plus nonaffine tangent normalization) gives

    ∂_t θ_H = κ_H θ_H − θ_H²/2 − tr(Σ_H²) − g T_kk.          (1)

Here the Einstein equation removes Λ from null contraction. In actual Gaussian matter variables T_00=E_norm, T_0i=−j_i, T_ij=0, so T_kk=E_norm−2 j_i v^i. In the controlled future family E_norm=b³ρ∞+O(b⁵), j_i=b³J_i/√γ, and v=O(b) in material coordinates. Hence T_kk=b³ρ∞(x₀)+O(b⁴), positive sufficiently late for strictly positive boundary density. We use the ORIGINAL physical current for this term, rather than equating all Gaussian dust to stress-free comoving Brown dust at finite tilt. The ray's spatial shift from x₀ is O(b), also relevant only from fourth order in this displayed expansion.

## Independent shear coefficients from exact angular propagation

The proved full angular cut metric satisfies

    h² q^H = σ + b³ [Q_AB/2 + Q_nn σ_AB/4
           + (ε_(nAi) M^i_B+ε_(nBi) M^i_A)/(6h²)] + O(b⁴),

where Q=−2E/(3h²)−gρ∞ I/(9h²), and E,M are the actual normalized electric and magnetic spacetime Weyl tensors at x₀. The remainders allow the b derivative at this finite order by the regular conformal field and null ODE. Taking ∂_t=−hb∂_b and raising the angular index in the same screen yields

    θ_H = (gρ∞/(4h)) b³ +O(b⁴),
    Σ_H = b³ [ E_screen^TF/(2h)
                 −(ε_(nAi) M^i_B+ε_(nBi) M^i_A)/(4h)] + O(b⁴).  (2)

This actual congruence expands into the future at positive normal density. Its leading expansion is independently consistent with (1): inserting T_kk∼b³ρ∞, κ_H∼h gives −3h times the displayed θ coefficient = h times it −gρ∞. In fact the direction-calibrated magnetic distortion was a pure angular Lie derivative at the intrinsic scalar level, but here the calibration follows the actual null generators at fixed n. Taking an independently rotating angular chart at each cut would erase real information from the Lie derivative if not transforming its generator at the same time. Equation (2) retains the correct magnetic term in the dynamical shear.

The electric screen term is even under antipodal pullback, the magnetic term odd. For any symmetric tracefree 3×3 tensor A, projection P_n=I−nn^T gives screen norm squared

    |(P_n A P_n)^TF|² = tr A² − 2 n^T A² n +(n^T A n)²/2.

Using exact uniform sphere moments mean(n_i n_j)=δ_ij/3 and mean(n_i n_j n_k n_l)=(δ_ijδ_kl+δ_ikδ_jl+δ_ilδ_jk)/15, its angular mean is (2/5)tr A². Rotating a screen tracefree symmetric matrix by ninety degrees on one index and symmetrizing both indices multiplies its squared norm by four (this follows by writing entries a,b; b,−a). Cross electric/magnetic contributions integrate to zero by parity. Consequently the ACTUAL physical horizon shear power has the finite late response

    lim b^-6 ⟨tr Σ_H²⟩_n = (|E|²+|M|²)/(10h²).               (3)

The two independent parity terms, if measured separately before squaring, give their respective norms with the same coefficient. This is the original normal-frame tidal Frobenius norm, not a scalar polynomial spacetime Lorentzian invariant with indefinite sign. Equation (3) is strictly positive whenever at least one of these boundary Weyl tensors is nonzero, including the pure magnetic constrained positive-boundary family whose intrinsic cut scalar curvature was insensitive to magnetic polarization at cubic order.

## Exact teleological expansion decomposition and true shear contribution

Define the exact non-affine damping kernel along each n,

    K(t,u;n)=exp(−∫_t^u κ_H(s,n) ds),   u≥t.

The true expansion tends to zero at future infinity and κ_H≥h/2 at sufficiently late time. Multiply (1) by K, integrate to ∞, and use the established decay to discard the terminal term. This gives the exact optical balance

    θ_H(t,n)=∫_t^∞ K(t,u;n) [θ_H(u,n)²/2+tr Σ_H(u,n)²
                                        +g T_kk(u,n)] du.       (4)

In particular there is a rigorously defined additive shear contribution to the expansion for this ACTUAL geometry,

    θ_shear(t,n)=∫_t^∞ K(t,u;n) tr Σ_H(u,n)² du ≥0.

Its definition does not compare the actual metric to a fictitious shear-free solution with other geometric data frozen. The kernel, θ_H and matter are the actual coupled solution throughout. Since κ_H=h+O(b²), uniformly for all u≥t the kernel is exp[−h(u−t)](1+O(b(t)²)). If S(n) denotes the bracket in (2), then tr Σ_H(u,n)²=b(u)^6 tr S(n)²+O(b(u)^7). Integration yields

    θ_shear(t,n)= b(t)^6 tr S(n)²/(7h)+O(b(t)^7).

The area density along the actual ray tends to h^-2 sqrt(det σ), with no assumed spatial stationarity. Its log deficit to that limit equals the ordinary integrated expansion,

    log [h^-2 sqrt(det σ)/sqrt(det q^H(t,n))]
           = ∫_t^∞ θ_H(u,n) du .

Using (4), the shear-only additive part of that log deficit is therefore

    D_shear(t,n)=∫_t^∞ θ_shear(u,n)du
               = b(t)^6 tr S(n)²/(42h²)+ O(b(t)^7),

and its uniform angular average has the new strictly positive gravitational coefficient

    lim b^-6 ⟨D_shear⟩_n = (|E|²+|M|²)/(420 h⁴).               (5)

This is a physical shear-focusing contribution, not the FULL coefficient of order b⁶ in the unseparated total horizon area. The matter and nonlinear θ² terms and the geometry in κ_H also contribute at higher order. The exact subtraction in (4) identifies the shear contribution unambiguously even with nonzero material mass and current and even when both electric and magnetic fields are present. The comparison families can have the same initial total mass and physical volume: one has homogeneous data with E=M=0, another with pure electric or magnetic boundary data. They differ by a genuinely radiative positive contribution to this causal optical balance, rather than by a change of homogeneous cosmological parameters.

## Operational recovery over actual finite HLL proper-time intervals

As in the earlier full future conformal metric comparison, use the ORIGINAL Gaussian graph launched once at the exact general Gauss lift and evolved freely through T_f=c log(1/μ). Measurements of the resolved metric, true expansion Θ and original scalar/vector constraints supply κ_H and T_kk along the computed true optical ray using the actual geometric normal and angle calibration. Choose actual increasing epochs T_e=T_f/20, T_m=T_f/8. They obey both b_f=o(b_m^7) and b_m³=o(b_e^6). On the ENTIRE interval [T_e,T_m], the missing interval from b=0 to b_f and finite-receiver frame uncertainty give normalized cut reconstruction errors O(b_f/b_m) (and smaller metric consistency errors), all o(b_m^6) with spare analytic derivative and temporal accuracy. The regular conformal Hamilton flow can be differentiated in b and angular coordinates a fixed number of times on this subinterval; the optical derivative in physical t is −hb∂_b, so the normalized cutoff-radius denominators cost only controlled inverse b_m powers and the direct O(b_f/b) relative errors. If needed choose a still smaller ratio T_m/T_f and T_e/T_m to absorb any additional fixed derivative stencil powers. Graph sampling/interpolation and diagonal finite-mesh quantum measurement widths may be chosen at that required order; uniform field derivatives and analytic time evolution on each compact regular graph interval justify the finite temporal differencing, with no fixed-ħ noisy derivative claim.

For (3), leading shear at t=T_e is then directly resolved. For (5) use the exact optical equation or the explicitly separated shear integral: the local horizon log deficit is evaluated at T_e, and the actual nonaffine ray history, θ_H², matter and shear terms are measured on the genuine interval [T_e,T_m]. Truncating both time integrals in (4) at T_m misses at worst O(b_m³) for the whole log deficit (use bounded κ_H≥h/2 and the matter O(b³) decay), hence o(b_e^6). The separated shear tail decays even faster. Finite-interval reconstruction errors o(b_m^6) per unit time accrue at most an O(log1/μ) factor, still o(b_e^6) because T_m>T_e by fixed proportion. Thus this is a controlled order-b_e^6 physical dynamical balance and genuine gravitational focusing signal from the original propagated geometry over real finite proper times at every regulator. No graph photon propagation operator, fixed-ħ continuum approximation, or unqualified thermodynamic entropy identification is claimed.

**Proof scope:** the stock Lean module verifies the exact finite sphere moment contractions, rotated screen norm, cubic expansion trace and all nonaffine shear flux coefficients including positivity. Actual null optical propagation, Ricci/current evaluation, uniform asymptotic control, integral decomposition and graph-scale resolution are the analytic proof above.
