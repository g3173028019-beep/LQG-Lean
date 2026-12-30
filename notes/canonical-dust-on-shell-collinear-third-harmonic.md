[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual on-shell collinear 3k radiation after removing the dust ruler; a curvature-only criterion for genuine growing matter

This resolves the open issue of the preceding collinear-scalar-return packet. A quadratic collinear TT wave emits no new tensor. At THIRD order an unadjusted, initially spatially flat standing wave does emit genuine, freely redshifting temporal AND spatial frequency 3k. Both outgoing quadratures are rigorously nonzero already for finite launch kη₀=32. The strained longitudinal dust ruler also generates a distinct apparent 3k harmonic at TEMPORAL frequency k; failing to remove it conflates two effects. There is a separate sharp criterion for growth of the actual concomitant 2k rest-matter grating. No Minkowski scattering amplitude or general nonlinear future-completeness assertion is made.

## 1. Which unadjusted initial data actually grow matter?

Use precisely the previous proper-time polarized T² Einstein-dust chart, P=ε f(x) cos(kX)+O(ε³), x=kη, a=Aη², R=kη₀. Let A₂,B₂ be the 2k coefficients of longitudinal and mean transverse log scale factors and T=A₂+2B₂. For general constraint-satisfying data in this symmetry with no additional first-order scalar, the ordinary O(ε²) momentum constraint gives a conserved b=B₂+f²/8. The curvature term in the Hamiltonian constraint is (16b−f²)k²/a². Thus for actual proper rest-density contrast δ, not a driven-minus-homogeneous subtraction,
    x δ'+3δ=x²(16b−E)/8,    E=f'²+f²,    f''+4f'/x+f=0.
A useful exact energy primitive is K(x)=x⁵E+4x⁴ff', K'=x⁴E. It follows without solving another ODE that
    δ(x)=(R/x)³ δ(R)+(2b/5)(x²−R⁵/x³)−[K(x)−K(R)]/(8x³).
Every linear tensor solution on x≥R>0 satisfies f,f'=O(x⁻²), hence K(x)=O(x). The true growing matter coefficient lim δ/x²=2b/5 is nonzero if and only if b≠0. No kinetic-source sign can replace this criterion. For initially flat pure velocity b=0 and δ<0 decays by the previous result. For a pure displacement f(R)=q≠0 with initially A₂=B₂=0, isotropic extrinsic curvature and zero tensor rate, the EXACT finite-amplitude diagonal spatial metric with transverse factors exp(±2ε q cos(kX)) satisfies the comoving momentum constraint; the Hamiltonian constraint determines positive dust density locally at small ε. Now b=q²/8 and δ/x²→q²/20. It is the inherited intrinsic-curvature seed, not simply the square of a velocity, that distinguishes the two genuine preparations. The limit is for the perturbative coefficient, with the physical initial-value problem treated first on finite intervals.

## 2. Cubic radiation with a fixed nonzero coefficient

Specialize to the flat pure-velocity family. Write v=f'(R), y=x−R, μ=−R²v²/24. Then f=v(R/x)² Im[(1−i/R)(1+i/x)exp(iy)]. The local primitive above evaluates the previous integral explicitly:
    T=μ+x²E/8+xff'/2−R⁵v²/(12x³),
    T'=−xE/4−3ff'/2+R⁵v²/(4x⁴),    T''+4T'/x=(f²−3f'²)/4.
Let p be the actual ε³ cos(3kX) coefficient in P. The geometric subtraction g=p−Tf/4 has zero initial displacement and rate; the old 3k component at temporal frequency k is exactly μf/4 at leading redshift order. The EFE now give L₃g=S(x), L₃=∂²+4∂/x+9 with 4∂/x meaning (4/x)∂, and
    S=(11f³+27ff'²)/16 + (x/4)f'E − R⁵v² f'/(4x⁴).
Set v=1 until the final cubic rescaling. Using the exact Jost solutions (1±i/(3x))exp(±3iy) of the redshift-stripped equation,
    I(R)=∫_R^∞ (x/R)² (1−i/(3x)) exp(−3iy) S(x) dx,
    (x/R)² g(x)=(1/3) Im[exp(3iy) I(R)]+o(1).
The integral is absolutely convergent. T−μ=O(x⁻²), so using p−μf/4 in this limit gives the same two free quadratures. This also follows by measuring a third temporal harmonic independently from the original-frequency ruler contribution on the fixed dust foliation.

**Exact finite calibration.** Expand f=a exp(iy)+conj(a) exp(−iy) and analogously f' with b₁, where z=R/x, r=1/R, a=z²(1−ir)(1+irz)/(2i), b₁=z²(1−ir)(i−3rz−3ir²z²)/(2i). The four temporal Fourier coefficients n=3,1,−1,−3 of S are finite Laurent polynomials. With u=x/R the n=3 integral is powers of u⁻¹. For n≠3 put m=3−n and integrate powers by I_j=(1−imR I_{j−1})/(j−1), I₁=W(mR), W(Y)=e^{iY} E₁(iY)=∫₀^∞ e^{-t}/(t+iY) dt. The last equality follows by Laplace representation with an Abel regulator and taking the limit at Y>0. For R=32 this yields EXACTLY
    I=P+U₂W(64)+U₄W(128)+U₆W(192),
    P=7361600/21−4550414 i/105,
    U₂=(−105875968−937132976 i)/63, U₄=(−123671552−944306336 i)/63,
    U₆=(−42342912−3980016 i)/35 .
Expanding 1/(t+iY) by the finite geometric identity through degree seven bounds the complex remainder by 8!/Y⁹ after integration; no divergent infinite asymptotic series is used. The attached independent exact script reproduces the coefficients from the physical forcing. The rational center and l₁-propagated error radius give
    −23/1000 < Re I < −22/1000,    −36/10000 < Im I < −34/10000.
Thus both free quadratures are strictly present and have known signs on this fixed, ordinary positive-density development (for v>0).

**Short-wave asymptote.** Put F_n=u²(1−ir/(3u)) S_n. At the resonant n=3 the r⁻¹ and constant terms vanish exactly (the leading same-direction interaction cancels). The coefficient of r is 13/(32u⁵), giving 13/128 to I after dx=R du. For n=±1 the r⁻¹ envelope is (u−1)/(8u⁴). Their constant envelopes respectively are −i(12u²−11u+32)/(96u⁵), +i(12u²−19u+40)/(96u⁵). For n=−3 both leading terms vanish. For nonzero m integration by parts with t=x−R yields the endpoint F_{n,0}(1)/(im)+F'_{n,-1}(1)/(im)². The remainders are O(1/R): all envelopes are finite sums of inverse powers; after three integrations the L¹ norm of the third derivative of R F_{n,-1}(x/R) is O(1/R), and two integrations suffice for the constant part. Hence I=13/128−13/64+5/64+O(1/R)=−3/128+O(1/R). The genuine outgoing sine coefficient tends to **−v³/128**; its cosine partner is O(v³/R). Note that at fixed v the small-amplitude positive-dust neighborhood shrinks with R. Derivatives are taken at ε=0 separately at each R; no fixed-amplitude uniform-in-R expansion is asserted.

**Physical and graph scope.** The freely radiated on-shell 3k component is distinct from the permanent dust-ruler sideband, from an early-time Taylor coefficient, and from the earlier noncollinear *quadratic* emission. This is a standing-wave preparation on an expanding dust background with true scalar backreaction, not a cross section for one co-propagating plane wave in vacuum. The pure-velocity experiment has the same exact Gauss-preserving initial graph lift and regular HLL branch as in the preceding packet. A pair of redshift-weighted samples separated by a late conformal quarter period π/(6k) recovers the two free quadratures after also reading T and f (or subtract μf/4). At each FIXED late pair, original finite-mode graph Taylor responses converge first graph-semiclassically then in spatial refinement; large readout time is taken last. Strict nonzero finite-R intervals therefore admit finite late readouts and sufficiently fine regular graphs that separate the leading physical third derivative from zero. This is not a Fock operator convergence assertion at third order. Std arithmetic certifies the local constrained identities and finite error-disk signs; the continuum EFE, functional estimates, finite-interval graph propagation and time-order limits are analytical, not kernel-checked in full. The independent symbolic certificate uses only exact rational/complex arithmetic.
