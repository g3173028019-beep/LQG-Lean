[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Equal incoming focusing does not decide whether a vacuum wave collision has a regular horizon

There are two smooth polarized vacuum characteristic experiments on the same finite incoming null segments. Each incoming wave separately has the same null area history, lapse, clock calibration and **tidal eigenvalues up to interchanging its two principal axes**. Both incoming waves are nonflat. Only the *relative* polarization of the second pulse is reversed. In one experiment, when the orbit area vanishes, the centre has bounded curvature and a local analytic Killing-horizon extension. In the other it reaches a scalar curvature singularity with T⁴ R_abcd R^abcd→64/27 in central proper time T. This is a finite-amplitude nonlinear consequence, not a perturbative signal on top of a prescribed singular background. Signature-changing, black-hole formation, or singularity resolution by the quantum regulator are not inferred. It illustrates the known horizon/singularity distinction in colliding waves rather than establishing a new general cosmic-censorship result; see [Chandrasekhar's group and related characteristic investigations](https://thesis.caltech.edu/8009/) and [Nutku–Halil](https://doi.org/10.1103/PhysRevLett.39.1379).

## Exactly solved characteristic systems and measured incoming data

Use polarized, orthogonally transitive vacuum data in areal gauge
 ds²=exp(Λ/2) τ^(−1/2)(−dτ²+dσ²)+τ(eᴾ dX²+e^(−P)dY²),
 τ=1−u−v, σ=u−v,  u,v≥0 .
The vacuum equations are
 P_ττ+P_τ/τ−P_σσ=0,  Λ_τ=τ(P_τ²+P_σ²),  Λ_σ=2τP_τP_σ.
They follow from the characteristic reduction in continuum-regge-collision-holonomy.md with orbit area α=τ; the two Λ equations are integrable by the P equation. Normalize Λ(1,0)=0 and fix the marked X,Y at the corner. Work near u=v=1/2, so data are needed only along e.g. 0≤u,v≤3/4 on the two incoming axes. This problem does not presume flat wavefronts stretching into a specified region before these segments; the characteristic congruences already have nonzero expansion at the corner.

Let p(s)=log(1−s)+3s²/2−s. In the first experiment set P(u,0)=p(u), P(0,v)=p(v). In the second set P(u,0)=p(u), P(0,v)=−p(v). Both have the same α on either incoming segment. The restriction of Λ obeys Λ_u=−τP_u², Λ_v=−τP_v² there, so the two *affine clock* calibrations agree exactly, not merely at lowest order. Reversing P on the second axis interchanges its two transverse rulers, implementable by a right-angle rotation of that incoming frame. All individual optical eigenvalues match after this interchange. These are genuine incoming gravitational tides: on either axis r=√(1−s), transverse scale factors b_±=r e^(±p/2), g_uv=−exp(2a). At the corner p'=-2, p''=2 and a'=−3/4 by the null constraint. The difference of the two transverse affine second-derivative rates, at unit initial s speed, is p''+[2r'/r−2a']p'=1. Thus neither pulse is a disguised flat relabeling. It is the relative frame in the two-wave problem that cannot be changed by one common exchange of labels.

## Same sign: smooth extension

Put W=σ²+(τ²−1)/2. Then
 P₊=log τ+W,     Λ₊=log τ+2W+Λ*,    Λ*=(τ⁴−1)/4+2τ²σ² .
These expressions satisfy all three vacuum equations and the first characteristic data exactly. The two-scale-factor metric reduces to
   e^W e^(Λ*/2)(−dτ²+dσ²)+τ²e^W dX²+e^(−W)dY² .
At τ=0, K=e^(Λ*(0,σ)/2)=e^(−1/8) is a positive constant, independent of σ. Define χ=X/√K, T₊=τ coshχ, Z₊=τ sinhχ. The leading K e^W(−dτ²+τ²dχ²) becomes K e^W(−dT₊²+dZ₊²). The remaining coefficient e^(Λ*/2)−K is a smooth function divisible by τ². Hence its dτ² correction is smooth too, since τ²dτ²=(T₊dT₊−Z₊dZ₊)². W and all remaining terms are analytic functions of T₊²−Z₊² and σ. The metric is nondegenerate near the central fixed-X endpoint and through a neighborhood of the corresponding null surfaces. The X-translation Killing norm vanishes there. This is a local covering-space extension; a compact boost quotient needs a choice of branch and is not asserted to have an everywhere globally Hausdorff bifurcate extension.

## Opposite sign: a curvature singularity in the actual unique vacuum solution

The opposite-sign Goursat problem has a unique smooth solution on every compact subtriangle with τ>0 by the linear hyperbolic equation; Λ then follows by quadrature. Reflection σ↦−σ gives P₋ odd, Λ₋ even. In particular P=P_τ=P_ττ=P_σσ=0 on the centre and the curve σ=0, X,Y constant is a timelike geodesic after proper-time normalization.

For clarity, parity alone does not bound spatial gradients near τ=0. Choose a small fixed τ₀ and extend the smooth Cauchy data on a τ₀-slice from a neighbourhood of the central domain of dependence to smooth compactly supported σ data on the line. Finite propagation preserves the solution on a smaller central cone all the way to τ↓0. Fourier modes satisfy the Bessel equation with basis J₀(|k|τ),Y₀(|k|τ), with elementary constant/logarithm at k=0. The coefficients are Schwartz at large |k| up to fixed polynomial factors; near zero the permitted logarithms and k=0 limit are integrable. Small-argument expansions, splitting off the rapidly decaying |k|>τ^(−1/2) tail, yield P=V(σ)logτ+U(σ)+O(τ²(1+|logτ|)) in any fixed finite derivative norm in σ locally, and P_τ=V/τ+O(τ(1+|logτ|)). Thus P_σ=O(1+|logτ|), P_τσ=O(τ⁻¹) in particular at the centre. The construction uses only smooth data strictly away from the potentially singular incoming endpoints s=1.

At the centre Λ_τ=τP_σ², so Λ→Λ_c finite with O(τ²(1+log²τ)) correction; Λ_σ=0. Also Λ_σσ=2τP_τσP_σ=O(1+|logτ|), Λ_ττ=O(1+log²τ) there. The proper time to the limiting surface is T=(4/3)e^(Λ_c/4)τ^(3/4)[1+o(1)]. Direct orthonormal curvature has the leading Kasner exponents (−1/3,2/3,2/3): the σ radius behaves like τ^(−1/4) and the two transverse radii like τ^(1/2). To justify differentiating this leading form, in the normalized curvature every base relative second time derivative of these scale factors has coordinate order τ⁻², while the discarded mixed/spatial ones are O(τ⁻¹(1+|logτ|)+(1+|logτ|)²) from the preceding P,Λ bounds. They are multiplied by the same inverse base scale squared O(τ^(1/2)). The surviving orthonormal R_0i0i and R_ijij coefficients are consequently the Kasner ones to o(T⁻²). Squaring the Lorentzian curvature then gives
  R_abcd R^abcd=(64/27+o(1))T⁻⁴=(3/4+o(1))e^(−Λ_c)τ⁻³ .
A real divergence of this invariant cannot be removed by relabeling the transverse axes or the clock.

## Which part the finite gravitational probe can see

Use the same known-vacuum filtered 24-vertex, 14-internal-spin Lorentzian EPRL curvature measurements as in the preceding collision note. At any fixed τ>0 both geometries are smooth; in a physical freely falling tetrad choose the normal-convex star small enough and spins as in the calibrated regime. Reconstruct the Weyl tensor before contracting its electric/magnetic components (Kretschmann is 8(|E|²−|B|²) in vacuum), not by declaring a single transition intensity to equal a squared classical curvature. First remove the measurement and quadrature error at each fixed central proper time, then take the proper time to its endpoint. T⁴ times that reconstructed scalar has limit zero versus 64/27 in the two experiments. The matched regular branch uses its own finite proper time T to the endpoint, not the singular branch's areal-to-proper-time law. There is no claim of uniform semiclassical error at unbounded curvature with a fixed microscopic area, no end-to-end EPRL evolution and no finite-h singularity assertion.

Stock Lean checks the explicit regular wave/quadrature identities, matched unsigned focusing, nonzero incoming tidal difference and Kasner invariant coefficient. The characteristic existence, Fourier control, analytic extension and curvature asymptotics are analytic.
