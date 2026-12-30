[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact critical moving-wall layer at a=c: Abel boundary condition and true geometric volume distribution

The critical negative-exponential potential a=c of the original flat LQC constraint lies between the established shallow expanding-wall dilation modes and steep translating null modes. Its earlier [finite-ratio critical clock propagation](lqc-past-actual-scalar-transport.md) controlled only packets staying strictly inside the receding wall. Here we construct a different actual experiment **in the critical wall layer itself**, including the genuine angular endpoints. The limiting equation is not the free half-line wave equation: its finite-ratio reflection data are tied by an explicit Abel boundary condition. For its nonzero smooth preparations the actual original volume readout has a new scale exp(cT)/sqrt(T₀) and an explicit sine transform law. This is a true finite scalar-ratio experiment and positive geometric probability, not the still outstanding critical same-fixed-compact-source ordinary zero spectral rigging.

## 1. The critical wall coordinate and regular finite-ratio scaling

Start from the exact original optical equation in x≥0, t=−T,

    u_tt=A u_xx+(A_x/2)u_x,      A=1+[q/(4c²)]e^(−2cT)cosh²(cx).

The relation to the actual integer-volume Hilbert space is the original sine transform and its exact [volume norm bridge](lqc-shallow-physical-volume-norm.md). At this precise slope the wall speed equals the free light speed. Set y=x−T, K₀=q/(16c²) and use the true critical wall change

    Z=e^(−cy)/(c√K₀),        A_wall=1+1/(c²Z²).

For the limiting stationary wall the exact derivative identity, retaining the co-moving clock term, is

    U_TT + 2c Z U_TZ − U_ZZ=0.

The cancellation follows since ∂_y=−cZ∂_Z and the A'_wall/2 derivative term cancels the 1/Z first derivative. Compare it to the true A=A_wall+δA, whose remainder is exactly
δA=(q/(4c²))e^(−2cT)[1/2+(1/4)e^(−2cx)], not a guessed smooth regulator.

Take T=T₀σ, Z=√T₀ r, ε=1/T₀ and consider σ∈[1,R] with R>1 fixed. Write F_ε(σ,r) for the rescaled angular field. Its *actual* equation is

    ε F_σσ + 2c r F_σr − a_ε F_rr − b_ε F_r=0,
    a_ε=1+c² T₀ δA r²,
    b_ε=T₀ r[c²δA−c δA_y/2].

On every fixed compact r interval the extra coefficients and their fixed derivatives are O(T₀^m e^(−2cT₀)) for appropriate fixed m. At r=0 the exact Dirichlet angular endpoint is retained. The other endpoint x=0 corresponds to r_max=e^(cT₀σ)/(c√K₀√T₀), exponentially far out. Clock future direction is **decreasing σ**. This distinction is essential: the error estimate below is dissipative in that direction, not a uniform estimate evolving further into the critical past.

## 2. Nontrivial limiting wall data from an actual Abel compatibility

The limiting first-order derivative equation is F_rr=2c r F_σr. Its exact form is

    F(σ,r)=∫₀^r G(σ+c s²) ds,

which makes F(σ,0)=0. To retain compact outer support without neglecting the distant original x=0 condition, impose

    ∫_σ^∞ G(v)/√(v−σ) dv=0            for every 1≤σ≤R.       (1)

This is an actual nonlocal boundary constraint, not a declaration of an absorbing layer. It follows that F(σ,∞)=0 since the integral in (1) is 2√c times that outer value. We construct nonzero smooth-enough data satisfying it.

Choose a nonzero real smooth G_tail compactly supported in (R+η,R+C) for fixed positive η,C with C>η. Impose the finitely many linear conditions that H(σ)=∫_R^∞ G_tail(v)(v−σ)^−1/2 dv and its first M derivatives vanish at σ=R, with M large, e.g. M≥6. Such nonzero functions exist by the infinite dimension of the compact support test space. This H is smooth/analytic for σ≤R. To extend G to [1,R], put z=R−σ, B(z)=−H(R−z) and use the explicit Abel inverse

    G(R−s)= (1/π) d/ds ∫₀^s B(z)/√(s−z) dz,       0≤s≤R−1.

Indeed the convolution of two inverse-square-root kernels on [0,s] is the constant π; applying the Abel integral to the displayed derivative yields B(s), since B(0)=0. This is exactly (1) after reversing the coordinate on the missing interval. Because B vanishes to order M+1 at zero, the inner correction is O(s^(M+1/2)) with derivatives through M matching zero at R. The exterior tail is smooth and also vanishes near R. Thus G has the required finite regularity on [1,R+C], and can be extended below 1 if a time collar is needed. The resulting F has compact radial support uniformly in σ, is smooth odd in r at 0 to the needed order, satisfies both endpoint values, and is nonzero at each σ (its derivative still samples the nonzero tail G_tail at a suitable r). This constructs a genuine leading critical wall transfer with a boundary dependence absent in the previously treated free interior cone.

## 3. Stable future transfer in the actual original prelimit

At σ=R prescribe the exact limiting F(R,r), F_σ(R,r) as Cauchy data for the actual ε equation, using the actual r(b) transformation. The data are strict original angular fields, odd at b=0 and zero well before the original other endpoint. Propagate by the true homogeneous quadratic constraint in its usual finite-clock Cauchy evolution toward σ=1.

Finite propagation keeps this experiment in a fixed bounded r region for that direction. Set s=R−σ, so the true equation is ε F_ss−2cr F_sr−a_ε F_rr−b_ε F_r=0. The positive radial characteristic speed at fixed r>0 is

    (√(c²r²+ε a_ε)−cr)/ε
          = a_ε/[√(c²r²+ε a_ε)+cr].

On r bounded away from zero this is bounded uniformly so long as a_ε≤2, as is true on any planned compact region for large T₀. A characteristic moving to larger r therefore cannot cross a suitable fixed linear expanding cone over the finite s interval; the fast branch moves toward r=0. Choose a fixed r_max large enough beyond that cone and the support of the comparison F. Localize the original coefficients smoothly outside this region if constructing on a fixed auxiliary radial interval; finite propagation ensures that the exact solution never uses the altered coefficients or that artificial boundary, and never reaches the original exponentially far r_max(σ). The physical r=0 Dirichlet condition is retained. One can therefore identify this solution with the actual scalar propagator by uniqueness.

For E=F_ε−F, let 𝓔=1/2∫[ε|E_s|²+a_ε|E_r|²] dr on that bounded region. Its residual is g=−εF_{ss} plus the exponentially small coefficient defects multiplying F_r,F_rr, of L² norm O(ε). Multiply the exact error equation by the conjugate E_s and take real parts. The mixed derivative gives the positive dissipative term c∫|E_s|²: explicitly −2cr E_sr E_s=−∂r(cr|E_s|²)+c|E_s|². The other integration-by-parts terms give

    𝓔_s+c||E_s||²
      = (1/2)∫ (a_ε)_s |E_r|²
           − Re∫[(a_ε)_r−b_ε] overline(E_r) E_s
           + Re∫overline(E_s)g.

Boundary terms vanish because the exact/limiting data vanish at r=0 and outside the cone. The exponentially small coefficients and Young's inequality absorb at most half the damping and bound the remaining growth by C𝓔+C||g||². Initial data of the error vanish (including its scalar derivative). Gronwall yields

    sup_{1≤σ≤R} ||(F_ε−F)_r||₂ ≤ C ε,
    sup ||(F_ε−F)_σ||₂ ≤ C √ε.

The energy argument is for the true perturbed coefficients, not a formal singular limit of unspecified modes. All displayed fields have enough derivatives by choice of M, or use ordinary finite-energy approximation. It supplies true finite-clock propagation from earlier scalar age RT₀ to later T₀; it does not assert uniform backward critical-wall propagation to arbitrarily earlier ages.

## 4. Original K norm and physical volume distribution in the critical layer

At fixed σ the optical relation is x=T−c⁻¹ log(c√K₀√T₀ r), so dx=−dr/(cr). For the compact radial error E vanishing at zero,

    ||E||_{L²(dx)}² = c⁻¹∫|E(r)|² dr/r ≤ C ||E_r||₂²,
    ||∂_x E||_{L²(dx)}² = c∫r|E_r|² dr ≤ C||E_r||₂²,

using |E(r)|²≤r∫₀^r |E'|² and the fixed support bound. The exact original norm estimate therefore converts the error to O(1/T₀) in the **actual geometric K Hilbert norm**. We do not simply equate that norm to flat optical L², which would be incorrect for this layer's nonvanishing spatial gradients.

To compute the actual volume law of the scaled limiting wave at that clock, let

    L_T=e^(cT)/(4c√K₀√T₀),        r=4 L_T tan(b/4).

The original sine representative is χ(b)=F(σ,4L_T tan(b/4)). Its exact number coefficients follow from sine inversion:

    f_n = (2/π)(n/L_T) ∫₀∞ F(σ,4L_T tan(v/(4L_T))) sin((n/L_T)v) dv,

with the integrand supported before the original endpoint. On the fixed compact support in v the composed radial profile and its fixed derivatives tend to F(σ,v); the smooth odd extension at zero eliminates spurious sine boundary terms. The Fourier-sine integrals have a uniform bound C min(u,u^{-m}) for at least m≥2 by the finite regularity, so the actual weighted Riemann sums in n/L_T converge, including both tails. Consequently the normalized physical law of volume N/L_T in this critical wall layer tends to

    Pr[N/L_T∈du] =
       u |∫₀∞ F(σ,r) sin(ur) dr|² du
         / ∫₀∞ v |∫₀∞ F(σ,r) sin(vr) dr|² dv,       u>0.

The denominator is positive because F is nonzero and the sine transform injective. Prior original K error control transfers all these bounded probability tests from the limiting radial profile to the true evolved number wave, with the normalized probability difference tending to zero. This displays a genuine geometry scale exp(cT)/sqrt(T₀) and a limiting volume readout from the actual critical scalar evolution, with moving-wall Abel boundary information explicitly retained. It is distinct from the earlier interior critical null packet and from the shallow log-periodic reflected cavity. These T₀-dependent preparations are true exact homogeneous solutions from finite scalar Cauchy data; we have not established that the entire family lies in one chosen fixed global self-adjoint reflection domain, nor the ordinary compact-source bare zero spectral limit at a=c.

Lean 4.37.1 LQCCriticalPhysicalMovingWallLayer.lean checks the exact drift damping numerator, residual absorption, variable-gradient balance and the true positive n/L number-sampling weight. The actual rescaled PDE, inverse Abel construction, future energy estimate and physical probability limit are analytic.
