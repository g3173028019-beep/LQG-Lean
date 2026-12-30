[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Dirac-vacuum cost of the torsion corrections on a closed screen

The geometric null expansion in the Cartan-eliminated Holst–Dirac relation needs (γκ/2)j₅·n on a surface; the gravitational angular momentum needs (κ/4)j₅·(n×φ) in its normal-connection integrand. Are these matter readings defined at one sharp instant on a real continuum matter vacuum? No, already with a smooth spatial collar. But a **finite time aperture alone** gives well-defined vacuum-to-state readings for even a sharp spatial sphere. The following analytic two-point calculation derives distinct resolution laws; it is about the matter observable in the genuine Minkowski Fock representation, not six independent spin variables, and not a claim that a full quantum gravitational observable necessarily diverges.

## Physical spectral density, not a contact-term convention

Use one massless four-component free Dirac field, ℏ=c=1, no background gauge field, metric signature (+---) for this Fourier calculation. Set j₅^μ=:barψγ^μγ⁵ψ:, and write W(x)=∫d⁴p Ŵ(p) exp(−ipx)/(2π)⁴. The unordered positive-frequency **Wightman** density is

    Ŵ_μν(p)=[1/(6π)] Θ(p⁰)Θ(p²) [p_μp_ν−η_μν p²].

To fix both support and normalization, create a genuine particle–antiparticle pair of lightlike momenta q,r, q+r=p. Summing Dirac spins gives 4(q_μr_ν+q_νr_μ−η_μν q·r); two axial vertices give the same trace as vector vertices in this massless problem. In the timelike rest frame its spatial block is 2E²(δ_ij−u_i u_j) for a unit angular direction u. Its average is (4/3)E² δ_ij; the two-body phase space is 1/(8π) with standard relativistic normalization. This proves the formula by covariance without choosing a time-ordered renormalization contact term. Equivalently the z-current has true Weyl particle–hole spin matrix σ_z between the complementary helicity projectors of u·σ, giving squared amplitude 1−u_z² per Weyl pair. KSDiracScreenNoise checks this using the actual 2×2 matrices. Primary background on conserved free-fermion current normalization: [Osborn–Petkou](https://arxiv.org/abs/hep-th/9307010); the aperture and sphere results here are derived explicitly.

For a spatial current smear v(k), its positive weight is (ω²−k²)|v|²+|k·v|² inside |k|<ω. For any nonzero compact smooth equal-time spatial current test field, a bounded k region with nonzero |v|² already forces ∫^∞ω²dω. Spatial averaging alone cannot make the matter pointer on the vacuum finite. We characterize failure of the vacuum vector norm, not nonexistence of every possible weak bilinear form. Subtracting the vacuum mean, already zero, cannot change the norm.

## One planar resolved surface, full crossover

Let g_τ(t) be a unit-integral Gaussian of standard deviation τ; its squared Fourier weight is exp(−τ²ω²). Use a Gaussian normal collar of width ε and smooth dilated tangential windows F_L on a plane, normalized by their squared area ∫|F_L|². The squared transverse Fourier window per area is an approximate delta at zero transverse momentum. The variance of the normal flux per area tends exactly to

    (1/(24π³)) ∫₀^∞ dω ∫_{−ω}^ω dk ω² exp(−τ²ω²−ε²k²)
      = [1/(48π³ τ⁴)] [ 1/(1+ρ²)+atan(ρ)/ρ ],     ρ=ε/τ.

The δ-plane approximation here is only the limit of a specified finite smooth window; dominated convergence follows from the timelike support and Gaussian time factor at fixed τ. For the integral substitute k=tω and integrate ω³ first. For ε≪τ the result is 1/(24π³τ⁴); for τ≪ε it is 1/(96π²τ³ε) to leading order. The second divergence is present even at fixed positive physical collar. At ε=0, a unit tangential polarization on the same plane has only 2/3 the normal variance density since its tensor weight is ω²−k² rather than ω². These are per-area expectations, not variances of a point current.

## Closed spherical normal flux: conservation does not erase the noise

At radius R define Φ_R(t)=∫_{S_R} j₅·n dA as a time distribution, and Φ_{R,τ}=∫g_τ(t)Φ_R(t)dt. By Gauss, the spatial test function has Fourier transform −ik χ̂_B, with χ̂_B=4π[sin(kR)−kR cos(kR)]/k³. Since the current is conserved, the flux is minus the time derivative of the enclosed axial charge. It is *not* a zero operator. Its weight is precisely ω² k²|χ̂_B|². Radial integration using the previous exact spectral density gives the positive expression

    Var Φ_{R,τ} = (2R/(3π²))∫₀^∞ dω ω² e^(−τ²ω²) H(ωR),
    H(X) = ∫₀^X (sin x−x cos x)² dx/x²
         = X/2+sin(2X)/4−sin²X/X.

The identity follows by writing the integrand as cos²x−d(sin²x/x)/dx; H(0)=0. For τ≪R, H(X)=X/2+O(1) and dominated rescaling yields

    Var Φ_{R,τ} ∼ R²/(6π²τ⁴) = Area(S_R)/(24π³τ⁴).

For τ≫R the first nonzero term is H(X)=X⁵/45+O(X⁷), hence Var Φ_{R,τ}∼2R⁶/(45π²τ⁸). These two limits apply to an exactly *closed* surface, not a collection of uncorrelated flat elements. In particular the absence of a monopole at zero spatial momentum explains the additional powers at long aperture. Fixed τ>0 and ε=0 gives an actual finite norm; smooth collars converge to that vacuum-to-state vector by the same positive spectral bound.

## Rotation-current reading on the same sphere is different

Take unit axis Ω and φ=Ω×x. The matter part of the geometric angular momentum uses L_R(Ω)=∫_{S_R} j₅·[n×φ]dA, where n×φ=R[Ω−n(n·Ω)]. Let x=kR and j_l denote spherical Bessel functions. Directly Fourier-transform the angular tensor using the l=0,2 moments of n_i n_j. Relative to k̂ the transverse components of the resulting vector are 4πR³ [j₀(x)−j₁(x)/x] Ω_T, and its longitudinal component is 4πR³ [2j₁(x)/x] Ω_L. Thus

    Var L_{R,τ} = (2R⁶/(3π²)) ∫₀^∞ dω e^(−τ²ω²) ∫₀^ω k² dk
       { (2/3)(ω²−k²)[j₀(x)−j₁(x)/x]² + (4/3)ω²[j₁(x)/x]² }.

The angular factors are ⟨|Ω_T|²⟩=2/3 and ⟨|Ω_L|²⟩=1/3. As τ≪R its variance is ∼2R⁴/(27π²τ⁴); now the tangential weight uses the 2/3 transverse spectral density. A direct error estimate in the inner integral separates kR≤1 and kR>1; on the second range j₀−j₁/x=sin(x)/x+O(x⁻²), so the cross error is O(ω²[1+log(1+ωR)]/R³) against leading O(ω³/R²). As τ≫R use j₀−j₁/x→2/3 and j₁/x→1/3: the result is ∼8R⁶/(135π²τ⁶), a different IR exponent from closed normal flux. By rotational invariance the normal-flux scalar and each component of the rotational vector have exactly zero mixed vacuum covariance; this does not make the observables statistically independent.

In the stated classical readouts their coefficients are ±γκ/2 for the integrated expansion and −κ/(32πG) for the geometric angular charge. Multiply the displayed variances by the square of the appropriate coefficient for the individual **matter contributions**. The interacting joint state might have nontrivial geometry–matter covariance or constraint cancellations. No lower bound on the variance of a fully corrected interacting or relational LQG operator is inferred. The native Lean statements cover the actual helicity pair matrix, spectral/Ward contractions and the sphere primitive identity; the two-body phase space, radial Fourier/Bessel integrations, uniqueness of Wightman normalization and Fock-domain statements are analytical.
