[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A real finite-time caustic of the original full cubic Brown and Gaussian Hamiltonian flows

The inhomogeneous material pancake supplied values, one actual divergent force and a fixed-graph semiclassical obstruction. The stronger but different question here is whether a single nonzero-energy orbit of the genuine graph Hamiltonian can itself reach zero physical volume, not merely approach a family of separately prepared slices. On the homogeneous, anisotropic, pressureless subfamily the answer is YES for every sufficiently fine mesh, starting from the same smooth Einstein initial data. The graph reaches the pin a little LATER than Einstein proper time, not instead of reaching it. This is a classical principal-symbol statement for the original graph, not an extrapolation of the inhomogeneous derivative and not a result about fixed-ℏ quantum singularity resolution.

**True finite formula.** Use the smooth identity-holonomy branch (no center twists), Λ=0. Compact T³, diagonal positive fluxes (W,r,r), W=a², r=a ℓ, and homogeneous axial/transverse angles (Θ,b,b)=βμ(j,k,k). The spatial metric has lengths (ℓ,a,a). Translations, proper axis half-turns and exchange of the transverse axes combined with the appropriate internal rotations preserve this regular locus. All vector clovers vanish identically; hence at F<0 the two positive clocks have the same FULL graph vector field, not just the same number. There is no projection of an ambient transverse force. In `canonical-dust-axial-helicity.md`, K' homogeneous per cell is exactly −[r sin b(cos Θ+cos b)+W cos b sin Θ]/2. Its transverse velocity is −sin b(cos Θ+cos b)/4, its axial velocity is −cos b sin Θ/2, and the Gauss-normal velocity vanishes by the homogeneous symmetry. Contracting the actual clovers and double K gives F=A r/a+B a, where with g=β²,
    
    A=sin²b [1/2−(1+g)(cosΘ+cos b)²/(8g)],
    B=sin b sinΘ [1−(1+g) cos b(cosΘ+cos b)/(2g)].
    
This expression has no negative powers of r. We use its smooth continuation as a device for estimating the FIRST hit from the r>0 side; there is no assertion about evolving the original degenerate graph or any matching condition after the hit.

**Ordinary-time calibration and actual evolution.** Let h_μ=−F/μ², dropping the common energy normalization. The μ-scaled cotangent chart has constant Poisson coefficients in (W,r,k,j); in Einstein proper-time units they give dot W=2∂_j h, dot j=−2∂_W h, dot r=∂_k h, dot k=−∂_r h (the factor 2 between pairs is the two transverse links). Equivalently in (a,r,k,j), X_h f=(f_a h_j−f_j h_a)/a+f_r h_k−f_k h_r. Normalization is fixed by the continuum equation dot W=2ak, dot r=ℓ k+aj. All μ dependence is thus in the exact trigonometric h_μ. On compact W>0, finite j,k intervals it extends analytically in μ² and in either sign of r as an ordinary formula,
    
    h₀=r k²/(2a)+a k j,
    h₂=−g[(r/a){k⁴/6+(1+g)k²(j²+k²)/4}
             +a k j{(k²+j²)/6+(1+g)(j²+3k²)/4}],
    h_μ=h₀+μ²h₂+O(μ⁴),
    
in all fixed derivatives. On real precritical solutions h₀ equals κ times the Brown energy density divided by 2. From any fixed T₀>1 use the exact same continuum-sampled homogeneous initial data of `canonical-dust-material-pancake.md` with B=1 and T=T₀−τ:
    
    a=T^(2/3), r=T^(1/3)(T−1), k=−(2/3)T^(−1/3),
    j=−(2T+1)/(3T^(4/3)).
    
They solve X_{h₀} exactly, h₀=2/3, and at τ*=T₀−1, r has a SIMPLE zero of proper-time slope −1, with a=1 and bounded j,k. Integrate the *smooth formula* h_μ on a compact tube around this known ODE to a short time beyond τ* in signed-r coordinates. Analytic dependence on μ², ordinary fixed-dimensional ODE stability and the simple transversal zero give a unique first time τ*_μ near τ*, with r_μ>0 before it, h_μ>0 and W bounded below; compactness also excludes any earlier pin away from that neighborhood. On the whole open prehit interval this is exactly the finite graph flow for both original regular clocks. In particular the true physical volume μ³ar per vertex tends to zero linearly in finite dust time, the x-normal face area tends to W_μ>0, and the conserved positive total energy does not tend to zero. The energy divided by physical three-volume, calibrated to the comoving dust density, diverges; do not call this a quantum curvature operator.

**Sign, size and explicit coefficient of the delay.** The continuum remaining-time function in an open tube with kr+2a²j<0 is
    
    L=-2 a r/(k r+2a² j),    X_{h₀} L=−1.
    
It follows either by differentiating this rational expression, or by k sqrt(a)=constant and ℓ=Aa+B/sqrt(a) along a homogeneous continuum orbit. It vanishes exactly at the pin in this tube. Integrate its exact first variation along the true nearby finite graph orbit:
    
    τ*_μ=(T₀−1)+μ² D(T₀,g)+O(μ⁴),
    D(T₀,g)=∫₁^{T₀^(1/3)} g P(u³,g)/(324 u¹²) du,
    P(x,g)=720g x⁴+264g x³+240g x²+24g x−33g
            +960 x⁴+280 x³+260 x²+104 x−11.
    
Here u=T^(1/3), and the integrand is 3u² X_{h₂}L evaluated along the displayed exact solution. Every coefficient of P(1+v,g) as a polynomial in v≥0 and g>0 is positive. Consequently for EVERY fixed T₀>1 and β≠0 the graph delay is strict for all sufficiently fine meshes, but finite and order μ². Example T₀=8, β=1 gives D=113369/18432. This is a genuine nonzero-time nonlinear trajectory and conserved positive energy, not a first jet, a prescribed sequence of data at successive times, an iso-FLRW statement, or a universal no-bounce theorem. The ordinary isotropic LQC bounce and fixed-ℏ quantum dynamics are different claims.

**Verification.** The core checks the finite contraction, cleared remaining-time derivative identity, positivity of the exact integrand by expansion, and the rational example. The companion short SymPy replay independently expands the exact trigonometric expression, computes the Poisson bracket of L with h₂, and integrates it exactly. The fixed-dimensional symmetry and ODE arguments are analytical.
