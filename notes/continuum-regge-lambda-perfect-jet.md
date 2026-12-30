[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Repairing the small-Λ stellar obstruction using ordinary flat data: a local corrected action through Λ²

What removes the missing 1→5 stationary translations? It is NOT enough to add a smaller Λ²-volume counterterm to the naive flat-simplex action, and no constant retuning of Λ fixes even the physical first-order *inner rods* on two regular placements of the same parent. We give the intrinsic constant-curvature action's expansion, including its missing order-Λ **triangle** term, implemented using original flat lengths and flat simplex Gram matrices. The resulting corrected flat-data action has the right radial response at order Λ and no position-dependent on-shell action through Λ² on the entire regular constant-curvature subdivision family. Direct independent rational computations on the actual five Lorentzian daughters reproduce both cancellations. This is a finite derivative expansion of the known curved-cell approach of [Bahr–Dittrich](https://arxiv.org/abs/0907.4325), not a claim of a new fundamental cosmological spin foam or an exact all-order cure by a second-order truncation.

## Which first-order displacement must be repaired?

Fix all ten genuine signed exterior geodesic squares of a parent, and compare at a flat positive-barycentric position X=Σλ_i y_i, v_i=y_i−X. Perturb to true constant curvature K=Λ/3, keeping these exterior rods fixed. In Riemann normal coordinates about the moving central point the tangent vectors to the five exterior vertices are v_i+O(K). The geodesic-square variation at fixed tangent vectors is −K[(v_i²v_j²)−(v_i·v_j)²]/3. Multiply each fixed-exterior equation by λ_iλ_j and add. Since Σλ_i v_i=0, the tangent-vector variations on the right equal Σ_i λ_i times the variation in the true central spoke square. By the flat (X,ρ) chart this last sum is dρ, regardless of how the four independent central-position variables were continued. Therefore
  r_c := dρ/dΛ = (1/9)Σ_{i<j} λ_iλ_j [v_i²v_j²−(v_i·v_j)²].
This is positive at regular all-spacelike daughters. In contrast, S_flat−ΛΣV gives r_v=E/H from the obstruction note. At its explicit hierarchy (4096,512,64,8,1)/4681,
  r_c=2459741440/307706859723,   r_v=276871512064/2557006206510405.
At the admissible hierarchy (65536,4096,256,16,1)/69905 the ratio r_c/r_v is about 273 rather than 74 (both exact ratios in the Lean leaf). Because the mismatch is already O(Λ), adding only a smooth Λ² term cannot repair these geodesic rods. Rescaling the cosmological source by a constant is not enough either.

## An explicit local curved-cell action written as a perturbation in flat boundary rods

For any fixed triangulation in the regular spacelike sector, write ε_K for the signed **total** deficit or Dirichlet exterior rapidity and A_K,V_K for constant-sectional-curvature triangle areas and simplex proper volumes at the supplied geodesic rods. The on-Einstein-curvature action is S_cc(Λ)=Σ_f A_K ε_K+3K Σ_σ V_K for K=Λ/3. The varying-curvature Schläfli identity reads Σ_f A_K dΘ_f=3K dV_K+6V_K dK per 4-simplex: the extra coefficient follows from constant-angle homothety V∝K⁻² and the fixed-K identity; it continues smoothly to zero curvature on the chosen branch. Thus at fixed geodesic rods ∂_K S_cc=Σ_f ε_K ∂_K A_K−3Σ_σ V_K. Taylor expansion gives the corrected formula
  S_cc(Λ)=S_flat+Λ L₁+Λ² L₂+O(Λ³),
  L₁=−Σ V₀ + (1/3)Σ ε₀ A'₀,
  L₂=(1/18)[Σ(ε'₀ A'₀+ε₀ A''₀)−3Σ V'₀].
Primes mean K derivatives at fixed ten rod squares; the boundary-area terms belong to this formula too. Holding boundary *area* instead of geodesic rods fixed or dropping the boundary term would change the question. In particular the order-Λ area correction need not have zero radial derivative merely because the unperturbed internal angles vanish.

For an intrinsically spacelike triangle with fixed side lengths a,b,c, semiperimeter p, μ=(p,p−a,p−b,p−c), set S₂=Σμ_i²=a²+b²+c² and S₄=Σμ_i⁴. The spherical area formula and its analytic continuation give
  A'₀/A₀=S₂/24,
  A''₀/(2A₀)=7S₄/2880+S₂²/1152−A₀²/48 .
For example expand tan(K A_K/4)=sqrt[prod_i tan(sqrt(K) μ_i/2)]; its cubic arctangent term gives the last negative summand. This is intrinsic to each triangle, not a choice of a four-dimensional extrapolation.

Here is a purely flat algorithm for V'₀ and ε'₀ suitable for the actual Lorentzian simplices. Choose a first vertex, put a_i=s_0i, c_ij=s_ij, G_ij=(a_i+a_j−c_ij)/2. In gnomonic coordinates at the first vertex the geodesic simplex is straight; its projective vertex Gram has exact entries
  [C_K(s_ij)/(C_K(a_i) C_K(a_j))−1]/K,   C_K(s)=cos(sqrt(Ks)).
Consequently its linear coefficient G₁,ij=[5(a_i²+a_j²)+6a_i a_j−6c_ij(a_i+a_j)+c_ij²]/24. Integration of the projective volume density (1+K x²)^(−5/2) over the straight reference simplex gives
  V'₀/V₀=tr(G⁻¹G₁)/2 − [1ᵀG1+tr(G)]/12,
where 1ᵀG1 in square brackets denotes the vector of ones on BOTH sides of the flat G, not G₁. The coefficient follows directly from the uniform five-barycentric second moments (1+δ_ij)/30. The Lorentz metric is used in every Gram and the absolute determinant gives the proper volume. 

For a facet normal pair define the five affine barycentric gradient rows N, constant terms β=(1,0,0,0,0), and M=NG⁻¹Nᵀ. On their common hinge the projective inverse metric adds K β_aβ_b to the normal scalar product, up to one irrelevant common conformal factor. Thus minus the first derivative of that normal Gram is D=NG⁻¹G₁G⁻¹Nᵀ−ββᵀ. With the flat proper-volume signed angle convention, the contribution of this simplex to the local oriented deficit derivative at triangle f opposite a,b is
  ε'_{σ f}=12V₀/A₀,f [D_ab−(M_ab/2)(D_aa/M_aa+D_bb/M_bb)].
This follows by differentiating the normalized Lorentzian normal-rapidity formula. It uses the same sign tested via the independent opposite-edge derivative and curved-spoke matching. Summing over incident simplices produces ε'₀. These formulas specify both counterterms with only flat rods and flat wedge functions.

## Actual first and second cancellations on the five daughters

On each developed regular 1→5 flat filling, λ_i is arbitrary in the admissible region. At ρ=0 the refined and original L₁ match: all inner ε vanish, areas and exterior rapidities add, and total proper volume is V. But the first radial derivative of L₁ differs from −E. For the first explicit admissible placement the independent signed-radial normal variation gives
  ∂_ρ Σ_f ε₀ A'₀=368688683386011/268435456.
Adding this term predicts (E−∂_ρΣ ε₀ A'₀/3)/H=r_c EXACTLY, as checked independently from the geodesic intervals above. This is not fitting a counterterm to one number: L₁ follows from the true curved Schläfli variation for every regular parent and shape.

At the flat filling the boundary ε₀ A''₀ terms cancel in L₂(daughters)−L₂(parent). The direct six-cell gnomonic and normal computation at the first placement gives
  ΔΣ_f ε'₀ A'₀=−3542495441342229582015/107551342713634816,
  ΔΣ_σ V'₀=10148172554065/67312929792,
  ΔL₂=−3591139123365221725375/1935924168845426688 = H r_c²/2.
In the true radial elimination of this corrected action the additional term is −(∂_ρL₁)²/(2H)=−H r_c²/2. The sum is zero, rather than the positive position-dependent U of the volume-only regulator. The same exact cancellations hold at the second placement, and analytically throughout any compact regular patch: the full constant-curvature cells have the geodesic on-shell filling and identical total Dirichlet action, their expansion is smooth including rod derivatives, and differentiation of that exact identity enforces these coefficient identities for every X. Equivalently evaluate all five corrected rod Euler residuals on the true curved subdivision: truncating at Λ² leaves O(Λ³) on such a compact patch. This suppresses the previous leading translation force; exact stationarity for finite Λ still requires higher terms or using the actual curved simplices. This computation is for a cosmological vacuum, NOT a repair of the separate inhomogeneous/dynamical scalar-clock regulator by fiat.

The stock rational certificate recomputes the actual curved-spoke response, radial curvature-weighted area variation, relative curved volumes and intrinsic-angle counterterms. The finite Lean leaf checks signed rational cancellations and excludes a constant cosmological rescaling. The constant-curvature geometry and differentiable remainder arguments above are analytic.
