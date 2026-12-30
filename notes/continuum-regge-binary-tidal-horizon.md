[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An individual binary throat: area deficit and initial speed of the marginally trapped tube

## What is measured

Take the exactly time-symmetric Brill–Lindquist vacuum data g=ψ⁴δ, K=0, ψ=1+a/r+b/|x-D e_z|, a,b>0 fixed and D large. The end at the first puncture has ADM mass M=2ac, c=1+b/D: inversion to R=a²/r gives the conformal factor 1+ac/R+O(R⁻²). M is not the bare parameter 2a or the outer mass 2a+2b. The strictly stable individual minimal sphere near r₀=a/c has area A. Put h₂=a²b/(c³D³). We obtain

 A/(16πM²)=1-(2/35)h₂²+O(D^{-7}).

In the local vacuum Einstein development take Gaussian normal slice time (unit lapse, zero shift), future unit normal T, outward spatial unit normal ν and outgoing null vector ℓ=T+ν. Initially the outward marginally trapped tube moves with normal speed β relative to T; z=cos θ w.r.t. the companion. With R₀=4ac the round physical radius,

 β=1+ (225/98)h₂²(87-30z²+7z⁴)/147+O(D^{-7}).

In particular the tube is strictly spacelike **also at the poles**, where the leading local shear vanishes. The area of the *outgoing affinely parametrized null wavefront* through the same initial sphere instead has A_null'(0)=0 and A_null''(0)=−(240π/49)h₂²+O(D⁻⁷). These are different surfaces. No claim about an event horizon, common outermost horizon, merger, gravitational radiation at infinity or global evolution is made.

## The nonlinear constrained mesh and the individual least area

Use the free-vertex Regge solutions of notes/continuum-regge-schwarzschild-throat.md on a fixed grid-aligned cubical annulus around the first puncture. The chosen smooth ψ is positive and harmonic on the annulus; both singularities are outside. Take an outer box large and an inner box small enough to contain a fixed collar around r=a in the intervening region. Impose the true harmonic Dirichlet data on the box boundaries only. Every free-vertex scalar constraint (the variation under vertex conformal scaling) vanishes exactly at the solved factors, with time-symmetric momentum. No replacement by samples or by the linear lattice stencil. The resulting metric from all tetrahedral edge lengths approximates g bilipschitz with error O(h_mesh), by the existing nonlinear existence/estimate. At fixed D this compares the infimum A_h of areas of boundaries of finite-perimeter sets separating the two sides of a fixed small spherical collar, not only faces of mesh tetrahedra. The free-vertex equation is not the full set of four-dimensional spacetime edge equations.

Write r=r₀s, ψ/c=1+1/s+Σ h_l s^l P_l(z), h_l=b(r₀/D)^l/(cD) for l≥1. The area of a radial graph s=1+w is a²c² times ∫s²(1+1/s+Σh_l s^l P_l)⁴ [1+|∇w|²/s²]^{1/2} dΩ. The radial density at zero input is (s+1)⁴/s², with f(1)=16, f'(1)=0, f''(1)=16. Put H=Σ h_l P_l. Its linear integral vanishes. The total second-degree term divided by 8a²c² is

 ∫[w(−Δ+1)w+2w Σ_l (2l+1)h_l P_l+3H²] dΩ.

The derivative in s of each external linear factor 4(s+1)³s^{l-1} at one is 16(2l+1); in particular the angular gradient term cannot be dropped at this accuracy. The mean-curvature operator at the round solution is a positive multiple of −Δ+1 on radial graph displacements. The implicit function theorem in C^{2,α}→C^{0,α} gives a unique small graph with smooth, indeed analytic, dependence on the external harmonic field on a slightly larger collar. Its linear response w_l=−(2l+1)h_l P_l/(1+l(l+1)). This reproduces the −5/7 quadrupole and the nonzero displaced dipole.

The same theorem for constant mean curvature λ yields a nested foliation of a fixed collar: the derivative of graph radii w.r.t. λ is initially a strictly positive constant and remains positive for small fields and λ. The outward unit normal n of its leaves has div n=λ, negative inside and positive outside the middle leaf. For any competitor E equal to the inside region E₀ on the collar boundaries, flux gives perimeter(E)−perimeter(E₀) ≥ ∫(χ_E−χ_E₀)div n ≥0. Choose the spherical measurement collar inside the foliated one but enclosing the graph. Hence the middle leaf is genuinely area minimizing among these separators, not just stationary among graphs. At fixed D, A_h=A[1+O(h_mesh)] follows by area comparison in both directions. No regularity assertion for finite-mesh area minimizers is needed.

Dividing the minimized quadratic area by 16πM² and using ∫P_l²=4π/(2l+1) gives coefficient [2−l(l+1)]/[2(1+l(l+1))(2l+1)] per h_l². The dipole at D⁻² cancels in the area at D⁻⁴. The l=2 term gives −2h₂²/35. There are no quadratic cross terms. At cubic degree h₁³ would also be D⁻⁶, but its coefficient is exactly zero under spatial inversion (all odd harmonics change sign). The remaining cubics are O(D⁻⁷); l≥3 squares and quartics are O(D⁻⁸). These estimates hold in fixed collar Hölder norms by the convergent multipole series and bounded Taylor derivatives.

## The first vacuum evolution, not just a coordinate shape

In the smooth slice let A° be the tracefree spatial second form of the deformed sphere. At K=0 its outgoing null shear is A°. Under g=ψ⁴δ, A°_g=ψ² A°_δ as covariant tensors; ∫|A°|²dA is conformally invariant. To linear order in w, A°_δ=−r₀(Hess w)^TF; the dipole Hessian is pure trace. Thus in the standard angular parametrization

 |σ|²=(225/98R₀²)h₂²(1-z²)²+O(D^{-7}).

For example the tracefree Hessian of P₂ has eigenvalue difference 3(1-z²); its norm squared is 9(1-z²)²/2. The O(D⁻⁴) corrections to the shear include nonlinear dipole terms and do not affect the squared leading term. Integrating gives ∫|σ|²dA=(240π/49)h₂²+O(D⁻⁷). The vacuum, twist-free, affine Raychaudhuri equation now gives A_null''(0)=−∫|σ|²dA, independently of later caustics. Consequently −A_null''(0)/[16π(1−A/(16πM²))]→75/14.

For the spatial slice variation of θ_ℓ on this time-symmetric data the stability operator is L=−Δ_Σ−(|A|²+Ric_g(ν,ν)). At zero companion, Σ is totally geodesic, scalar curvature of the slice vanishes, and its Gauss equation gives Ric_g(ν,ν)=−1/R₀², so L=R₀^{-2}(−Δ_{S²}+1). It stays strictly stable for large finite D. In the Gaussian slicing, the implicit-function branch of marginal spheres has initial normal velocity T+βν. By decomposing it as ℓ+(β−1)ν, affine Raychaudhuri and the spatial Jacobi formula give exactly L(β−1)=|σ|² on the initial leaf. Arbitrary boost/rescaling of ℓ is not made. The potential term of L remains positive by continuity, hence its inverse maps nonzero nonnegative sources to strictly positive functions. The leading correction solves (−Δ+1)(β−1)=(225/98)h₂²(1−z²)²+O(D⁻⁷). On axial polynomials Δ=(1−z²)∂²−2z∂, giving the explicit solution in the first section. The numerator has minimum 64 on [−1,1]. This is a genuine local Einstein evolution/constraint effect, not a statement that an arbitrary smooth trial graph traps or that all spacelike tubes radiate to infinity.

## Edge access and evidence boundary

On a solved triangle, (ℓᵢⱼ/ℓᵢⱼ⁰)(ℓᵢₖ/ℓᵢₖ⁰)/(ℓⱼₖ/ℓⱼₖ⁰)=(ψᵢ^h)² fixes the positive nodal factor. Let Y_i be its affine interpolant averaged on two fixed enclosing coordinate spheres R_i<D inside the computational annulus. The smooth means are c+a/R_i exactly. So two such observations give a_h,c_h, M_h=2a_h c_h with O(h_mesh^{3/2}) error; the l=2 length moment on any such sphere gives h₂=5(r₀/R_i)²〈ψP₂〉/c. These readouts use the marked Euclidean conformal chart, not a putative finite-lattice ADM operator. They make the iterated measurement quantitative:

 lim(D→∞) D⁶ lim(h_mesh→0) [1−A_h/(16πM_h²)]=2a⁴b²/35.

The smooth area and smooth end mass themselves are geometric quantities. For a convergent shape/shear readout one can harmonically reconstruct the regular part inside a fixed enclosing measurement sphere from its measured boundary values minus a_h/R_i, then add a_h/r. On an interior positive-distance collar harmonic Poisson estimates give convergence in every fixed C^k norm (O(h_mesh^{3/2}) for fixed D); the minimal graph and stability inverse there depend continuously on these data. This prescription does not assert that the undefined classical shear of a raw PL minimizer converges without this reconstruction, nor that four-dimensional Regge or EPRL dynamics have been derived.

Sources: [Brill and Lindquist, 1963](https://doi.org/10.1103/PhysRev.131.471) for the data and end masses; [Cabero and Krishnan, 2015, Eqs. 72–76](https://arxiv.org/abs/1407.7656) for the smooth binary horizon through D⁻³, its area up to an O(D⁻⁴) remainder and intrinsic tidal distortion. The sixth-order coefficient and the displayed null and marginal-tube rates refine that comparison and are not a refutation or a priority claim. The accompanying stock module checks the reduced quadratic coefficients, two measured monopoles, elliptic angular polynomial and rational focusing/area coefficients only. `continuum-regge-binary-tidal-trial.py` integrates the exact metric on the **linear-response trial graph** (no mesh solve); with a=b=1, D=32,64,128,256, the deficits divided by h₂² are 0.0528586, 0.0551751, 0.0562040, 0.0566848, approaching 2/35. Variational existence, GR evolution and the preceding limits are analytic.
