[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact boundary-layer curvature blowup of the published Hayward geometric-series bounce hierarchy

Use Giesel–Liu–Singh–Weigl [arXiv:2405.03554v1](https://arxiv.org/html/2405.03554) (06 May 2024), published [PRD 111,064064 (2025)](https://doi.org/10.1103/PhysRevD.111.064064), §4.3 Eqs.(86)–(90). Their actual reconstructed local class II∩III Hamiltonian generates a sequence of polymerized vacuum metrics obtained by finite geometric-series truncations of the Hayward metric function. They correctly identify odd truncations as bouncing and even truncations as nonbouncing, and note convergence before the limiting bounce radius. We derive precise all-order curvature divergence at the moving approximation edge and quantify the failure of uniform interpolation through that boundary by an analytic boundary-layer law and a curvature-square integral. This is not a numerical scan over polymer parameters or a claim that the paper's stated pointwise convergence is wrong.

## 1. Original finite hierarchy and exact all-order curvature at the odd bounce

Let α>0, r_s>0 fixed, r_*=(α²r_s)^(1/3), and q=(r_*/r)^3. The original published finite hierarchy has static spherical metric
    ds²=−f_n(r)dT²+f_n(r)^(-1)dr²+r²dΩ²,
    f_n=1−g_n,     g_n=(r_s/r) Σ_(k=0)^n (−q)^k .
This is the actual Eq.(87) family in the source; we name g_n the squared PG radial speed, not a new polymerization. Odd n≥1 gives g_n=0 exactly at r=r_*, producing the marginal bounce in the reconstructed effective original class; the limiting full Hayward metric has g_∞=(r_s/r)/(1+q)>0 there.

For odd n use N=n+1 even. Then S_N(q)=(1−q^N)/(1+q), and g_n=r_s S_N(q)/r. Exact differentiation at q=1 gives
    S_N(1)=0,    S_N'(1)=−N/2,    S_N''(1)=−N(N−2)/2 .
With q'=−3/r and q''=12/r² at r=r_*, it follows
    g_n(r_*)=0,   g_n'(r_*)=3N r_s/(2 r_*²),
    g_n''(r_*)=(r_s/r_*³)[18 S_N'(1)+9 S_N''(1)]
               =−9N²/(2α²) .
Thus the exact metric coefficients at the odd bounce satisfy f=1, f'=-3N r_s/(2r_*²) and f''=9N²/(2α²).

For the actual static areal metric with any smooth f(r), direct warped-product Riemann contraction gives
    R_4=−f''−4 f'/r+2(1−f)/r²,
    K=f''²+4(f'/r)²+4[(1−f)/r²]² .
These expressions also give the continuous scalar values across ordinary metric horizons, if present. Substitution at the odd-order limiting bounce produces exact identities
    R_n(r_*) = [−(9/2)N²+6N]/α²
              = (3/2)(n+1)(1−3n)/α² ,
    K_n(r_*) = [(81/4)N⁴+9N²]/α⁴ .
In particular n=1 gives R=−6/α² and K=360/α⁴, exactly the source Eq.(66) values for its original symmetric LQC member. But as n→∞ along odd approximations, curvature at the shared limiting radius grows as N⁴, not towards the finite Hayward value. Every fixed odd truncation has finite metric curvature at its own bounce and each approximation tends to Hayward when r is fixed strictly above r_*; the curvature bound is not uniform in order. This is an exact all-order relation, not a high-order fit.

The vacuum scalar clock at each fixed odd bounce may also have the distinct caustic from giesel-symmetric-polymerized-vacuum-clock-caustic.md: g_n has a simple positive radial slope at r_*, so R−r_* vanishes quadratically in proper-time offset, and ∂t log|R'| diverges. The current result does not depend on this scalar-caustic fact; it concerns the true metric curvature already on the regular side of the approximating vacuum family.

## 2. Universal metric-curvature transition layer of width r_*/N

Resolve the shrinking approximate edge, rather than take r fixed first. Set
    r=r_*(1+s/N),     s≥0,
and regard s as a dimensionless distance across the layer; take odd n and even N=n+1. Then
    q(s)=(1+s/N)^(-3),
    q(s)^N=(1+s/N)^(-3N)→e^(−3s)
uniformly on any compact interval 0≤s≤S, along with its first two s-derivatives. This C² convergence follows immediately by explicit derivatives or by differentiating the logarithm; the fixed prefactor and denominator also converge in C². The exact metric family consequently obeys
    g_n(r_*(1+s/N))
       = [r_s/(r_*(1+s/N))][1−(1+s/N)^(-3N)]/[1+(1+s/N)^(-3)]
       → (r_s/(2r_*))(1−e^(−3s))
in C² on each compact s interval. The limiting **Hayward** g_∞ at the same radii tends instead to the constant r_s/(2r_*). Thus even the metric functions have a nontrivial order-one boundary layer at finite s.

Since d/dr=(N/r_*) d/ds, the exact scaled second derivative has a uniform compact-layer limit
    f_n''(r_*(1+s/N))/N² → 9 e^(−3s)/(2α²).
The first curvature terms are lower order on division by N⁴ (f_n' scales at most linearly in N, f_n uniformly bounded on any compact s interval). Therefore
    K_n(r_*(1+s/N))/N⁴ → (81/(4α⁴)) e^(−6s)
uniformly on 0≤s≤S. This includes s=0 and quantitatively describes the physical high-curvature layer. It proves the convergence of the metric at fixed exterior r and failure of uniform curvature bounds through the approximation edge from the same exact local model hierarchy.

In these static radial charts the absolute four-volume element is r² dr dT dΩ, independent of f (ordinary horizons cause no determinant singularity, and the region near r_* can also be covered by regular ingoing coordinates). Thus the geometric curvature-square integral on this radial layer, per unit Killing-coordinate interval and unit solid angle, has exact limit
    N^(-3) ∫_{r_*}^{r_*(1+S/N)} K_n(r) r² dr
       → (81 r_*³/(4α⁴))∫₀^S e^(−6s) ds
       = (27 r_*³/(8α⁴))(1−e^(−6S))>0   (S>0).
Here the physical layer width shrinks like r_*/N yet the integral of the actual squared Riemann invariant diverges as N³. This is a stronger diagnostic than just a pointwise large curvature at a single endpoint. It is a geometric integral, not an assumption that the source's gravitational effective action contains an Riem² term. Choosing a small fixed S if desired makes the construction a patch near the original minimum, and the proof is local in radius.

## 3. Every finite even truncation is nonbouncing but has a genuine central finite-time singularity

For even n the source formula is instead
    g_n=(r_s/r)[1+q^(n+1)]/(1+q)>0
for all r>0. Hence these solutions do not bounce, as stated. However their small-radius exact asymptotic is
    g_n(r) ∼ A_n r^(-p),       p=3n+1>0,   A_n=r_s(α² r_s)^n>0 .
The function f_n=1−g_n and its first two radial derivatives have differentiated polynomial asymptotics because the finite truncation is a finite Laurent sum. The exact static scalar then obeys
    K_n(r) ∼ A_n² [p²(p+1)²+4p²+4] r^(-2p−4) ,
which is a true curvature divergence. This includes n=0 Schwarzschild as a check. The actual marginal infalling LTB vacuum shell, from the reconstruction relation in Eq.(53), has ∂t r=−√g_n. Thus its remaining physical dust proper time τ_*−τ to zero radius is finite:
    τ_*−τ ∼ [2/((p+2)√A_n)] r^((p+2)/2).
Substitution yields the universal finite-proper-time leading blowup
    K_n ∼ [16 (p²(p+1)²+4p²+4)/(p+2)⁴] (τ_*−τ)^(-4) .
No finite even truncation of this published no-bounce hierarchy inherits the resummed Hayward regular center. The original paper does not say those finite even truncations are regular at the center; it distinguishes no real bounce and the fully resummed result. Our formula specifies their singular behavior and explains why no-bounce classification alone is physically insufficient.

## 4. Consequence for the claimed approximation regime

The full resummed metric g_∞=(r_s/r)/(1+q) is the actual reconstructed Hayward regular-center member. It has finite geometric curvature at and below r_*; its central limiting invariants from the source §4.2 are the standard de Sitter values. The finite odd hierarchy has a limiting-radius bounce whose metric curvature grows without bound in truncation order and develops a nonvanishing/differentiating boundary layer; each finite even hierarchy member is singular on approach to zero radius. All of these facts are fully compatible with the source's stated geometric-series convergence domain r>r_* and its observation that pre-bounce fixed-radius comparisons alone do not distinguish the two physical global trajectories. The present exact derivatives, compact-layer limit and proper-time singularity rates exhibit precisely how the local approximation fails where the purported change of central physics occurs. They do not imply the published full regular Hayward metric is singular or a statement about microscopic LQG.

Proof status: stock GieselHaywardTruncationCurvatureLayer checks finite coefficients of S_N derivatives, odd-bounce Ricci/Kretschmann and exact n=1 agreement, layer integral constant, and the even central proper-time exponent conversion. The differentiated boundary-layer compact convergence, actual metric curvature computation, integration and positive finite proper-time divergence are analytical; no parameter grid, numerical fitting, or full Lean build was needed.
