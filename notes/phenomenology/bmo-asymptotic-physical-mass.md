[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Three operational mass readouts and exact radial averaged null defocusing of the original BMO charged improved geometry

Use the actual Benítez–Mato–Olmedo [arXiv:2312.11450v1](https://arxiv.org/html/2312.11450v1), Phys.Rev.D109.064011 semiclassical continuum metric (Eqs.47–49, metric components with their symmetric cross entries), as specified in bmo-white-horizon-scalar.md. These are independent physical geometric observables rather than a new perturbation or a paper-error audit. In the chosen continuum approximation we find that asymptotic slow circular motions and Komar read the mass parameter, static-slice ADM reads a strictly larger mass, and actual weak lensing reads their midpoint. We also obtain a closed macroscopic normalization of the complete radial null defocusing. The source itself lists a non-vacuum O(r^-3) effective radial pressure; the resulting mass distinction is consistent with that long-range stress and not an accusation about the canonical observable definition.

## 1. Metric and invariant asymptotic coordinate

On either asymptotic exterior use the positive outward coordinate x>0 and areal radius r=√(x²+a²), where a=x_0^+>0 is the source's minimum areal radius; c=Δ/a>0. Put S=√(x²+c²), A=(S+a)/r, F=1−r_S/r+r_Q²/r². The exact static chart in the adopted continuum metric is
    ds²=−F dT²+(A²/F)dx²+r² dΩ²
       =−F dT²+B(r) dr²+r² dΩ²,
    B(r)=(S+a)²/(x² F).
The asymptotic Killing time T is normalized to have unit lapse at infinity. This follows by completing the square in the actual horizon-penetrating metric; no recursion to a different effective geometry. Since x=r+O(r^-1),
    F=1−r_S/r+O(r^-2),
    B=1+(r_S+2a)/r+O(r^-2),
    √(F B)=(S+a)/x=1+a/r+O(r^-2).
These are genuine areal-radius expansions, so the first-order radial coefficient is not a coordinate shift r→r+a.

## 2. Operational weak-field masses

The asymptotically static spacelike slices have vanishing extrinsic curvature and the usual asymptotically Euclidean metric. Their ADM mass is
    M_ADM=lim_(r→∞) r(1−B^-1)/(2G)=(r_S+2a)/(2G).
To justify the spherical expression, in asymptotically Cartesian coordinates the induced spatial metric is δ_ij+(B−1)n_i n_j; the ordinary ADM surface integrand gives r(B−1)/(2G) at leading order (the difference from r(1−B^-1) is O(1/r)). Equivalently this is the asymptotic Misner–Sharp mass. We use static slices with standard asymptotic falloff, not a horizon-penetrating slice carrying the slower PG shift falloff.

Komar mass for the normalized stationary Killing time is the asymptotic surface integral of the lapse normal derivative,
    M_K=lim_(r→∞) r² F_r/(2G√(FB))=r_S/(2G).
The same mass follows operationally from circular timelike geodesics far away: for angular frequency Ω=dφ/dT, the exact circular radial equation gives Ω²=F_r/(2r) independently of B, so r³Ω²/G→M_K. Such circular orbits are physically timelike for large enough r, as F−r²Ω²>0 there. The source's canonical label M=r_S/(2G) agrees with this stationary/orbital mass readout. The distinct ADM value is a finite asymptotic charge of the adopted continuum expectation metric, not a claim that the underlying quantum mass operator is ill-defined; the effective stress has the noncompact pressure tail reported by the source, and one cannot impose vacuum identifications of the two charges without checking the asymptotic material conditions.

A third independent readout is the physical bending of null rays, rather than assuming a post-Newtonian relation. For conserved Killing frequency E and angular momentum J, define impact b=|J/E|. A large-impact null geodesic returns to the same exterior after a single large areal-radius turning point r₀ with b² F(r₀)=r₀² (the familiar asymptotically monotonic ratio ensures this branch exists). The exact azimuthal trajectory is
    dφ/dr=b √(FB)/[r² √(1−b²F/r²)].
Using u=r₀/r and F₀=F(r₀), its total azimuthal angle is
    Δφ=2∫₀¹ √(FB)(r₀/u) [F₀−u²F(r₀/u)]^(-1/2) du.
The denominator can be factored exactly:
    F₀−u²F(r₀/u)=(1−u²) [
       1−(r_S/r₀)(1−u³)/(1−u²)
         +(r_Q²/r₀²)(1−u⁴)/(1−u²)] .
Both ratios have finite uniform upper bounds on 0≤u≤1; the first is u+1/(1+u) and the second 1+u². This makes the large-r₀ expansion uniform even at the turning point, with the common integrable (1−u²)^-1/2 weight. Together with √(FB)(r₀/u)=1+a u/r₀+O(r₀^-2) uniformly, it yields
    Δφ−π = (2/r₀) ∫₀¹ [a u+(r_S/2)(u+1/(1+u))]/√(1−u²) du
            + O(r₀^-2).
The first integral is one; the extra integral ∫₀¹ [1/(1+u)]/√(1−u²)du is also one by u=sin θ and the elementary primitive of 1/(1+sin θ). Therefore, with r₀=b+O(1),
    δ_lens(b)=2(r_S+a)/b+O(b^-2),
    M_lens=(r_S+a)/(2G)=(M_ADM+M_K)/2.
Thus the three direct geometric readouts are strictly ordered for a>0:
    M_orbit=M_K=M < M_lens=M+a/(2G) < M_ADM=M+a/G.
They coincide in the classical limit a/r_S→0 at fixed r_S, but not exactly at nonzero spacing parameter. The result has no dependence on the electromagnetic charge to this leading bending order except via a and is derived from actual null geodesics rather than the far-field scalar curvature alone. In the macroscopic source regime a~(r_S Δ/(4π))^(1/3), the fractional distinction is O((Δ/r_S²)^(1/3)), so the observational effect is tiny for macroscopic masses.

## 3. Exact radial null geometry and complete averaged convergence

Now use the signed continuum x coordinate through the actual transition, and retain F,A,r even. The continuation with regular horizon-penetrating sign chosen for a traversing radial ray has an affine radial relation
    x_dot=±E/A(x)
where E>0 is the chosen magnitude of conserved stationary Killing frequency. This follows directly from the conserved Killing energy and null condition in the static chart on every F≠0 patch, and from the regular mixed metric at each simple horizon by continuity; one of the radial null families in the horizon-penetrating chart is explicitly given by the simple ingoing first-order relation. Choose the sign of the traversing ray and affine orientation together; then x runs monotonically between the two large-radius ends. Since A is positive smooth at every finite x and tends to 1 at both ends, its affine length ∫A dx/E diverges at either infinity and is finite across all finite intervals. This is a complete radial null ray of the adopted two-ended effective continuum extension, not a claim about both geodesic families or the outgoing Cauchy-horizon perturbation stability studied separately.

Its areal derivative and second derivative are exact:
    dr/dλ=± E x/(S+a),
    d²r/dλ²= (E²/A) (a+c²/S)/(S+a)²>0 .
Use the standard warped-product radial null curvature identity. For any radial null tangent k in a spherically symmetric 2+2 warped metric, the curvature of the two-dimensional base is proportional to its metric and drops from R_ab k^a k^b; the sphere warp contribution is −2 r^-1 Hess(r)(k,k). An affine radial geodesic then gives
    R_ab k^a k^b=−2r^-1 d²r/dλ²
      =−2 E² (a+c²/S)/(S+a)³ <0
at every finite x, both outside and inside. Here the last expression uses A r=S+a. The corresponding parallel angular screen tidal component is −r''/r on each unit sphere-screen direction, so this is the actual observer-normalized optical defocusing, not simply a claim about an effective density. It implies asymptotically R_kk∼−2E² a/|x|³, the long-range radial NEC violation already suggested by the source's pressure asymptotic. At x=0, R_kk=−2E²/(a+c)². In particular fixed asymptotic normalization E and macroscopic a→∞ give a tiny radial null contraction at the center despite the background's large scalar curvature invariants; these are different curvature readouts.

The complete integral is absolutely convergent and strictly negative:
    I=∫_ray R_kk dλ
     =−2E ∫_ℝ (a+c²/S)/[(S+a)²√(x²+a²)] dx.
A coordinate rescale x=a z, ε=c/a=Δ/a² gives the dimensionally exact formula
    I=−(2E/a) J(ε),
    J(ε)=∫_ℝ [1+ε²/√(z²+ε²)]/
      [(1+√(z²+ε²))²√(1+z²)] dz .
As ε↓0, the integrand is dominated by 2/[(1+|z|)²√(1+z²)] for ε≤1, so dominated convergence gives
    J(0)=2∫₀∞ dz/[(1+z)²√(1+z²)].
Set z=sinh y, then t=e^(−y). The remaining half-line integral is ∫₀¹ 4t/(1+2t−t²)² dt = (√2/2) log(1+√2). For example an antiderivative is
    (t+1)/(1+2t−t²)
     +(√2/4)log[(t−1+√2)/(1+√2−t)],
whose rational part has equal endpoint values at t=0,1 and whose log part yields the indicated difference. Hence
    I ∼ −2√2 E log(1+√2)/a
when a²≫Δ. With the source's small-charge macroscopic scaling this tends to zero as r_S^-1/3 under fixed E, not as a Planck-scale constant. It is an exact complete-ray averaged convergence calculation, equivalently 8πG times the averaged effective stress defined geometrically in their Eq.56, not application of the ordinary Einstein field equations as the microscopic dynamics. Neither the particular complete ray nor the boundedness of its tidal contraction resolves the independent linear H¹ obstruction at the other outgoing white-hole Cauchy horizon branch.

## Proof status and scope

BMOAsymptoticPhysicalMass.lean checks the rational algebra of the exact mass/lensing leading factors, circle-turning identity and radial derivative numerator. The ADM/Komar formulas, exact geodesics, uniform bending expansion, and complete ANEC integral are analytical proofs. Results apply to the stated leading smooth continuum approximation with negligible state fluctuations on the actual original improved-dynamics metric. They do not determine corrected asymptotic charges on arbitrary underlying quantum states or provide a nonlinear stability theorem.
