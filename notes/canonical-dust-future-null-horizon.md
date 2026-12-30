[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual future observer horizon: spatial curvature cancellation, matter area and electric tidal anisotropy

The same nonlinear compact positive-Λ Einstein–Gaussian histories already reached by the original HLL Gaussian graph have an intrinsic, propagating optical comparison beyond local tidal meters. Construct the future past-null front of a fixed material observer and its intersection with a sufficiently late ordinary proper-time slice. Its PHYSICAL radius is sensitive to the independent electric Weyl data, while the entire leading spatial-curvature contribution to its area cancels. The asymptotic area instead measures the original conserved matter density. These statements refer to the genuine future null flow of the reached GR solution, not a Euclidean sphere assigned by a guessed de Sitter geometry.

## Precisely define the front and local geometry

Use b=e^(−ht), h=√(Λ/3)>0 and the previously derived future regularity with all finite derivative asymptotics (the particular finite order here suffices). The conformally rescaled four-dimensional metric is

    dŝ² = −db²/h² + γ(b,x)_ij dx^i dx^j,
    γ(b,x)=γ∞(x)+b²G₂(x)+b³G₃(x)+O(b⁴),
    G₂=γ∞ (Ric(γ∞)−R(γ∞)I/4)/h²,
    G₃=−2γ∞ S₃/(3h),        tr S₃=gρ∞/(2h).

Here mixed curvature tensors use γ∞, ρ∞=m∞/√detγ∞, and g=8πG. The metrics and needed spatial derivatives have uniform remainders. The future boundary b=0 is spacelike. For an observer at fixed material point x₀, its physical worldline reaches the one endpoint (0,x₀) there. The observer's late event horizon front at b=b₀ is the intersection of the past null cone from that endpoint with the ordinary emitting slice. Work within the local normal chart of γ∞ at x₀, choosing b₀ sufficiently small compared with the torus injectivity radius. Null characteristics are outward from that endpoint in the increasing-b past-time direction. They are regular in the conformal metric and parametrize the entire smooth two-sphere front at b₀; ordinary uniqueness near the vertex follows from the exact nondegenerate leading map x=(b/h)n+O(b³) and its angular derivatives. No distant wrapping ray enters this local region, since the uniformly regular bounded coordinate speed over b₀ is O(b₀).

Let n be a unit γ∞ direction at x₀ and write γ∞ normal coordinates in the orthonormal basis there. Define B(n)=G₂(x₀)(n,n), C(n)=G₃(x₀)(n,n), D(n)=(∇_n^∞ G₂)(x₀)(n,n). D is odd under n→−n. Use the conformal null Hamiltonian H_b(x,p)=sqrt(γ(b)^{ij}p_i p_j)/h, with x(0)=x₀,p(0)=n. Thus

    x'^i=(1/h) γ^{ij}p_j/|p|_γ,
    p_i'=−(1/(2h)) (∂_i γ^{jk})p_j p_k/|p|_γ.

For the static γ∞ metric, the exact solution is the radial normal geodesic x=(b/h)n, p=n. Gauss' radial lemma implies γ∞^{ij}((b/h)n)n_j=n^i and the gradient at that ray, holding n fixed, of γ∞^{jk}n_jn_k vanishes. The true perturbation to the Hamilton vector field and its derivatives is O(b²), giving δx,δp=O(b³) by integration and local Grönwall, uniformly in direction and with angular derivatives. In the radial projection of x' the normalization cancels the first-order perturbation of p; dependence of the static inverse metric on δx is O(b)δx=O(b⁴). The actual coalescing perturbation coefficients are evaluated on the reference ray, with an O(b²) spatial Taylor remainder for G₂ and O(b) for G₃. Consequently

    n·x' = 1/h − b² B/(2h) − b³ C/(2h) − b³ D/(2h²) + O(b⁴).

Since the transverse displacement is O(b³), its addition to the radial length |x| begins at relative order b⁴. The material γ∞ normal radius of the physical null front is therefore

    r(n) = b₀/h − b₀³ B/(6h) − b₀⁴ C/(8h)
                       − b₀⁴ D/(8h²) + O(b₀⁵).

These coefficients and remainders hold in C^1 of the angular sphere (indeed more derivatives from the regular field). The nonradial part changes the angular labeling by O(b₀²), but does not affect the radial terms through order b₀⁴. A smooth choice of angular labels on the actual front differs by that order and can equally be used for the following invariant area.

## Actual proper emitting radii and electric Weyl contrast

The relevant length is distance along the emitting spatial slice with metric q(b₀)=b₀^-2 γ(b₀). It is not r or r/b₀ evaluated using a static metric. For fixed endpoint x(b₀,n) in the small convex normal chart, the first variation of distance in the spatial perturbation from γ∞ equals one half the integral of the metric perturbation along the unperturbed unit-speed radial geodesic. The perturbed geodesic contributes only at second order in the O(b₀²) metric deformation; regular short-geodesic estimates give remainder O(b₀⁵) in normalized γ distance. The small change of direction relative to n likewise produces only O(b₀⁵). Taylor-expanding the integral gives

    dist_γ(b₀)(x₀,x(b₀,n))
        = r(n) + (b₀²/2)[B r(n)+(D/2)r(n)²]
                + (b₀³/2) C r(n) + O(b₀⁵).

Dividing by b₀ yields the physical horizon radius

    ℓ(n) = 1/h + b₀² B/(3h)
                 + b₀³ [3C/(8h)+D/(8h²)] + O(b₀⁴).              (1)

The leading spatial curvature matters for direction-wise lengths, but the even radius ℓ_even(n)=[ℓ(n)+ℓ(−n)]/2 removes the gradient term at cubic order. With the measured B subtracted, comparing any two orthonormal unit directions n,m gives

    lim b₀^-3 [ℓ_even(n)−ℓ_even(m)−b₀²(B(n)−B(m))/(3h)]
          = 3(C(n)−C(m))/(8h)
          = −[E∞(n,n)−E∞(m,m)]/(4h³),

where E∞=h[S₃−(tr S₃)I/3] is the independently derived, actual normalized four-dimensional electric Weyl tensor. This is a physical finite-light-propagation distance response, not a coordinate radius or direct tidal readout under another name. Even opposite pairs and a finite spanning set of axes and bisectors determine the symmetric tracefree electric datum; the difference cancels the matter trace.

For a real nonlinear pure-electric example use the previously established positive boundary family with U=0, V(x) any small nonzero even cosine tensor profile, mass density m∞=M uniform, J=0 and γ∞=s²I. It has B=D=0 everywhere. The exact tracefree constrained Π mixed has transverse difference 2V, hence S₃^y_y−S₃^z_z=4g V/s³. At any point with V(x₀)≠0 the radius difference has nonzero limit

    lim b₀^-3 [ℓ_even(y)−ℓ_even(z)]=−g V(x₀)/(h² s³).

The initial physical volume has previously been calibrated by s and the total physical mass is fixed. This is an anisotropic true late optical response even though the boundary metric is flat and matter density and momentum are uniform. No inserted beam stress or external clock comparison is used.

## Complete horizon area coefficient, not an isotropic estimate

Calculate the actual induced area of the null front in the spatial metric q(b₀). For the base γ∞ normal sphere of radius R₀=b₀/h, the local area density is R₀² times

    1−(R₀²/6) Ric(γ∞)(n,n)
      −(R₀³/12) (∇_n Ric)(n,n)+O(b₀⁴)

relative to the unit sphere measure. This is the ordinary Jacobi-field volume-density expansion obtained by solving Y''+R(Y, n)n=0 with Y(0)=0,Y'(0)=I, through the R₀^4 term. Correcting the material radius by r−R₀ changes the leading area density by 2(r−R₀)/R₀, hence contributes −b₀² B/3−b₀³ C/4 and an odd derivative term at b₀³. Angular relabeling by a tangent shift O(b₀²) contributes an angular divergence to this order; its integral is exactly zero. Products of any two such order-b₀² relative corrections are O(b₀⁴), including the radius-gradient squared term and angular variation of the base curvature.

Independently, the direct metric perturbation on the emitting slice contributes one half its tangential trace at each sphere point, namely

    (b₀²/2)(tr G₂−B(n))+(b₀³/2)(tr G₃−C(n))
        + further odd gradient terms of order b₀³ + O(b₀⁴).

All traces here are with γ∞ at x₀. The base γ∞ expansion and spatial Taylor terms are compatible at this order because normal-coordinate metric derivatives vanish at that point. After angular integration, all the odd cubic terms vanish; the elementary exact spherical mean of T(n,n) is tr T/3. Thus the full coefficient of b₀² in A/(4π/h²) is

    −tr G₂/9 + (tr G₂−tr G₂/3)/2 −R/(18h²)
      = (2/9) tr G₂−R/(18h²) = 0,

since the actual Einstein-derived Schouten expression gives tr G₂=R/(4h²). This cancellation holds even for intrinsically curved boundary metrics with nonzero Cotton magnetic Weyl sector. The full cubic coefficient is

    −tr G₃/12 + (tr G₃−tr G₃/3)/2 = tr G₃/4
       = −gρ∞/(12h²).

Therefore the converging physical late observer horizon area obeys

    A_hor(b₀)/(4π/h²) = 1 − b₀³ gρ∞(x₀)/(12h²) + O(b₀⁴).       (2)

For positive matter it is strictly below the limiting de Sitter area at sufficiently late finite age. The density here is the material normal density coefficient of the ACTUAL gravitational solution; the physical density decays as b₀³ρ∞+O(b₀⁵). The shear changes the directional distances at the same cubic order but contributes only its trace to the angular-averaged area. Equation (2) does not substitute for the black-hole or cosmological horizon entropy operator of LQG.

## True original graph and quantum-readout resolution for future light propagation

On the actual exact-Gauss initial family, the original unfiltered Gaussian graph has already been compared through T_f=c log(1/μ), with normalized metric and spare spatial derivative error uniformly o(b_f⁴), b_f=exp(−hT_f). It suffices for this optical flow to reconstruct γ and two spatial derivatives; the b-parametrized Hamiltonian above differentiates only in x. Choose an actual increasing emitting time T_e=α T_f with 0<α<1/4, hence b_f=o(b_e⁴) (and T_e itself diverges). Define a finite-epoch light front by integrating BACKWARDS in physical time from the real terminal (b_f,x₀) using the measured normalized geometry over b_f≤b≤b_e. The missing interval [0,b_f] shifts initial x,p by O(b_f), uniformly in angular derivative. Comparison of the true null Hamiltonian and the reconstructed one by the elementary uniform C^1 flow estimate shows endpoint/first angular derivative error O(b_f+e_μ b_e) where e_μ=o(b_f⁴), with reconstruction errors taken to have that required accuracy. The chart has uniformly nondegenerate normalized γ; all p remain in a uniformly regular annulus. The physical radius/relative area error, dividing out the O(b_e) leading spatial radius scale, is at most C(b_f/b_e+e_μ)=o(b_e³). This resolves not only the horizon limit but both cubic measurements (1) and (2) after the necessary lower-order subtraction.

For precise graph readout, use the already proved actual nonuniform metric reconstruction: interpolants of measured geometric flux Gram at fixed mesh and finitely sampled times, using spare analytic spatial estimates from the uniform graph comparison. The mesh and temporal sampling errors can be made o(b_e³) in the needed C² spatial accuracy, by choosing c sufficiently small and dense finite time samples; graph cells do not limit the local shrinking material sphere because μ/b_e→0 with abundant powers. If reconstructing with mollification, use a bandwidth with the same resolved error as justified by the earlier geometry protocol. The uniformly accurate intrinsic metric and second-order Schouten coefficients are supplied independently by the existing boundary readouts, or equivalently extrapolated through the late normalized data. At every finite mesh the actual selected history is regular. The established diagonal ħ_μ choice for a finite growing family of bounded calibrated metric readouts (separate copies or the earlier single soft-meter record construction) can make their joint probability of larger error vanish, to the same resolution. All quantities in (1) and (2) are then determined by the ordinary optical postprocessing of the actually measured graph history over REAL finite times, converging to the exact GR null front in the stated joint semiclassical limit. This is not an assertion that the unmodified graph includes a photon Hamiltonian or has an event-horizon operator equal to this classical construction at fixed ħ.

**Proof scope:** the stock Lean module verifies the exact opposing-direction coefficient, physical-radius conversion, complete curvature cancellation in area, matter and anisotropic electric coefficients. Smooth conformal null flow, optical geometric comparison, Riemann-normal Jacobi expansion and controlled actual original-graph reconstruction are the analytic proof above.
