[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual four-clock double comparison in a finite physical gravity box
Regge-Newton sector, not the unregulated Han physical functional integral.
On the same 24-simplex Lorentzian grid as the fully reconstructed 15-link
Hessian (continuum-regge-oblique-polarizations.md), put an ordinary static
mass in one of two places. Read the *metric proper time* at two other places.
In a box of fixed physical size, the log double-ratio has a unique,
strictly nonzero mass susceptibility at every refinement and in its limit.
No freely chosen scalar field, infrared normalization, or posterior is used.

## Full stationary source, not merely sampling a continuum response
Spatial spacing a, temporal spacing c a. The true temporal edge has square
a²(−c²+e_t). At time frequency zero the exact full metric variable of the
previous 15-row reduction gives h₀₀=e_t/c² in the orthonormal frame.
Stationary point mass action −Ma sqrt(c²−e_t) has linear source
M Delta t h₀₀/2. The normalization of the gravitational quadratic action,
independently fixed by the two actual transverse rod modes, is
Delta t a F/(64 pi G). Set h₀₀=H, hᵢⱼ=H δᵢⱼ, h₀ᵢ=0. For a completely
unrestricted trial variation v and k²=sum 4 sin²(q_i/2), the bilinear
F(H,v) reduces to −2 k² H v₀₀; there is no residual shift/spatial source.
Specifically h:v=H(v₀₀+tr_s v), tr h=2H, div h·div v=H pᵢpⱼvᵢⱼ.
This verifies the ten equations, not a substitution into an isotropic
action before variation. The four triple links have their unique original
stationary values, and the flat longest-body null is not sourced. Thus
Phi=−H/2 satisfies Delta_a Phi=4 pi G M δ_lattice/a³. The proper length
of the same measured timelike link gives dτ/dt=1+Phi to first order. The
static h₀₀ is unchanged by stationary vertex translations. In harmonic gauge
the trace-reversed h has only its 00 component. The following is linear
response to a prescribed conserved worldline, not a self-gravitating
nonlinear point particle at rest. Static homogeneous free TT backgrounds
are not added.

## Fixed physical box and exact finite-grid susceptibility
Take x in [0,5R], flat time-independent induced metric at both end walls;
transverse y,z periodic with both periods W. There is nonzero boundary
flux, so no incompatible net mass on a compact wall-free torus is
assumed. A=(R,0,0), B=(4R,0,0) are the two alternative positive-mass
positions. C=(2R,0,0), D=(3R,0,0) are clocks, whose rates are read in
each experiment over the same marked coordinate-duration. The clock
normalization between experiments need not be compared. Fine grids
a=R/n=W/K are assumed commensurate. Solve the interior Dirichlet
problem, or odd-reflect the scalar potential to a doubled periodic x
grid then restrict the full metric solution. Links entirely tangent to
a wall vanish as metric perturbations there: the inverse two-link and
three-link relations only shift along their own axes. On the wall,
only the induced metric is fixed; inward pointing links remain varied.
The free body link can be set to zero. The scalar static Dirichlet
Laplacian is positive for −Delta, so its lapse response is unique,
even leaving irrelevant spatial or pure gauge null data free.

Write m=(m_y,m_z) mod K, t=2 asinh sqrt(sum sin²(pi m_i/K)).
For N=5n, transverse diagonal+2cosh(t), radial off-diagonal -1, the
Dirichlet inverse is sinh(t j_<) sinh(t(N−j_>))/(sinh(t) sinh(Nt));
at t=0 use j_<(N−j_>)/N. The unit discrete Wronskian supplies the
delta jump. The reflection A↔B interchanges C,D. Define
 chi_a=−d/dM log[(τ_C(A)/τ_D(A))/(τ_C(B)/τ_D(B))] at M=0.
Then EXACTLY at the linearized original stationary point
 chi_a=8 pi G/(a K²) sum_m F(nt)/sinh(t),
 F(x)=sinh x sinh(x/2)/sinh(5x/2)
     = e^(−x)(1−e^(−2x))(1−e^(−x))/(2(1−e^(−5x))).
The t=0 term of the sum is n/5. Each other term is strictly positive.
Hence chi_a >= 8 pi G R/(5W²), independently of the refinement, not
just that two possible numbers differ on one mesh. At M=0 the actual
double ratio is of course one; it is its downward slope which is
nontrivial and independently calibrated.

## Continuum check
With p_m=2 pi |m|/W, the fixed physical limit is
 chi=8 pi G/W² sum_{m in Z²} F(p_m R)/p_m, zero term R/5.
This is separately obtained by solving the continuum Dirichlet Einstein
source equation for each transverse Fourier momentum. For centered
representatives |m_i|<=K/2, t>=4|m|/(sqrt(3)K) by the real sine lower
chord and asinh derivative. As F(x)<exp(−x)/2 for x>0, the summands
a F(nt)/sinh t are bounded by a summable exponential divided by |m|.
Taylor inequalities give |t/a−p|<=C a² p³ and
|a/sinh(t)−1/p|<=C a² p (sinh t uniformly bounded on this mesh).
F and its derivative have exponential decay away from zero, hence
on this fixed box the absolute error in chi is O(a²), including
the exponentially small wave-number tail outside the Nyquist window.

For R=G=1,W=2 the interval computations enclose, at n=4,8,16,
1.50338282747819..., 1.47066769605931..., 1.46406016959525....
The independent continuum interval is
[1.46195797350255060623, 1.46195797350255062157]. All finite modes are
included with their real multiplicities (the Nyquist has one sign in
each coordinate). The infinite tail after max(|m_i|)=12 is bounded by
8 exp(−13 pi)/(1−exp(−pi)), using 8j sites on max-shell j. These are
outward mpmath intervals, not Lean analysis. The core Lean leaf checks
the unrestricted static first variation, transfer Wronskian and jump
relations, reflected-mode factorization and zero-frequency source.
The classical weak-source lapse response does not by itself identify
a full spin-foam amplitude or prove its all-spin measure converges.
