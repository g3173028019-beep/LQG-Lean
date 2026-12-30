[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True radial characteristic spread and unbounded angular curvature of the original mass-averaged GOP metric

This advances gop-mass-metric-signature.md. Use exactly Gambini–Olmedo–Pullin [arXiv:2006.01513](https://arxiv.org/html/2006.01513), their actual physical mass eigenstates and Eq.40 expectation-value metric definition with the same admissible sharply mass-peaked single-spin-network cosine family. The previous theorem established that each original mass eigenmetric is Lorentzian while its componentwise expectation metric has a positive-definite region at a fixed inner radial fraction. We now determine the actual mass-spectral radial null-direction observables, explain the determinant sign by a quantitative spread/characteristic-separation criterion, and prove a curvature blow-up of the component-averaged metric on its remaining Lorentzian side, already at actual nearest graph vertices. This is not a test-field QFT propagation claim nor a curvature theorem for each original mass eigenmetric. It is a precise physical failure of using the source's particular average as a continuum effective Lorentzian metric including mass fluctuations.

## 1. Exact local radial characteristic observables on the original mass Hilbert space

Use the notation from the previous proof: R=areal radius, W_R=R²/Δ_* with Δ_*=Δ/(4π), u=2GM/R, C_R=(E^x)'/(2R)>0 fixed by the graph, A_u=1+u, Q=1−u²/[W_R(1+u)]>0, B=u√Q. The actual Eq.40 eigenmetrics have radial g_tt=(B²−1)/A, g_tx=−CB, g_xx=C²A, determinant −C² for every admissible mass M. For radial null coordinate slope v=dx/dt in this actual parametrized observable gauge, multiply the eigenmetric null quadratic by A. Its exact roots are
    v_±(M,R)=(B±1)/(C_R A).
Indeed the polynomial in C_R A v is z²−2Bz+B²−1. The roots define bounded, or locally bounded on the chosen compact physical mass support, self-adjoint multiplication observables in the exact mass spectral representation. The same M enters both branches, so their joint probability law is supported on v_+>v_-:
    C_R(v_+−v_-)=2/A>0
for every M. Thus each original quantum mass eigenmetric continues to have two distinct real radial characteristics. No propagation speed of quantum matter is inferred merely from these coordinate null directions.

Take the previous exact single-graph mass family R₀=ℓ_Pl n, W=R₀²/Δ_*→∞, u₀=W−d with fixed compact cosine distribution d of nonzero variance σ_d². At R/R₀=y>1 fixed write Q_0=1−y^-3>0. On the actual fixed graph the original null directions obey uniformly on that mass support
    W[C_R v_±−√Q_0]
      = d/(2y³√Q_0)+1/(2y²√Q_0)−y√Q_0 ± y+O(W^-1).
This follows from the exact B/A expansion in the preceding note and W/A=y+O(W^-1). The limiting probability laws of the two scaled actual radial characteristic observables are therefore two finite affine translates of the original d distribution, not the complex conjugate roots of an averaged non-Lorentzian matrix. At nearby actual vertices with y_n→y, use the same formula uniformly for y_n and center by its own √Q_0(y_n).

The scaled center has variance σ_d²/(4 y⁶ Q_0), while its scaled half-separation tends to y. Their squared ratio is exactly
    [rms center fluctuation / mean half-separation]^2 → σ_d²/[4 y⁸(1−y^-3)].
From the earlier exact determinant identity, the normalized averaged determinant tends to this same ratio minus one. Thus the loss of Lorentzian signature of the component average occurs precisely where the *true mass-induced fluctuations in the null-cone center are larger than the mean separation scale of its two real eigenmetric branches*. The branch observables themselves remain real with strictly ordered joint outcomes. Their separate statistical distributions may overlap; this is a spread of coordinate characteristics in a quantum geometry, not a reversal of causal order within an eigenmetric. It also clarifies why metric components with relatively small mass corrections can give a qualitatively false averaged causal cone.

## 2. Actual averaged metric degeneracy at a fixed radial fraction

Write D_W(y)=det g_av/C_R² from the exact expectation prescription. For the same mass family the preceding analytic calculation gives, on every compact subinterval of y>1,
    D_W(y)=D_∞(y)+O(W^-1), D_∞(y)=−1+σ_d²/[4(y⁸−y⁵)].
In fact this expansion is uniform with derivatives of any fixed finite y order on such compact intervals. To see explicitly why the delicate determinant cancellation causes no loss of derivative control, express D_W in its exact tilted variance form. The variable F_W=B/A has the smooth expansion √Q_0+W^-1[c_0(y)+c_1(y)d]+O(W^-2), with all finite y derivatives bounded uniformly on the compact y interval and bounded d support, since denominators and Q_0 stay away from zero. Subtracting its mean before computing the variance extracts W^-2 exactly, and ε(A)=W/y+O(1), with smooth uniform expansions; tilting the fixed d measure changes its smooth expectations by O(W^-1). This proves the differentiated expansion directly.

The unique root y_*>1 satisfies y_*⁸−y_*⁵=σ_d²/4, with D_∞'(y_*)<0 because the polynomial factor is strictly increasing. Hence for all sufficiently large W there is a unique simple root y_W in a fixed small interval around y_*, with y_W=y_*+O(W^-1), D_W'(y_W) bounded away from zero negatively, and D_W<0 just above that root. Existence follows by opposite signs at the interval endpoints and derivative convergence; the location estimate follows by the mean value theorem. This is the actual smooth mass-averaged interpolation of Eq.40 as in the source's own continuum treatment; the original graph need not contain the precise root. Every component g_tt,g_tx,g_xx is smooth there, and g_tt>0 for large W because
    g_tt^av/W → Q_0(y)/y>0
uniformly on that interval. Hence the zero determinant is not the usual g_tt=0 horizon. It is a rank loss of the radial metric with positive g_tt and g_xx, so no ordinary c-number coordinate transformation on this continuum metric can restore a nondegenerate Lorentzian structure at the root.

## 3. Coordinate-invariant curvature divergence even approaching from Lorentzian region

Use the source's continuum effective geometry in the same allowed sense as its curvature invariants; the exact areal radius R=x+R₀ is affine in its radial coordinate and its first discrete difference is also exactly one with the chosen original fixed δx. For any smooth nondegenerate spherically symmetric metric with sphere radius R, the angular sectional curvature of the plane tangent to the symmetry spheres is
    K_Ω=(1−g^{ab}∂_a R∂_b R)/R².
This standard warped-product identity is local, and may also be derived from the sphere Christoffel terms. It depends only on the inverse radial block and the areal radius first derivative, not on a second radial difference of the metric. In our averaged metric ∂_x R=1 and ∂_t R=0, hence exactly, with D_W the normalized determinant,
    g^{xx}=g_tt^av/(C_R² D_W),
    K_Ω=1/R²− g_tt^av/[R² C_R² D_W].
On the Lorentzian side y>y_W near the simple root, D_W<0 while g_tt^av>0 and C_R>0. Therefore this angular curvature is positive and diverges as D_W→0^- for each sufficiently large mass family member in the smooth continuation. This is an invariantly defined angular plane, not an arbitrary coordinate component of Riemann.

There is also an unbounded-large-mass lower bound **at actual discrete graph radii**, not only at a zero of a continuum expression between vertices. Let R_W=R₀y_W and take the first original vertex R_j strictly greater than R_W; if a vertex coincides with R_W choose the next one. Then 0<R_j−R_W≤δx=ℓ_Pl and y_j−y_W≤δx/R₀. It lies on the Lorentzian side of the actual averaged block for sufficiently large W. By the uniform differentiated determinant bounds,
    0<−D_W(y_j)≤C δx/R₀,
with C independent of large W. Meanwhile C_R²→1 there, and
    g_tt^av/R_j² → Q_0(y_*)/(Δ_* y_*³)>0
since R_j²=Δ_* W y_j² and y_j→y_*>1. Thus for all sufficiently large W the actual angular curvature readout of the averaged metric at that genuine graph radius satisfies
    K_Ω(R_j) ≥ c R₀/(Δ_* δx),
where c>0 depends on the fixed nonzero mass distribution and y_* but not on W. As R₀∝M₀^(1/3) and Δ_*,δx remain fixed, this exceeds every fixed Planck-order curvature bound for large enough mass. This lower bound exploits a first-radius-derivative invariant only; no uncontrolled second-derivative difference fit near the degeneracy was needed.

For the ordinary continuum Kretschmann scalar of the averaged metric the same statement is even stronger. On the Lorentzian side g_tt is positive in the chosen neighborhood, so a local ordinary stationary time change diagonalizes the actual averaged t,x block (not the mass-dependent change of each eigenmetric). The diagonal radial coefficients depend only on R. The base is two-dimensional with one independent Riemann component, the warped-product mixed angular Riemann is governed by the base Hessian of R, and its t,R mixed Hessian component is zero in such a static diagonal base, since Γ^R_(tR)=0. In an orthonormal frame with one timelike radial direction, the only potentially nonzero Riemann components up to symmetries are of the forms R_(0101), R_(0i0i), R_(1i1i), R_(2323); each sign from raising one timelike index occurs twice and hence each squared contribution is positive. The Kretschmann scalar is thus ≥4 K_Ω². In particular at the above actual graph radius, the continuum curvature invariant computed from this averaged effective metric obeys
    Kretschmann ≥ 4c² R₀²/(Δ_*² δx²),
unbounded as M₀^(2/3) in the sequence. This is not asserted as a definition or numerical evaluation of a true microscopic Riemann operator on a discrete quantum graph. It is the curvature of the specifically defined continuum effective metric (and the angular invariant at its exact sampling radii), precisely the type of readout used in the source. The paper's Eq.43 bounded zeroth-order curvature when mass fluctuations are dropped is not refuted by this statement; the point is that controlled relative mass dispersion does not suffice for a uniform bound of the actual componentwise averaged geometry.

## 4. What remains physically intact

Every original mass-eigenvalue metric has determinant −C_R² exactly. Its own angular invariant is governed by that regular inverse and no new individual signature root is introduced by this state family. The actual mass-spectral null-direction observables remain real and well-defined across all selected masses. The pathology above is entirely caused by replacing their matrix-valued geometric data by a componentwise expectation and then trying to read causal roots and nonlinear curvature from that single matrix. A different prescription, for example the lapse-reconstructed Lorentzian completion proved in gop-mass-metric-signature.md, avoids this particular determinant root; it would require a separate derivation from quantum matter propagation or other physical criteria rather than automatically equating it to the original average. This result does not prove a loss of unitarity, a divergence of a true underlying quantum curvature operator, or a breakdown of all GOP black-hole semiclassical descriptions.

## Status

Companion GOPMassMetricCurvatureAndNull checks exact finite null-root, inverse-minor and radial polynomial identities. The actual mass spectral observable laws, differentiated determinant limit and invariant curvature result above are analytical. No full Lean proof of the continuum geometric analysis and no numerical fit.
