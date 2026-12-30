[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same classical branch and two physical Jordan bounces, but inequivalent global causal completeness in original Brans–Dicke LQC quantizations

Source: Artymowski, Ma and Zhang, [arXiv:1309.3045v1 (12 Sep 2013)](https://arxiv.org/html/1309.3045v1), Phys.Rev.D88.104010. Their explicit effective equations separately polymerize Jordan and Einstein canonical variables, while interpreting both results in the same physical Jordan metric. We adopt precisely that comparison, vacuum flat FRW, vanishing scalar potential, positive BD scalar φ, increasing φ, and β=2ω+3>3, selecting the branch with the same expanding late low-density classical Hubble–scalar relation. Both quantizations have a smooth positive scale-factor minimum on this branch. We prove the stronger global statement: despite those two actual bounces, the Jordan-polymerized model has a finite-proper-time curvature singularity at the remote φ→0 end for 3<β<25/3, whereas the Einstein-polymerized model's *physical Jordan metric* is complete for all β>3. No frame is changed between physical observables. This is a global effective-solution result, not a claim that every branch or physical matter model has this pathology or that the source's local bounce computation is wrong.

## 1. Direct Jordan Hamiltonian, including sign and bounce crossing

Use the source's Planck units, Eq.(17). Positive triad p=a², physical Jordan cell volume v=a³ (fixed fiducial factor absorbed), b=c√Δ/√p, A=γ√Δ>0, β=2ω+3, r=√(β/3)>1. The vacuum Hamiltonian constraint is exactly
    C=φ π²/(β v)+6π sin b/(β A)−6ω v sin² b/(β A² φ),
with {b,v}=A/2 and {φ,π}=1, derived from the source's {c,p}=γ/3 and volume relation. Let f=φ_dot>0. From the actual Hamilton equation and constraint (Eqs.18–20),
    f=(2φπ/v+6 sin b/A)/β,
    sin² b=A² β f²/12,
    H=[sin b/A−f/2]cos b/φ .
Select sin b>0, b∈(0,π); then sin b/A=r f/2, and
    H=(r−1) f cos b/(2φ).
It is essential not to replace cos b by a principal square root throughout the contracting phase; the actual Hamiltonian fixes its sign and crossing. The source Eq.(24) gives in this vacuum f_dot+3H f=0, so v f is a positive constant.

For an independent check directly at the turning point, the actual constraint gives on shell
    ∂_v C = −(π/v) f,
because the eliminated term −6ω sin² b/(β A² φ) equals minus the other two terms of C/v. Hence b_dot=(A/2)∂_v C=−A (π/v) f/2. Substituting π/v=[β f−6 sin b/A]/(2φ)=3r(r−1)f/(2φ), this is
    b_dot=−[3(r−1)/2] (f/φ)sin b
everywhere, including cos b=0. Put ν=3(r−1)/2>0. Then the exact scalar-clock equation integrates:
    db/dlog φ=−ν sin b,
    tan(b/2)=(φ/φ_B)^(-ν),
    cos b=tanh(ν log(φ/φ_B)), sin b=sech(ν log(φ/φ_B)).
Writing F_B=2√(ρ_c/β), with ρ_c=3/A², and a_B>0, the true physical Jordan solution is
    f(φ)=F_B sech(ν log(φ/φ_B)),
    a(φ)=a_B cosh^(1/3)(ν log(φ/φ_B)), φ∈(0,∞),
    dt/dφ=F_B^(-1) cosh(ν log(φ/φ_B)).
These formulas satisfy all actual Hamilton equations, not just the squared Friedmann constraint: b, v and φ equations have been checked, and the π equation follows from differentiating C=0 since ∂_π C=f>0 and these other three Hamilton equations already hold. At φ_B the actual b crosses π/2, f is maximal and a minimal; b_dot<0, so the contracting/expanding signs are genuinely connected. At φ→∞, cos b→1, and the low-density expanding relation is H∼(r−1)f/(2φ), the classical relation used to compare the other quantization.

## 2. Global Jordan proper and affine time, exact thresholds

Toward late φ→∞, f∼const φ^-ν, a∼const φ^(ν/3), so t→+∞ and all causal geodesics have infinite future affine/proper time. At the other end φ→0⁺,
    f∼C_f φ^ν, a∼C_a φ^(-ν/3), C_f,C_a>0,
    H∼−(ν/3) C_f φ^(ν−1),
    H_dot∼[ν(1−ν)/3] C_f² φ^(2ν−2) when ν≠1.
The differentiated asymptotics follow directly from the exact cosh/sech formulas (relative corrections O(φ^(2ν))). The physical comoving proper-time integral is ∫₀ φ^-ν dφ times a bounded positive factor. Thus it is finite exactly when ν<1. For ν<1 the actual Jordan scale factor diverges at that finite past proper time, and its physical spatial Riemann component in a comoving orthonormal frame, R_{ijij}=H², is unbounded. Invariant Kretschmann 12[(H_dot+H²)²+H⁴] therefore diverges; this is a genuine finite-time large-volume curvature singularity, not a zero-volume big bang or a coordinate artifact. At that end the effective Jordan density ρ_e=β f²/4 nevertheless tends to zero. Thus its bound alone does not give bounded physical curvature in the scalar-tensor model because the positive φ itself approaches zero.

For any nonzero torus or ℝ³ comoving momentum magnitude P, physical null affine parameter has dλ/dt=a/P. For a timelike geodesic with conserved spatial momentum P, dτ/dt=(1+P²/a²)^(-1/2). Since a→∞ at the past end, all timelike momenta have precisely the same completeness threshold as comoving proper time. The null affine integral behaves as ∫₀ φ^(-4ν/3)dφ and is finite exactly when ν<3/4; at equality it diverges logarithmically. Hence the full metric's causal classification on this branch is:

* 3<β<27/4 (0<ν<3/4): timelike and null past incomplete, with invariant curvature divergence.
* 27/4≤β<25/3 (3/4≤ν<1): timelike past incomplete with invariant curvature divergence, but every null ray has infinite past affine length.
* β≥25/3 (ν≥1): both ends timelike and null complete. At ν=1 the past proper time diverges logarithmically, H tends to a finite nonzero constant and H_dot→0. At ν>1 both H and H_dot tend to zero at that end. Finite interior time is smooth and the other end is regular, so these complete cases have bounded scalar curvature invariants.

The rational thresholds follow from ν=3(r−1)/2, r=√(β/3): ν=1⇔r=5/3⇔β=25/3 and ν=3/4⇔r=3/2⇔β=27/4. This includes genuine nonempty open ranges where both models have bounces yet the metric comparability fails globally.

If ν<3/4, an incomplete null ray has affine distance from the endpoint
    λ−λ_*∼ C_a/[P C_f(1−4ν/3)] φ^(1−4ν/3).
The parallelly measured null Ricci contraction is R_{ab}k^a k^b=−2H_dot P²/a² for flat FRW. Thus it has the explicit normalized amplification limit
    (λ−λ_*)² R_{ab}k^a k^b → −2ν(1−ν)/(3(1−4ν/3)²) <0.
This uses a genuine affinely normalized physical null ray and again is not an inference from a holonomy density bound. We are not assuming a conventional Einstein Friedmann equation for the actual scalar-tensor metric; the curvature formula is purely geometric.

## 3. Einstein-frame quantization, evaluated on the same physical Jordan metric

The source Eqs.(36)–(43) use g_E=φ g_J, dt_E=√φ dt_J, a_E=√φ a_J, and canonical Einstein scalar Φ=√(β/2) log φ. In the selected vacuum solution, their exact Eq.(46) gives
    a_E=a_EB(1+x²)^(1/6),
    x=√(3ρ_c) t_E=sinh y,
    Φ′=√(2ρ_c)/cosh y
with positive scalar momentum. Combining the two scalar normalizations gives the exact integrated physical φ=φ_0 exp(2p y), where p=1/√(3β)=1/(3r). Therefore the physical Jordan quantities are precisely
    a_J(y)=a_EB φ_0^(-1/2) cosh^(1/3)y e^(-p y),
    dt_J/dy=(3ρ_c φ_0)^(-1/2) cosh y e^(-p y),
    H_J=(√(3ρ_c φ_0)) e^(p y) sech y [tanh y/3−p].
As r>1, p<1/3. Consequently the Hubble factor changes sign once, tanh y_B=3p=1/r, establishing a genuine finite positive physical Jordan bounce, distinct from the Einstein frame's y=0 bounce as already known. Both ±∞ ends have a_J→∞ because p<1/3, and dt_J/dy grows exponentially in absolute value at both ends because p<1. Thus physical Jordan comoving time and null affine time ∫a_J dt_J diverge in both directions. Timelike geodesics with arbitrary finite comoving momenta are complete for the same reason (a_J tends to infinity); H_J and its physical Jordan derivative tend to zero at each end by the exact expression, and the compact intermediate interval is smooth.

The expanding late low-density Hubble–scalar relation is the same classical branch as in §1, not a comparison with a different direction of the scalar: φ increases, and
    H_J/(φ_dot/(2φ)) → r−1.
Indeed φ_dot/(2φ)=p/(dt_J/dy) and H_J/(φ_dot/(2φ))=tanh y/(3p)−1. The integration constants φ_B and φ_0, cell scale and proper-time origin can be independently adjusted; the completeness classification is invariant under them. Both calculations refer to the *same* physical Jordan metric convention, not to comparing Jordan observables with Einstein observables.

## 4. Physical significance and limits

For instance β=6 is inside the open range where both quantizations have a smooth physical Jordan bounce and the same expanding low-density classical relation, but only the Einstein-polymerized trajectory is causally complete. The Jordan-polymerized trajectory ends at finite past proper time with a→∞ and invariant curvature diverging; at still larger β≥25/3 the Jordan-polymerized metric becomes complete as well. This is an additional scope distinction in the original holonomy-only effective theory. It is not a proposed microscopic selection of quantization frame, nor does it show failure for realistic late-universe β or all scalar potential/matter choices. In the singular branch the effective description may fail before φ→0 even though its specific effective density tends to zero. The source's local bounce and its β of order ten illustrations are not contradicted by these global criteria. The exact scalar-clock solution and causal/curvature integrals are analytic proofs; finite Lean BrDickeFrameCompleteness checks the algebraic thresholds and Hamiltonian coefficient structure.
