[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original mLQC-I versus mLQC-II: branch-selective holonomy cancellation of pressure-pole curvature and spectator UV obstruction

Primary source: Saini and Singh, *Generic absence of strong singularities and geodesic completeness in modified loop quantum cosmologies*, arXiv:1812.08937, https://arxiv.org/pdf/1812.08937, Eqs.(2.19)–(2.23),(2.32)–(2.36),(4.1). The three prior packets established generic interior pressure-pole minimal-field UV divergence, standard LQC's half-density cancellation and its actual weak critical recollapse. Here apply the same physical criterion to the two **different original Lorentzian-regularization Hamiltonians**, rather than adjusting parameters of standard LQC. The principal result is a genuine asymmetry: on mLQC-I a single positive-density matter pole cannot cancel its curvature singularity in both geometric branches, whereas the symmetric mLQC-II has a unique shared cancellation density.

## 1. Criterion from original matter conservation on an interior branch

On any smooth interior effective branch H²=F(ρ)>0 of these homogeneous models, conservation ρ_dot=−3H(ρ+P) gives exactly

    H_dot=−(3/2) F'(ρ)(ρ+P).

For the actual source Eq.(4.1) pressure model choose a simple pole at some positive interior ρ_s with residue C>0 as earlier. A local approach on a fixed nonzero-H branch has |ρ−ρ_s|∼constant |t|^1/2. If F'(ρ_s)≠0, the actual minimal scalar potential has a nonzero inverse-square-root conformal-time cusp. The prior exact Volterra scattering proof gives |β_k|²∼positive const k^-3 on the specified C¹ continuation class (ordinary spectator UV number and energy both diverge). If F'(ρ_s)=0 is a simple stationary point of F, then H_dot is finite and its next variation is at most O(|t|^1/2). Explicitly its leading finite value is −3F''(ρ_s) C/2; the coefficient linear in density displacement is −(3/2)[F''D0+F'''C/2]. It may itself vanish at an additional matter tuning but cannot reinstate a divergent curvature. In this case C² matched metric continuation with the corresponding square-root or smoother potential allows the exact instantaneous-oscillator estimate of the prior packet: β=O(k^-5/2), hence finite ordinary ultraviolet number and energy. The matter itself is still inextendible at a positive-H simple pole as proved earlier; this is a comparison of geometric/test-field continuation classes, not a claim of a global same-matter bounce at an interior pressure pole.

This criterion determines exactly where either actual modified quantization permits the holonomy cancellation. A stationary H² with F>0 is not the density maximum where H vanishes.

## 2. mLQC-I: exact two phase-space cancellation locations

Let g=γ²>0, A=1+g, x=sin²(λb). Divide the original Hamiltonian constraint and v equation in (2.19)–(2.23) by v. With ρ_c=3/(8πG γ² λ²) the exact quantities become

    ρ/ρ_c = x(1−A x),
    H² = x(1−x)(1−2A x)²/(γ² λ²).

Positive densities require 0<x<1/A, with the bounce at x_B=1/(2A) and maximal density ρ_B=ρ_c/(4A). The two genuine physical branches are b− (x<x_B) and b+ (x>x_B). Different signs of H do not change the squared function. Direct differentiation away from x_B cancels the common factor 1−2A x:

    d(H²)/dρ = [1−(2+6A)x+8A x²] /(γ² λ² ρ_c).

This cancellation is exact in the original phase-space parametrization, so no ambiguous derivative of a square-root branch formula is needed. The stationary points are the roots

    x_-=[1+3A−√(9A²−2A+1)]/(8A),
    x_+=[1+3A+√(9A²−2A+1)]/(8A).

The discriminant is strictly positive (A>1). At x=0 the polynomial is 1>0, at x=x_B it is −2+1/A<0. Thus x_- lies strictly within the b− branch for every γ>0, and x_+>x_B. At x=1/A the polynomial is −5+6/A. Since the quadratic opens upward there is an interior x_+ in the b+ branch exactly when A<6/5, equivalently γ²<1/5. At equality the root is at zero matter density boundary and is excluded from the present strictly positive-density pressure-pole criterion. Above that threshold the b+ branch has no interior cancellation point. These are simple roots of F' because the roots are distinct and dρ/dx≠0 there.

For the physical γ=19/80 we are in the two-root case. The exact normalized cancellation densities are

    ρ_-/ρ_B = 4A x_-(1−A x_-),
    ρ_+/ρ_B = 4A x_+(1−A x_+),

approximately 0.5032281658 and 0.3768005879 respectively. They are NOT equal for any finite γ>0 for which both belong to the physically allowed branch. Indeed their difference factors exactly:

    (ρ_+−ρ_-)/ρ_c = (x_+−x_-)[1−A(x_++x_-)]
                   = −(3/4)(A−1)(x_+−x_-) <0.

This proves that a single fixed barotropic pole at positive density cannot cancel the curvature cusp in both branches. If tuned to the b− cancellation density, its local b+ approach at the same density (when considered) has the generic nonzero 1/√|η| potential and divergent ordinary test-field UV number/energy; in reverse the same conclusion holds. The C² matched continuation of the tuned branch can have finite UV transfer, while the other has an unavoidable divergence in the prior specified metric continuation class. This is a physical difference of the original asymmetric geometric branches. It is not asserted that any one global matter history necessarily encounters both poles, nor that ordinary test-field perturbations in the exact quantum geometry must obey this effective spectator equation.

For γ=0 the two cancellation densities would coincide algebraically, but that limit is excluded by the original quantization parameters and the displayed ρ_c formulas; the strict difference is the finite-Immirzi Lorentzian prescription effect.

## 3. mLQC-II: unique common cancellation density

Now use the other original Hamiltonian (2.32)–(2.36) of the source, y=sin²(λb/2). Its actual positive-density physical real branch has

    ρ=4ρ_c y(1+g y),
    H²=4 y(1−y)(1+2g y)²/(γ² λ²),   0<y<1,

with bounce at y=1 (density ρ_B^II=4ρ_c(1+g)). Unlike mLQC-I, density is strictly monotone in y. Again differentiating and cancelling the positive factor 1+2g y gives

    d(H²)/dρ=[1+(6g−2)y−8g y²]/(γ² λ² ρ_c).

The polynomial goes from 1 to −1−2g<0, opens downward, and has exactly one positive root (the product of roots is −1/(8g)<0). Thus this root lies strictly in (0,1), simple:

    y_*=[6g−2+√((6g−2)²+32g)]/(16g).

The cancellation density is unique and shared by both expanding and contracting sign choices, because y is uniquely determined by density. In normalized units ρ_*/ρ_B^II=y_*(1+g y_*)/(1+g). For γ=19/80, y_*=0.5265467198 and ρ_*/ρ_B^II≈0.5132357313. Hence, in contrast to mLQC-I, a single fixed matter pole can be placed at the exact shared cancellation density of the symmetric mLQC-II branch. Standard LQC's corresponding value was precisely 1/2 of its critical density.

The result is not a refutation of the source's general geodesic weak-singularity classification, which does not claim this sharper equality of geometric branches or finite excitation of an ordinary spectator. It provides an actual regularization-sensitive physical distinction using the two original effective Hamiltonians and exact derivative factors, rather than assuming that a bounded H or density fixes curvature/test-field behavior.

Lean boundary: ModifiedLQCPressurePoleCancellation.lean records exact original polynomial factors and phase-space density split and outer-root threshold identity. The branch interval arguments and application of previous exact oscillator estimates remain analytic. Numerical ratios are evaluations of the exact root formulas, not finite-grid evidence of the proof.
