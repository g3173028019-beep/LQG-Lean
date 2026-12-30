[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual fixed-curvature complex saddle governs the complete coherent-width four-cell amplitude

For the standard normalized analytic four-angle packet of width sqrt(λ), d=1/2 and γ=4/3, let S(z,k) be the *original* complexified 201-variable EPRL action on the physically selected reciprocal branch, including the four genuine exterior spin Gaussians. For every sufficiently small fixed real metric mark k its unique critical point near the unmarked geometry now gives the actual complete-amplitude rate,
    lim_{λ→∞} −log |Z_λ(k)/Z_λ(0)| / λ = I(k)=−Re S(z_*(k),k) .
Here S has real part zero at the unmarked real saddle. In particular I(k)>0 for sufficiently small k≠0, and
    I(k)=W k²+O(k³),  0.16158475121944 ≤ W ≤ 0.16158475121945 .
This is a finite unconditioned spin foam, with the full central-spin sum, all intertwined shapes, and the original noncompact real integration cycle. The complex point is no longer merely a formal solution or an upper bound: its coefficient on that real cycle is nonzero. The radius of “sufficiently small” is not evaluated, and the nonlinear rate I(k) away from its quadratic coefficient is defined by the actual saddle equations, not a fit or a claim that it equals Wk² exactly.

## Isolate the physical branch with exponential, not polynomial, errors

Use the real spin endpoints, coherent normalization, full Haar tails, positive macroscopic overlaps and analytic Poisson charts established in packet 243. At k=0 every other reciprocal branch and every compact set separated from the unique selected real critical point has exp(−c λ) error in the full amplitude (up to fixed powers). This remains uniform for all sufficiently small k on fixed such sets. The discrete SU(2) lift copies on integer spin labels contribute the same character; using the quotient or retaining their common finite multiplicity does not introduce a cancellation. In one local real chart take a sequence of smooth estimating cutoffs equal to one on a small ball about the critical point and supported in a larger ball. Away from this plateau packet 243 uses analytic finite-order nonstationarity with a *fixed* gap. The sole remaining integral is
    integral χ_m(x) a_λ(x,k) exp[λS(x,k)] dx .
There is an overall polynomial scale common to the normalized spin/measure prefactors. On the chart a_λ is holomorphic, nonvanishing near the physical point, bounded on a fixed complex neighborhood after that scale is taken out, and uniformly bounded away from zero at the point for all large λ. Bounded rounding of the other external labels gives factors exp[Σ δ_j S_j(z,k)] with bounded real δ_j, which meet these same conditions. The external-state Hilbert norms vary only polynomially and so have zero rate in this comparison.

## An allowed explicit descent cycle through the complex point

Write the flat Hessian H=A+iB, with real symmetric A≤0 and H nonsingular as previously proved. Hence ker A∩ker B={0}. On the affine complex plane with tangent D=I+iε B,
    Re(D^T H D)=A−2ε B²−ε² B A B
                ≤ A−ε(2−ε||A||)B² .
This is strictly negative definite for small ε>0. In fact its least descent is bounded below by c_0 ε for fixed flat H and all small ε, from positivity of −A+B². Given the analytic stationary point z_*(k), use the actual affine contour z=z_*(k)+Dx. By continuity and a small fixed spatial radius r, Taylor's theorem gives
    Re[S(z_*(k)+Dx,k)−S(z_*(k),k)] ≤ −c_1 ε |x|²
on that ball, for k sufficiently small. First choose ε small, shrink r if the cubic remainder requires it, and finally choose k small compared with εr. The determinant of D is nonzero. This construction also covers purely oscillatory flat directions in ker A; an assumption that Re H is negative definite on the original real cycle would be false.

## Justifying deformation in the estimating collar

A nonanalytic compactly supported cutoff cannot simply be carried unchanged into a complex integral. The following finite-order construction is sufficient here and keeps the discarded error genuinely exponential. Rescale x=r y so the plateau, support and collar are fixed concentric boxes/balls in bounded y coordinates. Up to constants the effective parameter on the collar is Λ=λr². Choose χ_m with derivatives up to m bounded by (C m)^j as in packet 243, and form its Taylor extension to order m−1 in Im y,
    χ~_m(u+iv)=Σ_{|α|<m} (iv)^α ∂^αχ_m(u)/α! .
On a strip |v|≤δ=O(ε) containing the homotopy z=x+s(z_*+iε Bx) in the scaled chart, it is bounded by exp(C m δ). Its antiholomorphic derivative is supported only in the real collar and bounded by poly(m)(C'δ)^(m−1): the lower Taylor orders cancel, and m^(m−1)/(m−1)! grows only exponentially. Where Re y lies in the plateau, χ~_m is exactly one. All integrands have compact support in the real projection, so no vertical boundary at infinity is involved.

On the homotopy the actual real part of S is at most C''r²δ: it is nonpositive on real coordinates and its gradient near the ball is O(r), while the complex displacement is O(rδ). Stokes' formula therefore bounds the homotopy error by a polynomial times
    (C'δ)^(m−1) exp(C''Λ δ).
Set m=floor(νΛ) with fixed small ν>0. The estimating cutoff is allowed to use this order since r is fixed. Choose ν sufficiently small that Cνδ is less than half the descent c_1 ε on the *outer collar*, adjusting for the fixed collar radius. Then choose ε small enough that ν log(1/(C'δ))>2 C''δ with δ bounded by a fixed multiple of ε. These choices are consistent: the descent coefficient after extracting ε is bounded below uniformly, and the upper constants in scaled coordinates are bounded as r shrinks. Take k_0 smaller if necessary to keep the complex translation within the chosen strip. Thus the Stokes error is O(exp(−c_2 λ)), for constants depending on the chosen fixed chart. On the final contour the potential exponential growth exp(C m δ) of the Taylor cutoff on its outer collar is itself dominated by the strict Gaussian descent there. The contour integral outside its inner plateau is consequently exponentially small relative to exp[λ Re S_*].

Inside the plateau ordinary absolutely decaying complex Gaussian stationary phase gives the nonzero leading local term proportional to
    exp[λ S_*] (2π/λ)^(201/2)
    a_λ(z_*,k) det D / sqrt(det[−D^T S_zz(z_*,k)D]).
Use the continuous Gaussian branch through k=0. Uniform analytic derivative bounds on a_λ give a vanishing relative error despite bounded spin roundoff. This local coefficient is bounded away from zero after its known polynomial normalization. The earlier absolute remote and homotopy errors cannot cancel it: I(k)=O(k²) by the genuine source Hessian and we now restrict k_0 further so I(k)<c_2/2 and below the fixed remote error exponent. Dividing by the nonzero flat asymptotic proves the stated fixed-k rate. The earlier 201-variable physical source contraction supplies W; no extrapolation of the growing-source real Gaussian was needed.

This solves the contour-contribution question on this bounded-combinatorics four-cell family with coherent-width analytic boundary data. It does not identify the corresponding unrestricted twelve-cell saddle, control arbitrary finite deficits, change the real theory, or establish an isotropic continuum theory. In particular the five-shape measured twelve-cell packets use nonanalytic shape apertures and a four-dimensional clean manifold, so this proof cannot simply be copied there.

EPRLFixedComplexRate.lean checks the scalar contour-tilt algebra, strict-descent inequality and the outward W interval. Holomorphic continuation, Stokes transfer and physical stationary phase above are analytic proofs, not end-to-end formal Lean theorems.
