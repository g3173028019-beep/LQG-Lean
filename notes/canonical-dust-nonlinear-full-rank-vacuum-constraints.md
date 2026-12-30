[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full-rank actual nonlinear finite-graph HLL vacuum constraints, not first-class on their own exact regular vacuum branch

This strengthens the exact Taub/shear nonlinear vacuum in canonical-dust-nonlinear-flat-taub-shear-vacuum.md. By using three orthogonal true standing-wave shears we obtain an explicit analytic exact regular common classical vacuum at which **all** 4N_v original scalar and material-vector equations have independent differentials on the full genuine Gauss-reduced phase space, including the four spatial-average equations whose first derivatives vanish at the homogeneous flat point. A genuine first scalar–vector bracket is nonzero on this exact branch at every sufficiently small nonzero amplitude. This is a precise finite-regulator nonfirstclass finding, not a continuum no-go, classification of every second-class pair, or quantum point-kernel result.

## 1. Three-wave actual exact classical vacuum

Keep the same odd graph n≥9 and isotropic flat base, actual source normalizations F, E, D, Y, a_β and k=2π/n as in the preceding proof. Let u_i be the cyclic spatial/internal permutations of its standing TT flux perturbation u_z:

    u_z: δP_x=cos(kz)e_x, δP_y=−cos(kz)e_y, δP_z=0, δh=0.

Each is an actual Gauss tangent and lies in the full actual first-order scalar/vector kernel, and each has a true nonzero residual physical tangent by the conjugate connection TT pairing. Put U=u_x+u_y+u_z. They have distinct nonzero Fourier momenta. For the true spatially averaged scalar Hessian, the mixed terms between different axis modes vanish by exact finite translation symmetry (character products have nonzero momentum). The same holds between U and the genuine homogeneous own-axis connection tangent v. Consequently the actual averaged scalar coefficient on U+σv is

    3 Q_TT−Q_b σ²,
    Q_TT=(1+β²) sin² k/(4β²),   Q_b=3/(2β²).

Both U and v are fixed by the same combined proper π spatial/internal rotations. The exact analytic IFT of the preceding note on the actual regular Gauss quotient applies verbatim, solving every nonconstant scalar/vector component with equivariant corrections O(ε²) and forcing the three remaining average material vectors to vanish by symmetry. The last averaged scalar equation divided by ε² has simple real roots

    σ_*²=3 Q_TT/Q_b=(1+β²) sin² k/2>0.

Thus it admits real analytic σ(ε)=σ_*+O(ε) and gives actual exact classical C=D=Gauss=0 on the full native graph for all sufficiently small ε, with physical regular AL volume margin and three nontrivial standing shear perturbations.

## 2. Four additional independent actual differentials on the regular branch

It is important now to differentiate on the **full** Gauss quotient, not just the preceding group-fixed curve. Retain the analytic IFT coordinates near the base: x in the true first-order kernel, and y(x) the correction into the transverse complement solving every nonconstant scalar/vector equation. This map was constructed on all free kernel directions; it is equivariant, but not limited to invariant inputs. It satisfies y=O(||x||²), dy=O(||x||), and the nonconstant component derivative stays of rank r=4(N_v−1) in its full transverse block. Let M(x) collect the four true spatial averages on this solved nonconstant-constraint submanifold. All their first derivatives at the base vanish by the original odd-graph Fourier rank. Therefore at x_ε=ε(U+σ(ε)v), for any fixed original kernel tangent w,

    dM(x_ε)w = ε Hess_(base)(mean W)[U+σ_*v,w]+O(ε²).

The full derivative through y(x) gives the same leading term: initial mean differential zero and dy=O(ε) make its correction O(ε²). The preceding y(x) itself also only corrects at O(ε²). We now calculate the four independent actual leading mean derivatives.

In addition to v, use the following three physical connection standing-wave quadratures w_i, obtained by cyclically permuting

    w_z: δa_x=sin(kz)e_x, δa_y=−sin(kz)e_y, δa_z=0, δP=0.

Here δa denotes the true original infinitesimal link-angle coordinate in the middle-point convention. This is a Gauss tangent (each varied connection is along its own nonzero flux), and its true first clover is symmetric trace-free in xy, hence all four first scalar/vector constraints vanish. These w_i are in the same full kernel K, although their sine symmetry need not preserve the previous reflection-fixed locus. They are valid transverse directions of the solved nonconstant-constraint manifold. At the chosen source normalization the true flat clover differential B(k)=(i/2)J C gives on w_z

    δB_x = (sin k/2)cos(kz)e_y,
    δB_y = (sin k/2)cos(kz)e_x,
    δB_z = 0,

up to a fixed overall sign if the Fourier convention is reversed. Its scalar trace and cross-vector contractions at the base vanish. Meanwhile u_z has exact first coframe variations δE_x=−cos(kz)e_x, δE_y=+cos(kz)e_y, δE_z=0. The native internal vector word is the original sum of clover/coframe cross products. Its mixed derivative on (u_z,w_z) is therefore the genuine vector

    sum_i δB_i(w_z) × δE_i(u_z)
                      = sin k cos²(kz) e_z.

There are no omitted terms: B depends only on holonomies, δB(u_z)=0, the zeroth clover is zero, and the true material vector dressing differentiates a vanishing vector and vanishing first vector variations on these tangents. The mixed derivative of the material vector mean is (sin k/2)e_z, times the original fixed nonzero physical normalization. Distinct axis pairs u_i,w_j have zero averaged mixed derivative by exact Fourier character pairing. The homogeneous v with any w_i has zero averaged mixed derivative for that same reason, and the homogeneous v,v vector mean is zero by its actual aligned B_i,E_i. Thus the three vector-mean derivatives along w_i at the full solved phase point give ε times a nonzero diagonal matrix with entries sin k/2, plus O(ε²), and the vector-mean derivative along v is O(ε²).

For the scalar mean, the derivative along v is ε(−2 Q_b σ_*)+O(ε²), with nonzero coefficient, from the exact Taub quadratic and vanishing wave/homogeneous mixed term. Its derivatives along the three w_i do not need to be zero or evaluated for the rank conclusion. In the four test directions (v,w_x,w_y,w_z) the derivative of M is therefore

    ε [ −2Q_b σ_*  *  *  *
            0       b  0  0
            0       0  b  0
            0       0  0  b ] + O(ε²),

where b is the fixed nonzero normalized sin k/2 (and any nonzero source vector calibration). The displayed leading determinant is nonzero. Consequently the actual nonlinear mean map has rank four on the solved nonconstant submanifold for every sufficiently small ε≠0. Together with the full nonconstant derivative block, this proves rank

    4(N_v−1)+4=4N_v

for the original scalar and material-vector constraints on the entire genuine regular Gauss quotient near the branch. The actual common constraint-zero set is a smooth local submanifold of real phase-space dimension 12N_v−4N_v=8N_v. This is before any nonlinear physical quotient: one must NOT subtract 4N_v more directions without a first-class theorem.

## 3. A true nonzero first bracket on the same exact regular vacuum

We can also rule out first-class closure at these particular exact regular points, by the established exact long-offset original scalar–vector coefficient in canonical-dust-lorentz-stencil.md. At r=(0,1,3) and small homogeneous own-axis connection b near flat, the actual normalized long-offset bracket is

    {F_v,D'_x(v+r)}/g = (1+β²)b/(1024β²)+O(b²).

This first coefficient follows from the certified native flat K Hessian calculation (canonical-flat-master-jet.py gives the trace K-gradient response 1/2048 at that offset), the genuine homogeneous Y_i=−b e_i/2+O(b³), the quadratic Lorentz derivative −b tr δY and actual Lorentz coefficient a_β=−2(1+β²)/β². The bare Euclidean clover/vector collars and the Λ-volume term cannot reach that long offset; hence this first derivative is the very same at Λ=0, not an extrapolation of a de Sitter vacuum calculation. The genuine flux Poisson factor g and the source scalar/vector normalization are nonzero. The odd n≥9 graph prevents stencil wrap coincidence.

Consider the spatial average of those actual translated bracket entries on the exact three-wave branch. On the exact vacuum W=0, the smooth material-frame dressing of D contributes its invertible factor and the term differentiating the frame times D vanishes. At the flat base the first bracket itself is zero; hence differentiating that frame factor does not create a new first coefficient. Equivalently calculate in the genuine gauge-invariant material dressing and restrict to the regular Gauss quotient. This agrees with the original gauge-invariant Poisson bracket there. The derivative of the averaged bracket along each zero-mean nonzero-character wave vanishes by exact translation invariance, just as a Fourier sum to zero; the derivative along σ_* v is the nonzero homogeneous coefficient just displayed times σ_*. The true IFT corrections are O(ε²). Thus on these EXACT constraint-zero initial data,

    (1/N_v) sum_v {F_v,D^mat_x(v+r)}
      = ε σ_* g (1+β²)/(1024β²) + O(ε²)

up to the fixed nonzero physical normalization. For sufficiently small ε≠0 this is nonzero. Since the sum here is an average of actual entries, at least one pair of individual original local constraints has a nonzero bracket on that exact regular vacuum. All constraints themselves vanish there and their differentials have full rank by §2; the original finite-regulator constraint system is therefore not first-class at these points (there is at least one second-class pair, before any possible generalized treatment). This is stronger than the earlier nested-bracket anomaly evaluated at the singular-rank flat base, where all first brackets vanished. It is fully compatible with recovery of continuum Dirac brackets in the earlier appropriate smooth resolving regime; these are exact finite graph relations, and the coefficient is not claimed uniform nonzero in a continuum limit.

The construction neither claims all nearby vacua have the same bracket rank nor completes the actual nonlinear reduced physical Hilbert. It shows there is a nonempty exact regular nonlinear classical common vacuum manifold of maximal constraint rank and that the native finite constraints do not constitute a first-class algebra on that explicit smooth wave branch. The full-operator HLL joint quantum kernel and a strict-domain absolute near-zero sequence are still distinct open problems.

Verification: Lean checks the block triangular nonzero leading determinant and finite dimension arithmetic. The actual standing-wave cross term, Fourier cancellations, IFT correction differentiation, true long-offset bracket and exact branch are analytical, using previously verified original finite-stencil and rank proofs.

## 4. Consequence for the exact original normalizable quantum kernel

At each FIXED sufficiently small ε≠0 choose one of the genuine local scalar–vector pairs whose bracket is nonzero at the exact vacuum point above. It remains elliptic as a real-principal symbol on some regular cotangent neighborhood. The true original common Gaussian/Brown normalizable zero space lies in the actual simultaneous scalar and vector word kernels, by the already established Gaussian scalar domination and original vector-square essential-self-adjointness/kernel theorem (canonical-dust-regular-vector-square-readout.md). In particular every true signed word kills these vectors distributionally, not only when their wavefunctions have finite spin support.

Use the actual same-Hilbert-space auxiliary action t ħ₀ at Λ=0. The genuine full finite words have the exact √t scalar/vector scaling, so they have the same closed zero kernels at fixed and auxiliary action. In the common regular gauge chart the actual divided first commutator of the selected original scalar and material-dressed vector has the nonzero bracket as principal symbol, by the full localized original volume, shifted-word and commutator calculus of canonical-dust-mixed-parity-flat-microlocal-exclusion.md. For the vector dressing use any smooth real regular material-frame comparison (a bounded local insertion and its original equivariant component), with terms multiplying vanishing D; its differentiated bracket at the classical point is the one established above. Distributionally every such commutator kills each exact common-zero vector: it is a difference of products ending in one of the two original distributional zeros. All genuine finite words act continuously on distributional spin coefficients with polynomial growth and bounded finite shifts. Localized smooth frame insertions used in the proof are tested after the actual zero words, not assumed to preserve a strong unbounded product domain.

An ordinary elliptic microlocal symbol inverse on a smaller regular neighborhood, paying all original non-smooth-volume replacements by the same arbitrary-order localized estimates, therefore yields

    ||A_t P_joint|| = O(t^M) for every M,

for any compact smooth microlocal detector A_t supported in that smaller neighborhood and the actual full normalizable common Gaussian/Brown kernel projection P_joint. This is the analogue of the earlier homogeneous-flat exclusion, now at these genuinely nonflat exact classical regular constraint-zero geometries and using a TRUE first bracket, not a nested one. The point ε is fixed before t→0; at a shrinking ε the symbol lower bound also shrinks and this estimate's constants need not be uniform. It rules out normalizable common exact quantum-zero states microlocally supported in these selected high-spin nonflat cones. It does not prove the full common kernel lacks finite low-spin positive-volume vectors, nor does it classify arbitrary other nonflat or singular geometry.
