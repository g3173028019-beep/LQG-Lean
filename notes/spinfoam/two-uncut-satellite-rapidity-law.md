[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two full satellite group integrals and an exact, positive limiting relative-rapidity law

In the same actual balanced middle simplex of the 72-cell near-threshold channel, three core normals A,B,X may temporarily be set equal. Integrate the other TWO Lorentz normals Y,Z over their entire independent H³ spaces, with NO axis, radial, angular or matching filter. The genuine j_YZ=0 link φ(d(Y,Z)) stays in the vertex. For any bounded continuous test f of their true hyperbolic distance, and all nine positive spins growing proportionally to J, the resulting normalized signed integral has the explicit limit

    [d_Y d_Z/F₀] ∫_(H³×H³) F(A=B=X=o,Y,Z) f(d(Y,Z)) dY dZ
      → (4π)² [4/(1+γ²)³] ∫_0^∞ f(d) (d/sinh d)² dd.

Here F₀=d_WB/sqrt(∏d_Wv) is the exact normalized coincident integrand, d_Y=2(a_Y+r_z)+1 and d_Z=2(a_Z+r_y)+1 are the two physical incident total-spin dimensions. The dH³ convention is curvature −1 with full 4π solid angle. In particular the uncut coefficient for f=1 is exactly 32π⁴/[3(1+γ²)³] times F₀/(d_Yd_Z), of order J^(−7/2). At γ=1.2 the coefficient is about 71.52514. Dividing by f=1 yields a bona fide **positive limiting separation measure** with density (6/π²)(d/sinh d)², independent of γ and of the fixed positive limiting spin ratios. The finite normalized signed integrand is not claimed to be a Born probability. This law has mean 9ζ(3)/π² and second moment π²/5; its exponential moments are finite exactly below exponent 2.

The central coincidence need not be an artificial zero-measure condition: allowing A and X to range over two proper c/√J balls while keeping Y,Z completely unrestricted gives a strictly positive real integral comparable to J^(−13/2) for sufficiently small fixed c. For radii o(1/√J) the displayed coefficient and distance law hold after division by the two exact core ball volumes. For fixed small c the error is controlled, not claimed identically zero. This is different from constraining all four normals to a narrow common geodesic.

## 1. Exact directed evaluation when the core normals agree

Use the positive-edge flow and the five normalized maximal-spin tensors from ideal-tripod-and-balanced-middle-readout.md. Cut after B; in the incoming spin-W_B coherent trace choose a unit direction n. Because A,X,B now all have the identical group representative, their split and join maps act as identity when pulled across the fully symmetric outgoing bra. What remains connects Y and Z independently to that bra and ket. Explicitly

    F/F₀ = φ(d(Y,Z)) ∫_(S²) g_Y(N_Y;n) g_Z(N_Z;n) dΩ(n)/(4π).

The satellite Y has an incoming spin j=j_1+j_2=a_Y+r_z and outgoing j_1,j_2, with analogous Z. Its g_Y=<j,n|G_Y|j,n> is the true magnetic matrix element of a single compact-real transfer: compress the product of the two inverse-boost maps on j_1,j_2 to the maximal j, then apply the incoming j boost, or the common conjugate convention. In the direction of N_Y both factors are diagonal. Writing k=j−m, the diagonal entry is

    s_k(r)=t_(j−k)^j(r) Σ_(k₁+k₂=k) [
       binom(2j₁,k₁) binom(2j₂,k₂)/binom(2j,k)
        × conj(t_(j₁−k₁)^(j₁)(r) t_(j₂−k₂)^(j₂)(r)) ].

This is the actual normalized maximal Clebsch–Gordan coefficient squared, not a guessed path distribution. The coherent matrix element g_Y is its binomial angular average inside this diagonal matrix. The true scalar φ(d(Y,Z)) is NOT set to one or assumed to factorize.

For fixed proper r>0, k fixed and p(r)=1/(cosh r+iγsinh r), the true polar coefficient asymptotics yield

    s_k(r) → |p|^(2k+2) conj(p),       s_(2j−k)=conj(s_k).

Indeed the three macroscopic phases cancel exactly because j=j₁+j₂; the two conjugate p factors on the outgoing pieces multiply independently of how k is split. The south pole gives the conjugate weight. If q is the actual unit direction of N_Y in the common root, then d_Y g_Y(r,q;n)dΩ(q)/(4π) converges weakly to atoms at q=n and q=−n with respective weights

    A(r)=|p|² conj(p)/(1−|p|²)=conj(p)/[(1+γ²)sinh² r],
    conj(A(r)).

For a single fixed k this angular limit follows directly from the normalized beta/binomial polar distribution. The actual two-sided magnetic envelope controls the sum of all k and leaves no missing central-magnetic cloud. For the radial limit one has
    Σ_k |s_k(r)| ≤ ||T_j₁(r)|| ||T_j₂(r)|| Σ_k |t_(j−k)^j(r)|
                 ≤ C (1+r^(−2)) exp(−3r).
For large r this follows from the uniform true polar Beta estimate: away from the extreme m each coefficient is bounded by C exp(−r) exp(−c min(k,2j−k)) (use the exact Beta bound for k≤j/2 and the two-pole q bound for the remaining middle). For r in a fixed bounded interval use the earlier q≈exp(−c min(r²,1)) estimate. The right side times sinh²r is integrable both at zero and infinity. This domination handles both simultaneous large independent normal integrals, not just the collinear ray itself.

## 2. Performing both rapidity and angular integrals

The common n can be fixed by rotational invariance for an observable of d(Y,Z). At their poles the two physical satellite distances are |r−s| or r+s according to equal or opposite directions. The two radial sinh² measures cancel the denominator of A(r),A(s). Extend r,s to signed axial variables on all of R: p(−r)=conj(p(r)). The remainder, including both true positive and negative branch signs, is

    (4π)²/(1+γ²)² × ∫_(R²) f(|r−s|) φ(r−s) conj(p(r)p(s)) dr ds.

Integrating the common displacement is possible without taking an absolute value inside. For θ=arctan γ, conj(p(r))=cos θ sech(r−iθ). Shift the common contour by iθ (no pole is crossed because |θ|<π/2; tails are exponentially integrable). Using either the tanh difference identity or Fourier transform of sech gives

    ∫_R conj(p(r)p(r−d)) dr = [2/(1+γ²)] d/sinh d.

This yields precisely the displayed positive measure, not just the sign of its total. In particular ∫₀∞d²/sinh²d dd=π²/6 by the absolutely convergent positive exponential series; the same series gives the moments quoted above. At finite J, or before integrating over the common displacement, the branches can have either sign. No universality for unrelated EPRL boundaries is inferred.

## 3. Why opening the two core balls is legitimate without cutting Y or Z

Fix B=o. If |u_A|,|u_X|≤b, remove common node-dependent SU(2) rotations from the true compressed maps via ||π(exp(u·K))Y−Y D(exp(±γu·L))||≤C_γ√J b. The unchanged BY and BZ edges directly meet the coherent spin groups in the B cut trace. Their true coherent-column norms can be kept even if a different matrix is replaced by an error. Integrated over q at fixed n they are bounded by

    ∫_(S²) ||T_j(r,q)|j,n>|| dΩ(q)/(4π)
       ≤ C exp(−r) (1+r^(−2))/(2j+1).

To see this, combine the above large/small radial two-pole bound with the binomial angular distribution; taking a square root merely halves the exponent in exp[−c j min(r²,1) min(t,1−t)] where t=(1−n·q)/2. Its integral in t gives the stated bound. The true other two positive links from each satellite to A,X cost at most C exp(−r+O(b)) apiece, independently of direction; φ≤1. In a telescope of changed edges the BY,BZ savings are always retained since B,Y,Z representatives are fixed. A changed satellite-core edge costs at most C min(√J b,exp(−r)). Interpolating with any 0<α<1 loses only α of its exponential radial factor, leaving exp[−(3−α)r] times (1+r^(−2)) and the physical sinh²r volume, still integrable. Core-core changes cost only O(√J b). These estimates are uniform for all Y,Z and for bounded f. After multiplying by d_Y d_Z/F₀ the integrated difference is ≤C_f (√J b)^α for small √J b. Thus tiny measured core widths can be taken without neglecting tails or illegally bounding a signed integral by its value in a contained patch.

Setting b=c/√J small fixed yields TWO full independent H³ integrations and positive-volume neighborhoods in the other two, no radial or angular cut on the satellites, order J^(−13/2). For b=o(1/√J) their full coefficient and universal conditional distance law follow by the same estimate. The two marked terminal fan contributions of the measured open column can still be sewn to this middle piece since the internal tags agree exactly. This result is not an unrestricted full middle simplex limit or a full 72-cell curved lower.

UncutSatelliteLaw.lean verifies the saturated phase/pole identities and scale accounting; uncut-satellite-rapidity-replay.py directly checks the complex common-height convolution, full constants for five gamma values, and the resulting second moment. The analytic group integral is not fully formalized in Lean.
