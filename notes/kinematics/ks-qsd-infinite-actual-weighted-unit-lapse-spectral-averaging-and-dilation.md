[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact weighted unweighted-constraint spectral averaging and generalized physical rigging at genuinely unbounded volume

The prior undensitized ordinary homogeneous scalar constraint D(p)=H'+p² M/2 was self-adjoint on a common domain because M=V^−1 is bounded at fixed nonzero canonical area, despite unbounded V on the true infinite history chart. Its group-average equivalence to every possible densitized self-adjoint Theta extension was not proved. Here an exact normalized spectral averaging result for the ACTUAL undensitized constraint, including its bounded but nonuniform inverse volume, gives a controlled generalized physical rigging limit. In particular no spectral probability can disappear at infinite generalized gravity eigenvalue as the Abel regulator is removed. A subsequential limit defines a genuine self-adjoint DILATION extension of the raw ordinary density generator, with the exact scalar momentum shell weights. It need not be a projection-valued spectral measure on the original gravity Hilbert, so uniqueness or equality to every prior selected self-adjoint extension is not asserted.

## Actual unit-lapse constraint and positive weighted resolvent

Use the original ordinary E/T H'=QHQ at global nonzero-volume range Q, with any of the compatible genuine self-adjoint gravity extensions H on that chart. This is the real undensitized homogeneous scalar problem; no dust-specific vanishing of local zero-volume terms is assumed. The existing true four-ray AL spectral gap implies M=V^−1 bounded, positive and injective on Q at this fixed eta. Put A=M^1/2=W^−1, bounded positive injective with dense range. W can be unbounded. Define the original unit-lapse self-adjoint family H−t M for real t; the selected homogeneous scalar p corresponds to t=−p²/2. The true finite-history core C is preserved by the actual magnetic functions M^±1/2 and the original ordinary H (with the global nonzero volume compression). In particular A C=C and W C=C as algebraic cores. Define there

    B_0=W H W=−Theta_raw/2.

For ε>0 and Im z=y>0 set

    R_ε(z)=(H−z M−i ε I)^−1,
    F_ε(z)=A R_ε(z) A.

H is self-adjoint, and z M+i ε is a bounded perturbation. The operator inside the inverse and its adjoint have the corresponding ε coercive norm bounds from the imaginary part of their quadratic forms. Their ranges are closed and dense (adjoint kernel zero), hence the stated inverse exists.

For x=R_ε(z) f, the exact quadratic form identity in absolute conventions is

    y ||A x||²+ ε ||x||² = − Im <x,f>.

It yields ||R_ε(z)||<=1/ε and ||A R_ε(z)||<=1/sqrt(y ε). For f=A u use instead |<x,A u>|<=||A x||||u|| to obtain the stronger

    ||F_ε(z)||<=1/y.

The resolvent imaginary part identity gives the positive operator Herglotz function F_ε(z). These bounds need no uniform upper bound on V or lower bound on M, and are valid on the actual infinite H-extension chosen above, not only finite matrices.

## Exact normalized spectral averaging at each positive Abel regulator

For u=A x with x∈D(H), directly apply (H−iy M−iε)x and multiply its inverse by A:

    (−iy) F_ε(iy) u = u−A R_ε(iy)(H−iε)x.

For any fixed ε>0 the error is O(y^−1/2) on this dense set u, by the first weighted estimate. Since −iy F_ε(iy) is contractive, the limit is strongly I on the whole gravity Hilbert.

For clarity one may apply the scalar Herglotz representation to every matrix element <u,F_ε(z)u>. Positivity, the bound C/y, and the just-proved limit imply zero linear term, zero remaining real constant in the Cauchy-transform normalization, and a finite positive representing measure of total mass ||u||². Polarization gives a normalized positive operator-valued measure μ_ε, with

    F_ε(z)=integral_R (λ−z)^−1 μ_ε(dλ),    μ_ε(R)=I.

At every real t the resolvent remains norm-continuously analytic in a strip around the real axis (ε>0 and bounded M). Stieltjes inversion therefore gives the ACTUAL undensitized unit-lapse spectral-density formula

    μ_ε(dt)
      = (1/π) A [ ε ((H−t M)²+ε²)^−1 ] A dt.

This is an exact operator weak integral identity on the infinite physical-chart gravitational factor. In particular the integral over all t is precisely I for every ε>0. It is not an assumed spectral projection for a noncommuting operator pencil. Both A wings are required; leaving out either is not a normalized spectral averaging theorem. The result relies on the genuine H and M self-adjoint construction at fixed eta, not a smooth-volume replacement.

## Uniform tightness as the regulator goes to zero, using the true finite core

The previous proof used fixed ε. To rule out escaped mass as ε↓0, use u=A x with x in the actual C above. Then Hx and x are finite history core vectors and lie in Ran A. Thus

    A R_ε(iy)(H−iε)x = F_ε(iy) W(H−iε)x.

For 0<ε<=1 the right input norm is uniformly at most C_x=||W Hx||+||W x||, finite for each such core state, even though W is unbounded globally. The stronger y estimate gives

    ||(−iy)F_ε(iy)u−u|| <= C_x/y

uniformly in ε. In the spectral measure for u the Poisson deficit is

    ||u||²− y Im <u,F_ε(iy)u>
       = integral [ λ²/(λ²+y²) ] μ_(ε,u)(dλ).

Choosing y=R gives the exact uniform tail bound

    μ_(ε,u)(|λ|>=R) <= 2 C_x ||u||/R .

Since μ_ε is a normalized POVM, for general u,v and every set B, positivity and contraction give

    |<u,μ_ε(B)u>−<v,μ_ε(B)v>|
          <= (||u||+||v||)||u−v||.

Density of A C then proves uniform tightness for every vector u, NOT only finite history core inputs. The bound is at fixed eta and fixed true old chart; it is not a uniform semiclassical high-spin estimate.

Separability and diagonal selection over a countable dense rational vector set, scalar tight finite measures, and polarization now show that from every ε_n→0 one can extract a subsequence on which μ_ε converges weakly against bounded continuous scalar functions in every matrix element, to a positive normalized POVM μ. Total mass is preserved by the established tightness. Its Cauchy transform F(z) is the corresponding weak limit for every Im z>0. No uniqueness of the subsequential measure has been assumed.

## The limit is a genuine generalized resolvent of the original raw density generator

The actual raw algebra on C gives, with u=A x and x∈C,

    (H−z M−iε)x = A (B_0−z)u−iε x.

Multiply by A R_ε(z). It follows that

    F_ε(z)(B_0−z)u = u+iε A R_ε(z)x.

The error tends to zero in norm at rate <=sqrt(ε/y)||x||. Therefore every limiting normalized POVM has the same exact raw-core inverse identity

    F(z)(B_0−z)u = u       for u∈C.

This is more than moment matching of arbitrary unrelated auxiliary measures. Construct its dilation Hilbert from simple vector-valued functions on R with inner product induced by the positive POVM μ (complete after quotienting null vectors). The constant-function map J is an isometry by μ(R)=I, and multiplication by the real spectral coordinate gives a self-adjoint operator B_tilde on that Hilbert. Its compressed resolvent is exactly F(z)=J^*(B_tilde−z)^−1 J.

The above identity implies B_tilde extends the true B_0 on J C, not just a formal compression of the eigenvalue equation. Indeed set v=(B_0−z)u. The projected vector J J^*(B_tilde−z)^−1 Jv equals Ju. By the scalar spectral identity,

    ||(B_tilde−z)^−1 Jv||²
       =(Im <v,F(z)v>)/y
       =(Im <(B_0−z)u,u>)/y
       =||u||².

The last equality is symmetry of the actual B_0 (inner product linear in the second argument). Projection has exactly the same squared norm, hence the original resolvent vector must equal Ju. Thus Ju belongs to D(B_tilde) and B_tilde Ju=J B_0u. If the POVM happened to be a projection-valued spectral measure on the original space this would give a genuine original-space self-adjoint B extension. The current proof permits an actual generalized-resolvent dilation instead. It is compatible with the earlier non-uniqueness cautions for raw ordinary QSD and does not silently equate unrelated infinite undensitized and densitized extension domains.

## Actual scalar group-average weights on a nonzero-frequency branch

Return to p<0 and t=−p²/2. The original undensitized constraint is D(p)=H−t M. Let δ_ε(D)=(1/π)ε(D²+ε²)^−1, the Abel-regularized group averaging kernel. For actual volume-dressed auxiliary gravitational tests A u,A v and compact continuous momentum profiles f supported away from p=0 on the negative branch,

    integral_(p<0) f(p) <A u,δ_ε(D(p)) A v> dp
      = integral_(t<0) [ f(−sqrt(−2t))/sqrt(−2t) ] <u,μ_ε(dt)v>.

The Jacobian is |dp/dt|=1/|p|. With support away from zero this scalar integrand extends to a bounded continuous compact test in t, so every subsequential weighted rigging limit above has exactly this physical shell measure. Positivity for equal profiles is immediate, and the genuine scalar momentum acts by multiplication on the selected branch. The dilation density operator Theta_tilde=−2 B_tilde has the same shell; its group-averaging weight 1/(2|p|) combines with the two sqrt(2) dressed test factors to reproduce 1/|p|, precisely the finite-volume congruence normalization already proved. This is a controlled physical rigging existence/tightness theorem against compact nonzero-frequency tests in the original actual undensitized construction. It does not establish a unique Abel limit, no zero-root group-averaging is claimed, and the extension of arbitrary physical observables to the generalized dilation requires further work.

Thus the unbounded-volume loophole is sharply narrowed: fixed eta actual unit-lapse spectral averaging is normalized exactly, regulator removal cannot lose mass, and all its possible limits extend the original raw density core with the correct clock Jacobian. The remaining distinction is whether its limit is unique and projection-valued or a genuinely generalized spectral measure, not whether the original scalar constraint can even be rigorously averaged in a compatible positive subsequential sense. Lean checks the ordered raw pencil/core identity, true regulator error algebra and momentum axis factors; Herglotz representation, tightness, dilation and the actual Abel-limit statement are analytic.

