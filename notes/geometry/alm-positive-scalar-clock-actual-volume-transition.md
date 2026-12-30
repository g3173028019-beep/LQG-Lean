[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Strictly positive original scalar-clock dynamics changes genuine AL zero/nonzero volume probabilities

The previous finite spin-two result established that the actual unsandwiched scalar PRE-root mixes V-zero and V-positive sectors, and separately that a strictly positive scalar momentum state can have nonzero V-zero probability. It did not yet establish mixing entirely within the strictly positive scalar-clock branch. We close that implication here for the source's fixed alpha=3, positive intrinsic weight and sufficiently large finite Barbero–Immirzi parameter, on the genuine fixed-old-spin-two all-loop sector. No assumption that the full graph-changing pre-root is semibounded, or even a particular unique self-adjoint extension, is needed.

## 1. A strictly positive graph-preserving intrinsic generator on all actual spin-two graphs

Use the rechecked original I.14–I.19, II.5 of [arXiv:1702.01688v1](https://arxiv.org/html/1702.01688v1). Put L=2 C_L, E=C_E+C_E^dagger, B_lambda=L+lambda E, lambda=(1+beta²)^(-1). They are the actual unsandwiched graph-preserving Lorentz generator and symmetrized Euclidean insertion/deletion. Keep alpha=3 and the same fixed kappa_2>0 and nonzero kappa_1 as before. We vary beta only within its original admitted finite-parameter regularization and keep the averaging conventions fixed. The published physical scalar generator is K_lambda=sqrt(2s) sqrt((B_lambda)_+) with s=(1+beta²)/(32 pi G beta²). This latter factor is retained after choosing beta; it is not a free change of the original scalar clock.

Every original old edge and every allowed new loop is spin two in this particular sector, so EVERY individual pair of outgoing germs in the Lorentz sum has actual pair eigenvalues

    D=-6,-5,-3,0,4,             |J_i cross J_j|²=36-D²-D=6,16,30,36,16.

This remains true on arbitrary contact histories, independently of the possibly much larger ray-total irreducible spins; (I.17) uses these individual germ generators. For a pair of distinct tangent rays define the genuine positive/negative intrinsic factor

    ell(D)=sqrt(36-D²-D)*(-pi/3+arccos(D/6)).

There is a finite operator inequality in all five channels

    ell(D)+(pi/6)D >= pi/3 I.                                  (1)

Indeed at D=-6 use sqrt(6)>=2 and arccos(-1)=pi to get ell>=4pi/3; at D=-5 use arccos(-5/6)>=2pi/3 to get ell>=4pi/3; at D=-3 use arccos(-1/2)=2pi/3 and sqrt(30)>=3 to get ell>=pi; at D=0 get ell=pi; at D=4 use 2/3<sqrt(2)/2 so arccos(2/3)>pi/4 and ell>=-pi/3. Substitution proves (1), retaining the actual negative angle possibility at D=4. There is no classical cross-product alteration or arbitrary change of the angle convention.

Let N_gamma be the count of ordered nonparallel germ pairs on a true finite graph. Group all germ generators by the four original tangent rays, with aggregate J_r on each. Actual closure gives

    sum_(ordered nonparallel pairs) D_ij = sum_(r!=s) J_r dot J_s
       = -sum_r J_r²

on the Gauss-invariant fiber. Summing the finite operator inequalities (1), which does not require distinct pair operators to commute, proves

    L_gamma >= kappa_2 (pi/3) N_gamma I
                     + kappa_2 (pi/6) sum_r J_r²
             >= 4 pi kappa_2 I,

because the four original nonparallel rays supply at least twelve ordered pairs. Local graph symmetries do not change this inequality on the normalized invariant graph fiber. Since L is exactly graph preserving with finite angular blocks, the direct sum of its self-adjoint finite blocks is a positive self-adjoint operator in the stated original sector. We only need its positive finite-block spectra and its exact finite-core evolution. In particular we have made no growth assumption about the graph quotients, Euclidean creation coefficients or the spectrum of B_lambda itself.

## 2. Genuine finite-source expansion of smooth positive-frequency spectral filters

Let D_fin be the actual finite graph/magnetic source core. For any real lambda use a sector-preserving self-adjoint realization of B_lambda agreeing on D_fin, whose existence is the previously established real antiunitary argument. There is no requirement of a common global domain across lambda. For a fixed vector z of finite support, exp(-itL)z stays in a fixed finite sum of actual finite angular blocks at all t. The genuine E maps that space into a fixed finite sum of other actual graph-angular blocks (where all true source terms are retained). For t in either sign the vector-valued Duhamel identity on this finite-core test curve reads

    exp(-it B_lambda) z - exp(-it L) z
      = -i lambda integral_0^t exp[-i(t-u) B_lambda] E exp(-iu L)z du.

The identity uses the derivative of the actual full SA unitary times the finite-core comparison curve, and its integral is in the physical Hilbert norm. No boundedness of E on the whole graph space is assumed. Its norm is <=C_z |lambda| |t| because E on the finite test space is bounded. Apply the same bound to the finite-dimensional space containing E exp(-iu L)z. Replacing the first unitary in the integral by exp[-i(t-u)L] therefore changes the first-order expansion by at most C'_z lambda² t² (for all t). The constants involve only the finite input and its actual first-neighbor and second-neighbor source fibers, not a long-clock approximation or an omitted part of the actual generator.

For any f in C_c^infty(R), Fourier inversion against its rapidly decaying Fourier transform permits integrating this identity and bound over every t. The result is a true functional-calculus first variation in Hilbert norm,

    f(B_lambda)z = f(L)z
         + lambda sum_(x,y) f^[1](x,y) P_x(L) E P_y(L)z
         + O_z,f(lambda²),                                    (2)

where only the finitely many actual L eigenvalues y on the input and x on its true E-image can contribute. Here f^[1](x,y)=(f(x)-f(y))/(x-y) for unequal arguments and f'(x) for equal arguments. This formula follows by integrating the two L spectral phases in Duhamel; all sums are finite. The norm error is at most a finite constant times lambda² integral (1+t²)|hat f(t)|dt. It holds uniformly over any choices of actual source SA realization agreeing on the finite core. It is a small-LAMBDA spectral perturbation argument, not a short physical time power series for K_lambda or a truncation of B_lambda's full operator.

All L eigenvalues in these finite true graph-angular blocks are strictly positive by (1). Thus there are smooth compactly supported functions chi,f with support strictly in (0,infty) such that on open neighborhoods of these finitely many eigenvalues, chi(x)=1 and f(x)=x. By (2) their effects respectively satisfy

    chi(B_lambda) z = z+O(lambda²),
    f(B_lambda) z = Lz+lambda Ez+O(lambda²).                  (3)

The plateau divided differences are zero, and the identity divided differences are one, including equal eigenvalues. We may include any finite collection of original test vectors and all their actual E-images in the neighborhoods when choosing a common chi and f. Crucially both filters are strictly positive spectral-band filters of the ORIGINAL full unsandwiched B_lambda, not of the leading Lorentz generator.

## 3. Actual strictly positive branch: nonzero volume-transition commutator

Let Z be the true AL volume-zero projection. Use the specific finite root vector z from alm-original-scalar-positive-charge-and-zero-volume-sector.md, with Zz=z, and its established nonzero one-special-loop positive-volume Euclidean output. Choose a unit finite vector v in that genuine one-loop positive-volume block with Zv=0 and choose its phase so that a=<v,Ez> is real strictly positive. The preceding exact magnetic/character proof established this matrix element, with all other original wedge channels and the graph-preserving Lorentz term excluded by the actual graph supports. In particular <v,Lz>=0.

Choose chi,f in (3) simultaneously for the input z and v and their actual E-images. Write P_s=1_(B_lambda>0) for the genuine positive scalar pre-root projection, and Z_s=P_s Z P_s as a bounded physical effect on ran P_s. Put
    z_lambda=chi(B_lambda)z = z+O(lambda²),
    v_lambda=chi(B_lambda)v = v+O(lambda²).
Both vectors lie ENTIRELY in strictly positive compact B_lambda bands, hence in strictly positive finite scalar momentum under the source K_lambda. They have nonzero norm for small lambda and may be normalized without changing the estimates.

Because f(B_lambda) commutes with P_s and vanishes outside its range, the matrix element of the compressed commutator between these two physical positive-branch vectors is

    <v_lambda,[Z_s,f(B_lambda)]z_lambda>
       = <v_lambda,Z f(B_lambda)z_lambda>
            - <v_lambda,f(B_lambda) Z z_lambda>.

The first term is O(lambda²) since Zv=0 and f(B_lambda) is uniformly bounded. The second equals <v,f(B_lambda)z>+O(lambda²), since Zz=z and the vector approximations hold in norm. By (3) and orthogonality of the bare and one-loop graphs we obtain the exact leading coefficient

    <v_lambda,[Z_s,f(B_lambda)]z_lambda> = -lambda a+O(lambda²).

It is nonzero for every sufficiently small positive lambda, equivalently sufficiently large FINITE beta, without choosing a different value for separate states or graphs. This is a direct proof of noncommutation WITHIN the actual strictly positive scalar sector. It avoids the unjustified inference from pre-root B mixing alone to its positive part. Since f(B_lambda) is a bounded spectral function of the actual source K_lambda (f vanishes on the nonpositive spectrum), Z_s cannot commute with all original physical scalar-clock unitaries. The genuine measured probability of exact zero AL volume can change for normal strictly positive finite-momentum states. Equivalently the true positive-volume complement probability changes. We do not claim that an exact purely zero-volume vector itself belongs to a strict positive momentum spectral band; the prepared vectors above initially approach the respective volume subspaces with controlled error.

## 4. Entire finite original scalar-clock intervals, not only an infinitesimal response

The bounded-effect noncommutation now permits the exact spectral localization of alm-actual-clock-true-volume-interference-and-refinement.md on the strict positive K_lambda Hilbert. There are two separated compact positive actual frequency bands of K_lambda/hbar with a nonzero cross block of Z_s. If necessary use strong limits of [1/n,n] spectral cutoffs to put both bands strictly away from zero and infinity. Nested finite spectral partitions then give definite positive support points with fixed nonzero frequency separation Delta and nonzero cross-volume block in arbitrarily narrow intervals around them.

For a finite original scalar time horizon T choose two such narrow bands of radius eta with 2 eta T<=1/4. The true cross-effect norm M is positive and two approximate norm-attaining vectors in the distinct bands yield genuine orthogonal coherent plus/minus preparations completely within the strict positive scalar branch. Applying the same operator-norm argument as before,

    ||U_L(t)^* M U_R(t)-exp(-it Delta)M|| <= 2 eta |t| ||M||,

where t is the actual physical scalar field clock, proves that the AL zero-volume probability contrasts reverse sign at successive integer half-periods t=n pi/Delta throughout the chosen finite horizon. All states have exact positive bounded scalar momentum and inherited positive physical norm. The effect being measured is P_s 1_(V=0) P_s, which is exactly the actual AL volume projection probability on the physical positive branch; it need not itself be a projection after compression.

This is a real finite-time scalar-matter geometric response in the unchanged original volume spectrum and unchanged source, directly contrasting the exact all-clock dust invariant. It uses beta in a controlled sufficiently large finite regime, as allowed by the original model's perturbative parameter; it makes no uniform statement for arbitrary beta or every LQG quantization. The absolute interference contrast can become small as the bands narrow, and the state preparation may depend on T. The result does not establish a nondegenerate classical metric trajectory, a spacetime singularity, or causal intervertex GR propagation.

**Verification.** ALMScalarActualPositiveVolumeDynamics.lean checks the exact five individual spin-two channel eigenvalues and quantum cross norms, strict shifted pair inequality under the stated exact trigonometric brackets, Gauss cross-ray algebra, sum positivity, identity and plateau divided differences, and nonzero leading-symbol inequality with a controlled quadratic remainder. The actual positive Lorentz block spectral statement, finite-source Fourier/Duhamel proof independent of full-domain assumptions, strict-positive-energy compression and true finite-clock volume contrast are analytic above.
