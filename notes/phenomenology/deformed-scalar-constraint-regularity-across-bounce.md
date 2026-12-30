[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual anomaly-free Ω-LQC scalar constraints give a globally regular physical two-dimensional mode system and fix the curvature perturbation through the bounce

This is the scalar physical sector, distinct from previous deformed tensor transfers. Use T. Cailleteau, J. Mielczarek, A. Barrau, J. Grain, [arXiv:1111.3535](https://arxiv.org/pdf/1111.3535), CQG 29,095010 (2012), exact original longitudinal-gauge constraint and dynamical equations (99),(102),(104),(106),(107), gauge-invariant curvature definition (125),(128)–(130). The source's Mukhanov variable v has regular coefficients at Ω=0 (where the longitudinal Bardeen second-order equation appears singular), but its z=a φ'/𝓗 has a pole at the standard massless scalar bounce where 𝓗=0. We show by actual original constraint cancellation that a physical two-variable scalar system is smooth through **both** signatures and the bounce, and uniquely specifies the finite curvature perturbation and its cubic coefficient when propagating the regular metric/matter variables. This directly uses the full scalar constraints in the selected sector, not a free matching convention for a singular Mukhanov variable. Then the actual scalar Euclidean band has the same leading continuum transfer exponent and Fock obstruction as the tensor prescription, including the leading physical squeezing coefficient for simple zeros. No assertion is made that such mathematical Cauchy evolution is obligatory through an elliptic signature region.

## 1. Exact original longitudinal constraint reduction on the massless scalar background

Use conformal time η, 𝓗=a'/a, u=φ̄' nonzero for the massless scalar, Ω=1−2ρ/ρ_c and Newton's constant G_N=G. We use primes rather than the source's dots in its conformal-time equations. In the original longitudinal gauge B=E=0 the two Bardeen metric potentials coincide (source Eq101); denote the metric amplitude by Ψ and the matter amplitude by δ=δφ_GI (in this gauge equal to δφ). Consider a nonzero Fourier wave number k. The original physical equations (104),(106) with V=0 are exactly
    Ψ'+𝓗 Ψ = 4πG Ω u δ,
    −Ω k² Ψ −3𝓗 Ψ'−(𝓗'+2𝓗²)Ψ = 4πG Ω u δ'.
The background original massless scalar satisfies u'=−2𝓗 u and effective Raychaudhuri identity
    𝓗'=𝓗²−4πG Ω u² .
Substituting the first constraint into the second gives
    [−Ω k²−𝓗'+𝓗²] Ψ−12πG Ω𝓗 u δ
       =4πG Ω u δ'.
The bracket is exactly Ω(4πG u²−k²). Therefore away from Ω=0 the factors cancel and define the **globally regular** physical scalar system
    Ψ'=−𝓗 Ψ+4πG Ω u δ ,
    δ'=(u−k²/(4πG u)) Ψ−3𝓗 δ .
There is no Ω^-1 or 𝓗^-1 in either expression. For the actual exact massless effective bounce a>0,u≠0 at all finite η, both coefficient functions are smooth across the two Ω zeros and the 𝓗=0 bounce. For this system, continuous finite Ψ,δ determine unique smooth physical mode evolution everywhere on a finite conformal-time interval. It selects the smooth continuation of the original constraint-satisfying variables, rather than assuming arbitrary weak jumps in their derivatives at isolated zeros.

This reduced pair is not only a solution of a formally manipulated scalar MS equation. It satisfies the original remaining longitudinal dynamics on every regular point. For instance the original matter equation (107) in the massless case is
    δ''+2𝓗 δ'+Ω k² δ−4u Ψ'=0 .
Set C=u−k²/(4πG u), D=4πG Ω u²=𝓗²−𝓗'. Differentiate δ'=C Ψ−3𝓗 δ and insert the regular pair. The resulting coefficient of Ψ in the matter equation is C'−2𝓗C+4𝓗u=0 by u'=-2𝓗u; the coefficient of δ is 4πGΩu C−3𝓗'+Ωk²−4D+3𝓗²=0 by the background identity and C definition. Similarly the original diagonal metric equation (102) with V=0 is
    Ψ''+(3𝓗−Ω'/Ω)Ψ'+(𝓗'+2𝓗²−𝓗Ω'/Ω)Ψ=4πG Ω u δ'.
Differentiating the diffeomorphism relation Ψ'+𝓗Ψ=4πGΩuδ and using u'=-2𝓗u reproduces it exactly, with apparently singular Ω'/Ω term multiplying Ψ'+𝓗 Ψ proportional to Ω. In addition the original reconstructed extrinsic-curvature perturbation (99) is
    δK^i_a = −δ^i_a [ (Ψ'+𝓗Ψ)/Ω + kbar Ψ ]
             = −δ^i_a [4πG u δ+kbar Ψ] ,
manifestly finite across Ω zeros (kbar is the background canonical curvature variable, not Fourier k, smooth on the chosen bounce branch). The original matter canonical δπ follows from its unsingular original φ equation (89) using δ, Ψ and derivatives; no additional divergent division is necessary. Thus the original regular phase variables and constraint equations themselves continue, with the physical gauge-invariant curvature relation below. The Bardeen definitions involving an explicit Ω denominator in another gauge should not be extended by arbitrary unrelated gauge transformations at Ω=0; the result uses the actual longitudinal variables and smooth constraint evolution.

## 2. Physical curvature perturbation and the apparently arbitrary cubic matching

Define the physical scalar curvature perturbation of the source (130),
    ℛ=v/z=Ψ+𝓗 δ/u,      z=a u/𝓗 .
Differentiate the exact regular pair to obtain the particularly useful physical relation
    ℛ' = −𝓗 k² Ψ/(4πG u²) .
This may also be derived directly from the two original constraints before cancellation: coefficients of Ψ' cancel by D=𝓗²−𝓗'. For 𝓗≠0,
    Ψ=−4πG u² ℛ'/(k²𝓗),     δ=(u/𝓗)(ℛ−Ψ).
It follows that the physical ℛ is finite and has zero first derivative at the smooth bounce. Unlike z, Ψ and δ are ordinary regular functions there.

For the exact massless effective scale factor a=a_B(1+x²)^(1/6), x=t/t_B, t_B=(24πGρ_c)^(-1/2), Ω=(x²−1)/(1+x²), z is proportional to (1+x²)^(2/3)/x and has a simple odd pole at η=0. The original reduced MS equation (128) gives away from the bounce the exact ℛ equation in x:
    ℛ_xx + [3x/(1+x²)−2/x] ℛ_x
       + K² (x²−1)/(1+x²)^(4/3) ℛ=0,     K=k t_B/a_B .
At x=0 its indicial exponents are 0 and 3. Because the coefficient of ℛ_x has odd parity and that of ℛ is even, the recursive Frobenius solution of exponent zero is purely even, and the exponent-three solution is odd; the resonant exponent separation is odd, so the even recursion never encounters it. Thus no logarithmic branch is required: each side admits analytic finite ℛ with first derivative zero and with independent constant and cubic coefficients. Merely requiring finite ℛ, ℛ' or even C² continuity would allow the cubic coefficient to differ across the bounce; it would not alone select a canonical physical continuation.

The original physical regular pair fixes this missing information. In conformal time near η=0, 𝓗 is odd and u even. At the bounce Ω=-1 and 𝓗'_B=4πG u_B². From the exact relation,
    ℛ(0)=Ψ(0),     ℛ'(0)=0,
    ℛ''(0)=−k² Ψ(0),
    ℛ'''(0)=8πG k² u_B δ(0).
Indeed the prefactor of Ψ in ℛ' is odd with first derivative −k² and second derivative zero at the bounce, and Ψ'_B=−4πG u_B δ_B. Thus the cubic curvature coefficient is precisely the physical matter fluctuation at the bounce, not a free boundary parameter once the finite δ is continued. Conversely for k>0 the physical pair Ψ_B,δ_B maps invertibly to the constant and cubic curvature coefficients. Continuity of actual regular phase variables uniquely specifies the analytic curvature solution, including the coefficient a bare C² matching would miss. This is a physical scalar observable derived from constraints, not merely choosing the analytic extension of a divergent canonical variable by fiat.

## 3. Physical canonical form through both zeros and exact scalar Euclidean transfer exponent

Away from the bounce, the original MS canonical Wronskian equals that of (ℛ,P), where P=z² ℛ'. Substitution of the physical pair gives exactly
    P=−a² k² Ψ/(4πG 𝓗).
The Jacobian determinant of (ℛ,P) with respect to (Ψ,δ) is a² k²/(4πG u), which is nonzero and proportional to a⁴ because u a²=p_φ is constant. The apparent pole of P at the bounce is thus a coordinate chart singularity of that canonical pair, not a blow-up of the symplectic structure on the regular physical variables. The formula for the two-form extends smoothly in physical variables through the bounce.

Choose p_φ>0 (opposite orientation equivalent by flipping δ). For each k>0 let
    c_k=√[k³/(4πG p_φ)],
    X = c_k a² (Ψ, δ/k)^T .
The two-form dX₁∧dX₂ is exactly dℛ∧dP on every regular slice by the determinant just computed; hence this supplies a smooth canonical chart through the formerly singular instant. Its exact real physical evolution is
    X'= [ k [[0,4πG Ω u], [−1/(4πG u),0]]
           + [[𝓗,0],[u/k,−𝓗]] ] X .
It has zero trace and a determinant-one transfer. The leading coefficient eigenvalues are ±√(−Ω) on the Euclidean interval and ±i√Ω outside. Smooth lower terms are uniformly bounded for k≥1 on a compact time interval. In a closed Euclidean subinterval away from the zero surfaces, sign reversal of X₂ makes both leading off-diagonal entries positive. For sufficiently large k the O(1/k) correction leaves the lower off-diagonal coefficient positive as well. Positive solutions stay in that cone; the same positive left-eigenrow argument as in deformed-tensor-euclidean-transfer-fock.md gives lower growth exp(k∫√−Ω−O(1)) on the fixed interior. Smooth diagonalization yields the matching upper estimate. In Lorentzian subintervals the leading skew-symmetric rotated generator gives bounded norm/inverse factors independent of k. Narrow strips around the Ω zeros have bounded coefficients and exponentially small-in-strip-size upper and inverse rate bounds. The coefficients do **not** require any extra exclusion around the bounce. Thus the previous whole-transfer proof applies directly, including the actual constraints:
    lim_(k→∞) k^-1 log||T_scalar|| = S=∫_(η_-)^(η_+) √(−Ω)dη .
At fixed Lorentzian endpoints with 𝓗≠0, conversion to the usual positive-frequency MS quadratures (√ω v,v'/√ω), ω=k√Ω, uses bounded leading and bounded inverse matrices in k: v=z(Ψ+𝓗δ/u) and v'=z'ℛ+P/z, with the stated c_k∝k^(3/2). Thus the scalar canonical Bogoliubov norm has the same positive exponent, and the same symplectic singular-value identity yields failure of finite-loss Sobolev evolution and ordinary endpoint Fock implementability on a spatial three-torus, for the chosen continuum Euclidean-band Cauchy propagation. Unlike a singular-v numerical extrapolation at 𝓗=0, this proof uses the exact regular original constraint degrees of freedom at every instant.

## 4. Scalar sharp prefactor through a regular dual variable in the central Euclidean interval

The physical continuation can also be checked by another regular chart, useful to obtain the leading factor of the Bogoliubov coefficient. Outside the bounce v satisfies v''+[Ωk²−z''/z]v=0, with smooth z''/z across each Ω zero (there 𝓗≠0). Thus near η_- and η_+ one uses the original canonical v with standard uniform simple-turning-point Airy analysis exactly as in deformed-tensor-regular-airy-prefactor.md. In the central Euclidean interval around 𝓗=0, instead set L=z'/z (simple pole −1/η+O(η)) and
    w=(v'−L v)/[k√(-Ω)] .
This is regular on the actual physical solutions because v'−L v=zℛ', with ℛ'=O(η) from the original constraints. In fact
    v'−L v = zℛ'=−a k² Ψ/(4πG u),
so w=−a k Ψ/[4πG u√(-Ω)]. The smooth physical pair ensures this w remains finite at η=0. Direct differentiation using the MS equation gives for u_d=(v'−L v)/k:
    u_d''−(Ω'/Ω)u_d'+[Ωk²+L'−L²−(Ω'/Ω)L]u_d=0.
The pole cancels in L'−L², and Ω'/Ω=O(η) at the symmetric massless bounce, so the displayed potential is smooth there. Substituting u_d=√(-Ω) w removes the first derivative and gives a normal form w''+[Ωk²+U_w(η)]w=0 with U_w smooth throughout any compact central interval bounded away from the Ω zeros. The transformation (v,v')→(u_d,u_d') has determinant Ω, and (u_d,u_d')→(w,w') has determinant 1/(-Ω), so (v,v')→(w,w') has determinant −1 on this interval. Thus its Wronskian reverses sign, modulus unchanged; canonical orientation can be restored by taking -w' as conjugate momentum. This sign is explicitly retained in the physical transfer.

For regular Lorentzian endpoint positive-frequency states use the single-turning-point uniform Airy theorem separately on the left and right, ending at fixed Euclidean points short of the bounce (as in the tensor proof with [DLMF §2.8(iii)](https://dlmf.nist.gov/2.8.iii)). Each dominant growing v amplitude there is e^(k I)/√[2k√(-Ω)] times a unit phase and (1+o(1)), with derivatives ±k√(-Ω)v. At fixed switching points away from η=0 and Ω=0, the dual w therefore has the same leading growing amplitude (with one sign for growth to the right, opposite sign for growth to the left), and corresponding derivative. The central w equation is uniformly in its real exponentially growing/decaying WKB domain with smooth coefficients and Ω<0 bounded away from zero. The ordinary non-turning-point Liouville–Green theorem gives its growing transfer to one fixed center point, extending the action integral to that point with coefficient (1+o(1)) from each side. At this common regular center point the two propagated left/right solutions have opposing logarithmic derivative signs; their Wronskian, by the same midpoint product argument as for the tensor, has magnitude exp(k S)[1+o(1)]. The anti-symplectic sign does not affect its modulus. Transfer back or compare directly to the unit endpoint MS Wronskian. Thus also for scalar positive-frequency endpoint normalization in actual massless effective deformed algebra one finds |β_k|=exp(k S)[1+o(1)] under this Cauchy prescription, not merely an exponential guess from a singular canonical variable.

This last prefactor uses the standard uniform Airy analytic theorem at fixed simple turning-point neighborhoods and ordinary uniformly nonzero real WKB interval between them. It supplements the previous log transfer proof, which required neither WKB nor a singular-variable transformation. The physical result is confined to the massless scalar background, nonzero k, the actual original anomaly-free effective equations, and smooth continuation of their regular scalar variables; it does not establish a globally preferred physical Cauchy prescription through the elliptic region or a UV claim for full LQG.

Proof status: stock DeformedScalarConstraintRegularity checks finite exact constraint cancellations, matter coefficient identity, canonical/dual determinant and trace algebra. Regular physical equations, phase regularity at Ω and 𝓗 zeros, cubic matching, norm exponent and Airy/Wronskian prefactor are analytical. No full build or singular mode integration.
