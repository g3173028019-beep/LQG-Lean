[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original unmodified ordinary spectral averaging across actual zero eigenparameters of the SAME sign as the exterior pencil, uniformly during UV removal

This joins the actual full scheme-A finite-defect pencil and actual compact eigenstate domain theorem. If at a genuine transverse s_0>0 the pencil slope Q_s0=H_A/s_0²−D_0 is strictly positive on its entire true zero eigenspace (allowing an absent zero space), then the **unmodified** original scheme-A operator has uniform transverse spectral averaging on a whole interval containing s_0, at zero and nearby energies. In particular the ordinary unweighted smooth transverse/clock probes crossing that actual exceptional point have finite physical density, with arbitrary simultaneous original cutoff/window removal. No assumption that the true cutoff's own zero parameters coincide with the full ones is made. This covers actual same-exterior-sign zero eigenparameters globally, not just the small-s interval. Opposite-sign or neutral threshold kernels are not covered by this proof.

## 1. Exact source and limiting graph

Use the already established original full K_s=sT+H_A+s²D_0 and its genuine self-adjoint closure, and the actual original K_(s,M) keeping all free Fock spectators. Fix s_0 real nonzero; suppose the true finite-multiplicity kernel of K_s0 either vanishes or has strictly positive Q_s0 quadratic form for every nonzero vector in it. The finite-multiplicity theorem gives a positive gap of that restricted finite-dimensional form, even if it is not definite on any neighborhood in the full Hilbert space. We will use only its value on actual eigenvectors and their previous true separated graph domains.

Use the original two-region diagonal rescaling W(z) and finite defect P_bad of `notes/phenomenology/scheme-a-gowdy-large-transverse-finite-defect.md`: W_n=z^-1 for n<=N and z^-1/2 otherwise, with branch analytic near s_0. On the increasing actual finite-volume/finite-occupation core proof compressions including the fixed P_bad, let the genuine unmodified matrix be

    L_j(z;y,epsilon)
       = W(z)[z T + H_A + z² D_(0,M) + y I − i epsilon I] W(z),

with true original compressed entries. The index j will refer to arbitrary sequences of these real physical cutoff/core approximations. The earlier concrete coefficient calculation on a compact positive range with 0<v=Im z<Re z/2 gives

    Im L_j <= − c v I − c' epsilon I + C v P_bad.

It holds uniformly at |y| small, all actual cutoffs and large compressions, including uncut D_0 if selected. This is the actual high/low row estimate, negative high-site margin and finite positive defect. No correction is added to L in this proof. The bounded rescaling W and its genuine derivatives on this compact positive complex region have fixed norms.

At real s_0,y=epsilon=0, L_0=W(s_0) K_s0 W(s_0) is selfadjoint on the appropriate congruence domain (bounded positive W with bounded inverse, and actual selfadjoint K_s0). Its finite source core is graph dense because W and its inverse preserve the true finite core. The actual strong convergence on this core of L_j(z_j;y_j,epsilon_j) and its adjoint to L_0 whenever z_j→s_0,y_j→0,epsilon_j→0 and M_j/core sizes→infty follows directly by the genuine polynomial source coefficients, bounded analytic W, and earlier exact core convergence of original all-mode interaction tail. This does not assume equality of arbitrary full source domains between nearby transverse values.

## 2. Uniform invertibility in a genuine upper-half neighborhood without the finite defect correction

Claim: for all sufficiently near real s_0 with v>=0, |y| sufficiently small, epsilon>0 sufficiently small, all sufficiently large actual UV cutoffs and finite core compressions, including the full-source choice where indicated, there is a uniform lower bound

    ||L_j(z;y,epsilon) f|| >= c_*(v+epsilon) ||f||,

on the finite proof space. At least for the finite spaces this directly gives the inverse bound. The full operator will be returned by real-axis strong resolvent convergence; no complex-domain closure is presumed.

If the claim were false, choose successively smaller neighborhoods of (s_0,0,0), larger UV/core sizes, and normalized actual finite vectors u_j with

    ||L_j u_j||/(v_j+epsilon_j) -> 0.

If v_j=0 the true real congruence of a selfadjoint finite matrix at i epsilon_j gives the desired lower bound immediately. Otherwise the previous imaginary estimate implies epsilon_j/v_j stays bounded: divide the norm-small imaginary form by v_j+epsilon_j, and use ||P_bad u_j||<=1. Consequently ||L_j u_j||/v_j→0. Extract a subsequence so epsilon_j/v_j→kappa>=0. The same imaginary inequality now implies the finite P_bad readout has squared norm bounded below by a positive constant. Pass to a weak Hilbert limit u_j ⇀ u; finite rank gives strong P_bad projection convergence, so u≠0. Pair the actual small source action with every fixed original finite test (eventually in the proof compression); the actual adjoint-core convergence gives u∈ker L_0*=ker L_0. Thus psi=W(s_0)u is a nonzero genuine K_s0 zero eigenvector. If the kernel were absent we already have a contradiction.

Use now the actual positive operator on the finite space

    G_j = − Im L_j /v_j + C P_bad >= c I.

On every fixed finite source vector its strong limit is the genuine expression

    G = − L'_0 + kappa W(s_0)² + C P_bad ,

where L'_0 is the true derivative in the real transverse s of W(s)K_s W(s) at s_0. Indeed the holomorphic part divided imaginary difference is its ordinary first derivative by analyticity, including the exact real y_j term whose derivative tends to zero; the Abel damping contributes (epsilon_j/v_j) Re W(z_j)². All factors have genuine strong core limits even with the arbitrary simultaneous true cutoff, because the source D_(0,M) converges on that core and the bounded W(s) and its derivatives preserve it. We only use G as an expression on the core and on the known separately localized eigenstate u, not an independently chosen full-domain extension.

For each fixed original finite f, positivity of G_j gives the exact variational inequality

    <u_j,G_j u_j> >= 2 Re<u_j,G_j f> − <f,G_j f>.

Passing to the liminf and using weak vector convergence and the actual strong G_j f convergence yields the corresponding lower bound with u,G. The true eigenstate psi has all polynomial volume and associated Fock graph moments from the existing uniform eigenstate theorem. Therefore u=W(s_0)^(-1) psi has the finite-separated-moment domains of T,H_A,D_0 and of their bounded two-region rescalings and finite shifts. It has true finite-core approximants in G-action graph norm (ordinary finite n and H0 cuts on those established graph moments, including actual Hint by its H0 graph bound). Thus the last lower bound can be evaluated with f tending to u in that true graph norm, giving

    liminf_j <u_j,G_j u_j> >=
             −<u,L'_0 u> + kappa ||W(s_0)u||² + C||P_bad u||².

On the other hand ||L_j u_j||/v_j→0, so the left side has actual limit C||P_bad u||² by finite P_bad convergence.

Finally evaluate the genuine derivative expectation on u. Since K_s0 psi=0, both terms differentiating the exterior W factors have zero quadratic form. This is legitimate on the actual separated eigenstate domains (W' and W preserve the finite shifts and volume moments). Hence

    <u,L'_0 u> = <psi,K'_s0 psi>
              = −s_0 <psi,Q_s0 psi> <0.

The last relation is the exact original quadratic transverse pencil at its true zero, not an eigenbranch derivative: combine K_s0 psi=0 with K'_s0=T+2s_0 D_0. Thus the liminf just obtained is strictly larger than C||P_bad u||², because kappa>=0. Contradiction. This proves the uniform lower norm bound on some actual upper-half neighborhood. The argument also works if the fibre is atom-free at s_0. It distinguishes the sign: if Q_s0 were negative on a weak kernel limit, the indicated strict contradiction is unavailable, and no extension of the claim to that case is made.

This bound is uniform in the original finite-mode cutoff and proof compression once sufficiently large. It establishes that no small complex denominator singularity can leak in through an actual eigenstate of the same sign as the exterior imaginary form, including the original UV cutoff's potentially moved real threshold roots. The linear inverse slope need not be computed by analytic continuation.

## 3. Harmonic transverse averaging for the uncorrected original inverse, even though its complex imaginary part need not be positive

The new estimate supplies holomorphic finite L_j(z;y,epsilon)^(-1), uniformly bounded by C/(v+epsilon), on an upper half-disc with fixed real diameter inside the neighborhood just proved. We cannot invoke the corrected pencil's complex Herglotz positivity for this UNmodified inverse: its imaginary part may have either sign inside the disc. Instead use its genuine sign on the real diameter and the controlled arc harmonic measure.

For a fixed Hilbert probe f (compressed to the finite core), let h_j(z)=Im<f,L_j(z)^(-1) f>, a harmonic function. At real s, W(s) is selfadjoint positive, and the genuine inverse is W(s)^(-1) (K_(s,M)+y−i epsilon)^(-1) W(s)^(-1). Its imaginary part is therefore nonnegative for every f on the diameter exactly. At a fixed interior reference z_ref, |h_j|<=C||f||² by the inverse bound. On the semi-circular arc the absolute value is bounded by C||f||²/(v+epsilon).

Let the diameter be (a,b), center m and radius R>0, and parametrize the upper arc by z=m+R exp(i theta), 0<=theta<=pi. The conformal map g(z)=((z-a)/(b-z))² takes the half-disc to the upper half-plane, the real diameter to the positive real axis and this arc to −cot²(theta/2). The harmonic-measure density of the arc at z_ref equals the usual half-plane Poisson kernel at g(z_ref) times the absolute derivative of that real arc mapping. Near theta=0 the Poisson kernel is O(theta^4) since g~−4/theta², while the derivative is O(theta^-3). Near theta=pi the mapped value is O((pi-theta)²) and the derivative is O(pi-theta). On any closed interior theta interval everything is bounded. Thus the arc harmonic-measure density is at most C sin(theta). Since v=R sin(theta), its integral of |h_j| is uniformly <=C||f||² independent of epsilon. This explicitly controls any negative complex-arc contribution.

The harmonic mean-value formula for the bounded (for each fixed epsilon) continuous inverse matrix on the closure of the disc now implies that the NONNEGATIVE real-diameter integral of h_j against harmonic measure is <=C||f||² (absolute reference value plus the bounded arc contribution). The diameter harmonic-measure density is bounded below on any compact inner interval J_0 about s_0. Therefore

    integral_(J_0) h_j(s) ds <= C||f||².

Remove the real W(s) congruence: W(s)f=s^-1 P_low f+s^-1/2(1−P_low)f, two fixed vectors times uniformly bounded scalar functions, so positive Cauchy and the estimate for each fixed vector give

    integral_(J_0) <f,r_epsilon(K_(s,M)+y) f> ds <= C||f||².

The actual bounded-resolvent common-core passage at real s and fixed epsilon removes the finite proof compression for every sufficiently large actual M and the full operator. The constants survive by positivity or dominated convergence. Larger epsilon are trivially bounded by 1/(pi epsilon) on the compact interval, so the needed uniform spectral average at small y holds for the whole true family. No sign assumption on the corrected or uncorrected individual continuous spectral density was needed.

## 4. Original ordinary physical clock and simultaneous UV near this true exceptional point

For arbitrary ordinary compact smooth transverse/clock tensor probes supported in J_0, including those crossing s_0 without a supplied flux factor, the true spectral average just proved gives the actual small-clock zero/near-zero energy readout O(delta) uniformly in epsilon and M, by integrating the genuine ordinary D variable |D|<=delta as in the earlier small-s physical proof. Here the shift y=D²/(2 gamma²)−E remains in the required small neighborhood when D, total energy E are close to zero. Away from D=0 the previous exact coarea bounded multiplier argument and common-core true cutoff convergence apply on the remaining compact clock support. Thus the genuine ordinary local zero coarea and density continuity across this same-sign exceptional neighborhood follow, including arbitrary simultaneous UV/window order for the SAME fixed ordinary probes. If local physical trace detectors of the full balanced Fock fibre are needed, the preceding original local trace recurrence with the true integrated spectral average can be used exactly as in the small-s ordinary theorem (no new pointwise LAP at the exceptional s_0 is asserted here).

The pointwise original positive spectral atoms at the exceptional s_0 do not disappear on that individual fibre; their parameter contribution is null by the previous global result. The present uniform integrated density method handles arbitrarily moving true cutoff roots without separately following eigenbranches, under the strict positive Q_s0 condition on the actual zero eigenspace. Opposite-sign negative Q_s0 eigenspaces and neutral directions are explicitly not covered; the genuine conditional neutral second-order Feshbach obstruction remains separate. This is an actual same-sign local ordinary spectral-average theorem, not an assertion of global ordinary finite readouts for all HLL/Gowdy probes or of point-spectrum absence.

**Verification boundary.** Lean checks the strict-slope quadratic contradiction arithmetic. The exact finite-source pencil imaginary estimate is reused from the earlier actual source derivation. The weak-limit/positive-form argument with genuine graph core, harmonic rectangle/half-disc estimates and physical coarea consequences are analytic proofs on the actual operator.
