[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original scheme-B full noncompact geometry: genuinely coupled logarithmic-triad continuum channel with every inhomogeneous Fock mode

Primary original source arXiv:1006.2369v2 (2.2),(2.5)–(2.8),(2.11),(4.1)–(4.3). The preceding two true spectral channels used vacuum inputs and an anisotropy scaling suppressing the interaction. Here keep λθ finite while both angular labels and total volume are large. The exact full original operator converges in a geometrically prepared channel to a three-logarithmic-triad Wheeler–DeWitt-type constraint with **both actual positive free and pair interaction operators** acting on the full Fock space. This is a graph and resolvent limit of the genuine noncompact original Hamiltonian for every self-adjoint extension, not a frozen-geometry or truncated Fock model. The construction also gives a complete reference positive physical zero rigging and exact all-mode log-triad clock.

## 1. Genuine directional limit without angular character or inverse-triad suppression

In the positive rational ε=2 sector put m=v/2 odd, and choose X_j=2j. Define
```
x=log m−X_j, y=log λσ−X_j/2, z=log λδ−X_j/2,
r=x−y−z=log λθ, u=y, w=z.
```
All four variables here are geometric readouts of original labels in the preparation; the θ-triad r is not shifted by j. On any compact set of x,y,z, all three positive λ labels satisfy actual v=2m→∞ while λθ=e^r remains finite. Put aθ=2πγℓ_Pl² and P_*=(4πγ√Δ)^(2/3)ℓ_Pl². The original (2.2) gives |pθ|=P_* e^(2r) exactly.

For a smooth compactly supported amplitude f(x,y,z), use the volume sampling weight √(2/m) on each parity. Under exact ±2 v directional shifts the argument x changes by h_±=log(1±1/m); depending on direction, either no angular argument or the matching one y,z changes by the very same h_±. With the same source sign convention as the preceding directional packet,
```
(Θ_i f_sample)_m=(aθ/i)√(2m)
     [ f((x,y,z)+h_+ v_i)−f((x,y,z)+h_- v_i)],
v_θ=(1,0,0), v_σ=(1,1,0), v_δ=(1,0,1).
```
Since h_+−h_-=2/m+O(m^-3) and h_+²−h_-²=O(m^-3), Taylor with cubic remainder gives
```
Θθ→2aθ p_x, Θσ→2aθ(p_x+p_y), Θδ→2aθ(p_x+p_z),
```
where p_a=−i∂_a in indicated coordinates. The remainder on each sample is m^-5/2 times a smooth bounded profile in coordinates and 1/m. One more actual Θ (coefficient O(m)) applied even by crude bounded-difference estimate gives O(m^-3/2), tending to zero in the normalized counting norm on compact log support. Hence all six true ordered products in G have controlled convergence. With (r,u,w), determinant of the linear coordinate change is 1, and these three directions become simply 2aθ p_r, 2aθ p_u, 2aθ p_w. Define d=(2aθ)²/(8πG_Nγ²). The real homogeneous comparison is −d[p_r(p_u+p_w)+p_u p_w], not an elliptic volume approximation.

The **actual inverse triad** (4.3), squared to form R, has
```
R=2 λσ λδ (sqrt(v+1)−sqrt(v−1))² /sqrt(P_*)
  = (e^(-r)/sqrt(P_*))[1+O(v^-2)],
A=2πP_* e^(2r)=A_* e^(2r).
```
The R correction is a smooth even-order function of 1/v, with controlled derivatives on the compact support. Multiplying by it before directional differences does not disrupt the estimates: the leading source weight becomes the smooth amplitude e^-r f/sqrt(P_*), while the correction is a smooth m^-5/2 profile, whose first directional difference stays that order by the smooth neighboring argument estimate; the second shift also gives o(1) norm error. Since p_u+p_w preserves r, the original ordered expression R(Θσ+Θδ)²R has limiting coefficient R² times (2aθ)²(p_u+p_w)² without commuting arbitrary geometry operators at finite volume. Thus the genuinely coupled differential comparison on the full Fock Hilbert space F_bal is exactly
```
C_log = −d[p_r(p_u+p_w)+p_u p_w]
        + A_* e^(2r) H0
        + B_* e^(-2r) (p_u+p_w)² Hint,
B_*=(2aθ)²/(16πγ² P_*)>0.
```
Both Fock terms' coefficients are finite and nonzero for the regular transverse direction p_u+p_w≠0. The inverse-triad interaction has not been dropped, and the Fock Hilbert space is the true balanced original one.

## 2. Actual normalized angular continuum embeddings from the original rationals

We give the genuine discrete Hilbert approximants, including angular counting and boundary errors; a formal replacement of the topology of the original rationals by Lebesgue would be insufficient.

For j include all finitely many prime factors of volume-dependent shifts for m with |x|≤j and their two-step neighboring rows, and always primes 2,3. Call this finite set P_j. Represent angular rational λ as 2^k ∏_{p∈P_j\{2}}p^(n_p), k∈Z, and restrict exponents n_p∈[−M,M], leaving k unrestricted. For compact log-λ support this becomes a finite set. Its density in the real logarithm coordinate after centering is asymptotically
```
L=(2M+1)^(|P_j|−1)/log 2.
```
More precisely, for any interval of log length δ<log2 the number of such points divided by L differs from δ by at most C log2 D_M, uniformly in the interval's translate and in all other exponent values, where D_M→0 is the discrepancy of the sequence n_3 log3/log2 mod 1 over n_3∈[−M,M]. This follows from the irrationality of log3/log2 (prime factorization) and equidistribution, uniform for interval endpoints (partition the circle into a fine fixed mesh and then use convergence at mesh intervals). For every fixed other exponent choice and n3, k counts an integer in an interval of length δ/log2, and averaging n3 gives the stated uniform estimate. For bounded larger intervals subdivide into short ones. For a smooth compactly supported function of the log coordinate, normalized weighted sums thus converge to its Lebesgue integral by uniform subdivision, uniformly in the centering X_j/2. There is no dependence on a hypothetical dense continuous-spectrum projector of the rational counting operator.

To define bounded maps on all continuum L², choose a small δ_j→0, e.g. exp(−10(X_j+j)), and M_j so large that D_(M_j)≪δ_j/j. For each angular label satisfying the box, map a real-coordinate f to
```
(T_j f)(λ)=L_j^(-1/2) δ_j^(-1)
    ∫_(log λ−X_j/2−δ_j/2)^(log λ−X_j/2+δ_j/2) f(y)dy,
```
and zero off the box. Cauchy–Schwarz and the interval count give ||T_j||²≤1+o(1), uniformly on all L². For smooth compactly supported f its samples differ from point sampling by a uniformly O_f(δ_j) error times L_j^-1/2, with squared-count sum bounded by the interval density estimate; point-sample norms converge to Lebesgue by the preceding counts. Density gives asymptotic isometry on all L². Divide T_j by 1+o(1) if desired to be contractions exactly.

The actual rational translations shift the exponent box by integer translation vectors. For every row shift involved in the compact log-volume range at j, the fraction of exponents within its boundary thickness is at most C∑_{p≠2}|k_p|/M_j. On a bounded interval of real log support the unrestricted 2-exponent has uniformly bounded count for each other tuple; thus normalized squared norm of boundary errors from smooth amplitude samples is bounded by this proportion times a finite support-dependent constant. This estimate also holds after composition of the fixed finite two-shift words. Choose M_j even larger so the maximum square-root boundary proportion times the largest actual volume coefficient O(exp(2(X_j+j))) and the largest R² bound on |x|,|y|,|z|≤j tends to zero. This is always a finite requirement: the actual translations involve finitely many primes and fixed finite exponent shifts for that j, while M is unbounded. The equidistribution count requirement remains true for all sufficiently large M. Thus log-coordinate translations of the sampled function agree with actual rational-shifted samples up to graph-norm-negligible boundary errors. This explicitly keeps the original counting Hilbert structure.

For the volume use the contraction S_j from the preceding packet (cell averages on odd m, length log((m+1)/(m−1)), with x as above); it has graph-accurate smooth point sample √(2/m)f(x) plus m^-5/2 smooth profile. Tensor S_j, the two independent T_j and the identity on F_bal:
```
I_j = S_j ⊗ T_j ⊗ T_j ⊗ 1_F .
```
Use the coordinate change (r,u,w)↔(x,y,z) by unitary Jacobian 1 before this sampling. For a finite Fock occupation tensor with C_c∞ scalar dependence, I_j gives finite geometry support, so belongs to the original D0. Its norm tends to the continuum norm; its graph approximation can be checked with point samples: volume-cell corrections were controlled in §1, angular smoothing discrepancy O_f(δ_j) times actual coefficients O(exp(2(X_j+j))) and the smooth bounded compact-support A,R factors tends to zero by the chosen δ_j. Crucially when B acts it multiplies the unchanged exact Fock Hint vector on the finite occupation test, of finite norm including the infinite tail; similarly H0 acts exactly. We do not claim arbitrary sampled states have a bounded Fock dictionary independent of the core. Sampling the target differential expression with its finite Fock images uses the same norm estimates and needs no Fock cutoff.

Consequently for every finite-occupation smooth compactly supported continuum test f, and any actual self-adjoint extension C_ext of the original noncompact source,
```
||C_ext I_j f − I_j C_log f|| → 0.
```
All errors are genuine Hilbert norm errors in the original counting volume/angular × full Fock space. No q shrink or vacuum restriction is used. I_j f is weakly zero for compact geometry tests since actual volume m→∞; the angular samples also involve very large labels but no weak limiting claim about their individually continuous coordinates is necessary.

## 3. Real coupled reference: exact all-mode self-adjointness as a log-triad clock

Fourier transform u,w unitarily with real momenta s,t. Set S=s+t. For S≠0 the exact reference fibre on L²(dr;F_bal) is
```
C_(s,t) = i d S ∂_r + H_(s,t)(r),
H_(s,t)(r)= A_* e^(2r) H0 + B_* S² e^(-2r) Hint − d s t.
```
The measure-zero plane S=0 has no contribution to this reference Lebesgue direct integral. On every finite r interval and compact (s,t) away from S=0 the onsite Fock operator is self-adjoint on the common D(H0), by the exact original positive fibre squeeze proof. Its graph norm is locally uniformly equivalent to the H0 graph norm: the squeeze parameters (1/4)log(1+2 B_* S² e^(-4r)/(A_*m²)) and their inverse satisfy the same uniform high-mode and number estimates there. The map r↦H_(s,t)(r) is locally C^1 from this common graph domain to F_bal by the exact relative H0 estimate of Hint. The same statements apply to -(dS)^-1 H. Hence the standard common-domain time-dependent self-adjoint evolution theorem (Kato, locally equivalent graph norms, C^1 graph-bounded family) yields a unique strongly continuous unitary U_(s,t)(r,r0) preserving D(H0), differentiable there and solving
```
i ∂_r U_(s,t) = −(dS)^(-1) H_(s,t)(r) U_(s,t).
```
For clarity the relevant stability hypotheses hold because these are self-adjoint families, each graph norm equivalent uniformly on compact intervals, and the derivative H' is graph-bounded uniformly there; time-slicing estimates compare adjacent graph norms by 1+C|Δr| and give the standard finite-interval stability product bound. Fock pairing symmetry is maintained throughout. The finite-interval unitary solutions compose to every finite r because no singularity occurs at finite r for S≠0. Parameter dependence is measurable (indeed strong continuous locally away from S=0 by the corresponding product construction). The unbounded behavior as r→±∞ does not obstruct this all-finite-time propagator.

Multiplication by U_(s,t)(r,r0) is a unitary on the L²(dr) fibre. On smooth compact r vectors in D(H0) the exact gauge identity is
```
C_(s,t)(U g)=U i d S ∂_r g
```
by the above Schrödinger equation, so define the self-adjoint reference closure by this unitary direct integral of i d S ∂_r. This is no new operator: the following graph-core argument identifies it with the differential/Fock expression used in the limit. In the gauge representation, compact smooth scalar products in r and transverse momenta s,t with support away from S=0, tensored with finite Fock occupations, are a graph core of i d S ∂_r. This follows by spectral cutoffs in s,t and standard H¹(r) approximation, then Fock density. Their U transforms have finite r support, H0 graph square-integrability and L² r derivative by local uniform estimates. Project them onto finite Fock H0 energy ≤M, converging in all these norms including the r derivative. Since the expression is controlled by these norms on compact transverse sets, this convergence is in C_log graph norm. Scalar mollification in r,s,t of the finite-dimensional components preserves these graph norms and yields smooth compact Fourier-transverse tests. Their inverse transforms are smooth Schwartz in u,w with compact r support. Multiplying by smooth cutoffs in u,w tending to one approximates the expression in graph norm: the actual coefficients depend only on r and the transverse operator has at most two derivatives, so all cutoff commutator terms tend to zero by Schwartz estimates. Thus C_c∞(r,u,w) tensored with finite Fock vectors is a graph core. This is exactly the core used in the actual sampling convergence. The coupled reference is self-adjoint as an unambiguous closure of that Fock/differential core (no extension choice here).

## 4. Exact original infinite-volume spectral convergence with genuine coupling

For z nonreal and f in the above reference graph core use
```
||(C_ext−z)^(-1)I_j (C_log−z)f−I_j f||
  ≤ |Im z|^-1 ||I_j C_log f−C_ext I_j f||→0.
```
The ranges from this core are dense by self-adjointness. Uniform bound on the isometric-limit contractions I_j and the true full-source resolvent gives for every reference h,
```
||(C_ext−z)^(-1) I_j h− I_j (C_log−z)^(-1) h||→0,
```
uniformly over all source self-adjoint extensions. Continuous spectral calculus follows by the resolvent algebra; fixed-vector tightness extends to bounded spectral functions continuous on their support, including the exact lapse-time unitary evolution on bounded intervals. Sharp spectral windows with zero limiting endpoint masses follow by sandwich/strong norm estimates. In contrast to the previous geometric vacuum channels, the limiting reference here has nonzero true all-mode Fock coupling at finite r and no preferred vacuum input. Thus it is a rigorously prepared full coupled comparison channel of the original discrete operator, including its genuine quantum inhomogeneities.

## 5. True positive regular zero rigging and physical log-triad clock of this coupled channel

In the gauge representation Fourier-transform r, with k the momentum dual to r. The reference C acts by E=−d S k on the full Fock fibre. For compact transverse s,t tests away from S=0 and smooth compact k profiles, ordinary group averaging with the original lapse parameter gives exactly the positive physical pairing
```
2π∫ ds dt (d|S|)^(-1)
    〈g_hat(0,s,t), h_hat(0,s,t)〉_F.
```
All normalized approximate identities (sharp/Abel/Gaussian) give its density before the conventional 2π. This follows simply by changing variable E=−dS k; endpoint zero is regular for every selected S. Completion is genuinely the balanced entire Fock Hilbert integrated over transverse momenta with that positive measure. Physical wavefunctions use the exact original coupled comparison propagator
```
Ψ(r,s,t)=U_(s,t)(r,r0) Ψ(r0,s,t),
```
with positive norm independent of finite r. Here r is literally the log of the θ-triad label, not a guessed coordinate time. All finite mode observables and full Fock observables on their domains are represented by conjugation with this unitary. It is a first-order physical clock, not an effective Born–Oppenheimer freezing of geometry.

By §4, reference spectral-probe pairings are the prepared limits of the full actual source for every extension. For smooth compact k tests the actual double limit of normalized hard zero windows is the above positive density, and similarly Abel/Gaussian. Uniform extension independence permits diagonal sequences of true original preparations and shrinking resolution with the same Gram matrix on any finite test family. Normalize the actual sharp spectral projection to get actual original near-zero constraint states. This is a physically complete log-triad-clock rigging *in the proven continuum channel*, not a proof that a fixed normalizable original discrete probe has this density or a globally selected self-adjoint extension of the full discrete source.

## Scope

This closes an actual construction in the original all-mode nonuniform hybrid model: a full-source controlled large-volume/large-angular-label limit retaining both original Fock terms; rigorous self-adjoint coupled reference; exact positive physical zero shell and genuine log-θ-triad relational evolution. It is a geometric scaling channel with finite θ triad, not the original volume-clock recursion at finite labels, not the full fixed-geometry discrete rigging, and not uniqueness of source extension. All continuum coordinate changes and source constants are identified explicitly.

Lean boundary: SchemeBGowdyCoupledLogTriadLimit.lean checks the directional transformation, Lorentzian homogeneous form, directional invariance of r, inverse-free product, coupled fibre and clock gauge cancellation. The large counting-box/geometric graph convergence, source resolvent limit and all-mode self-adjoint propagator/rigging are analytic proofs, not asserted whole Lean verification.
