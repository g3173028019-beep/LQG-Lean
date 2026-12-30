[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ordinary smooth Kasner vacuum: exact positive lattice dust bias and arbitrarily small positive-mass true Gaussian/Brown propagation

The previously proved actual vacuum GR limit through small positive Gaussian dust used a density margin beating the general normalized stencil error. In the **genuine homogeneous diagonal invariant sector of the original HLL graph**, a stronger vacuum comparison is possible for both Gaussian and Brown clocks. Its actual local energy signs are protected exactly by symmetry and total Hamiltonian conservation even when the physical mass is smaller than any regulator power. In particular a direct regular nonflat Kasner vacuum sample itself has a strictly positive O(μ²) total lattice dust mass bias, arising from the true original mixed Lorentzian clover cosines, not an imposed matter perturbation. This is the ordinary all-plus smooth SU(2) branch, distinct from the earlier center-rough exotic non-GR Kasner-like branch.

## Exact original homogeneous Hamiltonian and true vacuum sampling

Use a periodic n³ graph with physical mesh μ=1/n in a marked unit torus. Take Λ=0 and constant diagonal source fluxes/areas and same-axis link holonomies for the entire graph. By the original proper spatial/internal half-turns and translations this is a genuine invariant fixed locus; Gauss is EXACT and every local vector density is EXACTLY zero. The original finite Hamiltonian reduction already derived from both global K insertions in canonical-dust-positive-lambda-shape-floquet.md is, in its true normalization e=κ M/(6n³),

    e = (1/(3B V)) Σ_{i<j} p_i p_j [ (1+B) u_i u_j − B s_i s_j ],
    u_i=s_i(c_j+c_k)/2,     s_i=sin b_i, c_i=cos b_i,
    V=√(p₁p₂p₃),     B=β².

Here p_i are actual PHYSICAL link face areas, b_i are actual ordinary link angles, and i,j,k are distinct. This exact signed ordinary scalar is positive on the physical branch of interest. It is the original un-improved HLL finite word reduction with mixed neighbor cosines, not a product of two independently chosen Bianchi holonomy factors. No center twist is introduced. Every local e_v equals e by translation symmetry and the original clocks coincide wherever this signed e is strictly positive.

Take a genuine nonflat vacuum Kasner continuum slice at proper time τ₀>0, using freely fixed initial directional coordinate rescalings so the physical metric is the unit diagonal at that slice. Let H_i be its real mixed directional expansion eigenvalues (in the stated physical sign convention). They obey

    Σ_{i<j} H_i H_j=0,      θ=Σ H_i ≠0,
    H₁H₂H₃ ≠0 for the nonflat Kasner case.

Sample EXACTLY p_i=μ² and b_i=β μ H_i at launch, corresponding to the smooth physical connection of that vacuum slice, with no continuum dust added. The true AL initial volume is exactly one and Gauss exactly zero. Expand the actual u_i and sine factors, not a substitute stencil:

    u_i=b_i[1−b_i²/6−(b_j²+b_k²)/4]+O(μ⁵),
    (1+B)u_i u_j−B s_i s_j
      = b_i b_j [1−(b_i²+b_j²)/6
                       −(1+B)(b_i²+b_j²+2b_k²)/4]+O(μ⁶).

Let Q=Σ_{i<j} b_i b_j(b_i²+b_j²) and R=b₁ b₂ b₃(b₁+b₂+b₃). The elementary identity Q+R=(Σ b_i b_j)(Σ b_i²) gives Q=−R on the sampled exact vacuum. Thus the entire quadratic part vanishes, and the quartic sum of the original bracket is

    −Q/6−(1+B)(Q+2R)/4 = −(1+3B)R/12.

For any nonflat Kasner vacuum R<0: in the expanding case two eigenvalues a,b positive and c=−ab/(a+b)<0, with θ=(a²+ab+b²)/(a+b)>0, so their product times trace is negative; simultaneously reversing all signs preserves this quartic sign. The possible cases with a zero eigenvalue reduce to the flat special Kasner exponents and are excluded here. It follows that every directly sampled nonflat smooth Kasner slice has strict positive original signed scalar for sufficiently small μ. Since p_i p_j/V=μ and n³=μ^-3, the actual total physical dust mass is

    M_sample(μ) = μ² [−B(1+3B)/(6κ)] H₁H₂H₃ θ + O(μ⁴)>0.      (1)

For the actual nonflat exponents (−1/3,2/3,2/3) at τ₀ this equals μ² times (2B(1+3B)/(81κ τ₀⁴)) plus O(μ⁴). The sign and exact coefficient rely on the mixed-neighbor cosine terms in the ORIGINAL Lorentzian word. It is a real regulator dust-mass bias for the direct vacuum samples; no continuum physical dust tensor was added to derive it.

## Both actual physical clocks propagate the smooth vacuum limit

The signed homogeneous finite Hamiltonian is analytic in the ordinary small-angle normalized variables, with all p_i/μ² bounded away from zero on a compact classical Kasner interval not reaching its singularity. After the physical symplectic/cell scaling, its normalized total signed generator has C² convergence with error O(μ²) to the exact ADM zero-Λ homogeneous scalar (the standard finite Taylor expansion of the displayed true expression). Its true classical normal time evolution therefore converges by ordinary finite-dimensional Grönwall to genuine vacuum Kasner over a fixed physically nonzero compact proper-time interval. This convergence uses the signed Hamiltonian through the zero continuum scalar, so it does not require an a priori positive matter margin independent of μ. BUT at finite μ the physical root may only be identified with the signed flow after sign protection. Here homogeneity gives that protection EXACTLY: the invariant homogeneous vector vanishes at all times, the signed total e is conserved, and each identical local e_v equals the same conserved positive e because the full lattice is exactly translation invariant. By (1) every local e_v is positive at initial and later times. The positive scalar branch persists across the regular classical interval, so the actual Brown AND Gaussian positive roots both equal the signed homogeneous flow there. No numerical sign correction, continuum vacuum dust clock at zero, or generic Brown analytic stability is assumed. The true smooth ordinary Kasner volume and directional expansion ratios are recovered dynamically in both clocks, not only at a matching initial slice.

## Tune ACTUAL positive mass arbitrarily below the direct-sampling μ² bias

The positive regulator residue of (1) is not a fundamental minimum allowable vacuum-approximating physical mass; it is a property of that literal uncorrected vacuum sample. On this homogeneous exact constraint symmetry sector we can do better than the generic dust reserve condition. Keep the initial physical flux exactly p_i=μ² and hence initial physical volume exactly one and Gauss exactly zero. Replace the three expansion eigenvalues used in b_i by H_i+δ. Let the actual true normalized homogeneous signed energy be M_μ(δ), analytic near δ=0. At μ=0 its leading continuum scalar total is proportional to Σ_(i<j)(H_i+δ)(H_j+δ)=2δθ+3δ², with the correct nonzero physical derivative (4θ/κ) in the chosen total-mass normalization. (Using the alternative gE scalar convention simply changes the common normalization, not the nonzero sign.) Thus by the regular exact implicit inversion, for ANY prescribed positive M_target(μ)→0 we can choose δ_μ=O(μ²+M_target) such that

    M_μ(δ_μ)=M_target(μ)>0.

This uses the true finite graph signed expression; if the desired mass is smaller than the direct sample residue then the correction has opposite sign to θ and the **continuum scalar of the corrected launch** can be small negative, even though the ACTUAL discrete positive physical matter branch is strictly positive. We therefore do not mislabel it as direct sampling of a strictly positive continuum dust solution at each μ. Its continuum limit is nevertheless the EXACT vacuum data, with a permitted vanishing regulator-dependent adjustment of the initial extrinsic geometry. Most importantly once the actual finite original mass is calibrated, its local positivity remains EXACT for both clocks over the entire homogeneous regular proper-time interval by the preserved symmetry and signed Hamiltonian conservation. There is no need for M_target≫μ² or even a polynomial lower bound on it. Standard continuous dependence of the original signed homogeneous vector field in the same regular volume region now gives the genuine vacuum Kasner evolution at fixed initial physical volume and arbitrarily rapidly vanishing strict finite-mesh physical mass. This is much stronger than a short-time jet statement and differs from the previous generic regular nonuniform Gaussian construction, where a positive continuum density margin beating lattice errors was used to protect every LOCAL sign. Homogeneous local energy conservation removes that particular restriction, not the generic off-axis Brown instability.

## Actual positive quantum mass bands and finite proper-time geometry

At each finite μ and each specified M_target(μ)>0 the actual homogeneous classical tube is regular for BOTH original positive-root clock generators, with actual site masses positive (possibly exceedingly small but finite) and nonzero volume. The original fixed-graph regular-root quantum localization can therefore be used with h sufficiently small at that graph to resolve its full positive mass margin and desired physical geometric readouts. The normalized total true classical E center is M_target(μ); choose h so the actual energy state residual is o(M_target(μ)). Filter the launch once into the true original total positive spectral interval [M_target/2,2 M_target], normalized separately for either quantum Hamiltonian if comparing them. The norm difference tends to zero, and the actual free unitary preserves this strict positive band for all real times. The classical trajectory norm localization supplies the genuine metric/volume/extrinsic readouts after the fixed finite physical duration; for the shrinking-mass sequence the state remains arbitrarily close in those readouts to actual vacuum Kasner while remaining wholly in a positive physical energy band at every finite regulator. If M_target decays faster than polynomial, only the safe fixed-graph diagonal h choice is asserted, not the earlier conservative polynomial-margin sufficient scale. In the direct sample case (1) the local physical margin is of order μ⁵, still polynomial, so a sufficiently enlarged quantitative stretched-exponential h hierarchy is available.

This is a strict positive **ordinary smooth-branch Brown AND Gaussian** vacuum dynamical result, at fixed initial physical volume and arbitrarily small actual dust mass. It distinguishes genuine vacuum GR at the original homogeneous small-holonomy branch from the distinct previously studied center-rough Kasner-like non-GR branch. It does not infer smoothing of generic inhomogeneous Brown dynamics, sign-invariant local masses away from the homogeneous sector, exact zero-mass clock evolution, or fixed physical ħ deterministic local continuum.

**Proof scope:** stock Lean checks the actual mixed-cosine quartic cancellation on the Kasner vacuum quadratic surface, nonzero positive residue, total-cell scaling and homogeneous local sign protection. The genuine homogeneous original Hamiltonian derivation, smooth signed flow convergence, exact mass inverse calibration and original positive-root spectral/propagation arguments are analytic above.
