[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual shrinking negative spectral windows carry a geometric tower of weights

The [signed shallow threshold tangent](lqc-shallow-signed-threshold-tangents-and-log-rigging.md) found negative rescaled point masses, while warning that these need not be exact finite-energy eigenvalues. We can locate their **actual full-line spectral weight inside windows whose *relative* energy width itself tends to zero at a known power**, not just fixed-width tangent neighborhoods. This uses the same original coupled constraint and the same fixed compact-clock source k in its fixed chosen A_∞. It requires no pure point assumption for the negative spectrum.

Retain one genuine shallow cavity mode ν=jπ/atanh(a/c)>0 and normalized current κ>0. Let θ₀=arg[Γ(iν)/Γ(−iν)]+2ν log 2, and choose the sequence

    r_l=exp[(θ₀−2πl)/ν]→0,              l→+∞.

Hence e^{iθ_{r_l}}=1. The previous tangent measure along this sequence has its nearest designated negative pole at rescaled E=−1. Its positive spectral mass in physical units is 2κ r_l/ν to leading order. The new sharper result, for the actual original PVM μ_k of A_∞, is

    μ_k([−r_l−r_l^(1+1/20),−r_l+r_l^(1+1/20)])
         = (2κ/ν) r_l + O(r_l^(1+1/40) (1+|log r_l|)^p)

for some fixed finite p. The windows are genuinely disjoint for large l and geometrically spaced; their half-width divided by |−r_l| tends to zero. The source and domain are unchanged throughout.

## Uniform nonreal-energy matching approaching a negative pole

Set z=r_l(−1+i h), with h>0 small; we will use h=r_l^(3/40) and h=r_l^(1/40). This is a limiting approach to the negative real side which was **not** covered solely by the previous fixed-complex-ray tangent argument. The genuine radial Bessel trial uses w_z=√(−z)=μ√(1−ih), μ=√r_l. In a fixed small upper-half neighborhood of −1 for z/r_l, Re(w_z/μ) stays uniformly positive and all differentiated Bessel bounds used in the [true soft-wall matched threshold proof](lqc-shallow-fixed-domain-log-periodic-zero-spectrum.md) have uniform constants: the argument of the Bessel radial decay is now near the positive real axis, not crossing a connection cut. The unnormalized actual trial residual remains

    ||(C*−z) ψ_raw||_H ≤ C μ^(6/5)(1+|log μ|)^p,

from T_m=μ^(−4/5), genuine first soft-wall displacement and the same original number norm. The required normalization by the coefficient of the real nonmatched quadrature V becomes singular at the approaching pole, and is treated explicitly. The radial coefficient ratio on this geometric sequence is

    R_h = (1−ih)^−iν = 1−ν h+O(h²).

Its companion coefficient has modulus bounded above and below independently of r_l,h, whereas |1−R_h| is comparable to h. Thus the trial with right trace V+λ_h U, λ_h=i(1+R_h)/(1−R_h), has *normalized* residual at most C μ^(6/5) h^−1 log^p. Its difference from v+λ_h w is still in the original minimal graph, exactly as in the fixed-ray proof; normalizing does not change that membership.

We also quantify the true defect norm as the imaginary height shrinks. The earlier actual linear spectral mass bound μ_k([-s,s])≤C s gives

    ||R_∞(z) k||²
      = ∫ |E−z|⁻² dμ_k(E) ≤ C/(r_l h²).

On |E|≤3r_l use mass O(r_l) and denominator at least r_l²h². Outside use doubled annuli where |E−z|≥C|E|, until a fixed original radius; their geometric sum contributes O(1/r_l), and the remaining finite total contributes O(1). The same bound holds at conjugate z. Hence g_conj(z)=v−R_∞(conj z)(k−conj z v) has norm O(1/(μ h)); the extra term is at most |z|/Im z ||v||=O(1/h). The rank-one graph identity, retaining the same true source and reference, now yields

    |m(z)−κλ_h| ≤ C r_l^(1/10) h^−2 (1+|log r_l|)^p.

This is a genuinely uniform error estimate near the approaching negative pole. The source's actual resolvent obeys <k,R_∞(z)k>=<v,k>+m(z)+O(μ/h), from the exact earlier b_k formula and the same estimates. Finally λ_h=i 2/(ν h)+O(1). Multiplying by h gives the physically measured positive Lorentzian response

    h Im<k,R_∞(−r_l+i r_l h)k>
       = 2κ/ν
         + O(h + r_l^(1/10) h^−1 (1+|log r_l|)^p + μ).

This controls both chosen heights with error O(r_l^(1/40) log^p). No approximation of a single eigenfunction by a finite-volume truncation enters.

## Two test heights squeeze the exact spectral projection

Define the actual rescaled signed measure σ_l=r_l^−1 μ_k(r_l dE). The preceding quantity is exactly

    J_l(h)= ∫ h²/[(E+1)²+h²] dσ_l(E).

Set h_small=r_l^(3/40), δ=r_l^(1/20), h_large=r_l^(1/40), so h_small≪δ≪h_large. On the outside of B_δ=[−1−δ,−1+δ] within |E|≤3, the small-height kernel is at most (h_small/δ)², and σ_l([-3,3])≤C. The farther tail contributes O(h_small²) by doubled annuli and the original finite total measure away from zero. Since the kernel is always ≤1,

    σ_l(B_δ) ≥ J_l(h_small)−C[(h_small/δ)²+h_small²].

Conversely the large-height kernel on B_δ is at least 1/[1+(δ/h_large)²], so positivity gives

    σ_l(B_δ) ≤ [1+(δ/h_large)²] J_l(h_large).

Both relative squared ratios are exactly r_l^(1/20). Inserting the quantitative true resolvent estimate squeezes σ_l(B_δ)=2κ/ν+O(r_l^(1/40)log^p), proving the genuine window formula after undoing the rescaling.

This is stronger than a signed tangent atom along a fixed rescaled resolution. It shows that the actual reference spectral measure has a sequence of negative peaks with predetermined geometric centers, weights of order r_l and relative widths at most r_l^(1/20). The result follows from actual positive spectral projections of the original infinite-volume self-adjoint constraint. It is deliberately not labeled an exact negative eigenvalue or a theorem about the full negative spectral type. The fixed-domain ordinary bare threshold nonconvergence, and its positive natural log-resolution prescription, are compatible with these increasingly narrow measured peaks.

Lean 4.37.1 LQCExponentialShallowNarrowNegativeSpectralTower.lean checks the power separation, two Lorentzian width ratios, pole scaling and sandwich normalization. Original complex-energy soft-wall matching, spectral norm bounds and projection concentration are analytic.
