[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual full all-direction Maxwell particle-number density on the near-isotropic LQC bounce: exact leading production coefficient and Weyl-anomaly connection

This completes the frequency-integral gap explicitly left in bianchi-all-direction-maxwell.md. Retain its true physical two-component Maxwell problem, derived by exact Gauss elimination and orientation-preserving canonical screen transport on the actual global small-trace-free-anisotropy massless Bianchi-I improved dynamics of [Wilson–Ewing, 1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq.36, as previously constructed. Ordinary minimal source-free Maxwell theory is conformally invariant but the actual anisotropic conformal metric produces real photons. We now prove integrability of the complete three-dimensional momentum occupation density, including both infrared and ultraviolet tails, and compute its exact leading coefficient for small physical anisotropy. This is an in/out number density in the homogeneous continuum (or finite nonzero-mode sum on a compact torus), not a claim of globally unitary equivalence of translation-invariant vacua on infinite coordinate volume, nor an assumed backreacted equation.

## 1. Uniform derivative bounds of the actual physical mode system to all orders

As derived in the preceding note, for every direction n the true mode variable χ satisfies
    χ̈+[k²I−V]χ=0, V=Ż+Z²,
with direction-dependent optical time τ=∫P(t)dt, P(t)=√Σ n_i²/a_i², Z=ĖE^-1 real symmetric tracefree, and N=E^T E=(K/k)(U^T D U)^-1 positive determinant one. All dots here are optical derivatives. We proved global uniform first derivative bounds for small q_i=ε d_i, Σd_i=0. The same actual background phase/volume asymptotic expansions yield for each integer j≥1
    |∂_t^j β_i|≤C_j |ε|(1+|t|)^(-j).
This follows by differentiating the analytic small-y Hamiltonian end expansions (for H_i and its higher derivatives) and subtracting the isotropic identical directional means; all coefficients smoothly depend on the small offsets. On interior compact intervals smooth ODE dependence supplies the same estimates with adjusted constants. There is no assumption of compact anisotropy support. The logarithmic derivatives of the positive weighted sum defining P give |∂_t^j P|/P≤C_j (1+|t|)^(-j) uniformly in direction: each summand obeys that relative estimate, and the square-root derivative follows by induction on the positive sum. Since all actual Kasner exponents lie in a common compact subinterval of (0,1), (1+|t|)P(t) is comparable to 1+|τ| uniformly in direction and small ε, as proved previously. Applying ∂τ=P^-1 ∂t recursively therefore gives
    |∂_τ^j β_i|≤C_j |ε|(1+|τ|)^(-j).
The constants are uniform even as a direction approaches a principal axis; the possible change of the dominant tail power does not enter the estimates.

For completeness one must control derivatives of E in its potentially badly conditioned coordinate basis. Use relative matrix derivatives instead. C=U^T D U, D=diag(e^(2β_i)). Its relative j-th derivative C^-1/2 C^(j) C^-1/2 is bounded by C_j |ε|(1+|τ|)^(-j) for j≥1 from the compressed diagonal relative derivative bound of D; the latter follows directly by differentiation of exp(2β_i). Relative j-th derivatives of C^-1 obey analogous bounds, by repeated inverse differentiation and rewriting each product with adjacent C^1/2 and C^-1/2 factors. The positive scalar K/k obeys the same relative derivative estimates from n^T D^-1 n. Thus for the physical action weight N, each relative R_j=E^-T N^(j) E^-1 has bound C_j|ε|(1+|τ|)^(-j) (only an orthogonal conjugation distinguishes this relative norm from positive-root relative normalization). Since Z is symmetric and Ṅ=2E^T Z E, R₁=2Z, and
    R_j′=R_(j+1)−Z R_j−R_j Z.
Induction now proves, uniformly in direction,
    ||Z^(j)||≤C_j|ε|(1+|τ|)^(-j-1), j≥0,
    ||V^(j)||≤C_j|ε|(1+|τ|)^(-j-2), j≥0 .
This proves all-order short-range smoothness of the genuine optical matrix potential without an unbounded coordinate frame norm.

## 2. Uniform infrared estimate with explicit small-anisotropy factor

For each k>0 the incoming normalized matrix W(τ,k) has past asymptotic e^(−ikτ)I (a common 1/√(2k) normalization does not affect the matrices α,β). For 0<k≤k₀ take T=1/k sufficiently large. On the left tail τ≤−T,
    (1/k)∫_−∞^-T ||V|| dτ ≤ C|ε|
by the true inverse-square bound above. The exact retarded sine-kernel Volterra equation and derivative with cosine kernel give W(−T)=e^(ikT)I+O(|ε|), W′(−T)=−ik e^(ikT)I+O(k|ε|), uniformly in n,k. These follow from the same factorial/Grönwall bound on the tail, not a small imaginary-time WKB assumption.

Use the exact supersymmetric radial first-order reduction, now with matrices,
    C_f=(W′−ZW)/(−ik),
    p=(W+C_f)/2, q=(W−C_f)/2,
    P_f=e^(ikτ)p, Q_f=e^(−ikτ)q.
Their actual equations are
    P_f′=Z e^(2ikτ) Q_f, Q_f′=Z e^(−2ikτ) P_f.
At −T, ||P_f||≤C and ||Q_f||≤C|ε| since ||Z(−T)||=O(|ε|k). On [−T,T] integrate the exact system, whose coefficient norm is ≤||Z||, and use Grönwall:
    ||P_f||+||Q_f||≤ C exp(∫_−T^T ||Z||)
                   ≤ C(1+T)^(C₁|ε|).
A sharper bound for the anomalous component follows from its own integral equation with small initial value:
    ||Q_f(T)||≤C|ε| + ∫||Z||·||P_f||
              ≤C|ε|[1+log(1+T)](1+T)^(C₁|ε|).
At +T the physical plane-wave coefficient of W differs from (P_f,Q_f) only by a term O(||Z(T)||/k)||W(T)||, of order |ε|(1+T)^(C₁|ε|). On the right tail T≤τ<∞ the ordinary sine-kernel propagation from this data has interaction size (1/k)∫_T∞||V||≤C|ε|, so the final geometric anomalous wave coefficient differs from its value at T by at most C|ε| times the incoming data norm there. Combining these bounds yields for 0<k≤k₀, uniformly over every direction,
    ||β(k,n;ε)|| ≤ C|ε|(1+|log k|) k^(-C₂|ε|).
This estimate retains the explicit |ε| factor, which is needed for a dominated small-anisotropy limit of the momentum integral, rather than just finite integrals at each fixed ε. Constants are independent of ε in a sufficiently small neighborhood. Choosing that neighborhood so δ₀=C₂ ε₀<3/2 gives an integrable k²|β/ε|² majorant at zero, and also the k³-weighted moment bound. No full exact infrared spectrum for every direction is assumed.

## 3. Uniform ultraviolet estimates to arbitrarily high power from the actual scattering equation

For k≥1, expand the incoming wave in the exact plane frame e^(−ikτ). Define coefficient matrices f₀=I, recursively
    f_(j+1)′=f_j″−V f_j, f_(j+1)(−∞)=0.
For j≥1 these are bounded, with bounded and integrable derivatives of every needed positive order, uniformly O(|ε|); this follows from the uniform all-order V derivative bounds and induction from the integral defining f_(j+1). Their limits at +∞ exist. Set
    W_N=e^(−ikτ) Σ_(j=0)^N (2ik)^(-j) f_j(τ).
It has exactly the selected incoming asymptotic and each finite coefficient tends a constant at +∞. Substituting into W_N″+(k²I−V)W_N leaves only e^(−ikτ)(2ik)^(-N)(f_N″−Vf_N), with residual L¹ norm O_N(|ε|k^-N) uniformly in n. The actual incoming solution differs from W_N by the retarded sine-kernel equation with zero incoming error and this source, whose sup bound by Grönwall is O_N(|ε|k^(-N-1)). The final outgoing opposite-wave coefficient of that error is bounded by the integrated forcing (residual plus V times error) divided by 2k. Since W_N itself has no opposite-wave asymptotic component, this proves
    ||β(k,n;ε)|| ≤ C_N |ε| k^(-N-1), k≥1
for each fixed N, uniformly in direction. For k between k₀ and 1 the ordinary matrix Volterra perturbative estimate is O(|ε|) on the compact interval. No ultraviolet truncation or mode simulation is needed. In particular on a compact torus the nonzero-mode β square sum converges, and in the homogeneous continuum both the coordinate-volume number integral and the k-weighted density integral are finite. Infinite-volume global Fock Hilbert–Schmidt equivalence is a separate issue and is not inferred from per-unit-volume integrability.

## 4. Exact total leading number coefficient and geometric relation

The preceding all-directions note proved the actual leading small-ε coefficient at fixed positive k, including its angular average:
    ⟨Tr(β†β)⟩_(S²)/ε² →
      (Σ d_i²)/(10 k²) |∫ e^(−2ikτ) F̈(τ)dτ|²,
where F(x)=[asinh x+x/√(1+x²)]/3 is the true anisotropy response on the isotropic optical coordinate τ₀. The uniform infrared estimate divided by |ε| and the arbitrary-order ultraviolet estimates just proved provide one integrable majorant for the complete three-dimensional momentum integral at small ε. Thus dominated convergence (over both k and angular direction) upgrades the previous compact-band result to the exact leading total photon number density per comoving coordinate volume, counting both physical polarizations:
    n_prod=(1/(2π)^3)∫d³k Tr(β†β)
          = (ε² Σd_i²/(20π²))∫₀∞ |F̈_hat(2k)|² dk+o(ε²).
Use the usual Fourier transform F̈_hat(ω)=∫e^(−iωτ) F̈(τ)dτ. Since F̈ is real and square-integrable, Parseval and frequency rescaling yield
    ∫₀∞ |F̈_hat(2k)|² dk = (π/2)∫_ℝ |F̈(τ)|² dτ.
On the actual isotropic background a=a_B(1+x²)^(1/6), t_B=γ√Δ/3, the exact derivatives computed in bianchi-conformal-anomaly.md give
    F_tt+HF_t=−2x(x²+5)/[9t_B² (1+x²)^(5/2)],
    F̈(τ)=a²(F_tt+HF_t)
         =−[2a_B²/(9t_B²)] x(x²+5)/(1+x²)^(13/6).
Since dτ=(t_B/a_B)(1+x²)^(-1/6)dx, the exact integral is
    ∫|F̈|²dτ =
      (4a_B³/(81 t_B³))∫_ℝ x²(x²+5)²/(1+x²)^(9/2)dx
      = (440/1701)(a_B/t_B)³.
The beta moments were explicitly evaluated as 16/105, 4/35, 2/7 in the previous Weyl calculation, yielding 110/21 for their required combination. Therefore the full physical leading coordinate-volume photon occupation is the exact positive number
    n_prod = [11/(1701π)] (a_B/t_B)³ ε² Σd_i² + o(ε²).
It is independent of a screen convention and includes every frequency and direction, not just the axial subset or a compact band. The positive integral weighted by one extra k also converges, though converting to physical late energy on the anisotropic expanding geometry involves the direction-dependent P(t) and need not be a single isotropic radiation coefficient, so no such assertion is made here.

There is a useful independent geometric bridge: the preceding bianchi-conformal-anomaly.md computed on precisely this true Hamiltonian family
    ∫ v C_{abcd}C^{abcd}dt
      = (880/1701)(a_B/t_B)³ ε² Σd_i²+o(ε²).
Consequently the infinitesimal production and integrated Weyl invariant satisfy
    n_prod = (1/(80π)) ∫ v C² dt + o(ε²).
Both refer to the same coordinate cell and exact trajectory (a coordinate volume rescaling affects both densities consistently). This is a relation at leading perturbative order for free minimally coupled Maxwell propagation on this actual anisotropic bounce, not a universal nonlinear identity for every anisotropic spacetime or an identification of vacuum anomaly with a particle number. In fact the independent conformal trace anomaly additionally includes the known field-content coefficient. The fact that the same geometric response norm enters both results is a concrete cross-check of two independently derived physical channels.

Proof status: BianchiPhotonNumber.lean checks the finite moments, leading coefficient and geometric normalization plus the integrability exponent arithmetic. All-order physical potential estimates, exact scattering bounds, dominated limit and Fourier/curvature integration are analytic proofs here and in the two cited same-project notes.
