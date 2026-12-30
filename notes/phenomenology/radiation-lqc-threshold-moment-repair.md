[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact finite-support physical initial-data criterion repairing the radiation-LQC volume moment domain

This completes the physical domain classification initiated in radiation-lqc-volume-moment-domain.md for the original radiation-clock LQC of Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Eqs.36,43–46. Rather than studying further particular offsets or minimum-site variants, we prove an exact necessary and sufficient condition across **all nonzero finitely supported initial physical vectors**, in every fixed original positive semilattice, for every positive volume moment to a given order to remain finite at nonzero clock times. In particular a single explicit linear threshold-charge condition restores finite physical volume mean and variance in that class. The volume operator itself and the true nonlocal original Hamiltonian are not changed.

## Actual finite-support threshold polynomial

Fix ε∈(0,4] and retain H=Θ/κ₀, ν_n=ε+4n,d_n=ν_n^(1/3), w_n=d_n^-2, c_n=(ν_n+2)^(2/3), c_b=(max(ε−2,0))^(2/3), r_n=c_n^-1. Let u_m(E) denote the actual real regular solution polynomial at energy E, normalized by u₀=1,p_-1=c_b, with p_m=p_(m−1)−Ew_m u_m and u_(m+1)=u_m+r_m p_m. As a polynomial in E, u_m(E) has degree exactly m and nonzero leading coefficient, by the recurrence u_(m+1)=(1−Ew_m r_m)u_m+r_m p_(m−1), with p_(m−1) of degree at most m. More directly for the second-order recurrence, p_(m−1)=c_(m−1)(u_m−u_(m−1)), so the extra flux term has degree at most m, while −Ew_m r_m u_m has nonzero degree m+1. At zero u_m(0)=1+c_b Σ_(j<m)r_j, strictly positive.

For any finite-support original physical ℓ² initial vector f≠0 (complex coefficients allowed) define its threshold polynomial
    Q_f(E)=Σ_m [u_m(E)/d_m] f_m.
It is nonzero as a polynomial because the highest nonzero-site contribution has a unique highest degree and nonzero coefficient. Define its finite order of vanishing at E=0 by r=ord₀ Q_f≥0, and write Q_f(E)=q_r E^r+O(E^(r+1)) with q_r≠0. For any finitely supported f,
    Q_(H f)(E)=E Q_f(E),
by the actual unweighted Jacobi eigen-equation and symmetry, with finite sums only; no ℓ² status of the generalized eigenfunction required. Thus r counts a genuine threshold cancellation of the original exact physical spectral data. In particular one can achieve any r by the nonzero finite-support vector H^rδ₀, then normalize it if desired.

## Entire clock envelope and exact threshold cancellation

At physical scaled clock t=√κ₀(A_γ−A_γ0) fixed and nonzero, write
    ψ(t)=e^(it√H)f=cos(t√H)f+i√H g_t,  g_t=[sin(t√H)/√H]f.
The finite-band entire-series bounds of radiation-lqc-volume-moment-domain.md extend immediately from δ₀ to any fixed finite support M: H^j f has support ≤M+j, each application bounded there by C(M+j)^(4/3), so ||H^j f||≤C_f C^j ((M+j)!/M!)^(4/3). Its extra polynomial in j over (j!)^(4/3) does not spoil the factorial ratio. Both true cos and sinc envelopes therefore have superexponential tails, and truncating g_t at N sites changes it and √H g_t in norm by O(exp(−c N log N)), as before.

On each compact complex E disk, the unscaled regular transfer norm gives |u_m(E)|≤C exp(C S_m), S_m=Σ_(j<m)w_j, uniformly in that disk. This follows by multiplying the bounds 1+C(w_j+r_j+w_jr_j), as before. The threshold transform of g_t is therefore locally analytic via superexponential site localization, and its exact value is
    Q_(g_t)(E)=F_t(E)Q_f(E),  F_t(E)=sin(t√E)/√E.
Indeed insert the entire spectral series for g_t. For finite support H^j f use Q_(H^j f)=E^jQ_f, and interchange sums by the same factorial norm estimate with the additional transform growth factor bounded by C exp(C S_(M+j)) on the finite support. That growth is subexponential in j and absolutely summable against the factorial ratio. The identity is valid on every fixed compact energy disk. In particular at the true negative resolvent E=−κ²,
    Q_(g_t)(−κ²)= [sinh(tκ)/κ] Q_f(−κ²)
      = t (−1)^r q_r κ^(2r)+O(κ^(2r+2)).
The order r persists at every nonzero physical clock time in this sense. This is an exact clock-envelope threshold charge identity and not a conjectured spectral transform normalization.

## Exact tails for all finite-support initial states

Apply the actual negative-energy Green kernel, high-energy cross-entry estimates and off-support square-root resolvent integral proved fully in radiation-lqc-volume-moment-domain.md to g_t truncated at N=floor(n/2). That proof uses the exact Green formula, positivity, and uniform small-κ Jost normalization
    f_n^+(iκ)=e^(−κS_n)(1+Oκ),
    B(iκ)=κ+O(κ²) (c_b=0) or c_b+Oκ (c_b>0),
and high-energy integrated tail O(e^(−κ_* S_n)/d_n). The truncated Q_(g_t^(N)) differs from the full transform uniformly by a superexponentially small amount on compact negative-energy intervals by the bound |u_m(E)|≤C exp(CS_m). In particular, even when Q_(g_t)(0)=0, one can first estimate this difference in the Green integral as O(superexp(N)) times the baseline integrated kernel: it remains negligible compared with the higher inverse-power leading term. There is no division by a vanishing threshold quantity in this argument.

Substitute the exact order-r threshold expression above and y=κ S_n. Dominated convergence after this truncation-error separation gives for every fixed t≠0
    ψ_n(t) ∼ −[2i t (−1)^r q_r Γ(2r+2)/π] /(d_n S_n^(2r+2))      when c_b=0,
    ψ_n(t) ∼ −[2i t (−1)^r q_r Γ(2r+3)/(π c_b)] /(d_n S_n^(2r+3)) when c_b>0.
The true cosine envelope is superexponential and does not contribute to these leading powers. All leading coefficients are nonzero because q_r≠0 and t≠0. This includes the prior δ₀ result with r=0,q_0=1/d₀, and extends it to every finite-support physical state. Neither the first-site penalty nor the spectral measure is modified.

Since d_n∼ν_n^(1/3), S_n∼(3/4)ν_n^(1/3), the exact power thresholds of the true physical volume V=α_Vν are now
    <V^p> finite iff p<1+4r/3       (0<ε≤2),
    <V^p> finite iff p<5/3+4r/3     (2<ε≤4).
At equality it diverges logarithmically, because the actual leading squared amplitude has the stated nonzero coefficient. This is an iff statement for all real p>0 within the specified nonzero finite support initial family, and for every nonzero fixed true clock time. At t=0 all finite support vectors have all finite moments, as usual.

## Explicit physical state-domain repair

For both sector classes, finite mean and variance after nonzero time are preserved precisely when r≥1; in the second class mean alone is finite even at r=0. The necessary and sufficient single cancellation for finite variance is the actual zero-frequency charge
    Q_f(0)=Σ_m [1+c_b Σ_(j<m)r_j] f_m/d_m=0.
This is a concrete codimension-one linear condition on every nontrivial fixed finite support including at least two sites, not an imposed change in the theory. For example on sites m=0,1 take
    f₀=(1+c_b r₀)/d₁,   f₁=−1/d₀,
then normalize. The zero charge vanishes exactly and the first threshold derivative is nonzero because u₁(E)=1+c_b r₀−E w₀ r₀. It has r=1 and therefore true finite mean and variance at every finite physical clock time across the evolution, even though the initially neighboring individual basis vectors lack finite variance after any nonzero time. In the c_b=0 class mean preservation also requires this condition. Higher-order moment control can be built using H^rδ₀ or finite-site polynomial combinations. The result identifies a dense-algebraic candidate for physically useful regular preparations, not an assertion that the entire unbounded moment-domain intersection is invariant for arbitrary, non-finite-support states. One cannot infer that from this finite-support characterization alone.

## Status

Finite Lean companion RadiationLQCThresholdMomentRepair checks algebraic charge cancellation and moment-power thresholds; the full finite-support iff result uses analytical spectral and resolvent estimates from the earlier established actual operator notes. This constitutes a physical-domain repair of the genuine radiation-clock model without changing its Hamiltonian or bounded gravitational density observable. No full Lean theorem claiming all infinite analysis, and no assertion about semiclassical packet failure.
