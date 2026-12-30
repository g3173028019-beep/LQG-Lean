[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-sector true physical volume moment-domain loss under original radiation-clock LQC positive-frequency evolution

This is a stronger and different result from the offset-to-zero scaling limit in radiation-lqc-clock-volume-scaling.md. It holds in **each fixed original positive semilattice** of the published quantum radiation clock model, not a continuum approximation, and establishes a concrete physical volume observable domain limitation of the actual positive-frequency clock evolution. The source is Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, Eqs.36,43–46. For every normalized minimum-volume basis state δ₀, the exact state at any nonzero physical clock time has a sharp high-volume tail. The tail differs between the two original boundary-penalty classes and causes divergent volume mean or variance. These are highly localized quantum state preparations; no conclusion about their numerically studied semiclassical Gaussian profiles or the general existence of a bounce is inferred.

## 1. Actual positive quantum Jacobi operator and analytic clock functions on a finite-site vector

Fix one ε∈(0,4]. As in the established actual flux and Weyl notes, ν_n=ε+4n, d_n=ν_n^(1/3), w_n=d_n^-2, c_n=(ν_n+2)^(2/3), r_n=c_n^-1 and c_b=(max(ε−2,0))^(2/3). Let H=Θ/κ₀ be the proven self-adjoint nonnegative original operator. Its unweighted physical ℓ² off-diagonal is −a_n=−d_n d_(n+1)c_n; all entries on rows of index n are bounded by C_ε(1+n)^(4/3). Write t=√κ₀(A_γ−A_γ0), so the true positive-frequency state after physical clock time is ψ(t)=e^(it√H)δ₀. We analyze ψ(t) for fixed real t≠0 by
    ψ(t)=c_t+i√H g_t,
    c_t=cos(t√H)δ₀, g_t=[sin(t√H)/√H]δ₀,
with the entire function at zero interpreted as t.

The original finite-support vector has H^jδ₀ supported only on sites 0..j and norm ≤C^j (j!)^(4/3) after increasing C for finitely many small indices. This follows inductively since each H acts on previous finite support, with operator norm on that support bounded by the row and column sum of its tridiagonal coefficients, O((j+1)^(4/3)). The two entire power series
    c_t=Σ_(j≥0)(−1)^j t^(2j) H^jδ₀/(2j)!,
    g_t=Σ_(j≥0)(−1)^j t^(2j+1) H^jδ₀/(2j+1)!
converge absolutely in ℓ² by the bound and the factorial ratio. Their limits are the stated true spectral functions: on bounded energy intervals the scalar series converges uniformly, and the norm series limit coincides there by the spectral theorem, hence everywhere. Because each term j<n has no support at n, both c_t(n) and g_t(n) obey a superexponential tail bound C_t exp(−c n log(2+n)) for some c>0, by Stirling's elementary bounds on the factorial ratio, with t fixed. This does not imply that the actual positive-frequency half-wave ψ has such a tail; the nonlocal square root acting on g_t is essential.

The closed positive form of H satisfies for fixed ε,
    <f,H f> ≤ C_ε Σ_n (1+n)^(4/3)|f_n|²
for every finite sequence by its actual tridiagonal coefficients or positive flux form, and extends by form closure to all f with this finite weighted norm. Therefore truncating the superexponentially localized g_t to sites m<N changes both g_t and √H g_t by a superexponentially small norm O_t(exp(−c' N log(2+N))). This will allow the actual half-wave tail to be evaluated without a nonuniform infinite-source Green-function assumption.

## 2. True negative-energy resolvent kernel and its threshold behavior

Use ζ=iκ with κ>0, E=−κ². Let rgl_m(iκ) denote the exact regular solution of the flux eigenproblem with rgl₀=1, p_-1=c_b. This notation is separate from the bond resistance r_m. Let f_n(iκ) be the true outgoing/decaying Jost solution normalized at infinity as in radiation-lqc-weyl-density.md, with actual left boundary residual B(iκ)=c_b f₀−p_-1^+. The exact true negative-energy Green function in the original unweighted physical ℓ² for n≥m is
    G_(nm)(κ²)=<δ_n,(H+κ²)^-1δ_m>
             = rgl_m(iκ) f_n(iκ)/(d_m d_n B(iκ)).
This follows from the two homogeneous solutions, their constant discrete flux Wronskian −B and the jump equation at the forced site m, whose weighted source numerator is w_m d_m=1/d_m. The conversion from u to the physical ψ adds the final 1/d_n. It can also be verified directly by recurrence to both sides and uniqueness of the resolvent at a strictly negative spectral parameter.

For fixed ε choose sufficiently small κ₀>0. The full half-line upper-plane Volterra construction already proved in radiation-lqc-weyl-density.md gives uniformly in n and 0<κ≤κ₀
    f_n(iκ)=e^(−κ S_n)(1+O(κ)),  S_n=Σ_(j<n)w_j,
    B(iκ)=κ+O(κ²) when c_b=0,
    B(iκ)=c_b+O(κ) when c_b>0.
At any fixed m, rgl_m(iκ) is continuous down to κ=0, with
    rgl_m(0)=1+c_b Σ_(j<m)r_j.
For later uniform summation, the true *unscaled* (u,p) transfer at E=−κ² has one-step norm ≤1+C(w_j+r_j+w_jr_j) for 0≤κ≤κ₀; hence |rgl_m(iκ)|≤C exp(CS_m) uniformly on this compact range. This is a crude but sufficient bound when paired with the superexponential true clock envelope g_t. At κ₀ the decaying Jost formula also gives |f_n(iκ₀)|≤C exp(−κ₀ S_n).

We record a uniform high-resolvent-energy bound for all n>m+1. The genuine inverse H+κ² has nonnegative matrix entries, and each entry is nonincreasing in κ². One proof is to use positive finite compressions H_N, whose off-diagonal entries are nonpositive. For s>0 each inverse has nonnegative entries by the elementary M-matrix Neumann-series representation (choose a large constant diagonal shift), and each derivative in s is minus the square of that nonnegative matrix. The finite compressions converge strongly on resolvents by essential self-adjointness of the finite-support core; in detail for any finitely supported f=(H+s)g with g finite support, the finite compression inverse response agrees with g once the support including neighboring rows is enclosed, and that set of f is dense because H is self-adjoint with the stated core. Uniform resolvent norm ≤s^-1 then proves the limit. Positivity and monotonicity pass to each actual entry.

For n≥m+2, solve the first m+2 rows of the column from δ_n. Their finite compression is forced at the last row m+1 only by the next bond a_(m+1)G_(m+2,n). The cross-entry of that finite inverse to row m is ≤a_m/s²: split the finite system [0,m] from its last row m+1, so the row m response equals a_m times the first block inverse's last diagonal times the full block inverse's last diagonal. Each diagonal is ≤s^-1 by positivity of both compressed Hamiltonians. Thus for all s=κ²>0,
    0≤G_(nm)(s)≤a_m a_(m+1) s^-2 G_(n,m+2)(s).
For κ≥κ₀ use entry monotonicity on the right and the exact fixed κ₀ Green formula. This gives
    G_(nm)(κ²) ≤ C [a_m a_(m+1) exp(CS_(m+2))/d_(m+2)] κ^-4 e^(−κ₀ S_n)/d_n.
The polynomial factors in m times the mild exp(C S_m) growth are dominated by the superexponential g_t established above. In particular this bound is integrable against κ² dκ above κ₀ and isolates any high-energy contribution to the position tail. This step avoids assuming a differentiable real high-energy scattering phase or uncontrolled cancellation of oscillatory tails.

## 3. Threshold charge of the actual clock envelope

Let v_m=rgl_m(0)/d_m be the unweighted regular zero-energy generalized eigenfunction; it is an exact zero-energy solution of H v=0 including the true left boundary, not an ℓ² zero mode. It grows at most polynomially because rgl_m(0)=1+c_b Σr_j=O(1+S_m), d_m~m^(1/3). For any finite support w, real symmetry and the finite-band recurrence give ∑_m v_m (H w)_m=∑_m (H v)_m w_m=0, with only finite sums. Hence ∑ v_m(H^jδ₀)_m=0 for j≥1. The series for g_t in section 1 is absolutely summable after applying this polynomial-growth linear functional: the contribution from j is bounded by a polynomial in j times the norm C^j(j!)^(4/3) times its series coefficient. Thus the true threshold charge is exactly
    M₀:=Σ_m rgl_m(0) g_t(m)/d_m=t/d₀.
This value is the physical threshold clock factor, independent of any high-frequency truncation. By the uniform exponential regular-solution bound and superexponential localization, M_κ^(N):=Σ_(m<N)rgl_m(iκ)g_t(m)/d_m is uniformly bounded for all N and κ≤κ₀ and tends to M₀ whenever N→∞ and κ→0, by dominated convergence.

## 4. Actual positive-frequency spatial tail at every fixed nonzero clock time

For n large choose N=floor(n/2) and replace g_t by its truncation g_t^(N). The resulting error in (√H g_t)_n is superexponentially small by the positive-form estimate. For this truncated vector at index n outside its support, the positive spectral square-root integral is
    (√H g_t^(N))_n=−(2/π)∫₀∞ κ² [(H+κ²)^-1 g_t^(N)]_n dκ.
This is the standard identity √H=(1/π)∫₀∞ H(H+s)^-1 s^-1/2 ds in spectral quadratic forms, with s=κ²; off the support H(H+κ²)^-1 g at a site equals −κ²(H+κ²)^-1 g. The identity can first be taken with finite integration cutoffs and passed to the norm limit on any vector in Dom√H by dominated spectral calculus. The present site integral is absolutely convergent: the high-energy bound of section 2 and small-energy kernel estimate show this explicitly. Inserting the actual Green formula, using n≥m for all truncated m, gives on 0<κ≤κ₀ the exact summand
    [(H+κ²)^-1 g_t^(N)]_n = f_n(iκ) M_κ^(N)/(d_n B(iκ)).
On κ≥κ₀ the uniform cross-entry bound gives a total contribution O_t(e^(−κ₀ S_n)/d_n). The low-energy part is evaluated by y=κ S_n, noting that S_n→∞ and applying dominated convergence with the actual threshold expansions and M_κ^(N)→t/d₀. In the c_b=0 class B∼κ, so
    (√H g_t)_n ∼ −2t/(π d₀ d_n S_n²),    0<ε≤2.
For c_b>0 one has B∼c_b instead, and ∫₀∞ y² e^(−y)dy=2 gives
    (√H g_t)_n ∼ −4t/(π c_b d₀ d_n S_n³),    2<ε≤4.
The notation ∼ here means ratio tends to one for t≠0, including its sign. The high-energy and envelope-truncation errors are exponentially small in the relevant position, so cannot affect these sharp leading powers. Since c_t(n) itself is superexponential and S_n∼(3/4)ν_n^(1/3), the *full actual true positive-frequency wave function* therefore obeys
    ψ_n(t) ∼ −(32it/(9π d₀)) ν_n^-1,        0<ε≤2,
    ψ_n(t) ∼ −(256it/(27π c_b d₀)) ν_n^-4/3, 2<ε≤4.
There is no assumption of a finite propagation speed for the nonlocal positive-frequency Hamiltonian. Indeed it is that square root, not the cosine-propagated real part, which generates the long tail.

## 5. Sharp physical volume moments and domain consequences

The actual physical relational volume on the radiation-clock slice is V_n=α_Vν_n, with fixed α_V>0. For any p>0 its p-th positive moment is Σ_n(α_Vν_n)^p|ψ_n(t)|². The leading powers above, with nonzero coefficients for any fixed t≠0, give exact convergence thresholds by elementary comparison with a positive p-series:
    <V^p> finite iff p<1       when 0<ε≤2,
    <V^p> finite iff p<5/3     when 2<ε≤4.
At the threshold itself the divergence is logarithmic. In particular the original initial basis state has all finite volume moments, but in the first original sector class its mean volume is infinite at every nonzero physical radiation-clock displacement. In the second class its mean remains finite but the second moment (and hence ordinary volume variance) is infinite. Thus neither class preserves the finite-second-moment domain for all initial physical states. This is not a statement that the quantum evolution fails: e^(it√H) remains exactly unitary and the physical volume probability is normalized. It states that the true nonlocal clock evolution does not preserve particular additional unbounded observable domains, an important distinction when interpreting numerical or semiclassical volume observables. The actual prepared state has strongly quantum clock-frequency distribution; the source's selected semiclassical Gaussian spectral profiles are not claimed to have this pathology.

The result also sharpens the earlier scaled soft-site distribution theorem: the first-class mean-volume divergence is now proved for each fixed ε, and the second class displays a different, quantitatively weaker tail. No external matter field or artificial finite boundary was used. The analytical proof exploits true off-diagonal positivity, exact low-energy Green normalization and the original operator's finite-band growth to rigorously control both high and low energies.

## Status

The finite Lean leaf RadiationLQCVolumeMomentDomain verifies exact flux/source and tail normalization constants. Infinite resolvent, entire clock-function representation and moment-domain arguments are analytical; no full kernel claim or extensive numerical test. This note utilizes the exact original self-adjointness and Jost density from earlier packets and does not assert a contradiction of their selected semiclassical bounce.
