[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual non-small standard Bianchi-I LQC anisotropy produces strong axial infrared photon squeezing and a nonuniform torus volume limit

The small-anisotropy actual family was shown to have finite full continuum Maxwell occupation density in bianchi-photon-number.md. This is a qualitatively different physical infrared regime: take the original standard improved Bianchi-I massless-scalar Hamiltonian of [Wilson–Ewing 1711.10943](https://arxiv.org/abs/1711.10943), §III.A Eq.36, with trace-free phase offsets (−q,q,0) extending up to q<π/2 (not a small-q perturbation). We first prove the actual global Hamiltonian bounce for this entire special one-parameter family; then the exact axial Maxwell infrared power is computed from its two genuine anisotropic Kasner ends. It becomes sufficiently singular that the axial modes alone give a divergent occupation density as a cubic torus size goes to infinity, although for each finite torus the nonzero-mode sum is finite. This statement does not assert that the three-dimensional continuum angular integral diverges: along the exceptional axis, other direction limits may be nonuniform and the continuum angular effect is a separate question. No modified Maxwell field equation or backreacted metric is imposed.

## 1. Nonlinear actual Hamiltonian bounce for the full one-parameter family

Use the symbols and exact improved dynamics reduction of standard-bianchi-maxwell-axial-scattering.md. Let v=√(p1p2p3), λ=√Δ, κ=8πG, b_i=λ c_i p_i/v. The true unit-lapse constraint is
    C=−v S/(κγ²λ²)+P_φ²/(2v), S=Σ_(i<j) sin b_i sin b_j.
Differences c_i p_i−c_j p_j are exactly conserved. Choose b_i=u+q_i y, q_i=(−q,q,0), y=v_B/v, where v_B>0 is a fixed reference bounce volume and choose q∈(0,π/2). The exact mean Schwinger identity is now particularly simple, since Σ sin(q_i y)=0:
    R(y)=1+2cos(qy)>1,
    A(y)=(R²−3)/2,
    S=[A−R cos 2u]/2.
At y=1, u=π/2 choose the physical positive scalar momentum according to
    K=(R(1)+3)(R(1)−1)/4=cos q(2+cos q)>0,
    P_φ²=2v_B² K/(κγ²λ²).
Then the true constraint gives S=K y² and
    (dot y)² = y²/(4γ²λ²) [R−A+2Ky²][R+A−2Ky²].
At any 0<y≤1 the first factor is (3−R)(R+1)/2+2Ky²>0. The second is
    R+A−2Ky²=2[cos(qy)(2+cos(qy))−K y²]>0 for y<1,
since cos(qy)≥cos q>0 and y²<1. It vanishes simply at y=1 as its derivative there is strictly negative. The first factor divided by y² tends to 2(q²+K)>0 at y=0, while the second tends to 6. Thus the quadrature is integrable at y=1 and diverges as y^-2 at the remote y=0 end, with no spurious intervening turning point.

To verify that the exact Hamiltonian rather than a spurious squared-equation solution selects the genuine bounce for every such q, the reduced canonical pair obeys {u,v}=κγλ/2. Indeed u=λΣc_i p_i/(3v), each {c_i p_i,v}=κγ v/2, and the two fixed differences commute with u,v. The actual Hamiltonian gives
    u_dot=−(2S−y S_y)/(2γλ)
on its constraint, where S_y is differentiated at fixed u and fixed offsets. At the proposed bounce u=π/2, S=K and S_y=−2q sin q(1+cos q)<0. Thus u_dot<0. Since y_dot=−y S_u/(2γλ), S_u=0 and S_uu=−2R there, one has y_ddot=y R u_dot/(γλ)<0. Therefore the true Hamiltonian flow crosses the actual positive volume minimum in the stated orientation. The smooth solution is global in proper time by the quadrature and bounded directional logarithmic rates; there is no artificial branch switch at the bounce.

Let U=√[(q²+K)/3]>0. The same exact quadrature yields y∼γλ/(3U |t|), and the phase u∼U y on the future end, π−u∼U y on the past end. Indeed R=3−q²y²+O(y⁴), A=3−3q²y²+O(y⁴), the factorization gives the stated volume tail, and the original directional equations D_i=γλ d log p_i/dt=cos b_i(sin b_j+sin b_k), H_i=(D_j+D_k−D_i)/(2γλ) yield the actual asymptotic exponents
    k_i^+=1/3+q_i/(3U), k_i^−=1/3−q_i/(3U).
These formulas can be obtained directly by the leading b_i=(U+q_i)y future or π−(U−q_i)y past expansion; differentiated correction terms follow from the analytic small-y quadrature. In particular k3^+=k3^−=1/3 even when another direction has a negative Kasner exponent; optical time along direction 3 is complete at both ends. Exact reflection satisfies u(−t)=π−u(t), y even. It interchanges b1,b2 up to sign of cosine and gives H1(−t)=−H2(t), H2(−t)=−H1(t), H3(−t)=−H3(t). Starting a_i(0)=a_B, a3 is even and h=(log a2−log a1)/2 is odd.

## 2. True axial optical inverse-square ends through the actual bounce

Ordinary source-free Maxwell theory for nonzero wavevector precisely along axis 3 reduces exactly to the partner potentials from the previous axial note:
    τ=∫₀^t dt/a3, h=(log a2−log a1)/2,
    H_+=−∂τ²+h′²+h″, H_−=−∂τ²+h′²−h″.
Both τ ends infinite and h′→0. Their flux-normalized scattering coefficients obey α_+=α_−, β_+=−β_− for every k>0 by the exact differential intertwiner. We analyze the infrared using H_+. Since a3∼const |t|^(1/3), the actual Kasner differences give
    h(τ)= m log τ + h_+ + O(τ^-1), τ→+∞,
    h(τ)=−m log |τ|+h_-+O(|τ|^-1), τ→−∞,
    m=q/(2U)=sqrt[3q²/(4(q²+K))].
Here h_-=-h_+ by reflection after fixing τ units, though this equality is not needed. The corrections and their derivatives are controlled by the analytic small-y asymptotic quadrature and the additive constant in τ∼c |t|^(2/3). Hence the true scalar Schrödinger potential h′²+h″ has inverse-square coefficient m(m−1) on the right and m(m+1) on the left, with O(|τ|^-3) differentiated remainder. This is not a compact-support or instantaneous bounce approximation.

As q→π/2 from below K→0 and m→√3/2. The open strong regime m>3/4 is achievable with strictly positive scalar momentum; it is exactly q²>3K on this family. We restrict to this regime for the new infrared result. Define ν_+=m−1/2∈(1/4,√3/2−1/2), ν_-=m+1/2∈(5/4,√3/2+1/2). Both are positive and noninteger. The independent zero-mode basis is e^h and e^h times an integral of e^-2h. Denote the exact end amplitudes C_+>0,C_->0 by e^h∼C_+ τ^m on the right and e^h∼C_- |τ|^-m on the left. The zero modes normalized to the smaller indicial exponent at the respective ends are
    φ_−=e^h/C_-                    (left exponent −m),
    φ_+=(2m−1) C_+ e^h ∫_τ^∞ e^(-2h(u))du
                                      (right exponent 1−m).
The integral exists because 2m>1 at the right end. Their exact Wronskian W(φ_+,φ_−)=(2m−1) C_+/C_->0, by direct differentiation. This nonzero zero-energy Wronskian is the key actual transfer between the unequal end indicial powers; it is not replaced by an arbitrary finite bounce matrix.

## 3. Controlled threshold Jost limit and sharp axial squeezing law

Use normalized incoming and outgoing modes f_in,f_out∼e^(−ikτ)/√(2k) at their stated ends. At either end take s=|τ| and the reference inverse-square equation with Bessel order ν_±>0. Its normalized positive-frequency reference is √(πs)/2 Hν^(1 or 2)(k s) times a pure phase (H^(1) at the negative end, H^(2) at the positive end). As k→0 at fixed s the reference scaled by k^ν tends to a nonzero constant times s^(1/2−ν), with coefficient of modulus
    c_ν=2^(ν−1) Γ(ν)/√π .
We need the same actual limit after including the true O(s^-3) potential remainder, rather than extrapolating the reference across the bounce.

On a sufficiently distant half-line s≥S, use the inverse-square Green kernel with the standard Bessel reference waves and weight
    w_{ν,k}(s)=k^-ν s^(1/2−ν)  (ks≤1),
                k^-1/2          (ks≥1).
For s≤t≤1/k the Bessel Green kernel is bounded by C s^(1/2−ν)t^(1/2+ν), with its s derivative bounded by C s^(-1/2−ν)t^(1/2+ν). This follows directly from the Jν,Yν small argument bounds and their Wronskian, selecting the larger mixed power; the stated orders here avoid integer or ν=0 logarithmic exceptional formulas. The relative Green bound times w(t)/w(s) is therefore C t. In the mixed region s≤1/k≤t, the same ratio is C/k≤C t, using large-argument normalized-wave bounds. When 1/k≤s≤t it is C/k≤C t again. The derivative versions after replacing the weight at s by its derivative bound have the same majorants. Since the actual remainder is O(t^-3), each Volterra integration is absolutely bounded by C∫_S∞ t^-2 dt. Choose S large enough that this is less than one, giving uniform weighted convergence and termwise dominated k→0 limits at fixed s. To be explicit, normalized by the starting weight each iterated Green integral is bounded by the product of C t|remainder(t)|, independent of k; the pointwise limit of the scaled reference and finite-point Green kernels is the genuine zero-energy Green equation. The dominated series therefore gives the zero-energy solution with the specified smaller indicial-power normalization, and the differentiated Volterra equation gives its derivative limit. Ordinary continuous ODE propagation across the finite interior interval brings these limits to any common base point.

It follows that
    k^ν_- f_in → c_-^ref φ_-,
    k^ν_+ f_out → c_+^ref φ_+
with differentiated limits at a finite matching point, |c_±^ref|=c_(ν_±). The nonzero Wronskian above is now the actual limiting connection. Since f_in=α f_out+β f̄_out and W(f_out,f̄_out)=i, the exact infrared magnitude is
    |β(k)| ∼ C_IR k^(-2m),
    C_IR = [2^(ν_++ν_−−2) Γ(ν_+)Γ(ν_-)/π]
            (2m−1) C_+/C_-  >0,
since ν_++ν_-=2m. This applies to both actual axial Maxwell polarizations by the exact partner relation. It is a much stronger infrared squeezing law than on the small-anisotropy family, and is a genuine end-to-end physical zero-energy transfer rather than an unstable local equation or a parameter fit.

## 4. Physical nonuniform cubic torus limit, with careful directional scope

At every fixed finite cubic comoving torus side ℒ, the background metric can be quotiented using its translation symmetries without changing the improved local Hamiltonian solution (the extensive scalar momentum scales with the cell, while the local density and directional scale factors are fixed). The nonzero discrete axial k values are 2π n/ℒ. The actual axial photon production per comoving volume includes the modes k=2π/ℒ, direction axis 3 and its opposite. Consequently the full nonnegative produced number per coordinate volume is at least
    c ℒ^-3 |β(2π/ℒ)|² ∼ c′ ℒ^(4m−3) →∞
in the strong m>3/4 family as ℒ→∞, for positive constants including the fixed polarization/counting convention. This does not contradict finite volume: the zero mode is excluded, and for each fixed torus large-k particle coefficients are rapidly decaying by smooth short-range potentials. It exhibits a genuine infrared nonuniform limit of the full torus number density, even though the troublesome axial momenta form a measure-zero set in continuum angle integration. We specifically do not infer divergence of the unregulated three-dimensional continuum angular integral from evaluating an axis; the behavior in its narrowing angular neighborhoods would require a separate uniform directional infrared analysis. Likewise particle number divergence of this thermodynamic limit does not by itself say energy density diverges, since an extra k weight makes these discrete soft modes lose energy. No physical prediction about a chosen finite universe size or full backreaction is assumed.

This distinguishes small-anisotropy uniform continuum and torus stability results from a real strongly anisotropic scalar-matter LQC bounce whose local Hamiltonian volume remains regular but whose photon in/out infrared sector need not have a uniform infinite-volume limit. It is a qualitative physical mode-production difference, not merely increasing a previously scanned parameter within the domain of a perturbative formula. BianchiStrongAxialInfrared.lean checks exact finite pair-factor and index-exponent algebra; continuous Hamiltonian, threshold Bessel convergence, Wronskian and infrared box-limit proofs are analytic in this note.
