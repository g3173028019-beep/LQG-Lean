[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp two-turning-point tensor squeezing prefactor in the actual regular Ω-deformed LQC Cauchy system

Continue deformed-tensor-euclidean-transfer-fock.md. The original anomaly-free holonomy-corrected tensor equation and regular h,g form are [Linsefors–Cailleteau–Barrau–Grain, arXiv:1212.2852v2](https://arxiv.org/pdf/1212.2852v2), Eqs.(9)–(15), (17)–(18), with [Cailleteau et al., arXiv:1206.6736](https://arxiv.org/abs/1206.6736). The previous proof gives rigorous `log ||T_k||/k → S` across the actual regular Cauchy prescription, without turning-point asymptotics. Here sharpen to an exact leading multiplicative squeezing coefficient for smooth simple zeros of Ω, in particular the massless-scalar effective bounce. This uses the second regular source mode equation (15), **not** singular h'' friction or z_T=a/√Ω. The standard uniform simple-turning-point Airy theorem is [NIST DLMF §2.8(iii)](https://dlmf.nist.gov/2.8.iii), with its stated derivative/error controls. The result is analytic rather than a fit or a claim of physical applicability to arbitrary sub-Planckian wavelengths. The source already anticipates the positive exponential action; here compute the canonical coefficient robustly from a Wronskian of one-turning-point solutions.

## 1. Regular canonical dual normal form

For each physical polarization and k>0 the original regular variables obey
    h'=Ω p/a², p'=−a² k² h, p=a²g.
The source also gives g''+2𝓗 g'+(2𝓗'+Ω k²)g=0. Define instead the exact dual canonical variable
    u= a g/k=p/(a k),
    u'=−a k h−𝓗 u,   𝓗=a'/a .
Then
    u''+[k² Ω+𝓗'−𝓗²] u=0 .
The coefficient of order k⁰ is smooth through both simple Ω zeros and the variable change has no turning-point denominator. The time-dependent matrix taking (h,p) to (u,u') has determinant +1:
    [[0,1/(a k)], [−a k,−𝓗/(a k)]] .
It is therefore symplectic at every fixed time; Wronskians of normalized oscillator solutions are the true physical symplectic pairing. This is not merely a new unconstrained scalar mode: h,p are recovered exactly through u,p even at Ω=0.

On each fixed Lorentzian endpoint with Ω>0 let ω=k√Ω. The positive instantaneous physical oscillator complex structure has quadratures Q=a√k Ω^(-1/4)h, P=Ω^(1/4)p/(a√k). A normalized positive-frequency vector in these variables has Q=1/√2,P=−i/√2. Its u-value and derivative have
    u=−i/√(2ω),
    u'=−√(ω/2)+i𝓗/√(2ω).
Thus relative to the usual unit-Wronskian positive phase of the u oscillator, the endpoint state differs by a unit complex phase and O(k^-1) in normalized value/derivative. The exact u-Wronskian of this state with its conjugate is i; no approximate normalization is substituted in computing β. Ordinary adiabatic endpoint choices with normalized O(1/k) or o(1) correction to the same positive-frequency branches give the same leading coefficient modulus.

## 2. One-turning-point Airy connection applied independently from each side

Write the u equation as
    u''=[k² f(η)+g(η)]u,
    f=−Ω, g=𝓗²−𝓗'.
On the exact massless effective background these functions are smooth analytic on a neighborhood of any fixed compact real conformal-time interval, with f having the two isolated simple zeros η_- and η_+, f>0 between, f<0 outside. More generally use the same simple smooth turning point hypotheses of the cited uniform Airy theorem. Choose a fixed midpoint η_m strictly inside the Euclidean interval. Each closed region from its own Lorentzian endpoint to η_m has exactly one simple turning point, all other coefficients regular; these meet the classical Airy uniform asymptotic hypotheses. There is no need to propagate a tiny decaying branch numerically through the entire barrier or to match simultaneously across two singular Mukhanov equations.

For clarity recall the normalization of the exact theorem's leading real Airy pair at one turning point, away from that point on either fixed side. Use a signed Liouville variable ζ with (2/3)|ζ|^(3/2) equal to the relevant integral of √|f| from the turning point, and sign ζ>0 where f>0. The leading pairs are (ζ/f)^(1/4) times Ai(k^(2/3)ζ), Bi(k^(2/3)ζ); the uniform theorem gives basis solutions with the corresponding leading function and derivative asymptotics and relative envelope errors tending to zero. Multiply both by √π k^(-1/3). On a fixed allowed point they have respective leading expressions
    [k√Ω]^(-1/2) sin(Θ+π/4),   [k√Ω]^(-1/2) cos(Θ+π/4),
where Θ is k times the allowed action from that point to its turning point. On a fixed interior point with f>0 the respective leading expressions are
    (1/2)[k√f]^(-1/2) exp(−k I),   [k√f]^(-1/2) exp(k I),
where I is the positive action measured inward. The normalization follows directly from the exact Airy asymptotic constants; the derivative of a growing solution has the signed leading exponent derivative ±k√f times its value. At the fixed allowed endpoint, use the pair of normalized value and derivative to invert the basis; no assumption that a sine or cosine individually stays away from zero is needed. Because g is regular, its contribution is incorporated in the uniform theorem's controlled lower-order terms and does not change the displayed leading e^{kI} coefficient.

Now let u_L be the exact positive physical frequency solution at the left fixed Lorentzian endpoint, and u_R the exact positive physical frequency solution initialized at the right fixed Lorentzian endpoint and propagated backwards. Each is unit-Wronskian normalized separately. At its own allowed endpoint the canonical positive-frequency condition has coefficient of modulus 1/√2 in the real growing-compatible cosine solution of that Airy basis, plus a sine coefficient of the same modulus with a relative imaginary phase. More explicitly, the leading allowed complex oscillator phase decomposes according to exp(±iΘ)=exp(∓iπ/4)[cos(Θ+π/4) ± i sin(Θ+π/4)], with an overall 1/√2. Since the basis transfer errors in the normalized value/derivative vector are o(1), each growing coefficient has modulus 1/√2+o(1), uniformly away from zero as k→∞. At the fixed Euclidean point its growing branch dominates its decaying branch exponentially. There is no fine-tuned cancellation of that growing coefficient from a positive-frequency complex initial condition.

Define
    I_L=∫_(η_-)^(η_m) √f dη, I_R=∫_(η_m)^(η_+) √f dη,
    S=I_L+I_R>0, κ_m=k√f(η_m)>0.
There are unit-complex phases L_k,R_k (including arbitrary endpoint phase conventions) such that at this same η_m the two actual solutions satisfy
    u_L = L_k (2κ_m)^(-1/2) exp(k I_L)[1+o(1)],
    u_L' = +κ_m L_k (2κ_m)^(-1/2) exp(k I_L)[1+o(1)],
    u_R = R_k (2κ_m)^(-1/2) exp(k I_R)[1+o(1)],
    u_R' = −κ_m R_k (2κ_m)^(-1/2) exp(k I_R)[1+o(1)].
The opposite derivative signs correspond to increasing versus decreasing physical conformal time into the barrier. These are two independent one-turning-point uniform solutions, not a global possibly ill-conditioned subtraction of large growing and decaying components. If one alternatively absorbs g into Ω+k^-2(𝓗'−𝓗²) in a shifted turning-point construction, the action shift is O(k^-2) since |Ω|^-1/2 is integrable near the original simple zeros; after multiplication by k it is o(1) and cannot alter the leading coefficient.

## 3. Wronskian fixes exact canonical squeezing prefactor regardless of phases

Because the u equation is in smooth normal form, its Wronskians are time-independent. On the right Lorentzian endpoint the evolved left physical positive mode decomposes exactly
    u_L=α_k u_R+β_k overline(u_R),
    W(u_R, overline(u_R))=i .
Hence |β_k|=|W(u_R,u_L)|. Evaluate at the single fixed Euclidean midpoint using the above true solution asymptotics. Opposing derivative signs yield a sum, not a difference cancelling the leading terms:
    W(u_R,u_L)=u_R u_L'−u_R' u_L
       = [2κ_m/(2κ_m)] L_k R_k exp[k(I_L+I_R)] [1+o(1)] .
It follows that the sharp physical squeezing coefficient is
    |β_k| = exp(k S)[1+o(1)],     |β_k|²=exp(2k S)[1+o(1)] .
This proves the leading coefficient one (for the specified standard incoming and outgoing positive-frequency endpoint normalizations), not merely the logarithmic rate. The exact Wronskian relation gives |α_k|²−|β_k|²=1, so also |α_k|~exp(k S). For the normalized real symplectic transfer S_k of the previous note, largest singular value σ_k=|α_k|+|β_k|, hence
    σ_k∼2 exp(k S) .
The inverse singular value tends to zero as its reciprocal. Thus the large mode squeezing is genuinely a property of the canonical transfer and the actual regular positive-frequency states, not one arbitrarily chosen growing real initial vector. This statement does not assert that the physical areal tensor h at every fixed observation phase has a universal nonzero coefficient: interference can suppress particular quadratures, whereas the Bogoliubov particle-number observable and largest singular value are phase-independent.

For the exact massless effective bounce the positive S already evaluated is (t_B/a_B)(π/2)₂F₁(2/3,1/2;2;−1)≈1.38060695778 t_B/a_B. Combining this exact prefactor with the rigorous no-WKB whole-transfer norm proof of the preceding note exhibits the same continuum Fock and finite-loss Sobolev obstruction, now quantitatively calibrated in terms of physical bounce-scale wave number. No alternative boundary-value continuation of the elliptic interval is being ruled out, and no continuum high-frequency estimate is promoted to a statement about the underlying full quantum gravity dynamics beyond its effective regime.

Proof status: stock DeformedTensorAiryPrefactor checks finite canonical determinant, Wronskian cancellation and squeezing identities; the regular dual ODE, uniform single-turning-point Airy asymptotics (standard analytic theorem with hypotheses noted), endpoint normalization and two-mode Wronskian argument are analytical. No singular numerical integration through Ω=0 or full Lean build has been used.
