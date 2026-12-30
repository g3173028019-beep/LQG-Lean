[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantum fluctuation propagation and density-saturation tradeoff at the actual radiation-LQC bounce

This builds on the rigorous original-operator semiclassical packet theorem of radiation-lqc-semiclassical-bounce.md for Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), original Eqs.36,42–46,69–71. It is not just a repeated mean trajectory: we prove actual quantum covariance and the leading nonzero density deficit at the physical holonomy bounce for an explicit Gaussian family. The result links relational volume fluctuations to the bounded gravitational density observable corresponding to the source Eq.50. We use the positive compression of that holonomy function on the specified positive semilattice; endpoint variants that differ only by a bounded finite-site term do not change the leading result. The genuinely different square-sandwich density ordering in radiation-lqc-soft-site-density.md is not identified with this observable.

## 1. One order sharper true square-root packet approximation

Recall h=4/V_*, λ=V_*^(2/3), s_n=ν_n/V_*, A_h=H_ε/λ², and the original physical unitary U_h(τ)=exp(iτ√A_h/h), ΔA_γ=τ V_*^(1/3)/(4√κ₀). The selected compact classical orbit (q(τ),p(τ)) crosses p=π once, has E₀=g₀²=P(q,p)>0 constant with P=4q^(4/3)sin²(p/2), g=√P and true effective Hamiltonian G=−g. Let T_h be the phase, cutoff and sampling map of the preceding note. The previous packet proved sup||U_hΨ_h(0)−T_h a₀||=O(√h), with a₀ the quadratic transported Gaussian. To get a genuine leading covariance rather than only concentration, improve the norm residual by one half-power as follows.

The actual Jacobi midpoint coefficients are smooth in (s,h) on every fixed compact positive volume region. Taylor of the finitely many shifts through order three in √h gives on a sampled Schwartz envelope
    A_h T_h a=T_h[(E₀+√h L₁+h L₂+h^(3/2)L₃)a]+O_(ℓ²)(h²),
where L₁, L₂ are the already derived linear and Weyl-quadratic expressions in y,D_y, and L₃ is a polynomial differential operator of degree at most three with smooth finite coefficients along the orbit. This follows directly because each factor of √h from the expansion comes from y or ±∂_y; the actual midpoint correction of order h² in the coefficients cannot enter L₃. The Taylor remainder is bounded in sampled norm by finitely many Schwartz seminorms, and the cutoff derivative terms are exponentially small for the Gaussian and all its polynomially modified envelopes. Iterating the exact finite shifts through order four, with the same compact positive support and bounded coefficient control (as in the preceding note), yields ||(A_h−E₀)^4 T_h a||=O(h²). No application of an unbounded operator to a free uncontrolled error is needed.

For the actual function f(λ')=√λ' on λ'≥0, its global cubic Taylor polynomial at E₀ has remainder bounded by C_(g₀)|λ'−E₀|⁴ on the entire nonnegative spectrum. One can use ordinary Taylor near E₀ and uniform boundedness of the ratio on the complementary closed intervals, or the following exact identity with z=√λ':
    16g₀⁵[z−g₀−(z²−g₀²)/(2g₀)+(z²−g₀²)²/(8g₀³)−(z²−g₀²)³/(16g₀⁵)]
       =−(z−g₀)^4(z²+4zg₀+5g₀²).
Since z+g₀≥g₀ this gives the global polynomial remainder bound directly. The true spectral theorem, plus the finite shift power estimates, therefore gives an actual square-root expansion through h^(3/2) with O_(ℓ²)(h²) remainder. Its coefficient at h^(3/2) is a polynomial differential operator K₃(τ) in the envelope. The sign appropriate to U_h is included by taking K₃ for −√A_h. The lower coefficients are exactly the ones established before, [G,ℓ_G,Q_G]. No explicit new assumption about a semiclassical spectral cutoff is used.

Define a₁ by i∂_τ a₁=Q_G a₁+K₃ a₀, a₁(0)=0. Since the finite-time quadratic metaplectic propagator transports Schwartz functions and preserves the polynomial-Gaussian class, a₁ exists as an inhomogeneous time integral and is a polynomially modified Gaussian with uniformly bounded seminorms on the compact time interval. One may also obtain this by transporting each polynomial in y,D_y with the linear symplectic flow, reducing the forcing to finitely many coupled coefficient ODEs. The proposed corrected packet Φ_h=T_h(a₀+√h a₁) now has true residual in ih∂_τ+√A_h of order h², because the order-h^(3/2) residual is precisely canceled by this inhomogeneous equation. The phase and action derivatives are as before. A shifted-grid midpoint Riemann estimate through second derivative for the Schwartz |a₀|² gives ||T_h a₀(0)||=1+O(h) (grid spacing in y is √h; the cells centered at the grid points cover the line up to exponentially small cutoff error). Initial exact normalization changes the norm by O(h). Actual unitary Duhamel consequently gives the sharper estimate
    sup_(0≤τ≤T)||ψ_h(τ)−T_h(a₀+√h a₁)||=O(h),
with ψ_h the true original positive-clock quantum solution of the exactly normalized physical initial state. This step is necessary for fluctuation observables growing like h^-1/2 in norm, and not assumed from the earlier weaker concentration estimate.

## 2. True bounded relational fluctuation operators

Let F(s) be a fixed bounded smooth nonnegative function equal to s in a neighborhood of the entire compact q orbit, and denote the original diagonal relational operator at the physical slice by F_h. This is a bounded window of the actual rescaled physical volume; choosing it is necessary to avoid claiming unbounded moment convergence solely from a Hilbert norm estimate. Let S be the usual positive semilattice unilateral shift Sδ_n=δ_(n+1), so S*ψ_n=ψ_(n+1). The true holonomy shift e^{±2ib} in the original ν labels changes ν by four; its compressed operators are S,S*. Define the bounded holonomy combination at the corresponding clock slice,
    B_(h,τ)=[e^(−ip(τ)) S*−e^(ip(τ)) S]/(2i).
This is self-adjoint and has principal local symbol sin(p'−p(τ)), where p' is the phase variable, not a derivative. It measures the local connection fluctuation about the background phase p(τ).

On the transported packet the first fluctuations satisfy, uniformly in τ,
    (F_h−q)T_h a/√h=T_h(y a)+o(1),
    B_(h,τ)T_h a/√h=T_h(D_y a)+O(√h),
by the actual shift expansions and the cutoff being one near the orbit. The original wave envelope correction √h a₁ contributes o(1) to both right-hand sides by their Schwartz seminorm bounds. The two original operators divided by √h have operator norm O(h^-1/2), hence the difference between their action on the exact true state ψ_h and on Φ_h is O(√h) by section 1. It follows in Hilbert norm that these true normalized fluctuation vectors approach the sampled Gaussian fluctuation vectors T_h(y a₀),T_h(D_y a₀). Riemann summation preserves their inner products in the limit, and the true state differs in norm from T_h a₀ by O(√h). As the transported centered Gaussian remains centered, the exact mean fluctuations vanish in the limit, and the full symmetrized covariance matrix divided by h satisfies
    h^-1 Cov_ψ(F_h,B_(h,τ)) → Σ(τ),
    Σ_qq=||y a₀||², Σ_pp=||D_y a₀||²,
    Σ_qp=Re<y a₀,D_y a₀>.
This is the true quantum covariance of specified bounded physical relational observables, not a Gaussian assumed from an effective theory. It uses the actual original positive-frequency clock unitary. No statement about every state or arbitrary volume-window choice outside the orbit is made.

The quadratic evolution transports the envelope operators by the linearized classical Hamilton flow M(τ), which is symplectic by the Hamiltonian Hessian equations. Therefore Σ(τ)=M(τ)Σ(0)M(τ)^T. In particular det Σ=1/4 for an initial pure minimum uncertainty Gaussian (including squeezed preparations). As an additional physical calibration, the normalized positive physical clock momentum √A_h is conserved exactly, and its leading variance divided by h is the variance of ℓ_g=g_q y+g_p D_y at initial time by the true square-root packet expansion. This quadratic variance is also transported exactly by the linearized flow because the classical g is conserved; differentiating g composed with that flow proves the dual covariance relation. At the holonomy bounce p=π we have g_p=0 and g_q=(4/3)q_b^(-1/3), so the clock momentum variance coefficient equals g_q² Σ_qq(bounce). This is a concrete fluctuation prediction linking the conserved matter clock and the finite relational volume window at the bounce.

## 3. Leading actual gravitational holonomy density deficit

On the specified positive semilattice take the bounded gravitational holonomy density ratio corresponding to source Eq.50 by compression of sin² b:
    R=(2I−S−S*)/4, 0≤R≤I.
For the original phase convention p=2π−2b it has principal symbol sin²(p/2)=sin² b. Since S is an isometry, the positive complement has the exact factorization
    I−R=(I+S)^*(I+S)/4.
This form also shows directly that the spectral endpoints cannot be normalizable eigenvectors: (I−S)ψ=0 or (I+S)ψ=0 forces zero via the first component and recurrence. The operator is bounded and self-adjoint on the physical slice and its relational translates are legitimate in the source's deparametrization picture. If one adopts instead a bounded local-endpoint completion of the holonomy function, the following leading result is unchanged because the true state has O(h²) probability in any fixed endpoint neighborhood by section 1 and the packet cutoff.

At the actual effective bounce instant τ_b (within the chosen scaled time interval), p=π. The shifted envelope S carries the phase e^(−ip)=−1. Hence the true packet complement amplitude is
    (I+S)T_h a₀=√h T_h(∂_y a₀)+O_(ℓ²)(h),
up to an irrelevant global sign, with the same conclusion for a₀+√h a₁ because the correction contributes O(h) after the leading constant cancels. The exact state's difference in norm is O(h), and ||I+S||≤2, so this leading √h vector is also valid on the actual unitarily evolved ψ_h. The exact density result is
    1−<R>_(ψ_h(τ_b))=(h/4) Σ_pp(τ_b)+o(h).
Thus the expectation of the actual bounded gravitational density approaches the critical value with a determined *positive* quantum deficit coefficient, not exact saturation by any normalizable packet. This analytic fluctuation theorem is consistent with the source's genuine upper bound while giving much more than a numerical trajectory plot. The actual density is ρ_c R; the normalized deficit stated removes that fixed constant.

Together with the true volume window covariance and det Σ=1/4, we obtain the asymptotic tradeoff
    lim_(h→0) h^-2 Var_ψ(F_h)(1−<R>_ψ)
       = (1/4) Σ_qq Σ_pp
       = 1/16 + (1/4)Σ_qp² ≥ 1/16
at the actual scaled bounce for this selected pure Gaussian family. Equality is possible at the leading coefficient by choosing the initial squeezed Gaussian as the inverse linearized-flow image of a centered real Gaussian at the bounce (Σ_qp=0 then); it is not an all-state universal inequality or a statement about the distinct density ordering considered earlier. It quantifies why shrinking volume fluctuations at the bounce increases the leading deficit in the bounded holonomy density and vice versa. At general times the same covariance transport holds, but the special first-derivative zero of the density at the bounce is what makes the h-order deficit robust.

## Status

Finite Lean companion RadiationLQCBounceFluctuation checks exact covariance determinant and positive-spectral square-root Taylor algebra. Infinite norm and covariance asymptotics remain rigorous analytical arguments, using the original self-adjoint operator proven earlier. This is a true fluctuating quantum observable result in a constructed semiclassical family, on fixed finite scaled clock intervals including the bounce. It does not prove arbitrary unbounded relational volume moments, asymptotic cosmic recall for all states, or nonlinear quantum-cosmological backreaction.
