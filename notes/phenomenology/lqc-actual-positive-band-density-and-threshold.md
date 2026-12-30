[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Absolute continuity, full positive-energy multiplicity and quantitative one-sided threshold detection

Consider the genuine whole-line self-adjoint realization A of the negative-exponential densitized LQC constraint. Let E denote *constraint energy*, not matter energy, scalar time, or a square root of the quantum evolution. Every such realization has purely absolutely continuous spectral measure on (0,∞). For every regular reality-preserving reflection U treated in the [anchor theorem](lqc-entire-band-one-clock-anchor.md), the multiplicity there is countably infinite. On approaching the actual physical threshold **from E>0**, the first analytic matching order determines explicit bounds with separated powers. These claims hold at all exponential slopes, including a=c, and for sources of arbitrary volume tails in a fixed finite clock interval. They do not determine the E<0 side or a unique nonzero density exactly at E=0.

## Uniform positive-energy estimate on actual far-past scalar propagation

For a true strong homogeneous solution V of (C*−E)V=0, in original scalar clock t=φ put

    H_E(t)=Θ+q exp(2at)N²+E,    S(t)=∥V'(t)∥²+<V(t),H_E(t)V(t)>.

S'(t)=2a q exp(2at)∥N V(t)∥²≥0. Since E>0, any solution with S(t₀)≤C² obeys ∥V'∥≤C, ∥V∥≤C/√E for **every** t≤t₀. This does not drop the moving large-volume wall. For a given finite scalar preparation F∈L²(I;K), let v be the true retarded solution of (C*−E)v=F and let V be the global homogeneous solution agreeing with v right of I. At a fixed t₀ right of I, S(t₀)≤C_I²∥F∥², uniformly for 0≤E≤E₀ on any bounded energy range by finite-interval strong Duhamel. The same bounds hold with C∥g∥_{Z₁} if homogeneous V is obtained from prescribed strict future traces g, uniformly on this bounded energy range, by the complete right scattering of the genuine H_τ with B replaced by B+E/a² or the strict Volterra construction.

Let χ_T transition smoothly from 0 to 1 on [−2T,−T] so its derivatives are O(T⁻¹), O(T⁻²). For large T, w=v−χ_T V is zero in the far future as well as the far past, and belongs to the full-line **minimal** domain. To verify the last step, w is strict on a compact scalar interval with C*w∈L². Cut off smoothly in volume at n≈M: the only commutator is the original neighbor link of order n² times a cutoff difference O(1/M), controlled in L² by the tail of the strict K₁ norm. Then mollify in scalar clock at finite volume, where the coefficients are regular. Thus it costs no assumption on which extension is used. Directly,

    (A−E)w=F−k_T,  k_T=−χ_T'' V−2χ_T' V',
    ∥w∥≤C_I√(T/E)∥F∥,
    ∥k_T∥≤C_I(T⁻¹ᐟ²+E⁻¹ᐟ²T⁻³ᐟ²)∥F∥.

Take h>0 small with h≤E and T=√E/h large enough for the slab. Then T≥E⁻¹ᐟ², and the spectral resolvent R=(A−E−ih)⁻¹ and ∥R∥≤1/h yield

    h∥R F∥² ≤ h[2∥w∥+h⁻¹∥k_T∥]² ≤ C_I E⁻¹ᐟ²∥F∥².            (1)

The spectral kernel on [E−h,E+h] is at least 1/(2h), so μ_{A,F}([E−h,E+h])≤2C_I h E⁻¹ᐟ²∥F∥². On compact intervals of (0,∞) the constants and admissible h are uniform. Interval coverings imply that every such F has locally absolutely continuous positive spectral measure. Compact-scalar sources are dense in the whole auxiliary space, so A has **no positive-energy singular spectrum whatsoever**, for *every* self-adjoint completion. Zero has separately been shown not to be an atom. Formula (1) alone is not a uniform upper bound at E=0.

## Matching detects a positive absolutely continuous density, not just an inverse moment

Now take A=A_U. At real E the retarded source has strict flux coordinates x_E,y_E in T=Dom D^{1/2}, and k_E=x_E−U*y_E. To bound its actual positive Poisson spectral density from below choose x'=D⁻¹ k_E, y'=U x'. Let W be the true homogeneous E solution with these strict future fluxes. Its energy norm at the fixed t₀ is bounded by C_U∥D⁻¹ᐟ² k_E∥, not by the dimension of a volume cutoff. The scalar-truncated test χ_T W belongs to Dom A_U since it is strict, vanishes to the far past, and its future trace is matched; this follows from the [all-future-source current criterion](lqc-whole-causal-threshold-moment-hierarchy.md), also when its forcing has a nonzero E W tail. On I the cutoff is one, and the mixed current gives

    |<χ_T W,F>|=2a|<x_E−U*y_E,x'>|=2a∥D⁻¹ᐟ²k_E∥².

In the future W is auxiliary-normalizable uniformly in strict data. Applying the same past cutoff estimates gives ∥(A−E+ih)χ_T W∥²≤C_U h E⁻¹ᐟ²∥D⁻¹ᐟ² k_E∥² at T=√E/h. Resolvent duality therefore yields, if k_E≠0,

    h∥(A−E−ih)⁻¹F∥² ≥ c_U √E ∥D⁻¹ᐟ² k_E∥².                    (2)

If k_E=0 (2) remains true with zero lower bound. Divide by π for Poisson normalization. By (1), the positive spectral measure has a density and the Poisson value converges to it at almost every positive E. Thus (1)–(2) bound that **actual** density. No claim is made of pointwise convergence at a prescribed exceptional energy.

In the anchor notation let p_E=P*((I−E R_T)⁻¹F), b(E)=p₋+D^{1/2}UD^{−1/2}p₊, B_F(E)=J(E)⁻¹b(E). One has k_E=(i/(2a))U*D⁻¹ᐟ² b(E). The injective bounded map D⁻¹ᐟ² U*D⁻¹ᐟ² enters (2). On the fixed reference clock window, the anchor map L gives a positive operator-valued density S_U(E)=d(L*1_E(A)L)/dE with ∥S_U(E)∥≤C/√E. More precisely on each positive compact subinterval this follows from (1) by polarization and simultaneous domination on a countable dense set in K; extend by continuity. By (2), for almost all sufficiently small positive E one has the simultaneous quadratic estimate

    <ξ,S_U(E)ξ> ≥ c√E ∥D⁻¹ᐟ² U*D⁻¹ᐟ² J(E)ξ∥².

J(E) is invertible throughout the small band. Therefore S_U(E) is injective, though not necessarily bounded below uniformly in all volume channels. Together with the proven cyclic whole-band anchor representation this identifies the true A_U positive spectral band with ordinary multiplication by E on L²((0,r);K,dE): map bounded multiplier f(A)Lξ to f(E) S_U(E)^{1/2}ξ. The actual spectral Gram proves isometry; the ranges of the fiber square roots are dense since the kernels vanish, and bounded characteristic multipliers supply density across energy. Thus multiplicity is dim K=ℵ₀ a.e. This construction works around every fixed E₁>0 as well: recenter R_T(E) analytically there and construct the finite-window anchor at E₁. The same finite-interval coercive observability for B+E₁/a² ensures source surjectivity; the ordinary current and fixed U domain are unchanged. A countable cover gives the claim on all of (0,∞). Isospectral type and multiplicity there do **not** equate responses of specified physical volume/clock preparations under different U.

## At the physical threshold: finite powers for *each* local source, and a critical-slope same-source contrast

For nonzero F∈L²(I;K), let m≥0 be the vanishing order of B_F(z) at zero; equivalently b(z) has that order because J(0)=I. It is finite by the earlier causal factorial inverse-moment theorem. If B_F(z)=z^m(b_m+O(z)), b_m≠0, then ∥D⁻¹ᐟ² k_E∥≥c_F E^m for all small positive E, since its leading coefficient is the image of b_m under an injective operator. On the other hand the **exact** positive density is <B_F(E),S_U(E) B_F(E)> by the anchor representation, not a bound with an order-zero source norm substituted for its vanishing coefficient. Consequently for almost every sufficiently small E>0,

    c_F E^{2m+1/2} ≤ dμ_{A_U,F}/dE(E) ≤ C_F E^{2m−1/2}.

Integrating yields the quantitative one-sided physical-energy window

    c'_F ε^{2m+3/2} ≤ μ_{A_U,F}((0,ε)) ≤ C'_F ε^{2m+1/2}.       (3)

For each m one can realize that order by taking C^m g with a smooth compact scalar/finite-volume g of nonzero mismatch. In particular if U,V are two distinct regular compatible reflections, one can choose exactly the *same* actual source on any preassigned finite I to be matched for U but unmatched for V. For that source m_U≥1 and m_V=0. Estimate (3) proves

    μ_{A_V,F}((0,ε)) / μ_{A_U,F}((0,ε)) ≥ c_F/ε

for all sufficiently small ε, at **all slopes**, including precisely a=c. Both masses themselves are positive; no point-spectrum effect is used. The result does not require the distinct global states to share unknown negative-energy spectral parameters, and tests positive intervals with the identical compact source, not separately tuned incident waves. The normalizations and limits of the ordinary group average at exactly zero are still open in general: the density exponents are bracketed one power apart, and (3) addresses the E>0 side only.

Targeted Lean 4.37.1: `LQCExponentialPositiveClockBandDensity.lean` checks the true D-weighted dual-energy probe, balanced scalar cutoff time with positive denominator clearing, and comparison of successive threshold powers. Monotone strong energy, actual graph inclusion, Hilbert resolvent/Poisson bounds, direct-integral spectral representation and absolute continuity are analytic.
