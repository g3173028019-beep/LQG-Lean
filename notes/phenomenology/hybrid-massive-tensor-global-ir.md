[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual complete massive hybrid LQC tensor propagation: infrared threshold transfer and exact resonance/nonresonance classification

Use the genuine massive standard LQC effective trajectory and hybrid tensor s_h of hybrid-massive-scalar-global-resonance.md, with both massive oscillatory matter-like tails. The preceding global UV packet proved the complete compact-torus tensor Fock in/out map and finite UV produced energy. Here analyze the complementary continuum infrared end. The raw mass contains a phase-oscillating term of the same order as its dust inverse-square mean, so simply matching an averaged pressure is not a proof. We instead use the exact physical-area canonical variables and the actual metric scale, for which the hybrid correction is genuinely higher order. This yields the exact generic small-k coefficient as a zero-mode transfer, and proves the alternative coefficient and finite particle/energy IR if that transfer vanishes. We do not assert which exceptional resonance is realized for every specified massive inflaton bounce; the classification is exhaustive.

## 1. Exact physical-area system removes the nondecaying relative pressure oscillation

The genuine tensor comparison s_d=−a''/a of the same LQC effective geometry, by exact Friedmann equations, is
```
s_d=−(4πG/3)a² ρ(1+2ρ/ρc)+4πG a² P(1−2ρ/ρc).
```
The actual hybrid mass s_h=−(4πG/3)a²(ρ−3P) thus satisfies
```
Δ=s_h−s_d=(8πG/(3ρc))a² ρ(ρ+3P).
```
This is the actual source difference, including the sign of the physical pressure. Use canonical variables h=μ/a, p_h=a² h' on the physical hybrid wave. Its exact equation and Wronskian are
```
h'=p_h/a²,  p_h'=−a²(k²+Δ)h,
W(μ_1,μ_2)=h_1 p_(h,2)−p_(h,1)h_2.
```
The previously proved massive tails and conformal-time relation give, on each tail with outward s=|η| and a constant shift σ=s+s0,±,
```
a=α_± σ²(1+O(σ^-3)),   α_±=a_±³/9>0,
Δ=O(σ^-8),    a² Δ=O(σ^-4),    a^-2=O(σ^-4).
```
Specifically a(t)=a_± |t|^(2/3)(1+O(1/|t|)), η=±3|t|^(1/3)/a_±+η0,±+O(|t|^-2/3), and ρ=O(t^-2)=O(σ^-6). Thus no smallness assumption about the phase-oscillating O(σ^-2) piece of the canonical mass is needed. The physical-area system uses actual a and the **difference** Δ, which is higher order.

At k=0 both entries of the first-order (h,p_h) matrix are absolutely integrable on either tail, and locally smooth finite globally, hence its full transfer is bounded with bounded inverse over the entire line. The real distinguished decaying-end solutions d_L,d_R of the canonical μ equation have physical h asymptotics h_L^d∼σ^-3 on the left, h_R^d∼σ^-3 on the right; corresponding p limits +3α_L², −3α_R² by the outward derivative orientations. They are uniquely obtained by solving the integrable tail first-order system with limit h=0, indicated constant p. This is an ordinary Volterra fixed point on a sufficiently late tail (integral norm O(σ^-3)), and extends by the exact actual finite-time ODE. The second asymptotic solution on each end has nonzero limiting h; no arbitrary matching convention is used. Define the actual real zero transfer constant
```
C_h=lim_(η→+∞) h_L^d(η).
```
It exists by integrable physical-area coefficients and is determined by the actual massive background including bounce. At right infinity
```
W(d_R,d_L)=3 α_R² C_h.
```
If C_h=0, d_L and d_R are proportional nonzero real solutions and both are L² in canonical μ across both tails, by μ∼α/σ. Conversely zero W means this true threshold eigen-solution. We call this the resonance case (in fact an L² zero mode).

## 2. Controlled matching to the genuine dust Bessel tails, not a raw oscillatory potential truncation

On either outward coordinate σ let a0=α σ², set y=a0 h and w=p_s/a0, where p_s=a² dh/ds (outward sign). Then exact system is
```
d/dσ (y,w) = [[2/σ, a0²/a²],
                         [−(a²/a0²)(k²+Δ), −2/σ]] (y,w).
```
Relative to the exact dust reference (a=a0, Δ=0) the two off-diagonal differences satisfy
R_12=O(σ^-3), R_21=O(k²σ^-3+σ^-8).
The dust reference has normalized Jost y=exp(±ikσ)(1±i/(kσ))/√(2k) (outward positive/negative frequency as appropriate), w=y'−2y/σ. Thus it is order-3/2 Hankel, and compares directly to the actual incoming/outgoing positive-frequency Jost mode since a/a0→1 and the exact mass is L¹; the shift σ vs η amounts to a harmless phase exp(±ik s0) which can be removed consistently for the expansion.

Here are uniform Volterra estimates including a differentiable energy expansion. Use real dust reference bases d_k,g_k normalized at small kσ by d_k→σ^-1 and g_k→σ²:
```
d_k=k Im[e^(ikσ)(1+i/(kσ))],
g_k=−3 k^-2 Re[e^(ikσ)(1+i/(kσ))].
```
Their Wronskian magnitude is exactly 3, with w-components obtained by y'−2y/σ. For kσ≤1 their y and w bounds are respectively (C/σ,C/σ²) and (Cσ²,Cσ); for kσ≥1 they become (Ck,Ck²) and (Ck^-2,Ck^-1). These follow from the exact elementary functions and their derivatives. The reference transfer G_k(s,t) is their fundamental matrix at s times the inverse at t, with constant determinant. In s≤t≤1/k its entries are bounded by the corresponding products, for example
G_11≤C(s²/t²+t/s), G_12≤C(s²/t+t²/s),
G_21≤C(s/t²+t/s²), G_22≤C(s/t+t²/s²).
For s≤1/k≤t, relative to component weights Y_1(s)=1/s,Y_2(s)=1/s², the columns are at most C/k and C/k² respectively; for s,t≥1/k the analogous bounds use weights k,k².

Let Y_ref,k=k^(3/2) times the normalized dust Jost state and solve backward the actual perturbed Volterra system from infinity with the same scattering normalization. In weighted norm Y_1=max(1/s,k), Y_2=max(1/s²,k²), on s≤t≤1/k the kernel norm is bounded after division by output weights by
C[t·t^-3·t^-2 + t² (k²t^-3+t^-8) t^-1]
=C[ t^-4+k² t^-2+t^-7].
For t≥1/k the bound becomes C[k t^-3+k^-1 t^-8], whose integral is O(k³). Thus on an initial tail s≥S, kS≤1, the Volterra norm is O(S^-3) uniformly (for s beyond 1/k the same tail estimates hold). It is a contraction for fixed large S. The actual Y_k has the corresponding bounded weights and approaches the dust reference at tail location s=L with weighted relative error O(L^-3) if kL≤1. This identifies it with the actual positive Jost mode already known to exist; the asymptotic matching at infinity fixes that solution uniquely. Crucially this proof never treats the raw O(σ^-2) oscillating mass term as a small absolute perturbation.

Fix L_k=k^-1/3, shifting by the tail constants harmlessly. Then kL_k→0 and k² L_k^5→0. At L_k the scaled dust Jost state has
k^(3/2) y= ± i/(√2 L_k)+O(k² L_k), 
k^(3/2) w= ∓ 3i/(√2 L_k²)+O(k²)
for the respective phase choices. In the physical (h,p_h) variables this implies the correctly oriented scaled decaying tail data, up to a vanishing error. The exact k=0 transfer on h,p_h is uniformly bounded (§1). Its k-dependent difference is only lower-left −k² a², of integrated size O(k² L_k^5) across the inner interval (a²=O((1+|η|)^4)). Variation of constants gives actual convergence of the scaled Jost states on compact η intervals to the indicated pure zero decaying-end states:
```
k^(3/2) μ_L^+(k,η) → [i/(√2 α_L)] d_L(η),
k^(3/2) μ_R^+(k,η) → [−i/(√2 α_R)] d_R(η),
```
with their canonical conjugate components. Constant shift phase conventions tend to one and do not affect the leading result.

## 3. Generic exact low-frequency transfer and infrared physical consequence

For common in/out Wronskian normalization W(μ_R^+,conj μ_R^+)=i, 
β_k=W(μ_R^+,μ_L^+)/i. The compact convergence just proved and the exact zero Wronskian yield
```
lim_(k↓0) k³ β_k = −i (3 α_R/(2 α_L)) C_h.
```
This is a true massive-hybrid complete-background infrared coefficient expressed through the exact **one** source zero-mode transfer C_h, not a dust-averaged bounce approximation. If C_h≠0 the actual continuum IR produced particle and energy measures diverge, since |β|²∼(9α_R² C_h²/(4α_L²))k^-6 and the respective measures are k²dk and k³dk. On the actual spatial three-torus, there is no sequence of positive k tending to zero (zero tensor mode excluded by the perturbative setup), so the full torus in/out tensor Fock result of the UV note remains true.

For the actual dressed-metric comparison Δ=0, the zero solution is explicitly h_L^d=3α_L²∫_(-∞)^η a^-2 dη, hence C_h=3α_L²∫_R a^-2 dη>0. This is the exact generic coefficient for that comparison on the same massive background, not a statement equating it to the hybrid case. For hybrid the pressure-dependent Δ may tilt the transfer; the exact condition C_h≠0 is needed. A sufficient nonresonance estimate follows directly from the zero-system Volterra equation: h_L^d=3α_L² F(η)−∫_(-∞)^η (F(η)−F(t)) a²(t)Δ(t) h_L^d(t)dt, F=∫_(-∞)^η a^-2, total I=F(+∞). If I||a²Δ||_1<log2, the error from the positive metric solution is less than 3α_L² I, so C_h>0. No claim that all massive bounce data meet this sufficient condition is made.

## 4. Exact alternative if the true zero transfer vanishes

We now strengthen the matching to first order in k² on compact intervals, to settle the otherwise missing resonance infrared case. Rephase the scaled canonical Jost states in §2 to remove the constant shifted-tail phase and their fixed ±i/(√2α) factors; then they have real zero limits d_L,d_R. Denote these real-normalized scaled states u_L(k),u_R(k). We claim on each compact η interval
```
u_ε(k)=d_ε+k² w_ε+o(k²),  ε=L,R,
w_ε''+s_h w_ε=−d_ε,
w_ε=O(σ),  w_ε'=O(1) on its own tail.
```
Here the first k² coefficient is real. Justification in the tail Volterra system:

* On s≤t≤1/k the real reference functions d_k,g_k are entire even functions of k at fixed s; expansion of the exact elementary sin/cos functions gives the difference of G_k−G_0 divided by k² bounded by C t² times the corresponding zero transfer estimates used in §2. Their entrywise derivatives at k²=0 converge on each finite interval. The rephased scaled Jost reference difference quotient itself is bounded in the higher weights (s,1) and has a real limit: its incoming/outgoing imaginary component after this real normalization starts at k³ times the growing reference mode, which is o(k²) at fixed s.
* Split at t=1/k. For t beyond this, the actual tail integrals are O(k³) relative to the decaying weights at every fixed s, by §2; the corresponding zero tail integrals after 1/k have the same bound (kernel envelope t,t² and zero weights). Dividing by k² gives a vanishing O(k) term at fixed s.
* On S≤s≤t≤1/k subtract the two Volterra equations and divide by k². The unknown difference quotient is acted on by G_k R(k). In the higher weights y∼s,w∼1 its norm is still O(S^-3) uniformly: output division gives kernel envelopes at most C t/s² and C t²/s², while R source bounds are O(t^-3) and O(k² t^-2+t^-7); integration gives O(s^-3+k/s²), with k≤1/s. Thus it is again a contraction. The forcing from (G_k−G_0)/k² times R(0)Y_0 is dominated by the preceding envelopes times t² and true zero sources O(t^-5),O(t^-9), which is integrable (largest t power t^-2 after combining). The additional R_21 difference /k² is O(t^-3) times zero solution O(1/t), giving kernel O(t^-2) in the relevant integral. All forcing terms converge at fixed s by dominated convergence on compact and integrably controlled tails. The derivative reference in the higher weights supplies its finite limit. Hence difference quotients converge locally by the contraction (or convergent Neumann series), with the stated global (s,1) bounds for the limit in canonical y,w. Returning from y,w to μ,μ' using actual a/a0 and its first derivative preserves O(s),O(1). Differentiating the actual ODE then gives the displayed inhomogeneous equation. Extension through any finite interior interval is ordinary smooth dependence on k² of its exact linear ODE.

Now if C_h=0, d_R proportional to d_L and their Wronskian vanishes. Both d functions decay σ^-1 with derivative O(σ^-2) at the respective ends (also at opposite end by proportionality). The derivative solution w_L grows at most σ on its own end, so W(d_R,w_L)→0 at −∞; W(w_R,d_L)→0 at +∞. Differentiating the canonical zero equations gives the exact identities
```
[W(d_R,w_L)]'=−d_R d_L,
[W(w_R,d_L)]'=+d_R d_L.
```
Integrate respectively from left infinity to a common finite point and from that point to right infinity:
```
W(d_R,w_L)+W(w_R,d_L)=−∫_R d_R(η)d_L(η)dη.
```
The integral is finite and nonzero because d_R and d_L are proportional nonzero real L² functions. Thus
```
W(u_R(k),u_L(k)) =
   − k² ∫ d_R d_L dη +o(k²)
```
in the real-normalized comparison. Restoring the ±i/(√2α) scaled Jost factors, the alternative exact leading law is
```
β_k = [i/(2 α_L α_R)] k^-1 ∫_R d_R d_L dη + o(k^-1)
                    if C_h=0
```
up to the common phase conventions (shift phases tend to 1). This is a nonzero coefficient even at the possible zero-mode resonance. In this case the continuum infrared particle and energy integrals both converge, by k²|β|²=O(1) and k³|β|²=O(k).

Thus the full massive hybrid tensor continuum infrared behavior is completely classified by the true zero transfer C_h: generically k^-3 if nonzero, and k^-1 with explicit integrated zero-mode coefficient if it vanishes. Combined with the proven global UV k^-9/4 envelope, this gives the exact criterion for finite continuum in/out particle count and produced conformal energy. Determining which massive bounce data satisfy the zero-transfer condition is a distinct zero-energy background-dependent problem; no unverified nonvanishing claim or numerical scan is used.

## Scope

All tensor modes propagate through the actual massive hybrid effective background, with ordinary complete torus in/out Fock unitarity already established in the UV packet and rigorous continuum infrared classification here. The scalar massive tails have the distinct resonance established earlier and are not silently assigned tensor out vacua. This is the true effective perturbation equation on the source background, not the full microscopic coupled constraint, nor a claim of equivalence among hybrid/dressed/deformed schemes.

Lean boundary: HybridMassiveTensorGlobalIR.lean checks the actual hybrid-dressed mass difference, canonical Wronskian preservation, dust tail Wronskian, exact zero transfer and inhomogeneous derivative Ward identities. Uniform Volterra matching, first energy derivative, true zero-mode connection and infrared Fock classification are analytic proofs.
