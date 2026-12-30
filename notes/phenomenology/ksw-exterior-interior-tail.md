[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Compact radiation at actual KSW past null infinity already forces outgoing-inner-horizon H¹ failure at every strict mass

This closes the exterior-source gap left explicitly open by ksw-interior-scalar-delay.md for a physically precise scattering class. Use the same ordinary minimally coupled spherical scalar and the original effective KSW vacuum [Kelly–Santacruz–Wilson-Ewing arXiv:2006.09302v3, §§IV.2–IV.5](https://arxiv.org/html/2006.09302v3), with 0<α<27/16, in dimensionless coordinates. Incoming radiation is any real smooth compactly supported profile f(v) at past null infinity with integral nonzero, and no incoming past-event-horizon radiation or independent incident signal on the other exterior. This is an actual exterior scattering problem, not assuming a positive incoming event-horizon tail or a Price law. We prove a zero-frequency nonanalyticity in the exterior transmission and combine it with the previous true interior transfer. This is enough to rule out local regular H¹ at the outgoing inner horizon for every strict mass, without needing a precise pointwise late-time Price asymptotic or an all-angular scattering theorem.

## 1. Actual exterior scattering and causal compact radiation

In the exterior x>H use the dimensionless genuine tortoise dx/ds=F(x),
    F=1−2/x+α/x⁴, H³(2−H)=α, H>3/2.
The canonical spherical field ψ=xφ obeys
    ψ_tt−ψ_ss+V(s)ψ=0, V=FF_x/x.
Here V>0 because F>0 and F_x=2/x²−4α/x⁵>0 outside H (the latter follows from H³>2α). At the left horizon V=O(e^(2κ_+s)); at the right infinity
    x=s−2log s+O(1),
    V(s)=2/s³+O(log s/s⁴).
These statements follow directly from the exact F and its tortoise integral; in particular the coefficient 2 is not a Schwarzschild approximation at finite radius. The real operator −d²/ds²+V is nonnegative and self-adjoint on the ordinary free H² domain since V is real bounded.

For nonzero real k define Jost functions f_-(s,k)~e^(−iks) at the left, f_+(s,k)~e^(iks) at the right. The scattering solution with unit right incident wave is T(k) f_-(s,k), where
    T(k)=2ik/W(f_-,f_+).
The Wronskian uses W(a,b)=ab′−a′b. At the right,
    T(k)f_-(s,k)=f_+(s,−k)+R(k)f_+(s,k).
Conserved real-frequency flux gives |T|²+|R|²=1. The standard half-line Volterra equations (kernel sin(kΔs)/k) yield both Jost waves for real k; for Im k>0, the usual exponential-normalized kernel provides analytic solutions at every finite matching point. W has no zero in the open upper half-plane: its vanishing would make a nonzero solution square-integrable at both ends and hence an eigenvector of the nonnegative self-adjoint operator with eigenvalue k², impossible for Im k>0 (nonreal or negative). We establish its continuous nonzero limit at zero below.

For precision the exterior solution to our compact incoming profile can be constructed directly, and its causality does not depend on a frequency-integral interpretation of formal scattering data. Start at time t₀→−∞ with free incoming data ψ(t₀,s)=f(t₀+s), ψ_t(t₀,s)=f′(t₀+s), compact in s. The error equation relative to the free incoming field has source −V(s)f(t+s). Its L²(ds) norm is O(|t|^-3) at sufficiently early t, since the packet lies at s≈−t and the actual V has that tail. The ordinary positive-energy Duhamel estimate therefore constructs the limiting exact incoming wave in the energy norm and gives unique approach to the free incoming wave as t→−∞. The nonzero V on any compact s interval controls the local field itself from energy along with its derivatives. Finite propagation of the hyperbolic wave equation preserves ψ(t,s)=0 for v=t+s earlier than the beginning of support of f. This limiting solution is the causal exterior scattering solution with no incoming past-horizon wave.

Its real-frequency formula is precisely
    ψ(t,s)=∫ e^(−ikt) T(k)f_-(s,k) f̂(k) dk/(2π),
    f̂(k)=∫ e^(ikv) f(v)dv.
One can verify this against the just-constructed solution without any completeness assumption about scattering bound states. Indeed on the right the Jost approximation errors of f_+(s,±k) relative to e^(±iks) are O(1/s), and their first derivative errors O(|k|/s+1/s²), uniformly in real k for sufficiently large s. On the left the corresponding errors of f_- are O(e^(2κ_+s)) and O((1+|k|)e^(2κ_+s)). These estimates follow from |sin(kΔ)/k|≤|Δ| in the half-line Volterra equation, factorial majorants, and the differentiated cosine kernel; alternatively factor out the plane wave and differentiate the exponential-normalized kernel. The integral errors therefore have small energy on both distant half-lines uniformly in t by rapid decay of f̂ and |T|,|R|≤1. At fixed compact s interval the Jost waves and their derivatives are bounded by C(1+|k|), so the integrated wave and derivatives tend to zero as t→−∞ by the Riemann–Lebesgue lemma and dominated convergence locally. The right outgoing and left transmitted comparison wave packets carry energy at t→−∞ only in the tails of their L² time derivatives (their transforms are respectively R f̂ and T f̂ with real-frequency bounded coefficients); these contributions go to zero on the respective distant half-lines. The right direct incoming packet approaches f(t+s) exactly. Potential-energy terms on the distant half-lines are also arbitrarily small from bounded fields and integrable V. Thus the Fourier solution approaches the same free incoming packet in the actual conserved energy as t→−∞, and uniqueness of the energy difference (zero limiting norm) proves equality. In particular the future event horizon profile, in ψ normalization, is
    g(v)=∫ e^(−ikv) T(k) f̂(k) dk/(2π).
The left Jost error estimate proves this limit for each finite v; g has no support before the incoming signal and is smooth bounded, vanishing at infinity, with weighted Fourier amplitudes integrable to every polynomial order. No late-time decay asymptotic has been assumed.

## 2. Exact exterior threshold resonance exclusion and the first nonanalytic term

At k=0 both true regular Jost functions are explicit:
    f_-(s,0)=x(s)/H,
    f_+(s,0)=x(s)∫_s^∞ x(u)^(-2)du.
Since x_ss=Vx, these solve the same equation and have the required zero-energy asymptotic normalization. Their Wronskian is W₀=−1/H. Thus the zero-energy exterior transfer has no threshold resonance (contrast the trapped corridor, which does). We need more than its leading transmission slope.

Take k=iσ, σ>0 small. For a fixed S>1 and all s≥S, the exponentially normalized right Jost function m_σ(s)=e^(σs)f_+(s,iσ) solves the actual Volterra equation
    m_σ(s)=1+∫_s^∞ K_σ(t−s)V(t)m_σ(t)dt,
    K_σ(l)=(1−e^(−2σl))/(2σ),  K₀(l)=l.
For every σ≥0, 0≤K_σ(l)≤l, so the iterates have a common convergence bound exp(∫_S∞(t−S)V(t)dt) and m₀(t)=1+O(1/t) at infinity. Define
    J_σ(s)=∫_s^∞ [K_σ(t−s)−(t−s)]V(t)m₀(t)dt,
    b_σ=σ log(1/σ).
Uniformly on s≥S, |J_σ(s)|≤C b_σ for σ sufficiently small, using |K_σ(l)−l|≤min(σl²,l), V(t)=O(t^-3) and bounded m₀. For each fixed finite s there is the exact limit
    J_σ(s)/b_σ → −2.
Here is the proof of the coefficient. Fix large A and small ε>0, and split the integral at t=A and t=ε/σ. On the bounded first interval its contribution is O_A(σ). On A<t<ε/σ use
    K_σ(t−s)−(t−s)=−σ(t−s)²[1+O(ε)]
and V(t)m₀(t)=(2+o_A(1)) t^-3, while (t−s)²/t²→1 uniformly as A increases. Integrating σ/t gives σ log(1/σ) plus O_(A,ε)(σ), with coefficient −2 up to errors tending to zero as ε→0 and A→∞. Above ε/σ the absolute bound by (t−s)V(t)m₀(t) has integral O(σ/ε), negligible relative to b_σ at fixed ε. This establishes the limit with the exact geometric large-radius coefficient and no uncontrolled expansion at t≈1/σ.

Subtracting the two Volterra equations,
    m_σ−m₀ = J_σ+K_σ[V(m_σ−m₀)].
The common factorial majorant proves that (m_σ−m₀)/b_σ is uniformly bounded on [S,∞). Dominated convergence term by term in the iterated equation yields, at every fixed s≥S,
    (m_σ−m₀)(s)/b_σ → −2m₀(s).
Indeed the limiting source is constant −2 and the limiting resolvent (I−K₀V)^(-1) applied to 1 is m₀. The derivative follows from
    m_σ′(s)=−∫_s^∞ e^(−2σ(t−s))V(t)m_σ(t)dt.
The change of exponential kernel contributes only O(σ) because the first moment of V is finite; the normalized difference term is handled by the uniform bound and pointwise convergence. Hence (m_σ′−m₀′)/b_σ→−2m₀′. Undoing the exponential normalization at fixed s changes only O(σ), even for its derivative. On the other end the genuinely exponential tail V(s) makes f_-(s,k), f_-′ at a fixed matching point analytic in a neighborhood of k=0 by the same normalized Volterra equation, so their change at k=iσ is O(σ).

Evaluating the Wronskian at S now proves
    W(iσ)=W₀[1−2σ log(1/σ)+o(σ log(1/σ))].
Consequently the actual exterior transmission has the nonanalytic small-positive-Laplace-frequency behavior
    T(iσ)=2Hσ+4Hσ² log(1/σ)+o(σ² log(1/σ)).
In particular it cannot admit a holomorphic extension to a disk around k=0. The ordinary linear low-frequency absorption coefficient by itself would miss this obstruction. The conclusion here is nonanalyticity and not yet the Tauberian inversion of this expression to a particular pointwise Price-law coefficient.

## 3. Exact interior transfer cannot erase the exterior nonanalyticity

Use the demonstrated transfer from ksw-interior-scalar-delay.md. On the trapped corridor the actual interior advanced coefficient α_int(k)=∫ e^(ikτ)μ(dτ) is holomorphic in a strip around the real axis, since its positive delay measure has finite exponential moments for σ<κ_+; moreover
    α_int(0)=cosh(log(H/h))>0.
With no incident signal on the other past trapped characteristic branch, the exact advanced output profile is
    j(v)=∫ e^(−ikv) α_int(k)T(k)f̂(k) dk/(2π) = (μ*g)(v).
It still vanishes before the initial compact radiation, since μ is supported in nonnegative delays and g is causal. All weighted Fourier amplitudes remain integrable by the bounded real-frequency transfer and the rapid decay of f̂. Thus the exact inner solution and the regular horizon trace have the same uniform remainder estimate proved in the previous note:
    φ(u,v)−φ(u,V=0)=j(v)/h+O(e^(−κ_-v))
for u on any compact interval and V=−e^(−κ_-v). In particular the scalar is continuous at that horizon, because j(v)→0.

Since f̂(0)=∫ f nonzero by hypothesis, the full actual incident-to-inner advanced frequency amplitude has the expansion
    α_int(iσ)T(iσ)f̂(iσ)
      = 2H α_int(0)f̂(0) σ
        + 4H α_int(0)f̂(0) σ² log(1/σ)
        + o(σ² log(1/σ)).
The analytic factors from the interior and the compact source cannot cancel the nonzero log term. This gives a global two-stage scattering obstruction without needing pointwise positivity of the exterior-generated event-horizon signal.

## 4. H¹ contradiction in the regular physical coordinates

Suppose a local H¹ extension over any compact interior u interval of the actual outgoing inner horizon existed. As already shown geometrically, (u,V) is a regular metric chart with locally nonvanishing smooth volume density. Fubini and the one-dimensional H¹ bound would give on almost every transverse slice
    φ(u,v)−φ(u,0)=o(e^(−κ_-v/2)).
Subtracting the exact exponentially smaller geometric remainder, the advanced profile j(v), independent of u, would then have this exponential decay as v→+∞. It also has past support bounded below. Thus under the H¹ hypothesis j would be integrable against exp(ε|v|) for every sufficiently small ε>0, making its Fourier transform holomorphic on a neighborhood of zero. On real k its transform is the product α_int T f̂ above, by the Fourier representation and continuity (or distributional inversion followed by the resulting integrability). The two holomorphic functions must agree also in the intersection with the open upper half-plane: there both extend continuously to the real segment and their difference has zero boundary values, so Schwarz reflection across the segment, or Morera's theorem followed by uniqueness, applies. But the demonstrated σ² log(1/σ) term on the positive imaginary axis contradicts such holomorphic extension, since its coefficient is nonzero. This rules out local H¹ extension at every strict 0<α<27/16 for the stated actual smooth compact radiation profile at past null infinity with nonzero integral.

The obstruction is not conditional on a chosen nonnegative late event-horizon tail: it follows from the actual exterior radial operator and exact interior wave transfer. The narrower compact-event-horizon pulse criterion κ_-≥2κ_+ from ksw-interior-scalar-delay.md still stands for those different, artificially compact characteristic data; exterior-generated signals do not have that property. This note proves a linear fixed-background regularity failure, not nonlinear mass inflation, a generic compact Cauchy-data theorem, pointwise exact Price tail, or a conclusion about the actual endpoint of a nonstationary dust-collapse solution. The relevant branch must be part of the physical spacetime for this local result to apply. Finite Lean KSWExteriorInteriorTail checks the rational potential and normalization algebra; analytic Volterra expansion, causal scattering construction and holomorphic Sobolev obstruction are established separately above.
