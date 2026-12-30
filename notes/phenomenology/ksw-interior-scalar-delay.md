[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual KSW trapped-region scalar transmission is a positive delay measure: inner-horizon loss of C¹ even for compact characteristic pulses, and a sharp local H¹ threshold

The physical model is the actual effective KSW vacuum of Kelly, Santacruz and Wilson-Ewing, [arXiv:2006.09302v3 (13 June 2022), §§IV.2–IV.5](https://arxiv.org/html/2006.09302v3), Phys.Rev.D102.106024. We take its strict two-horizon trapped corridor above the model's minimum radius and propagate a genuine ordinary minimally coupled massless scalar test field. In contrast to a prescribed null-dust incoming stress, the outgoing inner-horizon tail is derived from the exact wave equation between the horizons. No extra assumption about a Price law is needed for the compact data result. This is a fixed-background result for the indicated horizon branch, not a nonlinear scalar backreaction or a proof that a particular collapse realization reaches that entire eternal-vacuum corridor.

## 1. Original metric, horizon ratio and true scalar equation

Dimensionless time and areal radius x=r/M use the geometrized mass M. In the static chart (inside as well as outside each simple horizon)
    M^-2 ds²=−F(x) dt²+F(x)^(-1)dx²+x²dΩ²,
    F=1−2/x+α/x⁴, α=4γ²Δ/M².
For 0<α<27/16 the two positive horizons h<3/2<H<2 satisfy α=h³(2−h)=H³(2−H). The dimensionless surface gravities are κ_+=2(H−3/2)/H²>0, κ_-=2(3/2−h)/h²>0. With q=h/H∈(0,1), the horizon relation gives
    H=2(1+q+q²)/(1+q+q²+q³),
    κ_-/κ_+=(q²+2q+3)/(q²(3q²+2q+1)).
The difference of numerator and denominator is (1−q)(1+q)(3q²+2q+3)>0, proving κ_->κ_+ for every strict member, not just large M. The H¹ threshold below is κ_-≥2κ_+, equivalently
    3+2q−q²−4q³−6q⁴ ≥0.
In particular q≤1/2 is in this regime by the elementary upper bounds on q powers, and ratios near extremality tend to 1 and lie outside this regime.

Define the genuine interior tortoise s by dx/ds=F(x)<0 with x(-∞)=H, x(+∞)=h. The simple-root asymptotics give H−x∼A_+e^(2κ_+s) on the left and x−h∼A_-e^(−2κ_-s) on the right, A_±>0 for any finite additive choice of s. For the ordinary real spherical scalar φ write ψ=xφ; its exact l=0 radial Fourier equation is
    −ψ_ss+Vψ=k²ψ, V=F F_x/x=x_ss/x.
Crucially the geometric logarithmic derivative L(s)=x_s/x=F/x is strictly negative everywhere in this trapped corridor, with L(s)∼−c_+e^(2κ_+s) on the left and L(s)∼−c_-e^(−2κ_-s) on the right and c_±>0. Also V=L′+L² exactly. Interior radial s is a time variable for evolution toward the inner horizon, with the null coordinates v=t+s, u=t−s. We choose the characteristic channel with prescribed ψ=f(v) on the outer future horizon u=+∞ and no incoming signal on the other past branch. Exchanging the labels of the two past null branches just reflects t.

## 2. Exact first-order transfer and a positive measure, not a Born approximation

For nonzero real k use time dependence exp(−ikt) and set χ=(ψ_s−Lψ)/(−ik). The actual second-order scalar equation is equivalent to
    ψ_s=Lψ−ikχ, χ_s=−ikψ−Lχ.
Let p=(ψ+χ)/2 and q̃=(ψ−χ)/2. Their interactions in the genuine plane waves A=e^(iks)p, B=e^(−iks)q̃ satisfy
    A_s=L(s)e^(2iks)B,  B_s=L(s)e^(−2iks)A,
    (A,B)(−∞)=(1,0).
The matrix evolution is absolutely integrable in s, since ∫|L|=log(H/h). Its real-frequency Volterra series converges absolutely and uniformly; at k=0 the same first-order transfer has its continuous exact limit. The true interior coefficients α(k)=A(+∞), β(k)=B(+∞) therefore satisfy
    α(0)=cosh(log(h/H))=(h/H+H/h)/2,
    β(0)=sinh(log(h/H))=(h/H−H/h)/2.
 in these canonical variable normalizations. This already rules out zero-frequency extinction of the physical advanced channel.

More strongly, the entire even Volterra series for α is the Fourier–Stieltjes transform of a finite positive measure μ on [0,∞):
    α(k)=∫ e^(ikτ) μ(dτ).
It has the direct atom one at τ=0 and, for n≥1, the push-forward of the positive density
    ∏_(j=1)^(2n) [−L(s_j)] ds_j  on s₁<⋯<s_(2n)
under the nonnegative delay τ=2∑_(j=1)^n (s_(2j)−s_(2j−1)).
This formula is the time-ordered solution of the exact first-order system: each pair starts by producing B at s_(2j−1) and converts back to A at s_(2j), giving the indicated phase and positive product. The total mass of μ is ∑(∫|L|)^(2n)/(2n)!=cosh(log(H/h)), so the series of measures converges in total variation. Odd Volterra terms for β similarly give a finite signed measure on the real phase-delay axis; their support sign is not needed here.

One pair alone gives the positive absolutely continuous submeasure with exact density for τ>0,
    m₂(τ)= (1/2)∫_ℝ L(s)L(s+τ/2) ds.
In particular, for all sufficiently large τ,
    m₂(τ)≥c exp(−κ_+τ), c>0.
Indeed change variables to a late pair endpoint z=s+τ/2 in any fixed finite compact interval on which −L(z)>0; the other endpoint tends to −∞ uniformly there, where −L(z−τ/2)∼c_+e^(2κ_+z)e^(−κ_+τ). No summand can cancel this lower bound.

For every 0<σ<κ_+ the measure also has a finite exponential moment,
    ∫ e^(στ) μ(dτ)<∞.
In each ordered integral, use τ≤2∑|s_j| and the exponential integrability ∫|L(s)|e^(2σ|s|) ds<∞, which holds on both tails because κ_->κ_+. Summing the same factorial majorant proves the claimed moment. No analogous upper bound at σ=κ_+ is needed.

## 3. Genuine characteristic transfer and controlled horizon remainder

Choose f real smooth, either compactly supported or identically zero sufficiently early with a smooth nonnegative polynomial tail f(v)~C v^-p, C>0,p>1, and with all derivatives integrable. Both are finite-energy characteristic data. Compact pulses can be chosen nonnegative and nonzero; they vanish near the bifurcation endpoint of the selected incoming characteristic. For the horizon ψ rather than φ this is simply normalization by the constant H. Since f and all derivatives are integrable, its Fourier transform decays faster than every fixed reciprocal polynomial at infinity and is bounded at zero.

For each k use the displayed interior first-order transfer and Fourier integrate. The exact ψ reconstruction is
    ψ(t,s)=∫ [A(s,k)e^(−ikv)+B(s,k)e^(−iku)] f̂(k) dk/(2π),
with f(v)=∫e^(−ikv)f̂(k)dk/(2π). The formula solves the actual radial wave equation and has the selected two past null data (the k=0 formula is defined by continuity). To see that no arbitrary source stress has been inserted, A,B are computed from the radial Cauchy evolution, not prescribed at s=+∞. Existence, reality and smoothness at every finite s follow by the convergent transfer, real coefficient conjugation and dominated Fourier derivatives. At s→−∞ the transfer is the identity up to O(e^(2κ_+s)), including its s derivative, and hence gives f(v) on the appropriate outer horizon and zero on the other branch (taking finite u as v→−∞). This is the usual characteristic solution in the entire trapped domain. The local smooth extension to each nonbifurcation finite-v outer horizon follows also from the regular characteristic equation and the smooth one-sided prescribed data; in the chosen coordinates the asymptotic estimates identify the unique characteristic solution.

At s→+∞ the exact transfer coefficients approach their limiting α,β uniformly in real k with error O(e^(−2κ_-s)), from the integral equation and ∫_s∞|L|; their s derivatives obey the same bound. After Fourier integration this gives, uniformly for u on any fixed compact interval and v→∞,
    ψ(v,u)=f_out(v)+g_out(u)+O(e^(−κ_-(v−u))),
    ∂v ψ=f_out′(v)+O(e^(−κ_-(v−u))),
    ∂u ψ=g_out′(u)+O(e^(−κ_-(v−u))),
where
    f_out(v)=(μ*f)(v)=∫f(v−τ) μ(dτ)
and g_out is the actual other inner-horizon traveling component from β. The derivatives are justified by the weighted Fourier integrability just established; the oscillatory factors carry only k and the A,B derivatives are bounded by |L|. The finite total variation of both phase measures implies smoothness of both output functions and decay at either infinity for input vanishing there. In particular φ has continuous outgoing-inner-horizon trace g_out(u)/h, and the exact difference from that trace satisfies
    φ(v,u)−g_out(u)/h = f_out(v)/h + O(e^(−κ_-v))
on each such compact interval in u, because x−h=O(e^(−κ_-v)). The same correction estimate holds for ∂v after differentiating.

For nonnegative nonzero compact f, choose a finite interval where f≥c₀>0. The one-pair delay submeasure gives
    f_out(v) ≥ c₁ e^(−κ_+v) >0 for all sufficiently large v.
This is a tail created by actual interior wave interactions, not a stipulated late incoming flux. For every 0<σ<κ_+ the exponential-moment bound also gives |f_out(v)|+|f_out′(v)|≤C_σ e^(−σv), because f,f′ are compactly supported. We have thereby pinned the logarithmic decay rate of the signal to κ_+, without requiring a sharp coefficient at the endpoint σ=κ_+. For the polynomial f, positivity and the direct atom give f_out(v)≥f(v)≥c v^-p for all sufficiently large v.

## 4. Local geometric regularity and H¹ criterion

On the outgoing inner horizon v→+∞ at finite u, set V=−e^(−κ_-v). The physical radial metric coefficient F is proportional to e^(−κ_-(v−u)) with nonzero finite constant. Hence in (u,V) the metric coefficient replacing F du dv is smooth and nonzero at V=0 (the exact simple-root inversion gives analytic x as a function of e^(−2κ_-s)), and regular four-volume on a compact u interval is comparable to du dV dΩ. Thus the following regularity test is geometric, not in a singular Schwarzschild chart.

For a nonnegative nonzero compact f, the trace difference lower bound is ≥c₂ e^(−κ_+ v) for large v, uniformly on compact u intervals, because κ_->κ_+. A C¹ extension would be locally Lipschitz in V, so its difference from trace would be O(|V|)=O(e^(−κ_-v)), impossible. Therefore every such compact characteristic pulse yields a scalar which cannot be extended C¹ across this outgoing inner branch on any interior u interval. At least its transverse derivative is unbounded somewhere arbitrarily close to the horizon; no scalar curvature divergence of the unperturbed vacuum is assumed.

There is also an exact threshold for local one-sided H¹ extension for these compact pulses:
    κ_-≥2κ_+  : impossible,
    κ_-<2κ_+  : possible.
For necessity, any H¹ extension in the regular coordinates would by Fubini have an H¹ transverse V-slice for almost every u. Its continuous trace agrees with the already determined g_out(u)/h. The Cauchy–Schwarz estimate gives
    |φ(V,u)−φ(0,u)| ≤ |V|^(1/2)
        (∫_V^0 |∂_W φ(W,u)|²dW)^(1/2) = o(|V|^(1/2)).
The derived lower bound contradicts even this little-o at equality κ_-=2κ_+, and certainly for larger κ_-. This establishes divergence of a local regular-frame square derivative integral, not just loss of differentiability. In the other direction choose σ<κ_+ with 2σ>κ_-. Then the actual derivative estimate gives |∂_V φ|≤C(e^((κ_−−σ)v)+1). Its square is integrable against dV=κ_-e^(−κ_-v)dv by 2σ>κ_-. The other derivatives remain bounded on compact u intervals, so the scalar is H¹ to the boundary. A continuous trace-matching extension constant in V on the other side gives a local H¹ extension (we make no claim it uniquely solves the wave equation beyond this characteristic). This threshold is specific to the selected compact characteristic data; it does not assert a generic compact Cauchy pulse on a complete external collapse slice produces no exterior polynomial tail.

For polynomial input as specified above, f_out(v)≥c v^-p instead, which contradicts the H¹ trace estimate for every κ_->0 and is far slower than the metric's exponential remainder. This is again propagation through the actual trapped scattering, not an assumed transmitted flux. It says that if a physical polynomial tail is supplied on the event horizon (for example if an independently solved exterior problem produces one), the actual interior transfer cannot remove its H¹ obstruction. We have not proven an exterior Price law from generic asymptotically flat compact Cauchy data in this note.

## Scope and verification

This exhibits a genuine linear scalar-field inner-horizon instability in the selected actual effective KSW static solution, even without prescribing a late outer-horizon tail (compact characteristic pulses suffice for C¹ loss). It is stronger than the purely geometric prescribed-null-flux criterion, because the positive delay measure is derived from the true wave Hamiltonian and explains the tail generation. The H¹ threshold follows exactly from the original horizon gravities. No nonlinear mass-inflation equation or gravitational backreaction has been derived here; actual dynamical collapse, the global choice of extension, stability of the complete quantum theory, and exterior generation of Price tails are separate. Finite stock Lean KSWInteriorScalarDelay checks the horizon ratio and first-order algebra; Volterra positivity, Fourier transfer, and Sobolev result are the analytic proof here.
