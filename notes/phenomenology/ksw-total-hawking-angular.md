[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual KSW near-extremal Hawking radiation: rigorous suppression of all nonspherical scalar channels and total one-scalar luminosity

The earlier ksw-near-extremal-hawking-spherical.md established the actual joint low-frequency near-extremal l=0 greybody result and stationary Hawking spherical luminosity for the original Kelly–Santacruz–Wilson-Ewing model [arXiv:2006.09302v3](https://arxiv.org/html/2006.09302v3), but explicitly did not bound the angular sum. We now close this gap for one ordinary minimally coupled massless test scalar, using a uniform, non-WKB barrier estimate for all angular momenta. It yields the same leading total scalar luminosity as the spherical channel and the corresponding infinite-time approach to extremality in the specified stationary adiabatic one-scalar evaporation ODE. It is not a result for all particle species, backreacted microscopic radiation, or validity of the stationary approximation at Planck masses.

## 1. Genuine angular barriers and a single maximum

Use dimensionless areal coordinate x=r/M, k=Mω, α=4γ²Δ/M², F=1−2/x+α/x⁴, strict H=x_H∈(3/2,2], α=H³(2−H), and actual tortoise dx/ds=F. The minimally coupled angular wave potential is
    V_l(s)=F(x)[L/x²+F_x/x], L=l(l+1).
For all l≥1, L≥2, this is positive on x>H, exponentially small at the simple horizon, and at infinity
    V_l(s)=L/s²+O_l(log s/s³),
with derivatives of the corresponding decay orders. We first establish its unique maximum uniformly through the actual near-extremal family, so that incident Jost amplitudes can be controlled on both monotonic sides.

The sign of dV_l/dx is the sign of the exact polynomial
    P(x)=−2L x⁸+(6L−6)x⁷+16x⁶+(24−6L)αx⁴−70αx³+40α² .
Expand P(H+z) in z>0 using α=H³(2−H). Coefficients of degrees 8 through 4 are strictly negative (the L-coefficient of degree 4 is −2H³(67H−99)<0, and its L-independent part is −6H²(H+8)(4H−5)<0; the higher degrees are immediately negative). The degree 3 coefficient may have either sign. The degree 2 coefficient is
    −2H⁴[(10H²−27H)L+72H²−186H+90] >0.
Indeed 10H²−27H<0 and L≥2, so the bracket is bounded above by 92H²−240H+90, which equals 82H−186+92(H−3/2)(H−2)<0 throughout 3/2≤H≤2. Degree 1 is positive because its L coefficient is 2H⁶(4H−3)>0 and its other part is −12H⁵(2H−3)(4H−9)>0. Degree 0 is 2H⁶(2H−3)(HL+4H−6)>0. Thus descending coefficients have exactly one change of sign, and Descartes' rule plus their opposite endpoint signs proves exactly one positive zero (simple), i.e. one maximum. The maximum lies between x=12/5 and x=3, uniformly: at 12/5 the L coefficient is −124416(625α−1728)/390625>0 and the other part is 8(390625α²−1674000α+2985984)/78125>0 (the constant minus the largest negative linear term is already 161109>0); at 3 both L-dependent and other terms are nonpositive with strictly negative total. This supplies a fixed left rising interval [11/5,12/5] independent of H and l.

## 2. Exact amplitude comparison for an incident Jost wave

At any fixed strict nonextremal member and real k>0 let f_−∼e^(−iks) at the horizon and f_+∼e^(iks) at infinity be the usual real-frequency Jost solutions. Their amplitudes A_±=|f_±| never vanish since their conserved Wronskian fluxes have nonzero magnitude k. For either one, in the orientation entering its corresponding barrier from its normalization end, write coordinate w increasing toward the peak (w=s at the horizon, w=−s at infinity). The exact amplitude equation and real amplitude energy identity are
    A_ww=(V_l−k²)A+k²/A³,
    E_A=A_w²+(k²−V_l)A²+k²/A²,
    (E_A)_w=−(V_l)_w A².
At the normalization end A→1, A_w→0 and E_A→2k². As long as the potential is strictly rising in this orientation the amplitude satisfies A>1: if its first crossing to A=1 occurred after A>1 then
    A_w²+2k²−V_l=2k²−∫(V_l)_w A² dw <2k²−V_l,
impossible. The initial strict A>1 near either true end can be justified by standard exact tail expansions, included next to avoid an uncontrolled inequality assumption near the normalization endpoint.

At the strict horizon V_l(s)=C_l e^(2κ s)+O(e^(4κs)), C_l>0. The left normalized f_−=e^(−iks)m(s) has the exact first correction C_l e^(2κs)/[4κ(κ−ik)] in m−1, from its Volterra equation or direct regular expansion (the remaining potential and product terms are O(e^(4κs))), with strictly positive real coefficient. Thus |m|>1 there. At infinity write f_+=e^(iks)m(s); exact normalized equation is m″+2ikm′=V_l m, m→1. The real-frequency Volterra tail gives m=1+O(s^-1), m′=O(s^-1) initially for fixed k,l. The derivative integral is
    m′(s)=−∫_s^∞ e^(2ik(t−s)) V_l(t)m(t)dt .
Integrating by parts once gives m′=O(s^-2); a second integration by parts improves m′=V_l m/(2ik)+O(s^-3), hence m″=O(s^-3). A third integration by parts now gives
    m′=V_l m/(2ik)−(V_l m)′/(2ik)²+O(s^-4),
since (V_l m)′′(s)=O(s^-4) and its third derivative is O(s^-5) using the exact equation. Consequently
    Re(m′/m)=V_l′/(4k²)+O(s^-4),
    log|m(s)|=V_l(s)/(4k²)+O(s^-3)>0
for each fixed L≥2, k>0 at sufficiently large s. This expansion need not be uniform in k,l: its role is only to start the exact monotonic amplitude argument for each Jost solution. The resulting A≥1 inequalities themselves no longer depend on those tail expansion constants.

At the first turning point V_l=k² (before the peak in each entering orientation) the amplitude energy is E_A=A_w²+k²/A²≤2k² and hence A_w≥−√2 k. In the forbidden region V_l≥k², A″≥(V_l−k²)A≥0. If A≥1 on a monotonic entering interval where V_l−k² has a positive lower bound, its entering derivative grows at least that lower bound times the interval length, by the exact amplitude equation. These elementary facts will give the desired uniform lower bound on the transmission Wronskian.

## 3. Uniform angular suppressing bound at small k, and a uniform global angular-sum bound

Fix a large ordinary radius R, say R=10. For x≥R, 4/5≤F≤1, with the lower bound following from 1−2/R and the upper from α/x⁴<2/x. In [11/5,12/5] the potential has uniformly V_l≥c₀L>0 for a fixed numerical c₀, and by the established location of its peak this entire interval is on the rising left side. More generally on the fixed interval [12/5,R] there is a uniform lower bound V_l≥c₁ L>0. These follow simply from F≥1−2/x and x≤R, with all coordinates outside the horizon. Choose fixed η>0 sufficiently small and constants such that the following conditions hold:
    k²≤c₀L/2, k²≤c₁L/2,
    c₀ L/10 > 2√2 k,
    η√L/(2k)≥2R.
For all l≥1 these inequalities hold whenever 0<k≤k₀ for a sufficiently small uniform k₀. For arbitrary k>0 they also hold as soon as sqrt L≥C₀(1+k) with a fixed sufficiently large C₀. Thus the estimates can be used in both the small-frequency joint limit and in the tail of the angular sum at any fixed frequency.

On the left, the turning point is before x=11/5, and the exact amplitude has A_−≥1 until the peak. The derivative gain through [11/5,12/5] in s is at least (c₀L/2)(1/5)=c₀L/10, because ds/dx≥1. Starting with derivative ≥−√2k at the left turning point and using convexity in the forbidden interval, one finds
    (A_−)_s ≥ c₂ L >0 at x=12/5,
and the same bound holds at x=R because the intervening interval remains forbidden and the amplitude equation makes its derivative nondecreasing there.

On the right consider x_b=η√L/k, so x_b/2≥2R. This is inside the right forbidden region since V_l≥(4/5)L/x² there. On [x_b/2,x_b] the lower bound V_l−k²≥[(4/5)η^-2−1] k² holds. The whole interval is above the peak in x; hence A_+≥1, and its entering derivative from the right turning point is ≥−√2k and increasing in the forbidden region. Its gain on the displayed interval is at least [(4/5)η^-2−1] η√L k/2, which exceeds 2√2k for every L≥2 if η is chosen sufficiently small once. Consequently its outward s derivative satisfies (A_+)_s≤0 at x_b/2 and stays nonpositive as we continue inward through the forbidden region to x=R. In particular A_+(x_b/2)≥1.

For quantitative growth, introduce ϱ=R+s−s(R) on x≥R. Since dx/ds=F≤1, ϱ≥x. Throughout x∈[R,x_b/2],
    V_l−k²≥ [(4/5)−η²/4] L/x² ≥ (L/2)/ϱ².
Put q_l>0 with q_l(q_l+1)=L/2 and ϱ_b=ϱ(x_b/2)≥x_b/2. Compare the exact positive amplitude A_+(ϱ) to the solution of y″=(L/2)ϱ^-2 y with y(ϱ_b)=1, y′(ϱ_b)=0. In the inward coordinate t=ϱ_b−ϱ the initial amplitude and entering derivative of A_+ are at least those of y, and the differential inequality has nonnegative coefficient. Its Volterra integral comparison (successive integration of the positive kernel) gives A_+≥y throughout the interval. The elementary exact solution satisfies
    y(ϱ)= [(q_l+1)/(2q_l+1)](ϱ_b/ϱ)^(q_l)
           + [q_l/(2q_l+1)](ϱ/ϱ_b)^(q_l+1)
        ≥ (1/2)(ϱ_b/ϱ)^(q_l).
Hence
    A_+(R)≥(1/2)(η√L/(2kR))^(q_l),
    (A_+)_s(R)≤0.
This is a real-amplitude differential comparison, not an assumed tunneling exponent.

The actual scattering Wronskian W=W(f_−,f_+) satisfies
    |W|≥ A_− A_+ |(A_+)_s/A_+−(A_−)_s/A_−|
         ≥ A_+(A_−)_s ≥ c₂ L A_+(R)
at x=R, since the other (phase derivative) term in the logarithmic-derivative difference is imaginary and cannot cancel the real one. The actual flux-normalized greybody Γ_l=4k²/|W|² therefore obeys the uniform angular bound
    Γ_l(α,k) ≤ C k² L^-2 (2kR/(η√L))^(2q_l)
whenever the displayed conditions hold, with constants independent of α,H,l,k. This proves in particular, for 0<k≤k₀,
    sup_α Σ_(l≥1)(2l+1) Γ_l(α,k)/k² →0 as k↓0 .
Indeed the ratio in parentheses is ≤1/2 uniformly, the dominating sum ∑(2l+1)L^-2 converges, and for each l the power tends to zero uniformly in α. The same bound gives ≤C k² for the full nonspherical sum at small k. For arbitrary k, split at sqrt L=C₀(1+k). Below this threshold use actual positive-frequency unitarity Γ_l≤1, so the finite sum is O((1+k)²); above the threshold apply the just-derived estimate, whose ratio is ≤1 and whose summable angular tail is ≤C k²∑_(l above)(2l+1)L^-2. Thus the total satisfies the useful uniform global inequality
    Σ_(l≥0)(2l+1) Γ_l(α,k) ≤ C(1+k)² .
Only the actual exterior positive barrier and real-frequency flux are used, not an artificial high-l cutoff.

## 4. Complete leading thermal scalar flux and its physical scope

From ksw-near-extremal-hawking-spherical.md the exact joint α→α_e,k→0 limit of the spherical mode is Γ₀/(4H_*² k²)→1 with H_*=3/2. The present uniform angular estimate therefore closes the full one-scalar greybody sum:
    Σ_(l≥0)(2l+1)Γ_l(α,k) ∼ 4H_*² k²,
jointly in the same near-extremal, low-frequency limit, with no hidden interchange issue from the infinite angular tower. In physical units k=Mω and r_e=M_* H_* this is 4r_e² ω².

For the actual stationary outer Hawking temperature T_H=κ_H/(2π), the one-scalar power is
    P(M)=(1/(2π))∫₀∞ ω Σ_(l≥0)(2l+1)Γ_l(M,ω)/(e^(ω/T_H)−1) dω.
Scale ω=T_H z. For MT_H z≤k₀ the uniform small-k total bound gives C k², enabling domination by z³/(e^z−1) after factoring T_H⁴, as M remains bounded near M_*. On the complementary region z≥k₀/(MT_H) the uniform global bound C(1+k)² times the exponential thermal denominator makes the flux contribution smaller than every power of T_H. The exact joint total greybody limit then yields the rigorous leading total stationary one-scalar power
    P(M) ∼ (4r_e²/(2π)) T_H⁴ ∫₀∞ z³/(e^z−1) dz
          = r_e² κ_H⁴/(120π).
The original horizon relation previously gave κ_H²∼16(M−M_*)/(27M_*³) and r_e=3M_*/2 at fixed polymer area scale. Therefore
    P(M) ∼ 8(M−M_*)²/(1215π M_*⁴).
This replaces the earlier spherical-only statement by the actual total angular flux of the ordinary massless scalar on the model. In a one-species stationary adiabatic evaporation equation dM/dt=−P(M) the extremal mass is approached only at infinite external time; no faster nonspherical channel has been omitted at this leading order. Other species, zero-mode charges, full backreaction and the validity of the stationary effective geometry in the quantum-curvature regime remain separate.

Proof status: KSWTotalHawkingAngular.lean checks finite coefficient/threshold algebra, especially the middle Descartes-factor bound and uniform peak-test margin; actual Jost amplitude/derivative comparison, uniform angular summation and thermal dominated convergence are analytical proofs in this note and the prior spherical-mode note.
