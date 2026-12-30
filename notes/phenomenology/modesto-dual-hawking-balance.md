[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact two-ended scalar scattering duality and adiabatic Hawking energy-balance constraint for the original self-dual LQBH

CP13 analytic result for Modesto–Prémont-Schwarz arXiv:0905.3170 Eq.3–4 and their duality table/Eq.10; Phys.Rev.D80.064041. This uses their actual two-asymptotic-end metric, its exact normalized time transformation, and its actual scalar wave equation. It distinguishes a static duality from a dynamical evaporation law. The conditional result is not a proof that the full time-dependent quantum black hole has no evaporation solution.

## Exact inversion and normalized Killing times

The original metric is
```
G(r)=Delta(r)(r+q)²/(r⁴+a0²), 
F(r)=Delta(r) r⁴/[(r+q)²(r⁴+a0²)],
R_A(r)²=r²+a0²/r²,
Delta=(r-r_plus)(r-r_minus),
r_plus=2m,r_minus=2mP²,q=2mP,
ds²=-G dt²+dr²/F+R_A² dOmega².
```
Here t is unit normalized at r→infty, a0>0 is the source minimal-area parameter, P∈(0,1) its polymer function. The second asymptotic region lies at r→0 beyond the inner horizon. Define the dual radial coordinate ρ=a0/r, and let primed horizon parameters be
```
r_plus^d=a0/r_minus, r_minus^d=a0/r_plus, q_d=a0/q,
m_d=a0/(4 m P²), P_d=P.
```
The dual metric functions G_d,F_d,R_{A,d} use exactly the same formulas at ρ with these labels. Direct algebra gives
```
G(r)=(q⁴/a0²) G_d(ρ),
dr²/F(r)=dρ²/F_d(ρ),
R_A(r)=R_{A,d}(ρ).
```
The normalized time on the second asymptotic end is t_d=zeta t, zeta=q²/a0>0. Indeed G(r→0)=zeta² and G_d(ρ→infty)=1. Thus the **actual second exterior** r<r_minus is isometric to the first exterior of the dual mass m_d. This time normalization matters: mass/temperature or emitted frequency at one end must not be compared with the other's unnormalized t coordinate. All statements below retain m_d=a0/(4mP²) and the source's radii, not an approximate dual mass table read without its factor of two.

## Exact actual scalar wave transfer under the duality

For a minimally coupled massless scalar separate Phi=exp(-i omega t) Y_lm mu(x)/R_A(r), where the exterior tortoise for original t satisfies dx/dr=(GF)^-1/2. Explicitly on either exterior Delta>0,
```
dx/dr=(r⁴+a0²)/(Delta r²).
```
Let x_d be the tortoise of the dual exterior in ρ and normalized t_d. Direct substitution gives dx_d/dr=-zeta dx/dr, hence x_d=-zeta x+constant. The scalar potential in the original coordinates is
```
V_l(r)=G l(l+1)/R_A² + R_A''(x)/R_A.
```
Because R_A is invariant and the two time/tortoise scalings are constant, V_l(r)=zeta² V_l^d(ρ). The actual wave equation becomes exactly the dual equation upon setting omega_d=omega/zeta. The reversal of tortoise orientation exchanges the radial coordinate labels and does not alter flux ratios after normalization. Thus the transmission/greybody problem for a local asymptotic observer at the second end is precisely the standard first-exterior problem of m_d, with the dual observer's own frequency. This is true for all multipoles and frequencies on their respective exterior static domains, not an approximate WKB duality.

For every fixed m>0,0<P<1 the s-wave exterior potential V_0=R_A''/R_A is real smooth in the tortoise variable, exponentially decaying at its nondegenerate outer horizon and O(x^-3 plus harmless logarithmic corrections) at spatial infinity. Indeed R_A=r+O(r^-3), dx/dr=1+S/r+O(r^-2), so taking two x derivatives yields the displayed decay. Thus both endpoint Jost solutions exist for all omega>0 by the standard short-range Volterra equation, with opposite nonzero outward currents. Their Wronskian cannot vanish on real omega>0: otherwise one nonzero solution would be purely outgoing on both ends and have conserved current of opposite signs at the two ends. Consequently the transmission amplitude (nonzero numerator 2i omega over this finite nonzero Wronskian, with sign convention immaterial) is nonzero for every omega>0, and its flux probability Gamma_0 lies in (0,1]. This proves only the positivity needed below; it does not assume a blackbody area approximation or a full angular greybody sum.

## Actual ADM masses, normalized temperatures, and equality conditions

In the original first asymptotic end F=1-(S+2q)/r+..., S=r_plus+r_minus, and R_A=r+O(r^-3). The ADM mass in G_Newton=1 units is
```
M=m(1+P)²,
M_d=m_d(1+P)²
```
at the two respective asymptotic ends. Unit normalized g_tt potential instead has (S-2q)/2; it need not be equated with the ADM charge. The exact product and ratio are
```
M M_d = a0(1+P)^4/(4P²),
M_d/M = a0/q² = 1/zeta .
```
The same ADM masses are obtained by applying the dual metric transformation and normalizing the dual observer's time as above.

For the same original Killing vector partial_t, the magnitudes of the two surface gravities are
```
kappa_±=(r_plus-r_minus) r_±²/[2(r_±⁴+a0²)].
```
The outer sign is positive and the inner Killing horizon has the opposite signed surface gravity. This follows from kappa=(1/2)sqrt(F/G) G' at the corresponding root with absolute value. For the dual normalized Killing vector partial_(t_d) the dual outer surface gravity is kappa_d=kappa_-/zeta, in agreement with substituting the dual radii. The two normalized thermal temperatures are therefore T_+=kappa_+/(2pi), T_d=kappa_-/(2pi zeta).

There are two different equality questions. For a single original Killing-time KMS inverse temperature to satisfy the usual local nondegenerate-horizon Rindler regularity condition at both horizons, their original same-Killing kappa magnitudes must be equal. The exact factorization
```
r_plus²(r_minus⁴+a0²)-r_minus²(r_plus⁴+a0²)
 =(r_plus²-r_minus²)(a0²-r_plus² r_minus²)
```
shows that equality is equivalent to r_plus r_minus=a0, i.e. zeta=1, precisely the self-dual mass m=sqrt(a0)/(2P). This is only a necessary local thermal compatibility condition, not existence of a global stationary Hadamard state across the Cauchy horizon.

Separately, the numerical temperatures measured by the independently normalized asymptotic observers, T_+ and T_d, can agree even when zeta≠1. Set x=zeta>0 and u=P⁴. Then kappa_-/kappa_+=(x²+u)/(u x²+1). Equality of T_+,T_d gives the exact cubic
```
u x³-x²+x-u=(x-1)[u x²+(u-1)x+u]=0.
```
The nontrivial quadratic has discriminant (1-3u)(1+u), product of roots one, sum (1-u)/u>0. For P⁴<1/3 it has two additional distinct positive reciprocal roots; at P⁴=1/3 all roots coalesce at one; for P⁴>1/3 only the self-dual positive root remains. The extra equality points, where present, are a dual pair of mass values. They are not additional common-Killing-time KMS compatibility points because their normalized time rescale is not one. This illustrates why temperature equality at the two infinities is not the same physical statement as equality of surface gravities for a single stationary flow.

## Conditional two-ended adiabatic evaporation obstruction

Consider the often-used quasi-static interpretation where m varies in the one-parameter self-dual family with P,a0 fixed. Suppose additionally that each asymptotic end, with its own unit normalized time, loses positive ADM energy to its independent outgoing Hawking flux, without incoming or other compensating flux. For either exterior a standard stationary bosonic thermal s-wave flux at its positive T is
```
L_0(T)=(1/(2pi)) int_0^infty omega Gamma_0(omega)/(exp(omega/T)-1) d omega.
```
The actual Gamma_0 positivity and bound proved above show 0<L_0<infty for every positive T here. This is a conditional semiclassical Hawking flux statement (choosing the corresponding exterior outgoing state), not an assertion of a simultaneous regular global state on the eternal multi-ended extension. No detailed spectrum beyond positivity is needed.

Then the assumptions imply dM/dt<0 and dM_d/dt_d<0. But the exact product of the two ADM charges is a positive constant within that fixed-parameter family. Along any common parameter labeling a differentiable quasi-static trajectory,
```
M dM_d+M_d dM=0.
```
Thus decreasing one mass necessarily increases the other. The normalized time rescale zeta>0 cannot reverse a sign. In particular, if the first-side balance is dM/dt=-L_+(m), then in the instantaneous normalized time prescription dt_d=zeta dt, the charge derivative of its dual family is
```
dM_d/dt_d=+(M_d/(zeta M)) L_+ = L_+/zeta² >0 .
```
This is net growth, not a positive outgoing-luminosity decrease. At self-dual mass zeta=1 the conflict is still present (opposite sign with equal magnitude). The statement is independent of which of the possible temperatures happen to coincide.

Therefore no nonstationary **fixed P,a0 self-dual one-parameter quasi-static trajectory** can implement independent ordinary outward ADM energy losses at both asymptotic infinities of this metric. At least one additional element is necessary: compensating flux, a dynamical departure from the static inversion relation, or evolution of the parameters that determine the product of masses. For example, if one nevertheless maintains an instantaneous product relation but permits varying P,a0, both masses decreasing would require
```
d log(M M_d)=d log a0 + [2(P-1)/(P(1+P))] dP <0 .
```
Thus with fixed a0 it would require P increasing, and with fixed P it would require a0 decreasing. This is an explicit necessary condition, not a proposed running law for the polymer constant or area gap.

The original static duality is therefore fully respected in this calculation, but one may not promote it uncritically to a simultaneous two-ended evaporation trajectory with conserved parameters and two independent signs of outgoing energy. This does not refute a one-ended evaporation treatment of the source, a state with correlated/incoming flux, or an actual time-dependent quantum solution whose global charges do not stay on the static one-parameter family. The conditional argument concerns exact exterior scalar scattering, ADM normalization and duality-preserving adiabatic balance.
