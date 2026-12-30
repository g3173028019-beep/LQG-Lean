[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp infrared tensor scattering on the globally regular clock-adaptive dressed metric

CP13 analytic result extending the actual reconstructed metric in slqc-dressed-adaptive-global-bounce.md. We prove a general critical-tail infrared connection theorem and apply it to the physically motivated new regulator from the preceding notes. It does not assert the source's fixed-cutoff dressed mode equations have this result; it is a well-defined complete test-field scattering problem on the smooth adaptive metric reconstructed from the original sLQC physical state. Together with the previous ultraviolet estimate, it yields finite particle-number and produced-energy integrals in both limits.

## Setting and theorem

Let a(eta)>0 be the smooth scale as a function of actual conformal time eta of the adaptive reconstructed metric. Earlier we proved its global completeness, and on both ends
```
a(eta) / sqrt(|eta|) -> C_± >0,
eta a'(eta)/a(eta) -> 1/2,
eta² V(eta) -> -1/4,     V=a''/a,
|V(eta)| <= const/(1+|eta|)² .
```
Here +/- refers to eta→±infty. These asymptotics came from actual bounded moving cutoff moments and not a substituted effective bounce. The following proof only needs these properties, smooth positivity in the interior, plus reality of V.

Consider the exact canonical tensor mode equation
```
mu'' + [k² - V(eta)] mu =0,   k>0.
```
Normalize the in/out positive-frequency Jost solutions mu_L and mu_R by exp(-ik eta)/sqrt(2k) at -infty and +infty respectively; then mu_L=alpha(k) mu_R+beta(k) conjugate(mu_R), with |alpha|²-|beta|²=1. We prove
```
lim_{k↓0} beta(k)/log(1/k)
 = - i/pi [ C_+/C_- + C_-/C_+ ] .
```
The fixed length inside the logarithm is immaterial at this leading order; it is understood that k is expressed in any fixed reciprocal conformal length unit. In the time-symmetric adaptive metric C_+=C_-, this is -2i/pi, i.e. beta=(2i/pi)log k+o(|log k|), consistent with the familiar stiff-tail massless tensor log growth but now for the metric reconstructed from actual bounded quantum expectations. The absolute leading coefficient is independent of harmless Jost phase choices. The theorem needs no assumed O(|eta|^-delta) approach to the critical inverse-square potential.

## Rescale the actual tail Jost functions

On the right let x=eta>0, z=k x and define the rescaled right Jost mode u_{R,k}(z)=sqrt(k) mu_R(z/k). Its right asymptotic is exp(-iz)/sqrt(2), and its exact differential equation has the potential
```
W_{R,k}(z)= k^-2 V(z/k).
```
For any fixed epsilon>0, W_{R,k}(z)→-1/(4 z²) on z≥epsilon, uniformly after multiplying by z², and dominated by C/z² there. Indeed z/k→infty uniformly on such a half-line. Hence it converges in L¹([epsilon,infty)). The Jost Volterra equation at frequency one has a bounded sinusoidal kernel; iteration bounds its solutions uniformly by an exponential of the L¹ potential norm and gives stability in that norm by applying the same integral inequality to the difference of equations. Its derivative kernel is also bounded, so convergence holds for the first derivative at z=epsilon as well. Thus on each positive epsilon interval the tail Jost mode converges to the appropriately normalized order-zero Hankel solution of the limiting inverse-square equation:
```
u_R(z)=sqrt(pi z)/2 exp(-i pi/4) H_0^(2)(z).
```
This follows by substituting sqrt(z) times a Bessel function and checking its large-z Jost condition exp(-iz)/sqrt(2). The left rescaling x=-eta>0, z=kx similarly gives the positive incoming phase exp(+iz)/sqrt(2),
```
u_L(z)=sqrt(pi z)/2 exp(i pi/4) H_0^(1)(z).
```
No comparison of a small-k turning point to a fixed effective metric has been made: this is the true tail rescaling of its actual potential and uses only its derived asymptotic limit.

Write the physical tensor amplitude T=mu/a and flux P=a² T'=a mu'-a' mu. For the right Jost mode at eta=epsilon/k, the small-k limit of its two initial data is
```
T_R(eps/k) -> u_R(eps)/(C_+ sqrt(eps)),
P_R(eps/k) -> C_+ [sqrt(eps) u_R'(eps) - u_R(eps)/(2 sqrt(eps))].
```
For the left mode at eta=-epsilon/k, T is the same with u_L,C_-, and P has the opposite sign due to d_eta=-d_x. This conversion uses precisely the earlier a and a' asymptotics, not a claim of exact Bessel physical metric at finite x.

The ordinary small-z H_0 expansions,
H_0^(1)(z)=1+(2i/pi)(log(z/2)+gamma_E)+O(z²(1+|log z|)), and H_0^(2) its conjugate, with differentiated leading derivative ±2i/(pi z), give:
```
T_L(-eps/k), T_R(eps/k) -> O(1+|log eps|),
P_L(-eps/k) -> P_L^eps,  P_L^eps -> -i C_- exp(i pi/4)/sqrt(pi),
P_R(eps/k) -> P_R^eps,   P_R^eps -> -i C_+ exp(-i pi/4)/sqrt(pi)
```
where the first arrow in each row is k→0 at fixed eps, and the last arrows eps→0. The T estimate means the finite limiting complex initial datum is bounded in magnitude by the indicated logarithm. We will not interchange these two scales without an explicit inward transfer bound.

## Controlled inward transfer to a common interior point

The exact physical amplitude equation is (a² T')'+k² a² T=0, so
```
T'=P/a², P'=-k² a² T.
```
Fix a large R0>0 where the two-tail asymptotic comparability a²(x) between positive multiples of x holds. On either outer tail propagate a Jost solution inward from x=epsilon/k to x=R0 using r=log(epsilon/(k x)), which runs from zero to r_max=log(epsilon/(kR0)). The absolute coefficient bounds in the exact system become
```
|dT/dr| <= C |P|,
|dP/dr| <= C epsilon² exp(-2r) |T|.
```
The sign of dT/dr is positive on the left, negative on the right (because eta increases inward on the left but decreases inward on the right). These are exact inequalities; they follow from d eta/dr=±x and the tail comparison with x.

Integrating first T gives |T(r)|≤|T(0)|+C int_0^r |P(u)|du. Substitution in the P integral and exchanging order bounds
```
|P(r)| <= |P(0)| + C epsilon² |T(0)|
              + C epsilon² int_0^r exp(-2u) |P(u)| du.
```
Thus Gronwall gives a uniform P bound independent of r_max, and direct integration gives
```
sup |P(r)-P(0)| <= C epsilon² (|P(0)|+|T(0)|)
```
for sufficiently small fixed epsilon. Consequently the accumulated T value differs from the zero-frequency transport
```
T_left(-R0)=T_left(-eps/k)+P_left(-eps/k) int_R0^(eps/k) a(-x)^-2 dx
             + O(eps² (|P(0)|+|T(0)|) log(1/k)),
T_right(R0)=T_right(eps/k)-P_right(eps/k) int_R0^(eps/k) a(x)^-2 dx
             + O(eps² (|P(0)|+|T(0)|) log(1/k))
```
by the displayed errors. Because a(±x)²/(x)→C_±², these integrals divided by log(1/k) tend to C_±^-2 for each fixed epsilon, by logarithmic Cesaro squeezing. Transfer over the remaining fixed compact interval to eta=0 changes T by O(1)+O(k² log(1/k)) and P by O(k² log(1/k)), since a and its reciprocal are bounded there and the local system is regular. These estimates also follow directly by Gronwall on that fixed interval.

Now take the k→0 limit superior in these controlled formulas and subsequently let epsilon→0; the errors proportional to epsilon²(1+|log epsilon|) vanish. This proves the definite limiting values at the same interior point:
```
P_L(0) -> p_L=-i C_- exp(i pi/4)/sqrt(pi),
P_R(0) -> p_R=-i C_+ exp(-i pi/4)/sqrt(pi),
T_L(0)/log(1/k) -> p_L C_-^-2,
T_R(0)/log(1/k) -> -p_R C_+^-2 .
```
This is an inward connection proof, not an unverified matching of rapidly growing approximate amplitudes. It does not need polynomial error rates of the tail coefficient, only its actual limit and integrable rescaled potential bounds.

## Wronskian extraction and infrared finiteness

The canonical Wronskian of mu_L and mu_R equals the physical flux W= T_L P_R-P_L T_R at any common point: derivatives of the same a cancel exactly. Thus
```
W(mu_L,mu_R)/log(1/k)
 -> p_L p_R (C_-^-2+C_+^-2)
 = -(C_+/C_-+C_-/C_+)/pi .
```
With positive-frequency W(mu_R,conjugate(mu_R))=i, the definition mu_L=alpha mu_R+beta conjugate(mu_R) gives W(mu_L,mu_R)=-i beta, hence the theorem. In particular |beta(k)|=O(1+|log k|) as k↓0. Both integrals
```
int_0^eps k² |beta(k)|² dk ,
int_0^eps k³ |beta(k)|² dk
```
are finite, by the ordinary three-dimensional phase-space powers. Together with the previously derived ultraviolet beta=O(k^-3), this proves finite total produced particle number per fiducial volume and finite total produced out-mode energy measure for this explicit adaptive dressed-metric test problem. For all k>0 the Jost solutions depend continuously on k locally away from zero by the same Volterra stability, so no interior-frequency divergence is hidden.

This is an actual nonzero infrared scattering prediction for the new adaptive metric reconstructed from original LQC physical-state bounded observations. It is not a calculation of the unmodified fixed-cutoff proposal (which has different time behavior), not a proof of an exact coupled Fock/background quantum Hamiltonian, and not a unique physical justification for selecting the proposed regulator.
