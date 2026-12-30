[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual tensor evolution on the two cutoff dressed metrics: inequivalent scaled infrared limits

CP13 analytic continuation of slqc-dressed-cutoff-tails.md. Source Kamiński, Kolanowski, Lewandowski arXiv:1912.02556, original Eq.7–8, proposed generalized Eq.22–23, tensor Eq.9,12,14. We now compare their actual metric mode equations for the two explicitly specified smooth cutoff implementations, not only the metrics' divergent coefficients. The statement is about a sequential scaled long-wavelength/cutoff limit, not the unscaled predictions for the source's finite cutoff and not a claim that a physical CMB mode has these coefficients.

## Actual two metric prescriptions and their clock equations

Use a normalized physical sLQC positive-frequency spectral input f(k_bg), smooth and rapidly decreasing on k_bg>0, f(0)≠0 and f'(0)=0, as in the preceding new packet. The background momentum k_bg is not the comoving tensor-mode wave number k. Write A for the regulator volume-scale parameter, L_A=log(4(A/a_*)³), s=sqrt(12pi G) Delta phi, and let
```
D=<H_o^-1> in the background state >0,
F_A(a)=A⁴/(a²+A²)², d_A(s)=<F_A(a)>_{psi(s)}.
```
The actual proposed generalized metric is a_gen,A^4=<F_A a⁴>/d_A and N_gen=l³ D d_A a_gen,A³ in scalar T=phi time. For the original inverse-H expectation, we consider the specified smooth regularization of its numerator in the previous packet: a_old,A^4=<chi,F_A a⁴ chi>/||chi||², chi=H_o^-1/2 psi, and use the original Eq.8 corresponding lapse N_old=constant*D a_old³. This second regulator is a comparison operation on the original formula, not an assertion that the proposed Eq.23 is algebraically identical to it.

Absorb the fixed fiducial normalization and the conversion dphi/ds into positive constants C_gen and C_old, so the scalar-clock lapses are
```
N_gen,s=C_gen d_A(s) a_gen,A³,
N_old,s=C_old a_old,A³.
```
The massless tensor polarization T_k obeys the standard tensor wave equation on the respective FLRW metric. In this clock the quadratic action has kinetic prefactor a³/N_s and spatial prefactor N_s a k², so
```
d/ds[(a³/N_s) T_k'] + N_s a k² T_k = 0.
```
Substitution gives the actual tensor equations
```
T_gen'' - (d_A'/d_A) T_gen'
          + C_gen² d_A² a_gen,A⁴ k² T_gen=0,
T_old'' + C_old² a_old,A⁴ k² T_old=0.
```
The second equality agrees with the original scalar-time tensor form Eq.14 before any cutoff ambiguity. No derivative of the scale factor alone is used.

As A→infty, d_A→1 uniformly on compact clock intervals by strong bounded convergence on the compact state orbit. Moreover d_A'→0 uniformly: the physical input belongs to Dom(k_bg), so d_A' is twice the real part of the inner product of the time derivative with F_A psi; the same inner product with the identity has zero real part, and the remainder is bounded by 2||k_bg psi|| ||(F_A-1)psi||. The latter tends uniformly to zero. Thus there is no hidden singular friction in the finite interval limit even at s=0.

## Two controlled coefficient and transfer limits

The actual quantum background tail proved in the preceding note gives uniformly on compact s intervals
```
a_gen,A⁴ L_A^5/A⁴ -> G s², G=64 |f(0)|²/(5pi²)>0,
a_old,A⁴ L_A²/A⁴ -> O, O=|f(0)|²/(pi h_* ||chi||²)>0.
```
The notation O here denotes the displayed strictly positive constant only. To obtain nondegenerate dimensionless perturbation equations in the respective cutoff-removal limits, choose comoving wave numbers
```
k_gen,A=K L_A^(5/2)/A², k_old,A=K L_A/A²,
K>0 fixed.
```
These represent the respective scaled infrared experiments; both tend to zero, but at different rates, forced by their different actual cutoff divergences. The two ODE coefficients then converge uniformly on every fixed finite clock interval to
```
T_gen'' + kappa² s² T_gen=0,    kappa=C_gen K sqrt(G)>0,
T_old'' + omega² T_old=0,      omega=C_old K sqrt(O)>0.
```
This includes the central interval containing s=0. Uniform convergence of frequency-squared coefficients and friction, and boundedness on the compact interval, imply convergence of the full two-component fundamental matrices (T,T') to the respective limits: subtract the first-order systems, apply the integral equation and Gronwall. Thus it is an actual dynamical transfer limit for finite clock intervals of the specified regulated metrics, based on the exact physical sLQC state's coefficients. It is not merely comparing formal instantaneous frequencies.

In the limit the kinetic prefactors tend to constant positives for both schemes. Thus the usual clock Wronskian normalization differs only by constant factors, which do not change the mixing coefficients when each basis is consistently normalized. The constant-frequency inverse-H limit has no nontrivial in/out mixing. The generalized cutoff limit has a nontrivial operator connection at s=0, as follows.

## Exact in/out transfer of the generalized limiting oscillator

Set t=sqrt(kappa) s, so the generalized limiting equation is y''+t² y=0 (derivatives in t). Let z=t²/2. Real even and odd solutions across t=0 are
```
E(t)=sqrt(|t|) J_{-1/4}(z),
O(t)=sign(t) sqrt(|t|) J_{1/4}(z).
```
The Bessel equation is obtained by substitution for t>0, and the small-z powers prove these extensions are the smooth even and odd independent solutions through t=0: E tends to a nonzero constant with zero derivative, O is proportional to t to leading order. Their second derivatives satisfy the regular ODE, so no matching ambiguity is introduced at t=0.

At large |t| the standard Bessel asymptotic gives
```
E(t)~2/(sqrt(pi)*sqrt(|t|)) cos(z-pi/8),
O(t)~sign(t)*2/(sqrt(pi)*sqrt(|t|)) cos(z-3pi/8),
```
with the corresponding differentiated asymptotics for the Wronskian. Use WKB positive-frequency modes normalized by 1/sqrt(2|t|), with phase exp(+i z) at negative t and exp(-i z) at positive t, because integral_0^t |tau| d tau changes sign across zero. These conventions give unit conserved Klein-Gordon Wronskian.

Let the incoming pure positive mode be A_0 E+B_0 O. On the negative tail the coefficient of exp(-i z) is
(A_0 e^(i pi/8)-B_0 e^(i3pi/8))/sqrt(pi |t|).
Its vanishing fixes B_0=A_0 exp(-i pi/4). The remaining incoming positive coefficient is
A_0 [e^(-i pi/8)-e^(-i5 pi/8)]/sqrt(pi |t|)
= A_0 sqrt(2) exp(i pi/8)/sqrt(pi |t|).
Choose A_0/sqrt(pi)=exp(-i pi/8)/2 to obtain the standard positive in normalization.

On the positive tail the coefficients become
```
exp(-i z): (A_0 e^(i pi/8)+B_0 e^(i3pi/8))/sqrt(pi |t|)
         = 1/sqrt(|t|),
exp(+i z): (A_0 e^(-i pi/8)+B_0 e^(-i3pi/8))/sqrt(pi |t|)
         = -i/sqrt(2|t|).
```
Relative to the normalized positive/negative outgoing modes, this yields
```
alpha=sqrt(2), beta=-i, |alpha|²-|beta|²=1, |beta|²=1.
```
The phases depend on the WKB phase convention; the occupation and flux do not. The original inverse-H direct-cutoff limiting oscillator instead has |beta|²=0 in its natural constant-frequency bases. These are different limiting physical transfer equations, not just two values of an ambiguous instantaneous scale factor.

## Interpretation and limits

The order of the limits matters. First A→infty with the specified respective k_A scalings on every fixed finite clock interval, using the exact quantum background tail. Then the all-line in/out connection just computed is the connection of the limiting ODE. We have not shown uniformity of the original finite-A CMB propagation over the whole real scalar-time line, and have not interchanged A→infty with the infinite-time WKB limit. The wave numbers differ by a logarithmic factor between the two experiments; no claim of comparing a common fixed physical k after taking these singular cutoff limits is made.

These results demonstrate that two definite cutoff-removal prescriptions on the actual sLQC state can produce intrinsically different finite-interval dynamics even after scaling the wave number to keep the mode equation nondegenerate. They give a concrete dynamical version of the previously derived distinct cutoff asymptotics, within the exact mathematical state sector, while leaving the source's finite-cutoff, semiclassically adapted observational calculations as a separate physical prescription. No full gauge-covariant tensor–background interaction or backreaction has been assumed.
