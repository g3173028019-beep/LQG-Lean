[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quantitative cutoff-dependence of the original and generalized dressed metrics on exact sLQC states

CP13 independent LQC perturbation line. Prior literature: Kamiński arXiv:1906.07554 establishes volume-domain obstruction; Kamiński, Kolanowski, Lewandowski arXiv:1912.02556 Eq.7,23 explicitly discuss dressed-metric divergence and propose a finite smooth cutoff. This is therefore not a claim of having first discovered the domain issue. The new result quantifies two distinct smooth-cutoff asymptotics using the actual physical modes and previously formalized lattice spectral error, generalizes the large-volume tail to smooth physical momentum packets, and demonstrates a norm instability of removing the cutoff. The proposed finite-cutoff scheme is not invalidated simply because the limit diverges.

## Actual sLQC normalization and input state

Work in the project's original epsilon=0 parity-folded positive-frequency sLQC sector. Use N=n+1=|nu|/(4lambda_LQC), physical volume proportional to N, scale factor a_N=a_* N^(1/3) with a_*>0. Scalar clock s=sqrt(12pi G) Delta phi, and H_o acts as h_* k on k>0, h_*>0. The physical weighted momentum Hilbert space is L²((0,infty),w(k)dk) with actual first-mode spectral weight
```
w(k)=8 k³/sinh(pi k).
```
A physical spectral representative f is normalized in this measure. Take initially f a smooth rapidly decaying function on [0,infty) (one-sided smooth at 0), in the project's ResolvedInput class. These hypotheses imply physical norm finiteness and the required unweighted integral of k²|f|. H_o^-1/2 f belongs to physical space since w(k)~8k²/pi; there is no zero-momentum atom. We allow f(0) and f'(0) nonzero.

Let psi_N(s) be its actual lattice wavefunction. The genuine finite row estimates already established in the project, not an assumed WDW replacement, are SolvableClockWDWLatticeRows.mode_error, SolvableClockWDWPacketSampling.sampled_error, SolvableClockWDWTravelingPackets.traveling_identity, SolvableClockWDWBallisticReadout.scaled_sample. They give, with L_N=log(4N), G(k)=Gamma(1-i k),
```
sqrt(N) psi_N(s)
 = (2/(i pi)) [integral_0^infty k G(k) f(k) exp(i(s+L_N)k) dk
              - integral_0^infty k conjugate(G(k)) f(k) exp(i(s-L_N)k) dk]
   + O(N^-2).
```
The error is uniform in s, bounded in terms of integral k²|f|. Physical basis completeness and the connection of these rows to the actual unitary clock were already proved in SolvableClockVolumeCompleteness and SolvableClockFullVolumeDomain. For the microscopic first-site preparation, the special exact tail 64s²/(pi² N log^6(4N)) is already in SolvableClockSpatialBornTail/SpatialSurvival. We now prove a general smooth-input tail from the uniform row bound.

## General endpoint tail for actual positive-frequency packets

For the two integrals put g_+(k)=k G(k) f(k) and g_-(k)=k conjugate(G(k)) f(k). Their smooth derivatives are integrable and decay at infinity: derivatives of Gamma on this vertical line may be bounded by the moments of |log v| in the convergent integral G(k)=int_0^infty e^-v v^-ik dv, and f is smooth rapidly decreasing. The endpoint values are
```
g_±(0)=0, g_±'(0)=f(0),
g_±''(0)=2 [f'(0) ± i gamma_E f(0)].
```
Repeated integration by parts gives, uniformly for t tending to plus or minus infinity,
```
int_0^infty g(k) e^(it k) dk
 = -g(0)/(it)+g'(0)/(it)²-g''(0)/(it)³+O(|t|^-4).
```
The third boundary term and remainder are justified by one further integrable derivative. Apply to t=s±L_N, uniformly on compact intervals of s. The difference of the second endpoint terms has leading 4s f(0)/L_N³. The difference of the third terms has leading -4i f'(0)/L_N³ because the two opposite Gamma derivatives cancel. Consequently
```
sqrt(N) L_N³ psi_N(s) -> -(8/pi) [f'(0)+i s f(0)]
N L_N^6 |psi_N(s)|² -> C_f(s)= (64/pi²)|f'(0)+i s f(0)|²
```
uniformly on compact s intervals. The previous O(N^-2) scaled row error is negligible even after multiplying by L_N³. This reproduces the earlier coefficient for the microscopic first-site f=1 using that earlier theorem (f=1 itself was not needed to satisfy the unweighted resolved condition).

By summing using the elementary integral of 1/(N log^6(4N)), the actual high-volume probability has
```
L_R^5 sum_{N>=R} |psi_N(s)|² -> C_f(s)/5.
```
The assertion holds with zero limiting coefficient as well, and is uniform on compact s intervals, because the individual scaled-coefficient convergence is uniform and the comparison integral is independent of s. If f'=f=0 at the threshold, the leading coefficient is zero. For f smooth compactly supported inside k>0, integration by parts to every order in the same row formula gives superalgebraic decay in L_N (plus the N^-2 scaled lattice error), so the displayed normalized tail vanishes uniformly.

## The generalized finite smooth volume cutoff of 1912.02556

The paper's actual Eq.23 defines a generalized dressed scale factor using expectations in the background state itself and proposes a smooth state-independent function
```
F_A(a)=A⁴/(a²+A²)² ,
a_gen,A(s)^4 = < F_A(a) a⁴ >_{psi(s)}/<F_A(a)>_{psi(s)}.
```
Here A>0 is the cutoff scale; this is the actual formula of that proposed regularization, not the original inverse-H weighted formula. Set N_A=(A/a_*)³ and L_A=log(4 N_A). Then
```
F_A(a_N) a_N⁴ /A⁴ = [1+(N_A/N)^(2/3)]^-2 .
```
Use the preceding high-volume survival limit to evaluate the weighted sum over the actual lattice distribution. For a lower bound restrict to N>=K N_A; the weight is at least (1+K^-2/3)^-2 and the tail's log has only the bounded shift log K. Thus after multiplying by L_A^5 the lower limit is at least (1+K^-2/3)^-2 C_f(s)/5. Let K→infty. For the upper bound split at N_A^(1-delta) for any fixed 0<delta<1. Below it the weight is at most N_A^(-4delta/3), hence negligible even after log^5. Above it, the weight is at most one and the survival limit gives C_f(s)/(5(1-delta)^5). Let delta→0. The same reasoning establishes a zero limit when the coefficient is zero and uniformity in s on compact sets. The denominator tends to one by bounded convergence at each time, uniformly on compact s intervals because the clock orbit is compact in Hilbert norm and F_A(a)→I strongly with uniform operator bound.

Therefore
```
lim_{A→infty} [L_A^5/A⁴] a_gen,A(s)^4
   = (64/(5pi²)) |f'(0)+i s f(0)|².
```
At times where the coefficient is nonzero, a_gen,A grows precisely as A/L_A^(5/4) times the fourth root of this coefficient. This is neither a finite cutoff-independent scale factor nor just a state-independent constant normalization. For f'(0)=0 and f(0)≠0, choose any s_*≠0. Then
```
lim a_gen,A(s)/a_gen,A(s_*) = sqrt(|s/s_*|)
```
for all s, including the zero limit at s=0. Thus normalizing the diverging scale at a nonzero clock time does not recover a regular smooth bounce in this cutoff-removal limit. No claim here about the finite-A phenomenology which the paper actually proposes.

The Eq.23 lapse in that paper is N_gen=l³ <H_o^-1> <F_A(a)> a_gen³, where l denotes its fiducial coordinate factor. Consequently its conformal duration over a compact interval in s with nonzero coefficient has leading growth A²/L_A^(5/2), multiplied by the finite nonzero integral of the square root of the above coefficient and the fixed clock conversion l³ <H_o^-1>/sqrt(12pi G). This follows by uniform convergence on such compact intervals. It makes the physical time/conformal normalization dependence explicit.

## The same smooth regulator applied to the original inverse-H dressed moment has a different power

To compare with the original Eq.7, define a direct smooth regularization of its actual numerator,
```
chi=H_o^-1/2 psi, chi(k)=f(k)/(sqrt(h_* k)),
a_old,A(s)^4 = <chi(s),F_A(a) a⁴ chi(s)> / ||chi||² .
```
The denominator is the original <H_o^-1>. This is a specified diagnostic regulator for the original moment, not a claim that the paper's generalized Eq.23 is algebraically this expression. Assume f(0)≠0. The actual inverse-H weighted spectral input again satisfies the resolved L¹ moment conditions, since k^-1/2 at zero is integrable with those powers and w(k)~k². Its two traveling integrals now have k^(1/2) times smooth factors. Subtract the leading function f(0) k^(1/2)e^-k. Its exact Fourier transform is Gamma(3/2)(1∓i L_N)^-3/2. The remainder is O(k^(3/2)) at zero, its first derivative vanishes at zero, and its second derivative is locally O(k^-1/2), integrable, with rapidly decaying tail. Integrating twice by parts gives O(L_N^-2)=o(L_N^-3/2), uniformly in bounded s. Therefore the leading difference of the two traveling integrals is f(0) Gamma(3/2) [e^(3i pi/4)-e^(-3i pi/4)] L_N^-3/2 divided by sqrt(h_*). The existing row error is again negligible. Since 2 sin(3pi/4)=sqrt(2), the actual lattice wavefunction of chi satisfies
```
sqrt(N) L_N^(3/2) chi_N(s) -> sqrt(2/(pi h_*)) f(0),
L_R² sum_{N>=R} |chi_N(s)|² -> |f(0)|²/(pi h_*).
```
Crucially this leading coefficient is independent of s. The states chi are not required normalized; their norm squared is the denominator above.

Apply the identical cutoff survival argument, now exponent two instead of five:
```
lim_{A→infty} [L_A²/A⁴] a_old,A(s)^4 =
      |f(0)|²/(pi h_* ||chi||²).
```
Thus the direct smooth-cutoff original scale behaves as A/L_A^(1/2), not A/L_A^(5/4), and after dividing by its value at any reference time the limiting profile is identically one on compact clock intervals. Its original conformal lapse coefficient ∝ <H_o^-1> a_old,A² grows as A²/L_A. The two natural implementations of a cutoff therefore yield quantitatively different divergent powers and different normalized time profiles, rather than merely different finite constants. This is a concrete manifestation of the domain/regularization issue discussed in the 2019 paper, not a new assertion that the known issue had been absent from the literature.

## Norm instability and semiclassical interpretation

Let f_sc be any physical normalized smooth compactly supported momentum packet entirely within k>0 (it may be chosen around a large momentum with small relative width); let f_ir be a smooth rapidly decaying even profile with nonzero value at zero. For every epsilon>0, form the normalized physical superposition
f_eps=(f_sc+epsilon f_ir)/||f_sc+epsilon f_ir||_phys.
Its Hilbert-space norm distance from f_sc tends to zero with epsilon, and every bounded physical observable expectation differs uniformly by O(epsilon), including after the exact clock unitary. One need not assert finite positive volume moments to measure physical bounded probabilities, phases or energy-density thresholds in this statement. The support-away-from-zero packet may also be chosen with smooth narrow high-frequency spectral density compatible with the existing actual WDW physical scattering packets; the norm argument does not require labeling the admixture's unbounded observables semiclassical.

For f_sc the generalized normalized cutoff coefficient is zero, while for any fixed epsilon≠0 and s≠0 it is strictly positive, proportional to |s epsilon f_ir(0)|². Hence
```
a_gen,A(f_eps,s)/a_gen,A(f_sc,s) -> infinity
```
as A→infty (even if the denominator itself also diverges at a slower rate). This is an explicit discontinuity of the cutoff-removal behavior under arbitrarily small Hilbert-norm perturbations. For f_eps'(0)=0 the normalized time shape collapses at s=0 as above. The inverse-H weighted regularization is also sensitive to the arbitrarily small f(0) component, with its stronger log² law.

Nothing here denies that finite numerical volumes and an appropriate finite A can produce accurate effective perturbation predictions for a particular semiclassical preparation and observational regime. Nor does it refute the source's explicitly finite generalized cutoff construction. What is established is the quantitative actual-state tail controlling removal of these cutoffs, two inequivalent normalization limits, and sensitivity to physically small bounded-observable perturbations. A prediction using either cutoff needs its cutoff prescription and state control declared; it cannot assume that taking A arbitrarily large is benign.
