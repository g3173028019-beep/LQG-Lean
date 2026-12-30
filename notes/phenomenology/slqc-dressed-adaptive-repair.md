[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Generic fixed-cutoff failure to track the actual sLQC volume front, and a clock-adaptive bounded repair

CP13 analytic theorem with finite coefficient checks. Source Kamiński, Kolanowski, Lewandowski arXiv:1912.02556 Eq.19,21,23, generalized dressed metric with a fixed smooth volume cutoff and approximate projected coefficients. This note no longer depends on the disputed extra factor in their displayed lapse, or on taking the cutoff to infinity at a fixed time. It gives a limitation of a class of fixed-cutoff definitions, and a new explicitly clock-dependent regulator candidate with controlled late-time behavior. The candidate is not claimed to have been proposed or justified in the source, and needs its own physical prescription and perturbative validity analysis.

## Actual fixed-cutoff scale cannot follow typical expanding geometry

Use the original positive-frequency epsilon=0 sLQC sector with clock s=sqrt(12pi G) Delta phi, V proportional to N=n+1, a_N=a_* N^(1/3). Let the normalized physical spectral state f(k_bg) be smooth rapidly decaying, f(0)≠0, as in the preceding packets. The exact fixed-site threshold (from the true quantile row) gives for every site N
```
p_N(s)=|psi_N(s)|² ~ c_N s^-6,
c_N=(64/pi²)|f(0)|² (E T_N)²/N >0
```
as s→+infty; here T_N=log coth(v/(4N)) with v unit exponential and E T_N>0. The state meanwhile does carry its bulk probability to exponentially growing volume. Specifically the already formally verified actual physical flow theorem SolvableClockWDWRadiationTightness.all_states_tight says that for every epsilon>0 a fixed bounded-width log-volume interval centered on s captures at least 1-epsilon of the state for sufficiently late clock. Equivalently Y_s=log(4N)-s is tight. For resolved inputs, SolvableClockWDWSharpDetector.sharp_window_limit and RadiationTightness.density_mass give the more precise weak limit:
```
Y_s converges in distribution to the probability rho(Y)=
 |waveEnvelope(backwardData(f))(-Y)|².
```
This is the actual quantum lattice distribution in the physical Hilbert space; no finite moment of volume is needed.

Now take **any** fixed, nonnegative position cutoff F(a_N) with F(a_N)>0 for at least one finite N and sup_N F(a_N) a_N⁴ <infty. These conditions are enough to make its generalized Eq.23 moments finite and include smooth conventional volume cutoffs (also weaker non-smooth ones). Define
```
a_F(s)^4 = <F(a) a⁴>_s / <F(a)>_s .
```
At one site N_0 with F(a_N0)>0 the exact threshold asymptotic gives
< F > >= F(a_N0) p_N0(s) >= const s^-6
for all sufficiently large s. The numerator is bounded uniformly by assumption. Therefore
```
a_F(s) <= C s^(3/2).
```
This holds no matter how large but fixed the cutoff or how fast it decays. If the geometry is sampled by its exact physical volume projector, its scale is a_N=a_*4^-1/3 e^(s/3) e^(Y_s/3). Tightness gives
```
a_F(s)/a_N -> 0 in physical probability as s→+infty .
```
Indeed choose an interval |Y_s|≤R of arbitrarily high probability; on it a_N≥const_R e^(s/3), so the polynomial upper bound for a_F gives the conclusion. This is an actual failure to track a typical measured background at late scalar clock, independent of any lapse normalization or the specific f(a) used in Eq.23. It is not deduced simply by comparing positive moments (which may not exist). The low-volume rare tail is sufficient to obstruct all such fixed bounded-numerator cutoffs for this physical state class.

For cutoffs whose both bounded weights F(a_N) and F(a_N) a_N⁴ decay by a positive power of N, the preceding weighted dominated convergence applies to both. Their expectations are both asymptotic to respective positive constants times s^-6. Such a generalized scale factor actually converges to a finite positive constant determined by the threshold coefficients c_N, while the physical background's central volume scale grows exponentially. If the second weight instead tends a nonzero constant, the earlier A-specific s^(3/2) growth occurs. No claim is needed about cutoffs with unbounded numerator (those can reintroduce the original moment-domain problem).

The assumption f(0)≠0 is compatible with arbitrarily small physical norm and fixed finite H-graph-norm perturbation of a high-momentum compact-support packet. Its low-volume late tail can have extremely small coefficient, so the asymptotic obstruction need not appear over a fixed realistic finite numerical interval. The theorem does not imply that every proposed regulator fails on every finite region of evolution, or that the full source factorization hypothesis is satisfied here.

## A clock-adaptive cutoff retaining the real typical-volume scale

For an explicitly different candidate, let the regulator move with the physical scalar-clock scale instead of remaining at a fixed volume:
```
A(s)=a_* 4^-1/3 b e^(s/3),  b>0 fixed,
F_s(a)=A(s)⁴/(a²+A(s)²)².
```
For late negative time one may analogously use |s|, or a smooth time prescription with that asymptotic, but we only prove the positive end here. This is a new clock-dependent regulator choice; it is not silently held to be the source's fixed state-independent cutoff.

On the actual spectrum,
```
z_s(N)=a_N/A(s)=e^(Y_s/3)/b,
F_s(a_N)=D_b(Y_s)=(1+e^(2Y_s/3)/b²)^-2,
F_s(a_N)a_N⁴/A(s)⁴=J_b(Y_s)=z_s(N)^4/(1+z_s(N)²)² .
```
Both functions of Y are real bounded continuous strictly positive at every finite Y. Their actual physical expectations converge by the preceding weak distribution limit (or directly by tightness and finite interval approximation):
```
d_s=<F_s> -> D=integral rho(Y) D_b(Y) dY in (0,1),
j_s=<F_s a⁴>/A(s)^4 -> J=integral rho(Y) J_b(Y) dY in (0,1).
```
Hence the associated generalized scale satisfies
```
a_ad(s) = [<F_s a⁴>/<F_s>]^(1/4)
         ~ A(s) (J/D)^(1/4) ~ const e^(s/3).
```
This is a true bounded-observable limit on the original evolving sLQC state; no illegal use of its infinite positive volume moments occurs. The constant measures the exact moving front probability, not a freely substituted classical scale.

It also has the correct leading proper-time *power* for a massless stiff background under either usual discussed lapse normalization. With literal Eq.23 N_s=C <F_s> a_ad³, d_s→D so N_s~const e^s. With the direct coefficient-ratio lapse N_s=C' a_ad³, the same asymptotic exponential holds. Integrating gives tau(s)~positive const e^s and
```
a_ad(tau) ~ const tau^(1/3).
```
This is a genuine recovery of the late scalar-clock relationship and leading proper-time scaling exponent, not a derivation of Einstein equations, curvature convergence, or of the regulator from the full coupled theory. The finite positive constants depend on b and the physical spectral packet.

Narrow actual moving-front distributions make the normalization weakly cutoff dependent. If rho is concentrated near Y_0 and b comparable with exp(Y_0/3), then D_b,J_b are smooth bounded Lipschitz functions with nonzero values bounded away from zero there. At Y_0, J_b/D_b=(exp(Y_0/3)/b)^4 exactly. Concentration bounds on the two integrals therefore give a_ad/A(s) near exp(Y_0/3)/b. This is a concrete sense in which the typical-volume scale can be recovered, with explicitly declared regulator choice and state width.

## Stability of the original projected coefficients under sharp scalar momentum

The preceding note showed the exact late-time fixed-cutoff coefficients of Eq.19 lose their real factorization because the rare-tail <F> denominator tends to zero and the cutoff conditions select the threshold k≈0. The adaptive scheme avoids this mechanism: its d_s and j_s tend to strictly positive finite margins.

Let h_0>0 be a representative background scalar momentum and assume the actual physical state satisfies
```
||(H_o^p - h_0^p) psi|| <= epsilon h_0^p,  p=+1/2,-1/2.
```
This is a precise true graph-norm narrowness condition, e.g. it holds with O(relative width) for a physical packet supported in a short relative interval about h_0; it also allows sufficiently small low-k admixtures because these inverse half moments are finite in the physical measure. It is conserved under the true clock since H_o commutes the evolution. No statement about an unbounded volume variance is used.

Use exactly the source's pre-factorized Eq.19 brackets but with the explicitly new clock-adaptive factor:
```
a_s=<F_s H_o^(1/2)>, b_s=<F_s H_o^(-1/2)>,
c_s=<F_s a⁴ H_o^(-1/2)>.
```
Since both F_s and F_s a⁴/A(s)^4 are bounded multiplication operators of norm at most one, Cauchy-Schwarz gives for every s
```
|a_s-h_0^1/2 d_s|<=epsilon h_0^1/2,
|b_s-h_0^-1/2 d_s|<=epsilon h_0^-1/2,
|c_s/A(s)^4-h_0^-1/2 j_s|<=epsilon h_0^-1/2.
```
At late s, choose d0,j0>0 with d_s≥d0,j_s≥j0, possible by actual weak limits. Suppose epsilon<d0/2. Write a_s=h_0^1/2 (d_s+e_+), b_s=h_0^-1/2(d_s+e_-), c_s/A(s)^4=h_0^-1/2(j_s+e_p) with every |e|≤epsilon. Then the actual complex ratios satisfy
```
| b_s/a_s - 1/h_0 | <= (2 epsilon)/(h_0(d_s-epsilon)),
| c_s/(A(s)^4 a_s) - j_s/(h_0 d_s) |
 <= epsilon(d_s+j_s)/(h_0 d_s (d_s-epsilon)).
```
These follow by exact numerator subtraction and the lower denominator bound. Since d_s,j_s stay away from zero and both ≤1, both relative deviations from the respective real factorized coefficients are O(epsilon/min(d0,j0)), uniformly at late times. In particular relative imaginary components are genuinely small for a narrow enough scalar momentum state in this scheme. This avoids the divergent imaginary kinetic ratio proven for any fixed cutoff and f(0)≠0. The distinction is that the adaptive cutoff samples a bounded portion of the advancing bulk instead of a shrinking postselected low-volume tail.

This is an estimate of actual bracket ratios and their leading real approximation, not an exact proof of unitary field evolution in a projected model or a uniform control on time intervals whose length tends to infinity. The small complex corrections need not vanish exactly unless one chooses an explicitly symmetric projection or takes a further narrow-state limit. Choosing a time-dependent A changes the test vector in the projection; it must be stated as an extra regulator prescription, not inferred from the original quantization.

## Conclusion

For this exact physical state class the fixed bounded-numerator cutoff procedure cannot track the late typical quantum geometry, regardless of the lapse normalization. A clock-adaptive bounded cutoff is a concrete mathematically controlled alternative that recovers the leading classical scale-growth exponent and cures the amplification in the projected coefficients under a precise momentum-narrowness condition. This is a positive candidate, not a proof of unique physical cutoff selection, full gauge invariance, test-field backreaction, or a new theorem about all inflationary LQC states.
