[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A fixed reference clock changes the true quantum metric law: compensated, skew 1-stable rather than Gaussian

For the very same spatially averaged metric constraint, fix the upper areal clock T>0 and send only the lower one t to zero. This is the physically natural experiment in which all the comparisons are made to *one initial reference geometry*. Unlike the neighbouring-clock ratio experiment it gives a genuinely heavy-tailed distribution. Rare creation of opposite-momentum gravitational pairs controls its typical spread, mean and variance on three different scales. This statement refers to the Wick-subtracted, reduced mean log longitudinal ruler, not the unsubtracted sign of a classical lapse or a full quantum-spacetime singularity theorem.

## Exact distribution of the spatially physical readout

Use the notation from continuum-gowdy-metric-clock-noise.md and the same outgoing Hankel vacuum in the preferred polarized Gowdy representation; see [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006). Write L=log(T/t), C=gℏ/π, d=πgℏ/4. Set
  F(x)=x²(u²+v²)−x u v,     G(x)=x²(|u|²+|v|²)−x Re(u conj(v)),
  u=H₀⁽²⁾(x), v=H₁⁽²⁾(x).
F'=x(u²+v²) and G'=x(|u|²+|v|²). For continuum frequency n or actual regulated ω=ω_h(n), define
  A=d[G(ωT)−G(ωt)], B=d[F(ωT)−F(ωt)], D=√(A²−|B|²),
  q=|B|²/(A+D)², J=2D/π .
A>|B| as before. Two real oscillator squeeze diagonalisations have identical parameters, respecting angular translations. In each, measuring its diagonal occupation in the original vacuum gives 2k with generating function [(1−q)/(1−qz)]^(1/2) for k. Thus the sum K_n=k_cos+k_sin is geometric: Pr(K_n=k)=(1−q_n)q_n^k. Since vacuum and the summed operator are translation invariant, its outcomes also have exactly this spectral law in the physical zero-total-momentum space. Independent frequencies factor. The exact fully centered anchored clock readout, including the spatial mean 1/(2π), is distributed as
  X_t=Σ_n J_n[K_n−q_n/(1−q_n)] .
The homogeneous metric clock can be fixed independently; its possible O(L) contribution from fixed homogeneous momentum is below the fluctuation scale below. For each fixed positive t, the series defines the same self-adjoint observable as the previous time-integral construction. The genuine variance is Σ|B_n|²/π². For example at gℏ=T=1, t=0.1, n=3 gives q=0.00313424, J=1.86157621 and variance 0.01093000 by the independent pair and kernel formulas.

## A non-Gaussian law with an explicit natural centering

Define the positive scales
  a=gℏT,     j=2a/π,     β=C²/(4a²)=1/(4π²T²),
  M_t=β L²,     R_t=jM_t=κ L²,     κ=gℏ/(2π³T).
The finite, explicitly computable deterministic compensator for rare jumps is
  b_t=Σ_{n≥1}Σ_{m≥1: mJ_n>R_t} J_n q_n^m .
Then
  (X_t+b_t)/R_t ⇒ Z,
  log E exp(i s Z)=∫₀^∞ [exp(i s z)−1−i s z 1_{z≤1}] dz/z² .
This defines the totally right-skewed 1-stable law in the displayed centering convention. It is not a Gaussian and does not have a finite mean. Each finite-t Wick readout, in contrast, has exactly zero mean in the reference vacuum.

Here is the derivation. The geometric characteristic function gives independent positive compound-Poisson jump masses q_n^m/m at mJ_n, with their exact first moments subtracted. At n=yM_t, uniformly for y in any compact subinterval of (0,∞), the Hankel expansions give
  B_n/L→−C,     A_n/n→a,     D_n/n→a,
  M_t q_n→1/y²,              J_n/R_t→y.
In fact F(x)=−(4/π²)log x+O(1), G(x)=(4/π²)log x+O(1) near zero, whereas F(x)=O(1/x), G(x)=4x/π+O(1/x) at infinity. Finite-frequency terms do not cause the law: it is the growing band n of order L². In that band events m≥2 have vanishing total mass and the m=1 Riemann sum tends to dz/z².

For control of the omitted bands, |B_n|≤const_T(1+L) always and ≤const_T/(nt) for nt≥1. Also A_n≤const_T(n+L+1) and A_n≥c_T n at large n (integrate just over [nT/2,nT]). Hence if n≫L then D_n is comparable to n and q_n≤const_T L²/n². For n≤K M_t the total normalized second jump moment is at most const·K, by the exact one-mode variance |B_n|²/π². Frequencies n>const·δ M_t have no jump of size ≤δ R_t once t is small; consequently their complement contributes at most O(δ) to the small-jump normalized second moment. For jumps larger than H R_t, split at n≈H M_t: on smaller n use that second moment divided by H²; on larger n sum q_n/(1−q_n)≤const_T L²Σn⁻². Both are O(1/H). These bounds justify convergence of the compensated characteristic exponent including its tails, with no hidden Gaussian component. Because the centering b_t subtracts the large-jump linear term from the compensator, the displayed truncation convention is exact.

The same limiting distribution holds for every *fixed normal state* in this Fock representation (hence for its physical subspace), with the very same vacuum counterterms. For finite-mode finite-particle bra and ket, the finitely many corresponding Q_n are O(L) on each fixed number vector, negligible compared to R_t. Their characteristic operators tend strongly to identity, leaving the universal high-frequency vacuum block. By boundedness and density the centered characteristic operators converge weakly to scalar multiples of identity. This is not a claim of finite moments or of the geometric individual mode law in an arbitrary excited state.

## Why the vacuum mean and even the variance misreport a typical experiment

The deterministic centering obeys
  b_t=κL³/3+O_T(L²log(2+L)).
For n between const·L² and 1/t the first jump carries
  J_n q_n = κ log²(1/(nt))/n
up to a total O_T(L²) there, by the preceding expansions: the error is bounded by const_T[(1+|log(nt)|)/n+(1+|log(nt)|³)/n²]. The logarithmic integral of the displayed leading term gives L³/3+O_T(L²log L). The region n≲L² contributes at most O_T(L²log L) to b_t since the full one-frequency compensation equals (A−D)/π=|B|²/[π(A+D)], bounded by const_T L²/n outside finitely many low modes. The n>1/t tail is O_T(1); m≥2 above const·L² are negligible. Therefore X_t/L³→−κ/3 in probability *despite its zero vacuum mean*. To resolve fluctuations use the exact b_t or a centering accurate to o(L²); keeping only its leading cubic term is insufficient.

The vacuum variance behaves instead as
  t Var X_t → (gℏ)²/16 ∫₀^∞ |F(x)|² dx>0 .
Indeed Σ|F(nT)|² is finite and |F(x)|² is integrable at zero (log²x) and infinity. Frequencies n≈1/t dominate that second moment; the much lower n≈L² produce the typical stable fluctuations, and the rare compensating mean samples an extended logarithmic band. Thus √t X_t tends to zero in probability while its vacuum variance after the same scaling tends to a positive constant. There is no conflict: the squared readouts are not uniformly integrable. Nor is negative typical *Wick-subtracted* drift a statement that the bare positive classical integrand has changed sign.

## Actual matched gravity grid: probability needs much less resolution than variance

On the odd gravity grid set ω_h(n)=Ω(nh)/h, Ω(q)=√[4sin²(q/2)+2sin⁴(q/2)], n≤(M−1)/2, h=2π/M. Compute b_{t,h} by the exact formula using those frequencies. If h M_t→0, the *same stable law* follows after own centering, since the determined band n≈M_t is resolved and the small/large jump bounds are uniform using 2n/π≤ω_h≤√(3/2)n. The vacuum variance coefficient above instead needs h≪t to recover its full continuum integral. These are different requirements on the same quantum metric observable.

More precisely if h M_t→η in (0,∞), the normalized centered law is infinitely divisible with the same truncation in its characteristic exponent, but the positive jump measure is the pushforward of
  dy/z(y)²,  0<y<π/η,     z(y)=Ω(ηy)/η
under y↦z(y). This follows directly from J_n/R_t→z(y), M_t q_n→1/z(y)² on n=yM_t and the same small-mode bound. It has no large stable tail; the possible upper edge is √6/η. If h M_t→∞ with h→0, the total variance divided by R_t² is O_T(1/(hM_t)) and the centered law on this scale collapses to zero, including its discarded large-jump compensation.

For illustration take meshes h asymptotic to exp(−pL), 0<p<1. The anchored stable width and centered law are already resolved, but the drift coefficient seen with the common Wick convention is only
  lim b_{t,h}/L³ = κ[1−(1−p)³]/3 .
Indeed log n spans only pL; replacing n by Ω(nh)/h changes the log integration by O(1) near the top and has summable relative error O((nh)²) further below. At p=1/2 the grid captures 7/8 of the continuum leading typical drift even though its sampled law around its own center is correct. These results concern the reduced radiative gravitational polarization and the spatially averaged true constraint, not a four-dimensional spin-foam amplitude or a complete quantum selection of classical endpoints.

Lean checks the exact finite squeeze/variance algebra and the accessible-band fraction. Construction of the spectral measure, the compensation asymptotic and probability/regulator limits are analytic.
