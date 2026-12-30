[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive hybrid LQC scalar: exact large-comoving-wave-number crossover from early adiabatic propagation to the resonant oscillatory tail

Use the actual massive effective hybrid scalar propagation and true homogeneous background estimates of hybrid-massive-scalar-global-resonance.md (original scalar mass formula Universe 8,463 Eq.(5),(7)). There we established that the full massive end is resonant and has no ordinary massive-oscillator out vacuum. Here connect a true finite-time high-k adiabatic state to its very late resonance, resolving the growing asymptotic coefficient at high k. This is a controlled full-tail matched limit, not a phenomenological replacement of the inflationary bounce or an assumed parametric fit.

## 1. Physical detuning/resonance competition fixes a highly nonuniform time scale

On the expanding oscillatory tail, a(t)=a∞ t^(2/3)(1+O(t^-1)), θ=mt+θ∞+O(t^-1), and actual scalar q=√a v solves
```
qddot + [m² + k²/a² + (4m/t) sin(2mt+2θ∞) + O(t^-2)] q=0.
```
The O(t^-2) remainder here is independent of k if k²/a² is retained exactly, as follows from the source mass formula. The previous fixed-k proof absorbed this detuning in an integrable remainder, but that is **not uniform in k**. For k→∞ set
```
Λ=k²/(2m a∞²),   z=3Λ t^(-1/3),   t=(3Λ/z)^3.
```
The resonance crossover occurs at z of order one, t of order k^6, much later than the onset of massive physical frequency k/a≪m. The exact detuning in the rotating amplitude equations is (k²/a²)/(2m)=Λ t^-4/3(1+O(t^-1)); the ratio to resonant 1/t is z/3. A massless high-k propagation limit at fixed time therefore does not describe the eventual complete massive scalar tail.

As before let ψ=mt+θ∞, q=A cosψ+B sinψ, qdot=m(-A sinψ+B cosψ), Y=(A,B). Expand the actual varying amplitudes exactly using the above mode equation. The mean of the resonant rotating term is D/t, D=diag(1,−1). The detuning term's mean is Λ t^-4/3 J, with J=[[0,1],[-1,0]]. Their oscillatory remainders are fixed smooth periodic mean-zero matrices times t^-1 and Λ t^-4/3 respectively. The remaining actual background error is O(t^-2+Λ t^-7/3). More explicitly
```
Ydot=[D/t+Λ t^-4/3 J + M̃(ψ)/t+Λ t^-4/3 Ñ(ψ)
                       + R_k(t)]Y,
||R_k||≤C(t^-2+Λ t^-7/3).
```
No averaging assumption over a finite physical time was made; these are exact splits with controlled original background errors.

Use bounded periodic primitives of M̃,Ñ divided by m under differentiation in t, and set Y=(I+Q_0(t))Z, where Q_0 is those primitives times t^-1 and Λ t^-4/3. For sufficiently large t in the tail considered below this is invertible; its differentiation cancels both periodic matrices and leaves
```
Zdot=[D/t+Λ t^-4/3 J + R̃_k(t)]Z,
||R̃_k||≤C(t^-2+Λ t^-7/3+Λ² t^-8/3).
```
All terms follow by differentiating the slowly varying envelopes and multiplying by Q_0=O(t^-1+Λ t^-4/3). Passing to z with dz/dt=−z/(3t) gives the actual averaged crossover
```
dZ/dz = [−J−(3/z)D + E_k(z)] Z,
||E_k(z)||≤C Λ^-3 z²(1+z+z²).
```
For any compact 0<z1≤z≤z2 this is a uniform vanishing error; the true mode transfer converges to the displayed limiting 2×2 system. We also need uniform endpoint control and matching to earlier actual high-frequency propagation, established below.

## 2. Exact limiting Riccati–Bessel connection

Writing the real limiting amplitudes (A,B),
```
A' = −B−3A/z,   B' = A+3B/z   (now prime=d/dz).
```
Eliminating B gives A''+[1−12/z²]A=0; eliminating A gives B''+[1−6/z²]B=0. These are exactly Riccati spherical Bessel equations with angular indices 3 and 2, related by the lowering identity. Use the real fundamental columns
```
F_j(z)=(z j_3(z), −z j_2(z)),
F_y(z)=(z y_3(z), −z y_2(z)).
```
From (z j_l)'=z j_(l-1)−l j_l and same y_l, these solve the true limiting two-component system. Their determinant is constant −1 by the Wronskian or the large-z oscillatory values.

At small z their exact leading powers are
```
F_j=(z^4/105+O(z^6), −z³/15+O(z^5)),
F_y=(−15 z^-3+O(z^-1), 3 z^-2+O(1)).
```
At large z, F_j=(cos z,sin z)+O(z^-1), F_y=(sin z,−cos z)+O(z^-1). The positive detuned rotating complex mode is therefore (F_j+i F_y)/√(2m) up to a common phase, since it tends e^(iz)(1,−i)/√(2m). The large-z fundamental matrix and its inverse are uniformly bounded on z≥1, not merely polynomially controlled by an absolute Gronwall estimate.

## 3. Actual uniformly normalized decaying tail mode reaches the limiting crossover

Let q_-(k,t) denote the true real decaying asymptotic mode of the original scalar equation, normalized at fixed k by q_-∼t^-1 sinψ, qdot_-∼m t^-1 cosψ, as established in the previous massive packet. Its real rotating amplitudes have Y_-∼(0,t^-1). Normalize by (3Λ)^3 and similarly Z_- after the near-identity averaging. On z↓0 this fixes Z_-^scaled∼(0,z³), because Q_0→0. The limiting stable solution with precisely this normalization is −15 F_j(z).

Here convergence at the singular endpoint can be proved uniformly, not assumed from compact-z continuity. On 0<t_z≤z≤z0 small (t_z a variable in the z equation, not cosmic time), the limiting fundamental transfer norm is bounded by C[z³ t_z^-3+z^-3 t_z³], from the explicit two columns and their inverse. Solve the actual scaled boundary mode by the Volterra equation
```
Z_sc(z)=−15 F_j(z)+ ∫_0^z F(z)F(w)^-1 E_k(w) Z_sc(w) dw.
```
In the norm sup |Z_sc(z)|/z³ the integral operator is O(Λ^-3 z0³): its numerator bound from E_k(w)=O(Λ^-3 w²) and |Z_sc(w)|≤Cw³ is CΛ^-3∫[z³ w²+z^-3 w^8]dw = O(Λ^-3 z^6). Thus a contraction for large k selects exactly the unique decaying normalized mode, and gives convergence to −15 F_j on that small-z interval. Standard bounded-interval transfer extends it to any fixed Z. The actual near-identity correction Q_0 vanishes in this rescaling limit. This proves precisely which true massive endpoint mode is selected, not just existence of a family of approximate Bessel functions.

For larger z, choose t_e=Λ², z_e=3Λ^(1/3)→∞, still in the very late low-density regime. The total perturbation integral over [1,z_e] satisfies
```
∫_1^(z_e) ||E_k(z)|| dz = O(Λ^-4/3).
```
Since the limiting F matrix and inverse are bounded there, variation of constants gives uniform error →0 on this entire widening interval, extending the preceding normalization. In particular at this actual intermediate time,
```
(3Λ)^3 Y_-(k,t_e)
    = −15 (cos z_e,sin z_e)+o(1).
```
This is a precise nonuniform high-wave-number statement about the true decaying endpoint mode. The growing real mode is only unique up to addition of this stable one, but its coefficient in any physical solution is independent of that ambiguity once the usual leading t cosψ normalization and Wronskian are fixed.

## 4. Genuine early-to-middle adiabatic propagation reaches the detuned side of the crossover

Take any fixed finite original conformal/cosmic time t0 and high-k positive adiabatic mode data there (the usual fixed finite-time massless normalization for v differs by o(1) from the following WKB normalization). On a finite interval from t0 to a large fixed T the actual mode frequency is dominated by k/a and smooth, so the finite-time high-k estimates give negligible negative component in the standard WKB basis. On the tail use exact baseline
```
ω(t)=sqrt(m²+k²/a²),  WKB waves=(2ω)^-1/2 exp(∓i ∫ ωdt).
```
The corresponding WKB residual is O(H²+|Hdot|)=O(t^-2), independently of k (differentiate p=k/a and the frequency). The true remaining potential is 4m/t sin(2mt+2θ∞)+O(t^-2) by §1. The O(t^-2) divided by ω is uniformly integrable and its integral tends to zero as k→∞ by dominated convergence at fixed t. The exact WKB variation matrix consists of this small L¹ remainder and finitely many oscillatory terms with amplitudes b=O(m/(tω)), |b'|=O(|b|/t), and phases ±2mt, ±2∫ω±2mt. Here the O(t^-2) replacement of θ by mt+θ∞ is justified by the true background, removing the otherwise rapidly oscillatory θ' error in a phase derivative.

All phases are nonstationary on [T,t_e]. The potentially slow phase derivative is proportional to ω−m>0, with |(ω−m)'|/(ω−m)≤2|H|. In the mass-dominant part (k/a≤m), its ratio satisfies
```
|b|/(ω−m) ≤ C t^(1/3)/Λ,
max_(t≤t_e) ≤ C Λ^-1/3.
```
In the earlier relativistic part the phase gap is comparable to ω, with b/gap=O(m/(tω²)), uniformly small as k→∞ at fixed T and controlled by t^-1. More explicitly its supremum tends to zero by first restricting t to a fixed compact interval (ω→∞) and then taking the large T tail bound. For the other phases (sum or diagonal) the same or stronger estimates hold. Their envelope derivative ratio is bounded by C/t times the ratio because ω'/ω and (ω−m)'/(ω−m) are O(1/t).

For each matrix term b(t)exp(iϕ(t)) use the near-identity primitive b exp(iϕ)/(iϕ') to cancel it from the first-order WKB amplitude equation. The summed primitive is uniformly o(1) on [T,t_e]. The integrated residual from envelope differentiation and products with the original O(1/t) matrices is controlled by
```
C ∫_(mass-dom) t^-1 (t^(1/3)/Λ)dt = O(Λ^-1/3)
```
and in the relativistic region by an integrable O(t^-2) bound tending to zero pointwise in k. The already integrable WKB and background errors vanish as above. Gronwall for this transformed residual then proves the exact solution's WKB amplitudes stay (1,0)+o(1) to the intermediate t_e, for any fixed initial high-k positive adiabatic data. This is actual mode propagation from finite t0 (including bounce if between t0 and T), not a new initial condition at t_e.

At t_e, ω−m→0 and WKB derivative corrections vanish; the actual physical rotating vector is therefore
```
Y_in(k,t_e) = e^(iχ_k)(1,−i)/√(2m) + o(1)
```
for some real accumulated phase χ_k. Combining with §3 and the exact large-z Bessel asymptotic, the true mode corresponds in the crossover to (F_j+iF_y)/√(2m) up to a common phase; uniform convergence on compact z follows from the bounded transfer and the measured relative-phase normalization. This establishes the actual bridge between arbitrary fixed early adiabatic data and the late resonant scaling, not just a formal matched ODE.

## 5. Exact high-k growing endpoint amplitude of the actual physically propagated scalar

Write the actual normalized physical mode at the late tail as q_k=C_+(k)q_+(k)+C_-(k)q_-(k), with q_+ normalized by t cosψ, q_- by t^-1 sinψ as before. Their true Wronskian W(q_+,q_-)=m; C_+ is independent of adding any multiple of q_- to q_+. The rotating coordinates preserve W=m det(Y_1,Y_2) exactly at every t. At the actual t_e,
```
Y_-(t_e)=(3Λ)^-3 [−15(cos z_e,sin z_e)+o(1)],
Y_k(t_e)= e^(iχ_k)(1,−i)/√(2m)+o(1).
```
Their determinant has leading coefficient of absolute value 15 (3Λ)^-3/√(2m), since |−i cos z_e−sin z_e|=1. Thus using C_+=−W(q_-,q_k)/m,
```
|C_+(k)| ∼ 15/[√(2m) (3Λ)^3]
         = [15/(√(2m))] (2m a∞²/3)^3 k^-6 .
```
This is the exact high-comoving-frequency scaling of the physical resonant growing mode coefficient selected by a genuine earlier adiabatic quantum mode. It is independent of the arbitrary real stable admixture in q_+. The scalar field's eventual growth is therefore delayed and strongly suppressed at high k, not uniform in k over the infinite future. The same analysis time-reversed describes the contracting massive end with its own a∞ and phase. It does not imply ordinary out Fock unitarity (there is no ordinary stationary massive out vacuum by the previous proof), nor determine a unique k-dependent resonant complex reference polarization; such a definition would also require choosing the stable admixture and studying uniform residual Bogoliubov summability. It does quantify the actual physical resonance and demonstrates why taking k→∞ at a fixed time and t→∞ at fixed k are different physical limits. On every finite interval the true microscopic effective scalar field remains Fock-unitary as already proved.

## Scope

For the original effective massive hybrid scalar equation we now have a controlled real two-ended propagation, its actual low-density resonant powers, and the exact high-k adiabatic-to-resonant crossover with source-dependent scale t~k^6 and sharp growing amplitude coefficient. The analysis retains the actual massive bounce between finite times (its smooth finite-time propagation), the genuine background coefficients and the full scalar-mode equation; it is not a pure test massless replacement or a proposed inflationary observable from a different asymptotic vacuum prescription. Completing an all-line **resonant** complex Fock comparison and the microscopic full hybrid quantum-background backreaction remains separate.

Lean boundary: HybridMassiveScalarResonantCrossover.lean checks the exact averaged two-component elimination, Riccati ladder, determinant and clock scaling identities. The actual tail error bounds, uniform crossover, early adiabatic propagation, stable zero-end mode comparison and high-k coefficient are analytic proofs.
