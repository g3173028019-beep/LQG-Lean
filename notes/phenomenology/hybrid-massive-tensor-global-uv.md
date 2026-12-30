[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual complete massive hybrid LQC tensor propagation: global ultraviolet Jost transfer and exact two-tail stationary-phase law

Use the true effective hybrid tensor mass on the same complete massive quadratic inflaton trajectory of hybrid-massive-scalar-global-resonance.md (source effective tensor formula in Universe 8,463 (2022) Eq.(5), and actual standard LQC homogeneous equations). The prior note gave full finite-time Fock propagation, exact massive scalar resonance, and tensor per-k Jost existence. It left the global massive tensor ultraviolet all-mode question because derivatives of its oscillating mass are not absolutely integrable. Here solve that exact oscillatory-tail issue: the genuine pressure oscillations cause two high-k stationary-phase production contributions, with sharp k^-9/4 envelope and explicit source constants; the full ultraviolet Fock particle number and produced free energy are finite. No pure massless background, free frozen-tail approximation, or assumed exponential suppression is used.

## 1. Actual massive tensor potential and derivative control

Write s(η)=s_t(η)=M(t)(3 cos2θ−1), 
```
M=(4πG/3) a²ρ,
a(t)=a_± |t|^(2/3)(1+O(|t|^-1)),
H=±2/(3|t|)+O(|t|^-2),
ρ=(6πG t²)^-1(1+O(|t|^-1)).
```
Here θ on either tail is defined with respect to increasing cosmic t so θ=mt+θ_±+O(|t|^-1); this follows from the polar equations and time reversal (choose the phase convention for dotφ consistently). Consequently η=±3|t|^(1/3)/a_± + η0,± + O(|t|^-2/3) and M=(2/9)a_±² |t|^-2/3(1+O(|t|^-1)). In particular M=O((1+|η|)^-2). Exact differentiations yield
```
M' = a M H (2−6cos²θ)=O(|η|^-3),
M''=O(|η|^-1),   a'=a²H=O(|η|),   a''=a³(2H²+Hdot)=O(1).
```
The O(η^-1) second derivative is genuine: it comes from differentiating the rapidly oscillating scalar pressure phase. Differentiating θ−mt−θ_± with respect to η gives O(|η|^-1) and second derivative O(|η|). This follows from θdot−m=O(1/|t|) and θddot=O(1/|t|), proved in the prior note.

Use a smooth fixed separation of compact center and both tails. On either tail replace the oscillatory factor exp(±2iθ) by exp(±2i(mt+θ_±)) in s, retaining an explicit error e:
```
e=O(|η|^-5),   e'=O(|η|^-3),   e''=O(|η|^-1).
```
These follow by product differentiation using θ−mt−θ_±=O(|η|^-3), its first and second derivatives above, and t'=a=O(η²), t''=a'=O(|η|). Thus the leading source mass is its real mean −M plus the two conjugate oscillatory terms (3/2)M exp(±2i(mt+θ_±)), with a controlled small tail error. M,e are smooth in the compact region.

## 2. Fourier transform of the true mass: stationary points at a=k/m

Consider I_k=∫_R e^-2ikη s(η)dη. The compact smooth region, mean term and phase replacement error are o(k^-5/4). To show the latter two: for M integrate once globally, since M'∈L¹. Split the derivative integral at |η|~R=k^(1/3) with smooth cutoff. Its tail ∫|M'|=O(R^-2), and the compact piece admits a further integration by parts with ||M''||_(|η|≤2R)=O(log R); including cutoff errors gives O(k^-1 R^-2+k^-2 log R). For e split first using |e| tail O(R^-4), then twice integrate the compact piece (the second derivative integral O(log R)), yielding O(R^-4+k^-2 log R). Both are o(k^-5/4). Smooth compact terms admit even faster decay.

Of the two oscillatory signs, exp(−2imt) has no stationary point against exp(−2ikη), since t'=a>0. Exp(+2imt) has phase Φ_k(η)=2m t(η)−2kη, with a unique stationary point on each tail when
```
a(t_(k,±))=k/m, η_(k,−)<0<η_(k,+).
```
For large k these lie far outside the bounce/inflation region and |η_(k,±)|∼const √k. Monotonicity of the true expanding/contracting a at large |t| ensures uniqueness there, while the bounded central a cannot reach k/m. The genuine phase second derivative 2m a' has positive sign on the expanding tail, negative on contracting.

For clarity justify the remainder away from the stationary regions. Take fixed small/large constants c0,C0 so the near stationary neighborhoods lie inside c0√k≤|η|≤C0√k, and choose smooth partitions on this scale. In |η|≤R=k^(1/3), phase derivative is bounded below by k, phase higher derivatives a'=O(|η|), a''=O(1). Two integrations by parts on smooth partitions give O(k^-2 log k) or less. In R≤|η|≤c0√k the phase is still bounded below by c k; one integration by parts yields contributions O(k^-1∫_(|η|≥R)|M'|)+O(k^-2∫_R^(c0√k) M |a'|)=O(k^-5/3+k^-2 log k), with the smooth cutoff gradients of the same or smaller order. In |η|≥C0√k use |Φ'|≥c η², giving after one IBP O(∫_(C0√k)∞ η^-5 dη)=O(k^-2). On the annulus away from stationary roots use again |Φ'|≥c k and the same estimates, for either sign. The entire minus-sign phase is covered by these nonstationary regions, including that annulus. The positive sign's two stationary contributions are now the sole k^-5/4 terms.

For each tail set η=√k z, scaled phase Ψ_k(z)=Φ_k(√k z)/k^(3/2) and amplitude m_k(z)=k M(√k z). Near the stationary root z_(k,±), the scaled phase's second derivative is bounded away from zero, third derivative is uniformly bounded by the true a'' bound, and the scaled amplitude and its first derivative are uniformly bounded. Consequently ordinary one-dimensional stationary phase with parameter k^(3/2) applies uniformly. A direct proof takes |z−z_k|≤L k^-3/4 with L→∞ slowly, cubic Taylor error O(L³ k^-3/4), amplitude error O(L k^-3/4), and outside integrates once by parts using nonvanishing derivative ≥c|z−z_k|, giving tail O(k^-3/4/L) at the scaled integral, plus lower smooth terms. It gives the exact stationary coefficient using the true values of M,a',t at the stationary event, with o(k^-5/4) error after the amplitude and Jacobian factors. No assumption about high derivatives of the massive oscillation is made.

Therefore
```
I_k = Σ_(ε=−,+) (3/2) M(η_(k,ε)) √[π/(m |a'(η_(k,ε))|)]
       exp{i[2m t_(k,ε)−2k η_(k,ε)+2θ_ε+ ε π/4]}
       + o(k^-5/4).
```
The exact asymptotic amplitude follows from
t_(k,ε)∼ε(k/(m a_ε))^(3/2),
M∼(2/9)m a_ε³/k,
|a'|=a²|H|∼(2/3) a_ε^(3/2) m^-1/2 k^1/2.
Thus each term has magnitude
```
√(π/6) m^(3/4) a_ε^(9/4) k^-5/4 (1+o(1)).
```
The phases retain the actual t and η of the stationary events: replacing them by leading dust formulas would in general incur large phase errors. Both tails can interfere, so we claim a two-term asymptotic with sharp component constants, not a pointwise nonzero lower bound for their oscillatory sum.

The same estimates, allowing one additional terminal boundary in each IBP and incomplete stationary Fresnel intervals, give
```
sup_Y |∫_(-∞)^Y e^(±2ikη) s(η)dη| ≤ C/k.
```
For M and e a single IBP with absolutely integrable first derivative and bounded endpoints gives this bound; for the stationary pieces uniform incomplete stationary estimates give O(k^-5/4). Off-stationary terminal terms at inner radii ≤C√k are bounded by M/|Φ'| (or the excluded stationary-window edge estimate); smooth compact terms by one IBP. This bound is enough for the exact Jost comparison.

## 3. Actual nonperturbative-in-scattering Jost correction, not just first Born

The tensor equation μ''+[k²+s(η)]μ=0 with s∈L¹ has the actual normalized left Jost plane wave and write it μ=e^-ikη χ_k(η) after removing its constant normalization. The Volterra kernel bound C/k implies
||χ_k−1||∞≤C/k.
The differentiated exact Volterra expression for χ_k' is the oscillatory incomplete integral of s χ_k. Split χ_k=1+(χ_k−1), use the uniform incomplete raw integral bound above and the L¹ norm of s to obtain
```
||χ_k'||∞ ≤ C/k.
```
The exact future Bogoliubov coefficient (up to the usual fixed mode phase/sign convention) is (1/(2ik))∫ e^-2ikη s(η) χ_k(η)dη. We show that replacing χ_k by one in this integral changes it by o(k^-5/4), not simply the insufficient crude O(k^-1).

For the mean, phase-error and compact terms, multiply by δχ_k=χ_k−1. They have absolutely integrable first derivatives, and ||δχ_k||∞+||δχ_k'||∞=O(k^-1); a single integration by parts gives O(k^-2). For each leading oscillatory tail term use phase ±2mt−2kη, amplitude M δχ_k. Outside the annulus c0√k≤|η|≤C0√k the phase derivative is uniformly separated as in §2. One integration by parts gives O(k^-2) on the inner region (bounds on M,M', derivative δχ_k and phase derivative), and even smaller outside the annulus (decaying M and phase derivative ∼η²). On the annulus itself no stationary estimate is needed for the correction: absolute value ≤O(k^-1)×O(k^-1)×O(√k)=O(k^-3/2), since M=O(k^-1) there. Consequently the exact Jost correction is O(k^-3/2)=o(k^-5/4) in the mass integral, strictly subleading. This proof uses the exact all-line Volterra propagation and does not assume weak potential or finite time scattering as the final answer.

## 4. Actual all-mode ultraviolet consequences

With the corresponding overall convention sign of β, the result is
```
β_k = (1/(2i)) √(π/6) m^(3/4) k^-9/4
      Σ_(ε=−,+) a_ε^(9/4)
         exp{i[2m t_(k,ε)−2k η_(k,ε)+2θ_ε+ ε π/4]}
      +o(k^-9/4).
```
In particular |β_k|≤C k^-9/4. Thus on the original three-dimensional torus the ultraviolet sum over actual Fourier modes of |β_k|² converges, and so does the produced free conformal energy weighted by k. In the continuum counting comparison both ultraviolet integrals ∫ k² |β_k|² dk and ∫ k³ |β_k|² dk converge (large-k powers −5/2 and −3/2 respectively). This extends finite-interval implementability to the full massive tensor in/out transformation in the original compact torus (its finite infrared mode set poses no accumulation), and gives finite ultraviolet produced energy without asserting finite unregularized stress tensor. The exact Wronskian normalizes |α_k|²−|β_k|²=1. The tensor evolution in and out is therefore a genuine Fock unitary in the stated physically specified massive background, in contrast to the ordinary scalar adiabatic out failure established in the previous packet.

For noncompact continuum k→0, an independent infrared bound with the actual massive dust inverse-square tails is needed before claiming finite **total** number/energy; the present result closes the ultraviolet end and the actual compact spatial model. The two high-frequency production components are physically associated with the times when the wave's physical frequency k/a equals the massive scalar oscillation frequency, one in each tail. This is a true oscillatory source effect absent from assuming purely massless far backgrounds. It is not a comparison to an approximate potential power spectrum or a claim about a microscopic full-theory perturbation/backreaction evolution.

Lean boundary: HybridMassiveTensorGlobalUV.lean checks the source pressure mass split, massive asymptotic constants, stationary amplitude square and Born-factor arithmetic. Actual derivative bounds, uniform oscillatory estimates, stationary phases, exact Volterra error and infinite Fock sums are analytic proofs.
