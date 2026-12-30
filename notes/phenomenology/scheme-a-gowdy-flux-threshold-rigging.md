[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive flux-normalized zero-shell rigging including the degenerate transverse clock of the original all-mode hybrid Gowdy scheme A

Use the actual source constraint and canonical proof in notes/canonical-gowdy-hybrid-constraint.md. In the source's transverse spectral coordinates S=ωσ+ωδ, D=ωσ−ωδ, the exact fibre is C=K_S+D²/(2γ²). K_S is the proven self-adjoint infinite Fock × volume operator. The transverse measure in Lebesgue-normalized representation is (1/2)dS dD. The prior regular-shell physical space used ordinary smooth compact clock tests avoiding D=0. This construction removes that exclusion on a concrete natural flux-normalized dense class and allows actual ker K_S if present, without assuming its absence or choosing a new Hamiltonian. The phrase flux-normalized refers to |∂C/∂D|=|D|/γ² for the clock conjugate to D, not to the spatial Gowdy wave flux.

## 1. True clock probes and exact spectral measure

For each sign s=+,− let h_s∈C_c∞([0,∞)) (smooth up to zero, need not vanish at zero). Let F be an arbitrary square integrable vector section in S of the true K_S Hilbert space, initially with compact S support away from zero. Define the original kinematic test wavefunction
```
f(S,D)= sqrt(|D|/γ²) h_s(D²/(2γ²)) F(S)  for sD>0,
        0 at D=0.
```
A finite sum of terms such as this on either branch is allowed. These are genuine Hilbert vectors: set y=D²/(2γ²)≥0, so (|D|/γ²)d|D|=dy. The full norm of one term is (1/2)∫dS ||F(S)||²∫_0∞ |h_s(y)|²dy. The sign-separated transform is exactly unitary from two copies of the y-half-line space with measure (1/2)dSdy to the source D-space. Hence this probe class is dense in the original full kinematic Hilbert space (independent finite product simple functions in S,y and in the separable volume/Fock fibre are dense). The sqrt flux is part of a specified test vector, not a generator modification or an energy-window-dependent rescaling.

For f of this form and g with h replaced by k and F by G, the actual spectral theorem yields
```
〈f, r(C) g〉 = (1/2) Σ_s∫dS∫_R dμ_{S,F,G}(λ)
                       ∫_0∞ dy h_s(y)* k_s(y) r(λ+y).
```
Here μ is the actual matrix spectral measure of K_S and r any bounded Borel function. Mixed signs have zero kinematic pairing, and C preserves each sign. The scalar measure total variation is bounded by ||F(S)|| ||G(S)|| by spectral Cauchy–Schwarz, integrable in S. This does not approximate the Fock dynamics.

## 2. Raw zero-shell density for every spectral type, including an actual zero eigencomponent

Let r_ε be any even nonnegative approximate identity on R, ∫r_ε=1, with concentration at zero. Examples are the normalized hard window, ε/(π(x²+ε²)) Abel, and normalized Gaussian. Each is bounded for fixed ε. For b_s(y)=conj(h_s(y)) k_s(y), extend b_s by zero to y<0, retaining its one-sided limit at y=0. For any λ, the convolution appearing above is bounded by ||b_s||∞. By approximate identity convergence and evenness,
```
lim_(ε↓0) ∫_0∞ b_s(y) r_ε(λ+y) dy
  = b_s(-λ),  λ<0
  = b_s(0)/2, λ=0
  = 0,        λ>0.
```
The endpoint value follows directly: exactly half the even kernel mass lies at y>0, and continuity controls the difference from b_s(0) there. Dominated convergence against actual finite spectral variation and then dS proves the group-averaged physical pairing (the 2π convention for averaging lapse time):
```
B(f,g)=π Σ_s ∫dS [〈F, 1_{K_S<0} b_s(-K_S) G〉
                               + (b_s(0)/2)〈F, 1_{K_S=0} G〉].
```
Thus all raw windows agree for this actual clock-test class, even if K_S has singular continuous components or an exact zero eigenspace. The natural source coefficient 1/2 from dωσ dωδ is retained. For same probes this is positive. The formula is a full all-mode operator statement and avoids the possible divergence of smooth unnormalized D-probes at a degenerate clock root.

For comparison at an actual zero eigenvector the ordinary smooth D-probe with nonzero value at D=0 yields a divergent density of order ε^-1/2 under a sharp symmetric energy window. Indeed |D|<sqrt(2γ²ε), so its mass divided by 2ε grows as ε^-1/2 times that value squared (with the source's transverse measure). By contrast the flux probe gives exactly the half finite coarea density on each one-side limit. This calculation explains the normalization without claiming that zero eigenvectors are already known to exist in K_S.

## 3. Exact positive completion and relational dynamics

After quotient by null vectors the above selected test class completes to two copies, one per clock sign, of ∫^⊕dS 1_{K_S≤0} H_S. Explicitly the representative from a tensor probe on branch s is the negative spectral component h_s(-K_S)1_{K_S<0}F, together with 2^-1/2 h_s(0)1_{K_S=0}F. The physical norm is π times the direct-integral norm. Density follows by smooth compact cutoffs in y approaching one on any finite negative spectral window and on zero; since F is arbitrary, their ranges exhaust all these spectral components in closure. This is a direct-integral spectral completion, not an assertion of normalizable vectors of the full kinematic C at zero.

On the selected regular part this is unitarily identical to the previous group-averaged coarea space: the flux factors precisely cancel the previous derivative weight γ²/|D|. The actual exact clock generator is s sqrt(-2γ² K_S) on the nonpositive spectral subspace, with real unitary phases on λ≤0. The true D clock Fourier translation on the initial kinematic tests multiplies by exp(iTD). In the y-coordinate each branch multiplier is exp(i s T sqrt(2γ²y)); its continuous half-line value at y=0 is one, so applying the approximate identity to these tests directly gives that unitary physical clock action (smoothness at y=0 is unnecessary for this dominated limit, and the physical map extends by continuity).

At λ=0 any two surviving sign components are orthogonal limiting sectors on this chosen test space, and D-clock evolution on them is constant. The original operator does not by itself distinguish or select a unique threshold test topology, so this is a specific positive flux-based rigging, not a proof that all physically admissible riggings select the same threshold multiplicity. If ker K_S is zero for almost every S, the added threshold sector is simply absent. The proof does not require deciding that eigenvalue question.

## 4. Finite Fock cutoff removal and its exact remaining subtlety

Use the actual finite-mode approximants K_(S,M) from the canonical proof, extended with the same free energy on all spectators if desired. They converge in strong resolvent sense and preserve each physical net-momentum sector. At fixed ε the Abel and Gaussian r_ε and the y-integrated scalar matrix-element test function of λ are bounded continuous. Strong resolvent gives the correct all-mode limit; S integration is dominated. For sharp r_ε, the inner y integral with a bounded compactly supported b_s is itself continuous in λ by translation continuity in L¹, so the same conclusion holds. Thus cutoff removal at fixed energy resolution followed by ε↓0 produces exactly the physical pairing above, without any assumption about K_S's spectral type.

The opposite order is not asserted automatically at the threshold. Its scalar multiplier 1_{λ<0}b_s(-λ)+(b_s(0)/2)1_{λ=0} is discontinuous at λ=0 if b_s(0)≠0. Strong resolvent alone controls the reverse order only when the actual spectral measures of the test vectors give zero mass to λ=0 (the regular proof is recovered) or when one independently proves exact threshold mass stability. The error in the integrated pairing coming from this discontinuity is bounded by the corresponding low-energy spectral weight of the two test sections, using spectral Cauchy–Schwarz and smooth cutoffs outside a small λ interval. This identifies the remaining spectral issue precisely instead of equating a finite-mode near-zero eigenvector with a true threshold state.

Lean Scope: SchemeAGowdyFluxThresholdRigging.lean checks the exact original transverse decomposition, scalar energy coordinate, flux Jacobian cancellation, endpoint half-normalization, shell and positivity algebra. The self-adjoint spectral calculus, density, all-mode convergence and threshold rigging are analytic proofs.
