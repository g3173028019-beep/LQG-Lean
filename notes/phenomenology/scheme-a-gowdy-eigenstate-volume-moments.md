[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True scheme-A all-mode eigenstates: polynomial volume localization and common separated source domain

The preceding full original K_S band-virial theorem proves finitely many actual eigenvectors in every compact energy band and a log-weighted Fock regularity for those eigenvectors, without assuming they are absent. Here strengthen this to all polynomial original-volume moments by using a family of bounded smooth caps of power weights and the exact source row on an eigenstate. This is a domain property of every possible true bound eigenstate of the full coupled operator, including energy zero. The result enables exact comparisons in the physical transverse parameter without assuming common domains of all K_S for arbitrary states.

## 1. Actual eigenstate weighted row control

Use the original notation of scheme-a-gowdy-band-virial-dynamics.md: n≥0, x_n=n+1, a_n=a n+a0+O(n^-1), A_n=A_*(ε+2n)^(2/3), B_n=O(x_n^-2/3), and exact source Kψ=Eψ. Fix transverse S≠0, with a>0, and finite real E. The earlier pointwise row estimate, including the genuine stable onsite oscillator graph equivalence at finitely many small n, gives
```
||H0 ψ_n|| ≤ C/A_n [||E ψ_n||+a_n ||ψ_(n+1)||+a_(n−1)||ψ_(n−1)||+(1+|c_S|)||ψ_n||]
```
with finite adjustments at small n. For any real s≥0, if ||x^s ψ||<∞, multiply by x_n^(s−1/3), square and sum. The coefficients x^(s−1/3) a_n/A_n are O(x^s), and neighboring x_n and x_(n±1) are comparable (constants may depend on s). Hence
```
||x^(s−1/3) H0 ψ|| + ||x^(s−1/3) Hint ψ||
       ≤ C_(s,E,S) ||x^s ψ||.
```
The actual Hint graph estimate applies independently at every volume. Write M_n=A_n H0/x_n as before. In particular x^s Mψ has norm bounded by the same right-hand side. No product H0Hint or HintH0 is introduced.

On an eigenstate the prior true row relation Mψ+aYψ=Lψ now has the stronger concrete estimate
```
||x^(s+1) Lψ|| ≤ C_(s,E,S) ||x^s ψ||.
```
Indeed the exact row divided by x gives (E−c_S)ψ/x, O(1/x) neighboring hopping errors, and B_n Hint ψ_n/x with coefficient O(x^-5/3). The above weighted graph bound controls all these terms. All remaining first-neighbor commutator errors and true two-step current errors from the previous theorem have analogous one-power relative decay on this eigenstate. In particular a coefficient O(x^-4/3)H0 or O(x^-5/3)Hint is bounded in x^(s+1) times its source vector by the same prior weighted norm.

## 2. Smooth bounded power cap virial

For α≥1 let the target weight be w(x)=x^α and its bounded cap
```
w_R(x)=[x/(1+x/R)]^α,    R≥1,
g_R(x)=α x^α/(1+x/R)^(α+1).
```
Then w_R increases monotonically to x^α, g_R increases monotonically to α x^α and w_R'=g_R/x. Uniformly in R, derivatives satisfy |w_R'|≤C_α x^(α−1), |w_R''|≤C_α x^(α−2), |g_R'|≤C_α x^(α−1). Let J_v=i[K,X] be the actual bounded source current from the prior proof, X=1+log x, and set A_R=(w_R J_v+J_v w_R)/2. For each fixed R, w_R is a bounded multiplier with actual [K,w_R] bounded (a_n Δw_R=O(R^α)); it preserves the true graph domain by the finite source core and closure. J_v also preserves D(K), already proved. Thus every original eigenstate satisfies exactly zero virial for this bounded A_R:
```
0=⟨ψ,i[K,A_R]ψ⟩
  =⟨ψ,(J_w J_v+J_v J_w)ψ/2⟩
       +Re⟨w_R ψ,C_v ψ⟩,
J_w=i[K,w_R], C_v=i[K,J_v].
```

Use b_n=a_n ΔX_n with exact source current upper coefficient i b_n. Because Δw_R/ΔX is the weighted average of g_R over [x_n,x_n+1] with weight dx/x, it differs from (g_R(x_n)+g_R(x_n+1))/2 by at most C_α x_n^(α−1). Consequently
```
J_w=(g_R J_v+J_v g_R)/2+E_R,
```
with original finite-shift residual coefficients O_α(x^(α−1)). Also [J_v,g_R] has coefficients of the same order. Symmetrizing the first term in the actual virial and commuting these once yields main form ||g_R^(1/2)J_vψ||². All its error terms (including the double commutator with J_v) are bounded in quadratic-form absolute value by
```
C_α ||x^((α−1)/2) ψ||²
```
since J_v is bounded finite shift, the commutator and residual coefficients are O(x^(α−1)), and neighboring weights are comparable. No bound on x^α weighted ψ is presumed.

For the second virial term use the proven exact current row
```
C_v=a² Y²+(a/3)(M Y+Y M)+R_0
```
where R_0 has ordinary O(1/x) geometric coefficients and O(x^-4/3)H0, O(x^-5/3)Hint coefficients in its finite shifts. As in the previous log-virial, commute M through Y, commute Y through w_R in the inner products, and substitute Mψ=−aYψ+Lψ. The leading second form is exactly
```
(a²/3) ||w_R^(1/2) Yψ||².
```
Here all error terms are bounded by C_(α,E,S)||x^((α−1)/2)ψ||² uniformly in R, provided that previous-order norm is finite. Explicitly the R_0 and [M,Y] factors are one power decaying relative to the weighted eigenstate bound of section 1; thus ||x^((α+1)/2) R_0ψ|| and ||x^((α+1)/2)[M,Y]ψ|| are bounded by the previous-order norm, and in pairing with w_R ψ≤x^αψ the two half weights multiply to w. The finite-shift commutator [Y,w_R] has coefficients O(x^(α−1)), so its pairing with Yψ or Mψ is controlled by the previous-order ψ and M norms. Finally the Lψ term costs |⟨Yψ,w_R Lψ⟩|≤C(previous-order norm)² by the explicit stronger row estimate ||x^(s+1)Lψ|| at s=(α−1)/2. These are the only replacements; every estimate is uniform for bounded caps tending to infinity and does not require the new moment a priori.

Consequently the exact actual eigenstate virial proves
```
||g_R^(1/2) J_v ψ||² +(a²/3)||w_R^(1/2)Yψ||²
       ≤ C_(α,E,S) ||x^((α−1)/2)ψ||².
```

## 3. Induction to every polynomial moment and the separated original domain

Let R→∞, using monotone convergence of both weights. The preceding inequality gives finiteness and quantitative bound of ||x^(α/2) J_vψ|| and ||x^(α/2)Yψ||. Since J_v−a J0 has original nearest-neighbor coefficients O(x^-1), its x^(α/2)-weighted action is bounded by the previous-order norm (x≥1, α/2−1≤(α−1)/2). Therefore ||x^(α/2)J0ψ|| is finite too. Ordinary L and L* are linear combinations of Y,J0; the weighted L*ψ norm controls ||x^(α/2)ψ|| since L* shifts isometrically to n+1 and its weight there is no smaller. This proves the new-order bound from the previous order. Induct starting with every true normalizable eigenvector's finite unweighted norm, successively α=1,2,... to obtain
```
∀ s≥0: ||(n+1)^s ψ||<∞,    ||(n+1)^s H0 ψ||<∞,
          ||(n+1)^s Hint ψ||<∞ .
```
The latter two follow by section 1 using input weight s+1/3. This is a genuinely strong volume-localization result for all possible original eigenvectors, including those with all-mode Fock superpositions. Constants depend on s,E,S; no uniform exponential localization rate is asserted.

In particular each eigenvector lies in the separated original source domain: the two linear-growth geometry shifts, volume^(2/3)-weighted H0, and the original bounded-decaying geometry coefficient times Hint all act as Hilbert vectors separately. Since the coefficients change transverse S only by their actual |S|, S² and scalar factors (with the same original semilattice ε), the same eigenvector belongs to the domain of the actual self-adjoint K_(S') for every fixed S'≠0 on that semilattice. To see this rigorously, truncate its volume tail: the separate graph bounds ensure all source action tails tend to zero for every S', including the finitely many boundary-crossing hopping terms. For each resulting finite-volume vector approximate the Fock components in their common D(H0) graph by actual finite occupations; the exact Hint bound ensures convergence of its actions. Closedness of K_(S') gives the claimed original graph membership and row action, without assuming D(K_S)=D(K_(S')) for all states. This special common domain result for true eigenvectors will allow exact parameter-comparison identities even though general operator domains may differ.

## Scope

Any existing true point state of the original scheme-A all-mode K is polynomially volume-localized to every order, with its correspondingly weighted actual Fock graph norms. This is independent of scattering completeness or the eigenstate's Fock occupation distribution; it includes possible threshold E=0 states, but does not prove their existence or absence. It strengthens the finite-rank compact-band result and gives genuine separated source domain information. No uncontrolled products of original Fock Hamiltonians or claims of exponential decay are made. Lean checks the cap derivative multiplier, eigenrow and symmetrized-current coefficient algebra; the domain, weighted form and induction proof are analytical.
