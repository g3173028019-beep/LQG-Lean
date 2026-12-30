[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive inflaton zero shell: spectral-window fluctuation certificate for the initial-volume interface and physical-norm comparison

Use the proven actual original self-adjoint undensitized massive constraint C, its genuine fixed-branch wave channel U from L²(I;ell²) with C U=U E, and its local spectral kernels κ_n(E) from inflaton-volume-spectral-initial-dictionary.md. The original local smoothing theorem gives κ_n∈L²(I;HS(ell²,H_osc^s)) for every finite oscillator graph order s, with exact source recurrence for almost every E. The positive raw zero-shell pairing on fixed smooth U-probes is already established. It does NOT yet imply the special point E=0 is a regular local scalar evaluation or that the zero-shell physical norm equals the ordinary densitized initial L² norm. Here give concrete spectral-window tests which, if satisfied for the actual source, certify precisely a zero-point evaluation and finite-channel physical norm comparison, and identify a genuine obstruction to claiming global equivalence merely from smoothness.

## 1. Actual window tests without a pointwise kernel assumption

Choose ε_j=ε_0 2^-j inside I and let P_j be multiplication by 1_{[-ε_j,ε_j]} in the true channel energy representation; U P_j U* is the original source spectral projector restricted to the actual wave range. For any fixed scalar graph order s choose its positive norm isomorphism Q_s:H_osc^s→L². Define the real source quantities (the window label ε is also used for any intermediate radius):
```
K_ε = (1/(2ε))∫_-ε^ε κ_1(E)dE
M_ε,s = (1/(2ε)) ||Q_s E_1 U P_ε||_HS²
V_ε,s = M_ε,s − ||Q_s K_ε||_HS².
```
K_ε is the actual first-volume readout of the normalized sharp spectral filter applied to a probe with constant physical fibre amplitude near zero. M_ε,s is the Hilbert–Schmidt energy-window trace of the true local scalar graph readout, not a pointwise assumption. Both are finite for every ε>0 by the established local smoothing theorem. Hilbert–Schmidt kernel isometry gives exactly
```
V_ε,s = (1/(2ε))∫_-ε^ε ||Q_s(κ_1(E)−K_ε)||_HS² dE ≥ 0.
```
This uses the mean cancellation in the Hilbert space of Hilbert–Schmidt maps. Thus V_ε,s measures spectral-window incoherence directly at the true initial volume, including phase dependence of the chosen fixed actual wave identification. No assumed kernel representative at zero enters this test.

A sufficient verifiable summability condition for each desired order s is
```
∑_(j≥0) sqrt(V_(ε_j),s) < ∞.                  [T_s]
```
In fact for ε∈[ε_j/2,ε_j], apply Cauchy–Schwarz to the mean difference on the smaller true spectral window:
```
||Q_s(K_ε−K_(ε_j))||_HS ≤ √2 sqrt(V_(ε_j),s).
```
This in particular bounds successive dyadic increments, so [T_s] gives a unique limit K:H_fibre→H_osc^s in Hilbert–Schmidt norm for all ε→0, together with explicit dyadic error
```
||Q_s(K−K_(ε_j))||_HS ≤ b_(j,s):=√2 ∑_(l≥j) sqrt(V_(ε_l),s).
```
The V_j→0 and convergent average imply M_ε,s uniformly bounded at small ε (on intermediate windows compare raw second moments by the same ratio≤2). For any genuine smooth fixed probe Uf, with f(E) continuous near zero, the difference between its local normalized window evaluation and K_ε f(0) is bounded in H_osc^s by sqrt(M_ε,s) sup_(|E|≤ε)||f(E)−f(0)||, hence tends to zero. This proves exact pointwise *wavefunction* evaluation of the raw physical zero shell under [T_s], in addition to its already proven physical pairing. For multiple graph orders the limits agree by uniqueness under the continuous embeddings. A source Hölder modulus in Hilbert–Schmidt norm at zero would imply [T_s], but that is not assumed or inferred from the existing integrated L² theorem.

## 2. One true initial-volume certificate propagates to actual finite volume pairs

At each E in the previous full-measure set, write the genuine undensitized source row
```
t_n κ_(n+1)(E) = (E−O_n)κ_n(E)−t_(n-1)κ_(n-1)(E), t_0=0.
```
Thus κ_n(E)=T_n(E)κ_1(E) with T_n(E) the actual finite polynomial differential recurrence, degree in E finite at each n, of scalar oscillator order ≤2(n−1). In any fixed finite scalar graph target norm choose sufficiently higher input order. Then T_n(E) is uniformly bounded between these scales for E∈I, with ||T_n(E)−T_n(0)||≤C_n |E|. If [T_s] holds at that input order, the error resulting from replacing T_n(E) in its normalized spectral filter by T_n(0) is bounded by C_n ε sqrt(M_ε,s); it vanishes. The remaining limit is T_n(0)K f(0). Consequently the genuine finite-volume and adjacent-volume zero wavefunction evaluation follows from the one true initial-volume certificate, with the **exact** source zero recurrence. Multiplying slice n by √B_n gives the corresponding original densitized zero solution, using the genuine source inverse-volume congruence at E=0. No equality of these evaluations is inferred at E≠0 without their explicit E B_n^-1 term.

## 3. True physical norm comparison, including a precise finite-channel certificate

The raw spectral-shell physical norm of f(0)=u is ||u||_ell². The actual initial scalar data of the corresponding densitized zero solution, if the above hypotheses hold, are J u with J=√B_1 K. The original independent initial-data clock norm is ||J u||_L². In particular the bounded initial wave evaluation gives the exact one-sided comparison
```
||J u|| ≤ √B_1 ||K|| ||u||.
```
For a chosen finite physical oscillator-level subspace F_N of ell², use J_j=√B_1 K_(ε_j). The actual finite Gram matrix J_j^* J_j restricted to F_N has smallest eigenvalue λ_j. Its entries come from the original initial-volume filtered scalar wavefunctions. If at one j,
```
sqrt(λ_j)>√B_1 b_(j,0),
```
then the exact zero evaluation has uniform bounds on that finite physical sector:
```
[sqrt(λ_j)−√B_1 b_(j,0)] ||u||
 ≤ ||Ju||
 ≤ [||J_j|F_N||+√B_1 b_(j,0)] ||u||, u∈F_N.
```
This follows from the explicit Hilbert–Schmidt tail error and triangle inequality without a pointwise inverse guess. It certifies injectivity and equivalence of the two physical norms *on that exact zero-channel sector*. For an adjacent volume pair, replace J_j by the corresponding densitized pair W_j=(√B_n T_n(0) K_j, √B_(n+1) T_(n+1)(0) K_j); its limit error is bounded by the known graph operator norm times b_(j,s), and the identical singular-value margin certifies the pair norm. The previously proven pair polar normalization can then be used with the zero-channel physical norm; this is not the assertion of equality of the independently selected initial L² norm.

There is an important opposite conclusion in infinite dimension. If [T_s] holds at every required finite graph order then J and every fixed finite-volume normalized evaluation into such ordinary scalar graph/pair norm are compact (indeed Hilbert–Schmidt). No compact map on the full infinite-dimensional ell² channel can be bounded below: an orthonormal sequence is weakly null and its compact images converge in norm to zero. Thus under this strong regularity the two physical norms are in general **not globally equivalent in any fixed finite scalar graph order**, despite smooth and even injective evaluation. One cannot interpret increasingly many certified finite sectors as proof of a uniform lower bound. If J happens additionally to be injective (a separate whole-fibre test), the exact spectral norm on its image is induced by the inverse of its polar metric: for A=J J*, ||Ju||_spectral=||A^-1/2 Ju|| on the closure of the range with the operator's natural domain. This is a well-defined, generally unbounded physical weighting, not the bare initial L² norm. The identity follows directly from the polar factor; it shows how the two norms can be related without forcing impossible bounded equivalence in the smooth infinite-dimensional regime.

## Scope

The criterion uses only actual spectral-window local traces/means and the true volume recurrence. It provides checkable sufficient conditions for exact distinguished-zero evaluation and finite-sector physical norm equivalence, and explains why full norm equivalence cannot be inferred from the existing smooth spectral dictionary. **We have not proved [T_s] at the actual E=0 or verified the singular-value margin for any particular source sector here.** Existing a.e. smoothness and actual fixed-probe raw zero pairing are insufficient for those facts. If the actual zero map is less regular, global comparison remains a separate question. Lean checks the finite centered variance/Gram and source row algebra, with the Hilbert–Schmidt fluctuation estimate, compactness, polar metric and finite-sector error certificate proved analytically.
