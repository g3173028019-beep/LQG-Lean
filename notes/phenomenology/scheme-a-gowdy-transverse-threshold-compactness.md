[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original all-mode scheme-A transverse family: true eigenstate graph compactness, locally finite exceptional zero parameters, and joint shell/UV physical limit

Use the actual original fixed-positive-semialattice family K_s=s T+H_A+s² D_0, s=|S|>0, of the preceding source transverse threshold theorem. We already proved all actual normalizable eigenstates have every polynomial volume and associated H0/Hint graph moment, and that small nonzero s has definite positive pencil slope Q_s=H_A/s²−D_0, so the parameters there with genuine K_s zero eigenstates are countable. Here strengthen the eigenstate compactness uniformly on true transverse/energy compact sets, show the exceptional zero parameters are **locally finite** in that actual small-s interval, and deduce joint cutoff/threshold physical convergence even without a prescribed ordering. No general analytic continuation of embedded eigenvalues or common-domain family is assumed.

## 1. Uniform actual eigenstate moments and separated-graph compactness

Fix any compact true parameter interval J⊂(0,∞) and compact energy interval I⊂R. Consider all genuine normalized eigenstates K_s ψ=Eψ for s∈J and E∈I. In the prior capped-power virial and weighted source row argument, constants can be chosen uniformly on these intervals. Indeed hopping coefficient a(s) scales linearly with s and has uniform strictly positive lower bound; the actual A_n is independent of s, B_n=s² B_(0,n) and c_S quadratic, with all required source coefficient asymptotic powers and first differences uniform on J. The exact stable onsite oscillator graph equivalence is locally uniform in its A>0 and B≥0 coefficients, by the prior two-mode squeeze bounds; only finitely many exceptional small volumes require using that graph equivalence instead of the large-n absorption. The remaining virial coefficient and weight derivative constants depend only on the desired moment order. Thus induction starting from unit norm gives, for every fixed q≥0,
```
sup_(s∈J,E∈I, K_sψ=Eψ, ||ψ||=1)
 (||x^q ψ||+||x^q H0 ψ||+||x^q Hint ψ||) <∞ , x=n+1.
```
This is uniform over the original all-mode eigenstates, not over general band wave packets. In particular uniform positive volume moment controls all volume tails, and the actual H0 has compact resolvent on the full balanced Fock space, so each fixed finite-volume set of such vectors is relatively compact by its H0 graph norm bound. A finite-volume truncation and diagonal subsequence argument therefore give relative Hilbert-norm compactness of this whole normalized eigenstate collection.

More strongly take any sequence s_j→s_*, E_j→E_*, and actual normalized eigenstates ψ_j→ψ in Hilbert norm after subsequence extraction. Then ψ norm one. At each genuine fixed volume n,
```
F_n(s_j) ψ_(j,n)
 = (E_j−c_(s_j))ψ_(j,n)−a_n(s_j)ψ_(j,n+1)−a_(n−1)(s_j)ψ_(j,n−1),
F_n(s)=A_n H0+s² B_(0,n) Hint .
```
The right side converges in the actual Fock norm. Replacing F_n(s_j) on the left by F_n(s_*) contributes only (s_*²−s_j²)B_(0,n) Hint ψ_(j,n), which tends to zero by the established uniform local graph bound. Closedness of the exact stable F_n(s_*) and equivalence of its graph to D(H0) gives ψ_n∈D(H0) and convergence of both H0ψ_(j,n) and Hint ψ_(j,n) to the true actions on ψ_n. This includes the complete creation tails. The higher uniform eigenstate moments and Fatou's lemma give uniformly small weighted tails for any prescribed finite graph weight; combine with finite-n convergence. Consequently for every finite q,
```
x^q ψ_j→x^q ψ,
x^q H0 ψ_j→x^q H0 ψ,
x^q Hint ψ_j→x^q Hint ψ
```
in the actual Hilbert norm. The same is true of the actual separated geometry hopping, H_A and D_0. Their previous common-domain proof therefore permits applying the original K_(s_*) to ψ and passing the full source row to the limit: K_(s_*)ψ=E_*ψ. This proves relative compactness in each such separated graph topology and persistence of a genuine eigenstate at a parameter/energy accumulation point, not merely convergence to a weak or approximate solution.

As a further consequence the total multiplicity of actual eigenstates in any fixed I is uniformly finite over s∈J. Indeed the entire normalized collection is relatively compact in H, so can be covered by finitely many balls of radius less than √2/2; any orthonormal eigenvectors of a fixed genuine K_s (whether at the same or distinct eigenvalues in I) have distance √2 and at most one per such ball. This strengthens the previous fixed-s finite-point-spectrum theorem. It does not exclude continuous spectral components on I.

## 2. Locally finite exceptional transverse zero parameters

Let J be a compact interval contained in the previous explicit small positive s interval (0,s_*), where every actual normalized zero eigenvector has Q_s≥c0/2>0. Suppose infinitely many distinct s_j∈J have genuine zero eigenvectors ψ_j. Extract convergent s_j→s_bar∈J and genuine separated-graph convergence ψ_j→ψ with ||ψ||=1, K_(s_bar)ψ=0 by section 1. The exact cross-parameter identity for distinct s_j,s_l gives
```
⟨ H_A^(1/2)ψ_j/s_j, H_A^(1/2)ψ_l/s_l⟩ − ⟨ψ_j,D_0 ψ_l⟩ =0.
```
Both terms pass to the joint subsequence limit: separated graph convergence of H_A implies convergence of H_A^(1/2)ψ by the positive form estimate ||H_A^(1/2)(ψ_j−ψ)||²≤||ψ_j−ψ|| ||H_A(ψ_j−ψ)||; D_0 graph convergence was also established. Hence Q_(s_bar)(ψ)=0, contradicting the true strict form lower bound at this s. Thus the actual exceptional zero-eigenparameter set is **finite in every compact subinterval of (0,s_*)**. Equivalently it is locally finite there, stronger than countability. The same using |S| gives the two open nonzero transverse intervals of the original source. We have not located the possibly existing isolated parameters, but no arbitrary accumulation can occur inside these intervals.

For arbitrary compact positive parameter ranges the persistence and cross comparison imply that any accumulation point of distinct actual zero-eigenparameters must admit a true nonzero Q_s-neutral zero eigenvector. This uses no definiteness assumption and provides a concrete necessary condition beyond the small interval. It does not prove such neutral eigenspaces absent at all larger transverse s.

## 3. Joint true Fock-cutoff/spectral-window limit uniformly away from the finite exceptions

Let J_good be any compact subset of the above small-s interval avoiding its finite exceptional parameters, so every actual K_s for s∈J_good has zero spectral projection at λ=0. Write K_(s,M) for the actual original finite-mode Fock approximants on the full Fock space (same spectator convention as the previous proof; only original Hint tail removed). For any sequence s_j→s_bar and M_j→∞, K_(s_j,M_j)→K_(s_bar) in strong resolvent sense. Indeed for each vector of the common original finite-volume/finite-occupation core, exact coefficients depend continuously on s and the original omitted pair-creation tail norm tends to zero uniformly for s in a compact interval. All operators are their actual self-adjoint closures, and this common core is a graph core of the limit. The standard common-core resolvent test (the resolvent bound and dense limit graph range) proves the assertion even though arbitrary vectors in different full domains need not agree. The same gives K_(s_j)→K_(s_bar).

This implies uniformly vanishing near-zero spectral mass for each fixed true Hilbert vector f on J_good:
```
lim_(δ↓0) limsup_(M→∞) sup_(s∈J_good)
 ||1_[-δ,δ](K_(s,M)) f||² = 0.
```
Otherwise choose δ_j↓0, M_j→∞ and s_j→s_bar∈J_good with a positive lower bound. For any δ0>0 a continuous nonnegative cutoff equal to one on [−δ0,δ0] and supported in [−2δ0,2δ0] dominates these projections for large j. Joint strong resolvent convergence bounds the limiting expectation by the true K_(s_bar) spectral mass in [−2δ0,2δ0], which tends to zero (no atom). This contradiction gives the statement. The same uniform bound holds with K_s alone. It is an actual spectral-mass estimate, with no assumed ordinary density at E=0.

For the original flux-normalized clock-test profiles take b(y)=conj(h(y))k(y), smooth compact on y≥0. The exact physical finite spectral-window multiplier is
```
F_ε(λ)=∫_0∞ b(y) r_ε(λ+y)dy,
F(λ)=1_(λ<0)b(−λ)+(b(0)/2)1_(λ=0)
```
for the prior even normalized approximate identities r_ε. The first has bound ||b||∞ and approaches F uniformly outside any neighborhood of 0: continuity and uniform boundedness of the zero extension away from its sole endpoint jump, plus kernel concentration, give the uniform estimate including large λ. For two fixed original test vectors f,g the difference between F_ε and F inserted in any K_(s,M) is therefore bounded by the uniform regular-region error times ||f||||g|| plus 2||b||∞ times the product of their near-zero spectral projection norms. Since that mass uniformly vanishes on J_good, and since F has just the single discontinuity at zero absent from every limiting true spectral measure there, we obtain for **any** simultaneous ε_j↓0, M_j→∞,
```
sup_(s∈J_good)
 |⟨f,F_(ε_j)(K_(s,M_j))g⟩−⟨f,F(K_s)g⟩| →0.
```
For the convergence of F(K_(s,M)) to F(K_s) itself uniformly use the same compact subsequence in s and joint strong resolvent test: continuous approximation away from zero applies to both operator families at the non-atomic limit s_bar. This avoids an unsupported exchange of cutoff and its threshold discontinuity.

## 4. Actual physical transverse integration

For arbitrary square-integrable true S-sections with compact support in 0<|S|<s_*, approximate by finite tensor-simple sections, and optionally discard arbitrarily small neighborhoods of the finitely many exceptional parameters in that compact support. Their contribution to the physical pairings is bounded by ||b||∞ times their actual L² S norms using Cauchy–Schwarz, independently of both regulators. On the remaining compact subsets the preceding uniform comparison applies. Thus the genuine all-mode flux-normalized group-averaged pairing (with same transverse 1/2 and lapse factor as before) is the limit along any simultaneous sequence of Fock-cutoff removal and energy-window narrowing; no order or diagonal rate restriction is needed in this physical parameter range. This extends the two sequential orders previously demonstrated there. It is consistent with the absence of a surviving degenerate-clock eigenspace for L² transverse sections in this interval.

We do not claim uniform convergence for arbitrary moving S-probes concentrated at an actual exceptional parameter, where threshold spectral projection mass may be delicate, nor solve the raw ordinary unweighted D-probe singular density problem. Above s_* possible completely neutral zero kernels remain a separate actual spectral issue. The full Gibbs/Fock physical Hilbert structure is still the original scheme A, with no implications for unresolved scheme B. Lean checks exact transverse coefficient and pencil difference, and finite cutoff algebra; the uniform eigenstate compactness, cross-form limit and genuine joint spectral convergence are analytical proofs.
