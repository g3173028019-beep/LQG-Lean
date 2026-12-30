[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual uncompressed massive background polynomial graph propagation and genuine compact-spectral dressed source tests

The original longitudinal hybrid source's full normalized renormalized action and its original unbounded densitization were constructed on dense dressed products based on Gaussian-analytic homogeneous background vectors. The true self-adjoint normalized pair coefficient a has actual real essential spectrum, and the larger original commuting block has exact stable/unstable spectral sectors. But its previously used background graph propagation estimate exp(C|t|) did not justify arbitrary smooth compact spectral localization of a on the original homogeneous source graph. Here improve that actual background estimate to polynomial growth on the genuine weighted graph-smooth class, and thereby prove dense compact-spectral tests are legitimate on the same full noncommuting source **minimal closed dressed graph**. This provides a genuine domain interface between spectral-channel analysis and the original full renormalized source, not a new extension selection.

## 1. Actual volume moment propagation at polynomial rates

Use the true self-adjoint background a=F_∞^+/4, positive scalar mass, original positive-volume semilattice, x=n+1. Its actual upper/lower volume coefficients are scalar identity hops t_n=O(x^(2/3)); the onsite scalar harmonic term is self-adjoint and commutes with every scalar multiplier of volume. For any p≥0 define W_p=x^p on the original volume space, with capped bounded W_(p,R)=min(x,R)^p. The exact source commutator on finite-volume×Schwartz core is a sum of nearest shifts with coefficients t_n[W_(p,R)(n+1)−W_(p,R)(n)]. By the mean value theorem and the bounded ratio of neighboring weights they have uniform bound

    ||[a,W_(p,R)]f|| ≤ C_p ||W_(max(p−1/3,0)) f||,

because t_n grows as x^(2/3), while the volume-weight difference grows at most x^(p−1). This holds equally for the clipped edge; no continuum substitution of source coefficients. For fixed R the commutator is bounded and W_(p,R) preserves the full actual D(a) by the finite original core and closedness. The bounded-observable original unitary Duhamel identity then gives, for arbitrary f with the indicated volume moment,

    ||W_(p,R) e^(it a)f|| ≤ ||W_p f||
       + C_p ∫_0^|t| ||W_(max(p−1/3,0)) e^(is a)f|| ds.

Prove from core and extend using bounded cutoff commutator; for the right side use the already established lower moment at each induction step. Starting with p=0 (unitarity) and descending each positive p by 1/3 to zero, then pass R→∞ by monotone convergence. Thus for every p≥0,
```
||x^p e^(it a)f|| ≤ C_p (1+|t|)^ceil(3p) ||x^p f|| .
```
This is a real polynomial physical-volume moment bound for the actual noncompact background, despite its unbounded coefficient and onsite matter oscillator. It is stronger for this purpose than the prior exponential bound on a single high graph norm. No sign of the spectrum of a is assumed.

## 2. Actual onsite harmonic row bootstraps the entire scalar graph

Set L_n=1+3πφ²+m² V_n² φ², the true onsite harmonic graph operator used earlier. The original pair coefficient a has exact row form

    (a f)_n=t_n f_(n+1)+t_(n−1) f_(n−1)+e_n f_n−c_n L_n f_n,

where t_n,e_n=O(x^(2/3)) and c_n>0 comparable to x^-4/3 (original B^(4/3) coefficient), including finite nonzero small-volume factors. Testing the source core at one volume and using self-adjointness of the actual onsite block gives this row on D(a), in particular f_n∈D(L_n). For each fixed integer k, adjacent scalar graph norms of L_n^k and L_(n±1)^k are uniformly comparable by the explicit oscillator dilation/ladder analysis previously proved (V_(n±1)/V_n bounded on the positive semilattice, including fixed finite lower labels). Thus no scalar derivatives are imposed by hand.

If f has enough powers of a in its true domain, the row implies local L_n^k regularity by induction: solve for L_n f_n, using a f and adjacent actual slice data; multiplication by L_n^(k−1) is then justified by the previous local induction for f and a f. The same argument gives a quantitative weighted estimate. For p≥0, integer k≥1, whenever the right side is finite,
```
||x^p L^k f||
 ≤ C_(p,k) [ ||x^(p+4/3) L^(k−1) a f||
                    + ||x^(p+2) L^(k−1) f|| ] .
```
Indeed divide by c_n, whose inverse grows x^(4/3); the scalar/volume hopping coefficients contribute at most another x^(2/3). Adjacent volume weights and actual L_n graphs are comparable as above, so the two shift terms have the displayed sum bounds. This inequality is established on the actual row via local regularity and then direct summed norms; it does not assume that f initially has the target L^k graph. Iterating it yields
```
||x^p L^k f|| ≤ C_(p,k) Σ_(j=0)^k ||x^(p+2k−2j/3) a^j f||.    (*)
```
All weights are positive finite powers; each application involving a contributes 4/3 instead of 2. This uses only the true background operator powers, not the prohibited mixed products of different Fock operators.

Combining (*) with the polynomial volume propagation applied to each a^j f (which commutes exactly with e^(ita) on its domain), we obtain for f in the indicated finite strong graph class
```
||Q_(p,k) e^(ita) f|| ≤ C_(p,k)(1+|t|)^ceil(3p+6k)
               Σ_(j=0)^k ||x^(p+2k−2j/3) a^j f||,
Q_(p,k)=x^p L^k.
```
The original finite-volume×scalar Schwartz space lies in every such class because a's finite shifts and polynomial scalar differential expressions map it into itself. This proves polynomial Q propagation for the stronger but actual graph-smooth test vectors; it is not a universal improvement of the old exponential bound using only one fixed ||Qf||.

## 3. Actual smooth compact spectral localization preserves all source graph orders

Let χ∈C_c∞(R) and f_0 be original finite-volume×Schwartz. By Fourier functional calculus

    χ(a) f_0=(2π)^−1/2 ∫_R χ̂(t)e^(ita) f_0 dt.

The polynomial Q estimate above and rapid decay of χ̂ make this integral converge in every original Q graph norm (closedness of Q identifies the graph integral with the same true Hilbert vector). For any integer ℓ≥0 apply the same argument to ξ^ℓχ(ξ), so all a powers of the localized vector also have every Q graph moment. This gives explicit finite bound in terms of a weighted Fourier L¹ seminorm of χ and original strong graph norms of f_0. In particular we may genuinely use compact spectral localization of a without needing a Gaussian analytic χ or making unproved commutations through a's spectral projectors.

For any open spectral interval J, vectors χ(a)f_0 with χ∈C_c∞(J) span a dense subspace of the true 1_J(a) background Hilbert space, by spectral cutoff approximation and density of f_0. This includes any compactly interior localized stable or unstable spectral channel discussed earlier. It does not assert arbitrary sharp spectral projections preserve all homogeneous graph moments or graph density of the interval's endpoints.

## 4. Exact compact spectral tests belong to the full renormalized minimal graph

Use the original dense dressed domain constructed for the full noncommuting renormalized source, normalized products U_Rψ_R/unnormalized M^-1/2 U_Rψ_R, with E_bg spanned by exp(-η a²)f_0, finite Fock occupations. We show that replacing the background factor by χ(a)f_0 in such products produces an actual vector in the closure of this original graph, not merely a formal action extension.

Choose any η0>0 and g(ξ)=e^(η0 ξ²)χ(ξ)∈C_c∞. Approximate g in Schwartz topology by finite Hermite-function sums g_j=P_j(ξ)e^(-η1 ξ²), a standard Hermite expansion of Schwartz functions. Put χ_j=e^(-η0 ξ²)g_j=P_j(ξ)e^(-(η0+η1)ξ²). Then χ_j(a)f_0 lies exactly in the original E_bg since P_j(a)f_0 is still finite-volume×Schwartz. The convergence χ_j→χ is stronger than ordinary Schwartz after the extra Gaussian: for any finite derivative and polynomial weights and any fixed B, multiplication by e^(B|ξ|) of their differences tends uniformly to zero (use smooth e^(±Bξ) on positive/negative halves or the common smooth upper bound). In particular the weighted Fourier L¹ seminorms needed for the polynomial-Q functional estimates of ξ^ℓ e^(bξ)(χ_j−χ) tend to zero uniformly on any bounded b range.

Review the previous true full renormalized graph proof: high-mode squeeze coefficient bounds and their Taylor remainders on E_bg products depend on Q-graph bounds of precisely f↦a^ℓ exp(b a) f with finitely many fixed powers and bounded b (the bounded squeeze arguments b/w²). All noncommuting coefficient actions are controlled by finitely high Q and the original high-tail U graph bound on finite-number sectors. Our polynomial functional estimates show these homogeneous graph bounds for f_j−f vanish, where f_j=χ_j(a)f_0 and f=χ(a)f_0. The exact same uniform mode sums therefore imply convergence of the full original graph outputs on the differences: finite occupied modes, square-summable created high pairs and absolutely summable scalar corrections, followed by the actual U Q-graph estimate and the L_O and M^(1/2)L_O bounds. In particular with finite-occupation ν,
```
M^-1/2 U (χ_j(a)f_0⊗ν) → M^-1/2 U (χ(a)f_0⊗ν),
C_ren M^-1/2 U (χ_j(a)f_0⊗ν) converges in original H .
```
By the minimal closed graph this proves the displayed limit vector belongs to D(C_min) with the full original source renormalized action specified by the same profile-independent formula. The statement holds also for the normalized minimal graph. It retains the true M^(1/2) factor and every original noncommuting background coefficient; it is not merely a direct-integral assertion about the commuting leading operator.

Thus genuine compact-spectral background localizations of a in the stable, unstable, or regular prepared regions now give dense background classes available in the actual full dressed source domain (finite underlying Fock occupation at this step). This materially enlarges the workable original-domain test dictionary. Exact conditional excited/vacuum Fock sections of the larger augmented commuting operator may have infinite particle tails and need the additional graph argument; they are not yet identified here.

## Scope

The improved actual polynomial graph propagation, compact-spectral domain stability, and true minimal-graph extension have been proved using the original massive volume and scalar rows with no background compression. These results do not imply graph equivalence to the a-graph alone, or show that every compact a-spectral vector lies in the full interacting domain; smooth spectral multipliers of original graph-smooth f_0 give the precise dense class. No full signed-source ESA, complete group-averaging density or equality with the positive master constraint is inferred. Lean checks finite actual row inversion and coefficient arithmetic; the full graph estimates and weighted functional convergence are analytical.
