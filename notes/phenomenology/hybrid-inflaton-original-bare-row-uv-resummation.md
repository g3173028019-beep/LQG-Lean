[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full coupled signed hybrid source: exact bare-volume/Fock weak rows via actual all-mode UV pair resummation on a graph core

Continue the original longitudinal massive-inflaton uncompressed symmetric renormalized source arXiv:1307.5222v2 Eqs. (51)–(52), including all noncommuting homogeneous source coefficients, moving cutoff controlled squeeze and original unbounded volume congruence. The genuine full signed minimal closed graph S has been established; unique signed self-adjointness and raw physical zero-density are unresolved. Here give explicit exact original bare Fock component equations for a graph-dense class of actual source vectors. On each fixed row the whole unknown high-mode virtual-pair tail and its operator counterterm can be exactly summed into three explicit homogeneous spectral functions, retaining the order of noncommuting multipliers. These are full original signed source equations on a true graph core, not a bare Fock cutoff model, a commuting frozen background nor positive master replacement.

## 1. Compact spectral finite-input tests really are a core of the original full minimal graph

Use the actual a=F_∞^+/4, its genuine self-adjoint closure and the original weighted scalar-volume graph norms Q_(p,k). Let the bare input class be finite sums

```
ψ=Σ_j χ_j(a) f_j⊗ν_j,   χ_j∈C_c∞(R),
f_j original finite-volume×scalar Schwartz, ν_j finite bare mode/occupation vectors.
```

Their exact normalized source state is F=Uψ, with the original full controlled high squeeze U=exp(i a⊗K), K=Σ_(w>W)(a_m²−(a_m†)²)/(2i w_m²), and its original undensitized state is f=M^-1/2 F. Section 4 of the earlier actual compact-spectral graph proof established their membership in the original normalized and unnormalized minimal closed graphs by approximation with the original Gaussian analytic tests, with exactly the same cutoff action limits. We strengthen this to graph density in the very same closed graph. An original Gaussian test exp(−η a²)f_j⊗ν_j can be approximated by χ_T(a)f_j⊗ν_j where χ_T(ξ)=χ(ξ/T)exp(−ηξ²), χ smooth compact equal one near zero, T→∞. The difference tends to zero in all Schwartz seminorms even after multiplying any fixed polynomial and exp(B|ξ|) (or the smooth equivalent exp(B√(1+ξ²))). This gives convergence in all weighted Fourier L¹ seminorms of the finite-order spectral functions required by the original polynomial Q graph propagation proof, uniformly over bounded exponential parameter b. Its original noncommuting full graph proof on Gaussian tests bounded each homogeneous coefficient and the original M^(1/2) left weights by a finite collection of precisely these graph seminorms; the exact source pair and scalar high tail sums are summable in those norms after squeezing and true subtraction. Thus the same graph estimates used for the earlier compact-spectral inclusion now give

```
Uχ_T(a)f_j⊗ν_j → U exp(−η a²)f_j⊗ν_j,
S_norm Uχ_T(a)f_j⊗ν_j → S_norm U exp(−η a²)f_j⊗ν_j,
```

and likewise after original M^-1/2 on inputs and original M^(1/2) on outputs. Linear sums and the definition of the original minimal closed graph prove graph density of the displayed compact-spectral finite-input class. This is an actual graph core, not only Hilbert density or pointwise convergence of formal coefficients.

Fix now any such ψ and any finite occupation bare Fock row r=(r_m)_m in the original real-mode basis. Let F_r be its homogeneous coefficient (projection to the indicated original bare Fock ket). The actual spectral support of all χ_j can be taken in one compact interval J. Each F_r is of the form Σ_j g_(r,j)(a)χ_j(a)f_j with

```
g_(r,j)(ξ)=⟨r,exp(iξK)ν_j⟩.
```

This scalar function is smooth with all derivative bounds on compact sets: its jth derivative is the matrix element with (iK)^jν_j, justified by the previously proved finite occupation analytic vector bound. The same uniform bounds hold at the true cutoffs K_R, with convergence of derivatives on compact intervals by strong resolvent convergence and K_R^jν_j→K^jν_j (iterated finite-particle polynomial graph estimates). In particular all F_r belong to every homogeneous Q graph; their cutoff rows converge in those graph norms by the actual smooth spectral functional bounds and cutoff U graph convergence. The actual noncommuting homogeneous coefficients C₀,a,d,C,G_op and their original M^(1/2) left products legitimately act on them.

## 2. Exact unobserved high-mode pair row, without assuming a c-number background

Choose a finite actual frequency threshold K₀>W larger than every shell appearing in any finite input ν_j or in the measured occupation vector r. This is a threshold for one given true test and one given measured row; no restriction on the actual full source operator above K₀ is made. For each genuine real mode m with w_m>K₀ both ψ and row r have its occupation zero. The conditional spectral unitary U_m(ξ)=exp[ξ(a_m²−(a_m†)²)/(2w_m²)] factorizes exactly with the remaining-mode U_omit since the common a spectral calculus and distinct-mode generators commute. With real t=ξ/w_m² its true squeezed vacuum has coefficients

```
U_m(ξ)Ω=(cosh t)^−1/2 Σ_(k≥0) [sqrt((2k)!)/(2^k k!)] (−tanh t)^k |2k⟩.
```

For justification the transformed annihilator equation is (a_m cosh t+a_m† sinh t) U_mΩ=0, derived directly from the oscillator CCR by the real squeeze unitary. The component recurrence fixes only even occupancies and their displayed ratios. The normalization follows from the binomial generating sum of (2k)!/(4^k(k!)²) times tanh^(2k)t; the continuous positive vacuum overlap fixes the sign. Thus the actual relative high two-particle amplitude is exactly −tanh t/√2 against the undisturbed high vacuum component. At the true cutoff including this mode (and for the full U) this gives the vector identity

```
F_(r+2e_m)=−(1/√2) tanh(a/w_m²) F_r.
```

All compact-spectral χ_j share the high vacuum input and the measured r has no occupation there. The identity is a full homogeneous operator equality in every relevant graph norm, not a conditional expectation with commuting C or G. It applies to every fixed measured row and every m outside its finite K₀, even if infinitely many virtual excitations are present in F. If working in the equivalent radial physical shell basis established earlier, the analogous first neutral shell radial ratio is −√(d_s/2) tanh(a/w²); summing the real-mode identity gives exactly the same total multiplicity d_s, so no angular channels were discarded.

## 3. Exact original bare row of the full signed, noncommuting, all-mode source

The actual normalized bare source row for every finite real mode m is

```
H_m = [w_m+(2a−d)/w_m−C/(2w_m³)] N_m
    + [a/w_m−C/(4w_m³)] X_m^+
    + iπG G_op X_m^−/w_m²
    + a²/w_m³ ·1_(w_m>W),
X_m^+=a_m†²+a_m²,  X_m^−=a_m†²−a_m².
```

The homogeneous operators are precisely those of the original renormalized source graph, placed on the left in the symmetric source ordering. The original H₀ homogeneous normalized constraint C₀ acts on every row. For the finite set w_m≤K₀ there is an exact finite expression: define U_m(r)=√[(r_m+1)(r_m+2)] F_(r+2e_m), L_m(r)=√[r_m(r_m−1)] F_(r−2e_m) with the latter zero when r_m<2. Then its finite row contribution is

```
[w_m+(2a−d)/w_m−C/(2w_m³)] r_m F_r
+ [a/w_m−C/(4w_m³)](U_m(r)+L_m(r))
+ iπG G_op [L_m(r)−U_m(r)]/w_m²
+ (a²/w_m³) 1_(w_m>W) F_r.
```

Every noncommuting homogeneous coefficient still acts on the actual row vector on its right. For an unobserved high m with w_m>K₀, r_m=0 and L_m(r)=0. The exact squeezed-vacuum ratio makes U_m(r)=−tanh(a/w_m²)F_r. Its entire actual high-mode contribution is thus

```
[a²/w_m³ − (a/w_m)tanh(a/w_m²)] F_r
+ C [tanh(a/w_m²)/(4w_m³)] F_r
+ iπG G_op [tanh(a/w_m²)/w_m²] F_r.
```

The first bracket keeps the actual subtraction before summing. Introduce three explicit homogeneous scalar spectral functions for all genuine w>K₀, counting each real mode once:

```
B₀(ξ;K₀)=Σ_(w>K₀)[ξ²/w³−(ξ/w)tanh(ξ/w²)],
B_C(ξ;K₀)=Σ_(w>K₀) tanh(ξ/w²)/(4w³),
B_G(ξ;K₀)=Σ_(w>K₀) tanh(ξ/w²)/w².
```

The exact full actual normalized signed row action is

```
(S_norm F)_r = C₀ F_r + Σ_(w_m≤K₀) [finite contribution above]
              + B₀(a;K₀) F_r
              + C B_C(a;K₀) F_r
              + iπG G_op B_G(a;K₀) F_r .
```

**There is no bare infinite virtual-pair sum or divergent standalone counterterm on this row.** In particular no exchange of C or G_op with a's functions is used in this expression; that would destroy the actual coupled source. It is the exact row of the original noncommuting S_norm on the actual compact-spectral full dressed graph core, not a conditional commuting Hamiltonian. Higher pairs contribute via the genuine F_r and its finite neighboring coefficients and the exact high summed terms as above. The original undensitized output row for f=M^-1/2 F is simply

```
(S f)_r = M^(1/2) (S_norm F)_r,
F_r=M^(1/2) f_r,
```

with both outside M weights respected, not moved through noncommuting terms. The original source acted first before taking the projected component; this establishes the weak original signed equations directly in each source volume and matter fiber with its genuine inverse volume normalization. It avoids treating bare Fock vectors themselves as part of the original renormalized source graph when they are only test/readout vectors for its action.

## 4. Genuine full-UV convergence of this row and quantitative truncation control in actual homogeneous graph norms

On any fixed compact ξ interval J, derivatives of tanh(ξ/w²) satisfy the Taylor estimates uniformly to any given finite order; use its analytic expansion near zero for sufficiently high w and bound the finitely many remaining modes separately. Thus even in derivatives on J,

```
ξ²/w³−(ξ/w)tanh(ξ/w²)=(ξ⁴/3)w^−7+O_J(w^−11),
tanh(ξ/w²)/(4w³)=(ξ/4)w^−5+O_J(w^−9),
tanh(ξ/w²)/w²=ξ w^−4+O_J(w^−8).
```

Higher derivative statements mean the Taylor remainder functions have bounded C^k seminorm of the indicated order. The real original T³ mode count N(L)=L³/(6π²)+O(L²): each representative sine/cos pair counts the two signed nonzero integer wavevectors, w=2π|n|, giving lattice ball counting by unit cubes and a bounded radial shell error. Partial summation consequently yields for any q>3,

```
Σ_(w>K) w^−q = K^(3−q)/[2π²(q−3)] + O(K^(2−q)).
```

Hence each B_j is smooth on compact real intervals by uniform convergence of every differentiated series, and in every fixed finite derivative seminorm on J its actual high cutoff tail obeys the explicit asymptotics

```
B₀(ξ;K)= ξ⁴/(24π²) K^−4 + O_J(K^−5),
B_C(ξ;K)= ξ/(16π²) K^−2 + O_J(K^−3),
B_G(ξ;K)= ξ/(2π²) K^−1 + O_J(K^−2).
```

In particular the original mixed derivative source gives a slow but controlled genuine O(K^-1) residual in this bare row, while the leading quadratic counterterm leaves a K^-4 corrected row tail. The coefficient B_G is multiplied by the true homogeneous G_op on the left. These are not just scalar expectation estimates: multiply the functions by the smooth compact spectral multipliers of F_r. The earlier polynomial-Q functional calculus proves that the resulting row functions converge in every needed Q graph, with bounds of the indicated K powers. The coefficient functions of bare row projection g_(r,j) have uniformly bounded derivatives via the actual K^j finite-input moments, so they do not spoil these seminorm bounds. Then the true C/G homogeneous coefficients, including the actual original external M^(1/2), act continuously in sufficiently high Q graphs. Thus these tail bounds hold for the **actual original output row norms** for each fixed source preparation and row, rather than just the corresponding scalar high frequency series.

At a true finite sharp cutoff L>K₀, the above exact equation has B_j truncated to K₀<w≤L and uses the cutoff F_(L,r) (free high spectators above L have r_m=0 there). Rows of F_L→F in the required Q graph; the truncated functions converge with the just derived seminorm estimates. The finite observed rows and their actual homogeneous multipliers also converge. It follows that the entire displayed row formula is exactly the limit of the actual full signed original renormalized cutoff action on its actual moving input, consistent with the full Hilbert graph proof. Other correct frequency profiles give the same full limit by the prior actual full profile universality, not by assuming their finite row coefficients equal the sharp case.

## 5. Physical weak zero equations with actual source graph closure and precise limitation

The bounded homogeneous-slice projection onto a finite original bare Fock row r defines a legitimate component readout of the signed original residual S f, rather than requiring that the bare row probe be in D(S). The family of these rows is total in the actual original all-Fock Hilbert space. For the graph core above, the displayed three summed functions and finite couplings give exact component equations for this residual on every observed row. Given a convergent original graph sequence of such actual inputs with f_j→f and S f_j→g in the full original Hilbert norm, every corresponding row equation converges in the actual homogeneous Hilbert norm to the projected g_r. Since this is a graph core, this supplies the exact weak row formulation on the whole original minimal closed signed graph (by graph limits, not an unjustified fixed-K₀ formula for an arbitrary infinite bare input). An original full minimal-domain physical Hilbert zero solution is equivalently f in this graph closure with all resulting weak rows g_r=0. The genuine source graph norm is obtained as the full sum over the squared row norms; partial sums are genuine nonnegative residual tests and converge to the entire residual for those actual domain vectors. This gives a constructive original signed-source equation/readout route for preparing or analyzing weak zero solutions.

It is important that the exact high-pair identity in §2 uses the fixed finite-input core. For a general domain vector the bare input can populate arbitrarily high modes, and it would be wrong to assert that all sufficiently high modes are conditionally vacuum for it, or that the high-tail bound is uniform over arbitrary escaping source tests. Accordingly no fixed-data nonzero physical Hilbert zero solution, full continuous zero-shell density or uniqueness of the full signed extension is inferred. The previous positive master remains distinct. The actual advance is explicit exact original full signed row resummation on a graph core and its graph-limit interpretation, with the true quantum background coefficients, source order, UV subtraction and original physical geometry weights retained.

Lean checks the ordered source high-row cancellation, noncommuting coefficient placement, actual original congruence and exact Taylor/3D counting power arithmetic; the original Fock/spectral functional calculus, compact graph-core density, summation estimates and closed source row formulation are analytic.
