[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full signed hybrid inflaton: actual dressed high-mode response, first noncommuting ultraviolet correction and strong graph tail expansion

Continue the true uncompressed massive longitudinal hybrid source arXiv:1307.5222v2 Eqs. (51)–(52), including its original symmetric operator ordering, actual homogeneous quantum coefficients, all real modes, fixed high subtraction and original unbounded volume congruence. The compact spectral finite-input bare tests, after actual controlled all-mode dressing, are now proved a graph core of the full signed minimal closed graph. The preceding bare-row result gave explicit original weak equations at a fixed observed row. Here establish a strong Hilbert-norm, all-high-mode response expansion on the same genuine full source graph without a bare-occupation truncation: the leading high-mode leakage and the first correction on the observed low-mode block are determined by actual noncommuting homogeneous/source commutators. This is not a claim that a low-mode compression itself equals the full signed source or that its zero spectral density is established.

## 1. Actual original source, split at a genuine high frequency and its tail vacuum generator

Use the original normalized full minimal closed operator D=S_norm, true unnormalized S and M with source form S M^-1/2 Uψ=M^(1/2)D Uψ on the actual source core. Take a fixed compact spectral finite-input ψ as in hybrid-inflaton-original-bare-row-uv-resummation.md (finite sums of χ(a)f⊗ν, χ smooth compact, f original finite-volume×Schwartz and ν finite actual mode occupation). Choose K>W above all its bare input frequencies. Split the actual original high dressing into the true finite low part U_≤K=exp(i a⊗K_≤K) and tail part U_>K=exp(i a⊗T_K), where

```
T_K=Σ_(w_m>K) [a_m²−(a_m†)²]/(2i w_m²),
U=U_≤K U_>K=U_>K U_≤K.
```

This is the same genuine spectral decomposition of the original controlled squeeze, not a separate adjustable dressing. Both generators are actual self-adjoint Fock quadratic operators obtained by the earlier square-summable analytic-vector construction. Write Ω_K for the high tail vacuum. In this actual bare representation ψ=ψ_≤K⊗Ω_K. The high vacuum expectation and norm are exactly

```
⟨Ω_K,T_KΩ_K⟩=0,
v_K=||T_KΩ_K||²=1/2 Σ_(w_m>K) w_m^−4,
T_KΩ_K=Σ_(w_m>K) [i/(√2 w_m²)] |2_m⟩.
```

The real T³ mode count gives v_K=(4π²K)^−1+O(K^-2), by the earlier precise integer lattice ball counting and partial summation. All finite higher moments satisfy ||T_K^jΩ_K||≤C_j v_K^(j/2) with constants independent of K, because the actual quadratic generator is bounded by C||(w^-2)_(w>K)||₂(N+1) between consecutive finite-number sectors and each application changes occupancy by at most two. The same estimates on any fixed finite-number sector hold with its corresponding fixed constant. In particular the vacuum spectral integrals of |t|^j under this true T_K distribution are controlled at precisely the needed small tail scale. These are actual high modes, not free modes omitted from the full source.

Let D_K be the original normalized signed active expression on all modes w≤K, including C₀, every actual original coefficient (d,C,G_op) and its correct finite subtraction, with free spectators above K temporarily reserved for the explicit tail. No signed self-adjoint choice for D_K is required. In the bare dressed representation on the low factor write

```
L_K=U_≤K* D_K U_≤K,
G_K=U_≤K* G_op U_≤K.
```

They are defined by their true source actions on the chosen graph tests. They retain every quantum background noncommutation and all retained modes; conjugation does not commute G_op through a. Write P_K for projection onto the actual bare high vacuum Ω_K after the full dressing has been undone, and D̃=U* D U on the actual corresponding source test class. In this notation all actions in the formulas below are genuine original signed operators on the indicated tests, not expectation values in a frozen scalar field.

## 2. Required commutator and Taylor domains are controlled by exact existing source graphs

For the proof of the expansion we need a few a powers on all outputs, not a formal unbounded commutator. For each fixed compact-spectral finite-input ψ and each fixed integer j, the vectors a^j L_K e^(it a)ψ, a^j G_K e^(it a)ψ (understood on low factor with its original source graph) exist and have norms bounded by a K-independent polynomial in |t|. Here a commutes the U_≤K and a derivatives of e^(itξ)χ(ξ) have polynomial t seminorm bounds on compact ξ. To justify extra powers on the output, repeat exactly the earlier full source graph construction in sufficiently high homogeneous Q orders: any finite product a^j times any original coefficient L is a finite sum of true volume shifts and polynomial scalar differential operators, hence dominated by sufficiently high original Q from the actual local scalar oscillator ladder estimates. These stronger Q output norms of D_K U_≤K ψ are controlled as follows. The transformed commuting leading and subleading Fock polynomials have uniformly summable scalar/pair coefficients when applied to compact spectral finite-input vectors, before the noncommuting coefficient acts; the coefficients retain compact spectral support with all weighted Fourier seminorm estimates. The resulting high/low Fock vectors have bounded total-number sectors for each source polynomial; their weighted homogeneous graph and all finite powers of a are controlled by the exact polynomial graph propagation of a (hybrid-inflaton-compact-spectral-graph-core.md) and the finite-sector polynomial moments of the squeeze generator. Thus U_≤K preserves these needed higher graph estimates uniformly, without strengthening the chosen original W to accommodate an exponential growth bound. Apply the original finite-shift unbounded coefficient only after those true high Q estimates, and use that a^j commutes U_≤K*. This is the earlier ordered source proof with finitely more fixed graph norms, valid also for inputs a^kψ and for e^(it a)ψ with its polynomial seminorms.

It follows that the source/operator-vector derivatives of

```
F_K(t)=e^(−it a) L_K e^(it a) ψ,
G_K(t)=e^(−it a) G_K e^(it a) ψ
```

are well-defined to any fixed needed order in the original low-factor Hilbert norm. Indeed differentiation of the right input is continuous in the actual compact-spectral graph topology, and differentiation of the left unitary is legitimate on the output a^j-domain just checked. Their derivatives are the actual ordered commutator-vector expressions, with polynomial bounds in |t| uniform in K. In particular

```
F_K(0)=L_K ψ,
F_K'(0)=i[L_K,a]ψ,
F_K''(0)=−[a,[a,L_K]]ψ,
G_K'(0)=i[G_K,a]ψ.
```

Ordinary Taylor's integral remainder therefore gives the operator-vector expansion through second order with error ≤C |t|³(1+|t|)^p, and through first order with error ≤C |t|²(1+|t|)^p; analogous fixed-order bounds hold for G_K(t). These statements use the actual core and original matter-volume operator products rather than indiscriminate global bounded commutator assumptions.

The same graph proof, with a^j on outputs before U_≤K*, also gives the needed strong limits on fixed compact graph tests:

```
L_K ψ→D̃ ψ,  a L_K ψ→a D̃ ψ,
L_K aψ→D̃ aψ,
G_K ψ→G̃ ψ,    G̃=U* G_op U.
```

Here low outputs are embedded in the entire bare Fock space via their original high vacuum. This uses the proven actual full graph convergence on the genuine moving cutoff states (including the extra fixed Q norms as above) and U_≤K*→U* strongly. Because a commutes U_≤K*, the output a powers pass through that strong convergence with the true weighted graph bounds. The statements concern the actual original compact test vectors, not uniform operator-norm convergence on arbitrary high-energy normalized states.

## 3. Actual low-source high-vacuum response is its true spectral Taylor expansion

The contribution of all source terms with w≤K and C₀, in the full bare dressed coordinates, is exactly

```
U_>K* (L_K⊗1) U_>K (ψ⊗Ω_K).
```

This equality first holds on every true finite higher cutoff with its moving squeeze, and extends by the actual graph limit. Apply the spectral theorem of the high T_K to this vector. Its actual spectral integrand is F_K(t)=e^(−it a)L_K e^(it a)ψ. The uniform Taylor and small actual vacuum moments above give

```
U_>K*(L_K⊗1)U_>K (ψ⊗Ω_K)
 = (L_Kψ)⊗Ω_K + i[L_K,a]ψ⊗T_KΩ_K
   −(1/2)[a,[a,L_K]]ψ⊗T_K²Ω_K + r_L,
||r_L||≤C v_K^(3/2)=O(K^-3/2).
```

Indeed the squared norm of the spectral remainder is bounded by the integral of C² |t|^6(1+|t|)^(2p); the actual high vacuum moment estimate bounds its square root by C′v_K^(3/2). Thus the expansion is a genuine Hilbert norm approximation of the full-vector contribution, not just one fixed matrix element. The low vacuum projection of its first-order term is exactly zero and the second-order term has the true positive coefficient v_K. On the orthogonal high complement the leading actual term is i[L_K,a]ψ⊗T_KΩ_K with norm O(K^-1/2); the quadratic term has norm O(K^-1). Both statements keep the precise original L_K on its noncompact quantum homogeneous factor.

## 4. Genuine all remaining high source terms, including the retained mixed homogeneous operator

The full original normalized Eq. (51) terms on each actual high mode are

```
wN + (a/w)(2N+X^+) + a²/w³
 −dN/w − C(2N+X^+)/(4w³) + iπG G_op X^−/w²,
X^±=(a_m†)² ± a_m² .
```

The last term is special: the true high mixed source is exactly 2πG G_op⊗T_K because i X^−/(2 w²)=T_m for this sign convention. After conjugating the low part it is 2πG G_K⊗T_K. Since T_K commutes U_>K in the high factor, its full dressed action on ψ⊗Ω_K has spectral integrand 2πG t G_K(t). The first-order Taylor expansion of G_K(t), now with one extra t factor, gives exactly

```
U_>K* (2πG G_K⊗T_K) U_>K (ψ⊗Ω_K)
 = 2πG G_Kψ⊗T_KΩ_K
   +2iπG [G_K,a]ψ⊗T_K²Ω_K + r_G,
||r_G||≤C v_K^(3/2)=O(K^-3/2).
```

Thus this original imaginary-pair homogeneous term gives a first-order high-vector contribution of the same genuine K^-1/2 size as the low-source conjugation. The mean contribution at order K^-1 is the noncommuting i[G_K,a] term. In particular the latter must not be set to zero by pretending all background operators are scalar spectral functions of a.

All the other high source terms have genuine remaining total-vector norm O(K^-3/2) on each fixed compact bare input after the complete high dressing. Here are the direct estimates, retaining actual original operator ordering. Put r=a/w². The commuting first line wN+(a/w)(2N+X^+)+a²/w³ is exactly transformed by the real squeeze. Its vacuum scalar term is

```
w sinh²r + (2a/w)sinh²r − (a/w)sinh(2r) + a²/w³ = O_J(w^-5),
```

since the order w^-3 cancellation is exact. Its pair coefficient is (a/w)cosh2r−(w/2+a/w)sinh2r=O_J(w^-3), since its order w^-1 piece cancels identically (the extra 2a N/w contributes the leading surviving w^-3 term). These bounds hold in all fixed derivative seminorms on the compact input spectral support J. The true −d N/w and −C(2N+X^+)/(4w³) do not commute a but their transformed **Fock factors** have the same orders on high bare vacuum: for N/w the scalar is w^-1 sinh²r=O_J(w^-5), pair coefficient −sinh2r/(2w)=O_J(w^-3); for (2N+X^+)/w³ use its exact transformation e^-2r(2N+X^+)+(e^-2r−1), giving respectively O_J(w^-5) scalar and O_J(w^-3) pair. Do not reorder the true d,C with these functions. Apply U_>K to the finite-number output vectors from those transformed Fock factors before acting with their actual left noncommuting homogeneous coefficients (after original low conjugation); this is exactly the same ordered method used in the prior dense full source graph proof. The actual polynomial Q bounds established in §2, also for the high U_>K on these bounded total-number outputs, apply uniformly to them. Orthogonality of distinct created high pair states gives the norm sqrt(Σ_(w>K) w^-6)=O(K^-3/2) and the summable homogeneous scalar shift is O(Σ_(w>K) w^-5)=O(K^-2). The additional high unitary is norm preserving after the unbounded coefficient application, controlled in sufficient underlying graph norms before it. Thus the stated total norm error O(K^-3/2) is legitimate for the actual full noncommuting source, as is its projection to the low vacuum complement or low vacuum block. Neither d nor C was treated as commuting a, and no unobserved actual high source mode was dropped.

All steps can first be proved for a finite higher cutoff R>K with the genuine fixed counterterm and followed to the actual R→∞ graph limit by the original full proof and the uniform high-sector moments. This justifies the infinite-row expansions as equalities of actions of the given actual full source.

## 5. Actual normalized signed source vacuum block and genuine high-mode leakage law

Combine the previous two expansions and high-mode remainder. On each fixed compact-spectral finite-input ψ with K beyond its support, the exact full source dressed action has the strong asymptotic expansion

```
D̃ ψ = (L_Kψ)⊗Ω_K
     + [i[L_K,a]+2πG G_K]ψ⊗T_KΩ_K
     + [−(1/2)[a,[a,L_K]]+2iπG[G_K,a]]ψ⊗T_K²Ω_K
     + R_K,     ||R_K||≤C_ψ K^-3/2.
```

Therefore the genuinely observed low/high-vacuum block has the first quantitative quantum correction

```
P_K D̃ ψ = (L_Kψ)⊗Ω_K
   + v_K [−(1/2)[a,[a,L_K]]+2iπG[G_K,a]]ψ⊗Ω_K
   + O(K^-3/2).
```

This equality is on the actual source graph, not a second-order weak informal field insertion. The high noncommuting mixed source produces its genuine commutator correction, together with the double commutator of every retained source term with a. In particular replacing the full observed low block simply by L_K misses in general an O(K^-1) homogeneous operator correction even after the actual leading scalar divergence has been subtracted.

The complementary high response has the strong first-order law

```
(1−P_K)D̃ψ = [i[L_K,a]+2πG G_K]ψ⊗T_KΩ_K + O(K^-1).
```

Using the actual strong coefficient limits established in §2 and the exact v_K asymptotic, multiplication by √K gives the exact limiting high-sector output norm

```
lim_(K→∞) √K ||(1−P_K)D̃ ψ||
 = 1/(2π) || [i[D̃,a]+2πG G̃] ψ || .
```

This is a quantitative precise residual control for the actual full renormalized signed source's graph approximation. The high modes are genuine high oscillator excitations of the uncompressed original model in its prescribed dressed coordinate, not artificial free spectators. The proof uses bounded total input occupation and compact smooth background spectral data at each fixed ψ, so it is not an operator-norm bound uniform over all physical states or arbitrary high-mode escaping Weyl packets. It describes exactly how the original coupled source transfers an originally finite bare-input state into physical high radial pairs after the prescribed dressing. The leading coefficient is a genuinely noncommuting operator-vector combination, not a universal scalar Bogoliubov excitation law.

## 6. Original undensitized volume-weighted source response

This expansion can also be made with the original *unnormalized* output graph, not just the normalized source representation. Let f=M^-1/2 Uψ be the original physical-constraint test vector and Ẽψ=U* S f=U* M^(1/2) D Uψ its exact original output in the same bare readout coordinates. Define

```
L_K^u=U_≤K* M^(1/2) D_K U_≤K,
G_K^u=U_≤K* M^(1/2) G_op U_≤K.
```

Their compact-input graph and a-power output estimates follow by placing M^(1/2) on the left before choosing sufficiently large original Q as in the original inverse congruence proof. This is allowed because M^(1/2) and every Q' times each source finite-shift coefficient are controlled by still larger original Q. In particular M^(1/2) is not commuted through the normalized source or a. The same spectral Taylor proof of §3–4 with these original weighted coefficients gives the identical two terms with L_K^u,G_K^u replacing L_K,G_K, and the other transformed high terms are still O(K^-3/2) in the actual original output norm by the same higher Q estimates. Explicitly

```
Ẽψ = (L_K^uψ)⊗Ω_K
 + [i[L_K^u,a]+2πG G_K^u]ψ⊗T_KΩ_K
 + [−(1/2)[a,[a,L_K^u]]+2iπG[G_K^u,a]]ψ⊗T_K²Ω_K
 + O(K^-3/2).
```

The original weighted conjugation includes the actual extra commutator [M^(1/2),a]; algebraically for a source factor L, [M^(1/2)L,a]=M^(1/2)[L,a]+[M^(1/2),a]L. That is the precise original volume-weight contribution, not a claim that normalized and unnormalized signed spectral measures coincide.

The demonstrated actual full-source graph core can thus be equipped with explicit controlled high-mode residual and projected signed dynamics in its original volume normalization. For a hypothetical exact original graph zero state of the specified compact finite-input type, all its projected residuals vanish, and the exact leading combination gives a necessary response compatibility identity on that actual source input, rather than replacing the full zero equation. More generally original minimal-domain zero vectors can be treated by graph approximations from this core; no uniform large-K estimate on varying core inputs is inferred without the requisite graph seminorm control.

## Scope

This is a strong controlled response expansion of the full original coupled signed source graph: its actual high-mode leakage and low-mode observed correction are both explicit in quantum homogeneous/source commutators, with true T³ mode counting constants and the original M weighting. The genuine source core remains graph dense, and all original noncommuting source coefficients and high radial modes remain present. It provides a precise way to retain UV effects in future actual signed-state constructions, rather than treating independent high spectators as physical. It does not establish unique signed self-adjointness, full original ordinary zero density or a nonzero exact physical Hilbert zero vector. The finite commutator, ordered weight and ultraviolet power algebra are checked in the companion Lean file; actual higher graph estimates, spectral Taylor small-moment bounds and Hilbert response are analytical.
