[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original massive hybrid tensor: true finite-time energy transfer operator exists on Jost states despite divergent instantaneous-energy fluctuations

Use the same actual smooth massive effective hybrid tensor equation and all-order propagated local adiabatic reference as the preceding canonical-energy fluctuation result. There the genuine Jost state had finite mean but infinite variance of the actual instantaneous canonical energy, with exact √Λ growth. Here hold a single genuine propagated reference representation fixed and distinguish the energy itself from its actual energy change between two finite conformal times. The change has a well-defined self-adjoint graph closure, and the Jost states are in its finite-variance domain. Ordinary time averaging with nonzero total weight still retains the leading energy fluctuation, whereas a zero-mean energy-transfer measurement is well-defined. This is a statement about the original canonical tensor mode Hamiltonian and its time dependence, not an identification of a microscopic gravitational stress or its stochastic backreaction.

## 1. Actual time-dependent canonical Hamiltonian in one fixed reference Fock space

Let u_k(η) be the exact normalized propagated all-order adiabatic solution, and fix its annihilator c_k (independent of η) in the true local reference Fock representation. On the actual compact regular time interval I, express the canonical observable
```
μ_k=u_k c_k+conj(u_k)c_k†,   p_k=u'_k c_k+conj(u'_k)c_k†,
H_k(η)=[p_k²+(k²+s_t(η)) μ_k²]/2 .
```
Subtract its expectation in this same fixed reference vacuum. The exact resulting canonical Hamiltonian mode is
```
:H_k(η):_ad=A_k(η) N_k+B_k(η)c_k²+conj(B_k(η))c_k†²,
A_k=|u'_k|²+(k²+s_t)|u_k|²,
B_k=[u'_k²+(k²+s_t)u_k²]/2 .
```
These are exact true Cauchy coefficients of the propagated source state. Use the earlier all-order symbol data for u_k, with phase θ_k and W_k:
```
u_k=(2W_k)^−1/2 exp(−iθ_k)+O(k^-∞),
u'_k=[−iW_k−W'_k/(2W_k)] u_k + O(k^-∞),
W_k²=k²+s_t−W''_k/(2W_k)+3(W'_k/W_k)²/4 .
```
The last equality holds to all inverse orders on the actual finite interval; the true solution errors are smoothing. Then W_k=k+s_t/(2k)+O(k^-3), W'_k,W''_k=O(k^-1). Direct substitution gives, uniformly on I,
```
A_k= [W_k²+(k²+s_t)+(W'_k/(2W_k))²]/(2W_k)+O(k^-∞)
    = k+s_t/(2k)+O(k^-3),
B_k= [iW'_k+W''_k/(2W_k)−(W'_k/W_k)²/2]
           exp(−2iθ_k)/(4W_k)+O(k^-∞)
    = O(k^-2).
```
In particular the leading number coefficient k is exactly independent of η in its asymptotic order, while the pair coefficient is square summable in the original compact 3d mode counting, including both true TT polarizations. The finite set of low modes has smooth coefficient functions by their actual canonical evolution (they need not be positive instantaneous oscillators).

The true mode differentiation, without any WKB approximation, also gives
```
A'_k=s_t' |u_k|²,       B'_k=(s_t'/2) u_k² .
```
For instance differentiate u'^2+(k²+s_t)u²; the two terms containing u'' cancel using the genuine mode equation. Consequently the difference in A between any two fixed finite times is O(k^-1) and in B is O(k^-2), uniformly on the interval. Notice the instantaneous derivative B'_k is only O(k^-1): the spatially summed sharp-time field-square pair coefficient is not square summable on the reference vacuum. The energy-change operator below must not be justified as an ordinary graph-valued time integral of this instantaneous unbounded field-square at every time. The genuine cutoff-integral cancellation supplies the appropriate definition.

## 2. Positive local graph closure of a finite-time energy-change observable

On the original full reference tensor Fock space let N=Σ N_k be the ordinary total occupation and let
```
ΔA_k=A_k(η₂)−A_k(η₁),    ΔB_k=B_k(η₂)−B_k(η₁).
```
These are the actual source energy transfer coefficients and are not all of one sign. Define on finite occupations
```
T_(21)=Σ_k [ΔA_k N_k + ΔB_k c_k²+conj(ΔB_k)c_k†²].
```
The number coefficient is bounded (indeed decays like k^-1), and the pair coefficient ΔB is in ell² from the k^-2 bound. Standard Fock creation/annihilation estimates here can be seen directly: split into total-number sectors; for r-particle vectors the pair annihilation sum with ell² coefficients has operator norm ≤sqrt(r(r−1))||ΔB||₂, by weighting the contraction of the two indices with the Hilbert-Schmidt diagonal pair tensor. The pair creation sum has norm ≤sqrt((r+1)(r+2))||ΔB||₂ by symmetric insertion of that same two-index tensor. The number term is bounded by sup|ΔA| r. Thus on the exact complete total-number graph,
```
||T_(21) ψ|| ≤ C (||(N+1)ψ||).
```
The finite cutoff operators satisfy the same bounds; their omitted coefficient errors have sup tail of ΔA and ell² tail of ΔB tending to zero. Hence they converge in operator norm from D(N) in its graph norm to the displayed operator on that graph.

The operator is symmetric, and on finite total-number vectors a single application changes N by at most two. Repeated applications satisfy bounds C^j∏_(l=1)^j(r+2l+1)||ψ|| for initial total occupation ≤r (infinite mode labels allowed but bounded total number). This gives a positive analytic-vector radius for every such vector. The dense finite-total-number subspace consists of analytic vectors, so T_(21) has a unique self-adjoint closure by the analytic-vector theorem. Equivalently start from the algebraic finite-mode occupation core: for fixed total r any vector can be approximated by finite-mode occupations preserving r, and the graph bound gives the same operator closure on finite-number vectors; those vectors then ensure essential self-adjointness of the original symmetric restriction. Its domain contains D(N) by truncation in total number and the graph estimate. This is a genuine complete finite-time energy-transfer operator for both actual physical TT polarizations and all original nonzero modes. It is a signed difference observable, not a positive operator, and no positivity is spuriously imposed.

At each finite cutoff the normal-ordered original canonical energy difference satisfies identically
```
:H_(Λ)(η₂):_ad − :H_(Λ)(η₁):_ad
    =(1/2)∫_(η₁)^η₂ s_t'(η) Σ_(k≤Λ) :μ_k(η)²:_ad dη .
```
This follows from the exact mode derivatives above. The full infinite-cutoff right side is defined by **this limit of the genuine cutoff-integrated field-square**, not by integrating a sharp-time ell² pair graph where the graph norm is divergent. Its coefficient integral for number equals ΔA, and for the pair term ΔB, so it converges in the same graph norm to T_(21). Thus the actual finite-time canonical energy transfer equals the original integrated time-dependent potential-work observable on a specified self-adjoint realization. The individual instantaneous energy operators need not both act on the interested state. T_(21) is the unique closure of their difference on the original dense finite-occupation common polynomial tests, not an illicit subtraction of two undefined vectors.

## 3. Genuine Jost vacua are in the finite-variance domain of this energy transfer

In the same fixed propagated adiabatic representation the actual incoming Jost vacuum has independent even squeezed occupation, with N̄_{L,k}=|β_(L,ad)|²∼C_- k^-9/2 as proved. The total-number distribution has all finite moments, indeed a positive exponential moment: pick b>0 small such that e^(2b)q_k<1 for all modes, q_k=N̄_k/(1+N̄_k). This is possible because each q_k<1 and q_k→0, hence only finitely many large ones. The exact product generating functions
```
⟨exp(b N)⟩_L = Π_k [1+N̄_k−e^(2b)N̄_k]^−1/2
```
converge after taking logarithms: their high-mode logarithms are O_b(N̄_k), and Σ N̄_k<∞ in the actual compact model. The finite exceptional oscillators have positive finite factors by the choice of b. Thus this true Jost vector is in D(N^p) for every finite p, in particular D(N). This is compatible with its failure to be in the instantaneous canonical energy operator domain, which involves growing frequency weights rather than just total particle count.

By the graph closure in §2 the Jost vector belongs to D(T_(21)), so its spectral variance of this actual energy transfer is **finite**, even though the individual energy at η₁ or η₂ has the √Λ variance divergence proved earlier. Graph convergence of the cutoff differences means
```
T_(21,Λ) Ψ_L → T_(21) Ψ_L
```
in the original reference Fock Hilbert norm, not just convergence of diagonal expectations. Its mean equals the earlier finite state energy-balance difference readout, since normal ordering is in the same fixed reference throughout:
```
⟨T_(21)⟩_L =
 ΔH(η₂)−ΔH(η₁)
 = (1/2) ∫_(η₁)^η₂ s_t'(η)
       Σ_k [⟨μ_k²⟩_L−⟨μ_k²⟩_ad] dη .
```
The mean series also converges absolutely as established previously, so this agrees with the constructive operator definition.

One can quantify the finite energy-transfer variance tail using the same actual Jost annihilator at η₁,η₂, fixed by its genuine exact mode. The Bogoliubov coefficients between these two propagated vacua are constant in η. Express the transfer in the Jost annihilator b_k. Its pair-creation coefficient has magnitude bounded by
```
|ΔA_k| sqrt(N̄_k(1+N̄_k)) + |ΔB_k|(1+2N̄_k)
 = O(k^-13/4)+O(k^-2)=O(k^-2).
```
This is from the exact finite quadratic substitution c=α b+β b† (up to equivalent phase convention). On the Jost vacuum the fluctuation vector is the sum of normalized distinct mode pair states with twice these squared coefficients. Consequently the omitted high variance tail beyond Λ is O(Σ_(k>Λ)k^-4)=O(Λ^-1) in the actual 3d lattice. This is an explicit positive finite-time energy-change fluctuation control for the original massive source, not a formal cancellation of two independently infinite variances. The future Jost state has exactly the same graph and tail control.

## 4. What actual finite-time smearing of the canonical energy does and does not resolve

For any real smooth compact time weight g supported in I, let g₀=∫g(η)dη, and form the genuine finite-cutoff integral of the reference-normal-ordered H(η). Its coefficient limits are exactly
```
A_(g,k)=∫g A_k = g₀ k+O(k^-1),
B_(g,k)=∫g B_k=O(k^-2).
```
(The pair coefficient can in fact have extra integration-by-parts decay for smooth g and all-order symbols, but the stated genuine uniform bound is sufficient.) If g₀=0, these coefficients obey the same total-number graph bounds as T_(21), giving the same essential self-adjointness and finite Jost-vacuum variance. This includes smoothened transfer/difference measurements with zero total weight. The graph convergence follows from the actual integrated coefficients; no assumption of a sharp-time local stress tensor is needed.

If g₀≠0, the leading number part is g₀ times the true free energy H₀=Σ k N_k in the reference Fock plus a total-number graph-bounded remainder. For a fixed sufficiently high tail, this remainder is arbitrarily small relative to H₀ in its graph estimate (the number coefficient divided by k tends to zero and the ell² pair tail tends to zero), so the high-sector time-smeared symmetric expression has the ordinary self-adjoint domain D(H₀) by the relative-bound argument, with the finitely many lower quadratic modes treated separately. Equivalently the high number coefficients have the sign of g₀ and dominate the pair coefficients; exact one-mode diagonalization uses a high-tail squeeze O(k^-3), yielding the same domain obstruction for the Jost vector in its original spectral distribution. We do not need a globally semibounded low-mode signed Hamiltonian.

One sees the Jost fluctuation directly in the genuine cutoff computation. In the fixed Jost annihilator, the creation coefficient from the number term is A_(g,k) times a unit-phase multiple of αβ, whereas the contributions from B_(g,k) are O(k^-2) (as |α|²+|β|² bounded). The leading magnitude is thus
```
|g₀| k sqrt(N̄_k(1+N̄_k)) ~ |g₀| sqrt(C_-) k^-5/4.
```
It dominates the O(k^-2) mixed correction. Distinct mode pair outputs are orthogonal in the actual Jost vacuum. With the original physical counting D_T=d_T l₀³/(2π²), this yields the exact sharp variance of the **finite-cutoff time-integrated canonical energy**:
```
Var(H_(g,Λ))_L ~ 4 |g₀|² C_- D_T √Λ .
```
The mean remains finite by the true canonical mean estimates from earlier. Thus ordinary finite time smoothing with nonzero total weight does not remove this frequency-weighted fluctuation; the leading diagonal energy part has the same coefficient integrated over time. By contrast zero-total-weight measurements of *change* cancel that part exactly, not by oscillatory averaging of the high particle population. This is a precise physical distinction already at the actual linear effective tensor observables. It does not assert a general statement about arbitrary spatial smearing or other possible local gauge-invariant gravitational observables.

## Scope

The true finite-time canonical tensor energy-transfer differences and zero-mean time measurements have a genuinely self-adjoint all-mode graph realization with convergent finite-cutoff action and finite Jost fluctuation, despite the corresponding ordinary nonzero-mean energy smearing retaining the earlier ultraviolet Jost divergence. The exact potential-work identity holds in this integrated graph sense, and the true state mean follows the original canonical balance. These are constructive positive physical-state/operator statements for the original massive effective wave, not a claim that its full stress tensor is Hadamard-renormalizable in a Jost state, or a complete stochastic/microscopic backreaction calculation. Lean checks the finite source coefficient identities, number-sector change/weight arithmetic and energy transfer cancellations; true Fock estimates, graph closure, and UV limits are analytic.
