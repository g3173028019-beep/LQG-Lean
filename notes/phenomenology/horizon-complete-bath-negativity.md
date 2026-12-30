[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact entanglement after tracing any number of horizon qubits, and the square-root crossover

In the same ordinary SU(2) maximally mixed neutral puncture ensemble as the [finite separability threshold](horizon-finite-bath-threshold.md), the complete trace norm, not just the sign of its violation, is
```
     exp E_N(A:B) = E_{h,k} max{1,(h+k+2)/(p+2)} .
```
Here h,k are the actually measured local double-spin labels, their joint law is the original singlet's, p is the number of traced spin-½ punctures, and E_N is logarithmic negativity in nats. The retained regions may have arbitrary fixed original colour words. In the all-qubit horizon, two **different physically relevant sizes** now follow: exact finite separability requires discarding one half, while typical entanglement disappears after discarding much more than √N, with an explicit nontrivial crossover at p∼√N. The limiting mutual information need not vanish. This is a statement about tracing regions of a fixed static counting state, not an assumed dynamical evaporation law.

## Complete conditional signed magnetic spectrum

Let h≥k, L=(h+k)/2, Δ=(h−k)/2, m=p/2. The parity block must have nonzero probability (Δ≤m). For m<L the entire partial-time-reversed magnetic matrix is diagonal on ordinary total spin J and has eigenvalues, counting each 2J+1 times,
```
 λ_J = 0                                                if Δ≤J<m ;
 λ_J = (−1)^(L−J) (L−m)!(J+m)!/[(L+m+1)!(J−m)!]     if m≤J≤L .
```
The multiplicities and the shift by m are essential: the absolute values are NOT a physical density matrix's probabilities, and the vanished low-J modes need not be present on the untransposed side. For m=L the same formula reduces to the normalized maximal-spin projector; for m>L separability already gives trace norm one, without analytically continuing these factorials. For h=2,k=1,p=1 the eigenvalues are −1/6 (twice) and 1/3 (fourfold); for h=3,k=2,p=3 they are zero (twice), −1/20 (fourfold) and 1/5 (sixfold).

Here is a derivation that binds the formula directly to each magnetic block derived from the original singlet. It does not assume that a general SU(2)-invariant state's PPT norm has this form. Put t=L−m∈{0,…,k}, and write T_d for the [actual product twirls](horizon-finite-bath-threshold.md), with en bloc probabilities p_d(J) there. The partially time-reversed T_d is exactly T_(k−d): ordinary spin flip interchanges m_B and −m_B on the diagonal magnetic product while commuting with the common group twirl. Since the product-twirl basis is triangular, it spans the full invariant block algebra. The true conditional ν_p(J)/Z in the smaller-bath case is exactly the opposed coherent probability p₀ for the two *smaller* doubled spins h−t,k−t, but on the original larger magnetic representations. Dividing it by the actual p₀ for h,k gives
```
   (h−t)!(k−t)!/(h!k!) · ∏_{i=k−t+1}^k (x_i−x),     x=J(J+1),
   x_i=(Δ+i)(Δ+i+1).
```
This formula vanishes on precisely the absent large-J rows. In the Newton basis N_d(x)=∏_(i<d)(x−x_i), the coefficient of the polynomial product (without its constant prefactor) is
```
   (−1)^d binom(t,d) (k−d)!/(k−t)! · (h+1)!/(h+1−t+d)!  (0≤d≤t).
```
Induct from t=0 by (x_(k−t)−x)N_d=(x_(k−t)−x_d)N_d−N_(d+1) and x_i−x_d=(i−d)(h−k+i+d+1). Converting from N_d to p_d/p₀ leaves the true invariant density as Σ α_d T_d with
```
   α_d = (−1)^d [t!/(t−d)!] · (h+1)(h−t)!/(h+1−t+d)! .
```
These coefficients may be negative here; they are not preparation probabilities.

After transposition use Σ α_d T_(k−d). With q=L−J and 0≤q≤t its eigenvalue is Σ_{d=q}^t α_d B_(q,d), where the genuine CG probabilities from the previous note give
```
 B_(q,d)= h!(k−q)! d!(h+k−q−d)! /
          [q!(h+k−q+1)!(h−q)!(k−d)!(d−q)!].
```
For q>t every term vanishes. On dividing by the nonzero d=q term, this is the terminating balanced ₃F₂ at one with upper parameters q−t, q−k, q+1 and lower h+2−t+q, −h−k+2q. This follows immediately from the consecutive term ratio. Apply the [Pfaff–Saalschütz finite identity, DLMF 16.4.3](https://dlmf.nist.gov/16.4#E3), or equivalently its finite rational identity by continuity at the negative lower integer; the lower rising factors do not vanish before termination since h+k−2q≥t−q. The quotient is
```
 (h+k+2−t)_(t−q) (h+1−t)_(t−q) /
 [(h+2−t+q)_(t−q) (h+k+1−t−q)_(t−q)] .
```
Multiplying by α_q B_(q,q) cancels to (−1)^q t!(h+k−t−q)!/[(h+k−t+1)!(t−q)!], exactly as announced. The nontrivial dependence on individual h and k cancels after normalization, not before performing the partial transpose.

For the normalized trace put i=J−m and W_i=(p+i)!/i!. The signed sum of (p+2i+1)W_i over i=0,…,t with alternating terminal sign equals K_t=(p+t+1)W_t because each term is K_i+K_(i−1) (K_(−1)=0). The unsigned sum equals [(p+2t+2)/(p+2)]K_t, by the same factorial recurrence. Thus the normalized block trace is one and its trace norm exactly (L+1)/(m+1). Combine with the true separable large-bath blocks and the orthogonal local multiplicity flags to get the complete formula in the opening. At p=0 it recovers precisely E(h+1) for the complementary mixed singlet; at p≥n_A+n_B it is one.

## Typical loss of entanglement and the measured two-scale distinction

Take the all-qubit word with p=o(N), n_A/N→r∈(0,1) and n_B=N−n_A−p. Write σ=2√[r(1−r)]. The exact one-region marginal used in the [bulk-cut](horizon-bulk-cut.md) and [separated-region](horizon-separated-readout.md) calculations gives h/√N ⇒ √[r(1−r)] R with R the length of three independent standard normals. The original singlet admits a joint measurement of the disjoint A,B,C total spin labels h,k,c; the true triangle rule gives |h−k|≤c. The true all-qubit Casimir bound E[c(c+2)]=3p(N−p)/(N−1) ensures (h−k)/√N→0 in L², stronger than the deterministic |h−k|≤p at the critical scale. The same exact Casimir for A and B gives uniform L² control of (h+k)/√N. Thus (h+k)/√N ⇒ σ R with uniform integrability, directly for these actual measured labels.

* If p/√N→α∈(0,∞), set z=α/σ. Both the probability of heralding a genuinely NPT block and its total physical trace norm now have parameter-free closed laws:
```
  Prob(NPT block) → Prob(R>z) = erfc(z/√2)+√(2/π) z e^(−z²/2),
  exp E_N → E max(1,R/z) = erf(z/√2)+2√(2/π)e^(−z²/2)/z .
```
These are observably different quantities; the first is not the logarithm or the negative spectral mass of the second. For the norm integrate the Maxwell tail r³e^(−r²/2) from z.
* For p=o(√N), exp E_N ∼ 4√(2/π)√[N r(1−r)]/(p+2), and the NPT-flag probability tends to one. The +2 is relevant for any fixed number of traced punctures. This follows by moving the max threshold after rescaling by √N, not mistakenly claiming that a single lost puncture makes the remaining state separable.
* For √N≪p=o(N), both the NPT-flag probability and E_N tend to zero, but the full finite reduced state is still NPT. At positive limiting bath fraction below one half the preceding [exact rare-flag exponent](horizon-finite-bath-threshold.md) applies; only when the finite half-system inequality holds is separability exact.

**Verification.** Stock Lean 4.37.1 `RotatingHorizonBathNegativityLaw` 3ddf0dbbe693 proves positivity of every factorial profile, the full signed and absolute ladders at all admissible degrees, the parameter balance and Newton coefficient step, and checks asymmetric actual readouts. The finite SU(2) product embedding and Pfaff–Saalschütz application are the explicitly displayed analytic/combinatorial identifications; no unsupported claim of a full operator-theory Lean proof. The Maxwell limit uses the independently established original spin marginal.

## Native proof of the whole signed finite recoupling sum (no special-function axiom)

The subsequent stock 4.37.1 leaf `RotatingHorizonSignedRecoupling` 1387c5b9b1f3 gives an independent **all-index** kernel proof of the terminating Pfaff–Saalschütz specialization used above, rather than checking just its parameter balance. For q=L−J, put H=h−q, K=k−q, r=t−q, j=d−q and Q=q. Define S_(r,j) as the actual normalized signed CG summand α_(q+j)B_(q,q+j) divided by the target λ_(L−q). Its exact leading and within-row ratios are
```
 S_(0,0)=1,
 S_(r+1,0)/S_(r,0)=(H+K−r)(H+Q−r+1)/[(H+K+Q−r+1)(H−r)],
 S_(r,j+1)/S_(r,j)=−(r−j)(Q+j+1)(K−j)/[(H+Q+2−r+j)(H+K−j)(j+1)] .
```
The leaf constructs this rational triangle from scratch. Set B=(r+1)(H+K−r) and G_j=−(H+K−j+1)j S_(r+1,j). The actual adjacent-r and adjacent-j recurrences give exactly B(S_(r+1,j)−S_(r,j))=G_(j+1)−G_j. The two endpoint fluxes vanish, including the last term where the old row is already zero. Starting from row zero, the kernel therefore proves Σ_(j=0)^r S_(r,j)=1 for every r≤K≤H and Q≥0. The displayed direct SU(2) factorials supply the source identification; the nontrivial finite recoupling itself is no longer an external ₃F₂ input. Clebsch–Gordan and the thermodynamic limiting argument are still separated from the stock Hilbert-free certificate.
