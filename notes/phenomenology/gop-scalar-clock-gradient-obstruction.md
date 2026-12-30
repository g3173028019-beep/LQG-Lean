[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact original scalar-clock gradient cannot become point-sharp at fixed Planck mesh under semiclassical triad/curvature conditions

CP13 analytic theorem; finite algebra in the companion Lean leaf. This follows from the original quantum vertex sine operator and original inverse-triad regularization, not from an effective or WDW substitute. Source: arXiv:2311.05766 Eq.10,12,23; arXiv:2402.02587 Eq.4,5,13,19–28. For normalization details see gop-scalar-clock-exact-vertex-band.md. The sources explicitly make asymptotic and perturbative approximations; the result limits a particular exact realization of their sharp local clock gradient, not their entire model.

## Setting and theorem

For any vertex with fixed polymer rho>0 and shift step d>0, define
```
R=(x_j+Delta/2)/ell_Pl,
a=1/(4rho²), s_n=mu_n/R,
J_R=-a(2-S-S*)+V_R,
V_R(mu)=R² v_rho(mu),
C_j=r_S-b_j c+b_j J_R.
```
Use (S psi)_n=psi_{n+1}, and b_j=jDelta as displayed in the original C (or b_j=x_j if this is the intended radius prefactor). The exact Thiemann regularization has
V_R(R s)=s^-2+O(R^-2), d/ds V_R(R s)=-2s^-3+O(R^-2)
uniformly on compact positive s intervals. R→∞ is the macroscopic radius limit.

Consider arbitrary normalized joint graph states Psi_R, allowing entanglement between this vertex and the neighboring radial vertices, and allowing spectator systems including matter. Assume at this vertex
(i) relative oriented radial triad s=mu/R concentrates in probability at a fixed s_*>0;
(ii) curvature is semiclassically small in the sense
<2-S-S*>_Psi = ||(S-1)Psi||² → 0.
These are exactly natural quantum versions of a sharp positive E^phi/(ell_Pl R) and small polymer sine squared; they do not assert a sharply known unpolymerized connection operator (that operator does not exist in the polymer representation).

Let
```
D_R=(C_{j+1}-C_j)/Delta
```
be the actual discrete gravitational derivative. Then
```
liminf sigma_Psi(D_R) >= (d/s_*³) liminf b_j/(R Delta) .
```
The bound is nontrivial whenever the displayed coefficient has positive liminf, e.g. fixed Delta=n ell_Pl, n a fixed positive integer, and b_j/(ell_Pl R) tending to a strictly positive constant beta. In that case it is beta d/(n s_*³)>0. The bound is on dimensionless clock gradient itself. It does not need a product-state assumption or zero covariance of neighboring C labels.

More strongly, if b_j/(R Delta) is bounded above and away from zero, D_R cannot concentrate in probability around any real numbers z_R (even radius-dependent ones). This second conclusion does not rely on ruling out rare high-energy variance tails.

## Proof: bounded local shift and original operator commutator

Use a smooth real cutoff 0≤chi≤1, compactly supported entirely within a positive s interval, with chi=1 on an open neighborhood of s_*. Let B_R=chi(s) S acting at vertex j (⊗ identity on all others). It has norm ≤1. For each fixed R, C_j is bounded on the fixed vertex shift sector, and D_R is bounded self-adjoint on the finite graph with frozen radial labels.

Write K=-a(2-S-S*). Since K commutes with S, [K,B_R]=[K,chi] S. The matrix coefficients of R[K,chi] are uniformly bounded by a constant proportional to the maximum of |chi'| d; their support lies in the cutoff transition region and its immediate d/R neighbors. This region is a fixed positive distance from s_* at large R. Concentration of s implies
```
R <[K,B_R]>_Psi -> 0.
```
For example, each finite-range term is a bounded multiplication coefficient times finitely many shifts; Cauchy-Schwarz bounds the expectation by its sup norm times the square root of the probability of that displaced transition region. No domain issue arises for this bounded operator.

The diagonal part satisfies the exact edge relation
```
[V_R, B_R] psi_n = chi(s_n) (V_R(mu_n)-V_R(mu_n+d)) psi_{n+1}.
```
On the cutoff support the mean-value formula and the derivative asymptotics give uniform convergence
```
R chi(s)(V_R(Rs)-V_R(Rs+d)) -> 2 d chi(s) / s³.
```
The multiplication coefficients are uniformly bounded; probability concentration makes them converge on Psi_R in norm to the scalar 2d/s_*³. Meanwhile ||(S-1)Psi_R||→0 by condition (ii). Thus
```
R <[J_R,B_R]>_Psi -> 2 d/s_*³.
```
Also ||R[J_R,B_R]||≤M0 uniformly. This remains true for the regularized inverse exactly, not merely its inverse-square leading value, because chi restricts to a positive macroscopic tail; the potentially large core potential cannot enter its commutator support.

Different vertex C labels act on distinct vertex factors, so [C_{j+1},B_R]=0 regardless of entanglement. Constants and the affine factor yield
```
[D_R,B_R]=-(b_j/Delta)[J_R,B_R].
```
Consequently
```
<[D_R,B_R]> = -(b_j/(R Delta))(2d/s_*³+o(1)),
||[D_R,B_R]|| ≤ M0 b_j/(R Delta).
```
For any complex bounded B and self-adjoint D, writing d_0=<D> gives
|<[D,B]>| = |<(D-d_0)Psi,B Psi>-<B* Psi,(D-d_0)Psi>|
          ≤ 2||B|| sigma(D).
This proves the stated lower bound. The proof uses neither an unbounded K_phi operator nor replacing the quantum metric by its expectation.

## Stronger probability obstruction: bounded commutator controls characteristic functions

Let a subsequence have 0<kappa≤|<[D_R,B_R]>| and ||[D_R,B_R]||≤M<∞ for large R, which follows from the finite nonzero mesh ratio. Suppose for contradiction that D_R-z_R converges to zero in probability in the actual spectral measures. Spectral calculus gives for U_R(t)=exp(i t(D_R-z_R))
```
eta_R(T) := sup_{|t|≤T} ||(U_R(t)-1)Psi_R||
 ≤ T eps + 2 sqrt(Prob(|D_R-z_R|>eps)).
```
Indeed on the interval |D_R-z_R|≤eps the phase difference is at most T eps, and on its complement at most two. Thus for each fixed T, eta_R(T)→0 under the supposed probability concentration.

For every R the operator D_R is bounded, so ordinary Duhamel gives
```
[U_R(T),B_R] = i int_0^T U_R(T-t)[D_R,B_R]U_R(t) dt.
```
On the one hand |<[U_R(T),B_R]>|≤2eta_R(T), because both phases acting on the state differ from the identity by at most eta. On the other hand each integrand's expectation differs from <[D_R,B_R]> by at most 2M eta_R(T), inserting the two unitary factors and using their norm one. Hence
```
T |<[D_R,B_R]>| <= (2+2TM) eta_R(T).
```
Set T=1/M (M>0). Then eta_R(T)≥kappa/(4M), a contradiction. This excludes even convergence in probability, independently of second moments.

There is an explicit coarse lower bound: for all sufficiently large R, every possible center z_R and 0<eps≤kappa/8,
```
Prob(|D_R-z_R|>eps) >= (kappa/(16M))².
```
It follows by applying the preceding phase estimate at T=1/M. This is a genuine spectral-measure statement rather than merely a variance blowup caused by rare extreme outcomes.

## Consequences and scope

1. A normalizable single-vertex quasimode can have sharp relative triad and small curvature (previous exact packet) but cannot at the same time make its absolute C label uncertainty o(ell_Pl) if b_j/(ell_Pl R) stays positive. Apply the same commutator with C_j instead of D_R to see this directly. Exact C_j eigenstates therefore cannot have both triad turning concentration and vanishing polymer curvature in this macroscopic limit.
2. No entanglement of the radial neighbors can remove the fixed-mesh local gradient obstruction under both local geometric semiclassical conditions. This is stronger than independent-site variance addition.
3. The physical negative C' branch used under sqrt(-C') in the source depends on local C'. The result excludes interpreting a pointwise, deterministic, sharply resolved derivative of the original Planck-spacing operator as an exact limit under the stated triad/curvature conditions. It does **not** exclude an accurate expectation, an approximately narrow nonzero-width distribution, or positive support well inside the chosen branch. Nor does it give the spectrum of the multi-site gravitational Hamiltonian.
4. The coefficient scales as d/n. Mesoscopic graph averaging with increasing n=Delta/ell_Pl, or a separate rho→0 limit with d proportional to rho, can make this particular lower bound vanish. Likewise using an m-fold endpoint derivative denominator mDelta reduces this local commutator by 1/m. These are possible routes to a controlled coarse-grained clock limit, not proofs that the interaction or true evolution then converges.
5. A source convention b_j replacing x_j can affect beta near the inner endpoint. The claim deliberately assumes nonzero beta, which is satisfied in a macroscopic shell away from that endpoint, and explicitly uses the displayed C_j.
