[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exactly when two regions of the finite neutral qubit horizon are separable

**Physical ensemble and result.** Take the maximally mixed ordinary SU(2) Gauss-singlet state of an even number N of spin-½ horizon punctures, the explicit static qubit ensemble of [Livine and Terno, gr-qc/0508085](https://arxiv.org/abs/gr-qc/0508085). Give regions A and B their ordinary extended magnetic Hilbert spaces with a common frame; trace out exactly p punctures, and suppose neither retained region is empty. If n_A,n_B are their sizes, then
```
  ρ_AB is separable across A|B    ⇔    p ≥ n_A+n_B   ⇔   2p ≥ N.
  For p<n_A+n_B its partial transpose has a strictly negative eigenvalue.
```
This is an exact **bipartite** finite-size threshold, not an application of the false general converse “PPT implies separable”. On the large-bath side we explicitly construct a convex decomposition into rotated product states. Below threshold a locally measurable total-spin block has an explicit negative-transpose witness. When A,B,C all occupy nonzero fixed fractions, negativity nevertheless disappears exponentially fast: the NPT blocks below threshold then have an exponentially rare, **extensive** combined local spin. This does not contradict the finite nonzero mutual information of the [two separated regions](horizon-separated-readout.md), nor the logarithmic entanglement when nothing is traced. No claim of originality priority, of a Page evaporation time, of full separability of the individual qubits, or of this rule for arbitrary environment colours or finite-level quantum-group tensor products.

## The exact two-spin state inherited from the Gauss constraint

Write h,k for the local doubled spin labels (take h≥k by relabeling), j_A=h/2, j_B=k/2, L=(h+k)/2, Δ=(h−k)/2, m=p/2. A p-qubit complement has multiplicity
```
 ν_p(J)=binom(p,m−J)−binom(p,m−J−1)
       =(2J+1)p!/[(m−J)!(m+J+1)!].
```
Only the correct parity grid with 0≤J≤m is included; binomials with lower argument −1 are zero. This is the ordinary magnetic weight difference for total spin J. In (h,k), there is one copy of each magnetic V_J in j_A⊗j_B, Δ≤J≤L. Tracing the environment in each matched normalized singlet gives the actual conditional magnetic state Σ_J [ν_p(J)/Z] Π_J/(2J+1), with Z=Σ_Jν_p(J). Its local multiplicity factors are maximally mixed product states. A block is occupied iff Δ≤m on the compatible parity. The full state is a direct sum in locally distinguishable h,k flags. Thus a separable decomposition block by block suffices, and one NPT block of positive probability makes the full state NPT.

## Smaller bath: a sharp physical NPT witness

For Δ≤m<L, the complete conditional range is J=Δ,…,m. Telescoping the true binomials gives Z=binom(p,m−Δ). Summing the Casimir with the same multiplicities gives exactly
```
 E[J(J+1) | h,k] = Δ²+m.
```
Indeed summation by parts leaves Δ(Δ+1) at the bottom plus Z⁻¹Σ_{J>Δ} 2J binom(p,m−J). Each summand with q=m−J is (q+1)binom(p,q+1)−q binom(p,q), leaving m−Δ. This also covers odd p and half-integer J.

After transposition on B and fixed spin-flip conjugation there, each linear J_B goes to −J_B; its Casimir is unchanged. The paired mean on the transformed state is that of (J_A−J_B)². This operator on the actual two-spin space equals twice the sum of local Casimirs minus (J_A+J_B)², with minimum Δ²+L. The transformed state has mean below its minimum by **L−m**, hence is not positive. This uses the spin-correlation witness mechanism familiar from [Schliemann, quant-ph/0503123v2](https://arxiv.org/abs/quant-ph/0503123), here with its exact value from the horizon density matrix. The shifted positive witness has norm at most L(L+1), so the conditional negative trace mass is at least (L−m)/[L(L+1)]. A generic pure-state entanglement conjecture is unnecessary.

## Larger bath: an explicit positive mixture, not only absence of this witness

Suppose m≥L. Twirl each product |j_A,j_A⟩⊗|j_B,−j_B+d⟩ by the *same* global SU(2) rotation, independently of its locally prepared values, for d=0,…,k. Each twirl is separable and invariant, with sector probabilities p_d(J) given by the squared direct Clebsch–Gordan coefficient. In the [finite 3j formula](https://dlmf.nist.gov/34.2#E4) the highest magnetic weight on A allows only its zeroth summand; using the [ordinary CG normalization](https://dlmf.nist.gov/34.1#E1) gives
```
 p₀(J)=(2J+1)h!k!/[(L−J)!(L+J+1)!],
 p_d(J)/p₀(J)=(k−d)!/(k!d!) · ∏_{s=0}^{d−1}(x−x_s),
 x=J(J+1),    x_s=(Δ+s)(Δ+s+1).
```
For J<Δ+d the product vanishes, exactly the forbidden magnetic rows. At m=L the actual spectrum ν_p(J)/Z is already p₀(J), so a single twirled product suffices, including the equality boundary.

For m=L+l, l a positive integer, divide the desired probability by p₀(J). Apart from a positive constant the quotient is
```
   ∏_{i=1}^l [ (L+i)(L+i+1) − x ]⁻¹ .
```
Every pole lies strictly above every physical node x. On this finite grid the product has a constructive nonnegative expansion in the Newton basis N_d(x)=∏_{s<d}(x−x_s), d≤k. Start with coefficients u₀=1, u_d=0 for d>0. For each new pole b, update sequentially v₀=u₀/(b−x₀), v_d=(u_d+v_(d−1))/(b−x_d). All v_d≥0, and (b−x)N_d=(b−x_d)N_d−N_(d+1) gives exactly the required product on each grid node. Multiplying by p₀ and undoing the positive (k−d)!/(k!d!) factors gives nonnegative weights on the actual twirled product states; normalized spectra make their sum one. Two invariant states here with identical J weights coincide, because j_A⊗j_B is multiplicity-free. This proves actual separability for every occupied block with p≥h+k.

If p≥n_A+n_B all blocks satisfy that condition. Conversely assume n_A≥n_B>0 and p<n_A+n_B. Take k=n_B, h=min(n_A,p+n_B). These local spins exist on their true parity grids (total N is even), |h−k|≤p, yet h+k>p, so the NPT witness is genuinely present no matter how unequal the regions. The same proof additionally covers two arbitrary fixed kept SU(2) puncture words when the discarded p punctures are still all spin half, replacing n_A,n_B by the sums of doubled spin labels of each region. Local product-spin supports are contiguous parity intervals up to those sums, by ordinary SU(2) fusion. Global singlet existence makes the chosen h reachable even if the larger retained word has a positive minimal spin. Each kept region must have at least one nontrivial spin. Do not replace p by summed environmental colour for an arbitrary bath; its multiplicity sequence would have changed.

## Six-puncture readout and the large-system scale of the remaining negativity

As a finite independent illustration, partition six qubits 2+2+2. Only the h=k=2 block is NPT; it occurs with probability 2/5. Both environment J=0,1 multiplicities equal one. In the real Cartesian spin-one basis the block is Π₀/2+(I−swap)/12, with Π₀ the normalized trace vector projector. Its partial transpose is I/12+swap/6−Π₀/4. The trace, symmetric traceless and antisymmetric eigenspaces yield respectively 0 (dimension 1), 1/4 (5), −1/12 (3). The full three-region experiment therefore leaves exactly ‖ρ_AB^(T_B)‖₁=6/5 and logarithmic negativity log(6/5). For 1+1+2 it is instead separable, right on the boundary.

For fixed positive limiting shares r=n_A/N, s=n_B/N and t=p/N<1/2, let I(u)=[(1+u)log(1+u)+(1−u)log(1−u)]/2 on [−1,1], with 0log0=0. Even below the threshold the logarithmic negativity E_N obeys the *exact exponential rate*
```
 −N⁻¹ log E_N → min_{x+y=t, 0≤x≤r,0≤y≤s}
   [ r I(x/r) + s I(y/s) + t I((x−y)/t) ]  >0 .
```
For equal retained shares it is (1−t) I(t/(1−t)). To see why a quantum entanglement quantity has this purely combinatorial exponential rate, sum the probabilities of precisely the NPT flags. Each is ν_(n_A)(h/2) ν_(n_B)(k/2) binom(p,(p−|h−k|)/2) / D, D=binom(N,N/2)/(N/2+1). Their conditional negative masses are bounded below by 1/[L(L+1)] (positive integer gap L−m≥1) and above by N, since a magnetic local dimension is at most N+1. Flags remain locally orthogonal after transposition. Thus the total negative mass and the NPT flag probability differ only by polynomial factors. Uniform binomial entropy estimates with polynomial errors give the displayed variational exponent, initially minimizing over x+y≥t and |x−y|≤t. Scaling towards the origin strictly decreases the positive objective until x+y=t. The unique minimum is interior relative to the line: the slopes from rI and sI diverge at their outer spin capacities and the bath slope at a zero endpoint points inward. Because r+s>t, allowable parities approximate it with strict x+y>t and error o(1) (in fact O(1/N) for fixed finite shares). This justifies the lower bound and excludes a spurious unattained-grid rate. Strict positivity makes E_N=log(1+2·negative mass) have the same rate. At or beyond half traced **at finite N** E_N=0 identically, not a nonzero Gaussian remainder.

**Verification.** Stock 4.37.1 `RotatingHorizonFiniteBathThreshold` 20014addd006 constructs and sums the full binomial Casimir row for all p,q, proves the physical witness gap and allowed parity block, constructs inductively the entire nonnegative Newton mixture on every finite rational Casimir grid, and checks the six-puncture trace-norm constants. The SU(2) singlet/CG and partial-time-reversal identifications, separability conclusion, and entropy variational limit are proved in the mathematical argument here, not presented as a full kernel-checked multipartite Hilbert-space theorem.
