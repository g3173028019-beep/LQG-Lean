[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two noncomplementary horizon regions: all surviving mutual information is locally readable

Consider the maximally mixed **ordinary SU(2) singlet** in one fixed measured puncture word H=⊗V_(h_i/2) of the real-γ isolated-horizon model. The special all-qubit word is precisely the elementary static model of [Livine–Terno, gr-qc/0508085](https://arxiv.org/abs/gr-qc/0508085); compare their [bipartite invariant-mixture result](https://doi.org/10.1103/PhysRevA.72.022307). Use ordinary extended magnetic Hilbert spaces with a common spatial reference on the two measuring parties. Partition into disjoint A, B and a **discarded macroscopic** environment C. Set v_i=h_i(h_i+2)/3, V=Σv_i, with strictly positive limiting shares V_A/V→r, V_B/V→s, V_C/V→1−r−s. Then
```
 I_quantum(A:B) → (3/2) log[(1−r)(1−s)/(1−r−s)] .
```
This entire finite limit is attainable by a specific local measurement on each side: total spin h/2 and its ordinary SU(2) coherent direction, reporting X=(h+2)n/√V. The true classical mutual information of these readouts has the **same** limit. The three Gaussian components have covariances r(1−r), s(1−s) and −rs. This is an operational result, not simply noticing a similar count in a classical model.

The proof covers every bounded nonzero-spin word with V→∞ and the stated shares. It also covers unbounded colours under the explicit conditions max_i(h_i+1)=o(√V) and in each macroscopic block a bounded nonzero set of colours carries at least a fixed positive fraction of V. For conditions on all-colour random words see the separate [bulk-cut construction](horizon-bulk-cut.md); here correlations are **conditional on the word**, not obtained by discarding the classical colour flags. A quantum-group magnetic Hilbert space at low CS level, independent unknown local frames, or a bath of vanishing fraction are outside this result. No assertion of finite-size separability or of the absence of every entanglement monotone follows from saturation of mutual information.

## True reduced spectrum and entropy, without uncontrolled tail logarithms

Write d_R=∏_(i∈R)(h_i+1), n_R(h) for the usual fusion multiplicity, D=dim Inv H. In H_R=⊕_h C^{n_R(h)}⊗V_(h/2), the actual reduced state on block R has the eigenvalue n_E(h)/[(h+1)D] on every magnetic and multiplicity ket with that h, E the complement. This follows by tracing every normalized invariant pair on its matched magnetic dual; no cross-terms of different couplings are retained by the maximally mixed neutral state. Relative to the unconditional product identity on R put x_h=d_R n_E(h)/[(h+1)D] and p_R^0(h)=(h+1)n_R(h)/d_R. In nats,
```
 log d_R − S(R) = Σ_h p_R^0(h) x_h log x_h .
```
Zero eigenvalues cause no divergence (0 log 0=0).

Use the exact character formula n_E(h)=∫dg χ_h(g)∏_(i∈E)χ_(h_i)(g). For g=exp(i y·σ/√V), the normalized spin character λ_H=sin((H+1)|y|/√V)/[(H+1)sin(|y|/√V)] has expansion 1−v_H |y|²/(2V)+O((H+1)^4 |y|⁴/V²). The sum of errors is o(1) on every fixed y-ball by the maximal-spin condition (trivial spins can be omitted). A macroscopic number of bounded nonzero spin factors gives integrable Gaussian dominance near ±I and exponential suppression outside, since each nontrivial normalized SU(2) character has modulus one only at the two centers. If all spins are bounded, such factors are automatic. The invariant word has even total double-spin parity; for compatible h the contributions at the centers agree. The same argument gives D/d_total∼const·V^(−3/2).

Uniformly for q=(h+1)/√V in compact sets and R share z, the extra factor χ_h/(h+1) tends on bounded saddle charts to sinc(q|y|), with uniform error. Averaging that sinc over the three-dimensional Gaussian gives
```
 x_h = (1−z)^(−3/2) exp[−q²/(2(1−z))]+o(1).
```
Moreover 0≤x_h≤C_z **for all physical h**: discard the extra character using |χ_h|/(h+1)≤1 and bound the integral of the product's absolute value by O(V_E^(−3/2)). Thus x log x is uniformly bounded on its entire actual support; no relative local CLT for exponentially rare extreme h is needed.

Under p_R^0, q converges to √z times a three-dimensional Maxwell radius. One direct proof is the local direction measurement below applied to the product identity: its ordinary spin-component characteristic is ∏λ_(h_i)(exp(i u·σ/√V))→exp(−z|u|²/2), and the coherent direction adds vanishing rescaled noise. Under the identity, E[h(h+2)]=3V_R follows by tracing the sum of angular momenta squared (all distinct-site mixed terms vanish). This also gives tightness. The Gaussian ratio x above reweights this Maxwell law into the Maxwell law with variance z(1−z) in each axis, so E_0 x→1 and the limiting Gaussian has E q²=3z(1−z). The exact entropy identity, tightness and bounded x log x therefore give
```
 S(R)=log d_R+(3/2)[log(1−z)+z]+o(1).
```
Apply to A,B,AB: their product dimensions cancel in the mutual information, yielding the displayed finite limit. For an all-spin-half word the prefactors can be cross-checked with the exact binomial n_m(h)=2(h+1)binom(m,(m−h)/2)/(m+h+2); the actual singlet has E_R[h(h+2)]=3m(N−m)/(N−1), independently by permutation symmetry and zero total Casimir.

## Explicit physical readouts and saturation

First measure h/2; then on that magnetic block use the coherent direction POVM (h+1)|h,n⟩⟨h,n|dΩ/(4π), doing nothing to its invariant multiplicities. For a fixed probe axis with magnetic outcome m, the measured (1+n_z)/2 has the beta density with parameters h/2+m+1,h/2−m+1; this follows from the binomial coefficients of an ordinary spin coherent state. Thus (h+2)n_z is exactly unbiased for 2m and its variance is [(h+2)²−4m²]/(h+3)≤h+2. On any fixed block the characteristic of the measured projection differs in operator norm from exp(i 2u·J_R/√V) by at most |u|√((h+2)/V), since both operators are diagonal on the same rotational axis. In the singlet-reduced or free state, averaging gives O(V^(−1/4)); for the former use the uniform x_h bound transferring the free Casimir moment. The two local characteristic functions commute across blocks; the errors add.

For the exact global singlet the joint spin-characteristic expectation is a Haar integral in the numerator, each A factor χ_(h_i)(g exp(i u·σ/√V)), each B factor with v, all C factors unshifted, normalized by D. The C factors alone control tails of the integral, and on each central chart the shifted conjugacy variables give y+u,y+v to leading order: the SU(2) angle norm squared has error O_(y,u)(V^(−3/2)), which after multiplying by total spin variance is o(1); high-spin fourth-order errors were controlled above. The two center saddles add. Completing the single Gaussian yields exactly
```
 E exp[iu·X_A+iv·X_B] →
   exp(−[r(1−r)|u|²+s(1−s)|v|²−2rs u·v]/2).
```
This proves weak convergence to the genuine joint three-vector Gaussian readout. Its mutual information is the displayed (3/2) log ratio. Relative entropy is lower semicontinuous for weakly converging probability measures (apply the variational formula to bounded continuous tests); the products of the actual marginals also converge. Hence the liminf of the classical measured information is at least this Gaussian value. By quantum data processing each finite measurement's classical information is at most the finite quantum I(A:B), whose limit was independently obtained from the real eigenvalue multiplicities. The squeeze proves operational saturation without assuming differential-entropy convergence from a central-limit theorem.

**Verification scope.** Stock Lean 4.37.1 RotatingHorizonSeparatedReadout a1c8c062fa90 checks the full finite traced magnetic singlet, actual beta rotation moments/noise, three-block Gaussian completion/determinant and exact finite spin-half Casimir. The Haar estimates, accessible-information and entropy limits are documented analytic results, not a kernel-checked full Chern–Simons horizon theory.
