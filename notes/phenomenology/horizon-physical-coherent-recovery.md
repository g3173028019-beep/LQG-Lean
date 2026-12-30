[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A measurable separable approximation for a many-colour neutral horizon, even after partial transpose

Keep two separated macroscopic regions A,B of the true uniform ordinary SU(2) invariant puncture space with its measured colour word, tracing a macroscopic C. Unlike the [exact qubit threshold](horizon-finite-bath-threshold.md), **the bath may now contain arbitrary allowed colours** under the [original fixed-word central-limit hypotheses](horizon-separated-readout.md): total V=Σh_i(h_i+2)/3 tends to infinity; shares r,s,t are strictly positive; max_i(h_i+1)=o(√V) and bounded nonzero colours carry a positive fraction of V in each relevant block (automatic for uniformly bounded nontrivial colours). The global singlet exists. There is an explicit product of local measurement/repreparation channels with separable output σ such that
```
 ||ρ_AB−σ||₁ = O(V⁻¹ᐟ²),       ||ρ_AB^(T_B)−σ^(T_B)||₁ = O(V⁻¹ᐟ²).
```
In particular log negativity is O(V⁻¹ᐟ²) and asymptotic distillable entanglement per copy vanishes, even though the locally readable mutual information tends to a strictly positive constant. The partially transposed estimate is **proved separately**: trace-norm proximity to separable states alone would not give it in growing dimension. This does not assert exact finite-size separability of general coloured baths. All spaces here are ordinary extended magnetic spin spaces, not finite-level quantum-group magnetic tensors.

## The actual local observe-and-prepare transformation

Each party measures its local total spin h/2, forgets the already uniform multiplicity, measures its normalized spin-coherent POVM (h+1)|n⟩⟨n|dΩ/4π, and prepares that same coherent spin and the maximally mixed local multiplicity. The resulting joint state is a positive mixture of actual local products. On a magnetic block the unital self-adjoint magnetic channel is
```
  B_h(X)=(h+1)∫ ⟨n|X|n⟩ |n⟩⟨n| dΩ/(4π) .
```
Its action on U(g) for g conjugate to exp(iθσ_z) is diagonal on the J_z axis. If x=2m_z initially, let Y be the final doubled magnetic readout. In the intermediate step (1+n_z)/2 has Beta((h+x)/2+1,(h−x)/2+1) law. In the re-prepared coherent, Y is a sum of h independent signs with conditional mean h n_z and variance h(1−n_z²). Equivalently the exact round-trip Markov probabilities for the up counts i=(h+x)/2 and j=(h+Y)/2 are
```
   K(i,j)=(h+1)/(2h+1) · binom(h,i)binom(h,j)/binom(2h,i+j).
```
The beta law gives E n_z=x/(h+2), E n_z²=(h+2+x²)/[(h+2)(h+3)]. Hence |E Y−x|≤2 and
```
 E(Y−x)² = 2h(h+1)/(h+3) + 2(3−h)x²/[(h+2)(h+3)] ≤2h .
```
The bound uses x²≤h², including small h where the coefficient of x² is positive. Taylor expanding exp(iθ(Y−x)) to first order with a bounded second-order remainder gives the operator-norm bound
```
  ||B_h(U_h(g))−U_h(g)||∞ ≤ 2|θ|+h θ² .
```
One may take |θ|=dist(g,{±I}) because the central sign is scalar on each irreducible. This keeps the true coherent-channel bias; using only the angular standard deviation yields a weaker bound.

## Why the genuine singlet and its transpose both obey the estimate

Write d_R=prod_{i∈R}(h_i+1), Z=D/(d_A d_B d_C), where D is the actual full singlet dimension. The normalized identity trace on the retained product is tr₀. With φ_C(g)=Tr(U_C(g))/d_C, the normalized operator X=d_A d_B ρ_AB is
```
 X=Z⁻¹∫dg φ_C(g) U_A(g)⊗U_B(g).
```
After partial transpose and a fixed local spin flip on B the analogous operator is exactly the same integral with U_B(g⁻¹), not a commuting-classical approximation. This is because ordinary SU(2) is self-dual, so the time reversal flips each generator and leaves scalar Casimirs fixed; the linear partial-time-reversal convention preserves the explicit i in the matrix exponential. The channel commutes with this transpose conjugation (spin-coherent directions are exchanged with their antipodes). The multiplicity spaces were identities already and remain so.

The central-character bounds in [the true reduced spectrum](horizon-separated-readout.md) give Z≥cV⁻³ᐟ² and, for a=0,1,2, Z⁻¹∫dg |φ_C(g)| dist(g,{±I})^a ≤ C_a V^(−a/2). Here bounded positive-variance colours alone yield uniform Gaussian dominance near the two centers, with exponential suppression elsewhere; no rate of approximation of the saddle by its limit is required. On the h,k pair of local sectors the block-unitary differences are bounded by 4|θ|+(h+k)θ² in either integral: tensor norms of rotations and their unital positive-channel images are at most one. The tr₀-weights of h,k here are from the *product identity*, independent on the two regions, not the conditional singlet law. Under that trace E[h(h+2)]=3V_A and similarly for k, so E[h+k]≤√(3V_A)+√(3V_B). Average the block operator-norm estimates in tr₀, integrate, and obtain both O(V⁻¹ᐟ²) trace-norm bounds. Since σ^(T_B) is positive with trace one, 1≤||ρ_AB^(T_B)||₁≤1+O(V⁻¹ᐟ²). The ordinary logarithmic-negativity upper bound on distillable entanglement then applies. This is consistent with, but far less sharp than, the exponentially small NPT tails proved for a spin-half bath.

## Independent finite capacity witness for *any* environment representation

There is still a general exact finite obstruction, even without a qubit bath. On a true retained h,k block, L=(h+k)/2, suppose the complementary Hilbert space carries no spin L. Global Gauss closure then makes Tr(ρ Π_L)=0. The partial time reversal of the **highest coupled-spin projector** Π_L is strictly positive on the whole block: Π_L/(2L+1) is precisely the common-rotation twirl of the aligned product of highest weights; time-reversing B yields the opposed coherent twirl from [the direct CG calculation](horizon-finite-bath-threshold.md). Its actual eigenvalues at J=Δ,…,L, for h≥k, are
```
 b_J=(2L+1)h!k!/[(L−J)!(L+J+1)!],
 b_min=1/binom(h+k,h),     b_max=(h+k+1)/(h+1).
```
They decrease with J. If n denotes the conditional state's partial-transpose negative mass, positivity of this *test projector's* transpose and the zero pairing imply b_min(1+n)≤b_max n. Hence n≥b_min/(b_max−b_min)>0 for h,k>0. This works even for noninvariant states supported away from the top irrep; their subspace dimension is hk=(d_A−1)(d_B−1), the maximal general NPT-subspace size described by [Johnston, arXiv:1305.0257](https://arxiv.org/abs/1305.0257). Here it is realized by the physical angular-momentum deficit, with explicit calibrated witness eigenvalues. This gives a one-sided all-colour physical capacity test. Large capacity **is not established sufficient** for arbitrary bath colour words by this argument.

**Verification split.** Native 4.37.1 `RotatingHorizonCoherentRecovery` 4df26ac658eb checks the complete two-stage magnetic mean/MSE and its sharp-enough uniform 2h bound, the true maximum-channel witness ratios and dimension. The Haar projector, channel/trace arguments and thermodynamic rate are analytic. No dependency retry or full suite required.
