[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Causal inverse moments force every nonzero clock-localized source to see the true threshold

Fix a finite scalar clock Φ, T=exp(aΦ), in the untruncated orientation-even negative-exponential LQC constraint. Let H_T be the original auxiliary space of L² sources zero before Φ. No upper bound on the duration of a source F∈H_T is required. A denotes **any** self-adjoint extension of the same genuine whole-line minimal constraint. No boundary-parameter selection is needed for the main detection theorem.

## A bounded causal right inverse with factorial powers

In the notation of [whole-line joining and exact control](lqc-whole-clock-joining-and-causal-control.md), solve (C*−λ)v=F with zero past jet. Start with λ=0. Under the unitary rescaling u=τ^{1/2}v, f=τ^{1/2}F, the *auxiliary* norm is L²(dν;K), with dν=dτ/(aτ²), not the unweighted dτ evolution norm. The solution for original-unitary retarded operator R_T is

    u(t)=−a⁻¹∫_T^t π₁ U₀(t,s)(0,f(s)) dν(s).

Here U₀ is the original zero-energy clock propagator for the full coupled volume difference operator; the kernel without the constant is uniformly bounded K→K by its strong energy bound X₁→X₁ and the embedding K₁→K. Let C_T bound that kernel, and κ_T=C_T/(a²T). The total ν measure of the entire future is just 1/(aT). The ordered m-fold time kernel is bounded by (C_T/a)^m times ν([s,t])^{m−1}/(m−1)! for t≥s. Row and column integrals, separately in the positive ν measure, are each ≤κ_T^m/m!. Schur's bound, valid for kernels bounded in operator norm, therefore gives

    ∥R_T^m∥_{H_T→H_T} ≤ κ_T^m/m!     for m≥1.                   (1)

This is not analyticity assumed for the quantum spectral measure. It follows from true clock-causal evolution and the finite transformed measure even though the physical clock extends to +∞. The right side tending to zero faster than any geometric sequence makes R_T quasinilpotent. For each F∈H_T the solution is a strict-energy right trace because the ν-integral of ∥f∥ is finite. It is the **unique** whole-line auxiliary preimage under C*: every difference solves the homogeneous problem in auxiliary L² and must vanish by the [past end theorem](lqc-negative-exponential-no-zero-point-spectrum.md).

For completeness the entire retarded inverse at a fixed z is R_T(z)=(I−zR_T)⁻¹R_T. Its range on H_T is the strict retarded maximal graph, not the global self-adjoint resolvent. Formula (1) proves that the series for this expression has no finite singularity. With V the future-undetermined-source inverse of the [right boundary chart](lqc-right-halfline-complete-boundary-pair.md) chosen with *zero future trace*, one actually has V*=R_T at λ=0. Integrate the Green identity between a retarded and an advanced solution: the left current vanishes because the retarded jet is zero; the future one vanishes because the advanced jet tends to zero in X₁ and the retarded jet is bounded in X₁. Thus <F,VQ>=<R_T F,Q>. The retarded trace law continues to all H_T by density from finite-interval sources and the uniform inverse estimates. In the right chart D₀=V*−V=P S P*, this explicitly identifies S as

    S=(i/(2a)) diag(D⁻¹,−D⁻¹).

In particular the regularizing skew coefficient is independent of the arbitrary lower cut; all complicated actual evolution remains in P and V.

## No scalar-localized probe can be spectrally silent about zero

There is no zero atom for any A. Therefore if F has a finite inverse-square moment, A⁻¹F exists in the Hilbert space and has to equal R_T F by uniqueness of the auxiliary preimage. This output is again zero before Φ. Iterating the same argument gives: whenever its m-th inverse moment is finite,

    A^{−m}F=R_T^mF,        ∫|E|^{−2m}dμ_{A,F}(E)=∥R_T^mF∥²
                         ≤(κ_T^m/m!)²∥F∥².                    (2)

For nonzero F it is **impossible** that these inverse moments exist for every positive integer m. Otherwise choose a finite M>0 with σ=∥1_[−M,M](A)F∥>0. In the spectral representation, σ M^{-m} ≤ ∥A^{-m}F∥ ≤ κ_T^m∥F∥/m! for all m, a contradiction. Consequently every nonzero F supported after a finite scalar clock has a finite first integer m with divergent inverse moment. This holds at *every slope a>0 and for every self-adjoint completion*, including completions for which no global boundary chart is presumed. In particular

    μ_{A,F}([−r,r])>0       for every r>0 and every nonzero F∈H_T.

No such source can have an auxiliary energy gap about the physical value. Nor can its spectral mass decay as O(r^k) for every k: if m is the first divergent inverse moment, an O(r^{2m+η}) bound for any η>0 would make that integral finite by summing on dyadic shells. At m>1 one does have o(r^{2m−2}) by the previous finite moment. These are statements about **support and finite-order visibility**, not a fixed nonzero positive pointwise density or an atom. Earlier matched cases with o(r²) are perfectly consistent.

In the regular reflection family A_U, all the inverse-moment tests are explicit: for j=0,...,m−1 form F_j=R_T^j F, p_j=P*F_j. Existence of A_U^{-m}F is equivalent to every one of

    D^{−1/2}(p_j)₋+U D^{−1/2}(p_j)₊=0.

Indeed R_T F_j always has future strict trace and is zero before the finite cut. Its domain membership is exactly this current matching, just as for finite-interval forcing: subtract the cutoff homogeneous wave with its same strict trace. The difference has zero current against *all* whole-line maximal tests: future zero strong trace paired with bounded weak data plus decaying strict forcing; past jet zero. The integrated Green identity first holds for smooth tests and extends by the strong/weak Cauchy bounds. This places the difference in the global minimal domain. Equivalently approximate F_j by compact-scalar sources and correct the boundedly small mismatch by a common bounded finite-window control, preserving exact matching before taking the graph closure. The latter argument needs no arbitrary-rough-current formula and proves the claim for all H_T. The regular reflection family was constructed in [the global source criterion](lqc-whole-compact-source-spectral-matching.md). Every finite first divergent order is actually attainable there: choose a smooth, compact-φ, finite-volume g with nonzero mismatch (density and continuity), then take F=C^k g in the common minimal test core. Its first divergent inverse moment is exactly k+1. Thus one cannot turn the support assertion into a universal physical threshold exponent.

## Positive reconstruction on the true full-line spectrum, with a necessary stability warning

For fixed r>0 the restrictions to φ≥Φ of global states in ran 1_[−r,r](A) are **dense in the entire future auxiliary space H_T**. An orthogonal complement would give precisely a nonzero F∈H_T annihilated by that spectral projection, which was just excluded. Such states can approximate any future auxiliary waveform, not merely a chosen volume component or a distributional solution on a finite clock. The spectral bandwidth can be arbitrarily small but not literally zero.

The reconstruction is never boundedly stable. Take any nonzero smooth finite-volume compact source g in that half-line and normalize F_k=C^k g/∥C^k g∥. These never vanish (A has no zero eigenvector), remain compact-φ finite-volume, and have every inverse moment through k finite, in any completion. Equation (2) implies

    0<∥1_[−r,r](A)F_k∥ ≤ (rκ_T)^k/k!.

If a global r-band state Ψ approximates F_k on the future half-line within δ<1, then |<F_k,Ψ>|≥1−δ and Cauchy–Schwarz forces ∥Ψ∥≥(1−δ)k!/(rκ_T)^k. Density is not exact synthesis at bounded cost or identification of the zero-energy physical Hilbert space.

The positivity argument is not confined to an atom peculiar to E=0. At any fixed λ>0 the past equation for C*Ψ=λΨ has H_λ(t)=Θ+q exp(2at)N²+λ≥λ. In the previous weak inverse-energy proof, J is still nonincreasing in scalar t and the fixed-width cutoff estimate now gives ∫_{t−1}^t J≤C_λ∫_{t−2}^{t+1}∥Ψ∥² with constant independent of t because ∥H_λ⁻¹∥≤1/λ and 0≤H_λ'≤2aH_λ. For a nonzero L² past solution the left side is bounded below by J(t₀)>0 but the right side tends to zero. At the future end B is simply replaced by B+λ/a², preserving strong clock propagation and (1) with its fixed-λ constant. Applying the same uniqueness/factorial argument relative to λ shows [0,∞) is contained in the support of the spectral measure of **every nonzero F∈H_T** and none of these nonnegative points is an auxiliary eigenvalue. No claim for λ<0 is inferred. This too is a full-line support theorem, not a proof of absolute continuity.

Targeted Lean 4.37.1: `LQCExponentialClockThresholdMomentHierarchy.lean` checks the ordered-simplex factorial growth certificate, inverse-chain recursion, shifted spectral numerator and the squared cost inequality. Hilbert-valued Volterra/Schur estimates, spectral theorem, absence of past point states and dense-range arguments are analytic.
