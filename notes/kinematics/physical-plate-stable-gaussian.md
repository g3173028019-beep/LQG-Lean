[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A fixed observer and all normal AL states

Let Xₙ=n⁻¹∑_{f∈n×n}tr(H_f) on the **same** unit physical square and AL field. Let m be any fixed positive old resolution (not necessarily dividing n) and d=gcd(n,m). Besides the earlier vacuum Gaussian and its lack of probability convergence, we can now take every normal state as the observer.

## Exact mixed finite-mesh readout

On the common mn grid a new face (i,j) has southwest physical coordinates (im,jm), side length m. A vertical link of an old face lies on a column kn; a horizontal one on a row kn. If im is not divisible by n, pivot on the first elementary **left vertical** link (im,jm). Otherwise, if jm is not divisible by n, use the first **bottom horizontal** link there. Such a pivot is used once by its own literal oriented face word; any other new face using it is the left or lower neighbor, with strictly smaller i+j. Eliminating faces in order of increasing i+j therefore writes into distinct Haar slots the holonomies of the *original* faces; none of the slots is on **any** refined old link. The excluded anchor faces have both im and jm divisible by n. Writing n=dn′, m=dm′ with coprime n′,m′, the anchors are exactly i=an′, j=bn′, 0≤a,b<d. There are d², including precisely one anchor when the resolutions are coprime. We do not claim that this proves a maximality or independence statement for each of the excluded faces.

A conditional left/right Haar translation or inversion at a single genuine link has Jacobian one (all other links fixed). Iterating the triangular chart proves that the **full SU(2) matrices** of the n²−d² retained faces are independent product Haar *jointly with all elementary sublinks used by the old grid*, not merely pairwise uncorrelated traces. The old grid’s link and closed face holonomies are reconstructed from these frozen sublinks on this very AL sample, by actual affine subarc subdivision. No conditioning on an unrelated fresh replica. Meanwhile all n² face holonomies have product Haar if the old grid is not conditioned on, so the squared L² cost of removing just the anchors from Xₙ is exactly d²/n².

## Stable Gaussian, but no common random variable

For any bounded continuous observable F of the old m graph with mean zero,

    | Eμ[F exp(it Xₙ)] | ≤ ||F||∞ |t| d/n .

Reason: the kept sum is exactly independent of F, while |exp(itx)−exp(ity)|≤|t||x−y|. This is nonasymptotic and includes all bounded continuous functions of the old constituent links via the same frozen-sublink law. The written integral adapter specializes F to functions of old face matrices; this already suffices below.

Let Vₙ=exp(itXₙ)−Eμ exp(itXₙ). The displayed bound with F=conj(Vₘ) implies ⟨Vₘ,Vₙ⟩→0 for every fixed m, and ||Vₙ||₂≤2. This implies Vₙ⇀0 in the **entire** L²(AL): vectors pairing to zero in the limit form a closed linear subspace (Cauchy–Schwarz and the uniform bound); it contains every Vₘ and its own orthogonal complement. This argument neither assumes that rational plate cylinders span L²(AL), nor that a general reference graph misses the plate. On a probability space, truncating any complex integrable density by |ρ|≤j costs at most 2∫_{|ρ|>j}|ρ|, uniformly in n. Therefore

    Eμ[ρ exp(it Xₙ)] → Eμ[ρ] exp(−t²/2)          (every fixed ρ∈L¹(μ)).

Any AL normal vector or trace-class state has a density on the commuting position multipliers (for a unit vector ψ use |ψ|²). Thus the same Gaussian limit is seen by *each fixed normal state*, not merely the kinematical vacuum. Equivalently the multiplication unitaries Uₙ(t) tend **weakly**, as operators, to exp(−t²/2)I. They do not tend strongly for t≠0: on any fixed normalized vector, ||[Uₙ(t)−exp(−t²/2)I]ψ||²→1−exp(−t²). Nor does any sequence of distinct increasing regulators become Cauchy in probability under a fixed normal probability law: if it did, bounded unit-modulus Uₙ(t) would converge strongly in that law’s L² (compare L² tails with convergence in probability), while their uniquely determined weak limit there is a constant of modulus <1. The earlier finite vacuum bound μ(|Xₙ−Xₘ|>1)≥1/48 applies to every distinct pair; a **uniform finite 1/48 bound for arbitrary normal states** has not been asserted. Under any fixed normal state the two iterated limits, first n→∞ at fixed m and then m→∞, yield independent unit Gaussians: apply the formula to ρ exp(isXₘ). These are fluctuation statistics of the AL representation, not a regularized GR or Yang–Mills dynamics.

## Verification ledger

Fresh stock Lean 4.37.1 short-target receipts (no full build): AnalyticMeshCoarseObserverPivots (physical pivot and triangle), AnalyticMeshCoarseObserverShell (constructive relative chart and frozen original edge words), AnalyticMeshCoarseObserverAnchors (actual inverse maps onto gcd grid), AnalyticMeshPhysicalObserverBank (valid support restriction to the finite common physical bank). SHA prefixes respectively 36af8942, dbf340ad, b1d33cd2, 0fbaa9ec.

Actual ordinary complex matrix/Haar/AL/integral and Hilbert endpoints are **pinned-source only; no current Mathlib OLeans or full-chain verification**: AnalyticMeshRealRelativeFaceBank, AnalyticMeshRealPhysicalRelativePlate, AnalyticMeshRealObservedWilsonLoss, AnalyticMeshRealRelativeWilsonMixing, AnalyticMeshRealStableHilbertTests, AnalyticMeshRealGaussianHilbertPlate and AnalyticMeshRealStableGaussianPlate. The quoted normal-state strong-defect identity is an immediate analytic consequence of the last formula and |Uₙ|=1. No dynamics, continuum Gaussian process on the original AL sample, or claimed literature priority. See [the unconditioned plate CLT and explicit finite probability gap](physical-plate-central-noise.md).
