[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual spherical Wilson readouts for a fine-grained type-I horizon ensemble

The previous refinement packets gave particular exact isometric subspaces with aligned bundles and preserved geometric data. This calculates how representative those subspaces are in a precisely specified physical area block: the density matrix proportional to the identity on the *spherical boundary block* of 4M labelled spin-1/2 punctures. This is NOT a choice of measure over all black-hole solutions or all area-compatible colourings. Nor must a dynamically prepared semiclassical state look like this ensemble.

**Finite physical ensemble and observable.** Use u=4πβℓ_P², λ=1−β². All states have the same ordinary isolated-horizon area 4M√3 u. Choose k (integer) with |4M√3−kλ| within the positive area tolerance; infinite M exist at any fixed β (rational multiples hit exactly, irrational rotation gives subsequences). Since 4√3/λ>4, the needed intermediate labels <k, so SU(2)_k fusion multiplicities on this entire block equal their ordinary integer values, even though the *values* of the true fundamental Wilson operators are still 2cos[(l+1)π/(k+2)]. Divide the marked boundary into four disjoint disks of M punctures. The enclosing four Wilson PVMs commute and identify their true resultant labels l_i. All following probabilities are basis-invariant normalized spherical Hilbert dimension counts.

Let b(n,l)=C(n,(n−l)/2)−C(n,(n−l)/2−1), zero outside the reachable parity/range (classical reflection principle for nonnegative ±1 fusion walks). This is the multiplicity of doubled spin l when coupling n half-spins, starting at 0 and never crossing the Weyl wall. The total singlet dimension is C(4M,2M)/(2M+1)=Cat_(2M). If L=max(|l₁−l₂|,|l₃−l₄|) and U=min(l₁+l₂,l₃+l₄), h=max(0,1+(U−L)/2) is the true four-valent singlet dimension; the four colours have common parity and the intermediate steps are two. Exact formulas are

    Pr(l₁,l₂,l₃,l₄) = h ∏ b(M,l_i)/Cat_(2M),
    Pr(l in one disk) = b(M,l)b(3M,l)/Cat_(2M).

Sewing the disk to its 3M-puncture complement requires exactly matching seam label, and the cup is unique. In particular all four disks maximally aligned (l_i=M) have probability (M+1)/Cat_(2M) ~ 2^(3/2)√π M^(5/2)/16^M. A single maximal disk already costs (M+1) C(3M,M)/C(4M,2M) with exponential rate (27/64)^M up to subexponential factors. Equal boundary area alone is no evidence for four aligned macroscopic patches.

**An exact second moment, no asymptotic assumption.** In the digit-coupling Hilbert space with the same classical multiplicities, the normalized ordinary singlet projector is invariant under permutations. For spin vectors S_p, every off-diagonal dot product has expectation −3/[4(4M−1)] since (∑ S)²=0 and each S²=3/4. Therefore for a selected M spins, E(l(l+2))=4 E(∑_patch S)²=9M²/(4M−1). This reasoning computes the SAME label probabilities as above by equality of multiplicities; it does not identify the finite-q Wilson non-diagonal action with undeformed spin generators. No Dehn twist or R-matrix was replaced by a permutation.

**Nontrivial continuum law of real readouts.** Write x_i=l_i/√M. Local Stirling on fixed compact subsets of x>0 gives b(sM,l)~2^(sM)·[2√(2/π)/(s^(3/2)M)] x exp(−x²/(2s)) for s=1,3 on the correct parity lattice. The prefactor follows by multiplying C(sM,(sM−l)/2) by 2(l+1)/(sM+l+2). Gaussian Chernoff/Stirling tails or the exact second moment give tightness at large x. Uniform local bounds O((l+1)exp(−c l²/M)/M^(3/2)) after dividing out 2^(sM) show negligible mass at x=0. The resulting one-disk law with spacing 2/√M is

    X has density (8√2/(3√(3π))) x² exp(−2x²/3), x≥0,
    E X=√(6/π), E X²=9/4.

It is a Maxwell law with component variance 3/4, not 1. The whole four-Wilson joint law, not four independent copies, has density on x_i>0

    [4√2/π^(3/2)] (∏x_i) exp(−∑x_i²/2)
          × [min(x₁+x₂,x₃+x₄)−max(|x₁−x₂|,|x₃−x₄|)]_+ .

Here the single length factor is the continuum limit of the true common-intermediate-spin multiplicity h; parity cell volume is (2/√M)^4. Continuity plus compact local Stirling, the one-disk tails and the fact that configurations on a hyperplane have O(M^(-1/2)) mass on bounded positive boxes justify the Riemann limit. Equivalently it is the law of lengths of four 3-dimensional independent standard normal vectors conditioned on their vector sum zero. For fixed lengths the resultant of two independent uniform directions has radial density q/(2r₁r₂) for |r₁−r₂|<q<r₁+r₂; gluing two resultants with flat d³q cancels both q's against spherical shell measure and leaves the displayed overlap length. This closure interpretation is a check, not an independent postulate. In particular E∑u f(l_i)=4u√(6M/π)+o(√M) (uniform integrability follows from the exact second moment), a vanishing fraction of the physical boundary area 4M√3 u.

For genuine same-level class traces W on a disk, Mπ/(k+2)→a=πλ/(4√3). The nontrivial limiting measurement is

    M(2−W) ⇒ a² X² = (π²λ²/64) χ²_3.

The Weyl shift makes no leading error at this scale. A typical disk approaches trivial holonomy, not a finite-size classical face; only special correlated states, or exponentially rare parts of this given ensemble, support an aligned macroscopic-class readout. Joint measurements obey the closure density above, not four independent chi-square draws. The total fine ordinary area remains exactly the same in both situations.

**Sharp tail away from the typical √M scale.** For any fixed 0<s<1 ask when the observed four resultant areas are at least s·4M u. Since l≤f(l)<l+1, this is the same exponential event as ∑l_i≥4Ms up to bounded thresholds. Let H(p)=−p log p−(1−p)log(1−p). Then

    lim (1/M) log Pr[∑f(l_i)≥4Ms]
       = −4[log 2−H((1−s)/2)].

All probabilities here are restricted to the physical area-admissible subsequence of M. Upper bound: b(M,l)≤exp(M H((1−l/M)/2)), h≤2M+1 and at most polynomially many charge choices. Jensen and monotonicity of H on (0,1/2) maximize the entropy at equal lengths. For the lower bound take the nearest parity-allowed common label just above Ms for all four; h=l+1>0 and the difference-of-binomials factor is only subexponential. At exact all-max the earlier closed formula gives the limiting exponent −4 log 2. This is a finite-band semiclassical selectivity result for actual spherical readouts, rather than a universal entropy formula.

Status: counting, equality with the spherical fusion PVM, Stirling limits and sharp tails argued analytically; separate small stock leaf proves actual bounded path recursion/count window plus invariant-area algebra. Numerical checks test the finite formulas and limiting constants; they do not establish a dynamical black-hole ensemble.
