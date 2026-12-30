[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Constructive physical completion and later geometry operators for original scheme B

This complements the exact dual-kernel obstruction in scheme-b-volume-clock-kernel.md. Use exactly the original vacuum scheme-B recursion of arXiv:1006.2369v2 (https://arxiv.org/pdf/1006.2369), Eqs.(2.9),(3.2),(3.8),(3.12), and the initial Hilbert product described in arXiv:1110.1941 (https://arxiv.org/pdf/1110.1941). No new Hamiltonian or ordering is introduced. The goal is to identify a genuine positive solution subspace and completion, making clear which later observables need transport.

## 1. Exact finite-slice rational transfers in the genuine character space

Work at ε=2, λσ*=λδ*=1 as before. The anisotropy Hilbert space is ℓ²(Q_{>0}²), Fourier-equivalent to L²(K,μ), where K is the product of circles corresponding to the prime phases of each of the two anisotropies, and μ normalized product Haar measure.

Every original row translation has finite prime support. For each fixed v_n=2+4n, the forward coefficient A_n is a nonzero Laurent polynomial in finitely many prime phases (A_n=6 at the trivial character). Therefore A_n is nonzero μ-almost everywhere: a nonzero finite-variable trigonometric polynomial has zero Haar measure zero, proved by iterating the one-variable property. By countable union, all forward coefficients are nonzero on a common conull measurable subset K0.

The initial branch and each later row determine exact measurable scalar transfers C_n on K0, solving the original recurrence with C_0=1, C_1=B_2/(√3 A_0), no change of quantization. Each C_n is the quotient of finite-variable trigonometric polynomials times nonzero real constants. At the trivial character, each six-shift multiplier equals 6, so on writing F_n=√v_n C_n the original vacuum recurrence is the homogeneous constant-solution equation

    (v_n+2)(F_(n+1)−F_n)−(v_n−2)(F_n−F_(n−1))=0,

together with F_1=F_0. Hence at that character C_n=√(2/v_n)>0 exactly for all n. Its numerator is therefore not identically zero, and C_n≠0 μ-almost everywhere for every n. Shrink K0 by a further null set so all C_n are finite and nonzero there.

For Fourier initial data f, the corresponding ordinary slice candidates are C_n f. We cannot simply assume C_n f is in L² for all f: the exact cubic-character pole already excludes this at the first step for f=1.

## 2. Dense exact original solutions with normalizable individual slices

Define the linear space

    D = { f in L²(K,μ): C_n f in L²(K,μ) for all n≥0 }.

It is dense. To prove this, for every integer j≥1 and n≥0 select finite M_(j,n)>0 with μ({|C_n|>M_(j,n)})<2^(-n-1)/j. Existence is the continuity of the distribution function of the finite almost-everywhere measurable C_n. Define E_j=K0∩⋂_n{|C_n|≤M_(j,n)}. Then μ(K\E_j)≤1/j and each C_n is bounded on E_j. For every f in L², f_j=1_(E_j)f belongs to D and ||f_j−f||₂→0 by absolute continuity of the Lebesgue integral. No global cutoff depending on the volume dynamics was inserted into the constraint; these are exact states of the original recurrence.

For f in D, each C_n f is L² and the inverse Fourier transform gives an actual ℓ² anisotropy slice. The family of slices satisfies the finite-stencil original equation: in each row it is equality of L² functions expressed through bounded multipliers. Thus the corresponding array is also an actual algebraic-dual solution on all finite-support tests, with every individual volume slice normalizable, though the sum of slice norms need not be finite.

Conversely every algebraic-dual solution whose every individual anisotropy slice is ℓ² obeys the same multiplication recurrence after Fourier transformation. Since A_n≠0 a.e., induction gives Ψ_n=C_n Ψ_0. In particular vanishing initial data implies the entire solution vanishes in this class. The nonunique unrestricted algebraic-dual solutions constructed previously are excluded by this genuine regularity condition. We have therefore exhibited a concrete, dense physical initial-domain solution class on which the original volume recursion is uniquely determined and the source initial counting norm is positive definite, with completion canonically L²(K,μ). This does not assert that all completed states remain ordinary arrays in the algebraic dual; that requires an extra continuity/rigging choice beyond initial-norm completion. The class D itself is enough for a positive dense exact core.

## 3. Exact physical completion at every volume slice

For each n define the Hilbert space of measurable later Fourier slice values

    H_n=L²(K, |C_n|^(-2)dμ).

Here the measure is positive and σ-finite since C_n finite and nonzero a.e. (partition by lower/upper bounds on |C_n|). It is equivalent to Haar measure; the weight need not be bounded or integrable globally. The map U_n:f↦C_n f extends the actual recurrence from D to a unitary L²(K,μ)→H_n, with inverse g↦g/C_n. On D the intersection with ordinary ℓ² slices retains the genuine constraint as shown above. The maps U_m U_n^-1 are exact unitary slice transports in this weighted completion. They are a pullback of the original initial-volume physical inner product, not a proof of unitarity in the kinematical counting norm at all volumes or a modified Hamiltonian.

This construction selects the measurable Fourier branch and removes the additional zero-initial algebraic-dual directions (which are supported on vanishing multiplier loci in the distributional Fourier sense). It names the topology needed for a mathematically positive physical evolution. It is not claimed equivalent to every unqualified statement about the full algebraic dual in the original paper.

## 4. A concrete later geometric reality-condition obstruction

At initial time the source's geometric phase observable e^(ixσ), xσ=log λσ, is a unit-modulus multiplication on the anisotropy lattice. In Fourier coordinates it translates by the character h(g)=g^i in the first anisotropy, leaving the second untouched. Fix one orientation convention S_h g(χ)=g(hχ); its inverse gives the same conclusions.

Giving the same bare coordinate phase on the first later slice would use the same Fourier translation S_h acting directly on H_1. But under the physical identification U_1, its pullback to the original initial Hilbert space is

    U_1^-1 S_h U_1 f(χ) = [C_1(hχ)/C_1(χ)] f(hχ).

This ratio is unbounded in essential supremum. To prove it, let χ* denote the exact regular pole of C_1 with a=b=ω, c=d=ω² and B_2=-3. Translation in the first component by h changes a,b to ωp,ωq, where p=e^(i log(3/2)), q=e^(i log2) (or conjugates for inverse convention). At χ*,

    A_0(hχ*)=ω²(2−p−q) ≠ 0.

Indeed p,q are unit phases not both equal to 1, and equality p+q=2 is possible only if both are 1. Their exponents log(3/2), log2 lie strictly between 0 and 2π. The same fact holds for h^-1. Thus C_1 is bounded in a neighborhood of h^-1χ*, because its denominator is bounded away from zero there. In the corresponding translated neighborhood of χ*, C_1 has an actual regular pole, so |C_1(hχ)/C_1(χ)| has arbitrarily large values on positive-measure sets (C_1(χ) does not vanish a.e.). Consequently the bare phase translation has no bounded everywhere-defined extension with that action on a dense domain in H_1. For a direct test, use normalized f supported in translated subsets where the displayed ratio lies between finite bounds of arbitrarily large magnitude; the multiplication/translation norm grows accordingly.

On the other hand the *transported* source observable U_1 S_h U_1^-1 is unitary on H_1, and explicitly

    (U_1 S_h U_1^-1 g)(χ)= [C_1(χ)/C_1(hχ)] g(hχ).

The transport factor is required by the original positive initial norm. Translation (holonomy) observables, which act by character multiplication on K, commute with C_1 and are transported without correction. Thus the original normalizable anisotropy configuration readout at a later clock slice cannot simply be copied as the bare phase operator while retaining these physical inner products: the distinction is not just abstract normalization but changes a concrete Dirac observable. This does not rule out alternative definitions of relational configuration or an explicitly selected dual rigging. It shows the exact unitary transport prescription in this constructed sector and why the ordinary bare geometry readout is not equivalent.

## Lean boundary

The finite leaf SchemeBPositiveSliceTransport.lean proves the original trivial-character recurrence identity, cubic-root translated-pole identity over fields and scalar transport cancellation. The product dual, countable cutoff density, Hilbert completion, and phase-operator unboundedness are analytical proofs. No full proof assistant verification of the rigging theorem is claimed.
