[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-volume quantum measurements at different scalar clocks: exact compatibility threshold

Fix the same original positive mLQC-I 4n sector, γ>0 and an arbitrary fixed self-adjoint extension. The complete physical volume observable has countable bounded effects
```
 E_n(τ)=|v_{n,τ}⟩⟨v_{n,τ}|,     v_{n,τ}(k)=e^(−iτk)Rₙ(k),
 Σₙ E_n(τ)=I,                   ‖v_{n,τ}‖²=p_n∈(0,1).
```
This is the actual positive-sector compression of the orthogonal kinematic projections. “Compatible” below means that a *single* positive operator-valued measure has the specified POVMs as marginals with no change in their statistics for any state. Sequential measurements with disturbance are not excluded. No postmeasurement instrument is assumed.

**No genuine label ray coincides across distinct clocks.** Fix n,m and τ≠s. Both R rows are real on k>0 with the same nonzero Stone calibration times real analytic functions, neither identically zero. Their zeros on (0,∞) are isolated. If v_{n,τ}=z v_{m,s} with z≠0, then e^(−i(τ−s)k) Rₙ(k)/Rₘ(k)=z a.e. on any interval avoiding zeros, hence everywhere in that interval by continuity. A real nonzero row ratio cannot compensate a rotating phase: choose two nearby positive frequencies there whose phase angle difference is not an integer multiple of π. Contradiction. This proof only needs the row transform and does not assume the full two-clock domain theorem.

For a joint effect G≥0 dominated by E_n(τ), every y perpendicular to v_{n,τ} satisfies 0≤⟨y,Gy⟩≤0. Cauchy–Schwarz for the positive form of G implies Gy=0, so ran G⊆span(v_{n,τ}). If a second marginal imposes G≤E_m(s), the two independent ray supports give G=0. In particular **no pair of the full bounded physical volume POVMs is jointly measurable at distinct clocks**, however near they are. This is a concrete bounded-observable result; a lack of common unbounded domains alone would not have proved it.

**Exact robust statement with erasure.** At each of finitely many distinct clocks τ_j suppose genuine label effects are attenuated by state-independent efficiency 0≤η_j≤1, with an additional null result (1−η_j)I. Every putative joint effect recording two or more genuine labels is zero by the argument above (zero-efficiency marginals are trivial). Countable additivity is enough, since a finite product of countable outcome spaces is countable. The events “one actual readout at clock j” are now disjoint and have total effects η_j I, so
```
 a joint measurement exists  ⇔  Σ_j η_j ≤ 1.
```
Sufficiency: choose clock j with probability η_j, perform its real volume measurement and record erasures at all the others; use probability 1−Ση_j to erase everything. This sharp law concerns *random losses*, not arbitrary mixing with a different non-erasure noise model. For two equally efficient clocks it gives exactly η≤1/2 at every nonzero clock separation.

**Coarse binary questions can behave differently.** Ask only whether one specific volume label is seen. For E=|u⟩⟨u|, F=|v⟩⟨v| at different clocks, the joint yes-yes effect still must vanish. A binary joint measurement therefore exists exactly when E+F≤I (other three effects E,F,I−E−F). For p=‖u‖², q=‖v‖², c=⟨u,v⟩, the nonzero part of E+F has Gram eigenvalues [p+q±√((p−q)²+4|c|²)]/2. With 0<p,q≤1 the criterion is |c|²≤(1−p)(1−q). For more binary questions on separate clocks it is Σ_j E_j≤I, equivalently top eigenvalue of their finite Gram matrix ≤1. This does **not** imply compatibility of all exact outcomes. For binary copies of the same label at distinct clocks and common efficiency η the criterion simplifies to
```
 η [p+|R(τ−s)|] ≤ 1,   R(t)=∫|Rₙ(k)|² e^(itk)dk .
```
At identical clocks the nonparallel argument does not apply; identical questions are trivially compatible by copying the outcome.

At γ=1, for |ν|=4:
* Horizontal β=0: p=1/4, |R(t)|≤p, so the two yes/no tests are compatible at *every* separation with full efficiency.
* Vertical β=π/2: p=3/4, so continuity implies incompatibility at every sufficiently small nonzero separation at full efficiency (more generally for any η>2/3). At the explicit separation τ−s=2 asinh 1 the independently integrated single-site **real** survival in the normalized physical site state is 19/27. Thus Re R=19/36>1/4. This proves binary incompatibility there, even for η>18/23; no imaginary part of the survival amplitude was discarded to claim an exact critical η at that particular time. At sufficiently large delay |R(t)|→0 by Riemann–Lebesgue, and the full-efficiency binary pair does become compatible. For η≤2/3 all separations are compatible for this *binary first-site* question.
This is an extension-dependent, falsifiable difference of selected bounded questions in the mathematical model. It requires neither a claim about all LQG nor a physical laboratory realization of switching boundary conditions.

The Hilbert-space/POVM steps above are analytic proofs; they are not automatically kernel-certified by the earlier scalar polynomial checks of the survival experiment.

The phase-direction obstruction at two genuine nonzero spectral samples, finite lost-count conservation, 2×2 Gram characteristic and explicit 18/23 binary witness are separated out in stock Lean 4.37.1, ThiemannVolumeJointReadout cf281464582e5bd41ff9f74bbbd8350ca394ae6d09666dc0861467b58db26984 (standard axioms). Existence and rank-one support of the actual Hilbert-space rows are the analytic steps above.
A second stock theorem now proves the joint **effect itself** vanishes on the entire complex test space from positive-form Cauchy–Schwarz, two rank-one diagonal dominations and an independent pair of linear functionals. It constructs a vector in one kernel but not the other, then splits every arbitrary input into null tests for the two sides. ThiemannJointEffectSupport ac05e61422226923f05f7e8d9c99c3290973358aa833b9ecb702feac225edba4; only the standard three axioms. Actual analytic identification of the physical rows remains separate.
