[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True near-horizon exterior vertex level counting and infinite exact mass shells in the original GOP constraint

Source: Gambini–Olmedo–Pullin [arXiv:1310.5996](https://arxiv.org/html/1310.5996), Class. Quantum Grav. 31 (2014) 095009, prescription B Eqs.67–72 and App.C Eqs.102–104. The source asks whether exterior radial integer-square constraint values can be matched by adjusting the transverse sector. Here we prove a distinct exact positive result within each fixed original sector: as the exterior approaches its classical horizon, the actual original Jacobi levels have a logarithmic spectral counting law. Consequently for every fixed nonzero integer radial jump there are infinitely many exact exterior ADM mass values approaching the horizon mass in that fixed sector, with an explicit exponential logarithmic rate. This is a new actual Dirac vertex result, not merely a WDW logarithmic Bessel solution. No claim of all-M coverage or simultaneous multi-vertex solutions is inferred.

## 1. Original operator and a genuine logarithmic tail ground-state transform

Fix original ε∈(0,4ρ], ρ>0, k_j>0 and transverse lattice μ_n=ε+4ρn, with h=4ρ. Put ω=1−2GM/(ℓ_Pl√k_j)>0, b(μ)=(√|μ+ρ|−√|μ−ρ|)/ρ. The exact original exterior positive operator before subtracting D² is A_ω=b^-1(Ω²+ω μ)b^-1. The preceding gop-vertex-constraint-spectrum.md proved its actual unique self-adjointness, compact resolvent, simple eigenvalues and lower gap. This new proof uses the actual difference form with nearest-neighbor coefficients c_n=a_out(μ_n) and row potential U_n=B_out(μ_n)−c_n−c_(n−1).

Let a∞=1/(4ρ²). From the actual Eq.103–104 large-μ factors, or by multiplying the interior kinetic coefficients already expanded with the two exact μ^1/2/b(μ) factors, one obtains
    c_n=a∞[μ_n(μ_n+h)+(3/4)ρ²+O(μ_n^-1)],
    c_(n−1)=a∞[μ_n(μ_n−h)+(3/4)ρ²+O(μ_n^-1)],
    B_out,kin=a∞[2μ_n²−(3/2)ρ²+O(μ_n^-2)].
Indeed b^-1=√μ[1−ρ²/(8μ²)+O(μ^-4)], the interior kinetic hopping is a∞[1+ρ²/μ²+O(μ^-3)], so the product of the two μ/b factors gives exactly the displayed 3ρ²/4 constant. Thus
    U_n=−3/4+ω μ_n²+O(μ_n^-1+ω)
uniformly for small ω. Here μ/b²=μ²−ρ²/4+O(μ^-2). At the original finite left endpoint no asymptotic approximation is used.

Apply the exact discrete ground-state transform with positive w_n=μ_n^-1/2, writing φ_n=w_n u_n. In the new Hilbert norm Σ w_n²|u_n|² its form is
    Q_ω=Σ c_n w_n w_(n+1)|u_(n+1)−u_n|²
         +Σ w_n² P_(ω,n)|u_n|²,
    P_(ω,n)=U_n+[c_n(w_n−w_(n+1))+c_(n−1)(w_n−w_(n−1))]/w_n.
At the first endpoint take c_-1=0. This identity follows by direct expansion, and is exact on the original core. The positive comparison term in P tends to one: using w_(n±1)/w_n=(1±h/μ)^-1/2, the forward and backward products expand to a∞(±h μ/2+h²/8+O(μ^-1)), whose sum is a∞h²/4=1. Thus
    P_(ω,n)=1/4+ω μ_n²+O(μ_n^-1+ω).
Introduce the actual logarithmic mesh x_n=log μ_n, d_n=x_(n+1)−x_n. Then
    h w_n²/(d_n)→1,
    h c_n w_n w_(n+1) d_n→a∞h²=4.
This is the precise actual energy factor in logarithmic geometry, not a guessed differential operator. The transformed Hilbert norm times h is a quadrature for dx, and the kinetic form times h approaches 4∫|du/dx|². This explains the threshold 1/4, including the true fractional-ordering shift.

## 2. Uniform interpolation comparison on growing finite log intervals

Fix a large μ_* independent of ω. On every finite portion μ≥μ_* use endpoints with u=0 (Dirichlet). Let v(x) be its ordinary piecewise-linear interpolation of u_n at x_n. Write
    T=Σ d_n (|u_n|²+|u_(n+1)|²)/2
for the trapezoidal mass. Exactly,
    T=||v||²_(L²)+Σ d_n |u_(n+1)−u_n|²/6,
    ||v'||²=Σ |u_(n+1)−u_n|²/d_n.
These two identities follow by integrating the linear interpolants on each interval and hold also for complex sequences. Put d_max=sup_(μ≥μ_*) d_n, tending to zero as μ_*→∞. For any arbitrarily small η>0 choose μ_* sufficiently large so uniformly in every such interval, and small ω,
    (1−η)T≤ hΣ w_n²|u_n|²≤(1+η)T,
    4(1−η)||v'||²≤ hΣ c_n w_n w_(n+1)|Δu|²≤4(1+η)||v'||²,
    P_(ω,n)≥1/4−η+ω μ_n².
The norm comparison uses d_(n−1),d_n∼h/μ_n and the zero endpoints, so no endpoint quadrature discrepancy remains. Also T≤||v||²+d_max²||v'||²/6. Where μ≤√(δ/ω), we have P_(ω,n)≤1/4+δ+η.

These estimates compare exact finite-subspace eigenvalue counts uniformly even when the log interval becomes arbitrarily long. Indeed, on a subspace with original Rayleigh quotient ≤E and lower potential 1/4−η, all interpolants obey
    [4(1−η)−(E−1/4+η)(1+η)d_max²/6] ||v'||²
       ≤ (E−1/4+η)(1+η)||v||²
for E>1/4 and μ_* sufficiently large. Interpolation is injective on the discrete sequences. The continuous Dirichlet interval minmax then bounds the dimension by its ordinary Laplacian mode count below the ratio on the right, which tends to (E−1/4)/4 as η,d_max tend to zero.

For the complementary lower bound, take continuous Dirichlet sine subspaces of wavenumber ≤k on that log interval, any fixed k<√(E−1/4)/2. Sampling them at the original mesh and interpolating gives ||v'||≤||f'||≤k||f|| by Jensen applied to the average derivative on each cell. Also ||v−f||≤C d_max ||f'||≤C d_max k||f|| by the elementary cell first-derivative estimate, so for small mesh sampling is injective and ||v||≥(1−C d_max k)||f||. When the upper potential bound 1/4+δ+η holds, the actual form quotient of this whole sampled subspace is at most
    1/4+δ+η + 4(1+η)k²/[(1−η)(1−C d_max k)²].
For fixed strict k this is <E on choosing δ,η,d_max sufficiently small. The dimension is floor(L k/π) for log interval length L, up to one endpoint depending on equality; no constants grow with L. This proves the required discrete/continuum comparison without using a formal asymptotic eigenfunction or moving a continuum limit across an unknown spectral count.

## 3. Exact original near-horizon eigenvalue counting law

Let N_ω(E) count eigenvalues of the true original compact-resolvent A_ω not exceeding E. For an upper bound, cut a finite initial region μ<μ_* and a far boundary μ≈√(C/ω) with fixed C>E+2. In the exact transformed form this means deleting the joining positive kinetic links, each rank one at that fixed ω, so this can affect the count by only a fixed number through minmax. The small initial region contributes at most its fixed finite dimension. The far region has P_(ω,n)>E, so no eigenvalue ≤E there, since its remaining transformed kinetic form is nonnegative. The middle chain can be restricted to zero endpoint variables for counting at cost at most two by finite-codimension minmax. Its log length is
    L_ω^upper=(1/2)log(1/ω)+O_(C,μ_*)(1).
The interpolation upper bound just proved yields
    limsup_(ω↓0) N_ω(E)/log(1/ω)
       ≤ (1/(2π)) sqrt[(E−1/4+η)(1+η)/(4(1−η)−(E−1/4+η)(1+η)d_max²/6)].
Let μ_* tend to infinity, hence η,d_max→0. The right side becomes √(E−1/4)/(4π).

For the lower bound, restrict the *true original* form to trial sequences supported in the middle chain μ∈[μ_*,√(δ/ω)] with zero endpoint values. Since P≤1/4+δ+η there, the preceding sampled sine subspace of any fixed wavenumber k<√(E−1/4)/2 has actual form quotient <E after choosing a sufficiently fine tail and small fixed δ. The log length L_ω^lower=(1/2)log(1/ω)+O_(δ,μ_*)(1). Hence liminf of the same ratio is ≥ k/(2π), and taking k↑√(E−1/4)/2 gives the matching value. We have proved for each fixed original ε>0,ρ>0,
    lim_(ω↓0) N_ω(E)/log(1/ω)=√(E−1/4)/(4π), for every E>1/4.
For E≤1/4 the ratio tends to zero by monotonicity and letting a larger E↓1/4. The theorem is the true original discrete spectral level counting as the exterior horizon is approached. It does not assert a fixed-threshold offset-independent eigenvalue phase, and it allows a finite/slow subthreshold spectrum.

## 4. Actual exact exterior mass-shell sequence

Fix original nonzero integer D=k_j−k_(j−1), so E=D²≥1. The true constraint requires λ_j(ω)=E at fixed original ε. On every compact positive ω interval the forms A_ω have common domain, since they are the sum of a fixed nonnegative kinetic form and a positive multiplication potential scaled by ω. Their form norms are equivalent there; finite-core closure and minmax prove continuity of each ordered eigenvalue λ_j(ω). Further the exact potential lower bound μ/b²≥ρ²/2 proves strict growth
    λ_j(ω₂)≥λ_j(ω₁)+(ω₂−ω₁)ρ²/2 for ω₂>ω₁>0.
For sufficiently large j, λ_j(1)>D² because the true A_1 has compact resolvent. By the proved counting divergence at any fixed E' with 1/4<E'<D², λ_j(ω)<D² for sufficiently small ω>0. Continuity and strict monotonicity give a unique exact ω_j∈(0,1) for each sufficiently large j with λ_j(ω_j)=D². These tend to zero: at any fixed positive ω the eigenvalues diverge as j→∞. Using simple eigenvalues and indexing from one, N_(ω_j)(D²)=j. Substitute the original counting law to obtain
    log(1/ω_j)/j → 4π/√(D²−1/4).
The true ADM mass values at this vertex are
    M_j=(ℓ_Pl√k_j)/(2G) (1−ω_j).
They are positive exterior masses strictly below the horizon threshold at that radial label and accumulate toward it at a precise exponential logarithmic rate. This proves infinitely many actual original constraint solutions at fixed transverse offset for every integer nonzero radial jump, rather than assuming arbitrary real eigenvalue coverage. It does not assert matching every prescribed M, simultaneous conditions at every graph vertex, a complete group-averaged Hilbert measure, or absence of other sequences.

## Status

Finite Lean companion GOPExteriorHorizonSpectralAccumulation checks exact logarithmic kinetic coefficient, Hardy constant and physical mass-shell algebra. The actual unbounded Jacobi counting law and strict form spectral flow arguments are mathematical analytical results. No full Lean proof of infinite spectral asymptotics and no numerical fit.
