[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual small-spin geometry: a precomputable proper-time interval and an exact bounded-energy witness

**Result.** In the pure-geometric Wilson-ring to four-valent-corner channel of [the separate Pauli/ordering calculation](../phenomenology/han-liu-plaquette-pure-geometry.md), the original signed massless-scalar-plus-gravity Hamiltonian has an explicit transition time and probability bound at fixed nonzero ℏ. There is no undetermined second moment of the source, no compressed two-level evolution, and no preassigned self-adjoint boundary condition beyond agreeing with its algebraic core. A marked joint geometric probability can change even for pure states with **exactly identical full energy probability measures inside one computable bounded spectral window**. This is not a statement at a single energy eigenvalue.

Use [Han–Liu, arXiv:2101.07659v1](https://arxiv.org/pdf/2101.07659v1), (2.26), (2.30)–(2.32), (2.55)–(2.68). The graph is a cubic periodic lattice of N³ sites, N≥5. Write l=ℓ_P²=κℏ, a>0 for the length unit, β≠0. Set the physical cosmological and scalar potential terms to zero, not the kinetic or gradient terms. The product scalar vector η is a centered independent real Gaussian with each coordinate variance σ²>0. A=s⊗η and F=t⊗η are the normalized input and target from the cited finite-spin calculation. Write M,N' for the positive-area projectors on two opposite edges, or instead the positive-volume projector at the corner and the positive-area projector on a nonincident edge. They commute, kill A, and fix F.

## 1. Physical first-action bound, with no unknown norm

The number J=19/2 bounds every intermediate edge spin in **one** evaluation of H or the reversed word from H† on either input. A fundamental holonomy changes an edge spin by at most 1/2; left and right angular momenta, their combinations, their spectral powers and vertex volume preserve edge spins. An elementary plaquette has four holonomy letters; the outside h[h⁻¹,V] adds at most two. The global K, being proportional to a commutator of the Euclidean sum with total volume, has at most six in any expanded monomial. Each h[h⁻¹,K] has at most eight. The Lorentzian product has at most 8+8+2=18, and the inverse-volume triple has at most six. The initial and final largest spin is 1/2. The bound concerns per-edge spin along a word, not a spectral cutoff on H.

Define these positive numbers (the sizes need not approximate the actual dynamics):
```
V = √6 (|β| l J/2)^(3/2)             X = l J/(2a²)
E = 384 V/(|β|κl)
K = 2·125·27 E V/(ℏ β²)
L = 12288 K² V/[κ (|β| l)³]
D = 884736 V/[l³ |β|³]
B = N³ { E+(1+β²)L + √3 D [ℏ²/(8σ²)+27 a⁴ β² X² σ²] } .
```
Then both ||HA|| and ||HF|| are ≤ B. This B is independent of which self-adjoint extension was chosen.

Details of the first-action estimate:

* Unnormalized fundamental angular derivatives from (2.30) have component norm at most 2J, also at an incoming end by the exact left derivative. Thus each half-difference in the first line of (2.61) is at most 2J. Six signed products give ||Q_v||≤6(|β| l J/2)³ and ||V_v||≤V. Each X from (2.68) is bounded by X. The bound for volume remains valid with open fundamental matrix indices.
* A fundamental multiplication matrix is unitary; its partial trace has norm ≤2 times the matrix norm. There are 6·8 signed nonzero index/direction terms in (2.57) and (2.59). With one commutator this gives E for each Euclidean vertex source. In [Σ C_E,u,Σ V_w], each C_E,u uses only edges with both endpoints within lattice ℓ∞ distance 1 of u; hence only ≤27 choices w can contribute. The resulting pair operator uses edges within distance 2 of u. In a subsequent [h_e⁻¹,K_global] for an edge based at v, only ≤5³=125 centers u may contribute: v must be an endpoint of a support edge. Consequently that actual localized open commutator is bounded by 2K, regardless of N. The two such commutators and one regular volume commutator, plus trace/sums/prefactor, give L. Reversing the word uses the identical absolute bound. Applying norm estimates to subwords here always counts all right-hand holonomy shifts first; J is valid on every intermediate state of the single full word, not a blanket operator bound on unbounded spin space.
* Each Q_(1/3) in (2.64) has norm ≤2 V^(1/3). Equation (2.65) gives D=(18·64)·48·2·8 V/(l³|β|³). For the kinetic term, ||π_v²η||=√3 ℏ²/(4σ²). For an edge difference d=φ_w−φ_v the variance is 2σ²; Gaussian fourth moments give ||d d'η||≤2√3σ² for any two such differences at v, without assuming they are independent. (2.66) contains at most 8·9·3=216 gradient summands per site, with coefficient a⁴β²/16; this gives the factor 27 in B. Taking half the sum with the actual adjoint costs no extra factor. Thus B includes all scalar and Lorentzian contributions even though neither can directly connect A with F.

The absolute direct core element is independently determined. In the normalization of the cited Pauli calculation, put
```
r=(105·76^(1/4)/19−3·12^(1/4))/12,    v=(|β|l/8)^(3/2),
m=4√3 v r/(|β|κl).
```
Indeed the one surviving oriented Euclidean trace has coefficient 2/(|β|κl), followed by the symmetric half. The input open column has norm √3, the difference of the two normal-shifted volumes contributes 2vr, and the two diagonal column contractions have equal value. The half-spin Pauli conversion v follows directly from the three half-differences in (2.61). Thus |⟨F,HA⟩|=m; all conclusions also work with any smaller certified positive m. The inequalities 76^(1/4)>5/2 and 12^(1/4)<2 already give r>1/2.

## 2. Real-time and retarded readouts

Let U(t)=exp(−itH/ℏ). For orthogonal unit vectors x,y∈Dom H and real u=t/ℏ, the mixed spectral measure and |exp(−iz)−1+iz|≤z²/2 give
```
|⟨y,U(t)x⟩+iu⟨y,Hx⟩| ≤ u² ||Hy|| ||Hx||/2.
```
This follows by factoring the remainder as u² H g(uH) H with bounded |g|≤1/2, in the quadratic-form sense. No x∈Dom H² hypothesis is needed. At τ=ℏ m/B²,
```
|⟨F,U(τ)A⟩| ≥ d := m²/(2B²);
Prob_A,τ(M=1,N'=1) ≥ d².
```
For the retarded cross measurement, use MA=0, MF=F, N'A=0, N'F=F. In ⟨U(t)F,M U(t)A⟩, split both evolved vectors into their original vectors plus increments. The term with F on the left is ⟨F,U(t)A⟩; the remaining term is bounded by u² ||HF|| ||HA|| because ||(U−1)x||≤|u| ||Hx||. Hence
```
|⟨F,[U(t)† M U(t),N']A⟩| ≥ |u|m−3u² B²/2.
```
At τ/3 this is ≥ m²/(6B²). This is the actual true-source Heisenberg retarded response at a time fixed from unperturbed data, not a bound conditional on unseen H² norms.

## 3. An energy-resolved finite-quantum witness

Take Λ=16 B³/m², Q=1_[-Λ,Λ](H), and A_Q=QA/||QA||. Spectral Chebyshev gives ||(1−Q)A||≤B/Λ and ||A_Q−A||≤2B/Λ≤d/4. For the genuine joint sharp geometric event P=MN', P A=0 and P F=F. Therefore
```
||P A_Q|| ≤ d/4,                    ||P U(τ) A_Q|| ≥ 3d/4.
```
The two normalized states A_Q and U(τ)A_Q have EXACTLY the same full spectral measure of H, both supported in [−Λ,Λ], but the joint marked probability increases by at least d²/2. No measurement is inserted in the intervening evolution. The construction shows finite-band, finite-ℏ dynamics without a semiclassical limit, not that this window is narrow or that monochromatic normal states evolve.

For scale only: setting N=5 and a=κ=ℏ=β=σ=1, the rigorous coarse bounds m>1/10, B<10²⁷ already permit τ=10⁻⁵⁵ and probability ≥1/(4·10¹¹²). These numbers are **lower certificates, not predicted rates or useful experimental sensitivities**. The sharper algebraic recipe is still deliberately worst-case; it does not constrain macroscopic speed, vacuum time or large-N signal strength.

**Formal scope.** The companion core Lean certificate covers the exact source-word holonomy count, finite cubical support sizes, coefficients and a rational unit-parameter certificate. The mixed spectral argument and the comparison of the true Gaussian/source to the constants are analytic. No full-project rebuild is needed.
