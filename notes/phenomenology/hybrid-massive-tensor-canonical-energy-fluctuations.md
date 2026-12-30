[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual original massive hybrid tensor canonical energy on a regular finite slice: finite mean, exact energy balance and sharp Jost-state fluctuations

Use the same genuine standard LQC quadratic-inflaton background and original hybrid effective tensor wave equation from the preceding massive tensor results. In particular its smooth canonical equation
```
μ_k''+(k²+s_t(η))μ_k=0
```
has the actual source potential and two true TT physical polarizations. The preceding one-tail stationary theorem (hybrid-massive-tensor-local-adiabatic-state.md) proved that on every compact finite conformal interval the genuine incoming Jost state has relative to a propagated all-order local adiabatic state
```
|β_(L,ad)(k)|² ~ C_- k^-9/2,     C_-=(π/24)m^(3/2)a_-^(9/2)>0,
```
and the future Jost state likewise C_+. These are the actual massive material-tail coefficients, not an ansatz for arbitrary states. Here derive their physical consequences for the **actual canonical tensor Hamiltonian** at a finite regular slice, including its positive high-mode energy probability law. This is a canonical effective perturbation energy diagnostic associated with the actual wave Hamiltonian. It is not asserted to be a covariantly renormalized gravitational stress tensor in the original microscopic theory or an equation of self-consistent background backreaction.

## 1. Exact instantaneous oscillator relative to the actual all-order reference

On a compact regular conformal interval the true s_t and its derivatives are bounded. For each sufficiently high actual spatial frequency k set Ω_k=(k²+s_t)^(1/2)>0. The actual canonical mode Hamiltonian (one original real polarization oscillator) is
```
H_k(η)=(p_k²+Ω_k² μ_k²)/2
      = Ω_k(d_k†d_k+1/2),
d_k=(sqrt(Ω_k) μ_k+i p_k/sqrt(Ω_k))/sqrt(2),
p_k=μ_k'.
```
There is no approximation in this instantaneous high-mode diagonalization of the specified canonical energy observable. The few remaining low modes may have Ω_k²≤0; keep their true real quadratic operators separately, rather than call them positive oscillators. They have finite form expectations and all polynomial moments in their actual finite-mode Gaussian states.

Let u_k be the exact normalized mode of a chosen genuine propagated all-order local adiabatic reference state on this interval. It has all-order symbol Cauchy data
```
u_k=(2W_k)^−1/2 exp(−iθ_k)+O(k^-∞),
u_k'=[−iW_k−W_k'/(2W_k)]u_k+O(k^-∞),
W_k=k+s_t/(2k)+O(k^-3), W_k'=O(k^-1),
```
with the actual defining WKB equation and all derivatives established in the preceding state proof. The notation O(k^-∞) refers to the actual propagated Cauchy symbol error on finite intervals, not replacing its exact evolution by the WKB evolution. In particular Ω_k−W_k=O(k^-3), W_k'/W_k=O(k^-2). If c_k annihilates this reference state, substitute μ=u c+conj(u)c† and p=u'c+conj(u')c† into the exact d_k. Its negative Bogoliubov coefficient is
```
β_(inst,ad)= (exp(iθ_k)/2)
 [ sqrt(Ω_k/W_k)−sqrt(W_k/Ω_k)
     − i (W_k'/(2W_k))/sqrt(Ω_k W_k)] + O(k^-∞).
```
The root ratio difference is O(k^-4), and the last term O(k^-3). Hence β_(inst,ad)=O(k^-3), uniformly on compact finite time intervals. In the original compact T³ mode counting this is Hilbert-Schmidt, so the genuine instantaneous high-mode Fock representation at every such slice is unitarily equivalent to the actual reference representation.

Composition of the exact one-mode Bogoliubov maps between Jost/reference and instantaneous/reference gives the actual incoming Jost occupation in these instantaneous oscillators:
```
N_{L,k}=|β_(inst,L)(k)|² ~ C_- k^-9/2 .
```
Indeed the second map has α of modulus 1+O(k^-6), β=O(k^-3)=o(k^-9/4), while the first has |α|=1+O(k^-9/2) and the proved nonzero one-tail |β|~sqrt(C_-)k^-9/4. The harmless phases do not affect the leading absolute square. The coefficient C_- is the same at every fixed slice, and the asymptotic is uniform on compact finite time ranges because the relative Bogoliubov coefficients of two exact propagated states are constant in time, while the instantaneous-basis correction above is uniform. The future result follows with C_+.

## 2. Actual finite mean energy and exact time balance relative to a genuine local reference

On the compact torus remove the actual instantaneous zero point per positive high-frequency oscillator, defining
```
H_hi^inst(η)=Σ_(k>K, real modes, pol) Ω_k d_k†d_k.
```
This is a true nonnegative self-adjoint number-diagonal operator in the instantaneous Fock representation, with its ordinary maximal spectral domain and a dense finite-occupation core. It acts in the original local reference Hilbert space by the exact Fock unitary just established. No background or mode truncation remains in this high-mode energy (the finite low oscillators are accounted for separately). In the chosen all-order adiabatic reference its mean is finite, because N_(ad,inst)=O(k^-6) and Ω_k∼k; in the Jost state its mean is also finite because N_{L,k}=O(k^-9/2) and the three-dimensional shell counting grows as k². Thus the true physical high-frequency energy mean difference between them is absolutely convergent. Add the separately finite true low-mode canonical Hamiltonian means.

Equivalently one may subtract the all-order reference's exact expectation for the full canonical Hamiltonian mode by mode rather than the instantaneous zero point, obtaining the same finite state difference. The difference between these prescriptions on the high modes is exactly the finite scalar Σ Ω_k N_(ad,inst). This is an actual state-dependent canonical-energy comparison, not a proposed subtraction for the entire stress tensor.

To prove the exact time dependence, define on the actual full mode wave evolution the canonical-energy difference
```
ΔH(η)=Σ_k [⟨H_k(η)⟩_L − ⟨H_k(η)⟩_ad] .
```
Both states solve the original exact smooth time-dependent tensor equation. The finite-mode energy identity is
```
d⟨H_k⟩/dη = (s_t'/2) ⟨μ_k²⟩
```
by the true Hamilton equations or direct differentiation of (|u'|²+(k²+s_t)|u|²)/2. The local reference covariance and its exact Jost Bogoliubov relation give
```
|⟨μ_k²⟩_L−⟨μ_k²⟩_ad|
 ≤ 2|u_k|² [N_k+√(N_k(N_k+1))]
 = O(k^-13/4)
```
uniformly on any compact interval, since |u_k|²=O(k^-1) and N_k=O(k^-9/2). The actual lattice sum of k^-13/4 converges in three dimensions. Therefore the derivatives of the finite-cutoff energy differences converge uniformly on compact intervals; the energy difference itself converges there (the preceding mean estimates are uniform as well). Termwise differentiation is justified and gives the exact original canonical energy balance
```
ΔH'(η)=(s_t'(η)/2) Σ_k [⟨μ_k²⟩_L−⟨μ_k²⟩_ad] .
```
The series is absolutely and locally uniformly convergent, even though the full Jost state is not Hadamard. This is a well-defined finite canonical-energy transfer with the actual given time-dependent potential and no deletion of oscillatory anomalous correlations. It does not state that every local gravitational stress component or local Wick product exists in that non-Hadamard state.

## 3. Sharp variance growth of the actual instantaneous positive energy in the Jost state

Each real polarization mode of the actual incoming Jost state, expressed in the instantaneous Fock representation, is an ordinary independent pure squeezed oscillator with no displacement. For one mode with mean N the occupation generating function is
```
E z^(d†d) = (1+N−N z²)^−1/2,
Var(d†d)=2N(N+1),
P(nonzero occupation)=1−(1+N)^−1/2 .
```
These follow directly from the exact even squeezed-vacuum expansion, or from the normalized one-mode Gaussian Wick contractions. The actual tensor dynamics does not mix distinct real modes or polarizations and has equal sine/cos partners, so on the compact model the occupation measures of all these oscillators are independent in this vacuum. We count the two real harmonics for each positive representative as the full nonzero Z³ lattice for each physical TT polarization. This avoids any extra factor from treating ±n and the two real partners simultaneously. Let l₀ be the spatial coordinate period, and let d_T=2 be the number of TT physical polarizations. The true frequency counting constant is
```
# {real physical modes with k≤Λ}
 = d_T l₀³ Λ³/(6π²)+O(Λ²+1),
D_T=d_T l₀³/(2π²).
```
The sharp positive energy variance at cutoff k≤Λ in the Jost state is therefore
```
Var H_(hi,Λ)^inst
 = Σ_(K<k≤Λ) 2 Ω_k² N_{L,k}(1+N_{L,k})
 ~ 2 C_- Σ_(K<k≤Λ) k^-5/2
 ~ 4 C_- D_T √Λ .
```
For d_T=2 this coefficient is exactly l₀³ m^(3/2) a_-^(9/2)/(6π). The leading power comes from the same actual one-tail stationary coefficient, not from an arbitrary UV ansatz. The shell asymptotics use elementary cubic lattice counting and partial summation; the o(1) relative coefficient errors can be absorbed uniformly beyond a sufficiently high fixed threshold. The all-order adiabatic reference instead has Var H_hi^inst finite, since N_(ad,inst)=O(k^-6) implies each variance O(k^-4), summable with the same counting.

The Jost state belongs to the finite-mean quadratic-form domain of the actual nonnegative H_hi^inst (mean computed above), but not to its operator domain, which would require a finite second energy moment. Subtracting a c-number mean or the finite reference zero-point difference leaves this variance conclusion unchanged. This is a genuine positive energy fluctuation effect for the actual canonical wave Hamiltonian and normal Jost Fock vector. It explains a concrete physical distinction stronger than just finite total particle and energy, without identifying this diagnostic with the full quantum gravitational stress fluctuation.

## 4. Exact positive energy distribution tail: exponent 3/2 and coefficient

The whole high-mode number-diagonal energy H_hi^inst has a finite random value in its original Jost vector's spectral measure: total expected number Σ N_{L,k}<∞, so the number of occupied oscillator modes is finite almost surely. The probability of a high oscillator excitation is
```
p_k=1−(1+N_{L,k})^-1/2 ~ (C_-/2) k^-9/2 .
```
When excited, its minimal energy deposit is 2Ω_k. Define X_k=Ω_k n_k≥0 for the actual independent even occupation n_k. For high k with Ω_k>E/2, any such deposit exceeds E. Since Ω_k=k+O(k^-1) and the genuine cubic count gives tails of k^-9/2, one obtains
```
Σ_(Ω_k>E/2) p_k
 ~ (C_- D_T/3)(E/2)^(-3/2).
```
For completeness, the subset near the threshold where k and Ω_k ordering differ has width O(E^-1); using two frequency bounds E/2±C/E and the same lattice tail asymptotics gives the same leading coefficient. Multiquanta events below threshold contribute lower order. To see this precisely, the even squeezed geometric factor q_k=N_{L,k}/(1+N_{L,k}) obeys q_k≤C k^-9/2 and q_k≤1/2 for all sufficiently high k. For Ω_k≤E/2 but Ω_k≥√E, at least two pairs would be necessary, so the summed probabilities are O(Σ_(k≥c√E)k^-9)=O(E^-3). For Ω_k<√E at least c√E pairs would be needed, giving exponentially small contribution after O(E^(3/2)) lattice modes (fixed finitely many exceptional positive modes have their own q<1). Accordingly
```
S(E):=Σ_k P(X_k>E) ~ c_* E^-3/2,
c_* = (2^(3/2)/3) C_- D_T .
```
A uniform bound S(x)≤C x^-3/2 for x≥1 follows as well by expanding over number of pairs j≥1: q_k^j≤2^(-(j-1)) C k^-9/2 for the high modes, and the actual lattice tail above k>c x/j is O((x/j)^-3/2) (for x/j small the fixed high threshold controls it). Sum 2^-j j^(3/2); finite exceptional oscillators have exponentially decreasing tails.

Let K_occ be the total number of occupied high modes. Since Σ p_k<∞, independence yields finite E exp(K_occ). For any fixed 0<δ<1/2, choose an integer L=O(log E) sufficiently large that P(K_occ>L)=O(E^-3). If total energy Σ X_k>E while each X_k≤(1−δ)E and K_occ≤L, there must be two distinct contributions ≥δ E/L (one at least E/L, and the remainder's sum at least δE). By independence their probability is at most S(δ E/L)²/2=O((log E)^3/E³)=o(E^-3/2). The lower bound from the maximum individual contribution is S(E)−S(E)²/2. Thus
```
S(E)−S(E)²/2 ≤ P(H_hi^inst>E) ≤ S((1−δ)E)+o(E^-3/2).
```
Taking E→∞ and δ↓0 proves the actual positive energy spectral tail
```
lim_(E→∞) E^(3/2) P_L(H_hi^inst>E) = c_*
  = (2^(3/2)/3)(π/24)m^(3/2)a_-^(9/2)D_T .
```
This has finite mean and infinite variance, consistent with the direct sharp fluctuation calculation. It is the exact leading coefficient of the whole original canonical high-mode energy, not just a sum-of-mode moments. Including a finite number of genuine low-mode canonical terms or the finite reference mean subtraction does not change its leading positive tail: those low terms have all finite moments in the finite-dimensional Gaussian state (their finite quadratic operators on each Gaussian give finite powers by the usual Schwartz oscillator graph), and are independent of the high-mode state; use a probability split at |X_low|≤δE, the arbitrarily fast Markov tail for the complement, then δ↓0. No positive low-mode approximation is needed for this statement.

## Scope

The true original massive hybrid tensor wave on its smooth effective background permits a genuine local canonical energy comparison even for the conventional Jost state: finite absolute mean difference, C¹ exact energy balance, a precise positive high-energy distribution tail of exponent 3/2, and sharp divergent variance √Λ. An actual all-order local adiabatic state has finite high-energy variance. These results retain both physical tensor polarizations and the original compact torus mode counting, and hold at each finite regular slice of the genuine massive trajectory, including one with an IR-resonant mass. They are not statements about a unique physical initial vacuum, nonperturbative gravitational stress tensor, interacting backreaction, or infinite-volume unitarity. The exact finite-time canonical energy prescription and its fluctuation law are distinguished from those further problems.

Lean checks finite instantaneous mixing/coefficient normalizations, canonical energy differentiation, squeezed occupation moment identities and tail exponent constants. The actual infinite-mode Fock state, lattice sums, spectral tail and energy balance convergence are transparent analytical arguments above.
