[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual all-mode hybrid Gowdy scheme-A physical-clock large-volume propagation

Use the exact original scheme-A operator K_S of notes/canonical-gowdy-hybrid-constraint.md (source arXiv:1005.5654, original volume, inverse triad and all inhomogeneous Fock modes), with fixed nonzero transverse S. That note established the true all-mode modified volume channels W_± using the exact Jacobi comparison J with diagonal c_S and hopping a sqrt((n+1)(n+epsilon)), a=6κ>0, epsilon∈(0,2]. This result passes from constraint lapse evolution to the *actual regular physical transverse clock* H=√(-2γ² K_S) on the negative spectral sector, and calculates the probability law of logarithmic volume growth there. It does not assume complete scattering channels. There is also an exact finite-velocity bound for the entire regular physical band irrespective of scattering.

## 1. All regular physical states: uniform finite logarithmic-volume speed

Write X_n=log(n+1), and X_R=min(X,R), R>0. The original K_S off-diagonal coefficient is a_n=an+O(1), with bounded a_n/(n+1), not the reference hopping. Its diagonal all-mode Fock part commutes with every bounded function of n. Thus on the actual finite-support core, [K_S,X_R] is a sum of two weighted shifts with weights a_n(X_R(n+1)-X_R(n)), uniformly bounded. Since X_R preserves the K_S graph domain (use the core, bounded commutator and closure), this is the true bounded commutator, with norm at most C_S=2 sup_n a_n/(n+1). The same estimate holds for every L-Lipschitz function of X clipped to finite bounds, multiplying C_S by L.

Let P=1_I(K_S) with compact I=[-E2,-E1], E1>0. The regular physical Hilbert identification of the preceding rigging packet makes P H the original physical single-sign spectral sector. Put H_P=√(-2γ² K_S)|_P, invertible with lower bound h_min=√(2γ²E1)>0. For Q_R=P X_R P use the exact identity on this bounded spectral sector:
```
H_P [H_P,Q_R]+[H_P,Q_R] H_P = [H_P²,Q_R]
                               = -2γ² P[K_S,X_R]P.
```
The Sylvester equation has unique bounded solution: for bounded V and B≥h_min,
BX+XB=V gives X=∫_0∞ e^-tB V e^-tB dt (differentiate, use exponential norm bound; same integral proves uniqueness). It follows
```
||[H_P,Q_R]|| ≤ γ² C_S/h_min.
```
Therefore under the exact physical clock unitary on either sign, the change of 〈X_R〉 is bounded in modulus by γ²C_S |T|/h_min, uniformly in R. Passing R→∞ by monotone convergence preserves finite initial logarithmic-volume expectation for every T. The same Lipschitz estimate for bounded clipped functions of X yields a Wasserstein-1 distance bound between the actual volume probability distributions at different physical clock times: W1(μ_T, μ_0)≤γ² C_S |T|/h_min. Indeed test functions of X can be clipped and approximated by bounded Lipschitz functions with the same Lipschitz constant; finite first moments were proved first. The measurement is the original volume spectral distribution on the actual representative P H, hence its physical effect is the compression of the original volume projector. This is a sharp-type causal control in logarithmic volume, not a claim of strict finite propagation in physical geometric space.

## 2. Actual modified full constraint channels pass to the nonlinear physical generator

The exact Cook estimates of the canonical note are stronger than mere existence of W_±. For each finite occupation vector nu and reference cyclic volume state δ0, let D_± be the diagonal number/volume phase modifier of that note (unitary, preserving the original volume probability and each occupation). The actual residual (K_S D_±−D_± J)e^-isJ(δ0⊗nu) decays exponentially in |s| as s→±∞: the weights there are O(n^-1/3), O(n^-2/3), and the exceptional term O((1−|tanh(as)|)(n+1)^(2/3)); each has exponential bound on the negative-binomial reference packet, including its logarithmic factors. Hence the Cook tail gives
```
||(W_±−D_±) e^-isJ(δ0⊗nu)|| ≤ C_nu exp(−c_nu |s|),  ±s≥1.
```
This is a true estimate of the two identification maps in the actual full model. The intertwining W_± J=K_S W_± is exact, so it also intertwines any bounded Borel function of energy.

Let F(E)=√(-2γ² E), E<0, and u=f(J)δ0⊗nu with f smooth compactly supported inside I. Here F'=-γ²/F<0 and bounded away from zero on that support. The physical positive-frequency clock evolution on this channel is W_σ exp(-i T F(J))u. Use Fourier representation
```
exp(-i T F(J)) f(J)δ0 = ∫_R b_T(s)e^-isJ δ0 ds,
b_T(s)=(1/(2π))∫ e^{i s E-i T F(E)} f(E) dE.
```
For T→+∞ choose σ=−. Let d<min |F'| on support. On s≥−dT, the phase derivative in E is separated from zero by c(T+|s|); repeated integration by parts yields |b_T(s)|≤C_N(1+T+|s|)^(-N) (all higher F derivatives are bounded on this compact support). Thus this half-line's integral of |b_T| tends to zero. On the remaining s<−dT, the Cook tail is exp(−c dT). The entire L1 norm of b_T is O(1+T) by Cauchy–Schwarz with weight (1+s²)^-1 and Plancherel on f(E)exp(-iTF(E)), whose E derivative is O(1+T) in L². Hence
```
||W_- exp(-i T F(J))u − D_- exp(-i T F(J))u|| → 0  (T→+∞).
```
For T→−∞ the same argument with signs reversed gives W_+ and D_+. Opposite physical clock-sign branches reverse these time orientations. This uses the established exact residual, not an assumed general invariance principle for arbitrary wave operators. The norm convergence implies all bounded volume/occupation effects agree asymptotically with the corresponding reference evolution because D_± is diagonal in both. Finite compact energy superpositions and finite occupations are dense in the stated channel; boundedness extends norm comparison to all such channel states.

## 3. Exact reference spectral asymptotic and normalization

Let λ0=epsilon/2 and x=(E-c_S)/(2a). The normalized spectral polynomials p_n(E) of J are generated before normalization by
```
Σ P_n(x) z^n=(1-i z)^(-λ0+i x)(1+i z)^(-λ0-i x),
p_n=√(n!/(epsilon)_n) P_n.
```
This follows directly by differentiating the generating function: (1+z²)G'=(2x−epsilon z)G. Equating coefficients yields
(n+1)P_(n+1)=2xP_n−(n+epsilon−1)P_(n−1), P_0=1, which after normalization is exactly the prescribed real Jacobi eigenvector recurrence (with the physical shift c_S). Its vacuum spectral density from the previous reference Fourier/Beta computation is
ρ(E)=2^(epsilon−2)|Γ(λ0+i x)|²/(π a Γ(epsilon)).

Expanding at the two boundary singularities z=−i,+i gives uniformly for E in compact intervals
```
p_n(E)= n^(-1/2) [i^n A_-(E) e^(-i x log n)
                        +(-i)^n A_+(E) e^(i x log n)]
        + O(n^(-3/2)),
A_- = √Γ(epsilon) 2^(-λ0-i x)/Γ(λ0-i x),  A_+=conj(A_-).
```
For completeness, subtract from G its two leading singular functions (replace the nonsingular factor at each boundary point by its value there). The residual on the unit circle away from ±i is smooth, and near either point its derivatives through second order are bounded by C_j |θ|^(1−λ0−j), plus smooth terms. Since 0<λ0≤1, its coefficients are O(n^(λ0−2)): integrate the near |θ|≤1/n region directly and twice by parts on the complement with a smooth dyadic partition (the second derivative integral starting at 1/n is O(n^λ0)). This also applies at λ0=1 after subtraction, where the residual is bounded. Radial approach gives the same Fourier coefficients by dominated convergence for the residual. The subtracted powers have exact coefficients (λ0±ix)_n/n!, whose uniform Stirling ratio is n^(λ0±ix−1)/Γ(λ0±ix)(1+O(n^-1)). Multiply by √Γ(epsilon) n^((1−epsilon)/2)(1+O(n^-1)) to obtain the asserted expansion. The exact numerical mass balance is
```
|A_±(E)|² ρ(E)=1/(4πa).
```
No amplitude normalization is inferred from a flux proportionality guess.

## 4. Actual physical probability law of log-volume velocity

Use positive T and the reference state exp(-i T F(J))f(J)δ0. The asymptotic branch with (-i)^n and exponent +i x log n is nonstationary: its E phase derivative is log n/(2a)−T F'(E)≥c(T+log n), so its ℓ² contribution tends to zero by integration by parts and summing (1/n)(T+log n)^(-2N). The O(n^-3/2) remainder has arbitrarily small squared tails uniformly in T; each fixed-n component tends to zero by nonstationary integration. Thus in ℓ² norm the state differs by o(1) from i^n n^-1/2 Q_T(log n/(2a)) for n≥1, where
```
Q_T(y)=∫ ρ(E)A_-(E) f(E) exp[-i T F(E)-i (E-c_S)y] dE.
```
Its uniform pointwise bound and y-derivative bound follow from compact support, independently of T. For each bounded Lipschitz test H of log(n+1)/T the discrete probability sum for this branch differs by o(1) from
2a∫_0∞ |Q_T(y)|² H(2a y/T) dy.
Indeed for n≥N, y_(n+1)−y_n=1/(2an)+O(n^-2). Uniform derivative and amplitude bounds control total quadrature error by C/N, including the replacement of log(n+1) by log n; the finitely many small n and corresponding bounded y interval vanish as T→∞ by nonstationarity.

On the full y-line set g(E)=ρ(E)A_-(E) f(E). The probability measure |Q_T(y)|² dy/(2π) has total ||g||² by Plancherel; the harmless factor exp(i c_S y) does not change it. The characteristic function of y/T is the exact Fourier shift pairing
```
∫ conjugate(g(E)) g(E+ξ/T)
       exp[-i T(F(E+ξ/T)−F(E))] dE,
```
which converges by compactness and dominated convergence to ∫ |g(E)|² exp[-i ξ F'(E)] dE. Consequently the limiting y/T measure is the spectral measure pushed forward by −F'(E)>0. The negative y half-line has vanishing mass by this weak limit (or the same nonstationary estimate), so restricting to y≥0 introduces no missing weight. Using the exact normalization from §3 and the factor 4πa from the logarithmic lattice and Fourier measures, the limit for the original discrete volume distribution is
```
lim_(T→∞) ∑_n |ψ_n(T)|² H(log(n+1)/T)
   = ∫_I ρ(E)|f(E)|² H( 2a γ² /√(-2γ² E) ) dE.
```
The physical velocity is a positive function of the exact constraint energy, not one universal number for all superpositions. It is the derivative of the true nonlinear clock dispersion times the large-volume comparison speed 2a. The derivation uses exact Jacobi spectral asymptotics rather than a classical trajectory ansatz.

Finally the actual all-mode norm comparison of §2 transports this probability law directly into W_- channel physical states as T→+∞ (and W_+ at negative T, with |T|). D_± preserves the volume and occupation effects, so finite asymptotic inhomogeneous occupation vectors have the same calculated limiting geometry law in the true interacting model. In particular these original exact regular physical states pass to large volume with a well-defined nonzero logarithmic velocity distribution. Combine disjoint energy/occupation superpositions by orthogonality and density. This does not imply one given state lies in both wave channels, prove scattering completeness, or identify the clock conjugate to D with proper time. On compact S intervals the conclusions hold fibrewise and extend to the direct integral by dominated convergence.

Lean scope: SchemeAGowdyRelationalVolumeVelocity.lean checks the differentiated clock dispersion, velocity, exact Jacobi recurrence algebra, spectral amplitude mass cancellation and phase secant. The full graph-domain commutator/Sylvester argument, Fourier/Cook calculation, generating function asymptotics and distributional physical propagation are analytic proofs.
