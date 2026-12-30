[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid tensor: positive full infrared-regular state minimizing both true asymptotic occupations

Use the exact original massive hybrid effective tensor propagation, its true real massive homogeneous background, and the preceding complete infrared threshold result (hybrid-massive-tensor-global-ir.md) and actual resonance realization. The original incoming and outgoing Jost solutions have genuine low-frequency divergent zero-mode amplitudes; earlier work obtained a maximal safe physical TT subalgebra for those particular vacua. Here construct instead an explicit positive **full** continuum physical state with regular finite local covariance at every finite slice (locally integrable in the resonant case), optimally balanced between the two actual asymptotic number observables. A suitable all-order local ultraviolet state replaces the high-frequency part. The generic nonresonant theory still cannot have finite particle density at both ends, but this actual state has finite *energy* density at both; at a true resonance both particle and energy densities are finite. These are density statements on the continuum, not an assertion of global infinite-volume Fock unitarity or a unique microscopic physical vacuum.

## 1. True original mode covariances and an exact positive optimization

For each nonzero k use the actual canonical real oscillator variables Z=(μ,p_μ) of an original physical TT polarization, with p_μ=μ'. The two exact positive incoming and outgoing Jost modes, denoted u_L,u_R with W(u,conj u)=i, give centered pure real covariance matrices at any finite slice
```
V_X = Re[(u_X,u'_X)^T (conj u_X,conj u'_X)],   X=L,R.
```
They are positive definite and det V_X=1/4 by the ordinary canonical uncertainty normalization. They are transported by the true massive source finite-time real symplectic transfer. Let β(k) be the actual in/out Bogoliubov mixing; write cosh r=√(1+|β|²), r≥0.

For any centered valid oscillator covariance V (positive, det V≥1/4), the actual expected in/out occupations satisfy
```
N_X(V)=[tr(V_X^-1 V)−2]/4 .
```
A possible nonzero first moment contributes an additional nonnegative occupation and does not lower the bounds below. This identity follows by bringing the chosen canonical pure covariance V_X to I/2 by a real symplectic transformation, where N=(⟨q²+p²⟩−1)/2. In particular
```
tr(V_L^-1 V_R)=2+4|β|²,
det(V_L+V_R)=1+|β|²=cosh² r.
```
To check the second formula without assuming V_L,V_R commute, use the exact two-dimensional determinant sum identity
    det(X+Y)=det X+det Y+tr(adj X Y)
and adj V_L=(1/4)V_L^-1. Thus it is a symplectic-invariant expression of the actual source scattering, not a choice of quadrature axes.

Let P=V_L+V_R. The exact sum-number coefficient matrix is G=V_L^-1+V_R^-1=4 adj P, since adjugation is linear for 2×2 matrices at this order. For positive G,V, tr(GV)≥2√det(GV) by the two positive eigenvalues of G^(1/2)V G^(1/2). As det V≥1/4, this gives
```
N_L(V)+N_R(V) ≥ √det P−1 = cosh r−1 .
```
Equality is attained precisely for the centered pure covariance V proportional to G^-1 with det V=1/4. This is the positive explicit balanced state
```
V_bal = (V_L+V_R)/(2√det(V_L+V_R)).
```
It has det 1/4 and minimizes the sum, with equal occupations
```
N_L(V_bal)=N_R(V_bal)= [√(1+|β|²)−1]/2 .
```
For example calculate tr(V_L^-1 V_bal)=(2+2+4|β|²)/(2√(1+|β|²))=2√(1+|β|²); the right equality is symmetric. No incoming/outgoing phase convention enters the midpoint, as it uses the actual real covariance matrices. Since both V_L,V_R solve the true symplectic transport and det P is invariant under simultaneous determinant-one congruence, V_bal has exactly the same transported solution covariance at every finite time. Thus choosing it at one finite slice fixes one genuine state in the actual dynamics, not independent instantaneous prescriptions.

The inequality uses each oscillator's ordinary marginal second moments. It applies equally to mixed and non-Gaussian regular mode marginals, and correlations with other modes do not allow that marginal's determinant to violate the uncertainty inequality. Where speaking of a continuum particle density we assume an appropriate momentum-resolved marginal density (e.g. homogeneous quasifree states); no claim about infinite-volume normality follows from integrability of these density functions.

## 2. Nonresonant true zero transfer: finite local covariance with exact limit

The previous genuine infrared theorem proved on compact finite time intervals, including canonical derivatives,
```
k^(3/2) (u_L,u'_L) → i w_L,
k^(3/2) (u_R,u'_R) → −i w_R,
w_L=(d_L,d'_L)/(√2 α_L),   w_R=(d_R,d'_R)/(√2 α_R),
```
where d_L,d_R are the true real canonical zero solutions selected by the decaying left/right physical-area tails and α_L,α_R the exact positive dust-tail coefficients. These are actual background-specific vectors propagated by the source, not free dust values at the chosen slice. In particular k³ V_X→w_X w_X^T.

For the genuine nonresonant case C_h≠0, those two true zero solutions have nonzero Wronskian, and the previous actual transfer identity gives
```
k³ β(k) → b₀=−i (3 α_R/(2α_L)) C_h ≠0,
|det(w_L,w_R)|=|b₀|.
```
The last equality follows from the actual W(d_R,d_L)=3 α_R² C_h and the two normalization factors, taking the absolute orientation. Therefore P₀=w_Lw_L^T+w_Rw_R^T is positive definite and det P₀=|b₀|². Using the exact midpoint formula,
```
lim_(k→0) V_bal(k)
 = P₀/(2|b₀|) =
   [w_Lw_L^T+w_Rw_R^T]/[2|det(w_L,w_R)|].
```
This is a finite strictly positive **actual local covariance limit** of determinant 1/4, at any chosen finite conformal time. In contrast each conventional Jost covariance by itself has a k^-3 divergent direction along its selected true zero mode. No order-of-limits choice changes the mode equation: the balanced state is fully defined at every k>0 by the exact complete in/out covariances, and the finite limit follows from the genuine zero transfer. Compact-time uniformity follows from the previous compact convergence of canonical mode vectors and the nonzero constant Wronskian.

The original physical TT polarization projector is norm bounded at every nonzero momentum, despite its angular direction dependence near the origin. Thus a bounded scalar-polarization covariance near k=0 gives finite covariance for every ordinary smooth Schwartz physical TT test pair (field and conjugate momentum) with the actual continuum k²dk measure. This constructs the full positive regular physical Weyl algebra state's infrared part rather than restricting to the earlier maximal safe subalgebra of a particular Jost vacuum.

The exact occupations are in this case
```
N_L(V_bal)=N_R(V_bal) ~ |b₀|/(2 k³).
```
With the genuine three-dimensional continuum measure and d_T=2 true physical polarizations, the sum of the two endpoint particle density integrals of **any** valid regular modewise preparation is bounded below on an infrared shell by d_T/(2π²)∫ k² (√(1+|β|²)−1)dk. It diverges at least logarithmically as the lower cutoff ε→0; its asymptotic leading lower bound is d_T|b₀|/(2π²) log(1/ε) up to o(log(1/ε)). Hence neither a pure nor mixed regular covariance state can have both incoming and outgoing ordinary finite particle densities in the generic true nonresonant case. The actual V_bal saturates that total lower bound pointwise, with half of this logarithm at each end. Nevertheless **both** its endpoint infrared canonical conformal energy densities are finite:
```
∫_0^δ k³ N_L(V_bal) dk <∞,
∫_0^δ k³ N_R(V_bal) dk <∞.
```
The k^-3 occupation tail is the optimal balanced rather than conventional in-vacuum/out-vacuum k^-6 particle production behavior. This is an exact distinction deriving from the actual nonresonant source transfer. It does not say that physically realized perturbations have to pick this state; it is a constructive regular state alternative.

## 3. True resonant massive background: again full local regularity, now finite particle at both ends

The preceding resonance theorem proves there is at least one actual finite positive mass in the given pure-kinetic bounce family with C_h=0. At any genuine resonance the original infrared result gives a strictly nonzero coefficient b₁ with |β(k)|~|b₁|/k, and the same true scaled canonical zero vector limits as above. The vectors w_L,w_R are now parallel nonzero real vectors (actual L² zero mode), so P₀=w_Lw_L^T+w_Rw_R^T has rank one. It would be wrong to divide it by its zero determinant using the nonresonant formula. Instead use the **exact** determinant formula at finite k, det P=1+|β|², to obtain
```
k² V_bal(k) → P₀/(2|b₁|).
```
Thus its actual largest covariance eigenvalue is O(k^-2), smaller than the k^-3 Jost direction, while the other eigenvalue is O(k²) and precisely reciprocal according to det V_bal=1/4 (the nonzero leading P₀ norm gives matching lower/upper asymptotics). In the original continuum k²dk measure this singularity is still locally integrable for every Schwartz physical TT test (all entries of V_bal are bounded by that operator norm). It gives a positive full regular infrared Weyl state also at the realized true resonance. No angular test restrictions from the conventional singular Jost-in/out choices survive for this chosen state.

Its exact two asymptotic occupation densities now have
```
N_L(V_bal)=N_R(V_bal) ~ |b₁|/(2k).
```
Thus both particle and conformal energy infrared density integrals are finite at each end. Here again this is achieved by a genuinely positive pure local state, not inferred just from the relative in/out scattering particle integral. Its covariance and the asymptotic density comparison use the same actual real zero solution and original resonance coefficient. The original physical finite-time symplectic propagation preserves this integrable covariance behavior (compact intervals have a uniformly bounded exact low-k fundamental matrix), and the balanced state is exactly the transported midpoint from §1.

## 4. Full positive continuum state with the genuine local ultraviolet prescription

The exact V_bal so far defines the infrared state. Choose any finite frequency δ>0 where it is retained, and a larger finite cutoff K>δ. For k≥K take the genuine propagated all-order local adiabatic covariance V_ad constructed on the same true massive background in previous packets. In δ<k<K use a nonnegative smooth radial cutoff χ(k) equal to one at the lower edge and zero at the upper edge, and at a fixed finite reference slice form the normalized positive interpolation
```
P_mix=χ(k)V_bal+(1−χ(k))V_ad,
V_phys=P_mix/(2√det P_mix).
```
All matrices are positive definite, and the new determinant is exactly 1/4; it agrees with the genuine balanced state and the genuine local high-frequency adiabatic state on their respective regions. On the finite positive k band no singularity of the actual Jost modes occurs, and the source covariance dependence there is continuous by the original short/long tail Volterra estimates. Smoothness in k in that finite band is not necessary for local ultraviolet regularity: a bounded locally integrable finite-band covariance difference has all polynomial momentum moments and its Fourier Cauchy kernels are smooth in position; actual finite-time continuation preserves this local statement. Propagate using the genuine finite-time symplectic evolution (real, determinant one); no time-dependent substitution of new instantaneous vacua is made. The construction is a pure quasifree positive covariance on the full continuum TT physical test algebra, by the canonical uncertainty determinant mode by mode and integrability on all Schwartz test pairs. It is regular (the Weyl expectation exp of the finite quadratic form is continuous in each test scaling), with the chosen local ultraviolet Hadamard/high-order canonical covariance class. Physical TT projection is the original two-polarization bounded transverse projection; no additional longitudinal mode is inserted.

The exact high-frequency change between the all-order reference and either actual conventional Jost state is |β_(X,ad)|²=O(k^-9/2) with the positive coefficients proven earlier from the true massive tails. Thus with this true local high-frequency choice both endpoint particle and canonical conformal energy density tails are absolutely finite. The interpolation occupies a finite momentum band and contributes finite density. Combined with §2 or §3:
* At genuine nonresonance both ends have finite canonical conformal energy densities and the minimum possible summed infrared particle logarithm; no preparation can make both particle densities finite.
* At genuine resonance both asymptotic particle and energy densities are finite, while the local covariance is a genuine full regular one rather than the conventional Jost infrared restriction.

These are statements about continuum momentum **densities** and local quasifree regularity; no global whole-space Fock implementability is claimed just from finite density. On actual compact torus there is no continuum sequence k→0 and the high-mode adiabatic choice provides the usual Fock Hilbert-Schmidt density behavior. The full microscopic stress, physical state selection and nonlinear quantum homogeneous backreaction remain separate.

## Scope

A constructive actual full local physical state exists on the original massive tensor model, in both realized resonance and generic nonresonance, using the exact positive midpoint of the genuine in/out source covariances in the infrared and the proven true local high-frequency adiabatic prescription. Its precise locally regular covariance and simultaneous asymptotic energy/particle tradeoffs are fixed by the actual zero transfer classifications. This is a state choice for the given theory, not a modification of the wave equation, not forced by the original physical theory itself, and not a claim that the full interacting hybrid constraint or microscopic LQG selects it. Lean verifies covariance determinant, exact occupation midpoint identities and threshold power arithmetic; the actual zero transfer limits, positive covariance optimization, continuum integrability and state construction are analytical.
