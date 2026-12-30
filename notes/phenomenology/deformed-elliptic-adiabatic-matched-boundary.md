[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Ω-LQC elliptic boundary propagation: exact matching to the independently specified Lorentzian Fock vacua and necessary boundary order

The prior massive/simple and massive/cubic physical elliptic boundary problem gives a real positive high-mode Dirichlet Gaussian with diagonal α_± and cross β, α_± trace powers and β exponentially decaying relative to them (deformed-massive-cubic-elliptic-kernel.md). Its raw real Gaussian output does not lie in the usual Lorentzian adiabatic output Fock representation, because the real width tends α_+ rather than the actual complex adiabatic covariance. Here classify and construct the minimal Gaussian **additional boundary prescription** that does align the exact chosen physical adiabatic vacua without altering the interior elliptic wave equation or its cross-boundary quadratic coefficient. This is a mathematical positive conditional propagation candidate, not asserted as selected by the original LQG equations, and is explicitly not a Lorentzian unitary transport.

## 1. True input/output Gaussian vacua and what a mere phase cannot fix

For each genuine high spatial mode on the original compact three-torus, let the actual conventional Lorentzian positive-frequency state propagated from its fixed regular slice to the corresponding turning surface have complex Gaussian width
```
Γ_-=g_-+i b_-,    Γ_+=g_++i b_+,   g_±>0.
```
These are true canonical h,p (tensor) or regular y,y' (scalar) widths computed by the prior physical normal forms and true source turning solutions, not arbitrary matching choices. In each case at an actual odd turning order m_±=1 or 3, ν_±=1/(m_±+2),
```
g_±/α_± -> sin(πν_±),    |b_±|/α_± -> |cos(πν_±)|.
```
Signs of the phases depend on the chosen endpoint and physical canonical coordinate; the actual Γ fixes them without ambiguity. Since sin(πν)<1 for both admitted roots, the real width mismatch is an actual finite fraction of the original Euclidean diagonal. Multiplication by a pure local Schrödinger phase can correct b but not g. Even after correcting the imaginary covariance at both endpoints, a real Gaussian of width α_+ has particle overlap relative to width g_+ tending to (1−sin(πν_+))²/(4 sin(πν_+))>0. Thus a boundary prescription modifying phases alone cannot establish the conventional Lorentzian Fock map. This is a real ground-width problem as well as a phase issue.

## 2. Exact finite-mode matched kernel retaining the actual cross coefficient

Keep the source cross coupling β>0 from the true elliptic boundary action (it contains the actual entire Euclidean trajectory and its exponential). At each mode choose η>0 solving
```
β= 2 η √(g_- g_+)/(1−η²),
η = β/[√(g_- g_++β²)+√(g_- g_+)]    (0<η<1).
```
Let a_-=g_- (1+η²)/(1−η²), a_+=g_+ (1+η²)/(1−η²). Modify only the endpoint diagonal quadratic factors, according to the fully specified complex kernel
```
K_match(y,x)=N exp[-(a_-−i b_-)x²/2−(a_++i b_+)y²/2+βxy].
```
Thus compared to the original real Gaussian kernel this adds the two diagonal endpoint quadratic terms
(A_-−α_-)x²/2 and (A_+−α_+)y²/2, with A_-=a_-−i b_- and A_+=a_++i b_+; the interior field variation problem and the cross coefficient β are unchanged. These terms are an additional boundary amplitude and phase prescription. The resulting kernel has strictly positive definite **real** quadratic form: a_-a_+−β²=g_-g_+>0. It is well-defined as a compact integral operator for each k despite the real corrections often being negative relative to the original α's. In fact requiring the *corrections themselves* to be nonnegative would prohibit this matching.

To verify exact physical matching, let U_±:ℓ²(N)→L²(R) map the number basis to the normalized Hermite functions of widths g_± times the phase exp(−i b_± h²/2). Their ground states are exactly the independently specified Lorentzian positive Gaussians Γ_±. Real width scale changes are unitary dilations and the phases unitary multipliers. The exact Mehler identity yields, after fixing N to largest singular value one,
```
K_match = U_+ η^N U_-^*.
```
Indeed the two real diagonal widths of the Mehler kernel are a_± as above and the cross β has precisely the stipulated coefficient. Thus both incoming ground state and outgoing adjoint-ground propagation are exact:
K_match Ω_- = Ω_+,   K_match* Ω_+ = Ω_-.
The imaginary endpoint terms are opposite input/output phases required by an operator between distinct Gaussian representations. All modes' singular values η^n are fixed. This is a conditional contraction, not a unitary evolution of arbitrary Lorentzian data.

Within kernels having the same real positive cross coefficient β and only complex diagonal additions, these conditions uniquely determine the two diagonals once the physical widths Γ_± and ground normalization are fixed. Indeed write arbitrary diagonal A_-=u+i v, A_+=w+i z. The exact Gaussian integration gives outgoing width A_+−β²/(A_-+Γ_-). Requiring it equal Γ_+ and requiring the adjoint kernel map Γ_+ to Γ_- gives the conjugate reciprocal equations for denominators. Their difference after conjugation forces v=−b_-, z=b_+ (the remaining imaginary part would multiply the common nonzero positive real denominator and give inconsistent opposite imaginary shifts; see the explicit algebra below). Then real equations w−g_+=β²/(u+g_-), u−g_-=β²/(w+g_+), whose positive solution is precisely a_± above. More explicitly, set X=A_-+Γ_-, Y=A_++̅Γ_+. The two equations are Y−2g_+=β²/X and X−2g_-=β²/Y (take complex conjugate of the adjoint width equation). Subtract after multiplying gives g_+ X=g_-Y. Hence Y=(g_+/g_-)X and X²−2g_-X−β²g_-/g_+=0. Both roots are real; the negative one gives Re X<0 and violates the needed convergent Gaussian integral. The positive root gives X>2g_-, Y>2g_+, proving the asserted unique diagonals within this specified ansatz.

## 3. Genuine continuum torus contraction on the physical Lorentzian Fock spaces

The source elliptic transfer theorem gives for high k
β/√(α_-α_+) ~ 2√[sin(πν_-)sin(πν_+)] exp(−kS).
Since g_±/α_± tend to those same positive sine factors, the matched singular ratio has
```
η_k ∼ e^(-kS)
```
independent of whether a given actual signature crossing is simple or cubic and independent of choosing scalar or tensor physical boundary coordinate. In particular Σ_k η_k<∞ on the genuine compact three-torus. The operator η^N over modes, interpreted as second quantization of the diagonal one-particle contraction with entries η_k, is trace class: its trace is ∏_k (1−η_k)^-1 finite. Since the U_± ground states are now precisely the chosen independently specified *physical Lorentzian* Gaussian reference vacua, the abstract Fock identifications U_± by modal occupation vectors are isometries defining their actual usual Fock spaces. The infinite product here is thus a well-defined contraction **between those physical Fock Hilbert spaces**, not a product on an inequivalent third Euclidean-reference Fock. In particular it maps the true input Fock vacuum to the true output Fock vacuum. This directly removes the previously derived UV constant residual particle density for the specified modified boundary kernel.

A precise positive, trace-nonincreasing quantum operation for a density operator ρ is ρ↦K_match ρ K_match*. It is completely positive as a single bounded Kraus operator. For every nonzero normalizable pure state the probability to survive this selected conditional operation is nonzero because each η_k>0 and finite-particle occupation eigenvalues positive, hence the contraction has zero kernel; the probability can be arbitrarily small (no bounded inverse). The normalized postselected output state is well-defined. No trace-preserving law or unitary information transfer is implied. The transfer is diagonal attenuation in the actual matched physical modal basis, not the original explosive Cauchy transfer. Finite low modes for which the scalar Dirichlet quadratic form is positive may be included directly; modes requiring nonpositive original boundary form need an independent finite-dimensional boundary prescription and are not asserted to inherit this kernel. The ultraviolet Fock conclusion is unaffected by finitely many such modes.

## 4. Necessary order and why an ordinary finite-order local phase counterterm cannot do this

At large k the exact η_k is exponentially small, so a_±=g_±(1+O(e^-2kS)). The real required extra diagonal is therefore
```
Re(A_±−α_±) = [sin(πν_±)−1] α_± (1+o(1)),
Im(A_±−α_±)=∓ b_±  (actual endpoint signs).
```
In particular the negative real correction is leading order, not a perturbatively tiny boundary normalization. For true tensor h, α_± has order 2−2ν_± =4/3 or 8/5; for true scalar y it has order 2ν_± =2/3 or 2/5. Thus cancelling the mismatch exactly on the compact Fourier modes needs a rotationally invariant pseudodifferential boundary quadratic form of these fractional orders (and the actual endpoint covariance phase). A finite-order local spatial boundary differential term with constant isotropic coefficients has symbol polynomial in |k|² and cannot supply those leading fractional powers. More generally any nonzero higher competing integer-order polynomial would dominate α and make the Gaussian covariance mismatch unbounded rather than matching; lower order cannot remove its nonzero fractional leading ratio. This is an explicit physical cost of the additional prescription. It cannot be smuggled in as a familiar local phase counterterm or an irrelevant normalization of the original action.

## Scope

For the original true massive scalar/tensor Ω elliptic boundary matrix, a precise additional real-amplitude and phase boundary prescription can be made to align the independently defined Lorentzian vacuum covariances. It yields an all-high-mode positive trace-class conditional propagation on the actual conventional Fock spaces with exponentially smoothing retained source cross term, while the unchanged source real kernel cannot do this and a phase-only modification is insufficient. This does not claim microscopic LQG demands the additional nonlocal endpoint terms, does not restore the original Cauchy evolution's unitary character, and does not resolve finite negative elliptic scalar modes or physically preferred boundary-state selection. The actual source Cauchy results remain intact.

Lean boundary: DeformedEllipticAdiabaticMatchedBoundary.lean checks exact Gaussian update, Mehler parameter relation, vacuum covariance mismatch and ground width algebra. Exact phase-matched kernel, uniqueness in the diagonal Gaussian ansatz, physical Fock contraction and necessary spatial order are analytic proofs.
