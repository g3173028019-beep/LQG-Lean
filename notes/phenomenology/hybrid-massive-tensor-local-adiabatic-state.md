[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual massive hybrid tensor finite-slice ultraviolet state: positive all-order adiabatic propagation and the precise non-Hadamard tail of conventional infinite-time Jost vacua

The previous complete massive hybrid tensor calculations proved the genuine smooth positive-speed effective mode evolution and its Fock/produced-energy scattering (compact torus), with two far-tail stationary contributions to β_k of order k^-9/4. The physical question for local renormalized observables is stronger than finite particle or energy spectral density: one requires local short-distance state regularity. Here use the same true source potential and derive its exact one-tail mixing relative to a finite-slice all-order adiabatic state, construct these positive local states, and distinguish the conventional infinite-time Jost choice. This is a state-choice result for the original effective tensor dynamics, not a claim that any cited numerical bounce-adabatic choices fail.

## 1. Legitimate finite-slice states for the actual smooth wave equation

The physical canonical tensor equation is μ_k''+[k²+s_t(η)]μ_k=0 with true massive hybrid potential s_t smooth on all finite conformal intervals, including the high-density bounce and scalar turns. Work first on the actual three-torus compact model with homogeneous tensor mode omitted. Each physical polarization obeys the canonical scalar normally hyperbolic equation (∂_η²−Δ+s_t(η))μ=0. Its canonical Hadamard construction therefore uses the standard smooth-potential local positive-frequency expansion; the TT physical projection retains the two transverse polarizations and does not alter this scalar mode equation.

For any finite reference slice η_* construct the formal positive WKB frequency W_k order-by-order from
```
W²=k²+s_t−W''/(2W)+3(W'/W)²/4,
W=k+s_t/(2k)+O(k^-3),  W'=O(k^-1).
```
The expansion is solved recursively as a symbol in inverse k: at each new coefficient the derivative terms involve only previous orders. On a compact time neighborhood, Borel symbol summation with sufficiently large momentum cutoffs gives a smooth positive symbol W asymptotic to the full expansion; its residual in the displayed equation is O(k^-N) for every N. Finitely many remaining low positive torus modes can be assigned arbitrary positive normalized oscillator data. For each true high mode choose exact initial data at η_* from
```
u=(2W)^-1/2 e^-ikη_*,  u'=[−iW−W'/(2W)]u.
```
They have the positive normalized Wronskian and give a genuine positive pure quasifree state. Evolve by the exact original mode equation, not the asymptotic WKB equation. On any finite compact interval, variation of constants in normalized high-k quadratures gives a bounded true transfer and an O(k^-N) residual error for every N between the exact state and its all-order WKB evolution. Thus it supplies all-order adiabatic initial data and the exact wave's all-order local propagation. The standard infinite-order adiabatic/Hadamard theorem for scalar hyperbolic waves on smooth compact Cauchy geometries applies to the canonical polarization representative (Junker–Schrohe, arXiv:math-ph/0109010, their infinite-order subclass and construction). Equivalently these are the ordinary positive elliptic symbol Cauchy data of the canonical normally hyperbolic operator with smoothing error. Local Hadamard regularity propagates at every finite time by the exact smooth equation. This positive state construction does not select a unique finite-slice state, but it furnishes UV physically admissible states on the actual massive bounce. It is about local canonical field short-distance regularity, not the still-missing microscopic effective gravitational stress tensor.

## 2. Exact incoming one-tail mixing at an arbitrary finite slice

Let μ_L be the true normalized incoming Jost positive solution on the contracting tail, with its actual all-line Volterra equation used in the earlier global ultraviolet proof. At any fixed finite η_* write the normalized plane-wave decomposition of its Cauchy data
```
μ_L=(α e^-ikη+β e^ikη)/√(2k),
μ_L'=(-ikα e^-ikη+ikβ e^ikη)/√(2k).
```
These define exact α,β with α' e^-ikη+β'e^ikη=0. In this convention, β'=(i/(2k)) s_t e^-2ikη χ, χ=e^ikη √(2k) μ_L. The genuine earlier Volterra estimates give ||χ−1||∞+||χ'||∞=O(k^-1), and their proof also bounds the truncated left integral: multiplying by χ−1 changes the mass integral to η_* only by O(k^-3/2) (the same tail stationary annulus absolute bound, with an extra finite terminal integration-by-parts boundary of order k^-2). Hence, to order o(k^-9/4) in β, one may use the true raw mass integral.

Now restrict that earlier stationary phase calculation to (−∞,η_*]. For high k only the **past** tail has the genuine stationary point a(t_(k,−))=k/m, η_(k,−)<η_*. The future tail never contributes. The same uniform stationary and nonstationary estimates apply to this truncated integral, adding the finite endpoint term from integration by parts. More explicitly split smoothly at a fixed compact neighborhood of η_* and use the exact smooth potential in this neighborhood; its terminal term is −s_t(η_*)e^-2ikη_*/(2ik), with residual O(k^-2). On the remaining smooth truncated past use the actual earlier mean/error and oscillatory phase estimates, obtaining
```
∫_(-∞)^η_* s_t(η)e^-2ikη dη
 = −s_t(η_*)e^-2ikη_*/(2ik)
 + √(π/6)m^(3/4)a_-^(9/4) k^-5/4
       exp{i[2mt_(k,−)−2kη_(k,−)+2θ_-−π/4]}
 + o(k^-5/4).
```
The true stationary event and its phase are retained, not replaced by dust asymptotic times. Multiplying by i/(2k) produces the finite-slice local term −s_t(η_*)e^-2ikη_*/(4k²) plus the genuine k^-9/4 single-tail contribution. Also α=1+O(k^-1) by the exact Volterra bound.

The all-order finite-slice positive mode above, expressed in the same local plane decomposition, has Bogoliubov negative coefficient
```
β_loc=−s_t(η_*)e^-2ikη_*/(4k²)+O(k^-3);
```
this follows directly by inserting W=k+s_t/(2k)+O(k^-3) and W'=O(k^-1) into its normalized initial q,p. Thus conversion from the actual plane data to the genuine finite-slice all-order positive basis cancels the local terminal Born term. The difference of the α phase factors from one contributes only O(k^-3); the past stationary term is unaffected at leading order. The exact incoming negative coefficient relative to this finite-slice state is consequently
```
β_(L,ad)(k)=(i/2)√(π/6)m^(3/4)a_-^(9/4) k^-9/4
 exp{i[2mt_(k,−)−2kη_(k,−)+2θ_-−π/4]}
 + o(k^-9/4)
```
(up to harmless unit rephasings of reference modes). Unlike the two-tail full scattering coefficient it cannot have leading destructive interference because there is only one actual stationary point. In particular the modulus asymptotic is sharp, with strictly positive coefficient, on every fixed finite slice:
```
|β_(L,ad)(k)|² ~ (π/24)m^(3/2)a_-^(9/2) k^-9/2 .
```
The same argument time reversed gives the future outgoing Jost vacuum's sharp one-tail coefficient with a_+ instead of a_-. It holds as well on a true IR-resonant massive trajectory: the positive finite mass, past/future tail constants, and high-k stationary argument are independent of its zero-energy transfer value.

## 3. Consequence for local state regularity, without overstating stress-tensor conclusions

The standard fact that any two Hadamard two-point functions of the same canonical wave operator differ smoothly applies to their equal-time Cauchy covariances as well. On the compact torus translation-invariant covariances' smooth differences would have rapidly decreasing Fourier coefficients, for the field, derivative and mixed kernels. In the finite-slice adiabatic normalized quadratures, with p_tilde=μ'+[W'/(2W)]μ, the local number is exactly
```
N_k=[W⟨μ²⟩+W^-1⟨p_tilde²⟩−1]/2 .
```
The adiabatic vacuum has zero N_k. Any smooth covariance difference from it would imply rapid decrease of the difference of N_k because the symbols W,W^-1,W'/W have only polynomial growth. But in the genuine incoming Jost vacuum N_k=|β_(L,ad)|² has the nonzero k^-9/2 power above. This contradiction shows that the canonical incoming Jost vacuum is not a local Hadamard state on any finite slice of the complete massive background. Time reverse proves the same for the conventional future Jost vacuum. The two TT physical polarizations do not cancel this conclusion: local canonical polarization number is positive and their summed trace has the identical nonrapid coefficient times their rank. This is consistent with both vacua being normal/vector states in the same compact-torus Fock representation as the finite-slice adiabatic vacuum, since the relative Hilbert–Schmidt sum is finite.

The earlier results of finite compact-torus total produced particle number and ultraviolet conformal energy remain intact, as do the realized finite continuum IR/UV spectral densities at the special resonant mass. Those are not substitutes for the local Hadamard short-distance condition. The result here does not conclude that a particular low-order adiabatic-subtracted stress expectation necessarily diverges, or that the original effective scheme cannot be used. Rather, the physically available all-order finite-slice states constructed in §1 are the suitable local UV reference class; simply selecting an ordinary infinite-time plane-wave Jost vacuum on this massive material tail does not satisfy that stronger local condition. No paper result is being singled out for correction: the statement compares explicit independent state prescriptions on the exact original effective potential.

Lean checks finite WKB coefficient and terminal cancellation arithmetic, one-tail amplitude square and local covariance-number identity. The true stationary/Volterra estimates, positive finite-slice state construction and standard canonical Hadamard theorem are analytical as above.
