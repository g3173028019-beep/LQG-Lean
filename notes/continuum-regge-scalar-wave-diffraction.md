[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A wave, not just a ray: true scalar transmission through polyhedral Regge wavefronts

This uses the actual null-soldered Lorentz geometries of
continuum-smooth-wave-train.md. Besides the earlier weak curvature and
geodesic limits, a quantum Klein–Gordon probe converges *as a unitary
scattering map on wave packets*, including through a caustic. The
result is not uniform in frequency: a single plus-polarized Regge
lens has an explicit nontrivial diffraction threshold and coherent
beam fraction even as geometrical rays converge. This is matter on
a prescribed gravitational geometry, not a quantization of gravity.
Smooth-wave precedents include [Gibbons, CMP 45 (1975) 191–202](https://doi.org/10.1007/BF01629249)
and [Harte–Drivas, arXiv:1202.0540v3](https://arxiv.org/abs/1202.0540);
for the actual null junction see [Podolský–Steinbauer](https://arxiv.org/abs/2205.07254).

## Actual null junction and fixed-frequency continuum comparison

Use ds²=−2du dv+dX²+XᵀH(u)X du² with real symmetric trace-free H
and X∈R². On each flat polyhedral segment fix e^(−iκv), κ>0, mode
of a minimally coupled scalar of mass μ≥0. Its true free u evolution
on L²(dX) is exp[−iτ(−Δ+μ²)/(2κ)]. At a single joined face the two
traces obey v_out=v_in+f(X), X_out=X_in, with the project's
continuous PL f. Scalar continuity hence enforces EXACTLY
 M_f ψ(X)=exp[iκ f(X)] ψ(X).
There is no extra Jacobian or an adjustable lens potential: null
volume in (v,X) is preserved; its flux pairs κ with 2κ||ψ||².
Fourier reduction for κ>0 is first-order, so that trace determines
the free outgoing wave uniquely. The formulas define the unitary
continuation also for L² waves by density; crease lines have zero
transverse measure. The corresponding smooth evolution satisfies
 i∂_u ψ=[(−Δ+μ²)/(2κ)−κ XᵀH(u)X/2]ψ.
Translation in v is a true isometry of every flat/soldered wave and
of the smooth target. Its κ sign is conserved exactly, hence between
asymptotically Minkowski ends no positive-to-negative frequency mixing
(β=0) even at finite mesh. This excludes the κ=0 characteristic zero
mode and says nothing about generic non-plane backgrounds. Smooth
sandwich-wave no-creation is established, not a new effect here.

Now take the actual rotating-polarization train with cell time δ,
u_j its midpoint and transverse pitch h, arbitrary C² H on [0,T].
Each exact step is free(δ/2) M_fj free(δ/2), with f_j constructed
on the common Cartesian/diamond refinement. The older exact chord
bound gives sup|f_j−δXᵀH(u_j)X/2|≤C_H δ h² on the ENTIRE plane.
Consequently the actual minus ideal-quadratic-kick single-step
unitaries differ in operator norm ≤κ C_H δ h², and in the entire
product by ≤T κ C_H h². No bounded-support cutoff or no-caustic
assumption is needed. For the remaining purely quadratic centered
splitting, the error of one step on a Schwartz state is ≤C δ³.
Explicitly, put F=−i(−Δ+μ²)/(2κ) and V(u)=iκXᵀH(u)X/2.
The symmetric ordered expansion is
 I+δ(F+V_j)+δ²(F+V_j)²/2+O_S(δ³);
the exact propagator's Duhamel expansion about the time midpoint
has the same terms since the linear-in-time V' integral cancels
and each variation in a two-factor time integral costs another δ.
Norm remainders are bounded by finitely many weighted derivatives
of the input state. These seminorms are uniform on the exact smooth
orbit for finite T: Heisenberg evolution of (X,−i∂) is a bounded
on [0,T] finite symplectic matrix solving the linear ray ODE, and
one commutes each fixed-order monomial through the unitary. This
includes focusing times, for which a single coordinate kernel
representation may be singular. Local telescoping with the unitary
approximate product on the left and exact orbit on the right gives
at time-cell endpoints
 ||(U_δ,h^κ−U^κ)ψ||₂ ≤ T κ C_H h²||ψ||₂+C_{κ,μ,H,T,ψ} δ².
The argument trades unbounded operators only on Schwartz vectors.
Extension by density/unitarity gives strong convergence for ALL L²
packets. Compact bands 0<κ₀≤κ≤κ₁ have uniform constants on fixed
smooth transverse packets; direct integration followed by density
works for the positive KG flux Hilbert space ∫⊕2κ dκ L²(dX). No
global rate for arbitrary packets or unlimited κ. A useful caustic
readout: for H=diag(ω²,−ω²) constant until T=π/ω the smooth y
part is precisely exp(−iπ/2) times y↦−y, by the Hermite phases
exp(−iπ(n+½)); the independent x inverted oscillator has nonsingular
sinh(π) kernel, and mass adds exp(−iμ²T/(2κ)). The compatible-mesh
actual unitary converges to this *parity plus Maslov phase*, not only
to the focus of classical rays.

## Sharp wave-resolution obstruction on a single true impulsive lens

Take f(X)=A(x²−y²), A≠0, and its actual continuous Cartesian
PL solder f_h. In an h-square with fractional coordinates r,s, the
full phase difference is exact, not a geometric optics ansatz:
 κ(f_h−f)=d[p(r)−p(s)],   p(r)=r(1−r),   d=κ A h².
Factor out the KNOWN ideal impulse, or compare two actual outgoing
packets directly in Hilbert space. Write ψ∈L², ||ψ||=1, incident
transverse profile fixed while κ varies. For h→0, d→d₀ finite,
the coherent overlap is
 ⟨M_fψ,M_fhψ⟩ → c(d₀)=|∫₀¹ exp(i d₀ p(r)) dr|²,
 ||M_fhψ−M_fψ||² → 2[1−c(d₀)].
Proof: the product g_d(r,s)=exp[i d(p(r)−p(s))] is a bounded
unit-periodic motif. Integrate it against w=|ψ|², first smooth and
compact, replacing w in each h-cell by its average. Uniform error
is O_w(h) independent of d; L¹ density handles general w. The cell
mean factorizes as stated. For any d₀≠0, |∫exp(i d₀p)|<1 because the
phase is continuous and nonconstant. For |d|→∞, shift r by ½ to give
p=¼−(r−½)². The Fresnel integral is exp[id/4−i sgn(d)π/4]
sqrt(π/|d|)+O(1/|d|), by the usual Gaussian Fresnel integral and
integration by parts on its two tails. Thus c(d)~π/|d|. In particular
the distance goes to sqrt(2) in that regime. Strong agreement for
this actual impulsive lens on a fixed nonzero input holds iff
κ|A|h²→0, even though the classical refraction error is O(|A|h).

One can resolve where the missing coherent part goes. Immediately
undo the ideal quadratic phase, i.e. use momentum RELATIVE to that
lens. At fixed critical d₀ the outgoing envelope is g_d(X/h)ψ.
Its Fourier transform is the sum of translates of ψ-hat by
2π(l₁,l₂)/h weighted by the Fourier coefficients of g_d. At fixed
d the one-dimensional factors have O((1+|l|)⁻²) coefficients by
piecewise smoothness and periodic endpoint continuity; the product
is absolutely summable. Disjoint cells of width 2π/h centered on
these orders contain probabilities →|g-hat_d₀(l)|². Approximation by
finite orders and band-limited ψ proves the claim (|d−d₀|→0
perturbs the multiplier uniformly). The coherently returned fraction
is c(d₀)², and the sum of all nonzero-order fractions is 1−c(d₀)²,
not lost particles. At small d this transferred fraction is d²/90
+O(d⁴), since Var[p]=1/180. For ψ∈H¹ the mean squared scaled
residual momentum h²||∇(g_d(X/h)ψ)||²→(2/3)d₀²: the mean
of (1−2r)² is 1/3. Thus a nonzero diffracted fraction coexists with
vanishing *angular* impulse errors, of order h, on the actual rays.

This single-front threshold is SHARP for that impulsive target. The
fixed-frequency smooth-train bound is a different result; the time
slicing error there need not be uniform at κ→∞. No inference about
vacuum pair production at κ=0, finite-mesh Ricci-flatness, or
dynamical gravity backreaction. Stock bd2e7d82 checks exact physical
chord and gradient, KG mass-shell algebra, the actual finite double
coherent sum for arbitrary samples and rational motif moments.
Unitary, caustic, and Fourier-limit joins here are analytic.
