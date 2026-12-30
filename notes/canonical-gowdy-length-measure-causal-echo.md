[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From actual positive Gowdy length measures to a causal echo of the quantum Einstein evolution

## A bounded metric-based experiment, not a point commutator

Take polarized vacuum Gowdy T³ at positive areal clocks s<t, with angular period 2π, marked Killing generating cycles and oriented base angle. Write the radiative action as (1/(2g))∫t(P_t²−P_x²)dt dx, so g=1/κ in the kinematics-lane convention. The exact y-cycle length is classically 2π√t exp(P/2); the two-dimensional quotient metric is conformal to −dt²+dx², so the lines x=±t+constant are actual geometric null lines, not an imposed flat matter clock. In the subcritical regime b(s)=gℏ/(8πs)<2 and b(t)<2, use the already constructed positive, normalized continuum length *measures*. From one such measure at time t one can reconstruct each smeared configuration P_t(f), hence each bounded unitary U_t(f;u)=exp(iuP_t(f)) for real smooth f, by the local mollified-log theorem of [Vihko](https://arxiv.org/abs/2408.17219) and the actual Hankel covariance argument in notes/kinematics/gowdy-two-area-times-metric-measure-and-physical-state-tomography.md. The reduced evolution is the genuine unitary [Corichi–Cortez–Mena Marugán theory](https://arxiv.org/abs/gr-qc/0603006).

The new observable is the ordered four-factor word

    U_t(f;u) U_s(k;v) U_t(f;u)* U_s(k;v)*.

Here and below P_t(f)=∫ f(x)P(t,x) dx, with unnormalized dx. The complete word, or its Hermitian and anti-Hermitian parts, is invariant under a *common* translation of the two apertures; it is exactly a scalar on the Fock space as well as after restriction to physical, zero residual momentum states. It may equally be defined by averaging that whole word. Individual fixed-origin lengths are not claimed Dirac observables, separated averages of each factor would give a different experiment, and there is no assumption of a simultaneous classical joint distribution of two metrics. Relative positions and an orientation are retained. No unbounded product of the raw lengths is required, even in the subcritical band with divergent individual squared length moments.

## Exact propagation and the mechanical zero-mode correction

Let Δ=t−s and r=x−y. For the canonical momentum π=sP_s/g the full line impulse response to initial π is, in units of dimensionless P,

    L(t,s;r)=g/(2√(ts)) 1_{|r|<Δ} P_{−1/2}((t²+s²−r²)/(2ts)),

where P_{−1/2} is the regular Legendre solution equal to 1 at 1. Derivation: the field v=√t P satisfies v_tt−v_xx+v/(4t²)=0. The characteristic variable z=(t²+s²−r²)/(2ts) obeys z_t²−z_r²=(z²−1)/t², z_tt−z_rr=2z/t². Hence the interior reduces to (z²−1)h″+2zh′+h/4=0. The boundary conditions are h(1)=1, h′(1)=−1/8 (finite at the front). h has constant value 1 along either characteristic, so no additional delta remains on differentiating the cone step; the usual 1/2 cone multiplier for v has initial derivative δ. Converting π into v_s and v back to P supplies g/√(ts). The first interior terms are h(1+w)=1−w/8+9w²/256−25w³/2048+O(w⁴), not the flat unsubtracted step throughout its interior. h(z)>0 for z≥1 by its [integral representation](https://dlmf.nist.gov/14.12).

Periodize by summing over r+2πj, only finitely many terms at finite t. If the homogeneous mechanical canonical pair is fixed/removed, the *actual* radiative kernel is

    L_⊥(t,s;r)=Σ_{j∈ℤ} L(t,s;r+2πj) − g log(t/s)/(2π).

Indeed the full uniform solution evolves by δP(t)=g log(t/s)δπ(s), so its normalized constant-mode integral kernel is precisely the subtracted term. Equivalently the remaining n≥1 Fourier modes carry the canonical transfer coefficient

    Bₙ=(πg/2)[J₀(ns)Y₀(nt)−Y₀(ns)J₀(nt)].

Its value at t=s is zero and ∂_t Bₙ|ₛ=g/s. A low-cost independent quadrature at g=1,s=1.1,t=2.8 gives ∫L dr=0.934309237376833=log(t/s), and the Fourier integrals for n=1,3 respectively 0.539883918533436, −0.173209918491062, agreeing with the Bessel transfer within 6·10⁻²⁵. These are illustrative checks, not premises of the result. In particular the exact zero-mode sum rule is ∫_{−Δ}^{Δ} h((t²+s²−r²)/(2ts)) dr=2√(ts) log(t/s).

The exact four-pulse outcome is

    exp(+iℏ u v ∫ f(x)L_⊥(t,s;x−y)k(y) dx dy) I.

The positive sign is fixed by [P(t,x),P(s,y)]=−iℏ L_⊥, then [iuP(t,f),ivP(s,k)]=+iℏuv L_⊥(f,k). It is state-independent; varying small uv removes any 2π ambiguity. On the fixed homogeneous sector one would get a *spacelike* constant contribution for two nonneutral apertures. It is precisely a removed global mechanical oscillator, not a causal propagation theorem failing in Einstein gravity. If either ∫f=0 or ∫k=0 this term vanishes identically; alternatively quantize the true homogeneous canonical pair and retain its commuting independent variable on top of the radiative algebra. Neutrality uses only spatial differences of reconstructed metric logarithms and needs no additional sector.

## What the actual geometry reveals

For neutral configurations of apertures whose entire supports miss every wrapped cone, the loop is exactly identity. There also exist physical loops that are nontrivial inside: before a first wrap choose k concentrated at y=0 with unit mass, f the difference of equal mollifiers near x=0 and x=π, and 0<Δ<π with both supports away from the front. In the small-aperture limit the real phase divided by ℏuv is the strictly positive g h((t²+s²)/(2ts))/(2√(ts)). Moving the first aperture across the front measures jump g/(2√(ts)) from a single characteristic, while the antipodal compensator remains spacelike if Δ<π/2 and apertures are chosen in that configuration. The normalized tail immediately behind a front is 1−[(t−s)²−r²]/(16ts)+O(((t−s)²−r²)²/(t²s²)). These experiments distinguish the true canonical inverse-square time potential from treating √t P as a free flat wave. Only limits of *scalar loop phases* are taken when shrinking apertures: a pointwise P or point Weyl is not an operator here.

On the compact circle each new image crossed at Δ=|r+2πj| adds its own one-sided jump g/(2√(ts)) to the kernel; at antipodal or noninitial coincident returns, two images arrive together and produce twice that increment. Other admitted wraps continue smoothly there. A neutral reference aperture can be kept away from its own fronts at the chosen return. Smooth finite apertures round the sharp jump, and arbitrarily localized normalized test pairs recover it as the isolated front is approached from inside or outside *after* taking the aperture limit. Thus actual spacetime travel and secondary returns are distinguishable from the global constant zero-mode effect in a bounded, ordered geometry experiment.

There is a complementary long-clock echo. For fixed s>0 and fixed smooth apertures with one neutral, use the exact nonzero-mode transfer above and the large-nt expansion: Bₙ is t^(−1/2) times g√(π/(2n)) [J₀(ns) sin(nt−π/4)−Y₀(ns) cos(nt−π/4)], plus O_s(t^(−3/2)n^(−3/2)(|J₀(ns)|+|Y₀(ns)|)). Smooth Fourier tails permit summation. Hence √t times the unwrapped small-uv phase converges up to O(t⁻¹) to an explicitly determined 2π-periodic function of t; it is not a permanently extinct response after the first pulse. For f=k proportional to cos(nx) it is nonconstant since J₀(ns),Y₀(ns) never vanish together. No strong recovery of a point field, local domain of raw unbounded lengths or unreduced four-dimensional quantum Hamiltonian is asserted.

**Formal scope.** One Lean leaf checks the Legendre characteristic norm/trace and cone transport in polynomial form, the first three front corrections, and the arbitrary four-pulse central-group identity. The distributional retarded kernel, true bounded geometry-word realization and the long-clock/short-aperture limits above are analytic. This complements, rather than repeats, the previous two-time length-algebra result: that result established which states can in principle be separated; this gives the actual state-independent causal phase, its zero-mode subtraction, winding jumps and proper-time-potential tail in the specified areal chart.
