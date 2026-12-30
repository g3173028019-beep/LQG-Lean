[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A second genuine phase: frozen alternating holonomies, two different positive local masses, and a true nonlinear metric instability for every β>0

Uniform metric does not require equal twist even within the same scalar wavelength-two sector. For *every* β>0 and Λ>0, the original HLL fixed graph has an exactly stationary array in which the gauge-invariant transverse twists differ by π in successive material layers. Both local dust energies are strictly positive but unequal. It admits a finite-amplitude, exactly exponentially growing perturbation of the alternating areas which drives one parity to zero volume while those two unequal local energies and all edge angles remain fixed. This is distinct both from the uniform static solution and from the prior tensor staggered bifurcations occurring only near special couplings.

**Do not impose uniform local lapse/equal masses by hand.** Use the exact canonical scalar pair reduction in canonical-dust-actual-positive-mass-alternating-pinch.md. Write B=β², R=B/(1+B), λ=Λ/3; transverse angles a±b and areas p±d, axial angle k and area f, all positive areas. The full signed per-cell e is exactly AFFINE in d at arbitrary b, with coefficient
  e_d=sin(2b)[(1+B)u cos(2a)−B sin(2a)]/(6B√f),
  u=sin(2a)cos(2b)/4+cos k sin a/2 .
Consequently b=π/2 is a second exact invariant angular sheet once every individual clock retains the same sign. There w=K_d/2=0, Z=K_f=sin k cos a, and u=sin a(cos k−cos a)/2. The average physical signed generator reduces to
  e= √f G(a,k) + (p/√f) H(a,k) − λp√f,
  G=sin k sin a [(1+B)cos a(cos k−cos a)−2B]/(3B),
  H=[(1+B)sin²a(cos k−cos a)²/4−B cos²a]/(3B).
But the local Euclidean transverse-axial plaquette in layer σ is proportional to sin k (sin a−σ), not sin k sin a. Therefore the local masses at d=0 are e_σ=e+σ(2/3)√f sin k. A stationary point of the signed *sum* is not a physical equilibrium unless both inequalities are checked; they are established below.

**Construct a physical static point at every positive coupling.** In the opposite-cosine sector cos a=−v, cos k=w, 0<v,w<1, choose opposite sine signs. Put s=√(1−v²), h=2R+v(v+w), Q=(1−v²)(v+w)²−4R v². Ignoring only a fixed positive multiplier the actual angular objective G² H becomes
  P(v,w)=(1−v²)(1−w²) h² Q .
It has a positive maximum on the closed unit square: take v=0 and 0<w<1 for a positive test. The v=1 and w=1 sides give zero. At any positive point on v=0 the inward v derivative is strictly positive (both h_v and Q_v positive). On w=0 with P>0 the inward w derivative is likewise strictly positive. Hence a positive maximizer is INTERIOR and Q>0. Choose sin a sin k<0 so G>0; then set exactly f=H/λ>0, p=G/(2λ)>0. Differentiating p and f gives the two stationary radial equations; the two angular ones reduce precisely to ∂(G²H)=0. At d=0 the b derivative vanishes as well (cos(2b) derivatives and w vanish, all terms with d gone). This is a critical point in the actual symmetry-fixed Hamiltonian and hence an equilibrium of the unreplaced full classical graph.

Moreover Q>0 gives s(v+w)>2√R v. Since √R<1+s this implies s v(v+w)>2R v²/(1+s)=2R(1−s). Equivalently s h>2R, i.e. G>2|sin k|/3. Therefore both true local signed masses √f[G±(2/3)sin k] are STRICTLY positive. In particular these are not static points manufactured on different absolute-value branches. The actual material readout distinguishes them from a uniform single-phase solution: the ratio of the two nearest transverse transported adjoint twists is exactly −1. A translation can swap the parity labels, but cannot make all twists equal. No continuum homogeneous Einstein equilibrium is asserted.

**The nonlinear growing direction cannot accidentally disappear.** At b=π/2 the four even variables stay on their static values for any |d|<p, while the remaining true first-order area law is
  d'=νd,    ν=−[(1+B)u cos(2a)−B sin(2a)]/(2β√f).
The signed local d coefficient is H/√f−λ√f=0 at this stationary scale, so the two unequal on-site masses are constant throughout. Crucially ν is NOT assumed nonzero generically. Vanishing would require
  (v+w)(2v²−1)+4Rv=0 .
Let z=v², r=w/v. Then 4R=(1+r)(1−2z), so 0<z<1/2. Before this substitution the two stationary equations come from P=z(1−z)(1−r²z)[2R+(1+r)z]²[(1−z)(1+r)²−4R]. Differentiate with respect to independent z,r first. After substitution divide P_z by −(1+r)³/4 and P_r by −z(1+r)²(z−1)/2, both nonzero. The exact resultant in r of the remaining two integer polynomials is
  −2 z⁵(z−1)²(2z−1)² (z³−z²+2z−1) (8z⁵−20z⁴+11z³−3z²−6z+4).
On 0<z<1/2 the cubic is negative, and the quintic is strictly positive: with z=t/[2(1+t)] its product with 8(1+t)⁵ is 5t⁵+58t⁴+169t³+218t²+136t+32. No common root is possible there. Thus ν≠0 at *every* such positive critical point, not just at a numerically preferred maximizer. Reversing both sine signs leaves G,H unchanged and swaps the two positive mass labels but reverses ν. Choose the growing orientation and 0<d₀<p. At proper dust time log(p/d₀)/ν exactly one parity reaches zero volume, with all transport phases frozen and both distinct original local energies positive to the end. This statement stops at the actual degenerate triad.

The symbolic replay derives the exact eliminant and its positive certificate; Lean verifies the finite sign/cancellation and homogenized positivity polynomial. Existence of a physical equilibrium by maximization, the original colored clover reduction, and full proper evolution are analytical. The original graph Hamiltonian is [Han–Li–Liu](https://arxiv.org/abs/2005.00883); this does not refute its homogeneous solution or invoke a real continuum particle/field instability.
