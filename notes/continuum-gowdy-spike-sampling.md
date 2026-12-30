[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine nonlinear vacuum Gowdy spikes: curvature, integrated constraint, and which meshes actually see them

A completely explicit, periodic T³ vacuum solution with two independent gravitational polarizations has a geometrically real spike. Its wave-map speed tends to 3/2 on the reflection geodesic and to (cos x)/2 on fixed neighboring orbits. Its true central Kasner curvature changes, but **the excess in its reconstructed Einstein Hamiltonian density is only of order sqrt(t) when integrated**. Looking at the largest grid value or the unnormalized limiting measure answers different physical questions. At angular resolution comparable with sqrt(t) an exact offset-dependent sampling law quantifies the difference. This uses a known solution-generating mechanism of [Rendall and Weaver, Manufacture of Gowdy spacetimes with spikes](https://arxiv.org/abs/gr-qc/0103102). We are formalizing and resolving a physical Einstein solution, not claiming the first true spike, a generic singularity theorem, or convergence of unfiltered Regge evolution to this spacetime.

## Globally periodic actual Einstein fields, not a nonperiodic twist potential

Write actual areal-gauge vacuum metric on T³ as
  ds²=t^(-1/2)e^(lambda/2)(-dt²+dx²) + t[e^P(dy+Q dz)²+e^(-P)dz²],
with all three spatial periods 2π and tau=-log t. Use the usual hyperbolic-target gravitational equations and the true remaining Einstein constraints
  lambda_t=t(P_t²+P_x²+e^(2P)(Q_t²+Q_x²)),   lambda_x=2t(P_t P_x+e^(2P)Q_t Q_x).
The fixed-gauge quantity H=t lambda_t is the full areal Hamiltonian density in this normalization. Since lambda=log t -2 log[-g^(-1)(dt,dt)], it can also be reconstructed from the norm of the geometrical area-clock gradient along the normal flow. Spatial translations of the origin are treated separately below.

Take the polarized base P0=F(t)cos x, Q0=1, where
  F=-(pi/4)Y_0(t) + (EulerGamma-log 2)J_0(t)/2 .
The Bessel equation (tF')'=-tF makes this an exact periodic gravitational solution. Its metric potential can be taken lambda0=(t/2)F F'cos(2x)+barlambda0(t), with barlambda0'=t(F'^2+F²)/2. The particular J0 addition fixes F=-(1/2)log t+O(t²(1+|log t|)); tF'=-1/2+O(t²(1+|log t|)). No unknown singular data or Fuchsian continuation are assumed.

Use twice the same pair of operations: first the hyperbolic-target isometry I, then the genuine Gowdy-to-Ernst solution map G:
  I(P,Q)=(P+log(Q²+e^(-2P)), Q/(Q²+e^(-2P))),   lambda_I=lambda;
  G(P,Q): P_G=tau-P,  (Q_G)_t=t e^(2P)Q_x,  (Q_G)_x=t e^(2P)Q_t,
            lambda_G=lambda+2P+log t.
Differentiating the two G equations uses exactly the original Q conservation law, and the two displayed lambda equations verify the last term and its sign. An additive constant of Q_G or lambda_G can be fixed by one reference value. Periodicity of the new potential is NOT automatic. In the first pair one obtains
  P1=log(2cosh P0),  e^(2P1)dQ1=2dP0,
  P2=tau-P1,    Q2=q(t)sin x,   q=2t F',  q_tau=2t²F .
Thus the first G has no twist period. In the second pair P3=P2+log(Q2²+e^(-2P2)) is even, Q3=Q2/(Q2²+e^(-2P2)) is odd. The proposed (Q4)_x=t e^(2P3) (Q3)_t is odd and integrates to zero on the circle. It has a true periodic primitive; Q4 is even, P4=tau-P3 is even, and the final lambda quadrature is periodic. This closes both the wave-map and global momentum constraints on the intended compact vacuum, not on a twisted covering space. If an explicit quadrature is wanted, e^(2P3)dQ3=(1-e^(2P2)Q2²)dQ2+2Q2 dP2.

## Critical layer: the spatial gravitational term you cannot drop

Put r=e^P2 Q2. Exactly,
  P3=-P2+log(1+r²),  P4=tau+P2-log(1+r²),
  lambda4=lambda0+2log(Q2²+e^(-2P2)) .
For x=s sqrt(t) with s fixed, P2=tau/2+o(1), (P2)_tau→1/2, q→-1, r→-s. The errors are uniform for s in compact sets; tau is differentiated at *fixed x*, not along the moving observation curve. Let a=1/2. Direct differentiation gives
  (P4)_tau→1+a(1-r²)/(1+r²),
  e^P4(Q4)_tau→0,  t(P4)_x→0,
  t e^P4(Q4)_x→ -2ar/(1+r²),
where r denotes its limiting value -s. For the second component use the exact identity e^P3(Q3)_x=e^P2[(1-r²)(Q2)_x+2Q2(P2)_x]/(1+r²), multiplied by -t via G. For the last use the same gradient identity with tau in place of x; (Q2)_tau is negligible, while the angular orientation rotates across the layer. The true wave-map kinetic speed sqrt(P_tau²+e^(2P)Q_tau²), an invariant of the torus shape metric under changing the Killing basis, tends to 3/2 at the central orbit. At any fixed sufficiently small nonzero x it tends to k(x)=cos x/2: take P2=(1-k(x))tau+o(tau) and nonzero Q2 limit. Thus this is not a false spike from a marked-coordinate inversion. A fixed small measurement aperture and a point measurement cannot be silently interchanged.

The final spatial off-diagonal term t e^P4(Q4)_x remains of order ONE on a moving part of the layer, despite vanishing at the center and on each fixed neighboring orbit in the areal normalization. Merely squaring the kinetic Kasner profile gives a wrong energy. Adding the true spatial term yields a particularly simple observable. Exactly for sufficiently small t,
  Delta(t,x)=t(lambda4_t-lambda0_t)
    =4[(P2)_tau-(q_tau/q)r²]/(1+r²) .
Hence Delta(t,s sqrt(t))→2/(1+s²), independently checked by the four constraint terms above. In particular the spike height of the full density is 9/4, rather than the seed value 1/4. Both spacetimes are vacuum: Delta is a difference between reconstructed gravitational constraint densities, not material stress energy.

The central worldline, orthogonal to the symmetry orbits, is geodesic by reflection. Its proper time from the areal endpoint is T~c t^(21/16) with c>0. Indeed lambda4(t,0)=lambda0(t,0)-4P2(t,0)= (9/4)log t+const+o(1). At the center (Q4)_t=t q(t), so Q4 differs from its limiting value by O(t²); a constant local shear of the two Killing axes removes that value for the curvature computation. The three leading Kasner powers in proper time are then (5/21,-4/21,20/21). The Kasner curvature coefficient is valid here, not inferred only from those metric powers: all first x and mixed tx derivatives vanish at the reflection point. There (P4)_xx,(lambda4)_xx are O(t^-1+1+|log t|). Further, the Q equation at the reflection point implies t² e^P4 (Q4)_xx=O(t^1/2) from (Q4)_t=t q and t(P4)_t bounded. Thus all second spatial derivatives normalized by the two-time-derivative scale vanish in the local orthonormal Killing frame. Possible terms involving time rotation of that frame are controlled by e^P4 t (Q4)_t=O(t^1/2) and its tau derivative, also O(t^1/2) by the same exact expressions. The Bessel asymptotics give the limits and vanishing tau derivatives of the remaining normalized velocities. Consequently
  T^4 R_abcd R^abcd → -16(5/21)(-4/21)(20/21)=6400/9261 .
For comparison the smooth polarized seed at that same marked worldline has powers (-3/13,4/13,12/13), proper time exponent 13/16, and T_seed^4 K_seed→2304/2197. These coefficients use each spacetime's own proper time, not a comparison of coordinates labeled T across distinct metrics.

## Integrated and regulator-resolved measurements

For continuous chi supported in a fixed small neighborhood of x=0 excluding the other periodic spike,
  t^(-1/2) integral chi(x) Delta(t,x) dx →2 pi chi(0).
Proof: on a small neighborhood P2≥tau/2-C, |Q2|≥c|x| and |(P2)_tau| is bounded. The first term in Delta is bounded by C/(1+x²/t); the second has uniform bound C t²(1+|log t|) since q_tau/q=O(t²(1+|log t|)). Rescale x=s sqrt(t) and use ordinary dominated convergence. This is the coefficient of a **vanishing** O(sqrt(t)) localized excess in the unrescaled Hamiltonian measure, not a delta-function contribution of finite mass. The cutoff-free whole circle would also include the other separate spike; this choice isolates one.

Now make an explicit spatial sampling experiment, not a claim that a particular discrete nonlinear gravitational solver converges near a singularity. On a uniform circular graph of spacing h=2pi/M with shift sigma h relative to the geodesic, 0≤sigma<1, evaluate the same area-clock norm at graph vertices and form
  S=h/sqrt(t) sum_m chi((m+sigma)h) Delta(t,(m+sigma)h).
If h/sqrt(t) tends to a fixed ell>0, dominated summation and periodization of the Cauchy kernel give
  S → 2 pi chi(0) sinh(2pi/ell)/[cosh(2pi/ell)-cos(2pi sigma)] .
When h/sqrt(t)→0 the limit is 2pi chi(0) uniformly in the mesh offset: rescaled compact-interval Riemann sums of the uniformly converging profiles plus a uniform Cauchy tail prove it. If h/sqrt(t)→infinity, h→0, a vertex at the very center instead gives S~2 chi(0) h/sqrt(t) for chi(0) nonzero, whereas fixed 0<sigma<1 gives S→0. Upper bounds follow by summing C/(1+ell²(m+sigma)²); the uniformly small q_tau/q term is negligible after spatial summation.

If there is no marked origin, averaging sigma uniformly is the exact residual-translation experiment. Its mean is the continuum aperture integral times t^-1/2 for **every h**, by partitioning the circle into cells. At finite ell the limiting variance is
  8 pi² chi(0)²/[exp(4pi/ell)-1] ,
from the nonzero Fourier powers of the Poisson kernel. In the underresolved joint limit S instead converges to zero in probability for random shift (pointwise for every fixed sigma not zero), even though its mean still tends to 2pi chi(0). Rare offsets seeing the true central layer carry the mean. An unbiased ensemble mean is not typical successful resolution. This result concerns exact Einstein data read on a spatial graph, not a transfer of these claims to every quantum spin-network state.

The stock Lean leaf verifies the transformed Bessel coefficient, full kinetic-plus-spatial layer identity and actual Kasner/Riemann coefficient checks. The tiny SciPy replay evaluates the explicit solution and its physical aperture integral (for t=10^-8 the latter divided by sqrt(t) is 6.27930, approaching—not equal to—2pi). Constructing the spacetime, proving curvature domination and the limiting sampling/translation laws are analytical; they are not one end-to-end Lean spacetime theorem.
