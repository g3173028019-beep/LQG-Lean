[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A physical bifurcation of singular orbits under arbitrarily small, constraint-satisfying periodic vacuum data

The number of exceptional high-velocity Gowdy orbits need not be stable under small smooth perturbations on a regular Cauchy slice. Here a single explicit, symmetry-preserving two-Fourier-mode family has two true exceptional orbits on one side of a parameter, six on the other, and a **cubic-merger spike** at the transition. The full gravitational Hamiltonian density has an explicit joint resolution law with x/t^(1/3) and mu/t^(2/3), not the simple-root sqrt(t) profile of the earlier fixed Bessel example. The construction uses the classical inversion/Ernst mechanism of [Rendall–Weaver](https://arxiv.org/abs/gr-qc/0103102). It is not a claim that generic Gowdy dynamics is ill-posed: at every regular time the two-polarization vacuum Cauchy data and developments depend smoothly on mu. Nor does it follow from moving a spike by a residual rigid translation; the *number* of exceptional orbits changes.

## Explicit compact Cauchy family

Keep the areal Einstein metric and I/G/I/G maps in continuum-gowdy-spike-sampling.md. Let
  B_n(t)=-(pi/2)Y_0(nt)+(EulerGamma+log(n/2)) J_0(nt),
  k_1=-3/8+mu/2,   k_3=3/8,
  P0=k_1 B_1(t) cos x+k_3 B_3(t)cos(3x),   Q0=1,
where |mu|<1/8. For n=1,3 the exact Bessel equations give B_n=tau+O(t²(1+tau)), (B_n)_tau=1+O(t²(1+tau)). The base velocity coefficient k_mu(x)=k_1 cos x+k_3 cos(3x) has zero mean and |k_mu|<1. All base and final solutions live on ordinary T³. As before P1=log(2cosh P0), P2=tau-P1, and the first dual potential is the *true periodic* primitive
  Q2=sum_{n=1,3} (2k_n/n)t B'_n(t)sin(nx) .
It converges in every finite spatial C^m norm to
  q_mu(x)=(3/4-mu)sin x-(1/4)sin(3x)=sin x[sin²x-mu],
  q_mu'=-2 k_mu,      (Q2)_tau=-2t²(P0)_x .
Even P2 and odd Q2 imply even P3, odd Q3; the second potential Q4 has a periodic spatial primitive since (Q4)_x is odd. All required lambda/momentum periods vanish by the same reflection. This parity argument is important: blindly translating the intermediate dual potential by an arbitrary constant in an arbitrary seed need not preserve compact boundary conditions. Fixing integration constants, all these smooth data on any *fixed regular* compact time slab, including the completed Q4 and lambda4, differ by O(|mu-mu'|) in every specified finite C^m norm. The completion uses inverse powers only of positive finite functions on that slab.

For nonzeros of q_mu with k_mu≠0, the final invariant areal wave-map speed tends to |k_mu(x)|. At a simple zero of q_mu, it tends to 2-|k_mu(x)|, strictly larger, even if Q2(t,x) is not identically zero at nonzero t. Indeed Q2(t,x)=O(t²(1+tau)) there and r=e^P2 Q2 tends to zero; t e^P2 |(Q2)_x|=O(t^|k_mu|). These estimates and the exact Q3 derivative establish the speed rather than only the P4 coordinate component. At a point k_mu=0 with q_mu≠0, P0=O(t²(1+tau)), tanh(P0) is small, q_mu'=0 and (Q2)_x=O(t²(1+tau)); the off-diagonal kinetic term also tends to zero. Hence there is no uncounted exceptional point just from the change of sign of k_mu. The speed is the norm of the torus-shape velocity, invariant under changing a marked Killing basis.

For mu<0 only the two simple zeros x=0,pi occur. For mu>0 four further simple zeros with sin²x=mu join them. Thus two arbitrarily close, genuinely constraint-satisfying initial data sets have two versus six singular-speed exceptional orbits, a distinction unchanged by relabeling the spatial circle. At mu=0 the two remaining zeros at 0 and pi are both cubic. At x=0, P0=O(t²(1+tau)), Q2=0 and (Q2)_x=O(t²(1+tau)), so the final invariant speed tends to **2** while the neighboring fixed-orbit speed tends to zero as x→0. The exact lambda4=lambda0+2log(Q2²+e^-2P2) gives lambda4=4log t+constant+o(1) on the central reflection geodesic. Its proper time is proportional at leading order to t^(7/4), and its actual leading Kasner exponents are (3,-2,6)/7. Spatial curvature errors vanish on the normalized central scale: (P2)_xx=O(t²(1+tau)²) there, e^(2P2)(Q2)_x²=O(t²(1+tau)²), and (Q4)_xx=O(t²(1+tau)) from the explicit second dual gradients. The diagonal lambda0 spatial derivatives grow at most polynomially in tau, killed by t². The time shears also vanish since (Q4)_t(t,0)=t(Q2)_x=O(t³(1+tau)). Thus T^4 K→576/343 there, not a mere relabeling of a regular spatial metric.

## Joint critical scaling and its integrated physical signal

Consider the *true* full gravitational constraint-density excess Delta=t(lambda4_t-lambda0_t), using the same seed at each mu. With r=e^P2 Q2 and v2=(P2)_tau,
  Delta=4[v2-r e^P2 (Q2)_tau]/(1+r²).
Time derivatives in this formula are at **fixed mu and x within each actual spacetime**. Only then do we compare measurements with mu=nu t^(2/3), x=t^(1/3)s. For fixed nu and s, k_mu(x)tau→0, P0→0, e^P2~1/(2t), v2→1, and
  q_mu(x)/t → s³-nu s,   (Q2-q_mu)/t=O(t(1+tau)).
Hence the joint measured profile is
  Delta(t,t^(1/3)s;nu t^(2/3)) → 4/[1+(s³-nu s)²/4] .
This also describes the bifurcation in a resolution-limited measurement: for nu>0 the maxima are at 0,+sqrt(nu),-sqrt(nu), whereas for nu≤0 there is only the central maximum. Their angular separation is of order sqrt(mu); the critical single-spike width is t^(1/3). A derivative *along* the varying parameter would add a term not present in Einstein's Hamiltonian and would be a different experiment.

There is a full aperture result, not just pointwise asymptotics. For continuous chi supported sufficiently close to x=0 and no other far spike,
  t^(-1/3) integral chi(x) Delta(t,x;nu t^(2/3)) dx → chi(0) C(nu),
  C(nu)=integral_R 4/[1+(s³-nu s)²/4] ds .
For bounded nu the convergence is locally uniform in it. Proof details for tails matter here. The second term of Delta is uniformly O(t(1+tau)) on a fixed neighborhood since |r|/(1+r²)≤1/2 and e^P2≤1/(2t). For |x|≤tau^-1, k_mu=O(x²+|mu|), so e^P2 is bounded below by c/t. Outside |x|≤C(nu)t^(1/3), one has |q_mu|≥c|x|³, and the O(t²(1+tau)) correction to Q2 is negligible relative to |x|³. Thus in this intermediate region the rescaled first term has a common C/(1+|s|^6) envelope; handle a fixed compact s interval separately. In the remaining fixed neighborhood tau^-1≤|x|≤epsilon, restrict epsilon so |k_mu|<kappa<1/4. Then e^P2≥c t^(-1+kappa) and |Q2|≥c tau^-3, so the integrated first term here is O(t^(2-2kappa) tau^6)=o(t^(1/3)). This proves tightness and justifies integration through the merger. The unrescaled excess again vanishes; it is not a material delta source.

Exactly C(0)=8*pi*2^(1/3)/3, by the beta integral of (1+u^6)^-1. In the iterated large-|nu| limits the profile records the number and slopes of its merged roots:
  C(nu)~16pi/nu  (nu→+infinity),    C(nu)~8pi/|nu| (nu→-infinity).
Indeed put s=sqrt(|nu|)z. The sharp Cauchy kernel about the simple zeros of z³-sign(nu)z has limiting mass proportional to sum 1/|3z²-sign(nu)|, respectively 2 versus 1. Outside small disjoint root neighborhoods its contribution is lower order by direct integrable tail estimates. These are limits of the **joint cusp scaling function**, not an unproved exchange with fixed mu, whose individual simple poles have velocity-dependent asymptotics.

The stock Lean leaf verifies the exact harmonic primitive, cubic root locus, true split slopes and Kasner curvature coefficient. The short SciPy replay evaluates actual finite-time Bessel data rather than plotting the proposed normal form twice. The Einstein transformations, endpoint speed and joint integrated-limit proof remain analytic. No claim of generic stability/instability in every Gowdy spacetime or in full LQG.
