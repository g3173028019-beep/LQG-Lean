[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical equal-area orthant: exact finite-level sum of squares and sharp quantum scale

For K=k+2 in 4N with K>6, let the four doubled puncture colours be j=K/4−1. Their common Wilson trace is sqrt2. Write X,Y,W=Z' for the three *actual* neighbour operators in the triangle of the HHR curved Gram (not the bare Z). The classical geometric target X=Y=W=1 fixes the single regular spherical tetrahedron with faces pi/2, genuine nonzero R³ pi²/8 volume and exactly vanishing bare transported triple. P=X−I,Q=Y−I,U=W−I. This note measures the *actual mean sum of squared Wilson-shape errors*
 H=P²+Q²+U²
on the entire physical fusion block (dimension K/4). It is not postulating that H itself is the bulk volume Hamiltonian. The local geodesic-volume deficit has Hessian (pi−2)H/4 at this shape. All three intermediate charges are read with the four external area eigenvalues held fixed. A single pair X,Y would fail to separate the point x=y=1,w=2 with singular curved Gram, and R has the opposite sign there.

## Finite exact algebra, including a dimension-independent lower bound
For the positively oriented triangle around W=Z', the true skein relation of horizon-fricke-flux.md and cyclic order-preserving homeomorphisms gives, for (i,j,k)=(X,Y,W), (Y,W,X), (W,X,Y),
 i[j,k]/(2sin theta)= (4I−(jk+kj)/2)/cos theta−2i_op,
where the prefactor i on the left is the imaginary unit and i_op on the right denotes the first CURVE of the cyclic triple. These exact relations can also be checked via the tridiagonal entries or unequal-word skein; the numerical checker compares all three signed identities on a small block, independently of the floor construction. Set S=P+Q+U, A=(P−Q)/sqrt2, B=(P+Q−2U)/sqrt6, T=A−iB, c=cos theta, u=2sin(theta)/sqrt3. The orthogonal change of three operators and the last equation imply
 H=T* T+S²/3+i([P,Q]+[Q,U]+[U,P])/sqrt3
  =T* T+S²/3+u[(9/c−6)I−(2+2/c)S−(S²−H)/(2c)].
The cross term is kept in symmetric order, with no commuting replacement: S²−H is the sum of the six length-two words in the distinct P,Q,U. Put
   L=1−u/(2c), A0=1/3−u/(2c), B0=u(2+2/c), D=u(9/c−6).
For theta=pi/K<pi/6 both A0,L>0. The EXACT finite operator square completion is
  L H = T* T + A0 (S−B0 I/(2A0))² + (D−B0²/(4A0))I.
Thus min spec H >= h_floor=(D−B0²/(4A0))/L. No semiclassical, coherent-state, principal-symbol, exact rank, or state-purity input goes into this inequality. Expanding h_floor gives 2sqrt3 theta−14 theta²+O(theta³); the bound need not be useful for the smallest few K. The leaf checks the noncommuting shape product sum and exact scalar square-completion; the Hilbert operator deduction still uses the stated finite skein. This corrects what a single pairwise Robertson estimate could miss if opposite signs cancel in a superposition.

## Matching upper bound from a true physical lattice wavefunction, not a free choice of uncertainty constants
In the actual fusion basis h=0,2,...,K/2−2, tau=(h+1)theta. Use gauge in which Y neighbouring entries are negative and angle phase exp(−i n phi), n=h/2. See Marché–Paul §3.2 formula for the sub-/super-diagonal, and the exact construction of W from those entries in the companion script. At tau0=pi/3, the axis components Bpar=1/sqrt6,Cpar=−1/sqrt6, rb=rc=1/sqrt3 give Y=4/3−(2/3)cos phi. The required angle is phi0=−pi/3, since R=−(2sqrt3/3)sin phi=1. The derivatives from those actual symbols are
   X_tau=−sqrt3, Y_tau=2/sqrt3, Y_phi=−1/sqrt3;
   dW=−dX−dY (Fricke gradient −1,−1,−1).
Let eta=2theta, t=(tau−tau0)/sqrt(eta) and D_t=−i d/dt. On smooth rapidly decaying envelopes about the selected phase, after extracting exp(−in phi0) one obtains the ordered leading operators
   (P,Q,U)/sqrt(eta) -> (−sqrt3 t, (2t+D_t)/sqrt3, (t−D_t)/sqrt3).
This follows directly by writing the tridiagonal coefficients at tau=tau0+sqrt(eta)t and shifting the envelope by ±sqrt(eta). The derivatives in tau come from the displayed diagonal plus shifted contributions, not a separately chosen canonical bracket. Coefficients of W are smooth rational trigonometric functions here: the apparent (x_h−x_(h+2))/sin(theta) cancels exactly to 4sin(tau+theta). Endpoints of the fusion interval are O(K) channels away. The constant-order oscillator form is
 H/eta -> (2/3)(D_t+t/2)²+(9/2)t².
Its lowest eigenvalue is sqrt3 with envelope g(t)=C exp[−(3sqrt3+i)t²/4]. Take the exact array psi_h=C_K exp(−in phi0) chi(tau) g(t), with chi smooth supported on an interior tau patch and identically one near tau0; it is an admissible normalized vector in the true four-puncture space. Taylor expansion of each finite shift through order eta gives P_i psi=sqrt(eta) odd_i g + eta even_i g + O(eta^(3/2)) in l² (coefficients here denote parity of the resulting functions). The constant, quadratic and second-derivative terms are even; t and d/dt give odd terms. All Gaussian moments are finite and the cutoff removes only exponentially small tails. Schwartz Riemann sums, including a fractional central lattice offset, converge to integrals with error of any fixed power (Poisson or repeated finite differences). The mixed inner products therefore vanish to the required order. This proves
   <psi,H psi>=2sqrt3 theta+O(theta²), and, with the global lower bound,
   min spec H = 2sqrt3 theta+O(theta²).
The floor and upper hence constrain EVERY ground vector, not only this variational vector: in the exact square completion ||T psi_ground||+||(S−B0/(2A0))psi_ground|| = O(theta), whereas each individual trace error has RMS only O(sqrt(theta)). For such a true minimizer the oriented curvature observable Gamma of horizon-curved-gram-readout.md has RMS deviation O(sqrt(theta)) about +1: use the polynomial skein expressions with 1/c bounded, telescope fixed noncommuting words about (1,1,1). Thus the probability of a wrong curvature sign is O(theta), and three sequential sufficiently coarse trace windows select the genuine geometric volume in the limit. No unique quantum bulk volume spectrum follows.

Illustrative short checker horizon_regular_shape_ground.py: from the explicit recoupling tridiagonals and exact finite two-route smoothing it checks both independently known spectra. The actual lowest eigenvalue divided by 2theta at K=128,512,2048 is 1.67169073,1.71677827,1.72822013 (limit sqrt3=1.7320508…); the last trial ratio is 1.73197399 and ground fidelity .99950684. No rate or excited-eigenvalue claims are based solely on the displayed eigenvalues.
