[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual overlapping curvature wall and quantum bounce in K-quantized Bianchi II

## Result and scope
The standard Bianchi-I LQC bounce Kasner map and the classical Bianchi-II wall map can be applied separately when their active intervals are separated. Here we do not use that approximation. For the actual K-quantized Bianchi-II effective Hamiltonian with nonzero massless-scalar clock, there is an analytic family with a simultaneous extremum of the wall curvature and the volume bounce. As the invariant spatial curvature at the bounce crosses a sharp threshold, the distinguished directional scale factor changes from a single local minimum to a local maximum flanked by two distinct directional minima; the volume remains a strict central bounce. The nearby three-turning-point structure persists under small full constrained initial-data perturbations. This is a concrete nonlinear overlapping-wall phenomenon, not a map order convention, not a claim to refute the source (which explicitly scopes its separated transitions), and not a claim of all-time Kasner scattering.

Primary source: E. Wilson-Ewing, [arXiv:1711.10943](https://arxiv.org/abs/1711.10943), Eqs.8–10 canonical variables, Eq.22 classical wall, Eqs.36 and 41 actual K-quantized effective Hamiltonian. The latter retains the same exponential Bianchi-II spatial-curvature potential. It is crucial here that this term is kept in the Hamiltonian throughout the bounce. Work in the source's fiducial unit convention ℓ_o=1 (a constant cell change has no effect on the local results). Let κ=8πG, λ=√Δ, γ>0. Transform from the source's lapse v to proper time. Set v=√(p1p2p3), α_i=ln a_i, q_i=ln p_i, k_i=γ K_i p_i, b_i=λk_i/v. The proper-time Hamiltonian and constraints are
\[
 C=-\frac{v}{κγ²λ²}S(b)+\frac{P_\phi²}{2v}+\frac{e^{4\alpha_1}}{4κv}=0,\quad
 S=\sum_{i<j}\sin b_i\sin b_j .
\]
The proper-time wall energy is U=e^{4α1}/(4κv). The fiducial conventions and coefficient reproduce Eq.41 after multiplication by v. Define the dimensionless physical wall contribution L=κγ²λ² U/v=γ²λ²a1⁴/(4v²)>0, and dimensionless matter contribution M=κγ²λ² P_\phi²/(2v²)>0. Constraint S=M+L. In the invariant Bianchi-II spatial frame normalized by its unit structure constant, n=a1/(a2a3), spatial scalar curvature \mathcal R^(3)=−n²/2, so L=−γ²λ²\mathcal R^(3)/2. This is a physical nonnegative curvature parameter, not merely an arbitrary potential multiplier.

## 1. Actual Hamilton equations in convenient variables

The source's canonical brackets imply {k_i,q_j}=κγ δij. Use dimensionless proper time z=t/(γλ) and primes d/dz. Write D_i=∂S/∂b_i=cos b_i(sin b_j+sin b_k). Then q_i'=D_i and h_i:=α_i'=(D_j+D_k-D_i)/2; (\ln v)'=(ΣD_i)/2. Differentiate C with respect to q_i at fixed k_j, using ∂q_i v=v/2, ∂q_i b_j=−b_j/2, ∂q_i α1=s_i/2 with s=(-1,1,1). On the actual C=0 shell,
\[
 b_i'=-S+\tfrac12\sum_j(b_j-b_i)D_j+2s_i L,\qquad
 L'=L(4h_1-2\sum_i h_i).
\]
For example κγλ/v times ∂C/∂q_i yields -S+(Σ b_j D_j)/2+2s_i L, after combining gravitational, matter, and wall derivatives using C=0. Subtracting b_i v'/v produces the stated equation. This explicit wall force is absent in the Bianchi-I model. Also M'=-2M Σh_i and P_\phi'=0. The full Hamiltonian conserves C; the displayed reduced equations are not imposed as an independent phenomenological system. Proper time is physical, and P_\phi>0 makes φ strictly increasing (φ̇=P_\phi/v) so every finite-time directional turning point is equally a relational-clock turning point.

Choose any 0<L(0)=w<3, any v_B>0, LRS spatial data a2=a3 positive with a1/a2²=2√w/(γλ), a1 a2²=v_B (unique positive solution), all b_i(0)=π/2, and P_\phi²=2v_B²(3−w)/(κγ²λ²)>0. These are actual regular initial data in the original constraint; C=0 and every D_i=0. By the interchange symmetry of axes 2 and 3, LRS b2=b3 and a2=a3 persist. Let b=b1 and c=b2=b3 for the following formulas. Then the exact equations are
\[
 \begin{split}
 S&=2\sin b\sin c+\sin²c,\\
 D_1&=2\cos b\sin c,\quad D_2=\cos c(\sin b+\sin c),\\
 h_1&=\sin(b-c)+\sin c\cos c,\quad h_2=h_3=\cos b\sin c,\\
 b'&=-S+(c-b)D_2-2L,\qquad c'=-S+\tfrac12(b-c)D_1+2L,\\
 L'&=L(2h_1-4h_2).
 \end{split}
\]
The right sides are real analytic. Existence/uniqueness gives an analytic solution in z and w near any w∈(0,3). In fact the original solution extends to every finite z: all logarithmic p derivatives are uniformly bounded by 2, positive p_i remain bounded away from zero on finite intervals, and C implies 0<L<3 since M>0 and S≤3. The b_i equations have bounded affine-linear growth in the b_j differences on finite intervals; Gronwall prevents divergence. This guarantees finite-proper-time continuation, not a statement about all asymptotic states or geodesic completeness.

The exact simultaneous-bounce solutions have p_i(-z)=p_i(z) and b_i(-z)=π-b_i(z). The transformation is a symmetry of the above constrained equations: S invariant, D sign-reversed, b_j−b_i sign-reversed, hence their product unchanged, while h_i reverse. The initial data are fixed and uniqueness gives the reflection. In particular h_i odd and L even. With φ(0)=0, the monotone physical scalar is odd.

## 2. Invariant threshold at the coincident bounce

At z=0, b'=a=−3−2w and c'=d=−3+2w. Differentiating the true h_i:
\[
 h_1'(0)=3-6w,\quad h_2'(0)=h_3'(0)=3+2w,\quad
 (\ln v)''(0)=9-2w>0,\quad L''(0)=-w(6+20w)<0 .
\]
Hence the physical volume has a strict proper-time minimum and spatial curvature magnitude a strict local maximum at the same instant for every 0<w<3. This is a family with genuinely overlapping quantum and curvature-wall dynamics. The wall exponent a1 itself can have either a minimum or maximum: h1'(0)>0 for w<1/2, <0 for w>1/2. In invariant curvature units the critical value is |\mathcal R^(3)(0)|=1/(γλ)². Normal observers at the zero-expansion instant measure tidal curvature R_{\hat0i\hat0i}=−(h_i'+h_i²)/(γλ)². Thus above threshold there is compressive geodesic deviation along axis 1 at the volume bounce, but positive instantaneous separation acceleration along both transverse axes; the central normal Ricci contraction is negative, R_{\hat00}=−(9−2w)/(γλ)². The intrinsic spatial-curvature sign and units are fixed by U, not inferred from the scalar density.

## 3. Exact cubic jet and the three-turning-point bifurcation

At the central point, all even derivatives of b−π/2,c−π/2 vanish by the reflection symmetry. The needed actual Hamiltonian derivatives are obtained without a surrogate dynamics:
\[
 S''=-2(a²+2d²),\quad
 b'''=-S''-4d(d-a)-2L'',\quad
 c'''=-S''-2a(a-d)+2L''.
\]
The product derivatives use D_1'(0)=−2a,D_2'(0)=−2d. Expanding gives b'''=32w²+36w+54, c'''=−32w²−60w+54. Expansion of h_1=sin(b-c)+sin c cos c then gives
\[
 h_1(z;w)=(3-6w)z+C(w)z³+O(z^5),\qquad
 C(w)=16w³-8w²+62w-27 .
\]
At w=1/2, the exact jets are (a,d,b''',c''')=(-4,-2,80,16) and C=4. Thus h_1≈4z³: the critical direction has a strict quartic (flat second derivative) minimum, not an inflection or an entire static direction.

Let δ=w−1/2. The real analytic odd h_1 factors as z F(z²,δ), with F(0,δ)=−6δ and F_r(0,0)=4. The analytic implicit function theorem gives a unique nearby root r(δ)=3δ/2+O(δ²) of F(r,δ)=0. In a sufficiently small neighborhood F_r stays positive. For δ<0, r<0 and only the central turning point is real (a strict minimum). At δ=0, that minimum is quartic. For sufficiently small δ>0, r>0, yielding exactly three nearby turning points:
\[
 z=0,\quad z_\pm=\pm\sqrt{3δ/2}\,[1+O(δ)] .
\]
The center becomes a strict local maximum of a1; at z_±, derivative h_1'=2r F_r>0, so both are strict local minima. The transverse scales and volume retain central strict minima, with no new zeros of their expansion rates sufficiently close to the center by nonzero first derivatives. Integrating the actual h_1 expansion gives the directional log-scale depth to each minimum:
\[
 \alpha_1(z_\pm)-\alpha_1(0)=-\frac94δ²+O(δ³).
\]
This follows from -3δ z²+(C/4)z⁴+O(z⁶) and z²=3δ/2+O(δ²). Since φ is a strictly monotone clock, the same ordering/minima and depth are physical relational observables, not lapse-dependent extrema.

For any fixed sufficiently small δ>0, all three h_1 roots are simple and separated. Choose disjoint closed proper-time neighborhoods around them with derivative signs bounded away from zero and opposite signs at boundaries. Smooth dependence of the original full Bianchi-II Hamiltonian ODE on constrained data then preserves one root in each neighborhood for all sufficiently small perturbations, including non-LRS phase data; keep P_\phi>0 and solve the constraint for its value smoothly. The central volume minimum also persists by the same argument. Thus exact coincidence/reflection aids analytic derivation but the nearby three-turning-point phenomenon itself is open, not confined to a fine-tuned symmetry surface.

## 4. What this establishes and does not establish

This resolves a physically concrete local overlap sector of the original improved K-model where the curvature wall cannot be discarded while applying a Bianchi-I quantum map. One resolves the local directional transition directly by the actual Hamiltonian, identifies the intrinsic-curvature threshold and computes the proper-time and relational depth. The result does not claim that the original separated-map approximation is wrong within its stated nonoverlap domain, or that it predicts the global number of later Bianchi-II walls. Global in/out Kasner scattering, Bianchi IX multiwall overlap, and a proof from the quantum constraint beyond effective dynamics remain not established here.

The sibling BianchiIICoincidentWallBounce.lean provides exact rational algebra for the true central acceleration, curvature sign, both third-phase derivatives, cubic coefficient, critical jets, and the leading bifurcation/depth. Analytic Hamiltonian reduction, ODE uniqueness/global finite-time existence, implicit-function bifurcation, open stability and tidal interpretation are in this note and not claimed kernel-checked. Target only the finite Std leaf.