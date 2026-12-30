[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Triaxial Maxwell screen holonomy on the actual improved Bianchi-I bounce

This is a distinct physical observable from principal-axis quantum pair production. A generic nonprincipal null ray carries a physical, parallel-transported Maxwell screen along a time-varying direction on the local observer sky. We compute its first nonzero finite-bounce rotation and a specifically nonlinear LQC correction relative to the endpoint anisotropy chord. We use the original standard improved Hamiltonian (not modified LQC), massless scalar and small-triaxial-anisotropy solutions explicitly constructed in standard-bianchi-maxwell-axial-scattering.md. Primary Hamiltonian source: Wilson-Ewing arXiv:1711.10943 §III.A Eqs.36–40, adapted to lapse 1. This is test Maxwell geometric optics on the effective metric, not a prediction of full LQG electrodynamics, nor a CMB or other observational estimate.

## 1. Actual Hamiltonian anisotropy to second order, not an assumed shear law

Use the same exact initial family, with q_i=ε d_i, Σ d_i=0, their conserved directional charge gaps b_i−b_j=(q_i−q_j)v_B/v, and common scale factors at t=0. Let x=t/t_B, t_B=γλ/3. The isotropic solution has y=v_B/v=(1+x²)^−1/2, s=sin u=y, c=cos u=x/√(1+x²). By the exact pair-sum quadrature, the trace-free perturbation leaves mean phase/volume unchanged at linear order: y=y0+O(ε²), u=u0+O(ε²) on any fixed compact interval. Smooth parameter dependence of the original Hamiltonian solution on finite intervals also applies to derivatives there. Note that the exact bounce choice u(0)=(π+arg Σ exp(iq_i))/2 differs from π/2 only at cubic order.

Write η_i=ε d_i y and Ση_i=0. In the proper-time Hamiltonian, D_i=cos(u+η_i)[sin(u+η_j)+sin(u+η_k)]. Taylor-expand the actual directional rate:
\[
 D_i=2sc-(c²+2s²)η_i+\frac{sc}{2}\left(η_i²-\sum_jη_j²\right)+O(ε³).
\]
Mean subtraction cancels unknown common O(ε²) changes of s,c. Since H_i=(ΣD_j−2D_i)/(2γλ), one obtains
\[
 γλ\dot β_i=(1+s²)εd_i y-\frac{sc}{2}ε²(d_i²-\bar d²)y²+O(ε³).
\]
Here \bar d²=(Σ_i d_i²)/3. With β_i(0)=0, the actual solution satisfies
\[
 β_i(t)=εd_i F(x)+ε²(d_i²-\bar d²)B(x)+O(ε³),\quad
 F(x)=\frac{\operatorname{asinh}x+x/\sqrt{1+x²}}3,\quad
 B(x)=-\frac{x²}{12(1+x²)}.
\]
The derivative identities F'=(x²+2)/(3(1+x²)^{3/2}), B'=−x/[6(1+x²)²] make the integration explicit. The remainders are O(ε³) in C¹([-X,X]) for every fixed X>0. B is an even, truly charge-squared anisotropy component, absent from a log-scale straight path with fixed shear direction. This expansion is not uniform to x=∞; limits below are sequential in ε then X.

## 2. Exact observed polarization transport

The diagonal Bianchi-I metric ds²=−dt²+Σ a_i²dx_i² has comoving geodesic observers and orthonormal tetrads e_0=∂t, e_i=a_i^{-1}∂_i. These spatial tetrads are parallel transported along each observer's proper time and tied to the homogeneous Killing directions, providing a physical endpoint frame convention. A null ray has conserved spatial covector k_i and observed energy E=√(Σ k_i²/a_i²)>0, unit direction n_i=k_i/(a_i E). Let N=(n_i) at t=0, with all components nonzero for generic ray. Write the physical transverse Maxwell polarization as a unit three-vector P on the comoving screen P·n=0, using the permissible null-vector gauge to set its temporal tetrad component to zero. Maxwell geometric optics in the original metric gives transport in this gauge
\[
 \dot n_i=(H_n-H_i)n_i,\quad H_n=\sum_j H_j n_j²,\qquad
 \dot P_i=n_i\sum_j H_j n_j P_j=-n_i(P\cdot\dot n).
\]
To see the second equation directly, in the comoving tetrad the only relevant connection coefficients are ∇_{e_i}e_0=H_i e_i, ∇_{e_i}e_i=H_i e_0, and ∇_{e_0}e_i=0. Hence the temporal component of the transported representative fixes the longitudinal gauge addition, and its spatial projection gives the displayed equation. It preserves P·n=0 and |P|=1, as is also checked by the finite algebra. It is exactly the Levi-Civita parallel transport of P on the round unit direction sphere (tangential derivative zero), not just a coordinate rotation of spatial polarization.

For observed endpoint directions n_- and n_+, compare the actual screen transfer with the rotation obtained by parallel transport on their unique shorter great-circle arc. Small ε ensures non-antipodal endpoints and a simply connected local sky chart. Their relative screen rotation is the oriented spherical area enclosed by the actual path followed by the reverse reference arc, modulo 2π; use the convention giving positive angle to positive orientation at N. This is an endpoint polarization-frame comparison, operationally defined with the same observer tetrads and measured endpoint directions. It does not assume that the reference curve is another actual light ray.

## 3. Compute the physical rotation on a fixed symmetric proper-time interval

The exact sky map from anisotropy is n_i=N_i exp(−β_i)/|N exp(−β)|; isotropic expansion cancels. Use local gnomonic coordinates Z=n/(N·n)−N on the tangent plane at N. Great-circle arcs map to straight line segments. Let μ=Σ N_i²d_i, μ2=Σ N_i²d_i², and tangent vectors
\[
 U_i=-N_i(d_i-\mu),\quad V_i=-N_i(d_i²-\mu_2).
\]
Expanding the exact gnomonic ratio (not replacing the sphere by the wrong tangent transport law) gives
\[
 Z=εF U+ε²[(B-F²/2)V+F²\mu U]+O(ε³).
\]
Its actual signed area is computed by the local sphere area form, which in gnomonic coordinates equals Euclidean oriented area times (1+|Z|²)^−3/2. On the shrinking loop, this multiplier is 1+O(ε²). All curves lie O(ε) from N and the difference from their leading U-direction is O(ε²), with uniform C¹ expansions; the leading signed area is order ε³. Replacing the form by its Euclidean value therefore changes the area only beyond cubic order. Equivalently use its smooth local primitive and line-integral Taylor expansion, avoiding any need to assume a simple loop globally.

For the actual motion x from −X to X and reversed straight gnomonic chord, F is odd increasing and B even. Put C=B−F²/2. The area to leading order is oriented det(N,U,V) times
\[
 ε³\int_{-X}^X F'(x)[C(X)-C(x)]dx.
\]
This follows immediately by integrating \frac12\oint\det(N,Z,dZ), or by integrating the transverse separation from the endpoint chord; the ε² corrections along U do not affect cubic area. The exact oriented determinant is
\[
 \mathcal D=N_1N_2N_3(d_2-d_1)(d_3-d_1)(d_3-d_2).
\]
For example, it is the product of n components and the Vandermonde determinant of the matrix of rows (1,d_i,d_i²); subtracting common weighted means from the last two columns does not change it. Thus the physical relative screen angle, to first nonzero order, is
\[
 \Theta_{\rm geo}(ε;X)=-ε³\mathcal D\left[\frac23 F(X)^3+I(X)\right]+O_X(ε^4),
\]
where
\[
 I(X)=\int_{-X}^X F'(x)[B(x)-B(X)]dx
 =\frac1{18}\left[Y+\frac23Y³-(1-Y²)\operatorname{asinh}X\right],\qquad
 Y=\frac{X}{\sqrt{1+X²}}.
\]
The integrand is strictly positive in the interior for X>0: F'>0 and B−B(X)=(1/12)[(1+x²)^−1−(1+X²)^−1]>0. The primitive uses ∫(1+x²)^−3/2 dx=x/√(1+x²) and ∫(1+x²)^−5/2 dx=Y−Y³/3. Also ∫F'(F(X)²−F²)/2=2F(X)^3/3 exactly. Both terms are positive. If the charge offsets are pairwise distinct and all ray components nonzero, \Theta_geo cannot vanish for sufficiently small nonzero ε at any fixed X>0.

This is cubic, not linear in weak shear. In an exactly axisymmetric solution q_i=q_j, symmetry of the original equations forces β_i−β_j=0 with our initial conditions; hence the sky path lies in a fixed central plane, and the relative great-circle angle is exactly zero. The same is true for any ray with one k_i=0. These are exact special sectors, not assumptions hiding the generic rotation. Spatial sign reflection of one directional covector flips \mathcal D, and so the result is not a parity-violating Maxwell effect.

## 4. Isolate the physical effect of the LQC second-order shear profile

One can also use the endpoint-defined reference in log anisotropy space rather than a sky geodesic: join β_i(−X) and β_i(X) by an affine segment, and map that segment to the sky by the same normalized exponential map. This reference has exactly the same physical endpoint directions and isolates the effect of following a curved path in traceless log scales instead of any fixed-direction interpolation between those measured endpoints. It is an explicitly defined comparison protocol, not an assertion that an alternative GR solution has the very same bounce data.

Through second order the segment is β_i^{ref}=εd_i F(x)+ε²(d_i²−\bar d²)B(X) after the monotone parametrization by F(x). In sky coordinates the second-order coefficient is C_ref=B(X)−F²/2. Subtracting the common normalization-induced curvature term gives
\[
 \Theta_{\rm log\ chord}(ε;X)=-ε³\mathcal D\,I(X)+O_X(ε^4).
\]
Thus the quantum-Hamiltonian second-order shear profile contributes a nonzero independent observed polarization transfer relative to this fixed-direction reference. It cannot be extracted from asymptotic Kasner exponents alone. The coefficient has a finite sequential large-window limit lim_{X→∞} I(X)=5/54. This is not a claim of the exact infinite-time rotation at fixed nonzero ε, because F(X) grows logarithmically. For X=1 one obtains F≈0.5294934561, I≈0.02789568045; direct quadrature of the positive integrand reproduces I. For offsets (-1,0,1) and N=(1,1,1)/√3, \mathcal D=2/(3√3), so the specifically nonlinear term has magnitude ≈0.01073705 |ε|³ radians on [-t_B,t_B]. This example is only an illustration of the strict analytic coefficient, not the basis for the theorem.

## Proof boundary

StandardBianchiPolarizationHolonomy.lean is the independent finite-core exact algebra checking actual screen constraint preservation, the first and second gnomonic coefficients, the determinant/Vandermonde and the profile difference. The ODE Taylor argument, sphere holonomy/curvature theorem, area expansion, quadrature and physical interpretation in this note are analytic (not claimed checked by Lean). This packet and the previous axial photon scattering use the same genuine standard-LQC massless scalar effective family but distinct observations and distinct physical polarization mechanisms. No whole build, no new paper correction, no claim of full LQG propagation.