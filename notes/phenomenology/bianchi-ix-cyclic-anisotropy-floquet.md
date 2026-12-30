[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True homogeneous gravitational anisotropy Floquet stability of the large closed K-quantized LQC cycles

## Scope and main result

Consider the actual **K-quantized Bianchi IX** effective Hamiltonian with the unmodified IX curvature potential in Wilson-Ewing [arXiv:1711.10943](https://arxiv.org/abs/1711.10943), Eqs.28,36,42, and nonzero homogeneous massless scalar. The isotropic branch is a positively curved cyclic effective spacetime. We linearize the *actual physical homogeneous trace-free geometry degrees* of this Bianchi-IX Hamiltonian, rather than impose a spectator field equation on the isotropic background. For sufficiently large maximal scale factor compared to the polymer length, both independent homogeneous diagonal shear modes have a strictly elliptic Floquet monodromy, with an exact leading singular trace separation from −2. This is linear stability in those physical modes, not full nonlinear Bianchi IX stability, tensor inhomogeneous perturbations, or a general closed LQC quantum-state claim. It differs from the proven instability of an independent continuum spectator scalar on the flat negative-Λ periodic effective background; the closed curved homogeneous shape oscillator and its boundary resonance are different dynamics.

## 1. Original isotropic closed K-model and actual linearized anisotropy equation

Use κ=8πG, μ=γ√Δ and fixed fiducial unit convention ℓ_o=1 as in the earlier Bianchi-II proofs. Write a_i=a e^{β_i}, Σβ_i=0, v=a³. The actual K-quantized Hamiltonian with lapse v is
\[
 C_{v}=-v²S(b_i)/(\kappa\mu²)+P_\phi²/2+U_{IX},\quad
 S=\sum_{i<j}\sin b_i\sin b_j,\quad
 U_{IX}=\frac{a^4}{4\kappa}\left[\sum_i e^{4\beta_i}-2\sum_i e^{-2\beta_i}\right].
\]
This is the source's original Eq.28 IX potential in traceless coordinates, plus the holonomy Eq.36 retained in Eq.42; the proper-time generator is C=C_v/v. No matter-sector effective anisotropy potential is invented. The expansion of the actual curvature potential is
\[
 U_{IX}=-3a^4/(4\kappa)+(a^4/\kappa)\sum_i\beta_i²+O(a^4|\beta|³).
\]
The isotropic branch b_i=u and β_i=0 satisfies
\[
 \sin²u=\mu²\left(\frac{\kappa P_\phi²}{6a^6}
                             -\frac{1}{4a²}\right),\quad
 H=\dot a/a=\sin u\cos u/\mu .
\]
Let a_R^4=2κ P_\phi²/3 be the true isotropic recollapse, ε=\mu/(2a_R), q=a/a_R, y=q². In conformal time dη=dt/a, the exact expanding half-cycle satisfies
\[
 s²:=\sin²u=\epsilon²\frac{1-y²}{y³},\qquad
 \frac{dy}{d\eta}=\sqrt{1-y²}\sqrt{1-s²}.
\]
The bounce is y=r∈(0,1) with r³=\epsilon²(1-r²), and recollapse y=1. Both turning points are simple zeros of the squared derivative and are actual Hamiltonian extrema: the mean phase evolves continuously through s²=1 at the bounce and through s²=0 at recollapse with nonzero derivative. This follows also from the underlying \dot u equation by differentiating the strict monotone right side in y on the smooth nonstationary branches; the original Hamiltonian derivative fixes the nondegenerate endpoint curvatures. The quadrature is integrable at both endpoints, and by time reversal the scale factor and s² repeat periodically. The scalar clock increases monotonically across cycles; it is the geometry, not the scalar value, that is periodic. The physical large-volume regime is ε→0, equivalently r~ε^{2/3}→0.

For the trace-free linear perturbation, let K_i=v b_i, \delta K_i=K_i-\frac13Σ K_j. Their actual proper-time evolution follows from the canonical potential derivative. In dimensionless proper time z=t/μ, the common gravitational mean-phase contribution cancels in \delta K_i'. At first order the exact curvature term yields
\[
 (\delta K_i)'_z=-\frac{\kappa\mu²}{v}(\partial_{\alpha_i}U_{IX})^\mathrm{tf}
               =-2\mu² a\,\beta_i .
\]
This uses \partial_{q_i}\beta_j for q_i=ln p_i: the trace-free part of \partial_{q_i}U is the negative trace-free part of \partial_{\alpha_i}U, since α_i=(q_j+q_k−q_i)/2. Meanwhile expansion of the true directional triad rates gives (\beta_i)'_z=(1+\sin²u)\delta K_i/v. The \beta_i linear perturbations do not source the mean or scalar at first order because the potential and the polymerized Hamiltonian have zero first variation in trace-free variables at isotropy. The trace-free two-dimensional subspace therefore has two identical independent linear physical shape modes.

For one such mode define p=\delta K/(μ a_R²), a constant scaling of its actual conjugate momentum. In physical conformal time the exact linear subsystem is
\[
 \frac{d\beta}{d\eta}=\frac{1+s²}{y}\,p,\qquad
 \frac{dp}{d\eta}=-2y\,\beta .
\]
The symplectic pair differs from the original shape coordinate/momentum only by constant normalization; the displayed linear system has trace zero and unit determinant evolution. It is not the GR spectator scalar equation: the actual holonomy factor 1+s² multiplies the kinetic coefficient while the actual IX curvature controls the restoring term. Reflection of the isotropic background about recollapse reverses p and leaves β unchanged for its linear system. Let half-transfer be A=[(a,c),(b,d)] in column notation with determinant one; the reflected second-half transfer is J A^{-1}J, J=diag(1,−1). Thus the true full-cycle trace is 4a d−2.

## 2. Singular comparison in the actual increasing physical scale variable

On the expanding half-cycle use y∈[r,1]. Then the true linear system becomes
\[
 \beta_y=A_r(y)p,\quad p_y=-B_r(y)\beta,\quad
 A_r=\frac{1+s²}{y\sqrt{1-y²}\sqrt{1-s²}},\quad
 B_r=\frac{2y}{\sqrt{1-y²}\sqrt{1-s²}},\quad
 s²=\frac{r³(1-y²)}{(1-r²)y³}.
\]
The endpoint singularities are integrable for every positive r and reflect the actual smooth turning points of y; the half-transfer in η is equivalent. At r=0 the regular comparison pair from y=0 is explicit:
\[
 \beta_0(y)=\sqrt{1-y²},\quad p_0(y)=-y²,\quad
 A_0=1/[y\sqrt{1-y²}],\quad B_0=2y/\sqrt{1-y²}.
\]
This solves the equations exactly, with regular initial values β0(0)=1,p0(0)=0. Crucially at recollapse β0(1)=0,p0(1)=−1: the homogeneous closed anisotropy sits at a singular boundary resonance, so a generic open instability-band argument from a flat spectator does not apply. We must calculate its true small-r detuning, including the polymerized kinetic factor.

Let (β_N,p_N) solve the true r>0 system with initial values (1,0) at the bounce, and (β_D,p_D) with values (0,1). Their exact Volterra equations are
\[
 \beta_N=1-\mathcal T_r\beta_N,\quad
 \beta_D=I_r-\mathcal T_r\beta_D,\quad
 I_r(y)=\int_r^y A_r(s)ds,\quad
 (\mathcal T_r g)(y)=\int_r^y A_r(s)\int_r^s B_r(u)g(u)du\,ds .
\]
For r≤y, s²(y)≤(r/y)^3 by the exact positive factor (1−y²)/(1−r²). On [r,1/2] one has ∫_r^y B_r(u)du≤C y², using \sqrt{1-(r/u)^3}^{-1}≤C√{u/(u-r)}. Hence a Volterra majorant for the double kernel is
G_r(y)=A_r(y)\int_r^yB_r(u)du≤C y/\sqrt{1-(r/y)^3}.
It has uniformly bounded integral and its integral on [r,δ] is O(δ²) independent of r≤δ (split [r,2r] and [2r,δ]). On [δ,1], A_r,B_r converge to A0,B0 with integrable uniform endpoint bound O_δ((1-y)^{-1/2}) for small r. These estimates give factorial bounds \|\mathcal T_r^n\|≤(∫G_r)^n/n! and a uniform Neumann series, as in the earlier cyclic Volterra argument but now the moving bounce singularity requires the uniform small-interval estimate rather than a false pointwise dominating function.

For the N mode, these estimates prove uniform boundedness of β_N over [r,1], p_N(y)=O(y²) for y≤1/2, bounded p_N on the rest, and convergence at every fixed positive y (including y=1) to (β0,p0). For example truncate the triangular kernel near y=0, whose integral mass is uniformly O(δ²), and then use dominated convergence on the remaining compact parameter region and the integrable recollapse endpoint; termwise in the uniformly converging Neumann series yields the claim. They also give β_N(r z)→1 at every fixed z≥1 from the same short-interval bound. This is sufficient for the exact first nonzero detuning.

## 3. A signed analytic detuning from the true bounce

Use the exact mixed Wronskian between the classical regular comparison and the true N solution:
\[
 W=\beta_0 p_N-p_0\beta_N,\qquad
 W'=(A_0-A_r)p_0p_N+(B_0-B_r)\beta_0\beta_N .
\]
At y=r, W(r)=r² since β_N=1,p_N=0. At y=1, W(1)=β_N(1)=a_r because β0(1)=0,p0(1)=−1. Integrating,
\[
 a_r=r²-\int_r^1 (A_r-A_0)p_0 p_N\,dy
              -\int_r^1 (B_r-B_0)\beta_0\beta_N\,dy .
\]
The first integral is O(r³). For y≤1/2, |p0 p_N|≤C y⁴ and
\[
 A_r-A_0 \le \frac C y \frac{s²}{\sqrt{1-s²}}
       \le \frac{C r³}{y^4\sqrt{1-(r/y)^3}},
\]
using (1+u)/√(1-u)−1≤C u/√(1-u), valid 0≤u<1. The product integrates to O(r³) including the moving bounce endpoint, and for y≥1/2 the corresponding O(r³)/√(1-y) bound is integrable. The second integral has the actual leading contribution, since \beta_0 cancels the sqrt(1-y²) in B:
\[
 \int_r^1(B_r-B_0)\beta_0\beta_N\,dy
    =2\int_r^1 y[(1-s²)^{-1/2}-1] \beta_N(y)dy.
\]
Set y=r z. Since s²(rz)=z^{-3}(1-r² z²)/(1-r²)≤z^{-3}, the normalized integrand is dominated by a constant times z[(1-z^{-3})^{-1/2}−1], integrable at z=1 (square-root singularity) and infinity (O(z^-2)). At each fixed z>1, β_N(rz)→1 and s²(rz)→z^-3. Dominated convergence therefore proves
\[
 a_r=(1-2J)r²+o(r²),\qquad
 J=\int_1^\infty z[(1-z^{-3})^{-1/2}-1]\,dz.
\]
The sign is rigorous without special-function numerics: for 0<u<1, (1-u)^−1/2>1+u/2 because 1−(1-u)(1+u/2)^2=(3u²+u³)/4>0. Hence J> \frac12\int_1^\infty z^{-2} dz=1/2 strictly. Define positive C_*=2J−1. This is a nonzero actual physical gravity-mode detuning, including the true curvature-restoring and holonomy kinetic coefficients, from the singular classical half-cycle.

## 4. The other column and the actual elliptic Floquet band

Set \ell_r=\log(1/r). For fixed positive y≤1,
\[
 I_r(y)=\int_r^y A_r(s)ds=\ell_r+O_y(1).
\]
Indeed ∫_r^y A0 ds=\ell_r+O_y(1); the additional A_r−A0 is uniformly integrable with O(1) integral, by the same bound above after rescaling near the bounce (g(z^-3)−1 decays as z^-3, divided by z, and has integrable square-root singularity at 1) and the O(r³)/√(1-y) recollapse estimate. Thus I_r/ell_r is uniformly bounded and tends pointwise to 1 for all fixed y>0, not at the moving endpoint. Apply the same Volterra convergence with its uniform kernel mass near zero and the normalized D free term I_r/ell_r. It follows β_D/ell_r→β0 at fixed positive y, and p_D/ell_r=[1−∫ B_r β_D]/ell_r→p0, including y=1. In particular d_r=p_D(1)=−\ell_r(1+o(1)).

The upper-left half-transfer entry a_r=β_N(1)=−C_* r²(1+o(1)) is strictly negative, and d_r is strictly negative. Consequently the exact true homogeneous physical anisotropy monodromy has trace
\[
 \operatorname{Tr}\mathcal M_r=4 a_r d_r-2
  =-2+4C_* r²\log(1/r)(1+o(1)).
\]
For sufficiently small r>0 this lies strictly in (−2,2). Its unit determinant implies two distinct complex-conjugate unit-modulus multipliers; equivalently a Floquet angle \varphi_r\in(0,\pi) satisfies
\[
 \pi-\varphi_r \sim 2\sqrt{C_*}\, r\sqrt{\log(1/r)} .
\]
For every fixed such r the actual linear homogeneous shape perturbation phase-space vector stays bounded over repeated cycles: the monodromy is diagonalizable with both eigenvalues on the unit circle and the intra-period evolution is bounded on one smooth cycle. The two independent trace-free shape components share this same system and conclusion. This is a genuine physical contrast to the scalar continuum Floquet instability of the flat negative-Λ effective cycles proven in the preceding project packet. The limiting trace is −2, and no stability uniform in r over unbounded cycles or nonlinear amplitude is asserted; finite-r linear ellipticity is the precise result. The positive shift rather than a hyperbolic shift follows from resolving the classical endpoint resonance, not from assuming bounded background curvature makes perturbations stable.

## Verification boundary

BianchiIXCyclicAnisotropyFloquet.lean checks finite rational IX potential quadratic algebra, true linear directional coefficient, mixed Wronskian formula, strict positivity underlying J>1/2 and exact reflected monodromy trace/ellipticity sign. The actual Hamiltonian linearization, singular Volterra control, Wronskian limit and physical mode stability above are analytical, not claimed already kernel-checked. No full-build and no claim about generic vacuum Mixmaster/nonlinear Bianchi IX.