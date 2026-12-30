[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Free-fall time reveals the mass and horizon orientation of exactly Wilson-flat Schwarzschild slices

On the C=1 Schwarzschild slices not even all loops in a spatial collar distinguish black-hole from white-hole data at the initial instant. Supply a physical **time comparison**, and a single angular-plaquette *geometry* suffices: in a synchronous free-falling congruence its second proper-time response fixes the mass and its third fixes the initial sign of the normal areal velocity. The result uses actual vacuum evolution, not a choice of arbitrary holonomy diffusion time. A stationary Killing-threaded comparison would not produce this readout.

## The proper-time experiment and its exact evolution

Initializing at a marked material sphere of areal radius r₀>0, let the observers be the future pointing unit timelike geodesics initially orthogonal to the entire specified slice, no shift in their comoving labels. Transport angular labels along these geodesics, and compare the same small *angular*, rather than constant-proper-area, coordinate plaquette at proper time T. Write R(T)>0 for the common areal radius on this shell, U=dR/dT, and S=e_out(R)>0 for its spatial areal derivative. Work before the first shell crossing of this synchronous foliation. The radial Schwarzschild geodesic equations, regular at its horizon, give

    S(T)=s₀,    U²=s₀²−1+2m/R,     dU/dT=−m/R².

For a direct derivation in the two-dimensional Schwarzschild quotient, Hess R=(m/R²)g_orbit; it follows by differentiating f=1−2m/R in the diagonal metric away from f=0 and extends in regular Eddington–Finkelstein coordinates. Along geodesic n, e_out is parallel on that same radial geodesic (the oriented unit orthogonal direction in a two-dimensional Lorentz plane), so n(S)=Hess R(n,e_out)=0 while n(U)=Hess R(n,n)=−m/R². Equivalently this is the vacuum limit of comoving radial geometry; horizon-regular coordinate context is discussed by [Martel and Poisson](https://arxiv.org/abs/gr-qc/0001069). No reference to asymptotic Schwarzschild coordinate time is made.

For normalized fundamental trace W and a small oriented unit-sphere coordinate plaquette with angular area ε²+o(ε²), take the measured coefficient

    Q(T)=lim_(ε↓0) 8[1−W(T,ε)]/ε⁴ = [C(T)−1]²,
    C=S²+γ²U².

Place a local oriented orthonormal *unit-sphere* coordinate frame at the center; no varying proper r(T)² prefactor multiplies this fixed angular experiment. At T=0 the exact C=1 branch has (1+γ²)u₀²=2m/r₀, with u₀=U(0) and m>0. The full dynamical law thereafter is

    C(T)−1=2γ² m [1/R(T)−1/r₀].

This does not assume that A stays a flat connection at later proper times.

## Mass and sign from the same angular Wilson observable, not from inserting an electric triad

At the initial instant Q=Q'=0. Differentiating the exact law gives

    Q''(0)=16 γ⁴ m³/[(1+γ²)r₀⁵] >0,
    Q'''(0)=−24 γ⁴ m² u₀ [m/r₀⁶+2u₀²/r₀⁵].

Indeed D=C−1 has D'=−2γ²mu₀/r₀² and D''=2γ²m(m/r₀⁴+2u₀²/r₀³), with Q''=2D'² and Q'''=6D'D'' at D=0. Thus for known γ≠0 and calibrated initial sphere radius, m=[(1+γ²)r₀⁵ Q''/(16γ⁴)]^(1/3), while sign(u₀)=−sign Q''' without a mass calibration. At the marked horizon this tells future marginal from past marginal. Multiple readouts of a single specified loop geometry in the nesting and physical Q(T) are required; three quantum projective measurements of the same individual gravitating system are not modeled here.

There is also a nonperturbative comparison of the two equal-mass branches. Let a(T),b(T) denote the areal radii with initial velocities −|u₀| and +|u₀|. They solve R''=−m/R². On their entire common regular future interval a<b: initially the difference has positive derivative, and once it is positive its second derivative m(a⁻²−b⁻²)>0. Also a+b<2r₀ by strict concavity and zero initial derivative of their sum. Consequently a⁻¹+b⁻¹>2/r₀ and

    Q_in−Q_out=(2γ²m)²(a⁻¹−b⁻¹)(a⁻¹+b⁻¹−2/r₀)>0      for every such T>0.

This includes times after a possible turnaround of the outgoing shell as long as both congruences are still regular. Its small-time onset is cubic, not linear: equal initial flat Wilson data and the equal quadratic response would miss the orientation.

## Why stationary threading is not the same clock

The Schwarzschild Killing evolution along these stationary initial-slice translates uses lapse s and radial proper shift −u: X=s n−u e_out, so X(R)=0, g(X,X)=−(s²−u²). Its constant-areal-radius labeled slices simply repeat the same stationary (q,K) profiles, and the C=1 flat-connection data remain identical. The preceding discrimination specifically compares normals moving along proper-time geodesics and their transported material spheres. It is not a foliation-independent spacetime Wilson loop, nor an operational promise to measure a full quantum Hamiltonian. This distinction is important when inferring dynamics from gauge-equivalent spatial connections.

**Native scope.** ALSchwarzschildWilsonProperTime checks the exact shell relation with both actual mass constraints, the reciprocal geodesic acceleration, the even mass and odd orientation jets, the finite-time squared-difference and convex-reciprocal identities, and the stationary Killing lapse/shift. Geodesic evolution and the ordering of the two smooth trajectories are analytical.
