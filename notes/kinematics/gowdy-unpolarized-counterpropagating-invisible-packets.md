[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two counter-propagating vacuum Gowdy packets that two orbit lengths cannot distinguish

This tests, rather than extrapolates, the prior single-polarization quantum metric tomography. On **unpolarized**, exact classical vacuum Gowdy T³, two genuine developments can have identical y- and z-Killing cycle lengths on every orbit throughout an open time interval, even with identical quotient metric. The primitive mixed (1,1) cycle distinguishes them. In fact three marked lengths measured as functions of space and time suffice to reconstruct the whole orbit block, both gravitational-wave polarizations and the remaining metric up to one base calibration. This is a nonlinear classical theorem, not a quantization of the interacting wave map.

## Exact global constraints, not an inadmissible single traveling wave

Write the areal metric as

    g=t^(-1/2)e^(λ/2)(-dt²+dx²)+t[e^P(dy+Qdz)²+e^(−P)dz²],

with all three coordinates periodic of period 2π; here “all three” refers to the spatial coordinates x,y,z. The two wave-map equations are Ptt+Pt/t−Pxx=e^(2P)(Qt²−Qx²) and Qtt+Qt/t−Qxx=−2(PtQt−PxQx). The remaining Einstein equations are

    λt=t(Pt²+Px²+e^(2P)(Qt²+Qx²)),
    λx=2t(PtPx+e^(2P)QtQx).

The second equation must have periodic primitive: ignoring it would admit spurious waves. See the two-polarization Gowdy equations and constraint in [Berger and Moncrief, Sec. III](https://arxiv.org/abs/gr-qc/9307032), converted to expanding areal time; signs here also pass the independent Ricci check below.

Pick t₀>0, arbitrary smooth nonnegative circular bumps F,G with narrow disjoint compact supports centred at antipodal points, and choose equal nonzero squared derivative integrals ∫(F')²=∫(G')². Their shapes can differ; adjust their amplitudes to balance the integral. Choose a sufficiently short time interval about t₀, bounded away from zero, so F(x−(t−t₀)) and G(x+(t−t₀)) have disjoint **supports throughout the slab**. Write these arguments as u and v, respectively. For each sign s=±1,

    P=−(1/2)log t,                    Q_s=F(u)+sG(v),
    λ=(1/4)log t−2 I_F(u)+2 I_G(v)+λ₀,
    I'_F=(F')²,                       I'_G=(G')².

The F and G primitives individually need not be periodic, but the two increments under x→x+2π cancel exactly by the imposed energy balance. Both developments have the *same* globally single-valued λ. A single nontrivial chiral packet in this construction without a counter-propagating companion would fail this global test.

For a direct check let f=F'(u), g=sG'(v). Then Qt=−f+g, Qx=f+g, Qt²−Qx²=−4fg=0 on the slab. Ptt+Pt/t=0 and 1/t+2Pt=0, while Qtt−Qxx=0. Both coupled vacuum equations are satisfied with arbitrary bump amplitudes, not just at first order. Also λt=1/(4t)+2(f²+g²), λx=2(−f²+g²), exactly the remaining quadratures. The mixed derivatives agree. Smooth bump endpoints have no distributional boundary layer. No claim is made that these elementary traveling profiles continue through future packet overlap unchanged; their initial data give legitimate vacuum developments on the stated compact slab.

As an independent convention check, for a local jet of the right-moving packet take t₀=1, G=0 locally and F(u)=u/2+u²/3 near u=0. Directly differentiating the displayed four-metric twice at (t,x)=(1,0), inverting it and contracting all Levi-Civita Ricci components gives the exact 4×4 zero matrix. The supplied small symbolic replay checks one nonhomogeneous jet; the above field equations and periodic primitive prove the full family.

## What the actual proper lengths see

The straight primitive Killing orbit of winding (m,n) at given t,x has squared length

    L²(m,n)=(2π)² t [e^P (m+Q n)² + e^(−P) n²].

This is an actual norm on the flat torus orbit, not an assumed eigenvalue of a quantum length operator. L(1,0)=2π t^(1/4) agrees even with the homogeneous polarized Kasner member. Genuine wave content is nevertheless present: the shape map (P,Q) on the two-dimensional quotient has dP∧dQ=−(f+g)dt∧dx/(2t) wherever the packet has slope. Its rank can be two, unlike the homogeneous shape, a distinction invariant under a constant change of Killing basis.

For the oppositely signed second packets, disjoint function supports give Q_+²=Q_-². Hence both L(1,0) and L(0,1) agree pointwise on the *whole* slab. Their true (1,1) squared lengths instead differ by

    L_+²(1,1)−L_-²(1,1)=4(2π)² t e^P G(v),

which is strictly positive on the second bump. The ambiguity is not a single global relabeling of its sign: Q_+ is nonnegative on both bumps, whereas Q_- has both signs. With a marked angular lattice this alone rules out equivalence under angle translations/reflections. Even if one allows a single constant integral relabeling of the Killing lattice, choose bumps without nonzero plateaus. On each slice the unique area-time shape attained on an open interval is τ=i√t outside the packets. A relabeling respecting the areal clock would have to fix this whole interval of imaginary-axis points and therefore is either identity or reflection across that axis (up to a central lattice inversion). Neither changes the sign of just one packet. This conclusion concerns isomorphisms retaining the indicated torus action; it does not assert reconstruction from a completely unmarked spectral list.

Conversely set Y=L²(1,0)/[(2π)²t], Z=L²(0,1)/[(2π)²t], D=L²(1,1)/[(2π)²t]. Then

    e^P=Y>0,             Q=(D−Y−Z)/(2Y),            YZ−[(D−Y−Z)/2]²=1.

Thus three specified primitive lengths at every sampled orbit recover P,Q without a sign or square-root branch. On a time interval their derivatives give both canonical wave-map velocities and the known λ quadratures. One measurement of the proper quotient-base circumference on any initial slice fixes the additive λ₀, because it multiplies all base lengths by exp(λ₀/4). This is exact injectivity for a continuous classical observation interval with known marks and area clock. It does not claim arbitrary *two-time* nonlinear inverse scattering, quantum stability, or a generic full-LQG observable.

**Native boundary.** ALGowdyUnpolarizedBlindPackets verifies the nonlinear source and cancellation, Einstein quadratures and their compatibility for both propagation directions, determinant of the marked orbit metric, exact two-cycle ambiguity and mixed-cycle separation, and injective three-length reconstruction. The smooth periodic support construction, primitive periods, interpretation as spacetime and lattice-isometry qualification are analytic arguments. The quadratic-only single-polarization Fock reconstruction is neither assumed nor used as a theorem about this sector.
