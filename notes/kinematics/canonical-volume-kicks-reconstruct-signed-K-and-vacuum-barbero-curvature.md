[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Endogenous volume-flow Wilson tomography for arbitrary smooth real Barbero data

Purely spatial unperturbed Wilson loops need not determine even whether a vacuum spacetime is locally Minkowski. There is nevertheless a particularly simple *classical canonical* readout that pairs gravitational volume and ordinary traced Wilson observables. Four finite signed strengths of the **actual continuum gravitational volume flow**, evaluated on the same smooth initial (A,E), recover the full signed K and (in vacuum) all nine oriented entries of the real Barbero magnetic tensor. This is different from a pulse of a Wilson trace followed by measuring volume, from an externally inserted matter spin matrix, and from proper-time evolution.

## A finite canonical pulse, not an arbitrary change to A

Fix oriented nondegenerate triad, q, proper orthonormal spatial axes and known γ≠0. In standard normalization {A_a^i(x),E^b_j(y)}=κγ δ_a^b δ^i_j δ(x,y). Choose compactly supported smeared volume V_w=∫w√q, with w=1 on a neighborhood of the measured loops. Because δV_w/δE^a_i=w e_a^i/2 and the volume Hamiltonian fixes E, its time-λ flow is **exactly**

    A→A+z e,        E→E,        z=λ κγ/2

on that neighborhood. There are no higher λ terms. The same metric thus calibrates the geometric loops at every pulse strength. d w need not vanish globally, only near the local test. The pulse is a computable Poisson-generated transformation on phase space, not a claim of available experimental control, a four-dimensional Barbero connection or the full quantum Hamiltonian. The role of volume brackets in the standard canonical construction is discussed in [Thiemann, Quantum Spin Dynamics](https://arxiv.org/abs/gr-qc/9606089).

Write B₀=*F(A) in the oriented physical triad, treating the normal n of an oriented test plane as an input and the curvature color vector as its output. In that same internal frame n also denotes its soldered color vector. With L=(tr_q K)I−K, torsion-free d_Γ e=0 gives the exact ordinary-curvature identity

    B_z = B₀+γ z L+z² I.

One direct calculation in an orthonormal frame is to expand cof(γK+zI)−cof(γK). Its linear coefficient is γ[(tr K)I−K] and its quadratic coefficient is I; the differential terms use d_Γ e=0. No choice of constant spatial K, vacuum, low curvature or small z is needed.

## Recovery with only closed fundamental Wilson traces

For an ε-sized marked plaquette whose oriented area vector is ε² n, define Q_n(z)=lim 8(1−tr Hol_(A+ze)/2)/ε⁴. The ordinary small-loop law gives Q_n(z)=|B_z n|². Take the same four calibrated **finite** strengths z,−z,2z,−2z with z≠0. For arbitrary initial B₀ let b=B₀n and l=Ln. The exact two identities are

    [Q_n(2z)−Q_n(−2z)]−2[Q_n(z)−Q_n(−z)]
        =24 γ z³ n·l,

    [Q_n(2z)+Q_n(−2z)]−[Q_n(z)+Q_n(−z)]−30z⁴ |n|²
        =6 z² [γ² |l|²+2 n·b].

In the odd combination the entire unknown term b·l cancels; it would contaminate a single finite odd difference on nonflat A. Use n=e_i and n=e_i+e_j for i<j. The first identity and polarization give the six real entries of L, because the Gauss constraint means K is symmetric; K=(tr L/2)I−L. This also fixes |Ln|², so the second identity and the same six directions recover sym B₀. On vacuum initial data B₀=G₍₃₎+γ Curl K+γ² cof K is symmetric by the momentum constraint. Therefore this is the **full** B₀, including its sign and all off diagonals, not only its Gram or an unresolved color reflection. All individual inputs are traced closed Wilson loops on canonically volume-shifted data; there is no assumption of direct access to an open-link color matrix. The soldered internal frame only fixes the spatial tensor coordinates using the known intrinsic geometry. There are 24 limiting scalar readings, not a minimality claim and not a finite-ε exact Wilson reconstruction.

This applies just as well to the spatially pure-gauge Petrov-I witness or a C=1 Schwarzschild collar; there the single odd pair already suffices for the signed K shape. In contrast, no unpulsed closed trace can distinguish those pure connection orbits. On a smooth open set repeat the construction to know K nearby. Then Curl K can be computed with the intrinsic first-derivative connection and the oriented vacuum Weyl tensors follow from B_magnetic=Curl K and E=B₀−γ Curl K−(1+γ²)cof K. Thus the recovered data determine spacetime tidal curvature without assuming second coordinate derivatives of a separately fitted metric. Away from vacuum/momentum symmetry the pointwise even readings alone determine only sym B₀; no antisymmetric matter-current information is claimed.

**Formalization.** ALVolumeKickedWilson checks all six entries of the finite nonlinear curvature shift of a general symmetric K, the two vector Wilson-moment combinations for arbitrary initial color vectors, and inversion of the shape trace. The actual Poisson flow, small spatial Wilson asymptotic and smooth curvature reconstruction are analytic. No claim is made here that e^(iλ V̂/ℏ) on a chosen LQG graph has this classical action uniformly under continuum refinement.
