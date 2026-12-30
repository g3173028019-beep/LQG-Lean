[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sewing two actual punctured handles: nonflat seam and the lost twist

**Domain.** Take the genus-two surface presentation \([g,h][k,l]=pI\), p=±1, with two independently Haar-generated handle pairs before multiplying by the normalized positive group heat kernel of \(p[g,h][k,l]\). Normalize heat times as in [the torus derivation](heat-rigged-torus-and-normal-charge.md). p=+ is the ordinary SU(2) surface; p=− is a central puncture on the SU(2) lift or the chart of a genuinely nontrivial SO(3) bundle after independent lift signs are quotiented. This is a check on **how constrained components really sew**, not another four-dimensional dynamics model. General Yang–Mills/symplectic surface gluing and Goldman twisting are established [Sengupta on surfaces with boundary](https://ambarnsg.wordpress.com/wp-content/uploads/2014/01/bndr.pdf), [Goldman on surface-group twist flows](https://www.math.umd.edu/~wmg/InvariantFunctions.pdf). We identify exact measured distributions, domain thresholds and observable-level rates here.

## The seam does not become flat

Write \(C=[g,h],D=[k,l]\), \(\gamma=\arccos(\mathrm{tr}C/2)\in[0,\pi]\), and \(F(\gamma)=(\pi-\gamma)/(2\sin\gamma)\). Under independent Haar, C and D each have the central density F against group Haar. In particular F∈L² (its apparent divergence at 0 is integrable after squaring). Convolution by the group heat approximate identity \(P_t\) takes F to F in L², so the unnormalized seam marginal
\[
 F(C)(P_t F)(pC^{-1})\,dC\longrightarrow F(C)F(pC^{-1})\,dC
\]
converges in **total variation** by Cauchy–Schwarz. Exactly the same is true for the full *single* handle pair: its weight relative to dg dh is \((P_tF)(p[g,h]^{-1})/Z_p(t)\). On both handles simultaneously the flat limit is singular. More generally, for bounded continuous probes \(f(g,h)\), the pushforward by C has a density \(F_f\) dominated by \(\|f\|_\infty F\), hence in L². Applying the same bound/polarization to a product \(f(g,h)b(k,l)\) identifies the joint limit as: sample the seam as below, then independently sample the two Haar-disintegrated pairs at C and \(pC^{-1}\). Finite sums of products approximate all continuous probes. Thus the sewing does not invoke arbitrary conditional laws on a null shell.

After the \((2/\pi)\sin^2\gamma\) Weyl Jacobian the normalized angular densities are
\[
 f_+(\gamma)=3(\pi-\gamma)^2/\pi^3,\qquad
 f_-(\gamma)=6\gamma(\pi-\gamma)/\pi^3,
 \qquad Z_+(0)=\pi^2/6,\quad Z_-(0)=\pi^2/12.
\]
The first restricted commutator has \(\mathbb E\,\tfrac12\mathrm{tr}\,C=6/\pi^2\) or 0. Almost surely neither handle is a flat torus! Independently imposing two pillowcase restrictions would give 1 in both, change the magnetic stabilizers, and erase an entire relative degree of freedom.

**Rate and natural domain.** Let \(S_t(\gamma)=\sum_{k\ge1}e^{-tk^2/4}\sin(k\gamma)/k\). Then \((P_tF)(\gamma)=e^{t/4}S_t(\gamma)/\sin\gamma\). Periodized Gaussian differentiation gives \(S_t'=(\Theta_t-1)/2\), \(\Theta_t=2\sqrt{\pi/t}\sum_{m\in\mathbb Z}e^{-(\gamma-2\pi m)^2/t}\). Thus \(2S_t(\gamma)=(\pi-\gamma)-\pi\,\mathrm{erfc}(\gamma/\sqrt t)+O(e^{-c/t})\) uniformly for \(0\le\gamma\le\pi\), with harmless polynomial factors absorbed into c. Removing a common normalization, the + limiting weight \((\pi-\gamma)^2\) loses the boundary layer \(\pi(\pi-\gamma)\mathrm{erfc}(\gamma/\sqrt t)\); for − the weight \(\gamma(\pi-\gamma)\) loses \(\pi(\pi-\gamma)\mathrm{erfc}((\pi-\gamma)/\sqrt t)\). The two removed masses are asymptotic to \(\pi^{3/2}\sqrt t\) and \(\pi t/4\), respectively. Their normalized shapes concentrate at one endpoint, while the remaining limiting law is nonatomic. Consequently the one-handle total variation distances (supremum-over-events convention) are asymptotically \(3\sqrt t/\pi^{3/2}\) and \(3t/(2\pi^2)\). This rate applies to the *full single based handle pair*, not only traces: the Radon–Nikodym densities are functions of its commutator alone.

The limiting one-side density relative to product Haar is in \(L^r\) exactly for \(1\le r<2\) (+), respectively \(1\le r<3\) (−). Near its singular endpoint it behaves as constant/distance, but the original commutator law gives powers \(\gamma\) or \((\pi-\gamma)^2\) in the volume element. Hence merely belonging to kinematical L² does not give a physical norm after restriction. For plain \(L^q\) wavefunctions a sufficient sharp threshold is q>4 (+), q>3 (−). At equality choose near the bad endpoint \(\delta^{-1/2}|\log\delta|^{-a}\) with 1/4<a≤1/2, or \(\delta^{-1}|\log\delta|^{-a}\) with 1/3<a≤1/2, to see the failure explicitly.

## Angular disintegration at a fixed noncentral seam

Let \(g=(\cos\theta,\sin\theta\,n)\), \(h=(\cos\phi,\sin\phi\,m)\), \(u=\operatorname{Im}g\). The angle γ satisfies \(\sin(\gamma/2)=\sin\theta\sin\phi\sqrt{1-(n\cdot m)^2}\). The elementary Jacobian in the torus note gives the joint (\(\theta,\phi,\gamma\)) density proportional to \(\sin\gamma/\sqrt{1-\sin^2(\gamma/2)/(\sin^2\theta\sin^2\phi)}\) on the allowed region. For fixed θ and γ put \(s=\sin(\gamma/2)/\sin\theta\). For s<1 the remaining integral in φ is
\[
 \int_{\arcsin s}^{\pi-\arcsin s}\frac{\sin\phi\,d\phi}{\sqrt{\sin^2\phi-s^2}}
 =\int_{-\sqrt{1-s^2}}^{\sqrt{1-s^2}}\frac{dz}{\sqrt{1-s^2-z^2}}=\pi.
\]
Thus \(\theta\mid\gamma\) is exactly **uniform on** \([\gamma/2,\pi-\gamma/2]\). The conclusion also holds given the entire C, not just its angle, by joint conjugation invariance. In the frame \(C=(d,s_C e_z)\), \(d=\cos\gamma,s_C=\sin\gamma>0\), the genuine group identity \(C^{-1}g=hgh^{-1}\) fixes \(u_z=a\tan(\gamma/2)\), \(a=\cos\theta\); the remaining azimuth is uniform by the SO(2) seam centralizer. The squared transverse radius is \(1-a^2/\cos^2(\gamma/2)\). The second filling has angle \(\gamma_p=\gamma\) for +, \(\pi-\gamma\) for −, axis \(-p e_z\), independently uniform angle θ' in its corresponding interval, \(b=\cos\theta'\), \(v=\operatorname{Im}k\), \(v_z=-p\,b\tan(\gamma_p/2)\).

After quotienting simultaneous gauge conjugation, fixing **all separate Wilson data on each side** still leaves exactly an SO(2) relative twist \(\omega\), uniform: at noncentral seam each filling is generically nonabelian with only central common stabilizer, and only one simultaneous centralizer conjugation is gauge. Let \(A=|u_\perp||v_\perp|\), \(m=ab-u_zv_z\). For the actual mixed trace \(M=\tfrac12\mathrm{tr}(gk)\),
\[
 M=m-A\cos\omega,\quad m=ab/\cos^2(\gamma/2)\quad(+),\qquad m=0\quad(-).
\]
It has an exact shifted arcsine law at fixed separate data, variance \(A^2/2>0\) almost surely. A second actual trace \(Y=\tfrac12\mathrm{tr}(Cgk)\) completes the read:
\[
 A\cos\omega=m-M,\qquad
 A\sin\omega=(d M-Y)/s_C-a v_z-b u_z .
\]
Together they recover the full relative SO(2) angle; one trace leaves an undetermined reflection. Fundamental traces in the twisted case refer to the central-puncture lift. On the true SO(3) bundle the *products* \(abM,abY\) are independently invariant under flipping any lifts and give the same reconstruction in the a,b>0 local convention on the full-measure patch \(ab\ne0\). A single fundamental line is not an SO(3) observable.

## What one extra spatial mapping class averages away

An actual Dehn twist about the separating curve can be represented by simultaneous conjugation \((k,l)\mapsto(CkC^{-1},ClC^{-1})\); the first side is fixed and \(CD=pI\) is preserved. Reversing handedness only reverses signs below. At fixed separate data this sends \(\omega\mapsto\omega+2\gamma\). The continuous seam law assigns mass zero to rational \(\gamma/\pi\): invariance under just this one discrete diffeomorphism kills every nonzero Fourier harmonic of the twist in L². Thus its invariant subspace consists precisely of functions of the separate sector data, not the additional relative angle. If one chooses to quotient only diffeomorphisms connected to identity, the conclusion does **not** apply. This is distinct from Hamiltonian flatness alone, which left \(\omega\) observable.

There are explicit and topologically different convergence rates to this projection. Let the Cesàro average of the first N iterates of the half-trace M be \(\overline M_N\). With \(J(\gamma)=\mathbb E(|u_\perp|^2\mid\gamma)=[\cos\gamma+\sin\gamma/(\pi-\gamma)]/(1+\cos\gamma)\), \(J(0)=1/2,\ J(\pi)=2/3\),
\[
 \|\overline M_N-m\|^2=\frac1{2N^2}
   \int_0^\pi f_p(\gamma)J(\gamma)J(\gamma_p)
        \frac{\sin^2(N\gamma)}{\sin^2\gamma}\,d\gamma.
\]
For + the integrand prefactor \(f_+ J^2/2\) tends to \(3/(8\pi)\) at 0, and vanishes quadratically at π. Half the Fejér peak has mass \(\pi N/2\). Thus the norm squared is asymptotically \(3/(16N)\). For the centrally punctured − lift the prefactor behaves as distance/\(\pi^2\) at **both** ends; using \(\int_{1/N}^\epsilon\sin^2(Nx)\,dx/x=(\log N)/2+O(1)\) gives \((\log N)/(\pi^2 N^2)\). This is not a uniform spectral gap; arbitrarily slowly rotating seam fibres still occur.

In the genuine closed SO(3) twisted bundle the integer-spin mixed Wilson \(Q=\chi_1(gk)=4M^2-1\) is unambiguous. After subtracting its twist average it is \(2A^2\cos(2\omega)\). The relevant squared Fejér factor is now \(\sin^2(2N\gamma)/(N^2\sin^2(2\gamma))\), with an **interior resonance** at \(\gamma=\pi/2\). Put \(J_2(\gamma)=E(|u_\perp|^4\mid\gamma)\). At the middle angle \(a=\cos\theta\) with \(\theta\) uniform on [π/4,3π/4], \(1-2a^2=-\cos 2\theta\), hence \(J_2(\pi/2)=1/2\). The full squared prefactor \(2f_-J_2(\gamma)J_2(\pi-\gamma)\) is \(3/(4\pi)\) there. The middle peak has mass \(\pi N/2\); the endpoint contributions are \(O(\log N)\) before the \(N^{-2}\). Therefore
\(\|\overline Q_N-(2A^2-1)\|^2\sim3/(8N)\).
In contrast \(abM\), also a genuine SO(3) invariant, remains in harmonic one, whose squared prefactor now vanishes cubically at both ends; its norm squared is \(\sim c/N^2\), \(0<c<\infty\), by Riemann–Lebesgue after dividing by \(\sin^2\gamma\). The different rates arise from an actual resonance of the chosen observable rather than from running more averaging steps on one set of graph labels.

**Evidence.** ALGenusTwoActualSeam checks true group commutator, projections to the seam axis, p-dependent conditional centres, radius, both mixed Wilson coordinates, reconstruction, and genuine quaternionic residual rotation. ALGenusTwoDehnTwist checks four-letter relator preservation, finite geometric/Fejér identity, rotation of measured mixed Wilson, and the doubled harmonic in the true spin-one trace. Both stock Lean 4.37.1 targeted receipts are current. ALRealGenusTwoHeatSewing is pending pinned Mathlib source for arbitrary central finite heat cutoffs, using actual two-handle matrix Haar integrals rather than independent uniform relators. Conditional Haar-disintegration, total-variation bounds and numerical asymptotic constants are derived above; not claimed kernel-checked in Mathlib.
