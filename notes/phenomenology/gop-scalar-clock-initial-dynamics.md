[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True initial gravitational scalar-clock dynamics: exact commutator, nonzero curvature, and classical polymer flow

CP13 analytic theorem with finite algebra. Source is the original vacuum scalar-clock Hamiltonian of Gambini–Olmedo–Pullin arXiv:2311.05766 Eq.10,12,23; sequel arXiv:2402.02587 Eq.4–5 uses an improper diagonal approximation. This is a real quantum dynamical statement on the original finite graph and actual self-adjoint extensions constructed in the previous packet, not a full finite-time semiclassical theorem. We keep the original normalization and do not impose C-label conservation.

## Original observables and exact initial derivative

On a fixed finite macroscopic radial graph, C_i and D_i=(C_{i+1}-C_i)/Delta are the exact bounded Bohr nearest-neighbor operators, B_i=sqrt(|D_i|), Q_i=|E_i^phi|=ell_Pl |mu_i|. Original symmetric gravity:
```
H = (F Delta/(2 sqrt(2))) sum_i (Q_i B_i+B_i Q_i),
F=(sqrt(2pi) ell_Pl l_0²)^-1,
C_i=r_S-b_i c+b_i [a(S_i+S_i*−2)+V_i], a=1/(4rho²).
```
Use the common dense real domain built in gop-scalar-clock-finite-graph-realization.md. It is invariant under each C_j, because C_j preserves finite support on unfixed vertices, acts as a scalar on fixed atomic eigenspaces, and commutes with the joint gradient projections and smooth cutoffs defining that domain. Let any self-adjoint extension from this domain be denoted H_ext. For any normalized state psi in the domain (and C_j psi in it), the ordinary unitary differentiability at t=0 of psi(t)=exp(-it H_ext) psi yields
```
d/dt <C_j>_{psi(t)}|_0
 = i <[H,C_j]>_psi
 = i F Delta/(2 sqrt(2)) < [Q_j,C_j] B_j+B_j[Q_j,C_j] >_psi .
```
The latter is an expectation of a bounded operator for each fixed finite graph: every C_i commutes with every B_k; Q_k commutes with C_j when k differs from j; and [Q_j,C_j] is bounded because its only noncommuting parts are the shifts, with |mu_n±d|−|mu_n| bounded by d. This also shows extension independence of the initial derivative on this common domain. We make no claim that C_j preserves an arbitrary extension's full domain for all t.

On the positive oriented triad tail, the actual local shift row is
```
[Q_j,C_j] = -ell_Pl b_j a d (S_j-S_j*)
```
when acting on states supported away from the sign kink (the nearest-neighbor image also stays positive). Globally its operator norm is at most 2 ell_Pl b_j a d. The exact formula comes from [Q,S] at one step, not an assumed unpolymerized K operator.

## Moving semiclassical branch in the actual Bohr sector

Use the macroscopic shell and profiles of gop-scalar-clock-mesoscopic-bridge.md but now choose a smooth shift phase theta(u) inside (-pi,pi), not identically zero. Let alpha in (2/3,1), n_R=Delta/ell_Pl~R^alpha with R=L/ell_Pl. Let target lambda_j=c+(l_j-r_S)/b_j, l_j=L g(u_j), and assume lambda_j in a compact positive interval and g'(u)<=-kappa<0. Choose
```
theta_j=theta(u_j),
s_j=[lambda_j+4a sin²(theta_j/2)]^-1/2,
mu_{*,j}=R_j s_j,  R_j=(x_j+Delta/2)/ell_Pl.
```
This is the actual lattice local energy symbol: 1/s_j² +2a(cos theta_j−1)=lambda_j. Both orientations theta_j and -theta_j yield exactly the same triad target and label profile, but opposite curvature phase.

At each vertex choose n_* nearest mu_{*,j}, width w_j=floor(R_j^1/2), and normalized finite support state
```
psi_j(n)=Z_j^-1/2 g_envelope((n-n_*)/w_j) exp(i theta_j n).
```
The envelope is a fixed nonzero smooth compactly supported real function. Uniformly over shell vertices, the residual from the diagonal V relative to s_j^-2 is O(w_j/R_j)=O(R^-1/2); the free lattice symbol error arises from first differences of the envelope, O(w_j^-1)=O(R^-1/2), by discrete Taylor estimate and normalization. Consequently
```
||(J_j-lambda_j)psi_j|| = O(R^-1/2),
||(S_j-e^(i theta_j))psi_j|| = O(R^-1/2),
||(mu_j/R_j-s_j)psi_j|| = O(R^-1/2).
```
No slow-connection derivative approximation is used; the full local phase theta is retained. In particular the sign of the phase is not lost in the C label.

Form the product Psi_R of these actual Bohr states. The local gradient residual is
```
||(D_i-D_i^0)Psi_R|| = O(R^(1/2-alpha)), 
D_i^0=(l_{i+1}-l_i)/Delta.
```
For the O(R^(1-alpha)) commuting local gradient variables, the joint probability that any absolute error exceeds t is O(R^(2-3alpha)/t²). Hence at alpha>2/3 all gradient labels simultaneously concentrate. At alpha=3/4 and t_R=R^-1/16 the failure probability is O(R^-1/8).

Choose a real smooth cutoff f of the derivative equal to 1 on a compact interval containing all D_i^0 and a fixed surrounding neighborhood, supported strictly within the negative half-line and bounded by one. This is possible by the strict negative g' bound and its compact upper/lower magnitudes. Let
```
Phi_R = (product_i f(D_i)) Psi_R / ||(product_i f(D_i)) Psi_R||.
```
The product is bounded, all factors commute; the joint gradient concentration shows ||Phi_R-Psi_R||→0. Each Phi_R is exactly in the negative-gradient spectral subspace, and is on the original common dense domain, since the cutoffs are smooth and away from zero, applied to a finite-support tensor. Therefore any of the actual H_ext generate the exact initial derivative above on these physical sign-compatible states.

Because the cutoff product commutes B_j,
```
||(B_j-sqrt(-D_j^0))Phi_R|| = O(R^(1/2-alpha))/||product f(D_i)Psi_R|| →0.
```
Also bounded normalized L_j=[Q_j,C_j]/(ell_Pl b_j a d) obeys
```
||(L_j+2i sin theta_j)Phi_R||→0.
```
Proof first on positive support Psi_R using the shift estimates, then after cutoff by ||L_j||≤2 and ||Phi_R-Psi_R||→0. This does not require that postprojection unbounded triad moments converge.

## Initial physical flow limit

Along a sequence of shell sites u_j→u interior, D_j^0→g'(u). Use the two preceding vector limits, the bounded norm of L_j, and bounded B_j Phi_R norm to evaluate the actual expectation of both orderings:
```
< L_j B_j+B_j L_j >_{Phi_R}
 -> -4i sin(theta(u)) sqrt(-g'(u)).
```
Thus for every self-adjoint extension of the original common domain the exact physical initial derivative satisfies
```
lim [d_t <C_j>_{exp(-it H_ext)Phi_R}|_{t=0}]
      /(F Delta ell_Pl b_j a d)
 = sqrt(2) sin(theta(u)) sqrt(-g'(u)).
```
This is a nonvanishing actual time derivative whenever the chosen phase is nonzero with nonzero sine.

It precisely matches the original polymerized classical Hamilton equation with the same normalization: in the convention d=2rho, theta=2rho K, [Q,S]=-ell_Pl d S corresponds to {Q,K}=ell_Pl, so
```
{Q,C_j}=ell_Pl ∂_K C_j = -ell_Pl b_j sin(2rho K)/rho,
{C_j,H_class}=- F Delta/sqrt(2) {Q,C_j} sqrt(-D_j^0).
```
Since 2ad=1/rho, this agrees with the quantum limit. If a different representation rescales the step, retaining d in the formula preserves the correct convention-dependent symplectic coefficient.

The two sequences with phases theta and -theta have the same macroscopic initial C profile, local radial triad, same negative clock sign, same initial gravitational square-root energy factor, but opposite actual initial C velocity. The original diagonal multiplication approximation in the source's Eq.5 of 2402.02587 commutes with all C labels by construction. It cannot retain this nonzero curvature initial dynamics; the source's zero-curvature leading branch itself is not contradicted.

## Deliberate limits

- This is an exact initial observable equation and controlled physical slope limit, independent of the choice among self-adjoint extensions on the established core. It is not a proof of convergence for time intervals increasing with R; subsequent dynamics may leave the selected negative spectral sector.
- It requires mesoscopic refinement alpha>2/3 for nonzero phase, not the source's fixed small Delta/ell_Pl. The fixed-mesh sharp-gradient obstruction established earlier remains.
- No assertion of self-adjointness or time evolution of the coupled matter operators, choice of unique gravitational extension, or recovery of the full nonlinear Einstein field equations is made.
