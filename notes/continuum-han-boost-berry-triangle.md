[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual noncompact compressed boost triangle carries measurable Berry rotation

The seven Lorentz half-frames per physical Han site converge to the hyperbolic origin, but their true minimal-spin subspaces change orientation in the ambient principal representation. Project from one such subspace to a second, then a third, then back to the first. The product acquires a genuine gauge-invariant SU(2) rotation at order 1/m, not just an attenuation. On three different coordinate axes the physical joint law has a simple form: the shape-free normalized squared rotation is uniform on [0,1], independent of the total leading loss. This is a noncompact original SL(2,C) projection readout; it is not the compact magnetic Bianchi observable or an emergent graviton.

## Exactly which matrices and traces

At one site let Y embed the actual minimal j=1/2 SU(2) space in the original unitary principal representation with rho chosen by the project's KAK convention, P=YY*. Write C_ab=Y* D(B_a^-1 B_b)Y, with B_a the original positive boost half-frame after common gauge fixing. A change of compact bases at the separate slots acts on C_ab on the left/right, so C_ab C_ba and H=C_ab C_bc C_ca have invariant traces, and H transforms by conjugation. All are actual measured compression matrices. In particular C_ab C_ba is **not** replaced by the identity. Define
    d_ab=m [1-(1/2)tr(C_ab C_ba)], L=m[1-(1/2)Re tr H] .
Near identity take the unitary polar part of H, divide by its determinant square root on the branch near one, and write it as exp(i Omega_m·Pauli/(2m)). Use rotation magnitude for a frame-independent output. Noninvertibility outside this chart can have any bounded-angle convention, since fixed thresholds have exponentially good local variation.

For y_i=sqrt(m) log(B_i) in physical rapidity vector coordinates, put u=y_b-y_a, v=y_c-y_a, and k=(1+gamma²)/2. Then the measured joint limit, conditionally on those actual Gaussian stars, is
    d_ab -> k|u|²,  d_ac -> k|v|²,  d_bc -> k|u-v|²,
    Omega_m -> -k (u cross v),   L -> (k/2)(|u|²+|v|²+|u-v|²).
The sign corresponds to Hermitian boosts D(exp b)=exp(i b·K) and [K_i,K_j]=-i epsilon_ijk J_k; reversing the loop reverses it. Thus the magnitude squared equals d_ab d_ac-(d_ab+d_ac-d_bc)^2/4 in the limit. One can infer the polar rotation magnitude independently from three round-trip loss measurements, rather than defining it by them.

## Why compressed Lorentz, not an assigned connection

The actual minimal boost generator obeys P K_i P=gamma J_i in the earlier spin-frame convention. Its leakage matrix L_ij=P K_i(1-P)K_j P has antisymmetric part determined directly by the *full* Lorentz algebra:
    L_ij-L_ji = P[K_i,K_j]P - [P K_i P,P K_j P]
               = -i(1+gamma²) epsilon_ijk J_k.
For spin half, rotation covariance leaves only an identity scalar in the symmetric part: the space of 2-by-2 matrices contains ranks 0 and 1 but no quadrupole. The earlier actual beta-kernel trace Hessian fixes this scalar to (1+gamma²)delta_ij/2. Expand C_ab at the origin to second order and conjugate its ends by the opposite coherent rotations exp(i gamma b_a·J), exp(-i gamma b_b·J). Its linear term cancels exactly, leaving
    E_ab=I - [ (1+gamma²)|b_b-b_a|² I
                 + i(1+gamma²)(b_a cross b_b)·Pauli ]/4 + O((|b_a|+|b_b|)^3).
Equivalently the surviving operator is -L_aa/2-L_bb/2+L_ab; no gauge fixing discarded its skew part. Products of E's telescope the endpoint rotations on the actual triangle up to conjugation. Their scalar losses give the displayed L; the three oriented cross products sum to u cross v. The anti-Hermitian traceless part is unchanged by the polar extraction at this order. Fixed-row Taylor remainders and the true signed local Gaussian moment bounds establish convergence for fixed moments. This calculation is independent of a gauge-invariant spin-foam amplitude at other vertices.

## Joint physical-vacuum law

At all physical even boxes in the established band, including the balanced physical sequence, take three distinct nonopposite axes at one site (one signed slot from each). The physical contrast variance in each color is s=7/[12(1+gamma²)], and Cov(u,v)=s/2 because all three pair resistances are the same 7/24. Thus A=(u+v)/sqrt(3s), B=(u-v)/sqrt(s) are independent standard isotropic 3-vectors. Direct substitution gives
    L=(7/32)(|A|²+|B|²),
    |Omega|=(7sqrt(3)/48)|A cross B|.
In particular L has (7/32) chi²_6 law. The oriented color-vector rotation has characteristic function [1+(7sqrt(3)/48)^2 |k'|²]^-1; each projected component is centered Laplace, not Gaussian. The apparent Immirzi dependence of the Berry coefficient cancels against the physical star variance in this dimensionless statistic; this is not a statement about all observables.

Let X=(|A|²-|B|²)/(|A|²+|B|²), Y'=2 A·B/(|A|²+|B|²). Squared norms and angle give X the semicircle density, and conditional on X the variable Y' is uniform on [-sqrt(1-X²),sqrt(1-X²)] because the relative orientation is uniform in three dimensions. Hence (X,Y') is uniform on the unit disk independently of the total radial norm. Consequently
    3 |Omega|²/L² = 1-X²-Y'²  has uniform [0,1] law independent of L.
In particular there is a sharp triangle bound |Omega|<=L/sqrt(3); it is approached by actual configurations but has no atom at equality. No Gaussian or probability property of the whole signed regulator was assumed: the positively limiting physical star law on a fixed patch was established separately. This is local at lattice separation, not a macroscopic holonomy.
