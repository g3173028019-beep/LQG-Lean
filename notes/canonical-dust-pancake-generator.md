[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine cubic dust Hamiltonians remain resolved up to the material pancake
**Scope.** On each precritical initial-data slice of the inhomogeneous T³ dust spacetime in `canonical-dust-material-pancake.md`, sample the actual Gauss-closed cubic C4 variables. Use the original Euclidean clovers, the unreduced total volume bracket and the full second K insertion of Han–Li–Liu (v3, https://arxiv.org/abs/2005.00883), Λ=0 and β real nonzero. Uniformly over grid origins, cells, and every T∈(T*,T*+δ₀], the signed and both positive clock densities approach their finite ADM values as μ↓0. In particular this works for T−T* arbitrarily smaller than μ²; in exactly that regime the inverse-volume contrast is unresolved and can be unbounded. The two tests concern different actual observables on the SAME Gauss data. This is a result about the constraint and physical Hamiltonian symbols evaluated at these slices, NOT a claim about the evolved finite graph state or the regularity of the Einstein solution beyond its singularity.

**Finite regulator.** Use the canonical normalization and the verified clover E,D and double bracket in `canonical-dust-axial-helicity.md`. Write w_l=W=a²=T^(4/3), r_l=ρ_l/2=a a_x=T^(1/3)(T−B(x_l))>0, B(x)=b₀+d cos x, d>0, T*=b₀+d>0. In terms of proper time dot, the transverse rotation b=μβ dot a is spatially uniform, and Θ_l=β∫_{x_l}^{x_l+μ}dot a_x(T,x) dx is affine in μ and μ sinc(μ/2)cos(x_l+μ/2), with bounded smooth coefficients for T near T*. Fields are sampled directly on this phase space; r is a centered local transverse flux label, not a claim that every transverse face average of the continuum triad equals its point value. Let c=cos(b/2), s=sin(b/2), k=c/s. Do NOT set the Gauss-normal velocity to zero. Define D=(r_l+r_{l+1})sinΘ_l−(r_{l−1}+r_l)sinΘ_{l−1}, U=cosΘ_l−cosΘ_{l−1}. Explicitly,
    
    P_l := r_l sin(b) ∂_{G_l}K' = −c²sin(b)D/16 + W c² cos(b) U/4.
    
Here K'=−{ΣE,Σv}_can at FIXED Darboux G. To derive it use independent J_j=G_j−w_j+w_{j−1}, temporarily. At J=0, V_{J_l}=0, V_{J_lJ_l}=√W k²/(16r_l), E_{J_l}=√W k h_l/(2r_l), with h_l the signed clover, and total E_{Θ_l}=2√W cs cosΘ_l. Differentiating both products in the bracket at fixed G gives
    
    r_l K'_{G_l}= −(k/8)Σ_j(r_j+r_{j+1})∂_{Θ_j}h_l
                     −(W/4)Σ_j∂_{b_j}(k_l h_l)
                     +√W k²(E_{Θ_l}−E_{Θ_{l−1}})/16.
    
The last term is from differentiating the volume momentum at fixed G; evaluating a bracket on a gauge-fixed slice before variation loses it. At uniform b, h_l=−cs U/2 and k_l h_l=−c² U/2 under a common transverse-angle perturbation. The three contributions are −c²D/16, −W cs U/8, +W k²cs U/8. Multiplying by sin b proves the regular formula for P above. A separate rational two-direction variation differentiates the TOTAL clovers and volumes directly, without any use of this formula, at unequal radii (one as small as 1/18001) and four distinct axial rotations.

**Why no other inverse transverse radius is hidden.** For arbitrary positive W_j=(w_j+w_{j−1})/2, Θ_j,b_j and r_j>0, J=0,
    
    V = Σ √W_j r_j,  E = Σ 2c_j²s_j² r_j/√W_j + 2√W_j g_j,
    K'|_{J=0} = −Σ E_{Θ_j}(r_j/√W_j+r_{j+1}/√W_{j+1})/4
                −Σ E_{b_j}√W_j/2.
    
The coefficient E_Θ is independent of r; E_b is affine in the radii. Thus U_j^b=∂_{ρ_j}K' is independent of radii and T_j=∂_{w_j}|_J K' is affine in them. It is the latter derivative that enters the axial insertion, since T_j=∂_{w_j}|_G K'+∂_{G_j}K'−∂_{G_{j+1}}K'. Let A_l=(T_l+T_{l−1})/2. The exact double-K term splits into a smooth part and one exceptional term:
    
    L_l = r_l (U_l^b)²/√W + 2 A_l√W U_l^b + P_l²/(r_l√W).
    
At J=0, E_l has no inverse radius, and the signed momentum is D^x_l=√W sin(b)U/2.

**Uniform arbitrary joint limit.** All constants below hold up to the limiting material time and for every x_l, not just centers on the cosine maximum. Here r_{l+1}−r_{l−1}=O(μ |sin x_l|), Θ_l−Θ_{l−1}=O(μ² |sin x_l|), Θ,b=O(μ). Consequently D=O(μ²|sin x_l|), U=O(μ³|sin x_l|), P_l=O(μ³|sin x_l|). The identity sin²x=(1−cos x)(1+cos x) and r=T^(1/3)[(T−T*)+d(1−cos x)] bound P_l²/(r_l√W) by O(μ⁶) even if T−T* decreases at an arbitrarily fast rate. All remaining terms analytically extend as functions of (μ,x_l,T) to the compact endpoint by the affine expressions. This extends the FORMULA for estimating its derivatives, not the nondegenerate Gauss chart at r=0. On smooth samples the leading brackets give U_l^b=−b/2+O(μ²) and A_l=−Θ_l/2+O(μ²). One way to see it is to insert E=Σ[b_j² r_j/(2√W_j)+√W_j (b_{j+1}Θ_j+b_{j−1}Θ_{j−1})/2]+O(μ⁴) into the displayed exact K'. Every derivative has a fixed finite stencil. Replacing neighboring smooth fields by a common value in the terms linear in b,Θ costs O(μ²); their homogeneous polynomial is −rb−WΘ/2. Differentiation over all occurrences of a site gives the two indicated velocities. The corresponding signed F_l=E_l−2(1+β²)L_l/β² satisfies
    
    F_l/μ² = −[a_x (dot a)²+2a(dot a)(dot a_x)]/2 + O(μ)
            = −2/3 + O(μ)
    
uniformly. With physical factor 2/κ this is signed density −4/(3κ). Normalized D^x_l/μ²=O(μ² |sin x_l|), so the ordinary positive timelike Brown and Gaussian densities, √(C²−|C_i|²) and |C|, differ by O(μ⁴) uniformly; both converge to 4/(3κ). Since each total is the Riemann sum of those densities, the same conclusion holds for total charges times coordinate volume. The separate inverse-volume readout from the previous packet can still be phase dependent at critical resolution or diverge; none of this removes the simultaneous true curvature singularity. No fixed-ℏ or uniform time-evolution statement.

**Checking scope.** Lean leaf: elimination of the spurious cotangent, the cleared exceptional denominator, pinning identity, exact nonconstant four-layer witness, and clock comparison identity. Actual Poisson contraction, spatial estimates and joint limit above are analytical. The input AD file and its short independent replay use rational arithmetic only.
