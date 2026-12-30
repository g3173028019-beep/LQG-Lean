[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Separating the two Brown null layers; a smooth symplectic crossing map despite the singular instantaneous velocity

In the 4³ contact of `canonical-dust-brown-null-transmission.md`, the period-two symmetry forced x-layers 1 and 3 to reach R=0 together. Do the exact same full Hamiltonian, but now work in the larger Gauss C4 sector with independent variables on FOUR longitudinal layers (still transversely translation-invariant). The two null layers can actually be separated. At the exposed contact only ONE x-layer reaches a nonzero null momentum while all three other layers have R>0, and there is an open set of such incoming trajectories inside this larger invariant sector. On fixed regular times bracketing it, the full absolute-valued Brown flow defines a locally smooth symplectic transfer. This is not a claim about arbitrary symmetry-breaking multi-vertex ties in the full Hilbert space.

**Independent true normal responses.** At the exact algebraic contact parameter s>0 of the original certificate, retain its holonomies, all w=1 and G=0; set r₀=r₂=s, r₁=2s+e and r₃=2s−e. The perturbation is exactly gauge closed. A direct four-layer calculation using the actual pre-Gauss clover/volume bracket gives
    
    s² ∂_e C₁|₀ =
        2008677064797 s²/4420506250000
      + 2204496 s/276281640625
      + 746496/276281640625 > 0.
    
D₁ is independent of this radius direction. Since C₁=−1008/21025≠0, the true first R₁ response z=2C₁ ∂_e C₁ is nonzero and R₃ has the opposite response by translation by two sites. Why exact rational interpolation in the replay suffices: at fixed Θ,b,W and J=0 the regular Lorentz terms are affine in all radii, and the only exceptional term is P₁²/r₁ with numerator P₁ affine in the radii. This follows by the original K' volume differentiation, since E_Θ is independent of radii, E_b is affine there, and r₁ ∂_{G₁}K' consists of radius-weighted clover derivatives plus radius-independent terms. Consequently (2s+e)C₁ is quadratic in e; at e=0 the result s²∂_e C₁ is quadratic in s. The attached exact two-direction jet replay through the actual four-layer K insertions uses central differences on the FIRST quadratic, reconstructs the second from three rational values and independently checks it at a fourth.

Let J be the total regular even-layer energy, with the common positive symmetry factor understood. Its true Hamilton vector changes (R₁,R₃) by (a,a), a≠0 from the previous bracket certificate. Together with (z,−z) the columns give an invertible real two-by-two matrix. By the implicit function theorem there are nearby definite Gauss points z_δ at distance O(δ²) from contact with R₁=0, R₃=δ², arbitrary small δ>0. True volumes and the negative scalar branch remain regular, and both even layers remain strictly timelike. At the former simultaneous contact {R₁,R₃}=0 exactly by the exchanging x translation; smoothness gives {R₁,R₃}(z_δ)=O(δ²). Thus the actual new normal velocity is
    
    {R₁,J+sqrt(R₃)} = a+O(δ),
    
nonzero for sufficiently small δ. The local finite-time construction via signed sqrt(|R₁|) now gives an exposed single-layer crossing, remaining layers still regular: a symmetry-preserving open neighborhood of incoming strictly timelike Cauchy data exhibits the hit. The other odd layer need no longer share its fate.

**Real transfer across a cusp.** Locally write R=R₁, G=J+sqrt(R₃) and A={R,G} bounded away from zero. For the actual full H=G+sqrt(|R|) keep the continuous identity dot R=A through the event. On nearby data the map between a fixed positive-R and a fixed negative-R section, including accumulated proper time, is analytic in the section data: the positive- and negative-signed square-root ODEs from the previous packet are separately analytic up to their common endpoint. Their concatenation relative to this FIXED section is analytic; going between fixed proper times before/after the crossing is also analytic by the implicit function theorem since the final point is regular. This does not say that the instantaneous time-parametrized trajectory is differentiable *at* the hit.

For an independent preservation-of-symplectic-form argument regularize only the scalar function, Φ_η(R)=(R²+η²)^(1/4). Every new smooth H_η=G+Φ_η(R) still has dot R=A exactly. With R as independent variable,
    
    dz/dR=[X_G+Φ'_η(R)X_R]/A,    dτ/dR=1/A.
    
The scalar coefficients Φ'_η converge in L¹ on every fixed crossing interval to sgn(R)/(2sqrt(|R|)), bounded by 1/(2sqrt(|R|)); their derivatives with respect to section coordinates at fixed R are zero. Choose analytic coordinates including R near the transverse event. The equations for the remaining coordinates and their variational matrices then have an integrable uniform majorant and converge in C¹ in the input data by variation of constants and Gronwall. The final-time condition on a regular endpoint also converges in C¹. Hence the actual passage between fixed regular proper times is a C¹ limit of symplectic maps and is itself symplectic. There is no artificial reflection, finite waiting interval or irreversible loss of symplectic data in THIS local full-|R| extension; the ordinary timelike dust domain still ends at R=0. The argument does not quantize the classically enlarged branch.

**Receipt scope.** Lean checks positivity of the independently derived rational normal response and transversality determinant. The original K-jet source, implicit-function construction and section-passage theorem are analytical. The same nonzero independent pair also proves rank at least two for the simultaneous affine quantum singular normals on the unreduced tangent used in the quantum packet.
