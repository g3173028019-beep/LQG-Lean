[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Strict dust-energy sign and physical volume moment obstruction in the original cosmological-constant LQC Hamiltonian

This is an independent model from the Maxwell/radiation clock: Husain–Pawłowski, *Dust reference frame in quantum cosmology*, [arXiv:1108.1147v1](https://arxiv.org/html/1108.1147v1), Class. Quantum Grav. 28 (2011) 225014, Sec.3.2 Eqs.11–14 and Sec.3.3 Eqs.15–21. We use the *actual* first-order dust-time physical Hamiltonian, not a square root and not a YDM effective model. Its hyperbolic, classically de Sitter-like branch on a specified original positive-volume lattice has a simple ac spectrum on the full real line. There is a severe and precise observable-domain obstruction if one imposes a strict sign of the dust energy as the source's Sec.3.3 separates positive and negative energy sectors: in either sign-restricted subspace, every nonzero state has **infinite every positive physical volume moment**. This result concerns the diagonal geometrical volume defined by the original lattice, not a newly defined bounded proxy or a changed inner product. The full unrestricted original unitary dynamics and its self-adjointness are not contradicted. We do not assign a cosmological-constant sign/scale from the inconsistent printed conventions until checking the final published version; the theorem is formulated in the actual Jacobi coefficient, which fixes the operator without such ambiguity.

## 1. Actual original positive lattice and its Jacobi parameter

In the source Eq.11, H_G=−A sqrt(|v|)(N−N^-1)² sqrt(|v|), A=3πG/(8α)>0, with N shifting v by one. Work on the actual invariant positive even lattice v=2(m+1), m=0,1,..., on which the only bond to v=0 vanishes exactly from the square root. The same lattice is obtained by reflection from its negative orientation and may be used in the symmetric orientation Hilbert space with its isometric normalization. We make no assertion about other offsets, where crossing signs need not vanish with this bare ordering. The cosmological term of Eq.15 is linear in |v|. After dividing the true Hamiltonian by 2A, define a real number a as the complete diagonal coefficient divided by (m+1). The original true Jacobi operator is
    (J_aψ)_m=a(m+1)ψ_m−√((m+1)(m+2))ψ_(m+1)−√(m(m+1))ψ_(m−1),
where the last term is zero for m=0. The zero cosmological term gives exactly a=2, and adding the literal positive or negative diagonal coefficient shifts a. In the printed Eq.15 the literal expression is a=2+ρ_c Λ/(2πG). Its explanatory text and Eq.16 use a sign inconsistent with that literal display (and a scale convention is also not reconciled here), so our precise spectral and observable statement is for the actual coefficient interval |a|<2, irrespective of which symbol convention for Λ is chosen. This interval is precisely the hyperbolic one: the principal holonomy dispersion a−2cos p changes sign, its endpoints have zeros corresponding to the two-wedge case discussed in the source. The volume V is the actual multiplication 2α(m+1), and the physical dust time unitary before any sign projection is exp(−i 2A t J_a) in the Schrödinger convention Eq.4.

Conjugate by the unitary diagonal sign (−1)^m to obtain positive off-diagonals; this does not change geometric volume probabilities or domains. Henceforth J_a denotes that equivalent operator. Carleman's Jacobi condition Σ 1/√((m+1)(m+2))=∞ gives essential self-adjointness on finite support. Below we also explicitly construct its exact spectral transform for |a|<2 and no finite cutoff.

## 2. Exact normalized hyperbolic spectral transform

Choose φ∈(0,π) by a=−2cosφ. Define polynomials P_m(x) by the holomorphic generating function
    F(z,x)=Σ_(m≥0) P_m(x) z^m
          =(1−e^(iφ)z)^(-1+ix)(1−e^(−iφ)z)^(-1−ix), |z|<1,
using the logarithms zero at z=0. Logarithmic differentiation gives
    (1−2cosφ z+z²)∂_z F=(2cosφ+2x sinφ−2z)F,
hence the exact recurrence
    2x sinφ P_m=(m+1)P_(m+1)−2(m+1)cosφ P_m+(m+1)P_(m−1),
with P_-1=0,P₀=1. This is the Meixner–Pollaczek polynomial family with representation index 1, but all normalization facts needed below are established directly.

Set
    w_φ(x)=2 sin²φ x e^((2φ−π)x)/sinh(πx), x∈R,
with continuous value 2sin²φ/π at zero. It is strictly positive and exponentially decaying on both ends (since 0<φ<π). Its tilted moment transform is
    ∫_R e^(2b x) w_φ(x) dx=sin²φ/sin²(φ+b)
for real b sufficiently close to zero. To verify, first Fourier transform sech² t by the Euler beta substitution u=e^(2t), giving ∫ sech²(t)e^(2ixt)dt=2B(1+ix,1−ix)=2πx/sinhπx. Fourier inversion therefore yields sech²(t)=∫[2x/sinhπx]e^(−2ixt)dx. Analytic continuation in the strip of convergence gives the tilted real argument identity just stated. In particular w_φ dx is normalized.

For small real z,y define A_z=1−e^(iφ)z and β_z=−arg A_z. The exact F(z,x)=|A_z|^-2 exp(2xβ_z). Its double-product integral is
    ∫ F(z,x)F(y,x) w_φ(x)dx
      = sin²φ/[|A_z A_y|² sin²(φ+β_z+β_y)]
      =1/(1−zy)².
The last equality follows from Im(e^(iφ) conjugate(A_z A_y))=sinφ(1−zy), by the explicit product e^(iφ)−(z+y)+e^(−iφ)zy. Differentiate at zero or use uniform small-disc convergence with the exponential weight; comparison of Taylor coefficients gives ∫P_mP_n w_φ=(m+1)δ_mn. Thus p_m=P_m/√(m+1) form an orthonormal family whose recurrence is exactly the actual positive-offdiagonal J_a at spectral multiplication 2x sinφ.

These polynomials are complete. If f∈L²(w_φ dx) is orthogonal to every polynomial then the Fourier transform of f w_φ extends holomorphically to a complex neighborhood of the real axis by Cauchy–Schwarz and the strictly exponential weight. All derivatives at zero vanish, hence that holomorphic function is identically zero, and Fourier uniqueness gives f=0. Therefore the spectral map from the original ℓ² gravitational basis to p_m in L²(w_φ dx) is unitary, and by the already proved self-adjointness it intertwines J_a with multiplication by 2x sinφ on the true infinite space. The spectrum is simple, purely absolutely continuous on R, with no zero atom. In particular the positive and negative energy projections are exactly multiplication by the indicators of x>0 and x<0. These are true spectral projections of the original actual physical time generator (up to the positive scale 2A and possible convention for dust-energy sign).

## 3. Analyticity forced by any positive geometric volume moment

The decisive bridge is a direct unrestricted complex spectral estimate for the actual normalized polynomial basis. Let x vary in a compact complex set with |Im x|≤s<1/2, writing t_x=Im x. Expand the two factors of F in the generating variable:
    a_j(x)=(1−ix)_j/j!, b_j(x)=(1+ix)_j/j!,
    P_m(x)=e^(−imφ) Σ_(j=0)^m e^(2iφj) a_j(x) b_(m−j)(x).
Uniformly on the given compact x set,
    |a_j|≤C(j+1)^(t_x), |b_j|≤C(j+1)^(−t_x),
    |a_(j+1)−a_j|≤C(j+1)^(t_x−1), |b_(j+1)−b_j|≤C(j+1)^(−t_x−1).
For example the first bound follows from the product a_j=∏_(l=1)^j(1−ix/l), using log absolute values = t_x/l+O_K(l^-2) uniformly for large l; the finite initial factors are uniformly bounded. The difference formula is exact by the rising factorial recurrence. The b estimates follow by reversing the sign. These bounds remain valid at accidental polynomial zeros.

The oscillation factor e^(2iφj) has uniformly bounded partial sums because φ∈(0,π) is fixed. Discrete summation by parts bounds the convolution by C_φ times its endpoint absolute values and total variation of a_j b_(m−j). The endpoint factors are O((m+1)^(|t_x|)); each variation term is bounded by the sum of
    (j+1)^(t_x−1)(m−j)^(-t_x)
    and (j+1)^(t_x)(m−j)^(-t_x−1),
up to a constant and harmless endpoint shifts. Splitting the sum into the two halves, each expression is bounded by C (m+1)^(|t_x|) log(m+2): on the side where a derivative factor has small index, sum the exponent t_x−1 or −t_x−1 with a uniform logarithmic bound times (m+1)^(max(±t_x,0)); on the opposite side the derivative factor is its value at m up to constants while the other exponent is strictly greater than −1, giving a uniformly bounded product because |t_x|≤s<1/2. Thus
    |p_m(x)|≤C_K (m+1)^(-1/2+s) log(m+2)
on every such compact set. This mild logarithm is sufficient and no asymptotic expansion near the singular endpoints is assumed.

Now suppose a physical vector ψ has ANY finite positive volume moment of order p>0. In the original geometric basis this is exactly
    Σ_(m≥0)(m+1)^p |ψ_m|² <∞,
since physical V=2α(m+1). Take 0<s<min(1/2,p/2). On every compact subset of the complex strip |Im x|<s, the exact spectral series ∑ ψ_m p_m(x) converges absolutely and uniformly by Cauchy–Schwarz:
    ∑ |ψ_m p_m(x)| ≤ [Σ(m+1)^p|ψ_m|²]^(1/2)
                         [Σ(m+1)^(-p)|p_m(x)|²]^(1/2),
and the latter sum converges by −p−1+2s<−1 even with log². Uniform tails follow by the same estimate. Each polynomial is entire, so the resulting function is holomorphic in the strip. On the real line it coincides almost everywhere with the exact spectral transform in L²(w_φ), because the finite spectral series converge in that Hilbert norm, and a subsequence converges almost everywhere to its Hilbert limit; the locally uniform analytic convergence fixes that same limit. This proves the necessary analyticity from merely one finite positive **original physical volume moment**, however small p.

If ψ is entirely in the positive-energy spectral subspace, its spectral transform vanishes almost everywhere on x<0. Since w_φ is strictly positive, the analytic representative vanishes on the negative open half-line by continuity. The identity theorem then forces it identically zero on the connected strip and in particular on the whole real axis. The unitary transform implies ψ=0. Identical reasoning holds for the negative-energy subspace. Therefore for every p>0,
    Ran 1_(0,∞)(J_a) ∩ Dom(V^(p/2))={0},
    Ran 1_(-∞,0)(J_a) ∩ Dom(V^(p/2))={0},
on the actual chosen positive lattice whenever |a|<2. Here Dom(V^(p/2)) is exactly the finite p-th moment condition, so the result is a complete strict-energy-sign obstruction, not merely an example of a sharp cutoff of a particular state. The true dust-clock Hamiltonian commutes with its energy projections; thus the obstruction holds at all physical dust times. A naive positive-form compression of the original unbounded volume onto a strict energy sector consequently has trivial form domain, and is not a densely defined physical observable there in that unchanged sense. Bounded volume-window observables, spectral cutoffs, or allowing both energy signs are different constructions and are not ruled out.

## 4. Concrete projected state calibration

For an explicit actual example choose the smallest nonzero volume basis vector δ₀ and project onto positive energy, then normalize by its strictly positive projected norm. Its true evolved spectral profile is C·1_(x>0)exp(−i τ 2x sinφ), where τ=2A times physical dust time. The sequence coefficients ψ_m obey the exact generating identity
    Σ √(m+1) ψ_m z^m = C∫₀∞ F(z,x)e^(−i2τ x sinφ)w_φ(x) dx,
since the generating series converges in L²(w_φ) for every |z|<1 by its exact orthogonal norm identity. Along z=r e^(iφ), r→1^- set A_r=1−r e^(2iφ). The right-hand side is
    C/[(1−r)A_r] ∫₀∞ f_r(x)e^(i L_r x)dx,
    f_r(x)=w_φ(x)e^(−arg(A_r)x),
    L_r=log|A_r|−log(1−r)−2τ sinφ.
The weight and its derivatives decay uniformly for r near one, because arg A_r→φ−π/2 and 0<φ<π. Integration by parts twice gives i w_φ(0)/L_r+O(L_r^-2) for the integral, with nonzero coefficient. Hence the generating function grows in modulus as a nonzero constant divided by (1−r)log(1/(1−r)), for every finite τ. As a secondary direct check of the obstruction, if even one moment p>0 were finite, Cauchy–Schwarz on that generating series would bound it by a constant times [Σ(m+1)^(1−p) r^(2m)]^(1/2); taking any 0<p≤1 no larger than the given finite power, this is O((1−r)^(-1+p/2)), contradicting its exact growth. This check does not replace the all-state analytic proof, but confirms the physical sharp-projection behavior independently.

## 5. Physical meaning and source scope

The original source Sec.3.3 reports two 'physical' sectors with positive and negative energy, and says volume expectation and dispersion can be calculated and give a positive-energy contracting de Sitter-like bounce. Our result identifies an exact obstruction if a sector is understood as the strict sign spectral subspace of the actual half-line Jacobi Hamiltonian and the geometric volume remains the source's multiplication α|v|. In this explicit, original invariant even-positive lattice and hyperbolic branch, those assumptions cannot simultaneously yield a nonzero state with finite geometric volume mean or variance. The theorem is not based on the printed signs or numerical calibration of Λ, nor on a claim of failure of self-adjointness. If the authors instead implicitly use a different projected volume observable or allow both energy signs in their volume-evolving states, the specific obstruction must be interpreted accordingly. The source's auxiliary mapping and final article version need further independent comparison before a broad paper-level conclusion. Full unrestricted physical dust-time Hamiltonian is self-adjoint and unitary as it should be; physical bounded observables and effective trajectories can remain useful. The result is a concrete quantum domain issue, different from the previously established radiation-clock half-wave threshold tails: the linear dust-time evolution can be perfectly unitary, yet a strict spectral sign selection itself makes all positive unbounded geometric volume moments impossible in the hyperbolic branch.

## Status

Finite Lean companion DustClockPositiveEnergyVolumeObstruction checks exact angular generating denominator and Jacobi normalization algebra. The original spectral transform and all-state analytic volume-domain obstruction are mathematical analytical proofs as above, not a full Lean proof. No full build, large numerical fit or unspecified alternate model. Exact branch described by diagonal a, with source Λ sign/units ambiguity explicitly separated.
