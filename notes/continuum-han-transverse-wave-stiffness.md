[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Pin-independent infrared stiffness and polarization splitting of actual conditional compact waves

Question left open by the two-local-link susceptibility: is the short-range term merely a direction picked by the pinned Lorentz half-slot, or a redefinition of one Wilson coupling? In the original signed Han all-spin model it does give a common long-wavelength coupling shift, but **no one such shift reproduces the finite-momentum transverse Hessian**, even with all pin directions averaged. The derivation starts from the differentiated original integral in continuum-han-induced-compact-susceptibility.md, not an independent plaquette model.

## A single hypercubic-symmetric measurement

On an even equal-sided N^4 microscopic torus, first choose a direction and sign uniformly from the 8 half-slots; use it as the common pin at all vertices, take the actual phase-dressed compact link coordinates, and observe the whole compact configuration with boosts and occupations integrated. The resulting marginal Haar density is the arithmetic mixture of the eight normalized densities. Each has exactly the same value at the identity by the signed-axis permutations of the original cubic complex; its first derivative in a single Cartan color vanishes by global compact conjugation flipping that color. Therefore the log Hessian of this one mixture at identity equals the mean of the eight log Hessians, without a log-of-average approximation. We differentiate in compact background angles, not in a fluctuating continuum metric.

Write a real edge wave as the real part of a normalized complex Fourier mode with phase p·x+p_i/2 on direction i. Let q_i=2 sin(p_i/2), Q=sum q_i^2 and choose a transverse amplitude a (q·a=0). With mean-square amplitude |a|^2 per site, its bare curl norm per site is Q |a|^2. The leading all-face coefficient is alpha=m/4+(1-wbar)/12 with the slack wbar of the previous note. For every fixed allowed nonzero generic Fourier momentum (or the Hermitian Fourier quadratic form directly, including zone endpoints),
    H_m(p,a)/V = alpha Q |a|^2 -
       { (q^T M q)(a* M a) - |q^T M a|^2
           + Q^2 [ (7/192)|a|^2 - sum_i q_i^2 |a_i|^2/512 ] }/8 + o(1),
    M_ij=(1/3-q_i^2/48) delta_ij - q_i q_j/64 .
Here H is the second derivative of minus the logarithm of the original compact marginal in the specified source. The small remainder is at fixed finite N as m increases. A pure compact exact gradient gives zero; restricting to transverse coordinates quotes the independent part of the quadratic form. All three color choices agree at quadratic order by one global SU(2); this does not linearize the entire finite theory.

## Why the pins cancel at leading wavelength, and what they leave

Use full 8-slot column vectors. The corner matrix at one vertex in Fourier space is, up to a common sign and i, the two-form z wedge u, where z=sum q_i t_i, u=sum a_i t_i and
    t_i = exp(i p_i/2) e_{+i} - exp(-i p_i/2) e_{-i}.
This follows by adding the four actual incident plaquettes with their spatial translation phases, not by treating the curls as independent fields. Write P for the orthogonal projection off constants, G0=L^+ for the unpinned pseudoinverse of the eight-slot corner Laplacian. The contrast vectors e_{+i}-e_{-i} span its four eigenvalues 1/6. The pair-sums orthogonal to the constant span its three eigenvalues 1/8. Thus tr G0=25/24, and t_i^* G0 t_j gives exactly the above M. In the p->0 limit the contrast is automatically mean-free and has variance 1/3 in this normalization. The true Fourier stiffness in the successive ultraviolet-then-long-wavelength limit, in Wilson convention cos(theta B/2), consequently reads
    beta_matched = m + (1-wbar)/3 - 1/18 + o(1)
as a matching of the quadratic gradient coefficient. More precisely subtract m and the finite term is the limit of 4[H_m/(V Q|a|^2)-m/4], taking m first at each fixed torus then p->0 along increasing tori. The boost-only shift is -1/18, independent of pin, gamma and fugacity; the occupation slack is a separate term. For example at t=1.290525 the full numerical finite term is about -0.9218264. For this last evaluation, with x=1/t let p_j be the mod-3 probabilities of the sum of the independent counts n=2 mod 3 with the ratios of the preceding note, k_j=(j+1) mod 3. Then wbar=3x^3/(1-x^3)+sum p_j k_j x^k_j / sum p_j x^k_j. This is not the renormalized gauge coupling after integration of the compact photon/gluon fluctuations.

For the finite-momentum part, a slot covector v in pin h is represented in the G0 metric by v-e_h sum(v). Since sum(t_i)=i q_i, sum(z)=iQ and sum(u)=0. Hence the pinned wedge is
    (Pz) wedge u - iQ (e_h-1/8) wedge u .
Here 1/8 in a vector expression denotes the constant vector with that entry. The second term averages to zero linearly over h, but its squared norm does not. Since the covariance of e_h-1/8 is P/8, its mean square is
    Q^2 u*[(tr G0)G0-G0^2]u/8.
The odd contrast and traceless pair-sum contributions to this last bracket are respectively 7/192 times cos^2(p_i/2) and 11/384 times sin^2(p_i/2) in the original i variables. Transversality kills the subtracted constant projection. This gives exactly the last Q^2 term of the displayed physical response. In particular averaging inverses before taking their determinant would give the wrong answer.

## Two distinct actual transverse responses with identical Maxwell work

Take p=(p0,p0,0,0), h=2sin(p0/2). Compare unit a=(1,-1,0,0)/sqrt(2) to unit a=(0,0,1,0). The leading m term and the occupation slack are the same. For the hypercubic-symmetrized actual compact marginal the first action Hessian exceeds the second by
    h^4/576 + 13 h^6/18432 + o(1)   per unit squared amplitude per vertex.
For an integer source check take p0=pi/2, N a multiple of 4 and >=8. Let c=cos(pi(x0+x1)/2), s=sin(pi(x0+x1)/2) on vertices. The first probe has two nonzero outgoing-link values c-s and -(c-s) in directions 0,1. The second has just 2c on direction 2. Each has mean squared link norm 2 and mean squared actual plaquette curl 8. The finite limiting stiffness difference per vertex is **29/1152**. An independent exact rational script computes every plaquette incidence across the four distinct spatial phases and all eight common pins directly. Some individual pins disagree even in sign, but their symmetric measurement has the stated definite difference. This is finite-regulator response of a true signed-model marginal, not physical birefringence of a Lorentzian vacuum.

There is also a useful redundancy diagnostic at the level of the explicit local next-order polynomial. Analytically extend that polynomial alone to q=(h,0,0,ih) and a unit polarization in direction 1. Now Q=q·a=0; the wedge has no constant slot on either index, so **every pin** gives the same value. The leading Maxwell form and all terms proportional to its linear field equation vanish, yet the stiffness polynomial on this source is +h^4/576. Thus the entire measured next-order term cannot be obtained simply by a multiplicative Maxwell renormalization plus a local linear change of compact variables proportional to the leading equations. The continuation is only an algebraic test of the computed local coefficient, not an assertion that the finite torus has this imaginary frequency, nor that the full photon pole shifts or a physical graviton exists. A proof about a dynamical pole/physical running would require integrating compact modes and controlling joint limits.

The Lean fragment checks the inverse-spectrum normalization and all scalar stiffness/splitting reductions; the independent incidence replay and the original differentiated fixed-volume integral establish their connection to the stated compact observable. No full build is used.
