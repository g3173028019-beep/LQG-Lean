[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual weak end-vertex wire: after its entire azimuth is integrated, which magnetic state is transmitted?

At the measured critical EPRL fan the signed low-cost integral was exponentially suppressed by a real axial frequency mismatch. That estimate did not say whether any angular transmission actually remains, which state it produces, or its attenuation rate. For the true, exactly saturated terminal with both weak radial spins **zero**, the following open subnetwork answers all three. The two zero-spin Lorentz wedges are KEPT; replacing them by ones gives the wrong state and exponent.

Fix the original four sky directions of the chosen measured P or Q fan, with all four radii R=a log J, any fixed a>1 (a=3 is the earlier physical three-cell chart). Leave the orbital azimuth of its unchanged side tetra C COMPLETELY unmarked; fix its radius and latitude and the other normal variables. On its two large equal-j spokes orient the actual invariant cup as a wire from B through C to the measured vertex A, identify the epsilon-dual with the usual spin representation, and leave its two magnetic endpoints open. The other two spokes are spin zero and end at Y,Z. This is a conditional quantum channel of an actual end vertex, not the whole terminal vertex, not its normalized signed probability, and not an unmarked angular lower on the entire band. Use the positive boost representatives at the fixed normals and fix A at the origin.

Let s=±1, launch the extremal state m'=sj along q_B from B, and write C's initial longitude as zero. Its measured old cap face has c_l=n_l·n_h and the other two faces have c_i=n_i·n_h. The ideal fan has q_C·q_B=−c_l, q_i·q_B=c_i. For i=Y,Z set U_i=artanh(c_i), U_l=artanh(c_l), η_i=|U_l+U_i|. These are distances in the **signed polar-rapidity coordinate**, not total angular distances. There is a unique nearer satellite * in this coordinate and η=η_* is strictly positive. In the actual four caps every U_l+U_i<0. The normalized outgoing state at A after the complete C azimuth average converges IN HILBERT NORM, up to phase, to the spin-j coherent ray **−s q_***. With the C azimuth frozen at its initial value it is instead the coherent ray −s q_C up to o(1). Thus the rare transmitted state follows the nearer of the two nominally vacuum satellite links, not the original wire latitude or an incoherent equatorial mixture.

More quantitatively put p=(1−c_l)/2. If H is the azimuth-averaged open wire and H₀ the same wire before averaging at longitude zero, then

    ||H |s j>||² / ||H₀ |s j>||² = [C_sky²+o(1)] [1−p+p exp(−2η)]^(2j) .

Here C_sky is strictly positive and explicit below. The normalized magnetic deficit D=j−s m under H has total-variation distance o(1) from Binomial(2j,p'), with p'=p exp(−2η)/(1−p+p exp(−2η))=(1+c_*)/2. In the (1,5,7) ordering the near satellite indices (zero based) at P are 1,2,1 and at Q are 1,0,1. The attenuation exponents −log(1−p+p e^(−2η)), **per 2j** in the squared norm, are approximately (2.25885, 0.162872, 2.03646) and (0.104246, 0.099551, 0.975400), respectively; the complementary flag exchanges P,Q. This is independent of fixed finite γ because the two angular carriers are the true spin-zero principal series. The absolute open amplitude also includes its ordinary γ-dependent endpoint factors and distance attenuation.

## 1. Exact open EPRL wire, uniformly including exponentially rare magnetic components

The two vacuum compact legs at C leave its normalized invariant d_j^(−1/2) times the bivalent identity. Write T_j=Y_j†π_(γj,j)Y_j, W(α)=φ(d_CY(α))φ(d_CZ(α)), and R_α the compact rotation about q_B. With C representative R_α G_C(0), covariance and [G_B,R_α]=0 give exactly
 
    H_(m,m') = d_j^(−1/2) [T_j(G_C(0)) T_j(G_C(0)^(−1)G_B)]_(m,m') · Ŵ(m−m') ,
    (H₀)_(m,m') = the same magnetic matrix times d_j^(−1/2) W(0).

We use D_j(R_α)=exp(−iα L_(q_B)) and Ŵ(n)=mean W(α)exp(−inα). On these equal-j wires m−m' is always an integer. Reversing both arrow conventions gives the unitarily dual description. No finite-spin edge has been substituted by a classical parallel transporter.

It is NOT adequate to drop the nonextreme Cartan modes with a polynomial operator-norm error and compare that error to an exponentially small signal. We need a coefficientwise RELATIVE estimate. Let c_J be the nonzero scalar along the central polar branch of the displayed two-edge product, with |c_J| comparable to exp(−d_AC−d_BC), including harmless 1+o(1) polar overlaps. For m'=sj one has, uniformly for **every m**,
     
    [T_j(G_C)T_j(G_C^(−1)G_B)]_(m,sj)
       = c_J <m_(q_B)|j,−s q_C> [1+O(J exp(−R))].

Indeed the top right fundamental singular vector of G_C^(−1)G_B is within O(exp(−R)) of +q_B and the top left vector is within that angle of −q_C. This follows either from the true hyperbolic angles at B,C or from multiplying the two boosts: their leading rank-one factors connect +q_B to −q_C with nonzero overlap because the skies are separated. Their orthogonal partners give the s=− sign. Thus the B extremal input in the incoming Cartan basis has each individual spinor-word amplitude with k flips bounded by C times its unflipped amplitude times δ^k, δ=C exp(−R). In the symmetric Dicke basis the usual square-root binomial multiplies this bound. The Cartan kernel stays diagonal; its norm is ≤C e^(−d) and its leading extreme has modulus ≥c_γ e^(−d) at the true large distances, uniformly in j, as in physical-three-cell-polar-fan-channel.md. It therefore preserves the word bounds up to constants. Rotating by another O(δ) at C preserves them with (Cδ)^k: the absolute expansion of a single tensor word is dominated by the tensor power with one-site weights (1+O(δ²),O(δ)), giving a factor (1+O(δ²))^(2j). Its unflipped component remains the leading one to relative O(jδ²), by the same estimate on terms with at least one flip. Apply the second Cartan kernel in the q_C frame in the same way; this physical transmitted extreme at A is −s q_C.

Finally change to the measured q_B basis. At the fixed, strictly interior polar angle both spinor components of −s q_C are bounded away from zero. For any given output bitstring, replacing k of its contributing input spinors by their opposite partners changes the magnitude by at most a fixed D₀^k relative to the all-extreme word. The absolute sum over all nonempty subsets is therefore bounded relatively by C[(1+CδD₀)^(2j)−1]=O(jδ). Symmetry identifies the same relative estimate for every normalized Dicke component m; the all-extreme projections are nonzero even at the ends. This controls rare large deviations rather than merely an unweighted ℓ² error. It also proves the frozen-azimuth state claim without projecting away its finite magnetic defects.

## 2. Exact vacuum Fourier harmonics and their two-spoke interference

Write u=q_C·q_B, v_i=q_i·q_B and β_i for the real longitudes of Y,Z. The actual hyperbolic cosine law gives cosh d_Ci=A_i−B_i cos(α−β_i), with
     
    A_i=cosh R_C cosh R_i−sinh R_C sinh R_i u v_i ,
    B_i=sinh R_C sinh R_i sqrt(1−u²)sqrt(1−v_i²)>0.

Set b_i=arcosh(A_i/B_i). Then B_i is comparable to J^(2a) and b_i=η_i+O(J^(−2a)); the limit follows from (1−u v_i)/[sqrt(1−u²)sqrt(1−v_i²)]=cosh(artanh u−artanh v_i). The true measured intervals obey cosh η_i>1+1/256 and |cosh η_Y−cosh η_Z|>1/32 in all twelve tests. These are interval-arithmetic guards from the actual rational Gram, not fits to the Fourier data. Consequently the entire C orbit avoids both Y and Z, even when it sweeps their longitudes, and there is only one slow angular carrier.

The physical vacuum coefficient φ(d)=d/sinh d is exactly ∫₀^∞dt/(cosh d+cosh t) (substitute tanh(t/2)). The real Fourier series of the positive circle resolvent consequently gives
     
    φ̂_i(n) = exp(−inβ_i) ∫₀^∞ exp(−|n| b_i(t)) /[B_i sinh b_i(t)] dt,
    b_i(t)=arcosh((A_i+cosh t)/B_i).

For any fixed 0<c≤|n|/J≤C the integral equals
     
    exp(−|n| b_i) [log(B_i/|n|)+O(1)]/[B_i sinh b_i].

For fixed n replace the numerator bracket by log B_i+O_n(1). To see the uniform error, split at t=log(B_i/|n|). On the lower piece the error in removing |n|(b_i(t)−b_i) integrates to O(1), since it is bounded by C |n| cosh(t)/B_i; the real denominator changes by at most that order too. On the upper piece while cosh(t)≤B_i, b_i(t)−b_i≥c cosh(t)/B_i gives an integrable exponential after moving the split to zero. For cosh(t)>B_i the bounded initial t interval is exponentially small for large |n|, followed by b_i(t)−b_i growing at least linearly with t−log B_i up to an additive constant. The n=0 tail is controlled directly by 1/sinh b_i(t). Independently for every n the absolute coefficient is ≤C exp(−|n|b_i)log(B_i)/B_i. These statements apply to the REAL scalar propagator and allow both radii and harmonic order to diverge together; a fixed-radius branch-point asymptotic alone would give the wrong logarithm.

Label the other satellite f so that η<η_f. Convolve these two true Fourier sequences. For n>0 proportional to J, division by exp(−inβ_*−nη)log(B_*/n)log B_f/(B_* B_f) gives the nonzero limit
     
    [sinh η (cosh η_f−cos(β_*−β_f−iη))]^(−1).

For n<0 take its complex conjugate after reversing the phase. Indeed each fixed convolution index k in the fast carrier contributes exp(ik(β_*−β_f−iη)) exp(−|k|η_f)/sinh η_f, and their sum is exactly its complex Poisson kernel. The fixed positive gap η_f−η gives a common summable exponential majorant after scaling, even if the two real longitudes are different; the log(B_*/|n|) and log B_* have bounded ratio here. Thus there is no unfounded positivity assumption about the product's harmonics. The same convolution gives an upper C exp(−|n|η)log(B_*)log B_f/(B_*B_f) for all |n|≤2j. Finite b_i correction times |n| tends uniformly to zero.

Divide by W(0), where each φ_i(0) is asymptotic to log B_i/[B_i(cosh η_i−cos β_i)]. The common magnitude multiplier of exp(−|n|η) is
     
    C_sky = (2a−1)/(2a) ·
      (cosh η−cos β_*)(cosh η_f−cos β_f) /
      [sinh η |cosh η_f−cos(β_*−β_f−iη)|] > 0.

The factor 5/6 at a=3 comes from the nearest vacuum link at frequency order J; the other real vacuum link remains at all its ordinary low harmonics. For a closed strictly positive interval of |n|/J the relative error tends uniformly to zero, not merely its logarithm.

## 3. A physical coherent output and measured-rate check

In the oriented magnetic basis about s q_B the frozen ray has each normalized component that of a symmetric product spinor, with flip probability p=(1−c_l)/2. Its mode difference m−sj=−sD. The two-vacuum filter multiplies this component, to a common phase and C_sky, by (exp(−η+i s β_*))^D. This is precisely a coherent spinor with its polar half-angle tangent reduced by exp(−η) and its longitude rotated to the nearest spectator longitude. Its unnormalized squared norm factor is (1−p+p e^(−2η))^(2j). The squared amplitudes weighted by this factor form the tilted binomial with strictly interior parameter p'. Outside any sufficiently wide closed interior window of D/(2j) around p', its relative norm is exponentially small by the true binomial tail and the all-mode bound on Ŵ. Inside, both the relative magnetic and relative Fourier approximations above hold uniformly. Hence norm convergence of the normalized vectors and the stated prefactor for the actual carrier follow, not just convergence of mean magnetization.

The signed outgoing polar rapidity in this oriented basis is U_l+η. Here η=|U_l+U_*| and U_l+U_*<0 on EACH specified cap, so U_l+η=−U_*. Its laboratory latitude and longitude are exactly those of −s q_*. This selection would not generally hold on different cap data; equal satellite gaps can instead permit interfering leading harmonics. We did not average over all remaining variables or infer a threshold lower for the 72-cell foam.

VacuumAzimuthTransmission.lean checks the hyperbolic latitude discrimination and scalar Fourier-root identities. vacuum-azimuth-transmission-guards.py independently verifies the real cap inequalities and the exact resolvent harmonic by direct circle integration; the EPRL representation, uniform tail argument and conditional semiclassical state are analytical, requiring independent audit.