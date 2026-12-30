[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Direct genuine ordinary Euclidean near-stretched volume commutator: a uniform low-defect bound and first variation about the actual old cubic

The temporary open-spin zero-cluster result permits a better raw estimate for the actual Euclidean insertion in near-stretched old colors. Instead of comparing the open cubic only with its first-three scalar triple, compare the genuine temporary AL cubic DIRECTLY with the actual old AL cubic on the same carrier (tensored with the true auxiliary fundamental spinor). The old source is exactly Gauss invariant. The difference is a bounded-open-spin cross-product insertion of order j^(3/2)sqrt(D+1); a fixed smooth function reproduces the actual fractional-volume values on both relevant spectra including the exact zero levels. This proves a genuine norm bound on the full ordinary Euclidean one-arc word of order sqrt(eta j(D+1)) and a first-order operator expansion with remainder sqrt(eta)(D+1). In particular it provides an actual high-spin uniform bound at every fixed early angular defect, without a nonzero-volume guard or a substitution of the old zero spectral state.

## Same actual old-plus-auxiliary magnetic carrier, compared directly

Fix a genuine four-ray Gauss-invariant source fiber with current colors k0,k1,k2,k3 as in the near-stretched regime, K=sum_(i=0..2) k_i, D=K−k3=o(j), and k0,k1,k2~j. All prior radial history multiplicities supplying this current tuple are retained; they are not counted as extra spin cutoff factors. Temporarily attach a genuine fundamental source spinor to one selected old ray c as in the actual ordinary Euclidean holonomy-volume commutator. In the common tensor carrier of the old four magnetic ray representations and this true spin half, the actual old oriented cubic Q_old is the original four-ray operator tensored with identity on the spinor. The actual temporary Q_temp,c replaces the selected ray generator by J_c+S everywhere in the full oriented triple formula. Therefore the cubic difference is exactly linear in the true auxiliary spinor,

    Q_temp,c − Q_old
        = B_c · S,

where B_c is the fixed signed sum of old ray vector crosses for triples containing c, with their actual order/signs. No derivative of sqrt volume has been invoked at this stage. This is an exact magnetic operator equality on the shared carrier.

Restrict to actual total old-plus-spinor total representation G_total=1/2, as supplied by the selected old Gauss singlet tensored with the fundamental. The total OLD Gauss spin on this carrier is allowed to be 0 or 1 (do not force it to remain zero after temporary operations). Its generators therefore have bounded norm on the relevant actual old total-spin sectors. The first-three coupled old highest spin L can differ from k3 by at most one. All its possible deficits are consequently D+O(1), still sublinear. The previous cross-vector occupation estimates on each allowed first-three representation apply uniformly. Crosses involving the fourth old ray can be expanded using J3=G_old−sum_(i=0..2) J_i, including the exact self-cross terms i J_i; the extra terms involving the bounded G_old have norm O(j), and the first-three genuine cross products have combined norm O(j^(3/2) sqrt(D+2)). This bounds the direct difference on the entire actual total G_total=1/2 carrier:

    ||Q_temp,c−Q_old|| <= C j^(3/2) sqrt(D+2).

The bound applies before projecting into its individual shifted ray representation labels. The cubic operators both preserve the total open representation; B_c·S does as a scalar. There is no reliance on a full old representation's generic O(j³) operator norm, nor on a fictitious Gauss condition for the actual temporary magnetic state.

## Exact fractional volume comparison on the required auxiliary input

Set A=Q_old/j² and E_c=(Q_temp,c−Q_old)/j². The genuine old Gauss-invariant source tensored with the auxiliary spinor lies in the old G_old=0 sector, with the true closed cubic spectrum having a possible exact zero and all nonzero levels separated from zero in scaled units by a fixed positive gap, through the full sublinear-defect range established by the Heron congruence. The actual single-open-spinor cubics Q_temp,c have their corresponding exact small zero cluster (at most one per total current spin tuple) and all nonzero scaled levels uniformly separated from zero, by the preceding single-spinor theorem. This holds for either actual fundamental shift ±1/2 of the temporary ray.

Choose one fixed real smooth f that vanishes near zero and equals sqrt(|x|) on the separated nonzero spectra. The key point is that f(A+E_c) is the exact true normalized temporary fractional volume on the entire actual G_total=1/2 carrier, while f(A) is the exact old fractional volume ON THE ORIGINAL GAUSS INPUT. It may differ from the true old volume on other old G_old=1 sectors, but that does not enter the original commutator source: the old volume factor is applied to the genuine old Gauss wave before the temporary insertion. We do not assume exact smoothing on those unrelated old open sectors.

The established global first/second operator variation bounds for this smooth f, obtained from its Fourier integrable derivative weights, are uniform in the growing representation size and ||A||. Thus on the actual old invariant input ψ⊗u (u any auxiliary spinor):

    ||[ V_temp,c−V_old ] (ψ⊗u)||
       <= C eta^(3/2) j ||E_c|| ||ψ⊗u||
       <= C eta^(3/2) sqrt(j(D+2)) ||ψ⊗u||.

This is not a raw Hölder bound for an arbitrary near-zero out-of-domain vector. It exploits the genuine spectral parity gap of BOTH the old Gauss and single-spinor actual temporary volumes. It holds uniformly from D=0 through D=o(j), whenever the stated comparable-spin and true non-erasing chart assumptions apply. In particular at fixed D it is O(eta^(3/2) sqrt j) even if the old volume is EXACTLY zero. The explicit earlier stretched zero departure has this scale, so there is no extra vanishing caused by the old-zero right factor in the ordinary Euclidean word.

The exact leading operator variation is

    (V_temp,c−V_old)(ψ⊗u)
       = c_V eta^(3/2) j Df_A(E_c)(ψ⊗u)
           + O(eta^(3/2)(D+2)) ||ψ⊗u||.

This follows from the same true operator Taylor remainder O(||E_c||²), with f chosen as above. Its divided differences are between actual old signed-cubic spectral blocks on that total open carrier, including true old zero states. One can equivalently view this as the actual finite open-volume coefficient formula for the genuine temporary spinor. It requires no derivative of the nonsmooth unregularized sqrt at an arbitrary physical zero. Notice that the leading reference here is the ACTUAL old cubic A on the old-plus-spinor carrier, not merely the first-three closed triple of the temporary color block. This directly absorbs the old volume subtraction of the ordinary Euclidean commutator.

## Consequence for the actual full one-arc Euclidean word

The original ordinary Euclidean word contracts the temporary spinor matrix with the complete true fresh fundamental arc (both vector and scalar basis channels as dictated by the original trace), uses a fixed finite sum of actual wedge/complement orientations, and its usual eta^-1 prefactor. The transported old/temporary volume difference above is the one-endpoint source commutator in that genuine expression. Fresh Haar multiplication and spinor contractions have fixed finite operator norms, and the original true one-arc graph maps have bounded row/column neighbor counts on the compatible trace chart. Therefore the actual full Euclidean forward action on the fixed-D non-erasing source fiber satisfies the genuine uniform norm estimate

    ||H_E ψ|| <= C sqrt(eta j (D+2)) ||ψ||,

with all its actual angular channels retained. For a fixed finite collection of compatible histories and their actual orthogonal radial multiplicities the same bound follows from finite word neighbor sums. For any fixed D this is O(ell) with ell=sqrt(eta j), much better than the worst arbitrary low-volume raw Hölder bound O(sqrt(eta) j). The preceding nonzero first and second mixed-wedge coefficients show that the natural O(ell) early-depth Euclidean scale is genuinely attained in some of these true degenerate/low-volume source sectors.

The leading actual one-arc expression is similarly the above first volume variation inside the real fresh angular wedge, with overall remainder O(sqrt(eta)(D+2)). For D=o(sqrt(j)) that remainder is o(ell), so the remaining nonzero channel problems in the early bridge can be attacked by the explicit true divided difference Df_A(E_c) and actual Clebsch projections, instead of attempting a uniform expansion of singular sqrt|Q| across an unknown temporary zero. This result alone does not identify the leading mixed-color coefficient at every D and gives no autonomous Hamiltonian trajectory through the entire path. Nor does it extend the one-spinor exact-zero argument to the larger multiple-open-spinor nested Lorentzian terms; they retain the possible second-order near-zero cluster contributions that were separately identified. It is a genuine norm and leading variation theorem for the actual ordinary Euclidean word, part of the original full ordinary dynamics.

Lean checks the direct old/temporary subtraction and first-variation algebra and scale powers; the true angular/open-spin magnetic norm estimate, actual single-spinor spectral match, uniform smooth functional calculus and full original Euclidean word bound are analytic.

