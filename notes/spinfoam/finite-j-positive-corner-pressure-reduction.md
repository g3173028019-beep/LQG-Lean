[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact pressure reduction to diagonal reflected half-corners, and an unmeasured depth-two competing-pressure test

This is a **finite-J structural constraint on the genuine original full pressure**, independent of compact high-ray analysis. It uses the actual pointwise-reflected source-free CP operator and its actual common-seam half-cap decomposition. Arbitrary asymmetric full exterior states do not require independent pressure estimates: a precise mixed-corner Schwarz inequality reduces the unrestricted pressure upper to two genuinely positive reflected quantities, one a high-half pressure and the other a diagonal low-to-high transition norm. A true depth-two return of the positive low-window principal state supplies a second, constructive test for a strictly competing pressure. Existing original finite-J estimates do not yet decide either test. No artificial positive replacement of the signed radial sum or alteration of the spin-foam amplitudes occurs.

## 1. Actual seam-block Hilbert-Schmidt corners

Let Φ_J denote the exact pointwise-reflected original source-free transfer, multiplied by the genuine matching area normalization Z_J, and in the actual two-edge seam rephasing F. The fixed actual equator h_J is the reflected family. The full physical cap is the direct sum over the actual shared seam spin list s of S₂(H_s), where H_s is the full half-cap Hilbert space with the ordinary 15 internal colors and 12 physical tags unrestricted. The reflected transfer is compact, self-adjoint on this real physical Hilbert-Schmidt pairing, and completely positive. Write r_J=||Φ_J||. Its genuine Kraus formula is the one in pointwise-mirror-full-transfer: the sum over shared physical seam data ξ of A_(t,s,ξ) X_s A_(t,s,ξ)^†. The four nonshared interior radial labels and internal side tags of each half remain in its coherent amplitude A. They may NOT be independently removed as if they were Kraus histories. Incorporating the positive scalar Z_J simply scales all Kraus operators by sqrt(Z_J).

At each actual shared seam s let U_s project onto the genuine half-cap color lists whose ordinary unmatched dimensions are all ≤L, leaving every allowed high matched offset and shape tag. Set U=⊕_s U_s and V=I−U. When one ordinary shared seam color exceeds L the corresponding U_s is zero. Then the original full matching-window projection is EXACTLY the low-low half corner

    P(X)=U X U,

because every actual ordinary edge belongs to one half or is common to both. The physical half Gram rephasing F is scalar in the seam sector and commutes with this cutoff. Define the high-high corner R(X)=V X V. The two additional mixed Hilbert-Schmidt parts are U X V and V X U. They are actual orthogonal subspaces of the full cap Hilbert space, not new Kraus maps.

Put a_J=||P Φ_J P|| (the known positive compressed pressure), d_J=||R Φ_J R||, and b_J=||R Φ_J P||=||P Φ_J R|| by exact HS self-adjointness. The first two are norms of actual positive compact CP compressed operators, so each nonzero norm is attained at a nonnegative HS eigenoperator. No claim of simplicity is used. For the prescribed small positive-power cutoff L=J^λ, a_J tends to p_off>0 by the complete all-offset finite-window comparison. The other two quantities involve all remaining original histories and are not identified by that limiting theorem.

## 2. A true mixed-corner norm inequality, with no color dimension factor

More generally let {U_i} be any orthogonal resolution of the genuine half space by seam-preserving projections, for example dyadic bands of its ordinary colors. They may be infinite rank and their sets may be empty on some actual seam blocks. Denote the actual diagonal CP corner transition norms by

    c_ij = || U_i Φ_J(U_j · U_j) U_i ||_(HS→HS).

They are symmetric in i,j because Φ_J is physically self-adjoint; they are nonnegative and at most r_J. This is a norm of a true transition of positive reflected diagonal half-corners, not a matrix entry of a selected spin foam. The mixed transition from input corner jl to output corner ik obeys the exact inequality

    || U_i Φ_J(U_j · U_l) U_k ||_(HS→HS) ≤ sqrt(c_ij c_kl).      (1)

To prove it, take physical unit HS test operators X=U_j X U_l, Y=U_i Y U_k, block-diagonal in the true seam (rectangular on the indicated half-corners). Write their polar decompositions X=W |X|, Y=Z |Y|. For a true finite set of Kraus matrices, restrict each A to the relevant input/output corner by writing A_ij=U_i A U_j, A_kl=U_k A U_l in the underlying seam sum. Then

    Tr[Y† A_ij X A_kl†]
      = Tr[( |Y|^(1/2) Z† A_ij W |X|^(1/2) )
            ( |X|^(1/2) A_kl† |Y|^(1/2) )].

The two products are HS since square roots of positive HS operators belong to Schatten 4 and the true finite Kraus blocks are bounded. Hilbert-Schmidt Cauchy followed by Cauchy over the genuine Kraus labels gives the upper modulus

    [Σ Tr(|Y†| A_ij |X†| A_ij†)]^(1/2)
      [Σ Tr(|Y| A_kl |X| A_kl†)]^(1/2).

The polar identities W|X|W†=|X†| and Z|Y|Z†=|Y†| give these exact four positive half operators. On the counted shared seam the same block identity applies to each input/output label, so summing all of them is precisely a sum over the actual Kraus labels, not independent duplicate seam colors. Each bracket is a positive HS pairing of an actual diagonal CP corner, with unit HS norm factors. Passing to the full genuine reflected CP sums uses their established strong HS convergence on positive HS inputs, or monotone convergence of these nonnegative pairings along finite Kraus exhaustions. The two brackets are bounded by c_ij and c_kl respectively. This proves (1), even if individual ordinary spin-color matrix entries have signs. No estimate on Φ_J(I) in the infinite half space is invoked.

For a finite partition let G be the real nonnegative symmetric scalar matrix G_ij=sqrt(c_ij). Compare the array of HS norms of the actual output ij corners with the array of input norms, using (1). The scalar majorant is G tensor G, with Hilbert norm ||G||²; hence

    r_J ≤ ||G||².                                             (2)

For a countable half partition with bounded G on ℓ² the same result follows by finite-support arrays and compression limits; if G is unbounded the upper is merely vacuous. Thus any future physical dyadic block proof need estimate only the TWO label-scale indices of a reflected diagonal CP transition, not all FOUR independent half-scale indices of an arbitrary asymmetric full cap. It must nevertheless estimate these diagonal transition norms sharply enough for the scalar matrix norm; no counting of block tag dimensions is concealed.

For the literal low/high split,

    G = [[sqrt(a_J),sqrt(b_J)],[sqrt(b_J),sqrt(d_J)]],

and the exact Perron bound on the entire unprojected original transfer is

    max(a_J,d_J) ≤ r_J ≤
       [(sqrt(a_J)+sqrt(d_J)
          +sqrt((sqrt(a_J)−sqrt(d_J))²+4 b_J))/2]².          (3)

The lower is merely compression of an actual self-adjoint operator. The upper controls all asymmetric low-high corners, including an arbitrary superposition with no preferred reflection equality or intermediate measurement. The high-high compression R means BOTH half color lists have some ordinary color above L; if that color is on the shared seam there need only be one such physical ordinary edge, not necessarily two. Neither half is required to have the same full color list as the other.

A sufficient finite-J pressure closure criterion is now transparent:

    d_J ≤ p_off+o(1) and b_J=o(1)   ⇒   r_J→p_off.

If the positive high-high compressed pressure already exceeds p_off by a fixed amount along a sequence, its actual positive HS eigenoperator gives a competing physical Rayleigh state of the original operator. Alternatively suppose d_J≤p_off+o(1) but r_J≥(1+ξ)p_off for fixed ξ>0. Then (3) forces

    liminf b_J ≥ p_off (sqrt(1+ξ)−1)².

This is a necessary magnitude of a TRUE diagonal low-to-high reflected transfer for a competing pressure when the high-high diagonal pressure is no larger. It reduces the problem to physically accessible positive half-corners. It does not assert that b_J nonzero by itself guarantees a larger pressure (it may couple only subleading low modes).

## 3. A constructive competing pressure test from the true unmeasured depth two

There is a sharper test that targets the actual matched principal state rather than the worst norm b_J. Choose any positive normalized HS principal eigenoperator Y_L of the genuine low-window compression at its positive eigenvalue a_J>0. Regard it as an actual positive cap preparation, embedded in the full original Hilbert space. Thus P Y_L=Y_L, P Φ_J Y_L=a_J Y_L. Since the original transfer is CP its *full* output is a positive block operator in the true half space:

    Φ_J Y_L = [ a_J Y_L     B† ;
                  B         Z ],   Z=V Φ_J(Y_L) V≥0.

Put g_J=||Z||₂. If g_J>0, W=Z/g_J is an actual physical normalized positive preparation in the high-high corner. It is orthogonal in the original cap HS norm to Y_L. Their true full Rayleigh matrix has low diagonal a_J, off-diagonal <W,Φ_J Y_L>=g_J, and high diagonal <W,Φ_J W>≥0 (CP positive pairing). Therefore the actual unrestricted original pressure obeys

    r_J ≥ [a_J + sqrt(a_J²+4g_J²)]/2.                    (4)

In particular a nonzero lower limit of g_J in the normalized J scale constructs a STRICT competing pressure to p_off, not just a nonzero asymmetric macro amplitude.

The same test can be expressed without evaluating arbitrary output corners. Define the original **unmeasured** depth-two excess of this actual preparation

    Δ_J = <Y_L, Φ_J² Y_L> − a_J²
        = ||Φ_J Y_L − a_J Y_L||₂² ≥0.

This equality is exact by HS self-adjointness and the compressed eigenvector, and the two-band amplitude has no intermediate physical restriction. Positivity of the full output gives the usual actual HS positive-block factorization B=Z^(1/2) C (a_J Y_L)^(1/2) with ||C||≤1; Schatten 4,∞,4 Hölder yields ||B||₂²≤a_J g_J. Hence

    g_J² ≤ Δ_J = g_J²+2||B||₂² ≤ g_J²+2a_J g_J,

so g_J≥sqrt(a_J²+Δ_J)−a_J. In particular any Δ_J bounded below by a fixed δ>0 in the normalized pressure scale, with a_J→p_off, produces a strict competitor by (4). Conversely if r_J→p_off then Δ_J≤r_J²−a_J²→0 and g_J→0. These are genuine unmeasured two-step quantities on the physical low-principal source; they do not require differentiating an artificially dephased or spin-projected channel. If Δ=0 the low principal is an exact full eigenvector at that J, but this alone does not exclude a larger decoupled high-half pressure.

## 4. Why CP/reflection alone does not close the remaining finite-J gap

I checked the actual available finite-J estimates with the above corner reductions. The genuine low-radial complement estimate (finite-j-small-radial-complement) bounds arbitrary full exterior blocks including the two diagonal reflected high quantities only when all fourteen radial dimensions ≤J^κ. Its remaining partial radial sum is signed and cannot be treated as a CP summand: at fixed shared seam datum the internal half histories remain coherently summed. The proved compact high-normal comparable-shell upper is also only a restricted original integral, not a bound on the full c_ij nor an independent CP Kraus contribution. The existing actual macro/star lower pathways, though unmeasured CP positive, and the true positive full radial-zero summand on exterior spin sectors, do not supply a nonzero normalized g_J or Δ_J on the low principal; they have weaker polynomial scales or nonselectable internal interference. The known full absolute growing-half budget tail is far too weak to force d_J≤p_off or b_J=o(1) at the small polynomial ordinary cutoff. Prior near-principal leakage inequalities establish conditions on the unknown actual full eigenvectors, not these missing quantitative bounds. Thus (3) and (4) are concrete pressure-side reductions/tests, NOT evaluated claims about their unknown inputs.

For clarity the abstract CP inequality (3) is optimal without extra physical information. On a two-dimensional half space an auxiliary mathematical example with one real symmetric positive-entry Kraus matrix
    A=[[sqrt(a),sqrt(b)],[sqrt(b),sqrt(d)]],
    Ψ(X)=A X A,
is CP, self-adjoint and compact; take its two one-dimensional corners. Its three exact diagonal norms are a,b,d and its full HS norm is ||A||², attaining the upper in (3). This is just a sharpness illustration of the abstract inequality, NOT an EPRL replacement and NOT a physical competing state. It demonstrates why complete positivity or reflection symmetry alone cannot force high-corner pressure down to the low one, even with an explicit nonzero low principal. The original actual problem must still bound d_J and b_J through genuine finite-J high-label histories, or prove a nonzero actual competitor through (4) or an explicit high-high Rayleigh source.

**Proof boundary.** This is an analytical finite-J consequence of the true already-established reflected seam Kraus representation, compact self-adjointness and positive-cone principal property. The mixed corner bound, scalar Schur comparison and depth-two positive-block test have been proved above without estimating any unspecified original matrix coefficient. No new dummy Lean arithmetic leaf or unsupported full pressure upper is claimed.
