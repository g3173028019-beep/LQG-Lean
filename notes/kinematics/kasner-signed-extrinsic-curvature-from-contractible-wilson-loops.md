[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Contractible SU(2) Wilson loops determine the signed, nonflat vacuum Kasner tensor

The compact quadratic constraint distinguishes expanding from contracting gravitational clock sheets. Is the difference visible at a single time in **pure closed Barbero holonomies**, rather than assumed known from the classical clock momentum? For the actual homogeneous vacuum branches the answer is yes away from the flat locus. Six leading small-plaquette area responses determine K². A particular difference of two small, **contractible** Wilson loops gives the missing sign of K. Neither a matter source, an open SU(2) edge, nor a winding around the entire universe is needed. On the rank-one vacuum branch all contractible Wilson traces are exactly those of the static connection, so the nonflat restriction cannot be dropped.

## Which physically specified data are compared?

Use a marked, oriented flat T³ spatial slice whose metric is I in a constant oriented orthonormal coframe. The homogeneous second fundamental form K is real symmetric. The vacuum scalar constraint is (tr K)²=tr(K²) and momentum constraints vanish. As in the preceding homogeneous-cone note, these data have an actual Bianchi I vacuum development, not just freely assigned TT labels. Choose the convention for K once; the orientation of time reverses its sign. The torsion-free spin connection vanishes in this frame; for fixed known signed nonzero Barbero parameter γ the genuine SU(2) edge transport on a coordinate straight segment εu is exp[ε τ_{Bu}], B=γK, τ_a=−i(a·σ)/2. The coordinate frame specifies the compared loops and the spatial metric used to infer K from them; no unknown quantum reference system is being treated as a classical mark. All measured quantities below are normalized fundamental traces and invariant under arbitrary internal SU(2) gauge transformations.

## The even part only measures the shape Gram

Let U_u=exp(ε τ_{Bu}), and L_uv=U_u U_v U_u⁻¹ U_v⁻¹. Then

    1−tr(L_uv)/2 = ε⁴ |Bu×Bv|²/8+O(ε⁵).

Indeed the logarithm of the exact commutator begins ε² τ_{Bu×Bv}; the fundamental trace is a cosine. In fact this single rectangular trace is *exactly* even under simultaneous B↦−B for every ε, since its value is 1−2 sin²(ε|Bu|/2) sin²(ε|Bv|/2)(1−[(Bu·Bv)/(|Bu||Bv|)]²). Degenerate axes give trace one by continuity.

Because Bu×Bv=cof(B)(u×v), six limiting readings with n=u×v chosen as e_i and e_i+e_j recover the real symmetric matrix G=cof(B)ᵀcof(B) by polarization. This uses ordinary local parallelograms with freely chosen small marked vectors; the auxiliary n need not be unit. If B is invertible then det G=(det B)^4, and

    K²=BᵀB/γ²=√(det G) G⁻¹/γ².

No sign of time orientation can possibly follow from this part of the data alone.

## The orientation-sensitive loop is local and gauge invariant

For a fixed positive orthonormal spatial frame e1,e2,e3 put a=B e1,b=B e2,c=B e3. Form two based loops from the first 12-plaquette and a translated 31-plaquette. Their ordered holonomies are

    M_± = L_12 U_(±e1) L_31 U_(±e1)⁻¹.

The second plaquette is actually drawn at the far end of its connector before returning. Spatial homogeneity is why its untransported matrix has the same expression L_31. Each entire loop lies in a ball of diameter O(ε) and is contractible. With W_±=tr(M_±)/2,

    lim_(ε↓0) (W_+−W_−)/ε⁵ = −|a|² det(a,b,c)/2.

For an exact verification, write real unit quaternions as U=sI−i v·σ. If f,g are the vector parts of L_12,L_31 and (u,v) is the first connector, conjugation gives (R_U−R_U⁻¹)g=4u(v×g). Hence the **exact finite-loop trace difference is −4u f·(v×g)**. The small-edge expansions are f=(ε²/2)(a×b)+O(ε³), v=(ε/2)a+O(ε³), g=(ε²/2)(c×a)+O(ε³), u=1+O(ε²). Finally (a×b)·[a×(c×a)]=|a|² det(a,b,c). All limits are ordinary analytic finite-matrix limits; on any compact bounded set of B the remainders are uniform. No semiclassical state or formal infinite-dimensional differentiability is hidden in the calculation.

## Recovering the whole signed tensor, and the genuine exceptional case

The sign of det B is minus the sign of the fifth-order response. Recover det K's sign with the known γ³ and the fixed oriented frame. A full-rank symmetric vacuum K necessarily has eigenvalues of relative signs (+,+,−) or the reverse. In the first case write them a', b', −c' with a',b',c'>0. The scalar constraint gives a'b'=c'(a'+b'), so c' is strictly smaller than *both* a' and b', and tr K>0. Thus sign(tr K)=−sign(det K), and the simple smallest eigenvalue of K² identifies the minority eigenspace. Writing Π_min for its spatial projector, the unique answer is

    K=sign(tr K) (I−2Π_min) sqrt(K²).

This remains valid in the locally rotationally symmetric case a'=b'; the two-dimensional majority eigenspace has only one sign. It is a tensorial statement relative to the measured spatial metric, not an internal choice of eigenframe. Straight-winding traces alone, or even every isolated single rectangular trace, cannot make this distinction; the fifth-order observable uses parallel transport between two curvature insertions.

For a singular vacuum K the same scalar constraint implies rank at most one: if its third eigenvalue is zero then the product of the first two is zero. B has a single color direction and is constant. All edge exponents then commute, so **every contractible closed path has identity holonomy**, no matter what its shape. Any global winding may depend on the remaining Abelian period, but all its traces are even under K↦−K. These rank-one directions give the locally flat Kasner exponents (1,0,0) up to permutation; the static K=0 slice and an expanding rank-one torus therefore cannot be separated by *any* purely local contractible Wilson data. Mixed triad–connection measurements, global periods and observations at multiple times are different observables.

**Scope of checks.** ALTTKasnerStapleWilson implements genuine four-component quaternion multiplication/conjugation, proves the exact opposite-connector closed trace difference at finite ε, the critical triple-curvature polynomial and its sign reversal, cofactor Gram identities, and the vacuum minority algebra. Analytic expansion and real symmetric spectral reconstruction are given above; this is a gauge-invariant classical readout, not a claim that all sharply localized loops are defined in a quantum Fock vacuum.
