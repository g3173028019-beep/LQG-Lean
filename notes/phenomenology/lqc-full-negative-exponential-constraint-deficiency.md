[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Infinite deficiency of the full coupled densitized standard LQC constraint for the actual negative exponential scalar

Sources: Ashtekar–Singh, *Loop Quantum Cosmology: A Status Report*, arXiv:1108.0893v2, https://arxiv.org/pdf/1108.0893, original flat k=0 difference operator Eq.(2.45), auxiliary product preceding Eq.(2.50), superselection discussion, and potential insertion Eq.(4.22); Cailleteau et al., arXiv:0808.0190, https://arxiv.org/pdf/0808.0190, original canonical negative exponential matter Eqs.(1)–(3). The preceding fixed-volume matter packet found a limit-circle endpoint but explicitly left the actual coupled quantum constraint open. This packet resolves the essential-self-adjointness question for the concrete original densitized difference ordering and conventional real compact-support auxiliary domain with that same potential. The proof retains the **entire infinite volume lattice and original difference operator**; it does not assume that the coupling is bounded, replace it by a finite compression, or infer deficiency merely from a single decoupled channel.

## 1. Actual coupled operator and domain

In the review's standard flat densitized ordering the geometric difference action is (with its notation ν, λ)

    (ΘΨ)(ν)=−(3πG/(4λ²)) ν [(ν+2λ)Ψ(ν+4λ)−2νΨ(ν)+(ν−2λ)Ψ(ν−4λ)].

The real symmetric orientation-even lattice sector with nonzero volumes ν=4λn, |n|=1,2,… suffices; the zero-volume state is excluded from the auxiliary product as usual. Use the review's geometric auxiliary norm Σ_{ν≠0}|ν|^-1 |Ψ(ν)|² (or its equivalent orthonormal-basis rephasing/normalization). On this orientation-even sector the difference operator is real symmetric on finite volume support, and sends each fixed orthonormal basis vector e_n supported on a ±ν pair to a finite-support vector of the genuine coupled lattice. The same analysis applies to other real symmetric finite-shift alternate orderings with this positive nonzero diagonal matter coefficient, but we only need the displayed actual source ordering.

The review's Eq.(4.22) writes the scalar quadratic-potential insertion into the densitized Θ as Θ−(πGγ²/2)(Λ+8πGm²φ²)ν². Since V(φ)=m²φ²/2 there, and the undensitized scalar potential is exactly matter multiplication, the same densitization with Λ=0 and the source actual V(φ)=−U exp(2aφ), U>0, a=λ_sκ/2>0, gives on the full space

    C = −∂²_φ − Θ − Q exp(2aφ),

where Q is the strictly positive multiplication operator Q(ν)=q_* ν² on the nonzero-volume sector, q_*=8π²G²γ² U in the review's displayed unit convention. A different fixed positive overall ℏ normalization leaves the proof unchanged, with the corresponding q_*. This follows from the original form ∂²_φΨ=−[Θ−8π²G²γ² V(φ)ν²]Ψ; multiplying the constraint equation by −1 chooses the displayed sign. In particular the actual negative exponential potential enters with a **negative** sign relative to scalar -∂², not a positive wall. The original source potential Hamiltonian does not require rearranging volume and φ multiplication.

Let

    H_aux = H_geom ⊗ L²(R,dφ),
    D0 = finite real-volume-support complex linear combinations of e_n⊗C_c^∞(R).

The data of the symmetric minimal C_0 are these explicit source coefficients on D0. It is densely defined, symmetric by integration by parts for φ and the original geometric product for Θ, and closable. Neither Θ nor Q is assumed bounded. Its adjoint C_0* is defined in this same complete auxiliary Hilbert space. We study the full joint operator, not the family of Θ−potential operators at fixed φ, and not a positive-frequency deparameterization that has discarded the scalar second derivative.

## 2. Exact adjoint-domain witnesses despite the actual volume coupling

For each fixed actual volume-pair basis vector e_n let Q e_n=q_n e_n, q_n>0, and define

    z_n(φ)=(√q_n/a) exp(aφ).

The ordinary real Bessel functions J₀(z_n), Y₀(z_n) solve exactly

    [−∂²_φ−q_n exp(2aφ)] f(φ)=0.

Choose one smooth real cutoff χ(φ) which is zero on (-∞,0] and one on [1,∞). For every n construct two vectors of the full auxiliary Hilbert space,

    F_n(ν,φ)=e_n(ν) χ(φ) J₀(z_n(φ)),
    G_n(ν,φ)=e_n(ν) χ(φ) Y₀(z_n(φ)).

They are square-integrable: the cutoff removes the left endpoint and the Bessel amplitudes at large positive φ are O(z_n^-1/2)=O(exp(−aφ/2)). Importantly their separate second derivatives and potential terms need not be individually square-integrable. Their exact **combined** differential-plus-potential expression is square-integrable, because it cancels identically where χ=1, leaving only smooth χ derivative terms on the compact cutoff interval. The full geometric term is not discarded: it is exactly −Θ e_n multiplied by the entire scalar factor. Since Θ e_n is one genuine finite-support geometric vector of finite norm, this term is also in H_aux, no matter how its norm grows with n. We only require each fixed n, not a uniform bound as n→∞.

Integration by parts against an arbitrary vector of D0 now proves F_n,G_n∈Dom C_0*: the formal expression C acting on each is the actual weak adjoint action and belongs to H_aux by the preceding argument. This is a domain proof in the full infinite lattice Hilbert space. In particular, it does not use an artificial boundary condition at a largest retained volume. The output C_0*F_n includes the original neighboring volumes via Θ e_n, even though the witness vector itself has localized geometric support.

## 3. Nonzero true coupled boundary form and infinite deficiency

Use the real skew boundary pairing on Dom C_0* (complex extension understood)

    B(F,G)=<C_0*F,G>−<F,C_0*G>.

For two witnesses in the same volume component, the diagonal geometric expectation cancels between the two terms by reality/symmetry. The exponential terms cancel in the pointwise integration of the differential boundary identity. One may perform the calculation first on a finite φ interval with infinite volume product unchanged; the cutoffs make the left endpoint zero. The limit exists because both adjoint vectors and their images are in H_aux. The right endpoint pairing is, up to the overall inner-product sign convention, the φ Wronskian. At χ=1 it is exactly

    W_φ(J₀(z_n),Y₀(z_n))
      = a z_n W_z(J₀(z_n),Y₀(z_n))
      = a z_n · 2/(π z_n) = 2a/π ≠0.

Thus the full coupled C_0* is not symmetric. This single pair already disproves essential self-adjointness of the minimal symmetric C_0 on D0.

More strongly, for distinct n≠m the differential and potential terms pair to zero by the geometric orthogonality even if the e_n/e_m are nearest neighbors. The actual geometric off-diagonal terms also cancel exactly between the two contributions:

    <Θ e_n,e_m> ∫ f̄_n g_m dφ
     = <e_n,Θ e_m> ∫ f̄_n g_m dφ

by the source symmetry of Θ. This is the crucial use of the real coupled lattice action; one cannot discard the terms separately if n,m are neighbors. Hence for an appropriate common overall sign convention,

    B(F_n,G_m)= (2a/π) δ_(nm),
    B(F_n,F_m)=B(G_n,G_m)=0.

Require any finite linear combination Σ_n(α_nF_n+β_nG_n) to lie in Dom(cl C_0). Its boundary pairing with every adjoint-domain vector must then vanish by the definition of closure/adjoint. Testing against G_m and F_m forces all α_m=β_m=0. Therefore these vectors give arbitrarily many linearly independent nonzero classes modulo the minimal closed domain. In particular the quotient Dom C_0*/Dom(cl C_0) is infinite-dimensional.

For any densely defined closed symmetric operator the von Neumann decomposition gives the dimension of this quotient as the sum of its two deficiency indices (defect spaces at ±i). The original geometric matrix, potential, cutoff domain and scalar derivative are all real, so ordinary complex conjugation is an antiunitary involution preserving the symmetric operator and mapping the +i kernel of C_0* to the −i kernel. The two deficiency indices are therefore equal. Since the Hilbert space is separable, the result is precisely

    n_+(cl C_0)=n_−(cl C_0)=∞.

Here infinity means countably infinite Hilbert dimension of each defect space. Self-adjoint extensions exist by equality of indices, but the differential-difference expression plus the compact-support symmetric core alone does not specify a unique such extension. Their von Neumann choices may mix volume boundary data; we have not classified them or shown that each independent volume phase extends as a separately adjustable physical parameter. The fixed-volume Bessel reflection result of the prior packet therefore cannot simply be multiplied across volumes to define the true coupled physical spectrum.

## 4. Physical significance and exact limitations

The classical effective solution in the original source drives φ to +∞ in finite proper time even while a remains finite. The above boundary form is located exactly at that scalar endpoint, now in a **full infinite coupled quantum difference constraint**. It establishes that, under the given densitized ordering and original compact-support auxiliary core, ordinary unique self-adjoint spectral group averaging is not automatically provided by the bounded holonomy geometry or by the ESA of the free matter Θ. One must select/justify legitimate extra domain data or a different formulation. This is an original operator-level reality obstruction for the explicit unbounded negative exponential matter choice.

It is not a proof that full LQG has singularities, a claim that the source massless LQC operator lacks ESA, or a contradiction of the geodesic classification of the effective scalar solutions. The review's discussion of self-adjoint extensions of the φ-*frozen* Θ(m) in the positive quadratic-potential context is a separate issue: the present proof analyzes the full mixed (ν,φ) densitized constraint with the actual negative exponential potential and a φ→+∞ boundary. Nor do we show that a physically motivated preferred domain, a different lapse/densitization or a different deparameterized quantization cannot give a satisfactory unique theory. The next true physical gap is construction and comparison of admissible extensions and their physical spectral/rigging spaces, not merely choosing an arbitrary reflection phase from the fixed-volume model.

Lean boundary: LQCFullNegativeExponentialConstraintDeficiency.lean verifies finite potential and true geometric-link cancellation algebra and the independent-boundary-coefficient implication. The complete adjoint-domain witness construction, Bessel Wronskian, minimal-domain quotient and von Neumann deficiency proof are infinite-dimensional analytic results separate from those Lean identities.
