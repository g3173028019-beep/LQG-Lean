[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive source-dependent fermion shift, its unavoidable nonlocality, and a closed KS rectangle

The previous no-go excludes **bare** KS background translations commuting with all matter CAR between naturally polarized Weyl Fock sectors. Here is an explicit positive transport preserving their vacua with an exact abelian composition law, and exactly which physical structure it loses. If one requires the intrinsic helicity-parallel transport instead, two ordinary commuting densitized-triad displacements return a neutral particle–hole detector with a measurable phase. These are not incompatible conclusions; they are different choices of transport.

## Sharp support-preserving obstruction

Fix the same marked T³ with number-conserving charged half-density test space L²(T³;C²). Suppose a one-particle unitary U and its inverse preserve the support in **each** spatial open set (spatial points are not to be relabeled by a diffeomorphism). It preserves each localized subspace, hence commutes with characteristic projections, first for opens and then by the monotone class theorem for all measurable sets. Therefore U is multiplication by a measurable unitary 2×2 matrix u(x). This is an argument for strictly support-preserving linear CAR transformations, not for arbitrary nonlinear automorphisms.

For two constant nondegenerate spatial frames B₀,B₁ in the massless Weyl symbol σ·B_ip, apply the same Parseval/angular-limit calculation as for smooth Gauss rotations, now with different input and output projectors. This proof only needs square-integrable Fourier coefficients of u, true for bounded u even without differentiability. For Fock normality one needs the order-zero mismatch to vanish. Its nonnegative angular/spatial integral vanishes only if

    B₁p/|B₁p| = Ad(u(x))[B₀p/|B₀p|]       for a.e. x and all p≠0.

After fixing a permissible x, continuity extends equality from almost every direction to every direction. Thus B₁B₀⁻¹ is a positive scalar times a rotation, because a real linear operator preserving all rays is scalar after removing the rotation. No anisotropic shape change admits a normality-preserving, support-preserving one-body shift, even if one allows an arbitrary local spin rotation instead of identity. This is a necessity result; nonconstant local phases can cause further lower-order obstructions. Constant conformal rescaling and a constant coframe rotation do work here, as they should.

## Explicit nonlocal positive solution with abelian composition

Restrict electric labels to the marked positive diagonal densitized triads E (more generally positive symmetric triads in a fixed framing). Their one-particle helicity axis is n_E(p)=Ep/|Ep|; the common factor in the inverse-triad symbol E/√det E has no effect. For n_*(p)=p/|p| we have n_E·n_*>0. At every nonzero momentum take the unitary

    B_E(p)=[I+(σ·n_E)(σ·n_*)]/√[2(1+n_*·n_E)].

It is the shortest spin rotation matching the reference positive and negative projectors to those at E. Equivalently, in real quaternion notation its numerator is (1+n_*·n_E, n_*×n_E), with the spin matrix convention for an oriented rotation. The normalized two-component matrix intertwines both projectors, not just the eigenvalue. Treat any finite-dimensional zero block by a fixed convention. Set U_{E′,E}=B_{E′}B_E† for *all* allowed pairs. These uniformly bounded Fourier multipliers satisfy U_{E″,E′}U_{E′,E}=U_{E″,E} exactly. On the finite particle plus conjugate-hole Fock fibers second quantization therefore gives an exact unitary composition, vacuum to vacuum. Coupled to the genuine gravitational displacement of the background label, its two paths around any admissible additive rectangle agree. The price is literal:

    V ψ_E(f) V⁻¹ = ψ_{E′}(U_{E′,E} f),   generally ≠ ψ_{E′}(f).

The phase convention is tied to a reference frame; its dependence on momentum direction is genuine spatial nonlocality by the obstruction above. In particular this is a **dressed** translation on the marked positive chart (or a partial chart translation), not a representation of the original bare commuting gravity–CAR algebra or a claim about arbitrary singular triads. The earlier Gauss-fiber maps transport this chart construction covariantly to its liftable local gauge orbit.

## Why intrinsic, helicity-parallel transport is not the same abelian action

Take ordinary *additive* KS labels E=diag(u,v,1) with the square 1≤u,v≤2. Every corner and every intermediate label is realized by positive constant flat torus data, with K=0 and no matter source required for the background. The two increments are precisely the two constant densitized-triad additions diag(1,0,0), diag(0,1,0), not rectangular directions invented in a nonlinear chart. For fixed lattice momentum p∥(1,1,1), the actual helicity direction is n=(u,v,1)/√(1+u²+v²). On one straight edge of this square n travels a shortest great-circle segment. The Kato transport of the spectral lines has no arbitrary intra-line rotation on that edge; it is exactly the successive shortest-arc rotation, equivalently the geometric part of slow Weyl spin evolution with the two dynamical phases removed ([Berry, spin example](https://doi.org/10.1098/rspa.1984.0023)).

For the positively oriented closed rectangle the oriented solid angle of these *actual* symbol directions is

    Ω = ∫₁² du ∫₁² dv (1+u²+v²)^(-3/2)
      = atan(4/3)−2 atan(2/√6)+atan(1/√3)
      = 0.081455587595… .

A mixed primitive is atan[uv/√(1+u²+v²)]; its first u derivative is v/[(1+u²)√(1+u²+v²)]. There is no small-loop approximation or vanishing by torus symmetry. The oriented curvature for general p has numerator p₁p₂p₃ (divided by |Ep|³), so axial momenta or equal positive and negative unrevolved occupations would miss it. For the selected momentum the ± helicity lines acquire phases exp(∓iΩ/2). In a finite neutral two-level experiment take the reference vacuum and the particle–hole state c₊†(p)c₋(p)|vac⟩. The latter has zero net U(1) charge, zero total translation momentum, and even total center parity. Relative to the vacuum the cyclic Fock implementation gives exp(−iΩ), not an overall scalar; a transverse spin bilinear on the marked mode detects both quadratures. No choice of endpoint phases can change a closed-loop relative phase. The reference-flat abelian transport above instead gives identity on this loop. Consequently the true spectral parallelism, normal Fock fibers, and an abelian shift law cannot all specify the same dressed transport.

The square concerns a kinematic sequence of genuine geometry translations and spectral transport. It is not being presented as a source-free Taub/Kasner time cycle: if a time experiment is used to realize the Berry transport, the slowly changing metric is prescribed externally, and the result concerns its gapped fixed nonzero mode. The finite relative phase is insensitive to possible full-sea determinant conventions because both selected alternatives live in the same even CAR sector. KSShapeSpinTransport checks the shortest-rotation quaternion, true shape-space curvature numerator and mixed primitive algebra. Support decomposability, full Fourier/Fock implementation, curvature integration and operational interpretation are analytical.
