[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual Weyl evolution from the exact time-symmetric geon data

## Why a harmonic Witten spinor need not be a stationary spacetime spinor

Take the genuine vacuum Cauchy development of the previous graphless positive-mass Q₈ geon, locally about its K=0 slice. Work in Gaussian normal proper time τ and identify spin frames by parallel transport along the normal timelike geodesics. Fix Weyl chirality/time orientation so the flat Hamiltonian is D=c(e_i)∂_i with c(e_i)^2=−1 and i∂τψ=Dψ. Only test matter is considered, without altering the initial Einstein data. For normalized asymptotic ξ let the spinor's initial data in each spin structure be the *explicit* Witten field λχ already derived, not an arbitrary pointwise-matched wave.

At the reflection-symmetric slice, q′=0 and q″=−2 Ric(q) by the vacuum ADM evolution with K=−q′/2. The trace of q″ vanishes because R(q)=0; ∇·Ric=dR/2=0. Time reflection implies q‴=0, so the normal density/mean-curvature term in the Weyl equation and its first two time derivatives vanish there. In the parallel spin identification the Dirac variation in h is −h^ij c(e_i)∇_j/2 plus a Clifford zeroth-order term built from div h and d tr h; see [Bär–Gauduchon–Moroianu, Thm 5.1](https://arxiv.org/pdf/math/0303095). Thus D′=0 and D″=Ric^ij c(e_i)∇_j. Since Dλχ=0 the true Lorentzian Weyl evolution satisfies
  ψχ′(0)=ψχ″(0)=0,    ψχ‴(0)=−i Ric^ij c(e_i)∇_j λχ.
This is no static-background ansatz: freezing the spatial metric would have incorrectly set the entire jet to zero. The local vacuum Cauchy development suffices without global stationarity or a solved future geon metric.

## A finite local temporal readout after specified global preparation

At the designated end Ric_ij=M(δ_ij−3n_i n_j)/r³+O(r^-4). In the shared local frame the difference of the nontrivial and trivial Witten preparations is η nξ/r²+O(r^-3), η=8sqrt(2), from the true lifted Dirac solution. Its covariant gradient to leading order is η(c_j−3n_j n)ξ/r³; spin-connection corrections are O(r^-4). Contract: the tidal matrix A=I−3nnᵀ squares to I+3nnᵀ, of trace six. A symmetric Clifford contraction is minus its trace. Hence
  ψχ‴(0,rn)−ψtriv‴(0,rn)=6i M η ξ/r⁶+O(r^-7).
The common ψ‴ is O(r^-5), so the order-r^-2 difference of the initial spinors cannot contaminate this displayed leading difference in the local temporal overlap.

Take the imaginary part of ⟨ψ(0,x), P_(τ→0)ψ(τ,x)⟩ along the same freely falling observer, using its spatial-spin bilinear and spacetime parallel transport. Constant U(1) phases of either preparation and local orthonormal-frame changes drop out; no gauge electromagnetic potential has been included. The difference of the cubic Taylor coefficients between any nontrivial structure and the trivial one is
  M η |ξ|²/r⁶+O(r^-7).
The sign flips with the opposite chirality/time convention. This is a time-coherence observable, not an order-r^-6 local probability difference: the leading contribution is a phase. Norm measurements alone would miss it.

The globally normalized Witten field tends to a constant and is not a normalizable one-particle wavepacket. For a measurement tube one can multiply each initial field by a smooth compact cutoff equal to one near its entire initial domain of dependence. By finite propagation this gives the same local result for sufficiently short times, with known preparation amplitude or a normalized local overlap. A real positive rescaling needed to normalize the full packet is not part of a universal scattering coefficient; it can be calibrated with the local initial density.

## What is and is not a causal detection of spatial topology

The initial profiles were selected by solving four different **elliptic** global boundary problems. If the initial fields and sources are instead identical under the common spin-bundle identification on a causal diamond, their retarded local Weyl evolutions agree there identically. More globally, under the usual asymptotic-predictability/completeness assumptions, [topological censorship](https://arxiv.org/abs/gr-qc/9305017) and the [domain-of-outer-communications theorem](https://arxiv.org/abs/gr-qc/9902061) give simply connected exterior communication domain for ordinary infinity. Spin structures then restrict equivalently there: no identical-source exterior scattering signature follows from this elliptic preparation. We do not assume those global causal hypotheses already proved for the future maximal development of this multiple-hole quotient. Distinguish a state-preparation signal, genuine local time evolution, and an unsupported claim of probing behind a horizon.

**Verification.** KSGeonWeylTimeJet checks the true monopole tidal square, trace-free condition and trace-six contraction. The vacuum Cauchy evolution, parallel-spin variation, asymptotic jet and causal domain arguments are analytic. This is test Weyl propagation on the classical GR bridge, not the quantum gravitational Hamiltonian.