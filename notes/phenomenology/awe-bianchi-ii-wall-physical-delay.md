[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Bianchi II derived wall: Kasner map and exact quantum reflection delay relative to the same classical wall

This note gives physical content to the exact limiting quantum curvature wall and the actual original polymer full-sector prepared scattering established in awe-bianchi-ii-quantum-wall.md, awe-bianchi-ii-wall-scattering-packet.md and awe-full-sector-extension-limit.md. Primary original model arXiv:0910.1278v1 (https://arxiv.org/pdf/0910.1278), direct canonical operator normalization. The comparison uses the *same exponential potential* in both its classical Hamiltonian and its quantum realization, and fixes a free-region phase/time convention. No full polymer Planck-regime scattering law or unproved uniform scattering limit is inferred.

## 1. Exact normal momentum reflection generates the standard Kasner map

In logarithmic volume/shape coordinates q=σ1+σ2+σ3−constant, x=σ2−constant, y=σ3−constant, let z=−q+2x+2y be the wall normal coordinate. The actual derived quantum wall generator is 4πG(k_x k_y−H_z), H_z=−∂z²+4β²γ² e^(4z), in the gauge that tends to one on the incoming free side. A free incoming generalized wave exp[i(p z+k_x x+k_y y)], p>0, has original directional log momenta

    (p_1,p_2,p_3)=(-p,p+k_x,p+k_y).

The outgoing wave exp[i(−p z+k_x x+k_y y)] has

    (p'_1,p'_2,p'_3)=(p,−p+k_x,−p+k_y)
                   =(-p_1,p_2+2p_1,p_3+2p_1).

Thus the exact quantum reflection in the limiting wall preserves the tangential spectral labels and effects the familiar linear directional Kasner-momentum reflection. It preserves the kinetic invariant

    K=p_1p_2+p_1p_3+p_2p_3=k_x k_y−p²

by direct expansion; it also preserves the scalar-clock frequency ω=√(4πG K). The positive-energy sector has K>0, so the directional sum S=p_1+p_2+p_3 cannot vanish because S²=∑p_i²+2K. Its reflected value is S'=S+2p_1, also nonzero because K is unchanged.

Under the source canonical normalization, p_i c_i is represented in the regular limiting directional logs by −4πGγℏ p_i up to an irrelevant common same-ordering constant in the momentum differences. In the classical massless harmonic-time relation V H_i = p_i c_i/γ, define the usual normalized Kasner exponents κ_i=H_i/(H_1+H_2+H_3)=p_i/S and κ_T=dot T/(H_1+H_2+H_3)=−p_T/(4πGℏ S), choosing the common orientation sign convention. The energy constraint p_T²/ℏ²=4πG K gives ∑κ_i²+8πG κ_T²=1. Reflection yields exactly

    κ'_1=−κ_1/(1+2κ_1),
    κ'_2=(κ_2+2κ_1)/(1+2κ_1),
    κ'_3=(κ_3+2κ_1)/(1+2κ_1),
    κ'_T=κ_T/(1+2κ_1).

For the usual incident branch k_x,k_y>0 and p>0, positivity K>0 gives k_x+k_y>2p, S=p+k_x+k_y>3p, hence −1/3<κ_1<0 and the denominator positive. The scalar momentum itself is unchanged. These formulas are about the free portions of the quantum limiting wall: in the normalized wall spectral picture they are exact pushforwards of incoming tangential/normal momentum labels and apply to bounded functions of the displayed Kasner ratios on packets kept away from vanishing denominators. The phase of reflection carries additional information not captured by this classical map.

## 2. Exact quantum reflection phase derivative

The decaying wall solution is K_(ip/2)(βγ e^(2z)), with incoming e^(ipz) and outgoing e^(−ipz). Its verified reflection coefficient is

    S_Q(p)=Γ(ip/2)/Γ(−ip/2) · (βγ/2)^(−ip), p>0.

Write S_Q=e^(i δ_Q(p)), with any locally smooth phase; the derivative is independent of the integer branch choice. Taking the logarithmic derivative and using complex conjugation for the Gamma function and its logarithmic derivative gives

    δ'_Q(p)=Re ψ(ip/2)−log(βγ/2),

where ψ=Γ'/Γ. This is an exact phase-derivative observable, not a WKB approximation.

Using the standard digamma asymptotic (NIST DLMF Eq.5.11.2, https://dlmf.nist.gov/5.11.E2), valid on the imaginary ray since it is away from the negative-real cut,

    ψ(z)=log z −1/(2z)−1/(12z²)+O(|z|^-4).

At z=ip/2 its real part therefore is log(p/2)+1/(3p²)+O(p^-4). Consequently the exact quantum reflection derivative is

    δ'_Q(p)=log[p/(βγ)] + 1/(3p²)+O(p^-4).

The additive logarithmic phase reference depends on the chosen normal coordinate origin, as any reflection phase must. The difference from the classical wall with the identical origin below is invariant under such a translation.

## 3. Classical wall with the same potential and the same scalar clock

Fix tangential k_x,k_y and incoming p>0 in the positive branch. The classical normal Hamiltonian is H_z=π_z²+4β²γ²e^(4z)=p². The source positive-frequency convention exp(+iT ω) corresponds to scalar-clock Hamiltonian −ω with ω=√(4πG(k_xk_y−H_z)) fixed on the trajectory. Hence

    dz/dT = (4πG/ω) π_z.

The turning point satisfies 4β²γ²e^(4z_t)=p², so z_t=(1/2)log[p/(2βγ)]. Fix the turning time at T=0. Solving the exact scalar-clock trajectory gives

    z_cl(T) = z_t − (1/2)log cosh(8πG p T/ω),
    π_z(T)=−p tanh(8πG p T/ω).

Indeed its derivative has the required clock velocity, and π_z²+p² sech²(...)=p² verifies the energy. In the remote free portions,

    z_cl(T) = z_eff − (4πG p/ω)|T| + o(1),
    z_eff = z_t+(1/2)log 2=(1/2)log[p/(βγ)].

For fixed incoming extrapolation, reflection across this effective classical intercept shifts the free outgoing intercept by 2z_eff. Thus the classical comparison phase derivative in exactly the same spatial convention is

    δ'_cl(p)=log[p/(βγ)].

In particular the quantum correction is not a dimensional comparison to the bare turning location z_t or an arbitrary hard-wall reference: it is relative to the true classical exponential wall's complete free-region trajectory with the same scalar clock.

## 4. Exact wavepacket centroid comparison and resolved semiclassical clock delay

Take the smooth compact positive-energy spectral amplitude F(p,k_x,k_y) used in the preceding normalized wall-scattering packet, with ||F||=1. Define the two outgoing free packets with amplitudes S_Q(p)F and S_cl(p)F, where
S_cl(p)=exp{i[p log(p/(βγ))−p]} (an additive constant phase is immaterial). Include the common scalar-clock factor exp(iT ω(p,k)). Both are ordinary normalized free outgoing packets on the full normal real line with kernel exp(−ipz), and have finite z first and second moments because their momentum amplitudes are compact smooth and away from p=0.

In this outgoing Fourier convention the position operator z acts on the amplitude by −i∂p, including the usual tangential Fourier variables as spectators. Therefore the exact difference in their normal centroids, at every common scalar-clock time T, is

    <z>_Q − <z>_cl
      = ∫ |F(p,k)|² [δ'_Q(p)−δ'_cl(p)] dp dk
      = ∫ |F|² [Re ψ(ip/2)−log(p/2)] dp dk.

The common clock factor and the original spectral amplitude derivative cancel exactly. Thus this is a genuine normalized packet comparison of the physical reflection phase, not merely a statement about a generalized eigenfunction. A smooth packet narrow around p_0≫1 has centroid shift

    Δz(p_0)=1/(3p_0²)+O(p_0^-4)

in the narrow-packet limit; more generally the asymptotic integrand is uniform on high-p compact relative bands. It is positive for sufficiently large p, so in the same spatial convention the quantum reflected packet is delayed on the outgoing decreasing-z trajectory. Its outgoing scalar-clock group velocity is ω'=-4πG p/ω. Relative to the same distant detector position, the narrow-packet delay is

    ΔT(p,k)=−Δz/ω'
            = [ω/(4πG p)] [Re ψ(ip/2)−log(p/2)]
            = ω/(12πG p³)+O(ω/p⁵).

This statement concerns positive-energy packets with k_xk_y>p² even as p becomes large; if the tangential momenta grow with p, ω is the actual resulting energy and should not silently be regarded as fixed. The exact spatial centroid comparison remains valid for broad compact spectral packets, while a single time-of-arrival shift is naturally a narrow-packet notion.

## 5. What can be recovered on actual original polymer states

The earlier full original Bianchi II sector joint scalar-clock schedule yields polymer positive-frequency states for which the incoming and outgoing free *quantum* packet amplitudes are simultaneously reproduced in norm at the selected increasing clock times, with the nonclassical S_Q phase. Thus for any fixed finite truncation of the bounded spatial readout (a smooth compact approximation of z, or a bounded packet-window detector) those physical geometric expected values converge in that same schedule. The comparison S_cl can be represented separately using the same regular momenta and an analogous prepared target packet. Since the continuum outgoing free states have finite position moments, suitable increasing bounded cutoffs approximate their centroid values. A further explicit diagonal choice of band/preparation scales for each clock time and chosen cutoff is permitted by the earlier joint-schedule theorem, so the cut-off measurements approach the continuum centroid comparison as the cutoffs increase.

It would require stronger uniform integrability to infer uncut polymer z expectation convergence directly from norm convergence of states. We do not claim that, or a full fixed-state polymer S-matrix, uniform arbitrary-time Planck-bounce phase, or detection of this delay in cosmological observations. The derived limiting quantum wall does nevertheless predict an explicit, controlled correction to its own classical reflected data, retained in the true original high-volume prepared physical limit.

## Lean boundary

AWEBianchiIIWallPhysicalDelay.lean checks the exact momentum reflection invariant, sum and Kasner constraint algebra and the cleared sign of the leading digamma coefficient. Phase differentiation, original classical trajectory, wavepacket centroid, asymptotics and bounded readout preparation are analytic proofs.
