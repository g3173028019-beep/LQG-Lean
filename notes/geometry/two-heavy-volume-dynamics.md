[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Measured shape dynamics under the RS-volume flow

On n spin halves plus two distinguished spins A,B as in volume-heavy-reduction.md, evolve by the genuinely observed kinematical volume V_RS=√(κ³R/8), with ħ=1. Measure O_i=J_i·(J_A−J_B) at a single chosen half leg i. This is the difference of two physical face angles with their flux norms restored, not a diagonal test operator. V_RS is used as an explicitly chosen kinematical generator. It is not the gravitational Hamiltonian constraint or an external lapse.

Let s be the total spin of the heavy pair, V_s its exact physical value above, and r the spin of the other n−1 halves. A fixed r sector is a quartet of (A,B,1/2,r); by Gauss, r=s±1/2. The r-sector is at most two dimensional, one magnetic Gauss vector for each s, repeated d_{n−1}(r) times. Because O_i acts on no spectator, it cannot change r or its multiplicity. Its physical transition is fixed by [C_AB,O_i]=4i q_{iAB}: between s and s+1, the Casimir spacing is 2(s+1), while the actual |q| link is √T_AB(s+1)/4 in the common r=s+1/2 sector. Thus
  |⟨s+1;r|O_i|s;r⟩|²=T_AB(s+1)/[4(s+1)²].
This transfers an independently checked magnetic hopping link into an actual shape transition (not a fitted oscillator frequency). For fixed s>0, the projected vector J_A−J_B is [(C_A−C_B)/C_s] times J_AB by the multiplicity-one SU(2) vector decomposition inside V_s, or directly the diagonal pair Casimir. Therefore the diagonal O_i element is o_{s,r}=(C_A−C_B)(C_r−C_s−3/4)/(2 C_s); for s=0 it is zero.

The COMPLETE normalized Gauss trace two-time function is consequently
 C(t)= [Σ_{s,r} d_{n−1}(r)o_{s,r}²]/D
     + [2/D] Σ_{s,s+1 admitted} d_{n−1}(s+1/2) T_AB(s+1)/[4(s+1)²] cos[(V_{s+1}−V_s)t],
where D=Σ_s d_n(s), the first sum runs only over admitted r=s±1/2, and d vanishes outside its admissible range. With equal heavy spins A=B the static term vanishes identically by exchange parity. A sum of shape transitions, not a claim that all other observables are determined by the one angle.

For four halves plus A=B=1, this gives C(t)=(4/3)cos[(V₁−V₀)t]+(5/12)cos[(V₂−V₁)t], C(0)=7/4, and the actual magnetic block trace transition weights are exactly 4 and 5/4 before the factor 2/D. They follow analytically because T(1)=8,T(2)=20,d₃(1/2)=2,d₃(3/2)=1. A single six-dimensional independent magnetic calculation returned both weights (no truncation). For fixed A,B as n grows, V_{s+1}−V_s is O(n^(-1/2)). At fixed t this volume flow freezes, whereas t=τ√n resolves the finite residual lines √(κ³/8)(B_{s+1}−B_s)/(2√b₃), with b₃=1/(16√3), B_s the linear-in-n impurity energies. Coincident B_s can leave slower lines at zero on that clock.
