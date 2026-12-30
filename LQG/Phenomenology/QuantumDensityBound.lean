import LQG.Phenomenology.QuantumDensityJacobi

/-! # The quantum critical-density inequality in physical units
Relate the edge-square identity to the symmetric lattice Jacobi row
itself. At each positive-volume site n the physical volume is
8πγGℏλ n. The ordering is ρ=(1/2)V⁻¹pφ²V⁻¹, not a square of an
arbitrarily reordered pφ/V. These arguments concern a dense finite
support core, independent of assumptions about pointwise wave packets.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset
open scoped BigOperators
noncomputable section

def bond (ω:Tape) (j:ℕ):=edge j*dot (scaled ω j) (scaled ω (j+1))
def rowSum (N:ℕ) (ω:Tape):=∑j∈range N,dot (ω (j+1)) (jacobi ω j)
def cellVolume (M:Model) (hb:ℝ):=8*π*M.γ*M.G*hb*M.lam
def densityQuotient (M:Model) (hb:ℝ) (N:ℕ) (ω:Tape):=
    (hb^2*(12*π*M.G)*rowSum N ω)/(2*(cellVolume M hb)^2*volumeSq N ω)

theorem dot_sub (a b c:ℂ):dot a (b-c)=dot a b-dot a c:=by
  simp [dot,Complex.sub_re,Complex.sub_im];ring
theorem dot_real_right (a b:ℂ) (c:ℝ):dot a ((c:ℂ)*b)=c*dot a b:=by
  simp [dot,Complex.mul_re,Complex.mul_im];ring
theorem dot_real_left (a b:ℂ) (c:ℝ):dot ((c:ℂ)*a) b=c*dot a b:=by
  simp [dot,Complex.mul_re,Complex.mul_im];ring
theorem bond_left_zero (ω:Tape):bond ω 0=0:=by simp [bond,scaled,dot]
theorem bond_right_zero {ω:Tape} {N:ℕ} (h:ω (N+1)=0):bond ω N=0:=by simp [bond,scaled,h,dot]

theorem row_local (ω:Tape) (j:ℕ): dot (ω (j+1)) (jacobi ω j)=
     2*(j+1:ℕ)^2*mag (ω (j+1))-bond ω j-bond ω (j+1):=by
  simp only [jacobi,dot_sub,dot_real_right,bond,scaled,dot_real_left]
  rw [dot_sym (ω (j+1)) (ω j)]
  unfold mag
  ring

theorem row_sum_exact (N:ℕ) (ω:Tape):rowSum N ω=2*volumeSq N ω-2*crossTerm N (scaled ω)+bond ω N:=by
  induction N with
  | zero=>simp [rowSum,volumeSq,crossTerm,scaled,dot,bond_left_zero]
  | succ N ih=>
    change (∑j∈range (N+1),dot (ω (j+1)) (jacobi ω j))=_
    rw [sum_range_succ];change rowSum N ω+_=_
    rw [ih,row_local];unfold volumeSq crossTerm
    rw [sum_range_succ (n:=N+1),sum_range_succ (n:=N+1)]
    unfold bond;ring

theorem quantum_green (N:ℕ) (ω:Tape) (h:ω (N+1)=0):
    rowSum N ω=edgeForm N (scaled ω):=by
  have h0:scaled ω 0=0:=by simp [scaled]
  have hN:scaled ω (N+1)=0:=by simp [scaled,h]
  rw [row_sum_exact,(gradient_identity N (scaled ω) h0 hN).1,bond_right_zero h,scaled_weight,add_zero]

theorem density_factor (M:Model) {hb:ℝ} (hpos:0<hb) (N:ℕ) (ω:Tape):
    densityQuotient M hb N ω=rhoC M*(rowSum N ω/(4*volumeSq N ω)):=by
  unfold densityQuotient rhoC cellVolume
  by_cases h:volumeSq N ω=0
  · simp [h]
  · field_simp [M.γ_pos.ne',M.G_pos.ne',M.lam_pos.ne',hpos.ne',pi_ne_zero,h];ring

theorem physical_form_bound (M:Model) {hb:ℝ} (hpos:0<hb) (N:ℕ) (ω:Tape)
    (h:ω (N+1)=0) (hv:0<volumeSq N ω):
    0≤densityQuotient M hb N ω ∧ densityQuotient M hb N ω≤rhoC M:=by
  have hh:=quantum_bracket N (scaled ω) (by simp [scaled]) (by simp [scaled,h])
  rw [scaled_weight,←quantum_green N ω h] at hh
  have hR:0<rhoC M:=by unfold rhoC;positivity [pi_pos,M.γ_pos,M.G_pos,M.lam_pos]
  rw [density_factor M hpos]
  constructor
  · exact mul_nonneg hR.le (div_nonneg hh.1 (by positivity))
  · exact mul_le_of_le_one_right hR.le ((div_le_one (by positivity)).mpr hh.2)

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.physical_form_bound
