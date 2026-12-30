import LQG.Kinematics.PhysicalSpinCasimir
import LQG.Kinematics.FluxSpinSpectrum

/-! # Size of the terms omitted by the cubical large-spin projection
The two transverse flux squares at a single endpoint of a cubical edge
are genuine SU₂ generators, obtained by differentiating torus rotations.
Their sum on an extremal magnetic weight is j, not zero. Relative to the
Casimir this is 1/(j+1); the relative rms transverse flux is of order
1/√j. This single-endpoint statement is not a solution of the multi-edge
divergence or Hamiltonian constraints.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open Real Matrix Filter
open scoped Topology
noncomputable section

def axial (n:ℕ):Small n:=Matrix.diagonal (fun k:Fin (n+1)=>(magneticWeight n k:ℂ))

theorem axial_generator (n:ℕ):J n .z=axial n:=by
  have hm (i j:Fin 2):HasDerivAt (fun t:ℝ=>(Flux.turn t).val i j)
      ((Complex.I • half .z) i j) 0:=by
    have he (t:ℝ):(Flux.turn t).val i j=Flux.oscillator (Flux.weight i) t*(1:Two) i j:=by
      have h:=Flux.turn_row t 1 i j
      rw [mul_one] at h;exact h
    simp_rw [he]
    have h:=(Flux.oscillator_tangent (Flux.weight i)).mul_const ((1:Two) i j)
    convert h using 1
    fin_cases i <;> fin_cases j <;> simp [half,Flux.weight] <;> ring
  have h0:(Flux.turn 0).val=(1:Two):=by rw [Flux.turn_zero];rfl
  ext i j
  have h:=spin_tangent (n:=n) h0 hm i j
  have ht:HasDerivAt (fun t:ℝ=>D n (Flux.turn t) i j)
      ((Complex.I • axial n) i j) 0:=by
    simp_rw [turn_matrix]
    by_cases he:i=j
    · subst j
      simpa [axial,mul_comm] using Flux.oscillator_tangent (magneticWeight n i)
    · simpa [axial,Matrix.diagonal_apply_ne _ he] using (hasDerivAt_const (0:ℝ) (0:ℂ))
  have H:=h.unique ht
  rw [small_smul] at H
  change Complex.I*J n .z i j=Complex.I*axial n i j at H
  exact mul_left_cancel₀ Complex.I_ne_zero H

def transverse (n:ℕ):Small n:=J n .x*J n .x+J n .y*J n .y
def defectFlux (n:ℕ) (k:Fin (n+1)):ℝ:=((n:ℝ)/2)*((n:ℝ)/2+1)-(magneticWeight n k)^2

theorem transverse_spectrum (n:ℕ):
    transverse n=Matrix.diagonal (fun k:Fin (n+1)=>(defectFlux n k:ℂ)):=by
  have hh:=casimir_from_rotations n
  change transverse n+J n .z*J n .z=_ at hh
  rw [axial_generator,axial,Matrix.diagonal_mul_diagonal] at hh
  have h:=eq_sub_of_add_eq hh
  rw [h];ext i j
  by_cases he:i=j
  · subst j;simp [defectFlux];ring
  · simp [he]

theorem master_eigenvalue (n:ℕ) (k:Fin (n+1)):
    defectFlux n k=(n:ℝ)/2+k.val*((n:ℝ)-k.val):=by unfold defectFlux magneticWeight;ring

theorem minimum_flux (n:ℕ):defectFlux n 0=(n:ℝ)/2 ∧
    ∀k:Fin (n+1),(n:ℝ)/2≤defectFlux n k:=by
  constructor
  · simp [master_eigenvalue]
  · intro k
    have hk:(k.val:ℝ)≤n:=by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    rw [master_eigenvalue];exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk))

theorem relative_transverse {n:ℕ} (hn:0<n):
    defectFlux n 0/(((n:ℝ)/2)*((n:ℝ)/2+1))=2/((n:ℝ)+2):=by
  rw [(minimum_flux n).1]
  have h:0<(n:ℝ):=by exact_mod_cast hn
  field_simp [show (n:ℝ)≠0 by positivity,show (n:ℝ)+2≠0 by positivity,show (n:ℝ)/2+1≠0 by positivity]

theorem relative_suppression:
    Tendsto (fun n:ℕ=>defectFlux n 0/(((n:ℝ)/2)*((n:ℝ)/2+1))) atTop (𝓝 0):=by
  have ht:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (ht.const_div_atTop 2).congr' (eventually_atTop.mpr ⟨1,fun n hn=>(relative_transverse (by omega : 0<n)).symm⟩)

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.transverse_spectrum
#print axioms LQG.Phenomenology.CubicalReduction.relative_suppression
