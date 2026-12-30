import LQG.SpinFoam.BoundaryCoherentBasis
import LQG.Kinematics.AxisGroup

/-! # Exact one-vertex Gauss test on the cosmological magnetic product
Bruno–Montani–Panno, arXiv:2609.20703v1, Eqs. (55),(56),(67)–(68).
A loop based at one vertex transforms by conjugation, *not* by its magnetic
weight at the two endpoints alone. Here the three unaveraged magnetic
functions are evaluated on the actual group. Spectator holonomies are
identities; their choice of spin and quantization frame is unrestricted.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinAxis
open LQG.SpinFoam.Edge (highest)
open Real Matrix Complex
noncomputable section

def yAxis:Direction:=⟨1,0,0,by norm_num⟩
def gauge (t:ℝ):SU2:=curve yAxis t
def longitudinal:SU2:=⟨pairMat Complex.I 0,pair_mem _ _ (by norm_num)⟩
def orbit (t:ℝ):SU2:=gauge t*longitudinal*(gauge t)⁻¹

theorem real_gauge (t:ℝ):(gauge t).val=
    !![(Real.cos (t/2):ℂ),(Real.sin (t/2):ℂ);-(Real.sin (t/2):ℂ),(Real.cos (t/2):ℂ)]:=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [gauge,curve,yAxis,spinA,spinB,pairMat,-Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div]

theorem orbit_entry (t:ℝ):(orbit t).val 0 0=Complex.I*(Real.cos t:ℂ):=by
  change ((gauge t).val*longitudinal.val*(gauge t).valᴴ) 0 0=_
  rw [real_gauge]
  have h:Real.cos t=Real.cos (t/2)^2-Real.sin (t/2)^2:=by
    conv_lhs=>rw [show t=t/2+t/2 by ring, Real.cos_add]
    ring
  rw [h];simp [longitudinal,pairMat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,-Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div]
  ring

def aligned (n:ℕ) (frame u:SU2):ℂ:=D n (frame⁻¹*u*frame) 0 0
def cubic (nx ny nz:ℕ) (Fx Fy x y z:SU2):ℂ:=aligned nx Fx x*aligned ny Fy y*D nz z 0 0

theorem spectator_identity (nx ny nz:ℕ) (Fx Fy z:SU2):
    cubic nx ny nz Fx Fy 1 1 z=(z.val 0 0)^nz:=by
  simp [cubic,aligned,highest]

theorem gauge_orbit_exact (nx ny nz:ℕ) (Fx Fy:SU2) (t:ℝ):
    cubic nx ny nz Fx Fy 1 1 (orbit t)=(Complex.I*(Real.cos t:ℂ))^nz:=by
  rw [spectator_identity,orbit_entry]

theorem closed_conjugation_obstruction (nx ny:ℕ) {nz:ℕ} (hn:0<nz) (Fx Fy:SU2):
    cubic nx ny nz Fx Fy 1 1 (orbit (Real.pi/2))=0 ∧
    cubic nx ny nz Fx Fy 1 1 longitudinal≠0:=by
  constructor
  · rw [gauge_orbit_exact,Real.cos_pi_div_two];simp [Nat.ne_of_gt hn]
  · rw [spectator_identity];exact pow_ne_zero _ Complex.I_ne_zero

theorem orbit_translate (s t:ℝ):gauge s*orbit t*(gauge s)⁻¹=orbit (s+t):=by
  have h:gauge (s+t)=gauge s*gauge t:=curve_add yAxis s t
  simp only [orbit,h,_root_.mul_inv_rev];group

theorem gauss_generator (nx ny nz:ℕ) (Fx Fy:SU2) (t:ℝ):
    HasDerivAt (fun s:ℝ=>cubic nx ny nz Fx Fy 1 1 (gauge s*orbit t*(gauge s)⁻¹))
      ((nz:ℂ)*(Complex.I*(Real.cos t:ℂ))^(nz-1)*(Complex.I*(-(Real.sin t:ℂ)))) 0:=by
  simp_rw [orbit_translate,gauge_orbit_exact]
  have h:HasDerivAt (fun s:ℝ=>Real.cos (s+t)) (-Real.sin t) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).add_const t).cos
  have hpow:HasDerivAt (fun s:ℝ=>(Complex.I*(Real.cos (s+t):ℂ))^nz)
      ((nz:ℂ)*(Complex.I*(Real.cos (0+t):ℂ))^(nz-1)*(Complex.I*((-Real.sin t:ℝ):ℂ))) 0 := (h.ofReal_comp.const_mul Complex.I).pow nz
  simpa only [zero_add,Complex.ofReal_neg] using hpow

theorem gauss_not_strong (nx ny:ℕ) {nz:ℕ} (hn:0<nz) (Fx Fy:SU2):
    deriv (fun s:ℝ=>cubic nx ny nz Fx Fy 1 1 (gauge s*orbit (Real.pi/4)*(gauge s)⁻¹)) 0≠0:=by
  rw [(gauss_generator nx ny nz Fx Fy (Real.pi/4)).deriv,Real.cos_pi_div_four,Real.sin_pi_div_four]
  have hw:((Real.sqrt 2/2:ℝ):ℂ)≠0:=by exact_mod_cast (show 0<Real.sqrt 2/2 by positivity).ne'
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero hw)))
    (mul_ne_zero Complex.I_ne_zero (neg_ne_zero.mpr hw))

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.gauss_not_strong
