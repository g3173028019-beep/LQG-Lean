import LQG.Kinematics.SurfaceChargeGenerator
/-! Explicit charge-one spinor matrix coefficient for *every* internal
direction, with no chosen diagonalizing gauge. The projector is encoded by
an ordinary trace and its quarter-period translate. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open SpinAxis
set_option backward.isDefEq.respectTransparency false
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def tr2 (M:Mat) : ℂ := (M 0 0+M 1 1)/2
def tau (g:SU2) : ℂ := tr2 g.val
def spinor (d:Direction) (g:SU2) : ℂ := tau g-Complex.I*tau (curve d Real.pi*g)

theorem curve_linear (d:Direction) (t:ℝ) :
    (curve d t).val = (↑(Real.cos (t/2)):ℂ) • (1:Mat) + (↑(Real.sin (t/2)):ℂ) • (curve d Real.pi).val := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [curve,pairMat,spinA,spinB,Matrix.one_apply,Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem tau_rotate (d:Direction) (s:ℝ) (g:SU2) :
    tau (curve d s*g)=Real.cos (s/2)*tau g+Real.sin (s/2)*tau (curve d Real.pi*g) := by
  change tr2 ((curve d s).val*g.val)=_+_*tr2 ((curve d Real.pi).val*g.val)
  rw [curve_linear,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
  simp [tr2,tau,Matrix.smul_apply]; ring

theorem spinor_one (d:Direction) : spinor d 1=1 := by
  simp [spinor,tau,tr2,curve,pairMat,spinA,spinB,Matrix.one_apply]; apply Complex.ext <;> simp

theorem spinor_cont (d:Direction) : Continuous (spinor d) := by
  have h:Continuous tau:=by
    have ev (i j:Fin 2) : Continuous fun g:SU2=>g.val i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact ((ev 0 0).add (ev 1 1)).div_const 2
  exact h.sub (continuous_const.mul (h.comp (continuous_const.mul continuous_id)))

theorem spinor_action (d:Direction) (t:ℝ) (g:SU2) :
    spinor d (curve d t*g)=Flux.oscillator (1/2) t * spinor d g := by
  have commute : curve d Real.pi*(curve d t*g)=curve d t*(curve d Real.pi*g) := by
    rw [←mul_assoc,←mul_assoc,←curve_add,←curve_add,add_comm]
  have square : curve d Real.pi*(curve d Real.pi*g)=centre*g := by
    rw [←mul_assoc,←curve_add,←two_mul,twoPi]
  have negative : tau (centre*g)= -tau g := by
    change tr2 (centre.val*g.val)=_; rw [centre_val,Matrix.neg_mul,Matrix.one_mul]; simp [tr2,tau]; ring
  rw [spinor,commute,tau_rotate d t g,tau_rotate d t (curve d Real.pi*g),square,negative]
  have exp : Flux.oscillator (1/2) t = ↑(Real.cos (t/2))+↑(Real.sin (t/2))*Complex.I := by
    unfold Flux.oscillator
    rw [show (↑(1/2:ℝ):ℂ)*↑t=↑(t/2:ℝ) by push_cast;ring,Complex.exp_mul_I]
    simp
  rw [exp,spinor]; ring_nf; simp [Complex.I_sq]

def test (d:Direction) (m:ℤ) : C(SU2,ℂ) :=
  match m with
  | .ofNat k => ⟨fun g=>spinor d g^k,(spinor_cont d).pow _⟩
  | .negSucc k => ⟨fun g=>(star (spinor d g))^(k+1),(spinor_cont d).star.pow _⟩
@[simp] theorem test_one (d:Direction) (m:ℤ) : test d m 1=1 := by
  cases m <;> simp [test,spinor_one]
theorem test_action (d:Direction) (m:ℤ) (t:ℝ) (g:SU2) :
    test d m (curve d t*g)=Flux.oscillator ((m:ℝ)/2) t * test d m g := by
  cases m with
  | ofNat k =>
    simp only [test,ContinuousMap.coe_mk,spinor_action,mul_pow]
    congr 1; unfold Flux.oscillator
    rw [←Complex.exp_natCast_mul]; congr 1; push_cast; change _ = ((k:ℂ)/2*↑t)*Complex.I; ring
  | negSucc k =>
    simp only [test,ContinuousMap.coe_mk,spinor_action,star_mul',mul_pow]
    have hc : star (Flux.oscillator (1/2) t)=Complex.exp (-((t:ℂ)/2*Complex.I)) := by
      have hc2 : starRingEnd ℂ (2:ℂ)=2 := by simp only [map_ofNat]
      unfold Flux.oscillator; rw [Complex.star_def,←Complex.exp_conj]; congr 1; simp [hc2];ring
    rw [hc,←Complex.exp_natCast_mul]; unfold Flux.oscillator; congr 2;push_cast;simp [Int.cast_negSucc];ring
#print axioms spinor_action
#print axioms test_action
end LQG.Kinematics.Graph.PL.Surface.Charge
