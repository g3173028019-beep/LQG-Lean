import LQG.SpinFoam.MelonComplexCycleResonance
import LQG.SpinFoam.MelonDoubledPhaseLift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Explicit unit-circle inverse of the seven-cycle map. Six target
cycle phases, with their unique product relation, admit exactly
eight edge-phase choices: take square roots on the three edges
incident at node zero, then solve three triangles for the other
edges. This is a statement on the abstract phase torus, not on
existence of SL2 critical coordinates realizing an assigned phase. -/
namespace LQG.SpinFoam.Melon
open Complex
noncomputable section

structure CycleTargets where
  t0 : ℂ
  t1 : ℂ
  t2 : ℂ
  t3 : ℂ
  q0 : ℂ
  q1 : ℂ
  q2 : ℂ

def targetRelation (t : CycleTargets) : Prop := t.t0*t.t1*t.t2*t.t3=t.q0*t.q1*t.q2

def targetUnit (t : CycleTargets) : Prop :=
  ‖t.t0‖=1 ∧ ‖t.t1‖=1 ∧ ‖t.t2‖=1 ∧ ‖t.t3‖=1 ∧
    ‖t.q0‖=1 ∧ ‖t.q1‖=1 ∧ ‖t.q2‖=1

def phaseTargets (z : PhaseLabels) : CycleTargets :=
  ⟨tri0 z,tri1 z,tri2 z,tri3 z,quad0 z,quad1 z,quad2 z⟩

lemma target_product_relation (z : PhaseLabels) : targetRelation (phaseTargets z) := by
  unfold targetRelation phaseTargets tri0 tri1 tri2 tri3 quad0 quad1 quad2
  dsimp only
  ring

def targetRoot0 (t : CycleTargets) : ℂ := t.t2*t.t3/t.q0
def targetRoot1 (t : CycleTargets) : ℂ := t.t1*t.t3/t.q1
def targetRoot2 (t : CycleTargets) : ℂ := t.t1*t.t2/t.q2

lemma norm_nonzero {z : ℂ} (h : ‖z‖=1) : z≠0 := by intro hz;rw [hz,norm_zero] at h;norm_num at h

lemma target_root_norm (t : CycleTargets) (h : targetUnit t) :
    ‖targetRoot0 t‖=1 ∧ ‖targetRoot1 t‖=1 ∧ ‖targetRoot2 t‖=1 := by
  obtain ⟨h0,h1,h2,h3,k0,k1,k2⟩:=h
  simp [targetRoot0,targetRoot1,targetRoot2,norm_div,norm_mul,h0,h1,h2,h3,k0,k1,k2]

def canonicalRoot (z : ℂ) : ℂ := exp (↑(arg z/2)*I)

lemma canonicalRoot_unit (z : ℂ) : ‖canonicalRoot z‖=1 := norm_exp_ofReal_mul_I _

lemma canonicalRoot_sq {z : ℂ} (h : ‖z‖=1) : canonicalRoot z^2=z := by
  have H := norm_mul_exp_arg_mul_I z
  rw [h,ofReal_one,one_mul] at H
  unfold canonicalRoot
  rw [pow_two,←exp_add]
  convert H using 1
  push_cast
  ring

def liftEdges (t : CycleTargets) (a b c : ℂ) : PhaseLabels :=
  ⟨a,b,c,t.t3/(a*b),t.t2/(a*c),t.t1/(b*c)⟩

lemma lift_unit (t : CycleTargets) (h : targetUnit t) (a b c : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    let z:=liftEdges t a b c
    ‖z.z01‖=1 ∧ ‖z.z02‖=1 ∧ ‖z.z03‖=1 ∧
      ‖z.z12‖=1 ∧ ‖z.z13‖=1 ∧ ‖z.z23‖=1 := by
  obtain ⟨t0,t1,t2,t3,q0,q1,q2⟩:=h
  simp [liftEdges,norm_div,norm_mul,ha,hb,hc,t1,t2,t3]

theorem roots_realize_targets (t : CycleTargets) (ht : targetUnit t) (hr : targetRelation t)
    (a b c : ℂ) (ha : a^2=targetRoot0 t) (hb : b^2=targetRoot1 t) (hc : c^2=targetRoot2 t) :
    phaseTargets (liftEdges t a b c)=t := by
  obtain ⟨h0,h1,h2,h3,k0,k1,k2⟩:=ht
  have ne (z:ℂ) (h:‖z‖=1):z≠0:=norm_nonzero h
  have an : a≠0 := by intro h;rw [h,zero_pow (by decide)] at ha
                        exact (div_ne_zero (mul_ne_zero (ne _ h2) (ne _ h3)) (ne _ k0)) ha.symm
  have bn : b≠0 := by intro h;rw [h,zero_pow (by decide)] at hb
                        exact (div_ne_zero (mul_ne_zero (ne _ h1) (ne _ h3)) (ne _ k1)) hb.symm
  have cn : c≠0 := by intro h;rw [h,zero_pow (by decide)] at hc
                        exact (div_ne_zero (mul_ne_zero (ne _ h1) (ne _ h2)) (ne _ k2)) hc.symm
  have e0 : a^2*t.q0=t.t2*t.t3 := (eq_div_iff (ne _ k0)).mp ha
  have e1 : b^2*t.q1=t.t1*t.t3 := (eq_div_iff (ne _ k1)).mp hb
  have e2 : c^2*t.q2=t.t1*t.t2 := (eq_div_iff (ne _ k2)).mp hc
  have prod : (a^2*b^2*c^2)*t.t0=t.t1*t.t2*t.t3 := by
    have H : (a^2*b^2*c^2)*(t.q0*t.q1*t.q2)=(t.t1*t.t2*t.t3)^2 := by
      calc _ = (a^2*t.q0)*(b^2*t.q1)*(c^2*t.q2) := by ring
           _ = (t.t2*t.t3)*(t.t1*t.t3)*(t.t1*t.t2) := by rw [e0,e1,e2]
           _ = _ := by ring
    change t.t0*t.t1*t.t2*t.t3=t.q0*t.q1*t.q2 at hr
    rw [←hr] at H
    apply (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (ne _ h1) (ne _ h2)) (ne _ h3)))
    calc _ = (a^2*b^2*c^2)*(t.t0*t.t1*t.t2*t.t3) := by ring
         _ = _ := by rw [H];ring
  cases t
  unfold phaseTargets liftEdges tri0 tri1 tri2 tri3 quad0 quad1 quad2
  dsimp only at *
  congr 1
  · field_simp [an,bn,cn]
    linear_combination -prod
  · field_simp [an,bn,cn]
  · field_simp [an,bn,cn]
  · field_simp [an,bn,cn]
  · field_simp [an,bn,cn];linear_combination -e0
  · field_simp [an,bn,cn];linear_combination -e1
  · field_simp [an,bn,cn];linear_combination -e2

def signedRoot (z : ℂ) (b : Bool) := signValue b * canonicalRoot z

lemma signedRoot_sq (z : ℂ) (h : ‖z‖=1) (b : Bool) : signedRoot z b ^ 2=z := by
  rw [signedRoot,mul_pow,canonicalRoot_sq h]
  cases b <;> norm_num [signValue]

def phaseLift (t : CycleTargets) (b : BulkParity.CentralNodes) : PhaseLabels :=
  liftEdges t (signedRoot (targetRoot0 t) b.t1)
    (signedRoot (targetRoot1 t) b.t2) (signedRoot (targetRoot2 t) b.t3)

theorem target_has_eight_lifts (t : CycleTargets) (h : targetUnit t) (r : targetRelation t)
    (b : BulkParity.CentralNodes) : phaseTargets (phaseLift t b)=t := by
  obtain ⟨h0,h1,h2⟩ := target_root_norm t h
  exact roots_realize_targets t h r _ _ _ (signedRoot_sq _ h0 _) (signedRoot_sq _ h1 _) (signedRoot_sq _ h2 _)

lemma root_sign_unique (z r : ℂ) (hz : ‖z‖=1) (hr : r^2=z) :
    ∃ b : Bool,r=signedRoot z b := by
  have n : canonicalRoot z≠0 := norm_nonzero (canonicalRoot_unit z)
  have S := canonicalRoot_sq hz
  have E : (r/canonicalRoot z)^2=1 := by rw [div_pow,hr,S,div_self (norm_nonzero hz)]
  obtain hp|hm := square_one_sign _ E
  · exact ⟨false,by rw [signedRoot,signValue,if_false,one_mul];exact (div_eq_one_iff_eq n).mp hp⟩
  · refine ⟨true,?_⟩
    have P := (div_eq_iff n).mp hm
    simpa only [signedRoot,signValue,if_true] using P

theorem every_unit_lift (z : PhaseLabels) (t : CycleTargets) (h : targetUnit t)
    (H : phaseTargets z=t) : ∃ b : BulkParity.CentralNodes,z=phaseLift t b := by
  have h0 : tri0 z=t.t0 := congrArg CycleTargets.t0 H
  have h1 : tri1 z=t.t1 := congrArg CycleTargets.t1 H
  have h2 : tri2 z=t.t2 := congrArg CycleTargets.t2 H
  have h3 : tri3 z=t.t3 := congrArg CycleTargets.t3 H
  have q0 : quad0 z=t.q0 := congrArg CycleTargets.q0 H
  have q1 : quad1 z=t.q1 := congrArg CycleTargets.q1 H
  have q2 : quad2 z=t.q2 := congrArg CycleTargets.q2 H
  obtain ⟨n0,n1,n2⟩ := target_root_norm t h
  obtain ⟨h0n,h1n,h2n,h3n,q0n,q1n,q2n⟩ := h
  have E0 : z.z01^2=targetRoot0 t := by
    apply (eq_div_iff (norm_nonzero q0n)).mpr
    simpa [q0,h2,h3] using edge_square_01 z
  have E1 : z.z02^2=targetRoot1 t := by
    apply (eq_div_iff (norm_nonzero q1n)).mpr
    simpa [q1,h1,h3] using edge_square_02 z
  have E2 : z.z03^2=targetRoot2 t := by
    apply (eq_div_iff (norm_nonzero q2n)).mpr
    simpa [q2,h1,h2] using edge_square_03 z
  obtain ⟨a,ea⟩:=root_sign_unique _ _ n0 E0
  obtain ⟨b,eb⟩:=root_sign_unique _ _ n1 E1
  obtain ⟨c,ec⟩:=root_sign_unique _ _ n2 E2
  have nz0 : z.z01≠0 := fun h=>by rw [h,zero_pow (by decide)] at E0;exact norm_nonzero n0 E0.symm
  have nz1 : z.z02≠0 := fun h=>by rw [h,zero_pow (by decide)] at E1;exact norm_nonzero n1 E1.symm
  have nz2 : z.z03≠0 := fun h=>by rw [h,zero_pow (by decide)] at E2;exact norm_nonzero n2 E2.symm
  refine ⟨⟨a,b,c⟩,?_⟩
  unfold phaseLift liftEdges
  simp only
  rw [←ea,←eb,←ec]
  have H12 : z.z12=t.t3/(z.z01*z.z02) := (eq_div_iff (mul_ne_zero nz0 nz1)).mpr (by unfold tri3 at h3;linear_combination h3)
  have H13 : z.z13=t.t2/(z.z01*z.z03) := (eq_div_iff (mul_ne_zero nz0 nz2)).mpr (by unfold tri2 at h2;linear_combination h2)
  have H23 : z.z23=t.t1/(z.z02*z.z03) := (eq_div_iff (mul_ne_zero nz1 nz2)).mpr (by unfold tri1 at h1;linear_combination h1)
  cases z
  congr 1

#print axioms roots_realize_targets
#print axioms target_has_eight_lifts
#print axioms every_unit_lift
end
end LQG.SpinFoam.Melon
