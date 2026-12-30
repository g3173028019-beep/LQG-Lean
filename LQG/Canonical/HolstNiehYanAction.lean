import LQG.Canonical.HolstKinetic
import LQG.Canonical.LorentzClosure

/-! Identify the γ-dependent portion of the actual four-form whose
velocity derivative was computed with the independently differentiated
Nieh–Yan current. The factor 1/2 is from the two identical internal
antisymmetric contractions when writing e∧R∧e. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

theorem bivpair_as_end (u v : V) (F : Bivector) :
    bivPair (twoLeg u v) F=eta u (endOf F v) := by
  change -((u 0 • toSpace v-v 0 • toSpace u) ⬝ᵥ F.1)+ (-(toSpace u ⨯₃ toSpace v)) ⬝ᵥ F.2 =
    eta u ((block F)*ᵥ v)
  simp [eta,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_four,block,toSpace,cross_apply]
  ring

theorem subtraction (α : ℝ) (u v : V) (M : End) (hs : isLorentz M) :
    coupled α u v (pack M)-coupled 0 u v (pack M)= -α*eta u (M v) := by
  have h:=bivpair_as_end u v (pack M)
  rw [pack_faithful_lorentz M hs] at h
  rw [←h]
  simp only [coupled_components,bivPair,zero_mul]; ring

theorem fourform_contraction (W : Conn) (e : EField) (x : V)
    (H : ∀ a b,isLorentz (curv W a b x)) :
    holst4 W e x 0 1 2 3=2*(
      eta (e 0 x) (curv W 2 3 x (e 1 x))-eta (e 0 x) (curv W 1 3 x (e 2 x))+
      eta (e 0 x) (curv W 1 2 x (e 3 x))+eta (e 2 x) (curv W 0 1 x (e 3 x))-
      eta (e 1 x) (curv W 0 2 x (e 3 x))+eta (e 1 x) (curv W 0 3 x (e 2 x))) := by
  have sk (a b c d : Idx) :
      eta (e a x) (curv W c d x (e b x))+eta (e b x) (curv W c d x (e a x))=0 := by
    rw [add_comm,eta_symm (e b x)]; exact H c d (e a x) (e b x)
  simp only [holst4,rWedge,eta_add_r,eta_sub_r]
  linarith only [sk 0 1 2 3,sk 0 2 1 3,sk 0 3 1 2,sk 2 3 0 1,sk 1 3 0 2,sk 1 2 0 3]

theorem action_correction (α : ℝ) (W : Conn) (e : EField) (x : V)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (hs : ∀ y,MetricConnectionAt W y) :
    actionValue α (fun i=>e i x) W x-actionValue 0 (fun i=>e i x) W x= -(α/2)*holst4 W e x 0 1 2 3 := by
  have h (a b c d : Idx):=subtraction α (e a x) (e b x) (curv W c d x) (lorentz_curvature W x hw hs c d)
  rw [fourform_contraction W e x (lorentz_curvature W x hw hs)]
  unfold actionValue fourDensity
  linarith only [h 0 1 2 3,h 0 2 1 3,h 0 3 1 2,h 2 3 0 1,h 1 3 0 2,h 1 2 0 3]

theorem off_shell_action_correction (α : ℝ) (W : Conn) (e : EField) (x : V)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (hs : ∀ y,MetricConnectionAt W y)
    (he : ∀ i,ContDiff ℝ 2 (e i)) :
    actionValue α (fun i=>e i x) W x-actionValue 0 (fun i=>e i x) W x=
    (α/2)*(dCurrent W e x 0 1 2 3-torsionSquare W e x 0 1 2 3) := by
  rw [action_correction α W e x hw hs,nieh_yan W e x (hs x) hw he]; ring

theorem vacuum_action_independent (α : ℝ) (W : Conn) (e : EField) (x : V)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (hs : ∀ y,MetricConnectionAt W y)
    (he : ∀ i,ContDiff ℝ 2 (e i)) (hn : ∀ y,IsUnit (rows (fun i=>e i y)).det)
    (hc : ∀ y,cartanEq (fun a b=>tor W e a b y) (fun a=>e a y)) :
    actionValue α (fun i=>e i x) W x=actionValue 0 (fun i=>e i x) W x := by
  have h:=action_correction α W e x hw hs
  rw [holst_zero_of_cartan W e x hw he hn hc] at h; linarith

#print axioms off_shell_action_correction
#print axioms vacuum_action_independent
end
end LQG.Canonical.Cartan4
