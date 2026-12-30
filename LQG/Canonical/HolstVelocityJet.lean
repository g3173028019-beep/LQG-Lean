import LQG.Canonical.LorentzBivector4

/-! Vary a connection with its value fixed at the spacetime point while
prescribing its temporal velocity. Then compute the *actual* curvature of
the perturbed connection, so the Legendre derivative will not be an
independent formal variation of an unconstrained curvature array. -/
namespace LQG.Canonical.Cartan4
noncomputable section

def velocityMap (M : End) : V→L[ℝ]End :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Idx=>ℝ) 0).smulRight M

def varyW (W : Conn) (x : V) (Z : Idx→Bivector) (s : ℝ) : Conn := fun a y=>
  W a y+velocityMap (s • endOf (Z a)) (y-x)

theorem varyW_here (W : Conn) (x : V) (Z : Idx→Bivector) (s : ℝ) (a : Idx) :
    varyW W x Z s a x=W a x := by simp [varyW]

theorem pd_varyW (W : Conn) (x : V) (Z : Idx→Bivector) (s : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (a b : Idx) :
    pD a (varyW W x Z s b) x=pD a (W b) x+(if a=0 then s • endOf (Z b) else 0) := by
  let L:=velocityMap (s • endOf (Z b))
  have d : HasFDerivAt (fun y=>L (y-x)) L x := by
    simpa [Function.comp_def] using (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h := ((hw b).hasFDerivAt.fun_add d).fderiv
  change (fderiv ℝ (fun y=>W b y+L (y-x)) x) (dir a)=_
  rw [h]
  change pD a (W b) x+L (dir a)=_
  congr 1
  by_cases z:a=0
  · subst a; simp [L,velocityMap,dir]
  · simp [L,velocityMap,dir,Pi.single_apply,z,Ne.symm z]

theorem curv_spatial_unchanged (W : Conn) (x : V) (Z : Idx→Bivector) (s : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (a b : Idx) (ha : a≠0) (hb : b≠0) :
    curv (varyW W x Z s) a b x=curv W a b x := by
  simp only [curv,pd_varyW W x Z s hw,varyW_here,if_neg ha,if_neg hb,add_zero]

theorem curv_temporal_shift (W : Conn) (x : V) (Z : Idx→Bivector) (s : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) (a : Idx) (ha : a≠0) :
    curv (varyW W x Z s) 0 a x=curv W 0 a x+s • endOf (Z a) := by
  simp only [curv,pd_varyW W x Z s hw,varyW_here,ite_true,if_neg ha,add_zero]; simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

#print axioms curv_temporal_shift
end
end LQG.Canonical.Cartan4
