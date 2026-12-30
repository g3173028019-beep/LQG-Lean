import LQG.Canonical.LorentzianRegulator

/-! A Wilson rectangle and a right-trivialized volume or double-bracket
insertion transform at their common base vertex. Their traces are therefore
gauge independent at finite regulator, before taking any small-loop limit. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix
noncomputable section

def adjM (g : SU2) (X : M2) := g.val*X*(g⁻¹).val

private theorem inv_left (g : SU2) : (g⁻¹).val*g.val=1 := by rw [←Submonoid.coe_mul,inv_mul_cancel]; rfl
private theorem inv_right (g : SU2) : g.val*(g⁻¹).val=1 := by rw [←Submonoid.coe_mul,mul_inv_cancel]; rfl
private theorem across (g : SU2) (M : M2) : (g⁻¹).val*(g.val*M)=M := by rw [←mul_assoc,inv_left,one_mul]

theorem adj_one (g : SU2) : adjM g 1=1 := by simp [adjM,inv_right]
theorem adj_mul (g : SU2) (M N : M2) : adjM g (M*N)=adjM g M*adjM g N := by simp [adjM,mul_assoc,across]
theorem adj_sub (g : SU2) (M N : M2) : adjM g (M-N)=adjM g M-adjM g N := by simp [adjM,mul_sub,sub_mul]
theorem adj_smul (g : SU2) (c : ℝ) (M : M2) : adjM g (c • M)=c • adjM g M := by
  simp [adjM,mul_smul_comm,smul_mul_assoc]

theorem tracePair_frame (g : SU2) (M N : M2) : tracePair (adjM g M) (adjM g N)=tracePair M N := by
  rw [tracePair,←adj_mul,adjM,Matrix.trace_mul_cycle,inv_left,one_mul]; rfl

theorem area_frame (U V : UField) (g : SU2) (p : Plane) (h : V p=g*U p*g⁻¹) :
    areaQuotient (mat V) p=adjM g (areaQuotient (mat U) p) := by
  simp only [areaQuotient,mat,h,Submonoid.coe_mul,adj_smul,adj_sub,adj_one]; rfl

/-- Four endpoint matrices cancel on the two paths, without sending any side
length to zero or restricting how the gauge varies in space. -/
theorem rectangle_frame (E D : EdgePair) (g : Plane→SU2)
    (h : ∀p, D.h p=g (0,p.2)*E.h p*(g p)⁻¹)
    (v : ∀p, D.v p=g (p.1,0)*E.v p*(g p)⁻¹) (p : Plane) :
    box D p=g (0,0)*box E p*(g (0,0))⁻¹ := by
  simp [box,comparison,eastNorth,northEast,h,v,mul_assoc]

theorem response_frame (E D : VaryEdge) (base : SU2) (terminal : ℝ→SU2)
    (hg : ∀p, D.edge p=base*E.edge p*(terminal p.1)⁻¹) (r : ℝ) :
    rightResponse D r=adjM base (rightResponse E r) := by
  have rate : my (mat D.edge) (r,0) =base.val*my (mat E.edge) (r,0)*((terminal r)⁻¹).val := by
    ext i j
    change deriv (fun t=>(D.edge (r,t)).val i j) 0=_
    simp_rw [hg]; simp only [Submonoid.coe_mul]
    simpa only [mat,zero_mul,mul_zero,zero_add,add_zero] using
      (jet_mul (jet_mul (jet_const base.val 0) (jet_y E.smooth (r,0)))
        (jet_const ((terminal r)⁻¹).val 0) i j).deriv
  rw [rightResponse,rate,hg]
  simp only [_root_.mul_inv_rev,inv_inv,Submonoid.coe_mul,adjM,rightResponse,mul_assoc,across]

#print axioms rectangle_frame
#print axioms response_frame
end
end LQG.Canonical.Plaquette
