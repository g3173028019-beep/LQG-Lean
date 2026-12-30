import LQG.Canonical.NiehYan

/-! A regular nondegenerate flat tetrad does not make the independent
connection torsion-free. Two constant Lorentz boosts witness the difference
between the Holst density and the exact Nieh–Yan density. -/
namespace LQG.Canonical.Cartan4
noncomputable section
def boost (i : Idx) : End :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Idx=>ℝ) 0).smulRight (dir i)+
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Idx=>ℝ) i).smulRight (dir 0)

def twoBoosts : Conn := fun a _=>if a=0 then boost 1 else if a=2 then boost 3 else 0
def flatTetrad : EField := fun a _=>dir a

theorem flat_tetrad_det (x : V) : (Matrix.of fun a i=>flatTetrad a x i).det=1 := by
  have h : (Matrix.of fun a i=>flatTetrad a x i) = (1:Matrix Idx Idx ℝ) := by
    ext i j; by_cases H:i=j <;> simp [flatTetrad,dir,Pi.single_apply,Matrix.one_apply,H,Ne.symm]
  rw [h,Matrix.det_one]

private theorem b_apply (i j : Idx) (u : V) :
    boost i u j = u 0*dir i j+u i*dir 0 j := rfl

theorem boosts_metric (x : V) : MetricConnectionAt twoBoosts x := by
  intro a u v
  fin_cases a <;> norm_num [twoBoosts,eta,b_apply,dir,Pi.single_apply] <;> ring

theorem boosts_torsion (a b : Idx) (x : V) : tor twoBoosts flatTetrad a b x =
    twoBoosts a x (dir b)-twoBoosts b x (dir a) := by
  have z (i j : Idx) : pD i (flatTetrad j) x=0 := by change fderiv ℝ (fun _ : V=>dir j) x (dir i)=0; simp
  simp only [tor,nab,z,zero_add,flatTetrad]

theorem off_shell_holst (x : V) :
    dCurrent twoBoosts flatTetrad x 0 1 2 3=0 ∧
      torsionSquare twoBoosts flatTetrad x 0 1 2 3= -2 ∧ holst4 twoBoosts flatTetrad x 0 1 2 3= -2 := by
  have d : dCurrent twoBoosts flatTetrad x 0 1 2 3=0 := by
    simp [dCurrent,current,boosts_torsion,flatTetrad,twoBoosts]
  have s : torsionSquare twoBoosts flatTetrad x 0 1 2 3= -2 := by
    norm_num [torsionSquare,boosts_torsion,twoBoosts,eta,b_apply,dir,Pi.single_apply]
  have n:=nieh_yan twoBoosts flatTetrad x (boosts_metric x)
    (fun _=>differentiableAt_const _) (fun _=>contDiff_const) 0 1 2 3
  exact ⟨d,s,by linarith⟩

#print axioms off_shell_holst
end
end LQG.Canonical.Cartan4
