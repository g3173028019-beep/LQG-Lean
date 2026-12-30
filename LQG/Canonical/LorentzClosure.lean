import LQG.Canonical.LorentzBivector4

/-! Metric compatibility is stable under actual differentiation of a
Lorentz connection and under its commutator. The pack of three boosts and
three rotations is not a lossy projection on this physical subspace. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def isLorentz (L : End) := ∀u v,eta (L u) v+eta u (L v)=0

private theorem smul_eta_l (r : ℝ) (u v : V) : eta (r • u) v=r*eta u v := by simp [eta]; ring
private theorem smul_eta_r (r : ℝ) (u v : V) : eta u (r • v)=r*eta u v := by simp [eta]; ring

def defect (u v : V) : End→L[ℝ]ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun L=>eta (L u) v+eta u (L v)
    map_add' := by
      intro A B; change eta (A u+B u) v+eta u (A v+B v)=_
      simp only [eta_add_l,eta_add_r]; ring
    map_smul' := by
      intro r A; change eta (r • A u) v+eta u (r • A v)=r*(eta (A u) v+eta u (A v))
      rw [smul_eta_l,smul_eta_r]; ring
    } : End→ₗ[ℝ]ℝ)

theorem pd_lorentz (M : V→End) (x : V) (a : Idx)
    (h : DifferentiableAt ℝ M x) (hs : ∀ y,isLorentz (M y)) : isLorentz (pD a M x) := by
  intro u v
  let L:=defect u v
  have eq : L ∘ M=fun _=>0 := funext (fun y=>hs y u v)
  have chain : pD a (L ∘ M) x=L (pD a M x) := by
    unfold pD; rw [fderiv_comp x L.differentiableAt h,L.fderiv]; rfl
  change L (pD a M x)=0
  rw [←chain,eq]; simp [pD]

theorem lorentz_comm (A B : End) (ha : isLorentz A) (hb : isLorentz B) :
    isLorentz (A.comp B-B.comp A) := by
  intro u v
  change eta (A (B u)-B (A u)) v+eta u (A (B v)-B (A v))=0
  rw [eta_sub_l,eta_sub_r]
  linarith only [ha (B u) v,hb u (A v),hb (A u) v,ha u (B v)]

theorem lorentz_curvature (W : Conn) (x : V) (hw : ∀ b,DifferentiableAt ℝ (W b) x)
    (hs : ∀ y,MetricConnectionAt W y) (a b : Idx) : isLorentz (curv W a b x) := by
  intro u v
  have c:=lorentz_comm (W a x) (W b x) (hs x a) (hs x b) u v
  have d:=pd_lorentz (W b) x a (hw b) (fun y=>hs y b) u v
  have f:=pd_lorentz (W a) x b (hw a) (fun y=>hs y a) u v
  change defect u v (curv W a b x)=0
  change defect u v ((W a x).comp (W b x)-(W b x).comp (W a x))=0 at c
  change defect u v (pD a (W b) x)=0 at d
  change defect u v (pD b (W a) x)=0 at f
  simp only [curv,map_add,map_sub,d,f] at c ⊢; linarith

private theorem basis_decomp (u : V) : ∑ i,u i • dir i=u := by
  funext j; simp [dir,Finset.sum_apply,Pi.single_apply]

theorem pack_faithful_lorentz (L : End) (hs : isLorentz L) : endOf (pack L)=L := by
  have h00:=hs (dir 0) (dir 0)
  have h01:=hs (dir 0) (dir 1)
  have h02:=hs (dir 0) (dir 2)
  have h03:=hs (dir 0) (dir 3)
  have h11:=hs (dir 1) (dir 1)
  have h12:=hs (dir 1) (dir 2)
  have h13:=hs (dir 1) (dir 3)
  have h22:=hs (dir 2) (dir 2)
  have h23:=hs (dir 2) (dir 3)
  have h33:=hs (dir 3) (dir 3)
  norm_num [eta,dir,Pi.single_apply] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  have col (i : Idx) : endOf (pack L) (dir i)=L (dir i) := by
    funext j; rw [basis_value]; fin_cases i <;> fin_cases j <;> norm_num [pack,toSpace,block,dir] <;> linarith
  apply ContinuousLinearMap.ext
  intro u; calc
    endOf (pack L) u=endOf (pack L) (∑ i,u i • dir i) := by rw [basis_decomp]
    _=L (∑ i,u i • dir i) := by simp only [map_sum,map_smul,col]
    _=L u := by rw [basis_decomp]

#print axioms lorentz_curvature
#print axioms pack_faithful_lorentz
end
end LQG.Canonical.Cartan4
