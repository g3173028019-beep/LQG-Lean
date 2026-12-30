import LQG.Canonical.HalfArrayClosure
import LQG.Canonical.HalfArrayCurvature
import LQG.Canonical.SpecialLoopTetrahedron
/-! The new graph actually has six incident flags. For a loop routed
between half-spin germs 0 and 1 denote its outgoing/ingoing, all-outgoing
converted flags by 4 and 5. Precisely two unordered pairs fail the
transversality mask. The child Gauss block resolves into sectors indexed
by the number of singlets in those two disjoint pairs. -/
namespace LQG.Canonical.SixChild
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.FluxTetrahedron
open LQG.Canonical.HalfArray
open LQG.Canonical.WedgeDynamics (antisym symmVal)
open LQG.Canonical.VarTetra (edge)
def germ:Fin 6→Fin 4:=![0,1,2,3,0,1]
def tangents (i:Fin 6):V:=edge (germ i)
def gram (i j:Fin 6):ℝ:=(tangents i ⬝ᵥ tangents i)*(tangents j ⬝ᵥtangents j)-(tangents i ⬝ᵥtangents j)^2
theorem mask (i j:Fin 6):0<gram i j↔germ i≠germ j:=by
  by_cases h:germ i=germ j <;> simp [gram,tangents,LQG.Canonical.VarTetra.inner,h] <;>norm_num
abbrev ChildMat:=Mat (Index 6)
def all (f:Fin 6→Fin 6→ChildMat):ChildMat:=∑i:Fin 6,∑j∈univ.erase i,f i j
def H (c:ℝ):ChildMat:=all (fun i j=>if 0<gram i j then hWedge c i j else 0)
def maskedProj:ChildMat:=proj (0:Fin 6) 4+proj (1:Fin 6) 5
def level (c:ℝ) (m:ℂ):ℂ:=(12-2*m)*(antisym c:ℂ)+(14+2*m)*(symmVal c:ℂ)
theorem full_action (c:ℝ) (w:Index 6→ℂ) (hw:gauss leg w):
    all (hWedge c)*ᵥw=((12*antisym c+18*symmVal c:ℝ):ℂ) •w:=by
  have P:(∑i:Fin 6,∑j∈univ.erase i,proj i j*ᵥw)=(12:ℂ) •w:=by
    convert all_projectors w hw using 2 <;> norm_num
  rw [all,Matrix.sum_mulVec];simp only [Matrix.sum_mulVec]
  calc
    _=∑i:Fin 6,∑j∈univ.erase i,((symmVal c:ℂ) •w+((antisym c-symmVal c:ℝ):ℂ) •(proj i j*ᵥw)):=by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j hj
      rw [curvature_affine _ _ _ (mem_erase.mp hj).1.symm,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    _=_:=by
      simp only [sum_add_distrib,←Finset.smul_sum,P,Finset.sum_const,card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin]
      funext p;simp [nsmul_eq_mul];ring
theorem removed (f:Fin 6→Fin 6→ChildMat):
    all (fun i j=>if germ i=germ j then f i j else 0)=f 0 4+f 4 0+f 1 5+f 5 1:=by
  have r (i:Fin 6):∑j∈univ.erase i,(if germ i=germ j then f i j else 0)=
      (∑j,if germ i=germ j then f i j else 0)-f i i:=by
    simpa using eq_sub_of_add_eq (sum_erase_add univ (fun j=>if germ i=germ j then f i j else 0) (mem_univ i))
  simp only [all,r];simp [germ,Fin.sum_univ_succ];abel
theorem total_cut (c:ℝ):H c=all (hWedge c)-
    (hWedge c 0 4+hWedge c 4 0+hWedge c 1 5+hWedge c 5 1):=by
  rw [←removed];unfold H all;simp only [←sum_sub_distrib]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h:germ i=germ j
  · have u:¬0<gram i j:=fun t=>(mask i j).mp t h
    simp [u,h]
  · simp [(mask i j).mpr h,h]
theorem block (c:ℝ) (w:Index 6→ℂ) (hw:gauss leg w):
    H c*ᵥw=(((12*antisym c+14*symmVal c):ℝ):ℂ) •w-
      ((2*(antisym c-symmVal c):ℝ):ℂ) •(maskedProj*ᵥw):=by
  rw [total_cut,sub_mulVec,full_action c w hw]
  simp only [curvature_affine c (0:Fin 6) 4 (by decide),curvature_affine c (4:Fin 6) 0 (by decide),
    curvature_affine c (1:Fin 6) 5 (by decide),curvature_affine c (5:Fin 6) 1 (by decide),
    proj_symm (0:Fin 6) 4 (by decide),proj_symm (1:Fin 6) 5 (by decide),maskedProj,
    add_mulVec,smul_mulVec,one_mulVec]
  funext p;simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul];push_cast;ring
theorem on_pair_sector (c:ℝ) (w:Index 6→ℂ) (hw:gauss leg w) (m:ℂ)
    (h:maskedProj*ᵥw=m •w):H c*ᵥw=level c m •w:=by
  rw [block c w hw,h,smul_smul,←sub_smul];congr 1;push_cast [level];ring
#print axioms mask
#print axioms full_action
#print axioms block
#print axioms on_pair_sector
end
end LQG.Canonical.SixChild
