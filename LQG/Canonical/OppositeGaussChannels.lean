import LQG.Canonical.DisjointLoopOrder
/-! Opposite pairs of four Gauss-closed half-spins have the same
intermediate singlet/triplet label. Exact identity on all parent
intertwiners, including the coefficient of the coherent two-loop
graph after summing its three possible opposite-edge matchings. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.WedgeFlux (normSquared)
open LQG.Geometry.HalfSpinActual (B n)
def jn:Fin 3→Fin 4:=![1,2,3]
def kn:Fin 3→Fin 4:=![2,1,1]
def ln:Fin 3→Fin 4:=![3,3,2]
theorem opposed (m:Fin 3):Apart 0 (jn m) (kn m) (ln m):=by fin_cases m <;>constructor <;>decide
theorem row (i:Fin 4) (w:B→ℂ) (hw:gauss leg w):
    (∑j:Fin 4,(proj i j*ᵥw))-proj i i*ᵥw=(3/2:ℂ) •w:=by
  rw [←sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]
  convert row_projectors w hw i using 2 <;> norm_num
theorem complement (m:Fin 3) (w:B→ℂ) (hw:gauss leg w):
    proj 0 (jn m)*ᵥw=proj (kn m) (ln m)*ᵥw:=by
  funext p
  have z(i:Fin 4):((proj i 0*ᵥw) p+(proj i 1*ᵥw) p+(proj i 2*ᵥw) p+(proj i 3*ᵥw) p)-
    (proj i i*ᵥw) p=(3/2:ℂ)*w p:=by
    simpa only [Fin.sum_univ_four,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using congrFun (row i w hw) p
  have z0:=z 0;have z1:=z 1;have z2:=z 2;have z3:=z 3
  simp only [proj_symm (0:Fin 4) 1 (by decide),proj_symm (0:Fin 4) 2 (by decide),proj_symm (0:Fin 4) 3 (by decide),
    proj_symm (1:Fin 4) 2 (by decide),proj_symm (1:Fin 4) 3 (by decide),proj_symm (2:Fin 4) 3 (by decide)] at z1 z2 z3
  fin_cases m <;>dsimp [jn,kn,ln]
  · linear_combination (z0+z1-z2-z3)/2
  · linear_combination (z0+z2-z1-z3)/2
  · linear_combination (z0+z3-z1-z2)/2
theorem matching_sum (w:B→ℂ) (hw:gauss leg w):
    (∑m:Fin 3,proj 0 (jn m)*ᵥw)=(3/2:ℂ) •w:=by
  rw [Fin.sum_univ_three];have h:=row 0 w hw;rw [Fin.sum_univ_four] at h
  change proj 0 1*ᵥw+proj 0 2*ᵥw+proj 0 3*ᵥw=_
  linear_combination (norm:=abel) h
theorem product_on (m:Fin 3) (w:B→ℂ) (hw:gauss leg w):
    normSquared n 0 (jn m)*ᵥ(normSquared n (kn m) (ln m)*ᵥw)=
      (1/16:ℂ) •w+(1/2:ℂ) •(proj 0 (jn m)*ᵥw):=by
  have h:=opposed m
  rw [Iterate.norm_affine _ _ h.kl,←complement m w hw,mulVec_add,mulVec_smul,mulVec_smul,
    Iterate.norm_affine _ _ h.ij,Iterate.norm_affine _ _ h.ij,mulVec_mulVec,proj_twice _ _ h.ij]
  funext p;simp;ring
theorem three_matchings (w:B→ℂ) (hw:gauss leg w):
    (∑m:Fin 3,normSquared n 0 (jn m)*ᵥ(normSquared n (kn m) (ln m)*ᵥw))=(15/16:ℂ) •w:=by
  simp only [product_on _ _ hw,sum_add_distrib,←Finset.smul_sum,matching_sum _ hw,Finset.sum_const,card_univ,Fintype.card_fin]
  funext p;simp [nsmul_eq_mul];ring
#print axioms complement
#print axioms product_on
#print axioms three_matchings
end
end LQG.Canonical.SpecialLoop.Opposite
