import LQG.Canonical.IteratedHolonomyFlux
import LQG.Canonical.SixValentChild
/-! Exact Euclidean outgoing intensity at the first child over its
thirteen transverse unordered pairs (orientation-reversed terms
cohere in each pair). The tested quantity is the sum over distinct
second-loop channels at this fixed child. It is not a claim that
histories through different first graphs never interfere. -/
namespace LQG.Canonical.Iterate
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.WedgeFlux (normSquared)
def vi:Fin 13→Fin 6:=![0,0,0,0,1,1,1,2,2,2,3,3,4]
def vj:Fin 13→Fin 6:=![1,2,3,5,2,3,4,3,4,5,4,5,5]
theorem allowed (r:Fin 13):vi r≠vj r ∧ 0<SixChild.gram (vi r) (vj r):=by
  rw [SixChild.mask];fin_cases r <;>decide
theorem thirteen (f:Fin 6→Fin 6→ℂ) (sym:∀i j,f i j=f j i):
    2*(∑r:Fin 13,f (vi r) (vj r))+2*(f 0 4+f 1 5)=∑i:Fin 6,∑j∈univ.erase i,f i j:=by
  have row(i:Fin 6):(∑j∈univ.erase i,f i j)=(∑j:Fin 6,f i j)-f i i:=
    eq_sub_of_add_eq (sum_erase_add univ (f i) (mem_univ i))
  simp only [row];simp [vi,vj,Fin.sum_univ_succ]
  rw [sym 1 0,sym 2 0,sym 2 1,sym 3 0,sym 3 1,sym 3 2,sym 4 0,sym 4 1,sym 4 2,sym 4 3,
    sym 5 0,sym 5 1,sym 5 2,sym 5 3,sym 5 4];ring
theorem proj13 (v:Index 6→ℂ) (hw:gauss leg v):
    (∑r:Fin 13,proj (vi r) (vj r)*ᵥv)=(6:ℂ) •v-SixChild.maskedProj*ᵥv:=by
  funext p
  have sy(i j:Fin 6):(proj i j*ᵥv) p=(proj j i*ᵥv) p:=by
    by_cases h:i=j
    · subst j;rfl
    · rw [proj_symm i j h]
  have h:=thirteen (fun i j=>(proj i j*ᵥv) p) sy
  have P:(∑i:Fin 6,∑j∈univ.erase i,proj i j*ᵥv)=(12:ℂ) •v:=by convert all_projectors v hw using 2 <;>norm_num
  have v0:=congrFun P p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at v0
  simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,SixChild.maskedProj,add_mulVec,Pi.add_apply]
  linear_combination h/2+v0/2
theorem norm_affine {N:ℕ} (i j:Fin N) (h:i≠j) (v:Index N→ℂ):
    normSquared (colors N) i j*ᵥv=(1/4:ℂ) •v+(1/2:ℂ) •(proj i j*ᵥv):=by
  have m:dip i j*ᵥpart (-1) i j v=((-3/4:ℝ):ℂ) •part (-1) i j v:=by
    convert branches i j h v (-1) (by norm_num) using 1 <;>norm_num
  have s:dip i j*ᵥpart 1 i j v=((1/4:ℝ):ℂ) •part 1 i j v:=by
    convert branches i j h v 1 (by norm_num) using 1 <;>norm_num
  have M:=hand_on i j h _ _ m;have T:=hand_on i j h _ _ s
  norm_num at M T
  conv_lhs=>right;rw [←split i j v]
  rw [mulVec_add,M,T,singlet _ _ h]
  funext p;simp [part];ring
def rate (κ:ℝ) (x y:Index 6→ℂ):ℂ:=
  (4*(κ:ℂ)^2)*(∑r:Fin 13,gram (grow (vi r) (vj r) x) (grow (vi r) (vj r) y))
theorem outgoing (κ:ℝ) (x y:Index 6→ℂ) (hy:gauss leg y):
    rate κ x y=(κ:ℂ)^2*(25*(star x ⬝ᵥy)-2*(star x ⬝ᵥ(SixChild.maskedProj*ᵥy))):=by
  unfold rate;simp_rw [exact_gram _ _ (allowed _).1,norm_affine _ _ (allowed _).1]
  rw [←dotProduct_sum];simp only [sum_add_distrib,←Finset.smul_sum,proj13 _ hy,Finset.sum_const,card_univ,
    Fintype.card_fin,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  simp only [nsmul_eq_mul];norm_num;ring
theorem band_rate (κ:ℝ) (x y:Index 6→ℂ) (hy:gauss leg y) (m:ℂ) (e:SixChild.maskedProj*ᵥy=m •y):
    rate κ x y=(κ:ℂ)^2*(25-2*m)*(star x ⬝ᵥy):=by rw [outgoing _ _ _ hy,e,dotProduct_smul,smul_eq_mul];ring
#print axioms proj13
#print axioms norm_affine
#print axioms band_rate
end
end LQG.Canonical.Iterate
