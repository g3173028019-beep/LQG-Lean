import LQG.Canonical.ChildMagneticBorn
import LQG.Canonical.FirstLayerAdjoint
/-! Full unaveraged parent and one-loop magnetic refinement of the
AALM symmetric pre-root constraint. The new diagonal is the actual
six-valent wedge-curvature matrix, not an unspecified child block.
Valence-dependent κ₂ and incidence counts are kept distinct. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Canonical.SpecialLoop (rweight rayleigh diagonalBlock)
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.ActualAL
def cutA (r:Rows):B:=bits (r.2 4,r.2 0) (pass r.2) ∘route r.1
def cutB (r:Rows):B:=bits (r.2 1,r.2 4) (pass r.2) ∘route r.1
def scatter (I:Rows→B) (f:Rows→ℂ):Matrix Rows B ℂ:=fun r s=>if I r=s then f r else 0
theorem scatter_action (I:Rows→B) (f:Rows→ℂ) (w:B→ℂ) (r:Rows):
    (scatter I f*ᵥw) r=f r*w (I r):=by
  simp [scatter,mulVec,dotProduct,ite_mul]
def creator (κ:ℝ):Matrix Rows B ℂ:=
  (((Real.sqrt 2*κ:ℝ):ℂ)/2) •(scatter cutA (fun r=>eps (r.2 1) (r.2 5))-
    scatter cutB (fun r=>eps (r.2 0) (r.2 5)))
theorem creator_action (κ:ℝ) (w:B→ℂ):creator κ*ᵥw=bornVec κ w:=by
  funext r;simp [creator,smul_mulVec,sub_mulVec,scatter_action,bornVec,lift,R,slice,active,cutA,cutB,perm];ring
def routedH (c:ℝ):Mat Rows:=fun r s=>if r.1=s.1 then SixChild.H c r.2 s.2 else 0
theorem routedH_action (c:ℝ) (v:Rows→ℂ):routedH c*ᵥv=next c v:=by
  funext r;rcases r with ⟨d,p⟩
  change (∑s:Rows,(if d=s.1 then SixChild.H c p s.2 else 0)*v s)=∑q:Index 6,SixChild.H c p q*v (d,q)
  rw [Fintype.sum_prod_type]
  calc
    _=∑f:Fin 6,if d=f then (∑q:Index 6,SixChild.H c p q*v (f,q)) else 0:=by
      apply sum_congr rfl;intro f _;by_cases h:d=f <;>simp only [h,if_true,if_false,zero_mul,Finset.sum_const_zero]
    _=_:=by simp
theorem wedge_hermitian {N:ℕ} (i j:Fin N) (h:i≠j) (c:ℝ):(hWedge c i j)ᴴ=hWedge c i j:=by
  have hx(a):(leg i a*leg j a)ᴴ=leg i a*leg j a:=by
    rw [conjTranspose_mul,legs_herm,legs_herm,legs_commute (colors N) j i h.symm]
  have hg:(dip i j)ᴴ=dip i j:=by simp only [dip,dot,conjTranspose_add,hx]
  rw [curvature_affine _ _ _ h];simp [proj,hg]
theorem child_hermitian (c:ℝ):(SixChild.H c)ᴴ=SixChild.H c:=by
  unfold SixChild.H SixChild.all;simp only [conjTranspose_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j hj
  split <;>simp [wedge_hermitian _ _ (mem_erase.mp hj).1.symm]
theorem routedH_hermitian (c:ℝ):(routedH c)ᴴ=routedH c:=by
  ext r s;change star (if s.1=r.1 then SixChild.H c s.2 r.2 else 0)=if r.1=s.1 then SixChild.H c r.2 s.2 else 0
  by_cases h:r.1=s.1
  · rw [if_pos h.symm,if_pos h];exact congrFun (congrFun (child_hermitian c) r.2) s.2
  · rw [if_neg (Ne.symm h),if_neg h,star_zero]
def l0 (β κ₄ c₄:ℝ):ℝ:=2*rayleigh β κ₄ c₄
def scale (β κ₆:ℝ):ℝ:=2*rweight β κ₆
def oldDiag (β κ₄ c₄:ℝ):Mat B:=(2:ℂ) •diagonalBlock β κ₄ c₄
def childDiag (β κ₆ c₆:ℝ):Mat Rows:=(scale β κ₆:ℂ) •routedH c₆
def constraint (β κ₁ κ₄ κ₆ c₄ c₆:ℝ):Mat (B⊕Rows):=
  fromBlocks (oldDiag β κ₄ c₄) (creator κ₁)ᴴ (creator κ₁) (childDiag β κ₆ c₆)
theorem symmetric (β κ₁ κ₄ κ₆ c₄ c₆:ℝ):
    (constraint β κ₁ κ₄ κ₆ c₄ c₆).IsHermitian:=by
  unfold Matrix.IsHermitian constraint;rw [fromBlocks_conjTranspose]
  simp [oldDiag,childDiag,routedH_hermitian,SpecialLoop.lorentz_hermitian]
theorem old_action (β κ₄ c₄:ℝ) (w:B→ℂ) (hw:gauss leg w):oldDiag β κ₄ c₄*ᵥw=(l0 β κ₄ c₄:ℂ) •w:=by
  rw [oldDiag,smul_mulVec,SpecialLoop.diagonal_actual _ _ _ _ hw,smul_smul];simp [l0]
def vacuum (w:B→ℂ):B⊕Rows→ℂ:=Sum.elim w 0
theorem first_column (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (w:B→ℂ) (hw:gauss leg w):
    constraint β κ₁ κ₄ κ₆ c₄ c₆*ᵥvacuum w=Sum.elim ((l0 β κ₄ c₄:ℂ) •w) (bornVec κ₁ w):=by
  rw [constraint,vacuum,fromBlocks_mulVec]
  simp [old_action _ _ _ _ hw,creator_action]
#print axioms creator_action
#print axioms child_hermitian
#print axioms symmetric
#print axioms first_column
end
end LQG.Canonical.ChildOpen
