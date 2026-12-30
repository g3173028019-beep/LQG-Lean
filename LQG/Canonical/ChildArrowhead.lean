import LQG.Canonical.ChildConstraintMatrix
import LQG.Canonical.ChildBandProbabilities
/-! The zero/one-loop constraint has an exact four-channel invariant
block for every physical parent intertwiner: one old state and its
three nonzero angularly resolved children. These are full matrix
actions, not an inference from the first two moments. The nonorthonormal
channel basis leaves rational squared couplings explicit. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def b2 (κ:ℝ) (k:Fin 3):ℂ:=(mass k*κ^2:ℝ)
def dval (β κ c:ℝ) (k:Fin 3):ℂ:=(scale β κ:ℂ)*SixChild.level c k.val
def child (κ:ℝ) (k:Fin 3) (w:B→ℂ):Rows→ℂ:=resolved k (bornVec κ w)
theorem adjacent {I J:Type} [Fintype I] [Fintype J] (M:Matrix I J ℂ) (x:J→ℂ) (y:I→ℂ):
    star x ⬝ᵥ(Mᴴ*ᵥy)=star (M*ᵥx) ⬝ᵥy:=by rw [star_mulVec,dotProduct_mulVec]
theorem return_channel (κ:ℝ) (k:Fin 3) (w:B→ℂ) (hw:gauss leg w):
    (creator κ)ᴴ*ᵥchild κ k w=b2 κ k •w:=by
  have hh(x:B→ℂ):star x ⬝ᵥ((creator κ)ᴴ*ᵥchild κ k w)=star x ⬝ᵥ(b2 κ k •w):=by
    rw [adjacent,creator_action,child,magnetic_weight _ _ _ _ hw,dotProduct_smul];rfl
  funext p;simpa only [Pi.star_single,star_one,single_one_dotProduct] using hh (Pi.single p 1)
theorem new_channel (β κ₁ κ₆ c:ℝ) (k:Fin 3) (w:B→ℂ) (hw:gauss leg w):
    childDiag β κ₆ c*ᵥchild κ₁ k w=dval β κ₆ c k •child κ₁ k w:=by
  rw [childDiag,smul_mulVec,routedH_action]
  funext r
  have h:=physical_bands c k (perm (route r.1) w) (perm_gauss _ _ hw)
  let v:=lift (perm (route r.1) w)
  have eq:(fun p=>child κ₁ k w (r.1,p))=(((Real.sqrt 2*κ₁:ℝ):ℂ) •bands k v):=by
    funext p;exact resolved_born _ _ _ _
  change (scale β κ₆:ℂ)*((SixChild.H c*ᵥ(fun p=>child κ₁ k w (r.1,p))) r.2)=_
  rw [eq,mulVec_smul];change (scale β κ₆:ℂ)*(((Real.sqrt 2*κ₁:ℝ):ℂ)*((SixChild.H c*ᵥbands k v) r.2))=_
  rw [show SixChild.H c*ᵥbands k v=SixChild.level c k.val •bands k v from h]
  simp only [Pi.smul_apply,smul_eq_mul,dval,child,resolved_born,v];ring
abbrev Amp:=ℂ×(Fin 3→ℂ)
def packet (κ:ℝ) (w:B→ℂ) (a:Amp):B⊕Rows→ℂ:=
  Sum.elim (a.1 •w) (∑k:Fin 3,a.2 k •child κ k w)
def arrow (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (a:Amp):Amp:=
  (a.1*(l0 β κ₄ c₄:ℂ)+∑k:Fin 3,a.2 k*b2 κ₁ k,
    fun k=>a.1+a.2 k*dval β κ₆ c₆ k)
theorem intertwine (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (w:B→ℂ) (hw:gauss leg w) (a:Amp):
    constraint β κ₁ κ₄ κ₆ c₄ c₆*ᵥpacket κ₁ w a=
      packet κ₁ w (arrow β κ₁ κ₄ κ₆ c₄ c₆ a):=by
  rw [constraint,packet,fromBlocks_mulVec]
  change Sum.elim
    (oldDiag β κ₄ c₄*ᵥ(a.1 •w)+(creator κ₁)ᴴ*ᵥ(∑k:Fin 3,a.2 k •child κ₁ k w))
    (creator κ₁*ᵥ(a.1 •w)+childDiag β κ₆ c₆*ᵥ(∑k:Fin 3,a.2 k •child κ₁ k w)) =
    Sum.elim ((a.1*(l0 β κ₄ c₄:ℂ)+∑k:Fin 3,a.2 k*b2 κ₁ k) •w)
    (∑k:Fin 3,(a.1+a.2 k*dval β κ₆ c₆ k) •child κ₁ k w)
  apply congrArg₂ (@Sum.elim B Rows ℂ)
  · simp only [mulVec_smul,old_action _ _ _ _ hw,Matrix.mulVec_sum,return_channel _ _ _ hw,
      smul_smul,add_smul,Finset.sum_smul]
  · simp only [mulVec_smul,creator_action,Matrix.mulVec_sum,new_channel _ _ _ _ _ _ hw,smul_smul,
      add_smul,Finset.sum_add_distrib]
    have z:bornVec κ₁ w=(∑k:Fin 3,child κ₁ k w):=by rw [Fin.sum_univ_three];exact (resolved_sum _).symm
    rw [←Finset.smul_sum,z]
theorem all_powers (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (w:B→ℂ) (hw:gauss leg w) (n:ℕ) (a:Amp):
    (constraint β κ₁ κ₄ κ₆ c₄ c₆)^n*ᵥpacket κ₁ w a=
      packet κ₁ w ((arrow β κ₁ κ₄ κ₆ c₄ c₆)^[n] a):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',←mulVec_mulVec,ih,intertwine _ _ _ _ _ _ _ hw,Function.iterate_succ_apply']
#print axioms return_channel
#print axioms new_channel
#print axioms intertwine
#print axioms all_powers
end
end LQG.Canonical.ChildOpen
