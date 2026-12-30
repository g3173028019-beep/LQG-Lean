import LQG.Geometry.FourFaceHaarSpan
/-! An explicit real spinor chart realizes u=1,v=x (in fact any two
values). Evaluations at n+1 distinct rational cross ratios detect every
set of boundary interpolation weights. The interpolation proof works
directly by multiplying by linear annihilators of the other nodes. -/
namespace LQG.Geometry.ShapeCrossRatioInterpolation
open Lean.Grind LQG.Geometry.SchwingerShapeReduction
variable {R:Type} [CommRing R]
def chart (u v:R) : Boundary R
 | .a,false=>1 | .a,true=>0 | .b,false=>0 | .b,true=>1
 | .c,false=>1 | .c,true=>1 | .d,false=> -v | .d,true=>u-v
theorem values (u v:R) : U (chart u v)=u ∧ V (chart u v)=v := by
 simp only [U,V,bracket,chart];grind

def mask (x:R) : List R→R
 | []=>1 | y::ys=>(x-y)*mask x ys
def mom (w:R→R) (xs:List R) (ys:List R) (k:Nat) :=
 (xs.map (fun x=>w x*x^k*mask x ys)).sum

theorem linear_factor (w:R→R) (xs ys:List R) (y:R) (k:Nat) :
 mom w xs (y::ys) k=mom w xs ys (k+1)-y*mom w xs ys k := by
 induction xs with
 | nil=>simp [mom];grind
 | cons p xs ih=>simp only [mom,List.map_cons,List.sum_cons,mask,Semiring.pow_succ] at ih ⊢;grind

theorem all_zero (w:R→R) (xs:List R) (n:Nat) (h:∀k,k≤n→mom w xs [] k=0)
    (ys:List R) (k:Nat) (hy:k+ys.length≤n) : mom w xs ys k=0 := by
 induction ys generalizing k with
 | nil=>exact h k (by simpa using hy)
 | cons y ys ih=>
   simp only [List.length_cons] at hy
   rw [linear_factor,ih (k+1) (by omega),ih k (by omega)];grind

theorem mask_root (x:R) (ys:List R) (hx:x∈ys) : mask x ys=0 := by
 induction ys with
 | nil=>simp at hx
 | cons p ps ih=>
   rcases List.mem_cons.mp hx with rfl|hh
   · simp [mask];grind
   · rw [mask,ih hh];grind

theorem zero_tail (w:R→R) (xs ys:List R) (k:Nat) (h:∀x∈xs,x∈ys) :
    mom w xs ys k=0 := by
 induction xs with
 | nil=>rfl
 | cons p xs ih=>
   have hp:=mask_root p ys (h p (by simp))
   have hi:=ih (fun x hx=>h x (by simp [hx]))
   simp only [mom,List.map_cons,List.sum_cons,hp] at hi ⊢;grind

theorem mask_nonzero (x:Rat) (xs:List Rat) (h:x∉xs) : mask x xs≠0 := by
 induction xs with
 | nil=>change (1:Rat)≠0;decide
 | cons p xs ih=>
   have h₁:x≠p:=by intro e;apply h;simp [e]
   have h₂:x∉xs:=by intro e;apply h;simp [e]
   have z:x-p≠0:=by grind
   have nz:=ih h₂
   rw [mask];intro he
   have ne:=Field.mul_inv_cancel z
   have nn:=Field.mul_inv_cancel nz
   have ee:=congrArg (fun y:Rat=>(x-p)⁻¹*y*(mask x xs)⁻¹) he
   have bad:(1:Rat)=0 := by
     calc (1:Rat)=(x-p)*(x-p)⁻¹*(mask x xs*(mask x xs)⁻¹) := by rw [ne,nn];grind
          _ = 0 := by grind
   exact (by decide : (1:Rat)≠0) bad

theorem independent_nodes (w:Rat→Rat) (xs:List Rat) (hne:xs.Nodup)
    (h:∀k,k<xs.length→mom w xs [] k=0) : ∀x∈xs,w x=0 := by
 induction xs with
 | nil=>simp
 | cons p ps ih=>
   obtain ⟨hp,ht⟩:=List.nodup_cons.mp hne
   have he:=all_zero w (p::ps) ps.length (fun k hk=>h k (by simp;omega)) ps 0 (by omega)
   have z:=zero_tail w ps ps 0 (fun _ h=>h)
   have nz:=mask_nonzero p ps hp
   have nc:=Field.mul_inv_cancel nz
   simp only [mom,List.map_cons,List.sum_cons,Semiring.pow_zero] at he z
   rw [z] at he
   have hz:w p=0 := by
     calc w p = w p*(mask p ps*(mask p ps)⁻¹) := by rw [nc];grind
          _ = 0 := by
            have e:=congrArg (fun x:Rat=>x*(mask p ps)⁻¹) he;grind
   have hsmall : ∀k,k<ps.length→mom w ps [] k=0 := by
     intro k hk;have e:=h k (by simp;omega);simp only [mom,List.map_cons,List.sum_cons,hz] at e ⊢;grind
   intro x hx;rcases List.mem_cons.mp hx with rfl|hmem;exact hz;exact ih ht hsmall x hmem
#print axioms independent_nodes
end LQG.Geometry.ShapeCrossRatioInterpolation
