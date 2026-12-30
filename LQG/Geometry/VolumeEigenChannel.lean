import LQG.Geometry.VolumeSpectralPolynomials
/-! Finite magnetic three-term eigenproblem over any field. A spectral
root is equivalent to a true endpoint-compatible eigenvector; every
channel and every eigenvector are determined by its first component. -/
namespace LQG.Geometry.VolumeEigenChannel
open Lean.Grind LQG.Geometry.VolumeSpectralPolynomials
set_option maxHeartbeats 1550000
variable {R:Type} [Field R]
def prodE (v:Nat→R) : Nat→R | 0=>1 | k+1=>prodE v k*v k
def bond (u v:Nat→R) : Nat→R | 0=>0 | k+1=>u k*v k
def large (u v f:Nat→R) : Nat→R
 | 0=>v 0*f 1 | k+1=>u k*f k+v (k+1)*f (k+2)
def eigen (m:Nat) (u v:Nat→R) (x:R) (f:Nat→R) :=
 f (m+1)=0 ∧ ∀k,k≤m→large u v f k=x*f k
def wave (u v:Nat→R) (x:R) (k:Nat) := poly (bond u v) x k/prodE v k
theorem cancelF (a b t:R) (h:t≠0) (e:t*a=t*b):a=b := by
 have z:=Field.mul_inv_cancel h
 calc _ = t⁻¹*(t*a) := by grind
      _ = t⁻¹*(t*b) := by rw [e]
      _ = _ := by grind

theorem nzprefix (v:Nat→R) (m:Nat) (h:∀k,k<m→v k≠0) : prodE v m≠0 := by
 induction m with
 | zero=>exact Ne.symm Field.zero_ne_one
 | succ m ih=>
   have a:=ih (fun k hk=>h k (by omega));have b:=h m (by omega)
   intro e;change prodE v m*v m=0 at e
   have t:=cancelF (v m) 0 (prodE v m) a (by rw [e];grind)
   exact b t

theorem propagated (u v f:Nat→R) (x:R) (m:Nat) (eq:∀k,k≤m→large u v f k=x*f k)
 (k:Nat) (hk:k≤m+1) : prodE v k*f k=poly (bond u v) x k*f 0 := by
 have prop (k:Nat): (k≤m+1→prodE v k*f k=poly (bond u v) x k*f 0) ∧
     (k+1≤m+1→prodE v (k+1)*f (k+1)=poly (bond u v) x (k+1)*f 0) := by
   induction k with
   | zero=>constructor
           · intro _;simp [prodE,poly]
           · intro _;have g:=eq 0 (by omega);simp [large] at g;simp [prodE,poly] <;> grind
   | succ k ih=>
     refine ⟨ih.2,?_⟩;intro h
     have s:=eq (k+1) (by omega)
     change u k*f k+v (k+1)*f (k+2)=x*f (k+1) at s
     have a:=ih.1 (by omega);have b:=ih.2 (by omega)
     calc prodE v (k+2)*f (k+2)=prodE v (k+1)*(x*f (k+1)-u k*f k) := by rw [prodE,←s];grind
          _ = x*(prodE v (k+1)*f (k+1))-(u k*v k)*(prodE v k*f k) := by rw [show prodE v (k+1)=prodE v k*v k from rfl];grind
          _ = _ := by rw [a,b];simp [poly,bond] <;> grind
 exact (prop k).1 hk

theorem wave_scaled (m k:Nat) (v u:Nat→R) (x:R) (h:∀i,i≤m→v i≠0) (hk:k≤m+1):
 prodE v k*wave u v x k=poly (bond u v) x k := by
 have pn:=nzprefix v k (fun i hi=>h i (by omega))
 unfold wave;rw [Field.div_eq_mul_inv];have g:=Field.mul_inv_cancel pn;grind

theorem root_wave (m:Nat) (u v:Nat→R) (x:R) (h:∀k,k≤m→v k≠0)
 (root:poly (bond u v) x (m+1)=0) : eigen m u v x (wave u v x) ∧ wave u v x 0=1 := by
 let w:=wave u v x
 have s (k:Nat) (hk:k≤m+1):prodE v k*w k=poly (bond u v) x k:=wave_scaled m k v u x h hk
 constructor
 · constructor
   · apply cancelF _ 0 (prodE v (m+1)) (nzprefix _ _ (fun k hk=>h k (by omega)))
     have z:=s _ (show m+1≤m+1 by omega);rw [root] at z;grind
   · intro k hk
     cases k with
     | zero=>
       have a:=s 0 (by omega);have b:=s 1 (by omega)
       simp only [prodE,poly] at a b;change v 0*w 1=x*w 0;grind
     | succ k=>
       apply cancelF _ _ (prodE v (k+1)) (nzprefix _ _ (fun i hi=>h i (by omega)))
       have s0:=s k (by omega);have s1:=s (k+1) (by omega);have s2:=s (k+2) (by omega)
       change prodE v (k+1)*(u k*w k+v (k+1)*w (k+2))=_
       calc _ = (u k*v k)*(prodE v k*w k)+prodE v (k+2)*w (k+2) := by simp only [prodE];grind
            _ = _ := by rw [s0,s2];change _=prodE v (k+1)*(x*w (k+1));rw [show prodE v (k+1)*(x*w (k+1))=x*(prodE v (k+1)*w (k+1)) by grind,s1];simp only [poly,bond];grind
 · have a:=s 0 (by omega);change 1*w 0=1 at a;exact (show w 0=1 by grind)

/-- Kernel dim≤1, and no unphysical roots of the finite recurrence. -/
theorem exact_spectrum (m:Nat) (u v:Nat→R) (x:R) (h:∀k,k≤m→v k≠0) :
 (∃f:Nat→R,eigen m u v x f ∧ ∃k,k≤m ∧ f k≠0) ↔ poly (bond u v) x (m+1)=0 := by
 constructor
 · rintro ⟨f,⟨ed,rows⟩,k,hk,nz⟩
   have prop:=propagated u v f x m rows
   have a:=prop k (by omega);have b:=prop (m+1) (by omega);rw [ed] at b
   have ne:f 0≠0:=by
     intro z;rw [z] at a
     exact nz (cancelF _ 0 _ (nzprefix v k (fun i hi=>h i (by omega))) (by grind))
   apply cancelF _ 0 (f 0) ne;grind
 · intro root;obtain ⟨s,one⟩:=root_wave m u v x h root
   exact ⟨_,s,0,by omega,by rw [one];exact Ne.symm Field.zero_ne_one⟩
#print axioms exact_spectrum
end LQG.Geometry.VolumeEigenChannel
