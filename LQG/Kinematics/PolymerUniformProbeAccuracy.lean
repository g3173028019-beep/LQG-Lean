import LQG.Kinematics.PolymerFiniteFockShadow
/-! Quantitative finite-probe Fock shadow at a marked vertex.
The combinatorial bound uses the actual box-overlap matrix elements;
no common lattice spacing of the physical probe frequencies is needed.
Integer form avoids cutoffs or division-by-zero conventions. -/
namespace LQG.Kinematics.Polymer.Window
def cost : List Int→Nat
 | []=>0 | z::zs=>z.natAbs+cost zs
def volume (w:Nat)(h:List Int):Nat:=w^h.length
theorem volume_cons (w:Nat)(h:Int)(hs:List Int):
 volume w (h::hs)=w*volume w hs:=by simp [volume,Nat.pow_succ,Nat.mul_comm]
theorem count_le_volume (w:Nat)(h:List Int):choices w h≤volume w h:=by
 induction h with
 | nil=>simp [choices,volume]
 | cons a hs ih=>rw [volume_cons];apply Nat.mul_le_mul (Nat.sub_le ..) ih
/-- W(V−intersection) ≤ |m|₁ V, valid also when a component is larger
than the box. Written additively so every term is the count of sites. -/
theorem boundary_count (w:Nat)(h:List Int):
 w * volume w h ≤ w * choices w h + cost h * volume w h:=by
 induction h with
 | nil=>simp [choices,volume,cost]
 | cons a hs ih=>
   rw [volume_cons];simp only [choices,cost]
   let v:=volume w hs
   let c:=choices w hs
   let k:=cost hs
   let A:=a.natAbs
   change w*(w*v)≤w*((w-A)*c)+(A+k)*(w*v)
   have cap:c≤v:=count_le_volume w hs
   have sides:w≤(w-A)+A:=by omega
   have L:=Nat.mul_le_mul_left w (Nat.mul_le_mul_right c sides)
   have T:=Nat.mul_le_mul_left w (Nat.mul_le_mul_left A cap)
   have U:=Nat.mul_le_mul_left w ih
   change w*(w*v)≤w*(w*c+k*v) at U
   calc w*(w*v)≤w*(w*c+k*v):=U
        _=w*(w*c)+w*(k*v):=Nat.mul_add ..
        _≤w*(((w-A)+A)*c)+w*(k*v):=Nat.add_le_add_right L _
        _=w*((w-A)*c)+w*(A*c)+w*(k*v):=by rw [Nat.add_mul,Nat.mul_add]
        _≤w*((w-A)*c)+w*(A*v)+w*(k*v):=Nat.add_le_add_right (Nat.add_le_add_left T _) _
        _=w*((w-A)*c)+(A+k)*(w*v):=by rw [Nat.add_mul];ac_rfl
/-- Simultaneous tolerance 1/k: choose any single positive W with
k ∑|m_i| ≤ W for each of the user's finitely many probe vectors. -/
theorem tolerance (w k:Nat)(positive:0<w)(h:List Int)(wide:k*cost h≤w):
 k*volume w h≤k*choices w h+volume w h:=by
 have B:=Nat.mul_le_mul_left k (boundary_count w h)
 have small:=Nat.mul_le_mul_right (volume w h) wide
 rw [Nat.mul_add] at B
 have D:w*(k*volume w h)≤w*(k*choices w h+volume w h):=by
   calc w*(k*volume w h)=k*(w*volume w h):=by ac_rfl
        _≤k*(w*choices w h)+k*(cost h*volume w h):=B
        _=w*(k*choices w h)+(k*cost h)*volume w h:=by ac_rfl
        _≤w*(k*choices w h)+w*volume w h:=Nat.add_le_add_left small _
        _=w*(k*choices w h+volume w h):=by rw [Nat.mul_add]
 exact Nat.le_of_mul_le_mul_left D positive
#print axioms boundary_count
#print axioms tolerance
end LQG.Kinematics.Polymer.Window
