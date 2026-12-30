import Std
namespace LQG.Phenomenology.HorizonPureCapacityFront
def walks : Nat → Int → Int
| 0,x => if x=0 then 1 else 0
| n+1,x => walks n (x-1)+walks n (x+1)
private theorem mirror (n:Nat)(x:Int) : walks n (-x)=walks n x := by
 induction n generalizing x with
 | zero =>
   by_cases h:x=0
   · simp [walks,h]
   · have hn : -x≠0 := by omega
     simp [walks,h,hn]
 | succ n ih =>
   change walks n (-x-1)+walks n (-x+1)=walks n (x-1)+walks n (x+1)
   rw [show -x-1= -(x+1) by omega,show -x+1= -(x-1) by omega,ih (x+1),ih (x-1)] <;> omega
def edge (M:Nat)(s:Int):Int := walks (2*M+2) (s+s)
def shell (M:Nat)(s:Int):Int := edge M s-edge M (s+1)
def half (M:Nat)(s:Int):Int := walks (2*M+1) (s+s-1)-walks (2*M+1) (s+s+1)
theorem odd_split (M:Nat)(s:Int):shell M s=half M s+half M (s+1) := by
 let f:Int→Int:=walks (2*M+1)
 change f (s+s-1)+f (s+s+1)-(f ((s+1)+(s+1)-1)+f ((s+1)+(s+1)+1))=(f (s+s-1)-f (s+s+1))+(f ((s+1)+(s+1)-1)-f ((s+1)+(s+1)+1))
 rw [show (s+1)+(s+1)-1=s+s+1 by omega];omega
private theorem center (M:Nat):half M 0=0:=by
 have h:=mirror (2*M+1) 1
 change walks (2*M+1) (-1)=walks (2*M+1) 1 at h
 change walks (2*M+1) (-1)-walks (2*M+1) 1=0
 omega
def excess (M:Nat):Nat→Int
| 0=>shell M 0
| l+1=>shell M ((l:Int)+1)-excess M l
def total (M:Nat):Nat→Int
| 0=>shell M 0
| l+1=>total M l+shell M ((l:Int)+1)
theorem signed_magnetic_column (M l:Nat):excess M l=half M ((l:Int)+1):=by
 induction l with
 | zero=>change shell M 0=half M (0+1);rw [odd_split,center];omega
 | succ l ih=>
   change shell M ((l:Int)+1)-excess M l=half M (((l:Int)+1)+1)
   rw [ih,odd_split];omega
theorem total_magnetic_column (M l:Nat):total M l=edge M 0-edge M ((l:Int)+1):=by
 induction l with
 | zero=>rfl
 | succ l ih=>
   change total M l+shell M ((l:Int)+1)=edge M 0-edge M (((l:Int)+1)+1)
   rw [ih];unfold shell;omega
theorem boundary_examples :total 2 3=20 ∧ excess 2 3=0 ∧ total 2 2=19 ∧ excess 2 2=1 ∧ total 2 1=14 ∧ excess 2 1=4 ∧ total 3 2=62 ∧ excess 3 2=6:=by decide +kernel
end LQG.Phenomenology.HorizonPureCapacityFront
#print axioms LQG.Phenomenology.HorizonPureCapacityFront.signed_magnetic_column
#print axioms LQG.Phenomenology.HorizonPureCapacityFront.total_magnetic_column
#print axioms LQG.Phenomenology.HorizonPureCapacityFront.boundary_examples
