import LQG.Canonical.ADMShiftRing
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open Vendor.Lightlike Finset
set_option backward.isDefEq.respectTransparency false
def adv (X:VF)(f:R):R:=∑a,X a*D a f
def bracket (X Y:VF)(i:Coord):R:=adv X (Y i)-adv Y (X i)
def lie (X:VF)(q:TF)(i j:Coord):R:=adv X (q i j)+∑a,(D i (X a)*q a j+D j (X a)*q i a)
def path (q b:TF)(s:ℝ):TF:=fun i j=>q i j+K s*b i j
theorem adv_bracket (X Y:VF)(f:R):adv X (adv Y f)-adv Y (adv X f)=adv (bracket X Y) f:=by
 simp only [adv,bracket,Fin.sum_univ_three,D_add,D_sub,D_mul,D_comm];ring
theorem adv_path (X:VF)(s:ℝ)(f b:R):adv X (f+K s*b)=adv X f+K s*adv X b:=by
 simp only [adv,Fin.sum_univ_three,D_add,D_mul,D_K];ring
theorem lie_path (X:VF)(q b:TF)(s:ℝ)(i j:Coord):lie X (path q b s) i j=lie X q i j+K s*lie X b i j:=by
 simp only [lie,path,adv_path,Fin.sum_univ_three];ring
theorem lie_bracket (X Y:VF)(q:TF)(i j:Coord):
 lie X (lie Y q) i j-lie Y (lie X q) i j=lie (bracket X Y) q i j:=by
 simp only [lie,adv,bracket,Fin.sum_univ_three,D_add,D_sub,D_mul,D_comm]
 ring
#print axioms lie_bracket
end
end LQG.Canonical.ADMVariation.Shifts
