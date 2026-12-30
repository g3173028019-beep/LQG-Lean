import LQG.Canonical.ADMShiftAction
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open Matrix Vendor.Lightlike Finset
set_option backward.isDefEq.respectTransparency false
def matAt (q:TF)(x:V3):M3:=fun i j=>ev (q i j) x
def firstKind (q:TF)(a i j:Coord):R:=D i (q a j)+D j (q a i)-D a (q i j)
@[simp] theorem ev_sum (f:Coord→R)(x:V3):ev (∑i,f i) x=∑i,ev (f i) x:=by simp only [Fin.sum_univ_three,ev_add]
@[simp] theorem ev_neg (f:R)(x:V3):ev (-f) x= -ev f x:=rfl
@[simp] theorem ev_two (x:V3):ev (2:R) x=2:=rfl
theorem lower_chris (q:TF)(x:V3)(hu:(matAt q x).det≠0)(a i j:Coord):
 (∑r,ev (q a r) x*Vendor.Lightlike.christoffel (matAt q) r i j x)=(1/2:ℝ)*ev (firstKind q a i j) x:=by
 let m:=matAt q x
 let t:V3:=fun k=>ev (firstKind q k i j) x
 have c(r:Coord):Vendor.Lightlike.christoffel (matAt q) r i j x=(1/2:ℝ)*(m⁻¹*ᵥt) r:=rfl
 have h :m*ᵥ(m⁻¹*ᵥt)=t:=by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv m hu.isUnit,Matrix.one_mulVec]
 simp_rw [c]
 calc
  _=(1/2:ℝ)*(m*ᵥ(m⁻¹*ᵥt)) a:=by
    change (∑r,m a r*((1/2:ℝ)*(m⁻¹*ᵥt) r))=(1/2:ℝ)*(∑r,m a r*(m⁻¹*ᵥt) r)
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;ring
  _=_:=by rw [h]
def rawD (X:VF)(q p:TF)(x:V3):ℝ:= -2*∑a,ev (X a) x*(∑r,ev (q a r) x*Vendor.Lightlike.Canonical.momentumDivergence (matAt q) (matAt p) r x)
def reduced (X:VF)(q p:TF):R:=∑a,X a*((-2)*(∑r,∑j,q a r*D j (p r j))-∑k,∑l,firstKind q a k l*p k l)
theorem contracted (q p:TF)(x:V3)(hu:(matAt q x).det≠0)(a:Coord):
 (∑r,ev (q a r) x*Vendor.Lightlike.Canonical.momentumDivergence (matAt q) (matAt p) r x)=
 (∑r,∑j,ev (q a r) x*ev (D j (p r j)) x)+(1/2:ℝ)*∑k,∑l,ev (firstKind q a k l) x*ev (p k l) x:=by
 let B:ℝ:=∑r,∑j,ev (q a r) x*ev (D j (p r j)) x
 calc
  _ =B+∑k,∑l,(∑r,ev (q a r) x*Vendor.Lightlike.christoffel (matAt q) r k l x)*ev (p k l) x:=by
    change (∑r,ev (q a r) x*((∑j,ev (D j (p r j)) x)+∑k,∑l,Vendor.Lightlike.christoffel (matAt q) r k l x*ev (p k l) x))=_
    simp only [B,Fin.sum_univ_three];ring
  _ =_:=by simp_rw [lower_chris q x hu a];simp only [B,Fin.sum_univ_three];ring
theorem source_reduced (X:VF)(q p:TF)(x:V3)(hu:(matAt q x).det≠0):rawD X q p x=ev (reduced X q p) x:=by
 unfold rawD reduced; simp_rw [contracted q p x hu]; simp only [ev_sum,ev_add,ev_mul,ev_sub,ev_neg,ev_two]; simp only [Fin.sum_univ_three]; ring
#print axioms lower_chris
#print axioms source_reduced
end
end LQG.Canonical.ADMVariation.Shifts
