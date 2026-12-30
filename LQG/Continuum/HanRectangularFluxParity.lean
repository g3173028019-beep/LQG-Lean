import LQG.Continuum.HanRectangularCocycle
import LQG.Continuum.HanEvenSpatialChecker
/-! The actual central plaquette field has even total count in every
plane with a transverse parity character; the spacetime periods need
not be equal and no auxiliary sheet variables are integrated. -/
noncomputable section
open Finset
namespace LQG.Continuum.RectFlux
open CubeStar HanPolar Pocket
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem plane_parity {δ:Axis→V}(ck:Checks δ){U:Links V}(C:U∈Pocket.centeredLinks δ)(i j:Axis):
 ∑v:V,bit δ U v i j=0:=by
  obtain ⟨k,c,ci,cj,ck⟩:=ck i j
  let a:=fun v:V=>bit δ U v j k
  let b:=fun v:V=>bit δ U v i k
  let d:=fun v:V=>bit δ U v i j
  have W:(∑v:V,c v*((a (v+δ i)+a v)+(b (v+δ j)+b v)+(d (v+δ k)+d v)))=0:=by
    exact Finset.sum_eq_zero (fun v _=>by rw [show (a (v+δ i)+a v)+(b (v+δ j)+b v)+(d (v+δ k)+d v)=0 from closed δ C v i j k,mul_zero])
  have E:(∑v:V,c v*((a (v+δ i)+a v)+(b (v+δ j)+b v)+(d (v+δ k)+d v)))=
   (∑v:V,c v*(a (v+δ i)+a v))+(∑v:V,c v*(b (v+δ j)+b v))+(∑v:V,c v*(d (v+δ k)+d v)):=by
    simp only [mul_add,Finset.sum_add_distrib]
  rw [E,weighted_difference,weighted_difference,weighted_difference,ci,cj,ck] at W
  simpa only [zero_mul,one_mul,zero_add] using W
def flag (δ:Axis→V)(U:Links V)(p:V×Plane):Bool:=Cube.negative (squareHol δ p.1 p.2 U)
theorem even_total {δ:Axis→V}(ck:Checks δ){U:Links V}(C:U∈Pocket.centeredLinks δ):
 Even (∑p:V×Plane,Cube.bitCount (flag δ U p)):=by
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_eq_zero;intro d _
  have eq(v:V):(Cube.bitCount (flag δ U (v,d)):ZMod 2)=bit δ U v (firstAxis d) (secondAxis d):=by
    unfold bit flag;rw [positive_orientation]
  simpa only [eq] using (show (∑v:V,bit δ U v (firstAxis d) (secondAxis d))=0 from plane_parity ck C ..)
#print axioms even_total
end LQG.Continuum.RectFlux
