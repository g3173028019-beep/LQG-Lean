import LQG.Kinematics.TripletFourContactGram
/-! Obtain the actual fundamental-word Gram entries themselves, not
only their sum for the uniformly averaged observable: the same-site
pair is exactly one, two different sites have exactly 1/4 overlap.
A site has two endpoint frames but only one physical gauge at the point. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def diagF (M:Mean R):R:=M.I fun k=>M.I fun a=>M.I fun b=>M.I fun m=>word k m a b*word k m a b
def offF (M:Mean R):R:=M.I fun k=>M.I fun m=>M.I fun b=>M.I fun a=>M.I fun d=>M.I fun c=>
    word k m a b*word k m c d
theorem same_fund (M:Mean R):diagF M=1:=by
  have trans (k a b:Spin R):M.I (fun m=>word k m a b*word k m a b)=1:=by
    have eq:(fun m=>word k m a b*word k m a b)=fun m=>tr2 ((a*rebase b k*a⁻¹)*m):=by
      funext m;rw [measured];rfl
    rw [eq,M.shift (f:=tr2) poly_trace,fundamental_square]
  unfold diagF;simp only [trans,M.norm]
theorem diff_fund (M:Mean R):4*offF M=1:=by
  have div:=Field.mul_inv_cancel (a:=(2:R)) (by grind)
  have cm (k m b:Spin R):M.I (fun a=>word k m a b)=midpoint k m:=by
    have e:=M.expectation (2:R)⁻¹ div (rebase b k) m;rw [(fixed_classes b k m).1] at e
    simp only [measured];grind
  have pol (k m b:Spin R):Poly (fun a=>word k m a b):=by
    simp only [measured];exact Poly.observe _ _
  have sep (k m a b d:Spin R):M.I (fun c=>word k m a b*word k m c d)=word k m a b*midpoint k m:=by
    rw [M.scale (f:=fun c=>word k m c d) _ (pol _ _ _),cm]
  have p2 (k m b:Spin R):M.I (fun a=>word k m a b*midpoint k m)=midpoint k m*midpoint k m:=by
    rw [show (fun a=>word k m a b*midpoint k m)=(fun a=>midpoint k m*word k m a b) from funext (fun _=>by grind),
      M.scale _ (pol k m b),cm]
  unfold offF;simp only [sep,M.norm,p2];exact common_class_term M
#print axioms same_fund
#print axioms diff_fund
end LQG.Kinematics.PetalOrientation.MixedOrbit
