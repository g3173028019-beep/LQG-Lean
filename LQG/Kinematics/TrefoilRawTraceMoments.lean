import LQG.Kinematics.TrefoilHaarFiberMoments
/-! Return both raw fundamental-trace moments of the six-puncture
conditioned experiment. The noncentral signed kicks affect the triplet
channel while leaving mean zero. The output second moment is 244/243,
not the fundamental Haar value 1. -/
namespace LQG.Kinematics.Trefoil.Fiber
open Lean.Grind PetalOrientation PetalOrientation.Tetra
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def squareTrace (x:Spin R):R:=x.val.tr*x.val.tr
theorem square_channel (M:Mean R) (ks:List (Spin R)) (pure:∀k∈ks,k.val.tr=0) (m:Spin R):
    chain M ks squareTrace m=1+(-(3:R)⁻¹)^ks.length*triplet m:=by
  induction ks generalizing m with
  | nil=>change m.val.tr*m.val.tr=1+(-(3:R)⁻¹)^0*(m.val.tr*m.val.tr-1);grind
  | cons k ks ih=>
    have pk:=pure k List.mem_cons_self
    have rest:∀v∈ks,v.val.tr=0:=fun v hv=>pure v (List.mem_cons_of_mem _ hv)
    let c:=(-(3:R)⁻¹)^ks.length
    have recursive:chain M ks squareTrace=(fun s=>1+c*triplet s):=funext (ih rest)
    change act M k (chain M ks squareTrace) m=_
    rw [recursive];unfold act
    have W:Poly (fun x=>triplet (mixed k m x)):=((Poly.observe k m).mul (Poly.observe k m)).sub (Poly.constant 1)
    have scaled:Poly (fun x=>c*triplet (mixed k m x)):=(Poly.constant c).mul W
    rw [M.plus (Poly.constant 1) scaled,M.norm,M.scale c W]
    change 1+c*act M k triplet m=_
    rw [one_triplet M pk,List.length_cons,Semiring.pow_succ];dsimp [c];grind
theorem fund_chain (M:Mean R) (k:Spin R) (ks:List (Spin R)) (pure:∀j∈k::ks,j.val.tr=0) (m:Spin R):
    chain M (k::ks) fundamental m=0:=by
  induction ks generalizing k m with
  | nil=>exact mean_zero M (pure _ List.mem_cons_self) m
  | cons j js ih=>
    have rest:∀v∈j::js,v.val.tr=0:=fun v hv=>pure v (List.mem_cons_of_mem _ hv)
    have inside:chain M (j::js) fundamental=fun _=>0:=funext (ih j rest)
    change act M k (chain M (j::js) fundamental) m=_
    rw [inside];exact M.norm 0
theorem six_trace_statistics (M:Mean R) (k:Spin R) (pure:k.val.tr=0):
    chain M (five k) fundamental k⁻¹=0 ∧ 243*chain M (five k) squareTrace k⁻¹=244:=by
  have ip:k⁻¹.val.tr=0:=pure
  have good:∀x∈five k,x.val.tr=0:=by intro x hx;simp only [five,List.mem_cons,List.not_mem_nil] at hx;grind
  refine ⟨fund_chain M k [k⁻¹,k,k⁻¹,k] good _,?_⟩
  rw [square_channel M _ good,←all_triplets M _ good];have centered:=six_moment M k pure;grind
#print axioms six_trace_statistics
end LQG.Kinematics.Trefoil.Fiber
