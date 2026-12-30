import LQG.Kinematics.AnchoredGraphAverage
/-! Transport to any representative of the spatial color orbit followed
by the true finite residual-group projection is independent of every
choice of transporting ambient diffeomorphism. Every vector in the
residual Gauss intertwiner fiber has an actual kinematic preimage. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Class:=Quotient (MulAction.orbitRel G Pin.Color)
def cls (n:Pin.Color):Class:=Quotient.mk _ n
def ref (o:Class):Pin.Color:=Quotient.out o
theorem ref_cls (o:Class):cls (ref o)=o:=Quotient.out_eq o
theorem same (m n:Pin.Color):cls m=cls n ↔ ∃F:G,F•n=m:=by
  constructor
  · intro e;exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
  · intro e;exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr e))
theorem cls_move (F:G) (n:Pin.Color):cls (F•n)=cls n:=(same ..).mpr ⟨F,rfl⟩
def route (n:Pin.Color):G:=((same (ref (cls n)) n).mp (ref_cls (cls n))).choose
theorem routes (n:Pin.Color):route n•n=ref (cls n):=((same (ref (cls n)) n).mp (ref_cls (cls n))).choose_spec
theorem choice_free {n m:Pin.Color} (F K:G) (f:F•n=m) (k:K•n=m) (v:SpinChart.fixed):
    project m (gauss F v)=project m (gauss K v):=by
  let s:Little m:=⟨F*K⁻¹,by change (F*K⁻¹)•m=m;rw [mul_smul,←k,inv_smul_smul,k];exact f⟩
  have e:gauss s.val (gauss K v)=gauss F v:=by rw [gauss_mul];change gauss ((F*K⁻¹)*K) v=gauss F v;rw [mul_assoc,inv_mul_cancel,mul_one]
  rw [←e,projected_little]
abbrev Fiber (o:Class):=fixedBlock (ref o)
abbrev Physical:=lp (fun o:Class=>Fiber o) 2
def transfer (n:Pin.Color):SpinChart.fixed→ₗ[ℂ]Physical:=
  (lp.singleContinuousLinearMap ℂ (fun o:Class=>Fiber o) 2 (cls n)).toLinearMap.comp
    ((project (ref (cls n))).toLinearMap.comp (gauss (route n)).toLinearMap)
theorem transfer_other (n:Pin.Color) (v:SpinChart.fixed) {o:Class} (h:o≠cls n):(transfer n v) o=0:=lp.single_apply_ne _ _ _ h
theorem transfer_here (n:Pin.Color) (v:SpinChart.fixed) (o:Class) (F:G) (h:F•n=ref o):
    (transfer n v) o=project (ref o) (gauss F v):=by
  have c:cls n=o:=(cls_move F n).symm.trans ((congrArg cls h).trans (ref_cls o))
  subst o;change lp.single (E:=fun o:Class=>Fiber o) 2 (cls n) (project (ref (cls n)) (gauss (route n) v)) (cls n)=_
  rw [lp.single_apply_self];exact choice_free _ _ (routes n) h v
theorem transfer_move (F:G) (n:Pin.Color) (v:SpinChart.fixed):transfer (F•n) (gauss F v)=transfer n v:=by
  apply lp.ext;funext o
  by_cases h:o=cls n
  · subst o
    let B:=route n*F⁻¹
    have e:B•(F•n)=ref (cls n):=by change (route n*F⁻¹)•(F•n)=_;rw [mul_smul,inv_smul_smul,routes]
    rw [transfer_here (F•n) _ _ B e,transfer_here n _ _ (route n) (routes n),gauss_mul]
    change project _ (gauss ((route n*F⁻¹)*F) v)=_;rw [mul_assoc,inv_mul_cancel,mul_one]
  · rw [transfer_other _ _ (by rwa [cls_move]),transfer_other _ _ h]
theorem fiber_lifts (o:Class) (v:Fiber o):transfer (ref o) v.val=lp.single 2 o v:=by
  apply lp.ext;funext k;by_cases h:k=o
  · subst k;rw [transfer_here _ _ _ 1 (one_smul _ _),gauss_one,lp.single_apply_self]
    exact (fixedBlock _).orthogonalProjectionOnto_mem_subspace_eq_self _
  · rw [transfer_other _ _ (by rwa [ref_cls]),lp.single_apply_ne _ _ _ h]
#print axioms choice_free
#print axioms transfer_move
#print axioms fiber_lifts
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
