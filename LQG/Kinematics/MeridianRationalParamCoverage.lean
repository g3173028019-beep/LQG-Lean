import LQG.Kinematics.WholeLinearMeridianStabilizer
/-! The four displayed rational edges cover both complete great circles,
not an unverified set of test arcs. Each horizontal half-axis has a single
inverse chart t = z/(1+ρ), where ρ is the unsigned horizontal radius.
The only shared points are the actual poles. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def latitude (ρ z:R):R:=z*(1+ρ)⁻¹
theorem invert_latitude (ρ z:R) (pos:0≤ρ) (n:ρ*ρ+z*z=1):
    let t:=latitude ρ z
    t*t≤1 ∧ radial t=ρ ∧ height t=z:=by
  let t:=latitude ρ z
  have cpos:0<1+ρ:=by grind
  have unit:=Field.mul_inv_cancel (a:=1+ρ) (by grind)
  have den:=dunit t
  have bd:1-t*t=2*ρ*(1+ρ)⁻¹:=by dsimp [t,latitude];grind
  have finv:0≤(1+ρ)⁻¹:=by have p:=Field.IsOrdered.inv_pos_iff.mpr cpos;grind
  have bound:0≤ρ*(1+ρ)⁻¹:=OrderedRing.mul_nonneg pos finv
  have a:1+t*t=2*(1+ρ)⁻¹:=by dsimp [t,latitude];grind
  have zt:t*(1+ρ)=z:=by dsimp [t,latitude];grind
  change t*t≤1 ∧ radial t=ρ ∧ height t=z
  refine ⟨by grind,?_,?_⟩
  · unfold radial;grind
  · unfold height;grind
private theorem absolute (q:R):∃d:Bool,∃ρ:R,0≤ρ ∧ q=pm d ρ:=by
  by_cases g:0≤q
  · exact ⟨false,q,g,rfl⟩
  · exact ⟨true,-q,by grind,by change q= - -q;grind⟩
theorem complete_coverage (p:Point R):
    onGraph p ↔ ∃i:Arm,∃s:R,s*s≤1 ∧ path i s=p:=by
  constructor
  · obtain ⟨x,y,z⟩:=p
    rintro ⟨axis,n⟩
    change x*y=0 at axis;change x*x+y*y+z*z=1 at n
    by_cases h:x=0
    · obtain ⟨d,ρ,r,eq⟩:=absolute y
      have yn:y*y=ρ*ρ:=by cases d <;> dsimp [pm] at eq <;> grind
      obtain ⟨hs,rad,hei⟩:=invert_latitude ρ z r (by grind)
      refine ⟨(true,d),latitude ρ z,hs,?_⟩
      change (0,pm d (radial (latitude ρ z)),height (latitude ρ z))=(x,y,z)
      rw [rad,hei,←eq,h]
    · have iv:=Field.mul_inv_cancel h
      have ze:y=0:=by grind
      obtain ⟨d,ρ,r,eq⟩:=absolute x
      have xn:x*x=ρ*ρ:=by cases d <;> dsimp [pm] at eq <;> grind
      obtain ⟨hs,rad,hei⟩:=invert_latitude ρ z r (by grind)
      refine ⟨(false,d),latitude ρ z,hs,?_⟩
      change (pm d (radial (latitude ρ z)),0,height (latitude ρ z))=(x,y,z)
      rw [rad,hei,←eq,ze]
  · rintro ⟨⟨a,b⟩,s,_,rfl⟩
    refine ⟨?_,in_sphere ..⟩
    cases a <;> dsimp [path] <;> grind
theorem midpoint (i:Arm):path i (0:R)=horiz i.1 i.2:=by
  obtain ⟨a,b⟩:=i
  have z:=dunit (0:R)
  cases a <;> cases b <;> dsimp [path,radial,height,horiz,pm] at * <;>
    apply Prod.ext <;> first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind
#print axioms invert_latitude
#print axioms complete_coverage
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
