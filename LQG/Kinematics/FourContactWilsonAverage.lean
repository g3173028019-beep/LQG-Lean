import LQG.Kinematics.FourContactDiffeomorphism
import LQG.Kinematics.WindingAtlasTransport
/-! A finite graph-stabilizer average that is sensitive to genuine
lenses even when the two based monodromies are fixed POINTWISE. The
true four-site orbit comes from a global rational spatial move. For
one bank the cyclically averaged mixed Wilson trace is −2; for another
it is +1, with the same two seam holonomies i and i. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles Rotation PetalOrientation
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
abbrev K (l r:R):=curves l r A B
abbrev Bank (l r:R):=Fields (G:=Spin R) (CommonCycles.S (K l r))
variable {l r:R} (h:Radii l r)
def marked (m:Mark):Hit (K l r):=touch h A B (vertex m)
def atSite (w:Bank l r) (m:Mark):R:=mixedTrace (K l r) w (marked h m)
def fourMean (x:Mark→R):R:=(x .E+x .N+x .W+x .S)*(4:R)⁻¹
def averaged (w:Bank l r):R:=fourMean (atSite h w)
theorem is_real_orbit:∃F G:Space R→Space R,Actual F ∧ Actual G ∧ (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧
    ∃keep:∀i p,K l r i p→K l r i (F p),
      ∀(δ:∀i,(CommonCycles.S (K l r)).Phase i→Int) (w:Bank l r) (m:Mark),
        atSite h (spatialPull (K l r) F keep δ w) m=atSite h w (next m):=by
  obtain ⟨F,G,Freg,Greg,inv,rin,goA,goB,advance⟩:=geometric_quarter h
  have keep:∀i p,K l r i p→K l r i (F p):=by
    intro i p k;cases i
    · obtain ⟨x,e⟩:=(true_image h A _).mp ((zero_eq ..).mp k)
      exact (zero_eq ..).mpr ((true_image h A _).mpr ⟨_,by rw [←e,goA]⟩)
    · obtain ⟨x,e⟩:=(true_image h B _).mp ((zero_eq ..).mp k)
      exact (zero_eq ..).mpr ((true_image h B _).mpr ⟨_,by rw [←e,goB]⟩)
  refine ⟨F,G,Freg,Greg,inv,rin,keep,fun δ w m=>?_⟩
  unfold atSite;rw [transport_readout]
  apply congrArg (mixedTrace (K l r) w);apply Subtype.ext
  change F (touch h A B (vertex m)).val=(touch h A B (vertex (next m))).val
  rw [four_sites h,four_sites h,advance]
theorem projected_invariant {U:Bank l r→Bank l r}
    (motion:∀w m,atSite h (U w) m=atSite h w (next m)) (w:Bank l r):averaged h (U w)=averaged h w:=by
  unfold averaged fourMean;simp only [motion];dsimp [next];grind
theorem physical_lens_witness:∃u v:Bank l r,(∀i,cycle (K l r) (marked h .E) u i=Tetra.strongI) ∧
    (∀i,cycle (K l r) (marked h .E) v i=Tetra.strongI) ∧ averaged h u= -2 ∧ averaged h v=1:=by
  classical
  let o:=marked h .E
  let g:Hit (K l r)→Spin R:=fun z=>if z=o then 1 else Tetra.strongJ
  obtain ⟨u,ua,ub,allU⟩:=genuine_joint_realization (K l r) o (Tetra.strongI:Spin R) Tetra.strongI (fun _=>1)
  obtain ⟨v,va,vb,allV⟩:=genuine_joint_realization (K l r) o (Tetra.strongI:Spin R) Tetra.strongI g
  have t:g o=1:=by simp [g]
  have a:∀m,atSite h u m= -2:=fun m=>(allU (marked h m)).trans Tetra.exact_low
  have b:atSite h v .E= -2:=by change mixedTrace (K l r) v o=_;rw [allV o,t,Tetra.exact_low]
  have d (j:Mark) (ne:j≠.E):atSite h v j=2:=by
    have diff:marked h j≠o:=fun e=>ne (distinct (touch_inj h A B e))
    have e:g (marked h j)=Tetra.strongJ:=by simp [g,diff]
    change mixedTrace (K l r) v (marked h j)=_;rw [allV _,e,Tetra.exact_high]
  have inv:=Field.mul_inv_cancel (a:=(4:R)) (by grind)
  refine ⟨u,v,?_,?_,?_,?_⟩
  · intro i;cases i
    · exact ua
    · simpa only [unitL,inv_unit,unitR] using ub
  · intro i;cases i
    · exact va
    · simpa only [t,unitL,inv_unit,unitR] using vb
  · unfold averaged fourMean;simp only [a];grind
  · unfold averaged fourMean;rw [b,d .N (by decide),d .W (by decide),d .S (by decide)];grind
#print axioms is_real_orbit
#print axioms projected_invariant
#print axioms physical_lens_witness
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
