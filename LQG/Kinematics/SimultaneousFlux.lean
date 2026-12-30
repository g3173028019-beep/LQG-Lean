import LQG.Kinematics.PhysicalPunctures
import LQG.Kinematics.VariableFluxTotal
import LQG.Kinematics.OrthogonalAssembly
/-! One Hilbert basis diagonalizes the *entire commuting family* of real
Cartan surface smearings (chosen local axes fixed). Labels are actual
finite distributions of signed half-integers on the plane, modulo zero
entries, not an independent choice of basis for each profile. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Physical (n:Plane):={q:Labels // physical n q}
variable (n:Plane) (d:Point→Direction)
def jointGrade (q:Physical n) : Submodule ℂ GlobalH := ⨅ a:Point→ℝ,Spectrum.grade n d a (readout q.val a)
theorem mem_iff {q:Physical n} {v:GlobalH} :
    v∈jointGrade n d q ↔ ∀a:Point→ℝ,∀t:ℝ,weighted n d a t v=Flux.oscillator (readout q.val a) t • v :=
  Submodule.mem_iInf _
theorem closed_joint (q:Physical n) : IsClosed (jointGrade n d q:Set GlobalH) := by
  change IsClosed ((↑(⨅a:Point→ℝ,Spectrum.grade n d a (readout q.val a)):Set GlobalH))
  rw [Submodule.coe_iInf];exact isClosed_iInter (fun a=>Spectrum.closed_grade _ _ _ _)
instance joint_complete (q:Physical n) : CompleteSpace (jointGrade n d q):=(closed_joint n d q).completeSpace_coe

theorem joint_detect (z:GlobalH) (h:∀q:Physical n,∀ u:jointGrade n d q,inner ℂ z u.val=0) : z=0 := by
  let Z:=innerSL ℂ z
  have inc:finiteAction n≤Z.ker:=by
    rintro v ⟨S,hs⟩
    let B:=S.filter fun p=>n p=0
    have hb:sees n B v:=on_surface n hs
    apply fourier_detect n d B z v;intro m
    let q:Physical n:=⟨charges B m,charges_physical n (fun p hp=>(Finset.mem_filter.mp hp).2) m⟩
    apply h q ⟨component n d B m v,?_⟩
    apply (mem_iff n d).mpr;intro a t
    change _=Flux.oscillator (readout (charges B m) a) t • _
    rw [read_charges];exact component_evolves n d a B m v hb t
  have all:=(finiteAction n).topologicalClosure_minimal inc Z.isClosed_ker
  rw [finite_action_dense] at all;exact inner_self_eq_zero.mp (all (show z∈(⊤:Submodule ℂ GlobalH) from trivial))

theorem ortho {q k:Physical n} (ne:q≠k) (u:jointGrade n d q) (v:jointGrade n d k) : inner ℂ u.val v.val=0 := by
  obtain ⟨p,hp⟩:∃p:Point,q.val p≠k.val p:=by by_contra! eq;apply ne;apply Subtype.ext;ext p;exact eq p
  let a:=fun x:Point=>if x=p then (1:ℝ) else 0
  have diff:readout q.val a≠readout k.val a:=by
    rw [show readout q.val a=(q.val p:ℝ)/2 from read_point _ _,show readout k.val a=(k.val p:ℝ)/2 from read_point _ _]
    intro eq;apply hp;exact_mod_cast (show (q.val p:ℝ)=k.val p by linarith)
  exact Spectrum.orthogonal n d a diff ⟨u.val,(mem_iff n d).mp u.property a⟩ ⟨v.val,(mem_iff n d).mp v.property a⟩
abbrev Ind:=Assembly.Index (jointGrade n d)
def basis:HilbertBasis (Ind n d) ℂ GlobalH:=Assembly.basis (jointGrade n d) (ortho n d) (joint_detect n d)
theorem simultaneous (i:Ind n d) (a:Point→ℝ) (t:ℝ) :
    weighted n d a t (basis n d i)=Flux.oscillator (readout i.1.val a) t • basis n d i :=
  (mem_iff n d).mp (Assembly.mem_grade (jointGrade n d) (ortho n d) (joint_detect n d) i) a t
#print axioms joint_detect
#print axioms simultaneous
end LQG.Kinematics.Graph.PL.Surface.Joint
