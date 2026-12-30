import LQG.Kinematics.AnchoredMagneticCovariance
import LQG.Kinematics.PinnedIntertwinerBasis
/-! The nonredundant finite gauge-intertwiner spaces transform as whole
spin-color sectors, with arbitrary valence and true shared vertices.
Different supports/spins are orthogonal in the actual Gauss Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory Spin
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def motion (F:G) (n:Pin.Color):Pin.Color:=Finsupp.embDomain (perm F).toEmbedding n
theorem motion_at (F:G) (n:Pin.Color) (i:Pin.Flag):motion F n (dest F i)=n i:=Finsupp.embDomain_apply_self _ n i
instance:MulAction G Pin.Color where
  smul:=motion
  one_smul n:=by ext i;change motion 1 n i=n i;rw [←dest_one i,motion_at,dest_one]
  mul_smul F K n:=by
    ext j;change motion (F*K) n j=motion F (motion K n) j
    obtain ⟨i,e⟩:=(perm (F*K)).surjective j;change dest (F*K) i=j at e
    rw [←e,motion_at,←dest_mul,motion_at,motion_at]
theorem color_move (F:G) (m:Mode):Pin.colorOf (F•m)=F•Pin.colorOf m:=by
  ext j;obtain ⟨i,e⟩:=(perm F).surjective j;change dest F i=j at e;rw [←e]
  change (move F m (dest F i)).twiceJ=motion F (Pin.colorOf m) (dest F i);rw [moved_at,motion_at];rfl
theorem color_source (n:Pin.Color) (p:Pin.Mag n):Pin.colorOf (Pin.colored n p)=n:=by ext i;exact Pin.color_read n p i
theorem state_colored (n:Pin.Color) (p:Pin.Mag n):state (Pin.colored n p)=Pin.bare n p:=by apply Pin.compare.injective;rw [seen,Pin.bare_tag]
def space (n:Pin.Color):Submodule ℂ Hilbert:=Submodule.span ℂ (Set.range (Pin.bare n))
def block (n:Pin.Color):Submodule ℂ SpinChart.fixed:=(space n).comap SpinChart.fixed.subtype
theorem bare_in (n:Pin.Color) (p:Pin.Mag n):Pin.bare n p∈space n:=Submodule.subset_span ⟨p,rfl⟩
instance (n:Pin.Color):FiniteDimensional ℂ (space n):=Module.Finite.span_of_finite _ (Set.finite_range _)
def forget (n:Pin.Color):block n→ₗ[ℂ]space n:=(SpinChart.fixed.subtype.comp (block n).subtype).codRestrict (space n) (fun x=>x.property)
instance (n:Pin.Color):FiniteDimensional ℂ (block n):=FiniteDimensional.of_injective (forget n) (fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:space n=>z.val) h)))
theorem space_moves (F:G) (n:Pin.Color) {v:Hilbert} (h:v∈space n):U F v∈space (F•n):=by
  have incl:space n≤(space (F•n)).comap (U F).toLinearMap:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩;change U F (Pin.bare n p)∈space (F•n)
    rw [←state_colored,acts]
    have c:=color_move F (Pin.colored n p);rw [color_source] at c
    rw [←c];exact bare_in _ _
  exact incl h
theorem block_moves (F:G) (n:Pin.Color) {v:SpinChart.fixed} (h:v∈block n):gauss F v∈block (F•n):=space_moves F n h
theorem perpendicular {n m:Pin.Color} (different:n≠m) {u v:SpinChart.fixed} (x:u∈block n) (y:v∈block m):inner ℂ u v=0:=by
  have right (p:Pin.Mag n):(space m)≤(innerSL ℂ (Pin.bare n p)).ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨q,rfl⟩;exact Pin.different different p q
  have left:space n≤(innerSL ℂ v.val).ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩;change inner ℂ v.val (Pin.bare n p)=0;exact inner_eq_zero_symm.mp (show inner ℂ (Pin.bare n p) v.val=0 from right p y)
  change inner ℂ u.val v.val=0;exact inner_eq_zero_symm.mp (show inner ℂ v.val u.val=0 from left x)
theorem contains_ket (n:Pin.Color) (i:Pin.mult n):Pin.ket ⟨n,i⟩∈block n:=by
  let Γ:=Pin.graph n.support;let j:=Pin.levels n
  let M:Submodule ℂ Γ.gaussSpace:=(space n).comap ((Pin.cylinder n.support).toLinearMap.comp Γ.gaussSpace.subtype)
  have inc:Block.sector Γ j≤M:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩
    change Pin.cylinder n.support (Block.projected Γ j p).val∈space n
    rw [Block.projected_expansion,map_sum]
    apply (space n).sum_mem;intro q _;rw [map_smul];exact (space n).smul_mem _ (bare_in n q)
  exact inc (Block.frame Γ j i).property
#print axioms block_moves
#print axioms perpendicular
#print axioms contains_ket
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
