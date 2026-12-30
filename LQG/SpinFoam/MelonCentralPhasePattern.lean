import LQG.SpinFoam.MelonIntegralCycleLattice

/-! Dual sign lattice of the simultaneous vacuum cycle resonances.
When individual returns are central signs, every triangle product
is one iff they are the coboundary of signs on the four vertices.
Fixing the first sign removes the common center: exactly eight
distinct sign patterns. Square conditions then follow automatically.
Together with the actual complex cycle equations (all six squares
of returns equal one), this classifies the maximal intersection of
the projected rational phase poles. -/
namespace LQG.SpinFoam.BulkParity

structure CentralNodes where
  t1 : Bool
  t2 : Bool
  t3 : Bool
  deriving DecidableEq, Repr

def centralBoundary (t : CentralNodes) : InternalBits :=
  ⟨t.t1,t.t2,t.t3,t.t1 ^^ t.t2,t.t1 ^^ t.t3,t.t2 ^^ t.t3⟩

def triangleSigns (n : InternalBits) : Prop :=
  ((n.n12 ^^ n.n13) ^^ n.n23)=false ∧
  ((n.n02 ^^ n.n03) ^^ n.n23)=false ∧
  ((n.n01 ^^ n.n03) ^^ n.n13)=false ∧
  ((n.n01 ^^ n.n02) ^^ n.n12)=false

def squareSigns (n : InternalBits) : Prop :=
  (((n.n02 ^^ n.n03) ^^ n.n12) ^^ n.n13)=false ∧
  (((n.n01 ^^ n.n03) ^^ n.n12) ^^ n.n23)=false ∧
  (((n.n01 ^^ n.n02) ^^ n.n13) ^^ n.n23)=false

instance (n : InternalBits) : Decidable (triangleSigns n) := by unfold triangleSigns;infer_instance
instance (n : InternalBits) : Decidable (squareSigns n) := by unfold squareSigns;infer_instance

def centralRead (n : InternalBits) : CentralNodes := ⟨n.n01,n.n02,n.n03⟩

theorem central_read_back (t : CentralNodes) : centralRead (centralBoundary t)=t := by
  cases t;rfl

theorem central_triangle (t : CentralNodes) : triangleSigns (centralBoundary t) := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> decide

theorem central_square (t : CentralNodes) : squareSigns (centralBoundary t) := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> decide

theorem triangle_central (n : InternalBits) (h : triangleSigns n) :
    centralBoundary (centralRead n)=n := by
  obtain ⟨a,b,c,u,v,w⟩ := n
  unfold triangleSigns at h
  dsimp only at h
  obtain ⟨_,h23,h13,h12⟩ := h
  have U := (xor_solve (a ^^ b) u false).mp h12
  have V := (xor_solve (a ^^ c) v false).mp h13
  have W := (xor_solve (b ^^ c) w false).mp h23
  simp only [Bool.xor_false] at U V W
  change InternalBits.mk a b c (a ^^ b) (a ^^ c) (b ^^ c)=InternalBits.mk a b c u v w
  rw [←U,←V,←W]

theorem central_phase_classification (n : InternalBits) :
    triangleSigns n ∧ squareSigns n ↔
    ∃ t : CentralNodes,centralBoundary t=n ∧
      ∀ u : CentralNodes,centralBoundary u=n→u=t := by
  constructor
  · rintro ⟨h,_⟩
    refine ⟨centralRead n,triangle_central n h,?_⟩
    intro u hu;rw [←hu,central_read_back]
  · rintro ⟨t,rfl,_⟩
    exact ⟨central_triangle t,central_square t⟩

def centralNodeChoices : List CentralNodes :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
def centralPhasePatterns : List InternalBits := centralNodeChoices.map centralBoundary

theorem central_eight : centralPhasePatterns.length=8 ∧ centralPhasePatterns.Nodup := by decide

theorem exactly_central_patterns (n : InternalBits) :
    n∈centralPhasePatterns ↔ triangleSigns n ∧ squareSigns n := by
  constructor
  · intro h
    have H := List.mem_map.mp h
    obtain ⟨t,_,rfl⟩ := H
    exact ⟨central_triangle t,central_square t⟩
  · intro h
    refine List.mem_map.mpr ⟨centralRead n,?_,triangle_central n h.1⟩
    generalize centralRead n=t
    obtain ⟨a,b,c⟩ := t
    cases a <;> cases b <;> cases c <;> decide

#print axioms central_phase_classification
#print axioms central_eight
#print axioms exactly_central_patterns
end LQG.SpinFoam.BulkParity
