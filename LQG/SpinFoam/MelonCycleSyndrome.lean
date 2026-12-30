import LQG.SpinFoam.MelonCycleTorsion
import LQG.SpinFoam.MelonCentralPhasePattern

/-! The mod-two phase syndrome is exactly three bits, independently
of the three center-gauge bits. The seven cycle phase tests are the
seven nonzero linear forms on that syndrome. Every nonzero
syndrome makes exactly three cycle tests trivial (a Fano plane
line); four distinct sign-trivial cycle tests already force the
central all-cycle phase pattern. This is not a claim that four
complex phase equations force all others away from the sign locus. -/
namespace LQG.SpinFoam.BulkParity

structure Syndrome where
  s1 : Bool
  s2 : Bool
  s3 : Bool
  deriving DecidableEq, Repr

def noSyndrome : Syndrome := ⟨false,false,false⟩

def readSyndrome (n : InternalBits) : Syndrome :=
  ⟨(n.n02 ^^ n.n03) ^^ n.n23,
   (n.n01 ^^ n.n03) ^^ n.n13,
   (n.n01 ^^ n.n02) ^^ n.n12⟩

def writeSyndrome (g : CentralNodes) (s : Syndrome) : InternalBits :=
  ⟨g.t1,g.t2,g.t3,(g.t1 ^^ g.t2) ^^ s.s3,
   (g.t1 ^^ g.t3) ^^ s.s2,(g.t2 ^^ g.t3) ^^ s.s1⟩

theorem read_write_syndrome (g : CentralNodes) (s : Syndrome) :
    readSyndrome (writeSyndrome g s)=s := by
  cases s
  simp only [readSyndrome,writeSyndrome,xor_cancel_end]

theorem read_write_gauge (g : CentralNodes) (s : Syndrome) :
    centralRead (writeSyndrome g s)=g := by cases g;rfl

theorem write_read_syndrome (n : InternalBits) :
    writeSyndrome (centralRead n) (readSyndrome n)=n := by
  cases n
  simp only [writeSyndrome,centralRead,readSyndrome,xor_cancel_end]

def linearTest (s : Syndrome) (i : Fin 7) : Bool :=
  if i.val=0 then (s.s1 ^^ s.s2) ^^ s.s3
  else if i.val=1 then s.s1
  else if i.val=2 then s.s2
  else if i.val=3 then s.s3
  else if i.val=4 then s.s2 ^^ s.s3
  else if i.val=5 then s.s1 ^^ s.s3
  else s.s1 ^^ s.s2

def actualTest (n : InternalBits) (i : Fin 7) : Bool :=
  if i.val=0 then (n.n12 ^^ n.n13) ^^ n.n23
  else if i.val=1 then (n.n02 ^^ n.n03) ^^ n.n23
  else if i.val=2 then (n.n01 ^^ n.n03) ^^ n.n13
  else if i.val=3 then (n.n01 ^^ n.n02) ^^ n.n12
  else if i.val=4 then ((n.n02 ^^ n.n03) ^^ n.n12) ^^ n.n13
  else if i.val=5 then ((n.n01 ^^ n.n03) ^^ n.n12) ^^ n.n23
  else ((n.n01 ^^ n.n02) ^^ n.n13) ^^ n.n23

theorem test_syndrome (n : InternalBits) (i : Fin 7) :
    actualTest n i=linearTest (readSyndrome n) i := by
  obtain ⟨a,b,c,d,e,f⟩ := n
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def cycleIndices : List (Fin 7) := [0,1,2,3,4,5,6]
theorem cycle_indices_all (i : Fin 7) : i∈cycleIndices := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def zeroTests (s : Syndrome) : List (Fin 7) := cycleIndices.filter (fun i=>!(linearTest s i))

theorem zeroTests_count (s : Syndrome) : (zeroTests s).length = if s=noSyndrome then 7 else 3 := by
  obtain ⟨a,b,c⟩:=s
  cases a <;> cases b <;> cases c <;> decide

theorem mem_zeroTest (s : Syndrome) (i : Fin 7) :
    i∈zeroTests s ↔ linearTest s i=false := by
  simp [zeroTests,cycle_indices_all]

theorem four_sign_tests_force_zero (s : Syndrome) (L : List (Fin 7))
    (hL : L.Nodup) (length : 4≤L.length) (hs : ∀i∈L,linearTest s i=false) :
    s=noSyndrome := by
  by_cases h : s=noSyndrome
  · exact h
  · have len : (zeroTests s).length=3 := by rw [zeroTests_count,ite_eq_right h]
    have sub : L ⊆ zeroTests s := fun {i} hi=>(mem_zeroTest s i).mpr (hs i hi)
    have H := List.Nodup.length_le_of_subset hL sub
    omega

theorem four_actual_sign_cycles (n : InternalBits) (L : List (Fin 7))
    (hL : L.Nodup) (length : 4≤L.length) (hs : ∀i∈L,actualTest n i=false) :
    n=centralBoundary (centralRead n) := by
  have H := four_sign_tests_force_zero (readSyndrome n) L hL length (fun i hi=>by
    rw [←test_syndrome];exact hs i hi)
  have E := write_read_syndrome n
  rw [H] at E
  simpa [writeSyndrome,noSyndrome,centralBoundary] using E.symm

#print axioms read_write_syndrome
#print axioms write_read_syndrome
#print axioms test_syndrome
#print axioms zeroTests_count
#print axioms four_actual_sign_cycles
end LQG.SpinFoam.BulkParity
