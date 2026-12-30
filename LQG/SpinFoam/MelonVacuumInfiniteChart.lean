import LQG.SpinFoam.MelonVacuumShell

/-! Three disjoint unbounded sectors plus the apex for the nonnegative
normalized pair-cut cone. This coordinate map is a genuine bijection:
it permits independent geometric-series resummation of the *counting*
measure of vacuum-exterior spin support, as distinct from the EPRL
weighted state sum. -/
namespace LQG.SpinFoam.BulkParity

abbrev PairChart := Option (Fin 3 × Nat × Nat)

def pairsFromChart : PairChart → PairWeights
  | none => ⟨0,0,0⟩
  | some (s,x,y) => if s.val=0 then ⟨0,x+1,y⟩
                  else if s.val=1 then ⟨y,0,x+1⟩
                  else ⟨x+1,y,0⟩

def chartFromPairs (p : PairWeights) : PairChart :=
  if p.x=0 ∧ 0<p.y then some (0,p.y-1,p.z)
  else if p.y=0 ∧ 0<p.z then some (1,p.z-1,p.x)
  else if p.z=0 ∧ 0<p.x then some (2,p.x-1,p.y)
  else none

theorem chart_on_boundary (s : PairChart) : onBoundary (pairsFromChart s) := by
  cases s with
  | none => simp [pairsFromChart,onBoundary]
  | some a =>
    obtain ⟨i,x,y⟩ := a
    by_cases h0 : i.val=0
    · simp [pairsFromChart,h0,onBoundary]
    · by_cases h1 : i.val=1
      · simp [pairsFromChart,h0,h1,onBoundary]
      · simp [pairsFromChart,h0,h1,onBoundary]

theorem chart_read (s : PairChart) : chartFromPairs (pairsFromChart s)=s := by
  cases s with
  | none => simp [pairsFromChart,chartFromPairs]
  | some a =>
    obtain ⟨i,x,y⟩ := a
    by_cases h0 : i.val=0
    · have E : i=0 := Fin.ext (by simpa using h0)
      simp [pairsFromChart,chartFromPairs,E]
    · by_cases h1 : i.val=1
      · have E : i=1 := Fin.ext (by simpa using h1)
        simp [pairsFromChart,chartFromPairs,E]
      · have E : i=2 := Fin.ext (by omega)
        simp [pairsFromChart,chartFromPairs,E]

theorem chart_write (p : PairWeights) (h : onBoundary p) :
    pairsFromChart (chartFromPairs p)=p := by
  cases p with
  | mk x y z =>
    unfold onBoundary at h
    dsimp only at h
    by_cases h0 : x=0 ∧ 0<y
    · simp [chartFromPairs,pairsFromChart,h0]
      congr 1 <;> omega
    · by_cases h1 : y=0 ∧ 0<z
      · simp [chartFromPairs,pairsFromChart,h0,h1]
        congr 1 <;> omega
      · by_cases h2 : z=0 ∧ 0<x
        · simp [chartFromPairs,pairsFromChart,h0,h1,h2]
          congr 1 <;> omega
        · simp [chartFromPairs,pairsFromChart,h0,h1,h2]
          congr 1 <;> omega

theorem chart_weight (s : Fin 3) (x y : Nat) :
    pairTotal (pairsFromChart (some (s,x,y))) = x+y+1 := by
  by_cases h0 : s.val=0
  · simp [pairsFromChart,pairTotal,h0]
    omega
  · by_cases h1 : s.val=1
    · simp [pairsFromChart,pairTotal,h0,h1];omega
    · simp [pairsFromChart,pairTotal,h0,h1];omega

def composeCuts (a : SingletonWeights) (p : PairWeights) : CutCoordinates :=
  ⟨a.a0,a.a1,a.a2,a.a3,p.x,p.y,p.z⟩

def extractSingletons (c : CutCoordinates) : SingletonWeights :=
  ⟨c.a0,c.a1,c.a2,c.a3⟩

def extractPairs (c : CutCoordinates) : PairWeights :=
  ⟨c.b01,c.b02,c.b03⟩

def CutChart := SingletonWeights × PairChart

def labelFromChart (t : CutChart) : Labels :=
  melonLabel (composeCuts t.1 (pairsFromChart t.2))

def chartFromLabel (n : Labels) : CutChart :=
  let c := cutDecode (opposite n)
  (extractSingletons c,chartFromPairs (extractPairs c))

theorem chart_rank_one (t : CutChart) :
    sewnRank vacuumBoundary (labelFromChart t)=1 := vacuum_rank_one _

theorem label_read (t : CutChart) : chartFromLabel (labelFromChart t)=t := by
  obtain ⟨a,p⟩ := t
  unfold chartFromLabel labelFromChart melonLabel
  rw [opposite_involution,recover_cut_coordinates]
  · change (a,chartFromPairs (pairsFromChart p))=(a,p)
    rw [chart_read]
  · exact chart_on_boundary p

theorem label_write (n : Labels) (h : sewnRank vacuumBoundary n=1) :
    labelFromChart (chartFromLabel n)=n := by
  have hn := (vacuum_face_support n).mp h
  let c := cutDecode (opposite n)
  have hc : normalized c := decode_normalized _
  have E : melonLabel c=n := by
    unfold melonLabel c
    rw [recover_distance_labels _ hn,opposite_involution]
  unfold labelFromChart chartFromLabel
  dsimp only
  change melonLabel (composeCuts (extractSingletons c) (pairsFromChart (chartFromPairs (extractPairs c))))=n
  have hP : onBoundary (extractPairs c) := hc
  rw [chart_write _ hP]
  have R : composeCuts (extractSingletons c) (extractPairs c)=c := by cases c;rfl
  rw [R,E]

theorem grade_zero_pair (a : SingletonWeights) :
    totalLabel (labelFromChart (a,none))=3*singleTotal a := by
  unfold labelFromChart
  rw [shell_grade]
  rfl

theorem grade_positive_pair (a : SingletonWeights) (s : Fin 3) (x y : Nat) :
    totalLabel (labelFromChart (a,some (s,x,y))) =
      3*singleTotal a+4*(x+y+1) := by
  unfold labelFromChart
  rw [shell_grade]
  change 3*singleTotal a+4*pairTotal (pairsFromChart (some (s,x,y)))=_
  rw [chart_weight]

#print axioms chart_read
#print axioms chart_write
#print axioms label_read
#print axioms label_write
#print axioms grade_zero_pair
#print axioms grade_positive_pair
end LQG.SpinFoam.BulkParity
