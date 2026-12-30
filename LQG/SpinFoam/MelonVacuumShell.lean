import LQG.SpinFoam.MelonVacuumCutCoordinates

/-! Exact total-spin shell coordinates of vacuum-exterior six-spin
labels. A singleton cut crosses three edges, while a 2+2 cut crosses
four. In the unique normalized chart, the shell is 3A+4B=S with
four nonnegative singleton weights summing to A and three pair weights
summing to B and having at least one zero. The latter is exactly the
integer perimeter of a triangle: one state at B=0 and 3B states for
B>0, with no overlapping corners. The four-singleton weights are
equivalent to choosing three separator positions from A+3. -/
namespace LQG.SpinFoam.BulkParity

def totalLabel (n : Labels) : Nat := n.l01+n.l02+n.l03+n.l12+n.l13+n.l23

def singles (c : CutCoordinates) : Nat := c.a0+c.a1+c.a2+c.a3
def pairs (c : CutCoordinates) : Nat := c.b01+c.b02+c.b03

theorem shell_grade (c : CutCoordinates) :
    totalLabel (melonLabel c) = 3*singles c+4*pairs c := by
  unfold totalLabel melonLabel opposite cutEncode singles pairs
  dsimp only
  omega

structure PairWeights where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def pairTotal (p : PairWeights) : Nat := p.x+p.y+p.z
def onBoundary (p : PairWeights) : Prop := p.x=0 ∨ p.y=0 ∨ p.z=0

def pairChart (B : Nat) (face : Fin 3) (t : Fin B) : PairWeights :=
  if face.val=0 then ⟨0,t.val+1,B-(t.val+1)⟩
  else if face.val=1 then ⟨B-(t.val+1),0,t.val+1⟩
  else ⟨t.val+1,B-(t.val+1),0⟩

theorem pair_chart_valid (B : Nat) (s : Fin 3) (t : Fin B) :
    pairTotal (pairChart B s t) = B ∧ onBoundary (pairChart B s t) := by
  have ht := t.isLt
  by_cases h0 : s.val=0
  · simp [pairChart,h0,pairTotal,onBoundary]
    omega
  · by_cases h1 : s.val=1
    · simp [pairChart,h0,h1,pairTotal,onBoundary]
      omega
    · simp [pairChart,h0,h1,pairTotal,onBoundary]
      omega

def pairSector (p : PairWeights) : Fin 3 :=
  if p.x=0 ∧ 0<p.y then 0
  else if p.y=0 ∧ 0<p.z then 1
  else 2

def pairIndex (p : PairWeights) : Nat :=
  if p.x=0 ∧ 0<p.y then p.y-1
  else if p.y=0 ∧ 0<p.z then p.z-1
  else p.x-1

theorem pair_index_lt (p : PairWeights) (B : Nat) (h : pairTotal p=B)
    (hp : onBoundary p) (hb : 0<B) : pairIndex p<B := by
  unfold pairTotal onBoundary at *
  by_cases h0 : p.x=0 ∧ 0<p.y
  · simp [pairIndex,h0]; omega
  · by_cases h1 : p.y=0 ∧ 0<p.z
    · simp [pairIndex,h0,h1]; omega
    · simp [pairIndex,h0,h1]; omega

theorem pair_read_sector (B : Nat) (s : Fin 3) (t : Fin B) :
    pairSector (pairChart B s t) = s := by
  apply Fin.ext
  have ht : 0<t.val+1 := by omega
  by_cases h0 : s.val=0
  · simp [pairChart,pairSector,h0,ht]
  · by_cases h1 : s.val=1
    · simp [pairChart,pairSector,h0,h1,ht]
    · have h2 : s.val=2 := by omega
      simp [pairChart,pairSector,h0,h1,h2,Nat.ne_of_gt ht]

theorem pair_read_index (B : Nat) (s : Fin 3) (t : Fin B) :
    pairIndex (pairChart B s t)=t.val := by
  have ht : 0<t.val+1 := by omega
  by_cases h0 : s.val=0
  · simp [pairChart,pairIndex,h0,ht]
  · by_cases h1 : s.val=1
    · simp [pairChart,pairIndex,h0,h1,ht]
    · simp [pairChart,pairIndex,h0,h1,Nat.ne_of_gt ht]

theorem pair_read_all (p : PairWeights) (B : Nat) (h : pairTotal p=B)
    (hp : onBoundary p) (hb : 0<B) :
    pairChart B (pairSector p) ⟨pairIndex p, pair_index_lt p B h hp hb⟩ = p := by
  cases p with
  | mk x y z =>
    unfold pairTotal onBoundary at *
    dsimp only at h hp
    by_cases h0 : x=0 ∧ 0<y
    · simp [pairSector,pairIndex,pairChart,h0]
      congr 1 <;> omega
    · by_cases h1 : y=0 ∧ 0<z
      · simp [pairSector,pairIndex,pairChart,h0,h1]
        congr 1 <;> omega
      · simp [pairSector,pairIndex,pairChart,h0,h1]
        congr 1 <;> omega

theorem pair_chart_unique (p : PairWeights) (B : Nat) (h : pairTotal p=B)
    (hp : onBoundary p) (hb : 0<B) :
    ∃ s : Fin 3, ∃ t : Fin B, pairChart B s t=p ∧
      ∀ s' : Fin 3, ∀ t' : Fin B, pairChart B s' t'=p → s'=s ∧ t'=t := by
  refine ⟨pairSector p,⟨pairIndex p,pair_index_lt p B h hp hb⟩,pair_read_all p B h hp hb,?_⟩
  intro s t he
  constructor
  · rw [←he,pair_read_sector]
  · apply Fin.ext
    change t.val=pairIndex p
    rw [←he,pair_read_index]

theorem pair_zero (p : PairWeights) (h : pairTotal p=0) : p=⟨0,0,0⟩ := by
  cases p
  unfold pairTotal at h
  dsimp only at h
  congr 1 <;> omega

structure SingletonWeights where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  deriving DecidableEq, Repr

def singleTotal (p : SingletonWeights) := p.a0+p.a1+p.a2+p.a3

structure Separators (A : Nat) where
  x : Nat
  y : Nat
  z : Nat
  hxy : x<y
  hyz : y<z
  hz : z<A+3

def toSeparators (A : Nat) (p : SingletonWeights) (h : singleTotal p=A) : Separators A :=
  ⟨p.a0,p.a0+p.a1+1,p.a0+p.a1+p.a2+2,by omega,by omega,by unfold singleTotal at h;omega⟩

def fromSeparators (A : Nat) (s : Separators A) : SingletonWeights :=
  ⟨s.x,s.y-s.x-1,s.z-s.y-1,A+2-s.z⟩

theorem separator_total (A : Nat) (s : Separators A) :
    singleTotal (fromSeparators A s)=A := by
  have hxy := s.hxy;have hyz := s.hyz;have hz := s.hz
  unfold singleTotal fromSeparators
  dsimp only
  omega

theorem read_separator (A : Nat) (p : SingletonWeights) (h : singleTotal p=A) :
    fromSeparators A (toSeparators A p h)=p := by
  cases p
  unfold singleTotal at h
  dsimp only at h
  simp only [fromSeparators,toSeparators]
  congr 1 <;> omega

theorem write_separator (A : Nat) (s : Separators A) (h : singleTotal (fromSeparators A s)=A) :
    toSeparators A (fromSeparators A s) h=s := by
  cases s
  simp only [fromSeparators,toSeparators]
  congr 1 <;> omega

#print axioms shell_grade
#print axioms pair_chart_unique
#print axioms pair_zero
#print axioms read_separator
#print axioms write_separator
end LQG.SpinFoam.BulkParity
