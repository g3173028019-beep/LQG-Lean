import LQG.Canonical.CubicDustMaterialTotalOnly

namespace LQG.Canonical.CubicDustNonlinearMaterial
open CubicDustMaterialTotalOnly

structure Tap where
  pos : Pt
  wt : Int

def subP (a b : Pt) : Pt := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def minusP (a : Pt) : Pt := ⟨-a.x,-a.y,-a.z⟩

/-- Collect all relative displacements for bil(A, translate(r) B).
The table is constructed from the original oriented bare clover words,
not from a Fourier ansatz. -/
def tapList (a b : List Field) : List Tap :=
  a.flatMap fun x => (clover x.pos x.row).flatMap fun e =>
    b.flatMap fun y => if y.row=e.axis ∧ y.comp=x.comp then
      [⟨subP e.pos y.pos,-x.wt*e.sign*y.wt⟩,
       ⟨subP (hop e.pos e.axis 1) y.pos,-x.wt*e.sign*y.wt⟩] else []

def zeroP : Pt := ⟨0,0,0⟩
def bare : List Tap :=
  tapList U (D zeroP) ++ (tapList (D zeroP) U).map (fun h => ⟨minusP h.pos,h.wt⟩)

def xTap : List (Int × Int) :=
  [(-3,-1),(-2,-4),(-1,-5),(1,5),(2,4),(3,1)]
def yzTap : List (Int × Int × Int) :=
  [(0,-2,-1),(0,-1,-4),(0,1,4),(0,2,1),
   (-1,-1,-1),(-1,1,1),(1,-1,-1),(1,1,1)]

def factored : List Tap :=
  xTap.flatMap fun x => yzTap.map fun yz => ⟨⟨x.1,yz.1,yz.2.1⟩,x.2*yz.2.2⟩

def radiusOK (p : Pt) : Bool :=
  p.x.natAbs≤3 && p.y.natAbs≤3 && p.z.natAbs≤3

/-- Distinct offsets in the complete range have distinct base-7
indices. Base 4096 exceeds the total absolute difference coefficient,
so packed equality has no cancellation between different offsets. -/
def code (p : Pt) : Nat :=
  (p.x+3).toNat+7*(p.y+3).toNat+49*(p.z+3).toNat
def packedTap (p : List Tap) : Int :=
  (p.map fun h => h.wt*(Int.ofNat (1 <<< (12*code h.pos)))).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2200000 in
theorem everyBareOffset :
    bare.length=1536 ∧ factored.length=48 ∧
    (bare++factored).all (fun h => radiusOK h.pos)=true ∧
    ((bare++factored).map (fun h => h.wt.natAbs)).sum=2328 ∧
    packedTap bare=packedTap factored := by decide

/-- 5 sin x+4 sin 2x+sin 3x and the yz stencil have the factors
needed to identify the entire nonzero Fourier carrier. -/
theorem axialFactor (s c : Rat) :
    5*s+4*(2*s*c)+s*(4*c*c-1)=4*s*(1+c)^2 := by grind

theorem transverseFactor (s cy cz : Rat) :
    4*s+2*cy*s+2*cz*s=2*s*(2+cy+cz) := by grind

/-- Odd signs of Σ are harmless in the Gaussian contraction of entrywise
powers: the row variance is the same at every material site. -/
theorem signedRow (s x : Rat) (hs : s*s=1) (m : Nat) :
    (s*x)^2=x*x := by grind

end LQG.Canonical.CubicDustNonlinearMaterial
