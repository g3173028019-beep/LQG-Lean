import Lean

/- Exact fractional tree cover and spin-power bookkeeping in the
   ordinary nine-macro-edge Lorentzian vertex; no integral axioms. -/
namespace LQG.SpinFoam.FullMiddleAbsoluteMass

def edge (i j : Nat) := 5*min i j+max i j
def macros := [edge 0 1,edge 0 2,edge 0 3,edge 0 4,edge 1 2,
               edge 1 3,edge 1 4,edge 2 3,edge 2 4]
def orderings : List (List Nat) :=
    [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def orbit (p : List Nat) : List (List Nat) :=
  let e := fun (i j : Nat) => edge (p[i]?.getD 0) (p[j]?.getD 0)
  let t := [e 0 1,e 0 3,e 2 3,e 1 4]
  let u := [e 0 1,e 1 2,e 0 3,e 2 4]
  [t,t,u]
def cover := orderings.flatMap fun c => orbit (c++[3,4]) ++ orbit (c++[4,3])

def extend (t seen : List Nat) := (List.range 5).filter fun v =>
    seen.contains v || seen.any fun w => t.contains (edge v w)
def spans (t : List Nat) :=
  let s := extend t [0]
  let s := extend t s
  let s := extend t s
  let s := extend t s
  s.length==5 && t.length==4 && t.all fun e => macros.contains e

set_option maxRecDepth 4096 in
theorem exactCover :
    cover.length=36 ∧ cover.all spans=true ∧
    macros.all (fun e => (cover.filter (fun t => t.contains e)).length==16)=true := by decide

theorem fractionalMargin : (36:Nat)*4=9*16 ∧ 36-2*16=4 := by decide

/-- Independently paying the two spin-frame resolutions at each of
    four tree bonds costs J^-8. The five normalized intertwiners
    restore J^(5/2), leaving exponent -11/2. -/
theorem exponent : (2:Nat)*4*2-5=11 ∧ 13-2=11 ∧ 2*299+2*11=4*155 := by decide

#print axioms exactCover
end LQG.SpinFoam.FullMiddleAbsoluteMass
