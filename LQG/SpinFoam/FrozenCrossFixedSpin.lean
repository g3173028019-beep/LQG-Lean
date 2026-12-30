import Std.Tactic

/-! Genuine two-crossed local maps at fixed low spin and increasing
equatorial spin. This leaf certifies the real five-site domination
graph and dimension powers of the analytic positive Gram theorem. -/
namespace LQG.SpinFoam.FrozenCrossFixedSpin

/-- Doubled weights on the true five-cell-site graph:
o=0,A=1,B=2,D=3,E=4. The high-projection root spokes are
weighted 1/2; the seven low-sector physical links retain weight one. -/
def edges : List (Nat × Nat × Nat) :=
  [(0,1,1),(0,2,1),(0,3,2),(0,4,2),(1,3,2),(1,4,2),
   (2,3,2),(2,4,2),(3,4,2)]

def cut (s:Nat):Nat :=
  edges.foldl (fun n (e:Nat × Nat × Nat) =>
    if s.testBit e.1 != s.testBit e.2.1 then n+e.2.2 else n) 0

/-- Every proper nonempty cut has real exponent at least 5/2 > 2. -/
theorem all_cuts : ((List.range 30).map (fun s=>cut (s+1))).all
    (fun w=>5≤w) = true := by decide

theorem sharp_single_site : cut 2=5 ∧ cut 4=5 := by decide

theorem crossing_scale : (2+2+1:Nat)=5 := by decide

#print axioms all_cuts
#print axioms sharp_single_site
end LQG.SpinFoam.FrozenCrossFixedSpin
