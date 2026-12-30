import Std
namespace LQG.Geometry.CubicalWeaveWaveNoise
def g (a i : Nat) : Int := if i = 2*a then 1 else if i = 2*a+1 then -1 else 0
def b (a c i j : Nat) : Int := g a i*g c j+g c i*g a j
def sq (a c i j : Nat) : Int := ((List.range 6).map (fun k => b a c i k*b a c k j)).sum
theorem shearSquare : ∀a c : Fin 3, a≠c → ∀i j : Fin 6, sq a.val c.val i.val j.val=2*(g a.val i.val*g a.val j.val+g c.val i.val*g c.val j.val) := by decide +kernel
def sm (a i : Nat) : Int := if i=2*a ∨ i=2*a+1 then 1 else 0
def t (c a b i j : Nat) : Int := g c i*(sm a j-sm b j)+(sm a i-sm b i)*g c j
theorem noOrderedCross : ∀a b' c : Fin 3, a≠b' → a≠c → b'≠c → ∀i j : Fin 6, ((List.range 6).map (fun k => b a.val b'.val i.val k*t c.val a.val b'.val k j.val)).sum=0 := by decide +kernel
#print axioms shearSquare
#print axioms noOrderedCross
end LQG.Geometry.CubicalWeaveWaveNoise
