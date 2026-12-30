import Lean
namespace LQG.SpinFoam.ResolvedReggeFace
open Lean.Grind
variable {K : Type} [CommRing K]
structure Ray (K : Type) where
  t : K
  x : K
def q (v : Ray K) : K := v.x^2-v.t^2
def sub (v w : Ray K) : Ray K := ⟨v.t-w.t,v.x-w.x⟩
def det (v w : Ray K) : K := v.t*w.x-v.x*w.t
def w₀ (s c : K) : Ray K := ⟨-s,c⟩
def w₁ (s c : K) : Ray K := ⟨2*s,2*c⟩
def w₂ (s c : K) : Ray K := ⟨s,-c⟩
def w₃ (s c : K) : Ray K := ⟨-2*s,-2*c⟩
theorem boundaryEdges (s c : K) (hc : c^2=1+s^2) :
 q (sub (w₁ s c) (w₀ s c))=1-8*s^2 ∧
 q (sub (w₂ s c) (w₁ s c))=9+8*s^2 ∧
 q (sub (w₃ s c) (w₂ s c))=1-8*s^2 ∧
 q (sub (w₀ s c) (w₃ s c))=9+8*s^2 := by
 refine ⟨?_,?_,?_,?_⟩ <;> simp only [q,sub,w₀,w₁,w₂,w₃] <;> grind only
theorem orientedFan (s c : K) :
 det (w₀ s c) (w₁ s c)= -4*s*c ∧ det (w₁ s c) (w₂ s c)= -4*s*c ∧
 det (w₂ s c) (w₃ s c)= -4*s*c ∧ det (w₃ s c) (w₀ s c)= -4*s*c := by
 refine ⟨?_,?_,?_,?_⟩ <;> simp only [det,w₀,w₁,w₂,w₃] <;> grind only
theorem minMinor (s c : K) (hc : c^2=1+s^2) :
 1-8*s^2-(4*s*c)^2=1-24*s^2-16*s^4 := by
 have e := congrArg (fun v : K => 16*s^2*v) hc
 grind only
theorem minorReserve (u : K) :
 10000*(1-24*u-16*u^2)=7584+(1-100*u)*(2416+1600*u) := by grind only
theorem heightVariation (p q b c delta : Int) (e : p+q=b+c) (h : b≤delta) (i : c≤delta) :
 p+q+b+c≤4*delta := by omega
theorem polarLeak (j k : K) : (j+1)^2-(j-k)^2=(k+1)*(2*j+1-k) := by grind only
theorem fourDetuning (d e : K) : d^2+(-d)^2+d^2+(-d+e)^2=4*d^2-2*d*e+e^2 := by grind only
#print axioms boundaryEdges
#print axioms minMinor
end LQG.SpinFoam.ResolvedReggeFace
