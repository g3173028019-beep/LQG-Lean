import LQG.Canonical.VarParentGraph
import LQG.Geometry.GraphVertexFlags

/-! The previously embedded asymmetric K₅ graph as an actual directed
ten-link SU₂ holonomy graph. Its flags are bijectively identified with
the four neighbors used in the local magnetic/intertwiner calculations.
Spokes are outgoing at the marked center, and no incoming spectator leg
is silently treated as an outgoing representation. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset LQG.Geometry.GraphVertexFlags LQG.Geometry.ActualAL
abbrev Links:=Fin 10
def Γ:LQG.Kinematics.Graph P Links:=⟨![0,0,0,0,1,1,1,2,2,3],![1,2,3,4,2,3,4,3,4,4]⟩
def spin (e:Links):ℕ:=color (Γ.source e) (Γ.target e)
def raw (v:P) (j:E):Links⊕Links:=
  ![![.inl 0,.inl 1,.inl 2,.inl 3],![.inr 0,.inl 4,.inl 5,.inl 6],
    ![.inr 1,.inr 4,.inl 7,.inl 8],![.inr 2,.inr 5,.inr 7,.inl 9],
    ![.inr 3,.inr 6,.inr 8,.inr 9]] v j
theorem indexing:∀v j,node Γ (raw v j)=v:=by decide
def flag (v:P) (i:E):Flag Γ v:=⟨raw v i,indexing v i⟩
theorem fin_bijection (v:P):Function.Bijective (flag v):=by
  have hi:∀v:P,∀i j:E,raw v i=raw v j→i=j:=by decide
  have hs:∀v:P,∀p:Links⊕Links,node Γ p=v→∃i:E,raw v i=p:=by decide
  exact ⟨fun i j h=>hi v i j (congrArg Subtype.val h),
    fun f=>by obtain ⟨i,h⟩:=hs v f.val f.property;exact ⟨i,Subtype.ext h⟩⟩
def ordering (v:P):E≃Flag Γ v:=Equiv.ofBijective (flag v) (fin_bijection v)
def localColors (v:P):E→ℕ:=fun j=>labels Γ spin v (ordering v j)
theorem colors_exact (v:P):localColors v=colors v:=by
  have all:∀v:P,∀j:E,flagSpin spin (raw v j)=colors v j:=by decide
  exact funext (all v)
def internal (v:P):SpinBasis (localColors v) ≃ LocalBasis Γ spin v:=
  Equiv.piCongrLeft (fun t=>Fin (labels Γ spin v t+1)) (ordering v)
theorem read_internal (v:P) (b:LocalBasis Γ spin v) (i:E):
    (internal v).symm b i=b (ordering v i):=rfl
theorem marked_out (i:E):incoming Γ (0:P) (ordering 0 i)=false:=by
  have h:∀i:E,flagIn (raw 0 i)=false:=by decide
  exact h i
theorem positive_rank (v:P):0<Module.finrank ℂ (LQG.SpinFoam.Edge.intertwinerSpace (localColors v)):=by
  rw [colors_exact];exact accepted v
#print axioms fin_bijection
#print axioms colors_exact
#print axioms positive_rank
end
end LQG.Canonical.VarTetra.Parent.K5
