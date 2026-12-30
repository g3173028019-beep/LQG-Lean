import LQG.Canonical.VarTetra
import LQG.SpinFoam.TetraAdmissibility

/-! A closed colored embedded graph extending the four-half-spin local
tetrahedral star. The center is joined by straight spokes to all corners;
the complementary graph is the six boundary edges. No graph automorphism
moves the distinguished center or any edge. Barycentric coordinates
separate the interiors of edge segments; no graph symmetry is being
silently quotiented in assigning a single local test. -/
namespace LQG.Canonical.VarTetra.Parent
open Matrix Finset LQG.Geometry.FluxTetrahedron LQG.SpinFoam.Edge
noncomputable section
abbrev P:=Fin 5
def color : P→P→ℕ := ![![0,1,1,1,1],![1,0,11,13,15],![1,11,0,17,19],
  ![1,13,17,0,21],![1,15,19,21,0]]
theorem simple : (∀i j:P,color i j=color j i) ∧ (∀i j:P,color i j=0 ↔ i=j):=by decide
theorem center_color (i:E):color 0 i.succ=1:=by fin_cases i <;> rfl
def weight (i:P):ℕ:=∑j,color i j
theorem distinct_weights:Function.Injective weight:=by decide
theorem asymmetric (σ:Equiv.Perm P) (h:∀i j,color (σ i) (σ j)=color i j):
    σ=Equiv.refl P:=by
  apply Equiv.ext;intro i;apply distinct_weights
  calc
    ∑j,color (σ i) j=∑j,color (σ i) (σ j):=(Equiv.sum_comp σ (color (σ i))).symm
    _=∑j,color i j:=by simp_rw [h]

def colors (i:P):Spins:=fun j=>color i (i.succAbove j)
theorem accepted (i:P):0<Module.finrank ℂ (intertwinerSpace (colors i)):=by
  apply (nonzero_intertwiner_iff _).2
  unfold fourAdmissible;fin_cases i <;> decide

def interp (s:ℝ) (a b:V):V:=(1-s) •a+s •b
def bary (x:V) (a:E):ℝ:=(1+3*(x ⬝ᵥ edge a))/4
theorem bary_corner (i a:E):bary (edge i) a=if i=a then 1 else 0:=by
  simp only [bary,inner];split_ifs <;> norm_num
theorem bary_center (a:E):bary 0 a=1/4:=by simp [bary]
theorem bary_interp (s:ℝ) (a b:V) (i:E):
    bary (interp s a b) i=(1-s)*bary a i+s*bary b i:=by
  simp [bary,interp,add_dotProduct,smul_dotProduct];ring
theorem spoke_coord (s:ℝ) (i a:E):
    bary (interp s 0 (edge i)) a=(1-s)/4+if i=a then s else 0:=by
  rw [bary_interp,bary_center,bary_corner];split_ifs <;> ring
theorem rim_coord (s:ℝ) (i j a:E):bary (interp s (edge i) (edge j)) a=
    (if i=a then 1-s else 0)+(if j=a then s else 0):=by
  rw [bary_interp,bary_corner,bary_corner];split_ifs <;> ring
theorem spoke_positive {s:ℝ} (hs:0<s) (hS:s<1) (i a:E):0<bary (interp s 0 (edge i)) a:=by
  rw [spoke_coord];split_ifs <;> linarith
theorem spoke_max {s:ℝ} (hs:0<s) {i a:E} (h:i≠a):
    bary (interp s 0 (edge i)) a<bary (interp s 0 (edge i)) i:=by
  rw [spoke_coord,spoke_coord,if_neg h,if_pos rfl];linarith
theorem spokes_disjoint {s t:ℝ} (hs:0<s) (ht:0<t) {i j:E} (h:i≠j):
    interp s 0 (edge i)≠interp t 0 (edge j):=by
  intro bad
  have h₁:=spoke_max hs h;have h₂:=spoke_max ht h.symm
  rw [bad] at h₁;exact (not_lt_of_ge h₁.le) h₂
theorem rim_support {s:ℝ} (hs:0<s) (hS:s<1) (i j a:E):
    0<bary (interp s (edge i) (edge j)) a ↔ i=a ∨ j=a:=by
  rw [rim_coord];split_ifs <;> simp_all <;> linarith
theorem spoke_rim_disjoint {s t:ℝ} (hs:0<s) (hS:s<1) (i j k:E):
    interp s 0 (edge i)≠interp t (edge j) (edge k):=by
  have ex:∀j k:E,∃a:E,j≠a ∧ k≠a:=by decide
  obtain ⟨a,ha,hb⟩:=ex j k;intro bad
  have hc:=spoke_positive hs hS i a;rw [bad,rim_coord,if_neg ha,if_neg hb] at hc
  linarith
theorem rim_intersection {s t:ℝ} (hs:0<s) (hS:s<1) (ht:0<t) (hT:t<1)
    {i j k l:E} (hx:interp s (edge i) (edge j)=interp t (edge k) (edge l)):
    ({i,j}:Set E)={k,l}:=by
  ext a
  have h:(i=a ∨ j=a) ↔ (k=a ∨ l=a):=by
    rw [←rim_support hs hS,←rim_support ht hT,hx]
  simpa [eq_comm] using h

#print axioms asymmetric
#print axioms accepted
#print axioms spoke_rim_disjoint
#print axioms rim_intersection
end
end LQG.Canonical.VarTetra.Parent
