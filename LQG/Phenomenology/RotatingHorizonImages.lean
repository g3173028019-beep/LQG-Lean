import LQG.Phenomenology.RotatingHorizonMultiplicity

/-! # Two-wall image estimates for a near-saturated rotating horizon
When angular charge approaches the quantum group level, replacing SU(2)_k
by ordinary SU(2) is not uniformly accurate. This gives two actual
image bounds by induction on the finite fusion graph, without ignoring
its spin-zero wall. If the second image is outside kinematic reach, the
one-reflection formula is exact even when the level is already active. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
noncomputable section

def reflected (k j:ℕ):ℕ:=2*(k+1)-j
def translated (k j:ℕ):ℕ:=2*(k+2)+j

theorem images (k n:ℕ):∀j:ℕ,j≤k+1→
    ordinary n j ≤ channels k n j+ordinary n (reflected k j) ∧
    channels k n j+ordinary n (reflected k j) ≤ ordinary n j+ordinary n (translated k j):=by
  induction n with
  | zero=>
    intro j hj
    have hre:reflected k j≠0:=by unfold reflected;omega
    simp [ordinary,channels,hre]
  | succ n ih=>
    intro j hj
    by_cases htop:j=k+1
    · subst j
      rw [beyond_level (by omega),zero_add,show reflected k (k+1)=k+1 by unfold reflected;omega]
      omega
    · cases j with
      | zero=>
        have H:=ih 1 (by omega)
        have hr:ordinary (n+1) (reflected k 0)=ordinary n (reflected k 1)+ordinary n (2*k+3):=by
          rw [show reflected k 0=(reflected k 1)+1 by unfold reflected;omega,ordinary,show reflected k 1+2=2*k+3 by unfold reflected;omega]
        have ht:ordinary (n+1) (translated k 0)=ordinary n (2*k+3)+ordinary n (translated k 1):=by
          rw [show translated k 0=(2*k+3)+1 by unfold translated;omega,ordinary,show (2*k+3)+2=translated k 1 by unfold translated;omega]
        rw [hr,ht];simp only [channels,ordinary];omega
      | succ j=>
        have Hl:=ih j (by omega);have Hu:=ih (j+2) (by omega)
        have hr:ordinary (n+1) (reflected k (j+1))=ordinary n (reflected k (j+2))+ordinary n (reflected k j):=by
          rw [show reflected k (j+1)=reflected k (j+2)+1 by unfold reflected;omega,ordinary,
            show reflected k (j+2)+2=reflected k j by unfold reflected;omega]
        have ht:ordinary (n+1) (translated k (j+1))=ordinary n (translated k j)+ordinary n (translated k (j+2)):=by
          rw [show translated k (j+1)=translated k j+1 by unfold translated;omega,ordinary,
            show translated k j+2=translated k (j+2) by unfold translated;omega]
        rw [hr,ht];simp only [ordinary,channels,ite_eq_left (show j+1≤k by omega)];omega

theorem single_image_exact {k n j:ℕ}(hk:1≤k)(hj:j≤k)(h:n<translated k j):
    states k n j+ordinary n (reflected k j)=ordinary n j:=by
  have H:=images k n j (by omega);rw [ordinary_unreachable h,Nat.add_zero] at H
  rw [exact_channels hk hj];exact le_antisymm H.2 H.1

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.images
#print axioms LQG.Phenomenology.Horizon.Rotation.single_image_exact
