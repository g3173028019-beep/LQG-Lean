import LQG.Kinematics.MovingCutSpinNetworkFibers
/-! Removing spin-zero edges before support grading, with proof that
neither the actual network function nor the true vertex-Haar projection
changes. Hence an arbitrary color table on any finite embedded network
is a genuine vector inside one of the previously graded fibers. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set Filter MeasureTheory Spin
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable {E:Type} [Fintype E] {m:ℕ}
def live (n:E→ℕ):Finset E:=Finset.univ.filter (fun e=>n e≠0)
abbrev Chosen (n:E→ℕ):=Fin (Fintype.card (live n))
def select (n:E→ℕ) (i:Chosen n):E:=((Fintype.equivFin (live n)).symm i).val
theorem select_inj (n:E→ℕ):Function.Injective (select n):=Subtype.val_injective.comp (Fintype.equivFin (live n)).symm.injective
theorem selected (n:E→ℕ) (i:Chosen n):n (select n i)≠0:=(Finset.mem_filter.mp ((Fintype.equivFin (live n)).symm i).property).2
def trimmed (Γ:Graph (Fin m) E) (n:E→ℕ):Graph (Fin m) (Chosen n):=⟨Γ.source ∘ select n,Γ.target ∘ select n⟩
theorem prune_raw (n:E→ℕ) (p:Spin.Indices n) (a:E→SU2):
    Spin.net n p a=Spin.net (n ∘ select n) (fun j=>p (select n j)) (a ∘ select n):=by
  let f:=fun e=>Spin.D (n e) (a e) (p e).1 (p e).2
  have all:(∏e∈live n,f e)=∏e,f e:=by
    apply Finset.prod_subset (Finset.subset_univ _);intro e _ away
    have z:n e=0:=by by_contra ne;exact away (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    exact Surface.scalar_spin_zero (Block.labels n p e) z (a e)
  have re:(∏j:Chosen n,f (select n j))=∏j:live n,f j.val:=Equiv.prod_comp (Fintype.equivFin (live n)).symm (fun j=>f j.val)
  change (∏e,f e)=∏j:Chosen n,f (select n j)
  rw [re,Finset.prod_coe_sort,all]
theorem prune_projected (Γ:Graph (Fin m) E) (n:E→ℕ) (p:Spin.Indices n) (a:E→SU2):
    Γ.gaussMean (Spin.net n p) a=(trimmed Γ n).gaussMean (Spin.net (n ∘ select n) (fun j=>p (select n j))) (a ∘ select n):=by
  change (∫g,Spin.net n p (Γ.gauge g a) ∂graphHaar (Fin m))=_
  apply integral_congr_ae;filter_upwards with g;exact prune_raw n p _
def restrictVertices (Γ:Graph (Fin m) E) (ρ:Fin m→Point) (w:E→List Piece) (n:E→ℕ) (p:Spin.Indices n)
    (route:∀i,Runs (w i) (ρ (Γ.source i)) (ρ (Γ.target i))) (hw:Embedded w):Net where
  nv:=m
  ne:=Fintype.card (live n)
  Γ:=trimmed Γ n
  nodes:=ρ
  paths:=w ∘ select n
  runs j:=route (select n j)
  geom:=⟨fun j=>hw.1 (select n j),fun i a e b eq q h k ne=>hw.2 (select n i) a e b eq q h (select n k) (fun z=>ne (select_inj n z))⟩
  spin:=n ∘ select n
  positive:=selected n
  frame j:=p (select n j)
theorem pruned_ket (Γ:Graph (Fin m) E) (ρ:Fin m→Point) (w:E→List Piece) (n:E→ℕ) (p:Spin.Indices n)
    (route:∀i,Runs (w i) (ρ (Γ.source i)) (ρ (Γ.target i))) (hw:Embedded w):
    projected Γ ρ w route n p=vec (restrictVertices Γ ρ w n p route hw):=by
  apply Subtype.ext;apply Pin.view.injective
  change Pin.view (Pin.lift (wave w _))=Pin.view (Pin.lift (wave (w ∘ select n) _))
  rw [Pin.view_lift,Pin.view_lift];apply Lp.ext
  filter_upwards [val_wave w (Γ.gaussMean (Spin.net n p)),val_wave (w ∘ select n) ((trimmed Γ n).gaussMean (Spin.net (n ∘ select n) (fun i=>p (select n i))))] with z l r
  exact l.trans ((prune_projected Γ n p _).trans r.symm)
#print axioms prune_projected
#print axioms pruned_ket
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
