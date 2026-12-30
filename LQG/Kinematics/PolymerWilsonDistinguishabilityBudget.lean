import LQG.Kinematics.PolymerWilsonEntangledCopy
/-! Sharp tradeoff on a real transverse cap: changing an unknown
single arc must not be confused with replacing all three together.
Any (possibly entangled, complex) lowest-band SU(2) cylinder packet
obeys an exact independent-arc identity and a collective lower bound. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy
open Lean.Grind
open Fund (Haar)
open Flux (Port)
open LQG.Kinematics.Matter.Detours.Rig
open LQG.Kinematics.Polymer.Window.Weyl (one_site)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def empty:Pattern:=⟨false,false,false⟩
def mark (b:Bool)(w:R):R:=if b then w else 0
def expense (w:R)(q:Pattern):R:=mark q.a w+mark q.b w+mark q.c w
def energy (w:R)(L:List Pattern)(z:Pattern→Z R):R:=fold L (fun q=>expense w q*coefNorm (z q))
def survive (p:Option Port)(L:List Pattern)(z:Pattern→Z R):R:=fold L (fun q=>if mask q p then coefNorm (z q) else 0)
theorem local_balance (q:Pattern)(w m:R):
 expense w q*m+w*((if mask q (some .a) then m else 0)+(if mask q (some .b) then m else 0)+
  (if mask q (some .c) then m else 0))=3*w*m:=by
 obtain ⟨a,b,c⟩:=q;cases a <;> cases b <;> cases c <;> dsimp [expense,mask,use,mark] <;> grind
theorem budget (w:R)(L:List Pattern)(z:Pattern→Z R):
 energy w L z+w*(survive (some .a) L z+survive (some .b) L z+survive (some .c) L z)=
 3*w*survive none L z:=by
 induction L with
 | nil=>dsimp [energy,survive,fold];grind
 | cons q L ih=>dsimp only [energy,survive,fold,mask] at ih ⊢
                have p:=local_balance q w (coefNorm (z q));dsimp only [mask] at p;grind
theorem observed_budget (M:Haar R)(j:Choice)(L:List Pattern)(nd:L.Nodup)(u v:Port→Spin R)(z:Pattern→Z R)(w:R):
 let C:=fun p=>packet M j p L u v z
 energy w L z+w*(C (some .a)+C (some .b)+C (some .c))=3*w*C none:=by
 dsimp only;simp only [spectrum M j _ L u v z nd];exact budget w L z
def full (q r:Pattern)(u v:Port→Spin R):List (Slot R):=
 [⟨true,q.a,r.a,u .a,v .a⟩,⟨true,q.b,r.b,u .b,v .b⟩,⟨true,q.c,r.c,u .c,v .c⟩]
theorem full_test (q r:Pattern)(u v:Port→Spin R):
 (full q r u v).all accept=true ↔ q=empty ∧ r=empty:=by
 obtain ⟨a,b,c⟩:=q;obtain ⟨d,e,f⟩:=r
 simp [full,accept,empty] <;> grind
def allCopies (M:Haar R)(j:Choice)(L:List Pattern)(u v:Port→Spin R)(z:Pattern→Z R):R:=
 fold L fun q=>fold L fun r=>integral M j (full q r u v) (reProd (z q) (z r))
def vacuum (L:List Pattern)(z:Pattern→Z R):R:=fold L (fun q=>if q=empty then coefNorm (z q) else 0)
theorem vac_overlap (M:Haar R)(j:Choice)(L:List Pattern)(nd:L.Nodup)(u v:Port→Spin R)(z:Pattern→Z R):
 allCopies M j L u v z=vacuum L z:=by
 unfold allCopies vacuum;apply congr_fold;intro q h
 rw [congr_fold L _ (fun r=>if q=r then (if q=empty then reProd (z q) (z r) else 0) else 0) (by
  intro r _;rw [product_law];simp only [full_test];by_cases a:q=empty <;> by_cases b:r=empty <;>
    by_cases k:q=r <;> simp [a,b,k] <;> grind)]
 rw [one_site L nd q _,if_pos h];rfl
theorem local_collective (q:Pattern)(m w:R)(mp:0≤m)(wp:0≤w):
 w*(m-(if q=empty then m else 0))≤expense w q*m:=by
 have r:=OrderedRing.mul_nonneg wp mp
 obtain ⟨a,b,c⟩:=q;cases a <;> cases b <;> cases c <;> dsimp [empty,expense,mark] <;> grind
theorem aggregate_collective (L:List Pattern)(z:Pattern→Z R)(w:R)(wp:0≤w):
 w*(survive none L z-vacuum L z)≤energy w L z:=by
 induction L with
 | nil=>dsimp [survive,vacuum,energy,fold];grind
 | cons q L ih=>
  have h:0≤coefNorm (z q):=by have r:=Flux.sq (z q).re;have i:=Flux.sq (z q).im;dsimp [coefNorm];grind
  have step:=local_collective q _ w h wp
  dsimp [survive,vacuum,energy,fold,mask] at ih ⊢;grind
/-- Normalize and these are actual Hilbert overlaps (not squared
fidelities). A vanishing collective overlap costs at least one area
quantum; three independent zero overlaps cost three, exactly. -/
theorem distinct_tasks (M:Haar R)(j:Choice)(L:List Pattern)(nd:L.Nodup)(u v:Port→Spin R)(z:Pattern→Z R)(w:R)(wp:0≤w):
 w*(packet M j none L u v z-allCopies M j L u v z)≤energy w L z:=by
 rw [spectrum M j _ L u v z nd,vac_overlap _ _ _ nd];exact aggregate_collective L z w wp
#print axioms observed_budget
#print axioms vac_overlap
#print axioms distinct_tasks
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy
