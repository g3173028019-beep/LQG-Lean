import LQG.Geometry.PairedSpinHaarSpan
import LQG.Geometry.EqualSpinCoherentRank
/-! Strict nondegeneracy on m+1 distinct rational cross-ratio nodes for
two equal pairs of arbitrary spins. A row of p explicit AB singlet
witnesses absorbs the degree mismatch, including odd values of p. -/
namespace LQG.Geometry.PairedCoherentRank
open Lean.Grind LQG.Geometry.PairedSpinHaarSpan LQG.Geometry.FourFaceGramExpansion
open LQG.Geometry.FourFaceHaarSpan LQG.Geometry.FourFaceMatchingSpace
open LQG.Geometry.EqualSpinCoherentRank LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.ShapeCrossRatioInterpolation
open LQG.Geometry.CoherentMatchingTensor (tensor haf)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
open LQG.Geometry.PacketRelabeling (perm_sites)
open LQG.Geometry.CoherentGaussSupport (sum_pos)
set_option maxHeartbeats 1800000

def K (q:Nat) (t:List Leg) (x y:Rat) := magneticElement q []
 (t.map (fun i=>tensor (chart 1 x i) (chart 1 y i)))
def G (q:Nat) (t:List Leg) (xs:List Rat) (f:Rat→Rat) :=
 sumF xs (fun x=>f x*sumF xs (fun y=>f y*K q t x y))
theorem sumSquares (q:Nat) (t:List Leg) (xs:List Rat) (w:Rat→Rat) :
 G q t xs w=sumF (matchings q t) (fun s=>amp xs w s^2) := by
 let ms:=matchings q t
 have g (x y:Rat):K q t x y=sumF ms (fun s=>value s x*value s y) := by
   have ex:=arbitrary_spinor_element q (t.map (fun i=>(chart 1 x i,chart 1 y i)))
   simp only [List.map_map,Function.comp_def,LQG.Geometry.CoherentMatchingTensor.haf_map] at ex
   change K q t x y=haf (fun i j=>bracket (chart 1 x) i j*bracket (chart 1 y) i j) q t at ex
   rw [ex,expansion];apply congrArg (fun l:List Rat=>l.sum);apply List.map_congr_left
   intro s hh;clear hh ex
   induction s with
   | nil=>simp [prodW,value,prodEdges] <;> grind
   | cons p s ih=>simp only [prodW,prodEdges,value] at ih ⊢;grind
 have row (x:Rat):sumF xs (fun y=>w y*K q t x y)=sumF ms (fun s=>value s x*amp xs w s) := by
   simp only [g,←factor,commute xs ms];apply congrArg (sumF ms);funext s;unfold amp;rw [←factor]
   apply congrArg (sumF xs);funext;grind
 unfold G
 have e:(fun x=>w x*sumF xs (fun y=>w y*K q t x y))=fun x=>sumF ms (fun s=>w x*(value s x*amp xs w s)) := by funext;rw [row,factor]
 rw [e,commute];apply congrArg (sumF ms);funext s
 have z:(fun x=>w x*(value s x*amp xs w s))=fun x=>amp xs w s*(w x*value s x) := by funext;grind
 rw [z,factor];change amp xs w s*amp xs w s=amp xs w s^2;grind

def extend (m k:Nat) : Nat→List (Leg×Leg)
 | 0=>witness (m-k) k | p+1=>(.a,.b)::extend m k p
theorem witness_length (m k p:Nat) (h:k≤m) : (extend m k p).length=2*m+p := by
 induction p with
 | zero=>simp only [extend,size];omega
 | succ p ih=>simp only [extend,List.length_cons,ih];omega
theorem witness_deg (m k p:Nat) (h:k≤m) (i:Leg) : (ends (extend m k p)).count i=occupation m p i := by
 induction p with
 | zero=>simp only [extend,end_count];cases i <;> simp [occupation] <;> omega
 | succ p ih=>change (([Leg.a,Leg.b]++ends (extend m k p)).count i)=_
              rw [List.count_append,ih];cases i <;> simp [occupation] <;> omega

theorem same (m k p:Nat) (x:Rat) : value (extend m k p) x=value (witness (m-k) k) x := by
 induction p with
 | zero=>rfl
 | succ p ih=>change bracket (chart 1 x) .a .b*value (extend m k p) x=_
              rw [ih];simp [bracket,chart] <;> grind

theorem positive (m p:Nat) (t:List Leg) (xs:List Rat) (w:Rat→Rat)
 (ht:∀i,t.count i=occupation m p i) (size:xs.length=m+1) (nd:xs.Nodup) (nz:∃x∈xs,w x≠0) :
 0<G (2*m+p) t xs w := by
 have find:∃k,k≤m ∧ mom w xs [] k≠0 := by
   apply Classical.byContradiction;intro h
   have z:∀k,k<xs.length→mom w xs [] k=0:=by
     intro k hk;apply Classical.byContradiction;intro e;exact h ⟨k,by omega,e⟩
   obtain ⟨x,hx,ne⟩:=nz;exact ne (independent_nodes w xs nd z x hx)
 obtain ⟨k,hk,nonzero⟩:=find
 let s:=extend m k p
 have mem:=contains s;rw [witness_length m k p hk] at mem
 have hp:t.Perm (ends s):=List.perm_iff_count.mpr (fun i=>(ht i).trans (witness_deg m k p hk i).symm)
 have perm (x y:Rat):K (2*m+p) t x y=K (2*m+p) (ends s) x y:=perm_sites _ _ (hp.map _)
 have move:G (2*m+p) t xs w=G (2*m+p) (ends s) xs w:=by unfold G;simp only [perm]
 rw [move,sumSquares];unfold sumF
 have std:=sum_pos (matchings (2*m+p) (ends s)) (fun l=>amp xs w l^2) (fun l _=>by by_cases h:amp xs w l=0;rw [h];decide;have h':=pos_square _ h;grind)
 apply std.2.mpr
 refine ⟨s,mem,pos_square _ ?_⟩
 have e:amp xs w s=amp xs w (witness (m-k) k):=by unfold amp s;simp only [same]
 rw [e,moment_witness];exact nonzero
#print axioms positive
end LQG.Geometry.PairedCoherentRank
