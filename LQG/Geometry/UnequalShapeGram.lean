import LQG.Geometry.UnequalShapeWitness
/-! Lower bound on the rank of the true four-independent-spin node:
N+1 distinct chart parameters yield linearly independent, actually
Haar-projected states. Forced edge factors do not hide singularities;
choose noncolliding nodes before applying the result. -/
namespace LQG.Geometry.UnequalShapeGram
open Lean.Grind Std LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceMatchingSpace
open LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness LQG.Geometry.FourFaceHaarSpan
open LQG.Geometry.FourFaceGramExpansion (value amp sumF factor commute)
open LQG.Geometry.EqualSpinCoherentRank (contains pos_square)
open LQG.Geometry.CoherentMatchingTensor (tensor haf)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
open LQG.Geometry.PacketRelabeling (perm_sites)
open LQG.Geometry.ShapeCrossRatioInterpolation
set_option maxHeartbeats 800000
def K (T:Nat) (slots:List Leg) (x y:Rat):Rat:=magneticElement T [] (slots.map (fun i=>tensor (chart 1 x i) (chart 1 y i)))
def normPacket (T:Nat) (slots:List Leg) (xs:List Rat) (w:Rat→Rat):Rat:=
 sumF xs (fun x=>w x*sumF xs (fun y=>w y*K T slots x y))

theorem gram (T:Nat) (slots:List Leg) (x y:Rat):
 K T slots x y=sumF (matchings T slots) (fun s=>value s x*value s y) := by
 have h:=arbitrary_spinor_element T (slots.map (fun j=>(chart 1 x j,chart 1 y j)))
 simp only [List.map_map,Function.comp_def,LQG.Geometry.CoherentMatchingTensor.haf_map] at h
 change K T slots x y=haf (fun i j=>bracket (chart 1 x) i j*bracket (chart 1 y) i j) T slots at h
 rw [h,expansion];unfold sumF;apply congrArg (fun l:List Rat=>l.sum)
 apply List.map_congr_left;intro s hs;clear hs h
 induction s with
 | nil=>simp [prodW,value,prodEdges] <;> grind
 | cons p s ih=>simp only [prodW,prodEdges,value] at *;grind

theorem sumsq (T:Nat) (slots:List Leg) (xs:List Rat) (w:Rat→Rat):
 normPacket T slots xs w=sumF (matchings T slots) (fun s=>(amp xs w s)^2) := by
 let ms:=matchings T slots
 have row (x:Rat):sumF xs (fun y=>w y*K T slots x y)=sumF ms (fun s=>value s x*amp xs w s) := by
   simp only [gram,←factor];rw [commute xs (matchings T slots)]
   apply congrArg (sumF ms);funext s;unfold amp;rw [←factor]
   apply congrArg (sumF xs);funext;grind
 unfold normPacket;rw [show (fun x=>w x*sumF xs (fun y=>w y*K T slots x y))=
   (fun x=>sumF ms (fun s=>w x*(value s x*amp xs w s))) by funext;rw [row,factor]]
 rw [commute];apply congrArg (sumF ms);funext s
 have h:(fun x=>w x*(value s x*amp xs w s))=fun x=>amp xs w s*(w x*value s x):=by funext;grind
 rw [h,factor];change amp xs w s*amp xs w s=amp xs w s^2;grind

theorem mulnz {a b:Rat} (ha:a≠0) (hb:b≠0):a*b≠0:=by
 intro e
 have h:=Field.mul_inv_cancel ha
 have t:=congrArg (fun v:Rat=>a⁻¹*v) e
 exact hb (by grind)

theorem chart_regular (m:Spins) (x:Rat) (ne:x≠0) (one:x≠1):env m (chart 1 x)≠0 := by
 have pr (e:Edge):braw (chart 1 x) e≠0:=by cases e <;> simp [braw,edgeEnds,chart,bracket] <;> grind
 have pow' (u:Rat) (h:u≠0) (n:Nat):u^n≠0:=by
   induction n with
   | zero=>simp [Semiring.pow_zero]
   | succ k ih=>rw [Semiring.pow_succ];exact mulnz ih h
 unfold env
 exact mulnz (mulnz (mulnz (mulnz (mulnz (pow' _ (pr _) _) (pow' _ (pr _) _)) (pow' _ (pr _) _)) (pow' _ (pr _) _)) (pow' _ (pr _) _)) (pow' _ (pr _) _)

theorem full_rank (m:Spins) (T:Nat) (h:admissible m T) (slots:List Leg) (tags:∀j,slots.count j=m j)
 (xs:List Rat) (w:Rat→Rat) (size:xs.length=rankDegree m+1) (nd:xs.Nodup)
 (noncollide:∀x∈xs,x≠0 ∧ x≠1) (nz:∃x∈xs,w x≠0):0<normPacket T slots xs w := by
 let v:=fun x=>w x*env m (chart 1 x)
 have vnz:∃x∈xs,v x≠0:=by
   obtain ⟨x,hx,wx⟩:=nz
   exact ⟨x,hx,mulnz wx (chart_regular m x (noncollide x hx).1 (noncollide x hx).2)⟩
 have ex:∃b,b≤rankDegree m ∧ mom v xs [] b≠0:=by
   apply Classical.byContradiction;intro bad
   have all:∀b,b<xs.length→mom v xs [] b=0:=by
     intro b hb;apply Classical.byContradiction;intro notzero;exact bad ⟨b,by omega,notzero⟩
   obtain ⟨x,hx,vx⟩:=vnz;exact vx (independent_nodes v xs nd all x hx)
 obtain ⟨b,hb,bmom⟩:=ex
 let a:=rankDegree m-b;have ab:a+b=rankDegree m:=by dsimp [a];omega
 let s:=seed m a b
 have HP:slots.Perm (ends s):=List.perm_iff_count.mpr (fun j=>by rw [tags,seed_count m T a b h ab])
 have eqK (x y:Rat):K T slots x y=K T (ends s) x y:=perm_sites _ _ (HP.map _)
 have eqN:normPacket T slots xs w=normPacket T (ends s) xs w:=by unfold normPacket;simp only [eqK]
 rw [eqN,sumsq]
 have sz:s.length=T:=seed_size m T a b h ab
 have mem:=contains s;rw [sz] at mem
 have ampval:amp xs w s=mom v xs [] b:=by
   unfold amp sumF mom;apply congrArg (fun l:List Rat=>l.sum);apply List.map_congr_left
   intro x _;simp only [value,s,weight,(values (1:Rat) x).1,(values (1:Rat) x).2,mask,Semiring.one_pow,v];grind
 have nn:=LQG.Geometry.CoherentGaussSupport.sum_pos (matchings T (ends s)) (fun p=>(amp xs w p)^2)
   (fun p _=>OrderedRing.sq_nonneg (a:=amp xs w p))
 apply nn.2.mpr;exact ⟨s,mem,pos_square _ (ampval ▸ bmom)⟩
#print axioms full_rank
end LQG.Geometry.UnequalShapeGram
