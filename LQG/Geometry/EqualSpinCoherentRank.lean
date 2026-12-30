import LQG.Geometry.FourFaceGramExpansion
import LQG.Geometry.CoherentGaussSupport
/-! Exact rank n+1, not merely an upper bound from four-spin matching
identities. Any n+1 distinct rational cross-ratio nodes give a positive
definite magnetic Gram matrix on the true coherent projected states.
Explicit labelled matching witnesses and Lagrange isolation give the
lower bound without diagonalizing an (exponentially large) tensor. -/
namespace LQG.Geometry.EqualSpinCoherentRank
open Lean.Grind LQG.Geometry.FourFaceMatchingSpace LQG.Geometry.FourFaceHaarSpan
open LQG.Geometry.FourFaceGramExpansion LQG.Geometry.ShapeCrossRatioInterpolation
open LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.CoherentMatchingTensor (holesG)
open LQG.Geometry.CoherentGaussSupport (sum_pos)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {R:Type} [CommRing R]
def strand (x y:Leg×Leg) : Nat→List (Leg×Leg) | 0=>[] | n+1=>x::y::strand x y n
def witness (a b:Nat) := strand (.a,.b) (.c,.d) a ++ strand (.a,.c) (.b,.d) b

theorem contains (s:List (Leg×Leg)) : s∈matchings s.length (ends s) := by
 induction s with
 | nil=>simp [ends,matchings]
 | cons p s ih=>
   change p::s ∈(holesG (p.2::ends s)).flatMap (fun h=>(matchings s.length h.2).map (fun t=>(p.1,h.1)::t))
   exact List.mem_flatMap.mpr ⟨(p.2,ends s),by simp [holesG],List.mem_map.mpr ⟨s,ih,by cases p;rfl⟩⟩

theorem size (a b:Nat) : (witness a b).length=2*(a+b) := by
 have h (x y:Leg×Leg) (n:Nat) : (strand x y n).length=2*n := by
   induction n with
   | zero=>rfl
   | succ n ih=>simp only [strand,List.length_cons,ih];omega
 simp only [witness,List.length_append,h];omega

theorem end_count (a b:Nat) (i:Leg) : (ends (witness a b)).count i=a+b := by
 have h1 (n:Nat) (i:Leg) : (ends (strand (.a,.b) (.c,.d) n)).count i=n := by
   induction n with
   | zero=>rfl
   | succ n ih=>cases i <;> simp [ends,strand,List.count_cons] at ih ⊢ <;> omega
 have h2 (n:Nat) (i:Leg) : (ends (strand (.a,.c) (.b,.d) n)).count i=n := by
   induction n with
   | zero=>rfl
   | succ n ih=>cases i <;> simp [ends,strand,List.count_cons] at ih ⊢ <;> omega
 have he (s t:List (Leg×Leg)) : ends (s++t)=ends s++ends t := List.flatMap_append ..
 simp only [witness,he,List.count_append,h1,h2]

theorem mon_value (z:Boundary R) (a b:Nat) : prodEdges z (witness a b)=U z^a*V z^b := by
 have app (s t:List (Leg×Leg)) : prodEdges z (s++t)=prodEdges z s*prodEdges z t := by
   induction s with
   | nil=>simp [prodEdges];grind
   | cons p s ih=>simp [prodEdges,ih];grind
 have h (x y:Leg×Leg) (n:Nat) : prodEdges z (strand x y n)=(bracket z x.1 x.2*bracket z y.1 y.2)^n := by
   induction n with
   | zero=>simp [prodEdges,strand];grind
   | succ n ih=>simp [prodEdges,strand,ih,Semiring.pow_succ];grind
 simp only [witness,app,h,U,V]

theorem moment_witness (xs:List Rat) (w:Rat→Rat) (a b:Nat) : amp xs w (witness a b)=mom w xs [] b := by
 unfold amp mom sumF
 apply congrArg (fun l:List Rat=>l.sum);apply List.map_congr_left
 have hp:(1:Rat)^a=1 := by induction a with
                              | zero=>rfl
                              | succ a ih=>rw [Semiring.pow_succ,ih];grind
 intro x _;simp only [value,mon_value,(values 1 x).1,(values 1 x).2,mask,hp];grind

theorem pos_square (x:Rat) (h:x≠0) : 0<x^2 := by
 by_cases h1:0<x
 · have e:=OrderedRing.mul_pos h1 h1;grind
 · have hh:0< -x:=by grind
   have e:=OrderedRing.mul_pos hh hh;grind

theorem positiveNorm (xs:List Rat) (w:Rat→Rat) (n:Nat) (t:List Leg)
    (ht:∀i,t.count i=n) (hsize:xs.length=n+1) (hnd:xs.Nodup) (hnz:∃x∈xs,w x≠0) :
    0<normSq n t xs w := by
 have hm:∃k,k≤n ∧ mom w xs [] k≠0 := by
   apply Classical.byContradiction;intro hh
   have all0:∀k,k<xs.length→mom w xs [] k=0 := by
     intro k hk;apply Classical.byContradiction;intro h;apply hh;exact ⟨k,by omega,h⟩
   obtain ⟨x,hx,hz⟩:=hnz;exact hz (independent_nodes w xs hnd all0 x hx)
 obtain ⟨k,hk,hv⟩:=hm
 let s:=witness (n-k) k
 have hs:s.length=2*n := by dsimp [s];rw [size];omega
 have mem:=contains s;rw [hs] at mem
 have hp:t.Perm (ends s) := List.perm_iff_count.mpr (fun i=>by rw [ht,end_count];omega)
 rw [norm_perm n t (ends s) hp,sqnorm]
 have std:=sum_pos (matchings (2*n) (ends s)) (fun q=>(amp xs w q)^2)
   (fun q _=>by by_cases h:amp xs w q=0;rw [h];decide;have h':=pos_square _ h;grind)
 apply std.2.mpr
 refine ⟨s,mem,pos_square _ ?_⟩
 exact (moment_witness xs w (n-k) k) ▸ hv
#print axioms positiveNorm
end LQG.Geometry.EqualSpinCoherentRank
