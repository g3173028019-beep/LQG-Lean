import LQG.Geometry.CyclicTangentWard
/-! Append two actual magnetic flux legs whose *combined* generator
annihilates the wave. Exact coherent difference and the non-vanishing
two-new-leg contact term, including signed weight normalization. -/
namespace LQG.Geometry.SingletPairVolumeResponse
open Lean.Grind Std LQG.Geometry.OrientedTripleIncidence
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.NamedMagneticPauli LQG.Geometry.CollectiveFluxBrackets
open LQG.Geometry.OrientedShapeCommutator LQG.Geometry.OrientedFluxContractions
variable {A X R:Type} [DecidableEq A] [CommRing R]
theorem Sapp (l t:List X) (f:X→R):S (l++t) f=S l f+S t f:=by
 induction l with
 | nil=>simp only [List.nil_append,S];grind
 | cons a l ih=>simp only [List.cons_append,S,ih];grind
theorem p2 (l:List X) (p m:X) (q:X→X→R):
 pairs (l++[p,m]) q=pairs l q+S l (fun a=>q a p+q a m)+q p m:=by
 induction l with
 | nil=>simp only [List.nil_append,pairs,S];grind
 | cons a l ih=>simp only [List.cons_append,pairs,S,Sapp,ih];grind
theorem t2 (l:List X) (p m:X) (q:X→X→X→R):
 triples (l++[p,m]) q=triples l q+pairs l (fun a b=>q a b p+q a b m)+S l (fun a=>q a p m):=by
 induction l with
 | nil=>simp only [List.nil_append,triples,pairs,S];grind
 | cons a l ih=>simp only [List.cons_append,triples,p2,ih,pairs,S];grind
def raw (i:R) (l:List X) (V:X→List A) (w:X→X→X→R) (f:Wf A R) (s:Config A):R:=
 triples l (fun a b c=>w a b c*triple8 i (V a) (V b) (V c) f s)
theorem half_closed (i:R) (u v:List A) (f:Wf A R) (g:∀k,flux i (u++v) k f=fun _=>0) (k):
 flux i v k f=(fun s=> -flux i u k f s):=by
 funext s;have z:=congrFun (g k) s
 rw [LQG.Geometry.GroupedMagneticOrientation.flux_join] at z
 grind
theorem neg_third (i:R) (u v p m:List A) (f:Wf A R) (g:∀k,flux i (p++m) k f=fun _=>0) (s:Config A):
 triple8 i u v m f s= -triple8 i u v p f s:=by
 simp only [triple8,three,half_closed i p m f g,flux_neg];grind
theorem response (i:R) (ii:i*i= -1) (l:List X) (p m:X) (V:X→List A) (w:X→X→X→R)
 (np:(V p).Nodup) (f:Wf A R) (g:∀k,flux i (V p++V m) k f=fun _=>0) (s:Config A):
 raw i (l++[p,m]) V w f s=raw i l V w f s+
 pairs l (fun a b=>(w a b p-w a b m)*triple8 i (V a) (V b) (V p) f s)+
 S l (fun a=> -2*i*w a p m*dot4 i (V a) (V p) f s):=by
 unfold raw;rw [t2];congr 1
 · congr 1;apply pair_same;intro a b _ _;rw [neg_third i _ _ _ _ f g];grind
 · apply same;intro a _;rw [neg_third i _ _ _ _ f g,same23 i ii _ _ np];grind
#print axioms response
end LQG.Geometry.SingletPairVolumeResponse
