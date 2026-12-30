import LQG.Geometry.CutCasimirTransport
/-! Between actual Casimir eigenbras and eigenkets, an inserted partial
angular momentum has no hidden distant-spin matrix elements. Neither
side is required to have multiplicity one. Proof evaluates arbitrary
source words before taking the scalar element. -/
namespace LQG.Geometry.CutTransitionElements
open Lean.Grind LQG.Geometry.CutCasimirTransport LQG.Geometry.CutVectorSelection
open LQG.Geometry.PhysicalPauliPermutations (Axis)
variable {S R:Type} [CommRing R]
def scalarLin (F:Wave S R→R):=∀(x y:R)(f g:Wave S R),F (mix x y f g)=x*F f+y*F g
theorem f_add (F:Wave S R→R) (L:scalarLin F) (f g:Wave S R):F (add f g)=F f+F g := by
 have h:mix 1 1 f g=add f g:=by funext s;unfold mix add;grind
 have z:=L 1 1 f g;rw [h] at z;grind
theorem f_sub (F:Wave S R→R) (L:scalarLin F) (f g:Wave S R):F (sub f g)=F f-F g := by
 have h:mix 1 (-1) f g=sub f g:=by funext s;unfold mix sub;grind
 have z:=L 1 (-1) f g;rw [h] at z;grind
theorem f_sm (F:Wave S R→R) (L:scalarLin F) (c:R) (f:Wave S R):F (sm c f)=c*F f := by
 have h:mix c 0 f f=sm c f:=by funext s;unfold mix sm;grind
 have z:=L c 0 f f;rw [h] at z;grind

theorem word_append (J:Trio S R) (v w:Wd) (f:Wave S R):
 words J (v++w) f=words J v (words J w f) := by
 induction v with
 | nil=>rfl
 | cons k t ih=>simp only [List.cons_append,words,ih]

def elem (F:Wave S R→R) (J T:Trio S R) (f:Wave S R):XData R:=fun a w=>F (T a (words J w f))
theorem prefixed_L (F:Wave S R→R) (LF:scalarLin F) (J T:Trio S R) (L:∀k,lin (J k))
 (M:∀k,lin (T k)) (a:Axis) (p:Wd):scalarLin (fun f=>F (T a (words J p f))) := by
 intro c d f g;dsimp only;rw [word_lin J L p c d,M a c d,LF]

theorem source_bracket (i:R) (F:Wave S R→R) (LF:scalarLin F) (J T:Trio S R)
 (L:∀k,lin (J k)) (M:∀k,lin (T k)) (C:Cov i J J) (f:Wave S R)
 (b:Axis):commutes i (elem F J T f b) := by
 intro p a w
 let K:=fun f=>F (T b (words J p f))
 have LK:=prefixed_L F LF J T L M b p
 have eq:=C a (cyc a) (words J w f)
 have eq':J a (J (cyc a) (words J w f))=
  add (J (cyc a) (J a (words J w f))) (sm i (J (prev a) (words J w f))) := by
  cases a <;> exact eq
 simp only [elem,word_append,words]
 change K (J a (J (cyc a) (words J w f)))-K (J (cyc a) (J a (words J w f)))=
  i*K (J (prev a) (words J w f))
 rw [eq',f_add K LK,f_sm K LK];grind

theorem source_on_words (i:R) (hi:i*i= -1) (J:Trio S R) (L:∀k,lin (J k))
 (C:Cov i J J) (f:Wave S R) (c:R) (H:cas J f=sm c f) (w:Wd):
 cas J (words J w f)=sm c (words J w f) := by
 rw [comm_word i hi J L C,H,map_sm _ (word_lin J L w)]

theorem source_value (i:R) (hi:i*i= -1) (F:Wave S R→R) (LF:scalarLin F) (J T:Trio S R)
 (L:∀k,lin (J k)) (M:∀k,lin (T k)) (C:Cov i J J) (f:Wave S R) (c:R) (H:cas J f=sm c f)
 (a:Axis):sourceCas c (elem F J T f a) := by
 intro w;have e:=congrArg (fun q=>F (T a q)) (source_on_words i hi J L C f c H w)
 simp only [cas,triple,sq,map_add _ (M a),map_sm _ (M a),f_add _ LF,f_sm _ LF] at e
 exact e

theorem transfer (i:R) (hi:i*i= -1) (F:Wave S R→R) (LF:scalarLin F) (J T:Trio S R)
 (L:∀k,lin (J k)) (M:∀k,lin (T k)) (C:Cov i J J) (V:Cov i J T)
 (f:Wave S R) (c b:R) (H:cas J f=sm c f) (E:∀ψ,F (cas J ψ)=b*F ψ) (a:Axis) (w:Wd):
 2*curl i (elem F J T f) a w=(b-c-2)*elem F J T f a w := by
 let ψ:=words J w f
 have rhs:cas J ψ=sm c ψ:=source_on_words i hi J L C f c H w
 have e:=congrArg F (cas_vector i hi J T L M V a ψ)
 rw [E,rhs,map_sm _ (M a)] at e
 simp only [bend,f_add _ LF,f_sm _ LF,f_sub _ LF] at e
 simp only [curl,elem,words];dsimp only [ψ] at e;grind

theorem actual_polynomial (i:R) (hi:i*i= -1) (F:Wave S R→R) (LF:scalarLin F) (J T:Trio S R)
 (L:∀k,lin (J k)) (M:∀k,lin (T k)) (C:Cov i J J) (V:Cov i J T)
 (f:Wave S R) (c b:R) (H:cas J f=sm c f) (E:∀ψ,F (cas J ψ)=b*F ψ) (a:Axis):
 (b-c)*((b-c)^2-2*(b-c)-4*c)*F (T a f)=0 :=
 selection i hi (elem F J T f) c (b-c) (source_bracket i F LF J T L M C f)
   (source_value i hi F LF J T L M C f c H) (transfer i hi F LF J T L M C V f c b H E) a []

#print axioms actual_polynomial
end LQG.Geometry.CutTransitionElements
