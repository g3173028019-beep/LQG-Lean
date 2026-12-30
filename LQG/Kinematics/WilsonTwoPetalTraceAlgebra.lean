import LQG.Kinematics.WilsonTwoPetalMatrix
/-! An executable universal Mandelstam reduction for ALL signed Wilson
words of a two-petal graph. The result is a literal integral polynomial
expression in the three fundamental traces, independent of the gauge
field. Matrix completeness here concerns all Wilson observables, not
the existence of a gauge transformation over an arbitrary base ring. -/
namespace LQG.Kinematics.TwoPetal
universe u
inductive Letter where | a | b | ai | bi deriving DecidableEq
inductive P where
  | zero | one | x | y | z | minus (p:P) | plus (p q:P) | times (p q:P)
instance : Add P := ⟨P.plus⟩
instance : Mul P := ⟨P.times⟩
instance : Neg P := ⟨P.minus⟩
instance : Sub P := ⟨fun p q=>.plus p (.minus q)⟩
namespace P
variable {R:Type u} [Lean.Grind.CommRing R]
def val (x y z:R):P→R
  | zero=>0 | one=>1 | .x=>x | .y=>y | .z=>z
  | minus p=> -(val x y z p) | plus p q=>val x y z p+val x y z q
  | times p q=>val x y z p*val x y z q
def coords (v:Four P) (x y z:R):Four R:=⟨val x y z v.c0,val x y z v.cA,val x y z v.cB,val x y z v.cAB⟩
def start:Four P:=⟨one,zero,zero,zero⟩
def rightA (v:Four P):Four P:=
  ⟨-v.cA+(z-x*y)*v.cB-y*v.cAB,v.c0+x*v.cA+y*v.cB+z*v.cAB,x*v.cB+v.cAB,-v.cB⟩
def rightB (v:Four P):Four P:=
  ⟨-v.cB,-v.cAB,v.c0+y*v.cB,v.cA+y*v.cAB⟩
def diff (r:P) (v w:Four P):Four P:=⟨r*v.c0-w.c0,r*v.cA-w.cA,r*v.cB-w.cB,r*v.cAB-w.cAB⟩
def step (v:Four P):Letter→Four P
  | .a=>rightA v | .b=>rightB v | .ai=>diff x v (rightA v) | .bi=>diff y v (rightB v)
def traced (v:Four P):P:=(one+one)*v.c0+x*v.cA+y*v.cB+z*v.cAB

theorem cast_start (x y z:R):coords start x y z=Four.one:=rfl
theorem cast_A (v:Four P) (x y z:R):coords (rightA v) x y z=Four.stepA x y z (coords v x y z):=by
  let k:=coords v x y z
  change Four.mk (-k.cA+(z+ -(x*y))*k.cB+ -(y*k.cAB)) (k.c0+x*k.cA+y*k.cB+z*k.cAB) (x*k.cB+k.cAB) (-k.cB)=
    Four.mk (-k.cA+(z-x*y)*k.cB-y*k.cAB) (k.c0+x*k.cA+y*k.cB+z*k.cAB) (x*k.cB+k.cAB) (-k.cB)
  simp only [Lean.Grind.Ring.sub_eq_add_neg]
theorem cast_B (v:Four P) (x y z:R):coords (rightB v) x y z=Four.stepB y (coords v x y z):=rfl
theorem cast_diff (r:P) (v w:Four P) (x y z:R) :
    coords (diff r v w) x y z=Four.diff (val x y z r) (coords v x y z) (coords w x y z) := by
  let a:=val x y z r
  let e:=coords v x y z
  let f:=coords w x y z
  change Four.mk (a*e.c0+ -f.c0) (a*e.cA+ -f.cA) (a*e.cB+ -f.cB) (a*e.cAB+ -f.cAB)=
    Four.mk (a*e.c0-f.c0) (a*e.cA-f.cA) (a*e.cB-f.cB) (a*e.cAB-f.cAB)
  simp only [Lean.Grind.Ring.sub_eq_add_neg]
theorem cast_trace (v:Four P) (x y z:R): val x y z (traced v) = (coords v x y z).projTr x y z := by
  change (1+1:R)*(val x y z v.c0)+_+_+_ = 2*(val x y z v.c0)+_+_+_
  have n:(1+1:R)=2 := by grind
  rw [n];rfl
end P
variable {R:Type u} [Lean.Grind.CommRing R]
def factor (a b : M R):Letter→M R
  | .a=>a | .b=>b | .ai=>a.adj | .bi=>b.adj
def extend (a b:M R) (m:M R) (s:Letter):M R:=m.prod (factor a b s)
def hol (a b:M R) (w:List Letter):M R:=w.foldl (extend a b) M.eye
def wordPoly (w:List Letter):P:=P.traced (w.foldl P.step P.start)
def represented (a b:M R) (v:Four P):M R:=(P.coords v a.tr b.tr (a.prod b).tr).realize a b
theorem step_sound (a b:M R) (ha:a.det=1) (hb:b.det=1) (v:Four P) (s:Letter) :
    represented a b (P.step v s)=extend a b (represented a b v) s := by
  cases s with
  | a=>unfold represented;rw [P.step,P.cast_A];exact Four.realize_A _ _ _ ha
  | b=>unfold represented;rw [P.step,P.cast_B];exact Four.realize_B _ _ _ hb
  | ai=>unfold represented;rw [P.step,P.cast_diff,P.cast_A];exact Four.realize_inv _ _ _ _ _ (Four.realize_A _ _ _ ha)
  | bi=>unfold represented;rw [P.step,P.cast_diff,P.cast_B];exact Four.realize_inv _ _ _ _ _ (Four.realize_B _ _ _ hb)
theorem all_steps (a b:M R) (ha:a.det=1) (hb:b.det=1) (w:List Letter) (v:Four P):
    represented a b (w.foldl P.step v)=w.foldl (extend a b) (represented a b v) := by
  induction w generalizing v with
  | nil=>rfl
  | cons s r ih=>simp only [List.foldl_cons,ih,step_sound a b ha hb]
theorem trace_word (a b:M R) (ha:a.det=1) (hb:b.det=1) (w:List Letter):
    (hol a b w).tr=P.val a.tr b.tr (a.prod b).tr (wordPoly w) := by
  have e:=all_steps a b ha hb w P.start
  have e0:represented a b P.start=M.eye := Four.start a b
  rw [e0] at e
  change (w.foldl (extend a b) M.eye).tr=_
  rw [←e,represented,Four.trace,wordPoly,P.cast_trace]

/-- Equality on every (not merely reduced or positive) word iff it holds
on the concrete three Wilson loops A, B, AB. -/
theorem all_observables_iff (a b c d:M R) (ha:a.det=1) (hb:b.det=1) (hc:c.det=1) (hd:d.det=1):
    (∀w:List Letter,(hol a b w).tr=(hol c d w).tr) ↔ a.tr=c.tr ∧ b.tr=d.tr ∧ (a.prod b).tr=(c.prod d).tr := by
  constructor
  · intro h
    exact ⟨by simpa only [hol,List.foldl_cons,List.foldl_nil,extend,factor,M.eyeL] using h [.a],
      by simpa only [hol,List.foldl_cons,List.foldl_nil,extend,factor,M.eyeL] using h [.b],
      by simpa only [hol,List.foldl_cons,List.foldl_nil,extend,factor,M.eyeL] using h [.a,.b]⟩
  · rintro ⟨e,f,g⟩ w
    rw [trace_word _ _ ha hb,trace_word _ _ hc hd,e,f,g]
#print axioms trace_word
#print axioms all_observables_iff
end LQG.Kinematics.TwoPetal
