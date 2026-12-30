import LQG.Geometry.HaarTangentGeometry
/-! An explicit gap for the true transverse Gaussian form of a coherent
node, from any two nonparallel rays, with arbitrary spectator legs.
Use ordered commutative rings; all polynomials therefore also work at the
real positive labels used in the integral. -/
namespace LQG.Geometry.HaarFrameCoercivity
open Lean.Grind Std LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem norm_nn (x:V R):0≤norm x := by
 have h:=OrderedRing.sq_nonneg (a:=x.x)
 have k:=OrderedRing.sq_nonneg (a:=x.y)
 have l:=OrderedRing.sq_nonneg (a:=x.z)
 simp only [norm,dot];grind

theorem loss_nn (u x:V R) (hu:norm u=1):0≤transverse u x x := by
 rw [←cross_loss x u hu];exact norm_nn _

/-- 1−|a·b| rather than 1−(a·b)²: both antipodal and parallel
pairs degenerate. c is an upper bound on |a·b|, not an assumed
spectral gap for a large matrix. -/
theorem pair_gap (a b t:V R) (ha:norm a=1) (hb:norm b=1)
    (c:R) (hc:0≤c) (cut:c<1) (lo:-c≤dot a b) (hi:dot a b≤c):
 (1-c)*norm t≤transverse a t t+transverse b t t := by
 let A:=dot t a;let B:=dot t b;let g:=dot a b
 have gram:(skew t a b)^2=(1-g^2)*norm t-A^2-B^2+2*g*A*B := by
   have z:(skew t a b)^2=norm a*norm b*norm t+2*dot t a*dot t b*dot a b-
       norm t*(dot a b)^2-norm a*(dot t b)^2-norm b*(dot t a)^2 := by
     unfold skew norm cross dot;grind
   rw [z,ha,hb];dsimp [g,A,B];grind
 have nn:=OrderedRing.sq_nonneg (a:=skew t a b)
 have abs_g : g=dot a b :=rfl
 by_cases h:0≤g
 · have h1:=OrderedRing.mul_nonneg h (OrderedRing.sq_nonneg (a:=A-B))
   have tot:(1-g)*(A^2+B^2)≤(1-g)*(1+g)*norm t:=by grind
   have z:A^2+B^2≤(1+g)*norm t:=by
    apply Classical.byContradiction;intro bad
    have bad':0<A^2+B^2-(1+g)*norm t:=by grind
    have pos:=OrderedRing.mul_pos (show 0<1-g by grind) bad';grind
   have bound:=OrderedRing.mul_nonneg (show 0≤c-g by grind) (norm_nn t)
   change (1-c)*norm t≤norm t-A*A+(norm t-B*B);grind
 · have h1:=OrderedRing.mul_nonneg (show 0≤ -g by grind) (OrderedRing.sq_nonneg (a:=A+B))
   have tot:(1+g)*(A^2+B^2)≤(1+g)*(1-g)*norm t:=by grind
   have z:A^2+B^2≤(1-g)*norm t:=by
    apply Classical.byContradiction;intro bad
    have bad':0<A^2+B^2-(1-g)*norm t:=by grind
    have pos:=OrderedRing.mul_pos (show 0<1+g by grind) bad';grind
   have bound:=OrderedRing.mul_nonneg (show 0≤c+g by grind) (norm_nn t)
   change (1-c)*norm t≤norm t-A*A+(norm t-B*B);grind

abbrev Leg (R:Type):=R×V R
def damping (t:V R) (L:List (Leg R)) :=
 (L.map (fun l=>l.1*transverse l.2 t t)).sum

theorem positive_spectators (t:V R) (L:List (Leg R))
 (hc:∀l∈L,0≤l.1 ∧ norm l.2=1):0≤damping t L := by
 induction L with
 | nil=>simp [damping]
 | cons l L ih=>
  have h:=hc l (.head _)
  have zn:=OrderedRing.mul_nonneg h.1 (loss_nn l.2 t h.2)
  have k:=ih (fun a ha=>hc a (.tail _ ha))
  simp only [damping,List.map_cons,List.sum_cons] at *;grind

/-- For m_i equal to twice the edge spins this gives an independent
uniform majorant on a closed-or-near-closed family of shapes as soon
as two positive weights stay nonparallel. -/
theorem weighted_gap (t a b:V R) (ha:norm a=1) (hb:norm b=1) (c:R)
 (hc:0≤c) (cut:c<1) (lo:-c≤dot a b) (hi:dot a b≤c)
 (v w m:R) (mp:0≤m) (m1:m≤v) (m2:m≤w) (L:List (Leg R))
 (hs:∀l∈L,0≤l.1 ∧ norm l.2=1):
 m*(1-c)*norm t≤damping t ((v,a)::(w,b)::L) := by
 have p:=pair_gap a b t ha hb c hc cut lo hi
 have h1:=OrderedRing.mul_nonneg (show 0≤v-m by grind) (loss_nn a t ha)
 have h2:=OrderedRing.mul_nonneg (show 0≤w-m by grind) (loss_nn b t hb)
 have hs':=positive_spectators t L hs
 have k:=OrderedRing.mul_nonneg mp (show 0≤transverse a t t+transverse b t t-(1-c)*norm t by grind)
 simp only [damping,List.map_cons,List.sum_cons] at *;grind

#print axioms pair_gap
#print axioms weighted_gap
end LQG.Geometry.HaarFrameCoercivity
