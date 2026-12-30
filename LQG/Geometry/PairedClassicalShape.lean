import LQG.Geometry.RegularTetrahedralEdge
/-! Maximal classical volume for two equal pairs of unequal-area faces.
Closure constrains the two opposite transverse chords; it does not
force the regular angle once the face areas disagree. Both directions
of the limiting-angle bound and the unique interior extremum are explicit. -/
namespace LQG.Geometry.PairedClassicalShape
open Lean.Grind LQG.Geometry.RegularTetrahedralEdge LQG.Geometry.VolumeClassicalEnvelope
open LQG.Geometry.EqualSpinCoherentRank (pos_square)
set_option maxHeartbeats 2300000

def paired (a b c:V3) (A B:Rat) := dot a a=B ∧ dot b b=B ∧ dot c c=A ∧ dot (fourth a b c) (fourth a b c)=A
def axis (a b:V3) := dot (add a b) (add a b)
def crossChord (a b c:V3) := 2*(dot a c-dot b c)
def profile (U V d:Rat) := d*(U-d)*(V-d)
theorem vector_norm (x:V3) : 0≤dot x x := by
 have a:=nn_sq x.x;have b:=nn_sq x.y;have c:=nn_sq x.z;unfold dot;grind

/-- Exact shape shortfall is a squared (transverse chord) dot product. -/
theorem gram_deficit (a b c:V3) (A B:Rat) (h:paired a b c A B) :
 16*(tri a b c)^2+axis a b*(crossChord a b c)^2=profile (4*A) (4*B) (axis a b) := by
 obtain ⟨aa,bb,cc,dd⟩:=h
 have cl:dot a b+dot a c+dot b c= -B:=by unfold fourth add neg dot at *;grind
 have ax:axis a b=2*(B+dot a b):=by unfold axis add dot at *;grind
 have gram:(tri a b c)^2=dot a a*dot b b*dot c c+2*dot a b*dot a c*dot b c-
    dot a a*(dot b c)^2-dot b b*(dot a c)^2-dot c c*(dot a b)^2 := by unfold tri dot;grind
 rw [gram,aa,bb,cc,ax];unfold profile crossChord
 have e:dot b c= -B-dot a b-dot a c:=by grind
 rw [e];grind

theorem allowed (a b c:V3) (A B:Rat) (h:paired a b c A B) :
 0≤axis a b ∧ axis a b≤4*A ∧ axis a b≤4*B := by
 obtain ⟨aa,bb,cc,dd⟩:=h
 have p:=vector_norm (add a b)
 have q:=vector_norm (add a (neg b))
 have r:=vector_norm (add c (neg (fourth a b c)))
 simp only [axis,add,dot,neg,fourth] at *;grind

/-- S is the nonnegative square root of U²−UV+V² and 3e=U+V−S.
U is four times the *smaller* squared face length. -/
def atPeak (U V S e:Rat):=0<U ∧ U≤V ∧ 0≤S ∧ S^2=U^2-U*V+V^2 ∧ 3*e=U+V-S
theorem peak_location (U V S e:Rat) (h:atPeak U V S e) :
 0<e ∧ U≤3*e ∧ 2*e<U ∧ 3*e^2-2*(U+V)*e+U*V=0 ∧ (3*e=U ↔ U=V) := by
 obtain ⟨u,v,s,disc,ev⟩:=h
 have uu:=OrderedRing.mul_pos u u
 have vs:S≤V := by
   apply Classical.byContradiction;intro z
   have a:=OrderedRing.mul_pos (show 0<S-V by grind) (show 0<S+V by grind)
   have b:=OrderedRing.mul_nonneg (show 0≤U by grind) (show 0≤V-U by grind);grind
 have strict:2*V-U<2*S := by
   apply Classical.byContradiction;intro z
   have a:=sqmon (show 0≤2*S by grind) (show 2*S≤2*V-U by grind)
   grind
 have eq:3*e^2-2*(U+V)*e+U*V=0 := by
   have z:S=U+V-3*e:=by grind
   rw [z] at disc;grind
 refine ⟨by grind,by grind,by grind,eq,?_⟩
 constructor
 · intro z;have t:S=V:=by grind
   rw [t] at disc
   apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ U (by grind);grind
 · intro z;subst V
   have eqS:S=U := by
     apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (S+U) (by grind);grind
   grind

theorem maximizer (U V S e d:Rat) (h:atPeak U V S e) (hd:d≤U) :
 profile U V d≤profile U V e ∧ (profile U V d=profile U V e ↔ d=e) := by
 have ⟨ep,_,lt,der,_⟩:=peak_location _ _ _ _ h
 have r:0<U+V-2*e-d:=by have v:=h.2.1;grind
 have eq:profile U V e-profile U V d=(d-e)^2*(U+V-2*e-d) := by
   unfold profile;have z:U*V=2*(U+V)*e-3*e^2:=by grind
   calc _ = e*(U*V)-d*(U*V)-(U+V)*(e^2-d^2)+e^3-d^3 := by grind
        _ = _ := by rw [z];grind
 have nn:=OrderedRing.mul_nonneg (nn_sq (d-e)) (show 0≤U+V-2*e-d by grind)
 constructor
 · grind
 · constructor
   · intro z;apply Classical.byContradiction;intro ne
     have q:=OrderedRing.mul_pos (pos_square (d-e) (by grind)) r;grind
   · intro z;rw [z]

theorem sharp_shape (a b c:V3) (A B S e:Rat) (g:paired a b c A B) (h:atPeak (4*A) (4*B) S e) :
 16*(tri a b c)^2≤profile (4*A) (4*B) e ∧
 (16*(tri a b c)^2=profile (4*A) (4*B) e ↔ axis a b=e ∧ crossChord a b c=0) := by
 obtain ⟨d0,da,_⟩:=allowed _ _ _ _ _ g
 have e0:=(peak_location _ _ _ _ h).1
 have a0:=gram_deficit _ _ _ _ _ g
 have m:=maximizer _ _ _ _ (axis a b) h da
 have z:=OrderedRing.mul_nonneg d0 (nn_sq (crossChord a b c))
 constructor
 · grind
 · constructor
   · intro he;have t:profile (4*A) (4*B) (axis a b)=profile (4*A) (4*B) e:=by grind
     have k:=m.2.mp t;refine ⟨k,?_⟩
     apply Classical.byContradiction;intro hn
     have q:=OrderedRing.mul_pos (show 0<axis a b by grind) (pos_square _ hn);grind
   · rintro ⟨ae,cz⟩;rw [ae,cz] at a0;grind

/-- Cartesian equality configurations. With z=√e/2, x=√(B−e/4),
y=±√(A−e/4) these realize both signs of the physical extremum. -/
theorem construct (x y z:Rat) :
 let a:V3:=⟨x,0,z⟩;let b:V3:=⟨-x,0,z⟩;let c:V3:=⟨0,y,-z⟩
 paired a b c (y^2+z^2) (x^2+z^2) ∧ axis a b=4*z^2 ∧ crossChord a b c=0 ∧ tri a b c= -2*x*y*z := by
 simp only [paired,axis,crossChord,tri,fourth,dot,neg,add];grind

theorem anisotropic (U V S e:Rat) (h:atPeak U V S e) :
 0<V*(U-2*e) ∧ V*(U-2*e)≤U^2 := by
 obtain ⟨e0,_,lt,eq,_⟩:=peak_location _ _ _ _ h
 have pos:=OrderedRing.mul_pos (show 0<V by have z:=h.1;have y:=h.2.1;grind) (show 0<U-2*e by grind)
 have ub:=OrderedRing.mul_nonneg (show 0≤U from Rat.le_of_lt h.1) (show 0≤U-2*e by grind)
 have sq:=nn_sq e;constructor <;> grind
#print axioms sharp_shape
#print axioms anisotropic
end LQG.Geometry.PairedClassicalShape
