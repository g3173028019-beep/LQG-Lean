import LQG.Kinematics.BentSpatialFrames
/-! Pullback of a polygonal connection by a spatial crease. The image of a
transversal straight segment is generally *two* straight segments meeting
at the fixed point on the plane. Resolving this kink, rather than joining
its transformed endpoints, preserves the full AL law. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Hinge.Bend
open MeasureTheory MeasureTheory.Measure Surface
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {n:Plane} (B:Hinge.Bend n)

def points (x:Point) := if 0<n x then B.motion x else x
def word (a:Segment→SU2) (s:Segment) : SU2 :=
  let p := hit n s.1 s.2
  if 0<n s.1 then (if 0<n s.2 then a (B.motion s.1,B.motion s.2) else a (B.motion s.1,p)*a (p,s.2))
    else (if 0<n s.2 then a (s.1,p)*a (p,B.motion s.2) else a s)

theorem seed (a:Frames) (L:Line) (x:Point) :
    B.frameAction a (L,x)=
    if 0<n x then
      (if Cuts n L then a (L,pin n L)*(pullFrames B.motion a (L,pin n L))⁻¹ else 1)*pullFrames B.motion a (L,x)
    else a (L,x) := by
  by_cases sideX:0<n x
  · by_cases c:Cuts n L
    · have p := (pin_spec c).2
      have fix := B.fixed _ p
      simp [frameAction,sew,side,rewired,relabel,correction,pullFrames,flagMap,sideX,c,p,fix]
    · simp [frameAction,sew,side,rewired,relabel,correction,pullFrames,sideX,c]
  · simp [frameAction,sew,side,rewired,relabel,sideX]

theorem word_meas : Measurable B.word := by
  apply measurable_pi_iff.mpr; rintro ⟨x,y⟩
  by_cases l:0<n x <;> by_cases r:0<n y <;> simp only [word,l,r,ite_true,ite_false] <;> fun_prop

theorem bending (a:Frames) : field (B.frameAction a)=B.word (field a) := by
  funext e; rcases e with ⟨x,y⟩
  let L := carrier x y; let p := hit n x y; let f := pullFrames B.motion a
  have l : x∈L := left_mem_affineSpan_pair _ _ _
  have r : y∈L := right_mem_affineSpan_pair _ _ _
  have pin_mem : p∈L := hit_mem _ _ _
  have raw : field (B.frameAction a) (x,y)=((B.frameAction a (L,x))⁻¹*B.frameAction a (L,y)) := rfl
  rw [raw,B.seed,B.seed]
  by_cases hx:0<n x <;> by_cases hy:0<n y
  · simp only [word,Prod.fst,Prod.snd,ite_eq_left hx,ite_eq_left hy]
    rw [←affine_field B.motion a x y]
    change _ = (f (L,x))⁻¹*f (L,y)
    dsimp only [f,L]; group
  · have ne : n y≠n x := by linarith
    have c : Cuts n L := cuts_transverse ne
    have pp : pin n L=p := pin_is_hit ne
    have fixed : B.motion p=p := B.fixed _ (hit_zero ne)
    have a1 : field a (B.motion x,p)=field f (x,p) := by rw [affine_field,fixed]
    simp only [word,Prod.fst,Prod.snd,ite_eq_left hx,ite_eq_right hy,ite_eq_left c,pp]
    change _=field a (B.motion x,p)*field a (p,y)
    rw [a1,ratio_on_line f (r:=x) (s:=y) rfl l pin_mem,ratio_on_line a (r:=x) (s:=y) rfl pin_mem r]
    dsimp only [f,L]; group
  · have ne : n y≠n x := by linarith
    have c : Cuts n L := cuts_transverse ne
    have pp : pin n L=p := pin_is_hit ne
    have fixed : B.motion p=p := B.fixed _ (hit_zero ne)
    have a2 : field a (p,B.motion y)=field f (p,y) := by rw [affine_field,fixed]
    simp only [word,Prod.fst,Prod.snd,ite_eq_right hx,ite_eq_left hy,ite_eq_left c,pp]
    change _=field a (x,p)*field a (p,B.motion y)
    rw [a2,ratio_on_line a (r:=x) (s:=y) rfl l pin_mem,ratio_on_line f (r:=x) (s:=y) rfl pin_mem r]
    dsimp only [f,L]; group
  · simp only [word,Prod.fst,Prod.snd,ite_eq_right hx,ite_eq_right hy]; rfl

theorem preserves_AL : MeasurePreserving B.word law law := by
  refine ⟨B.word_meas,?_⟩; rw [law,Measure.map_map B.word_meas measurable_field]
  have eq : B.word ∘ field=field ∘ B.frameAction := funext (fun a=>(B.bending a).symm)
  rw [eq,←Measure.map_map measurable_field B.frames_haar.measurable,B.frames_haar.map_eq]

#print axioms bending
#print axioms preserves_AL
end LQG.Kinematics.Graph.PL.Hinge.Bend
