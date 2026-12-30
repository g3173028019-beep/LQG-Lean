import LQG.SpinFoam.RepairNativeReflectionParity
import LQG.SpinFoam.FiniteJSmallRadialComplement
import LQG.SpinFoam.RepairMelonGlobalSchatten

/-! Original Freudenthal native reflection cut in arbitrary integer
rectangles. Each actual simplex comes from one cube's native flag
0<m1<m2<m3<15. The cut is coordinate equality, not an artificial
restriction of h, m2 or radial histories. -/
namespace LQG.SpinFoam.RepairNativeCutGeometry
open Finset
open FiniteJSmallRadialComplement
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev Point := Fin 4  →  ℕ
abbrev Flag := FiniteJSmallRadialComplement.Face

def bit (m:ℕ)(i:Fin 4):ℕ:=m/2^i.val%2
def localVertices(t:Flag):List ℕ:=[0,t.1,t.2.1,t.2.2,15]
def vtx(p:Point)(m:ℕ):Point:=fun i=>p i+bit m i

def simplex(p:Point)(t:Flag):Finset Point:=
  (localVertices t).toFinset.image (vtx p)

def leftFlag(t:Flag):Bool:=(localVertices t).any
  (fun m=>bit m 0==1 && bit m 1==0)

lemma bit_le_one (m:ℕ)(i:Fin 4):bit m i≤1:=by
  unfold bit;omega

/-- Same-cube 12+12 actual flag halves on the diagonal plane. -/
theorem local_no_cross (t:Flag)(ht:t∈flags):
    (leftFlag t=true  →  ∀m∈localVertices t,bit m 1≤bit m 0) ∧
    (leftFlag t=false  →  ∀m∈localVertices t,bit m 0≤bit m 1) := by
  have H:∀t∈flags,
    (leftFlag t=true  →  ∀m∈localVertices t,bit m 1≤bit m 0) ∧
    (leftFlag t=false  →  ∀m∈localVertices t,bit m 0≤bit m 1) := by decide +kernel
  exact H t ht

theorem true_cut_halves_count : (flags.filter leftFlag).length=12 ∧
    (flags.filter (fun t=> !leftFlag t)).length=12 := by decide +kernel

def plane(x:Point):Prop:=x 0=x 1

def isLeft(p:Point)(t:Flag):Prop:=p 1<p 0∨p 0=p 1 ∧ leftFlag t=true

theorem simplex_left (p:Point)(t:Flag)(ht:t∈flags)(hl:isLeft p t):
    ∀x∈simplex p t,x 1≤x 0 := by
  intro x hx
  obtain ⟨m,hm,rfl⟩:=mem_image.mp hx
  rcases hl with hlt|⟨he,hl⟩
  · have hn:=bit_le_one m 1
    unfold vtx;omega
  · have hn:bit m 1≤bit m 0:=(local_no_cross t ht).1 hl m (by simpa using hm)
    unfold vtx;omega

theorem simplex_right (p:Point)(t:Flag)(ht:t∈flags)(hr:¬isLeft p t):
    ∀x∈simplex p t,x 0≤x 1 := by
  intro x hx
  obtain ⟨m,hm,rfl⟩:=mem_image.mp hx
  have hh:p 0≤p 1:=by
    by_contra h
    exact hr (Or.inl (by omega))
  by_cases he:p 0=p 1
  · have hf:leftFlag t=false:=by cases h:leftFlag t; rfl; exact False.elim (hr (Or.inr ⟨he,h⟩))
    have hn:bit m 0≤bit m 1:=(local_no_cross t ht).2 hf m (by simpa using hm)
    unfold vtx;omega
  · have hn:=bit_le_one m 0
    unfold vtx;omega

/-- Every genuinely shared original triangle or tetrahedron is in
the physical plane. Off-diagonal touching cubes contribute their
actual shared triangles too, with no m2 projection. -/
theorem shared_simplex_in_plane (p q:Point)(t u:Flag)(ht:t∈flags)(hu:u∈flags)
    (hl:isLeft p t)(hr:¬isLeft q u)(F:Finset Point)
    (hF:F⊆simplex p t)(hG:F⊆simplex q u) :
    ∀x∈F,plane x := by
  intro x hx
  exact le_antisymm (simplex_right q u hu hr x (hG hx)) (simplex_left p t ht hl x (hF hx))

/-- An actual off-diagonal cube touches the plane only at j=1,k=0
(or reverse), with the two other axes free. -/
theorem off_diagonal_contact (p:Point)(m:ℕ)(h:p 0<p 1)
    (hp:plane (vtx p m)):p 1=p 0+1 ∧ bit m 0=1 ∧ bit m 1=0 := by
  have h0:=bit_le_one m 0;have h1:=bit_le_one m 1
  unfold plane vtx at hp
  omega

/-- The original physical face labels are finite sets of actual
triangle vertices. One dimension factor per true face, split in
two if and only if the physical face is genuinely shared. -/
abbrev Triangle := Finset Point
def weight (d:Triangle → ℝ)(L R:Finset Triangle):ℝ :=
  ∏f∈L,if f∈R then Real.sqrt (d f) else d f

theorem half_face_weight_exact(d:Triangle → ℝ)(L R:Finset Triangle)
    (hd:∀f,0≤d f):weight d L R*weight d R L=∏f∈L∪R,d f := by
  classical
  have s1:(L\R)∪(L∩R)=L:=by ext f;simp <;> tauto
  have s2:(R\L)∪(L∩R)=R:=by ext f;simp <;> tauto
  have dj1:Disjoint (L\R) (L∩R):=by simp [Finset.disjoint_left] <;> tauto
  have dj2:Disjoint (R\L) (L∩R):=by simp [Finset.disjoint_left] <;> tauto
  have e1:weight d L R=(∏f∈L\R,d f)*(∏f∈L∩R,Real.sqrt (d f)):=by
    unfold weight
    conv_lhs => rw [←s1,prod_union dj1]
    congr 1
    · apply prod_congr rfl;intro f hf;exact if_neg (mem_sdiff.mp hf).2
    · apply prod_congr rfl;intro f hf;exact if_pos (mem_inter.mp hf).2
  have e2:weight d R L=(∏f∈R\L,d f)*(∏f∈L∩R,Real.sqrt (d f)):=by
    unfold weight
    conv_lhs => rw [←s2,prod_union dj2]
    congr 1
    · apply prod_congr rfl;intro f hf;exact if_neg (mem_sdiff.mp hf).2
    · apply prod_congr rfl;intro f hf;exact if_pos (mem_inter.mp hf).1
  rw [e1,e2]
  have hI:(∏f∈L∩R,Real.sqrt (d f))*(∏f∈L∩R,Real.sqrt (d f))=
      ∏f∈L∩R,d f:=by
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun f _=>Real.mul_self_sqrt (hd f))
  have dj:Disjoint (L\R) (R\L):=by simp [Finset.disjoint_left] <;> tauto
  have dj':Disjoint ((L\R)∪(R\L)) (L∩R):=by simp [Finset.disjoint_left] <;> tauto
  have hU:((L\R)∪(R\L))∪(L∩R)=L∪R:=by ext f;simp <;> tauto
  rw [←hU,prod_union dj',prod_union dj]
  calc
    _ = ((∏f∈L\R,d f)*(∏f∈R\L,d f))*
        ((∏f∈L∩R,Real.sqrt (d f))*(∏f∈L∩R,Real.sqrt (d f))) := by ring
    _ = _ := by rw [hI]

#print axioms shared_simplex_in_plane
#print axioms half_face_weight_exact
end
end LQG.SpinFoam.RepairNativeCutGeometry
