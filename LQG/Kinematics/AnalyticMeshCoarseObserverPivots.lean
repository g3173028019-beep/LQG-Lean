import LQG.Kinematics.AnalyticMeshPhysicalGridRefinement
/-! Freeze every sublink seen by an m×m coarse observer on the common
mn lattice. A face of the n mesh has its own southwest pivot avoiding
all frozen links, except if BOTH southwest coordinates lie on the old
grid. Each pivot occurs only in that face or at smaller i+j, even when
the two sampled square decompositions cross rather than nest. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
open CommonGrid
attribute [local instance] Classical.propDecidable
def line (n m i:Nat):Prop:=∃a:Nat,i*m=a*n
def good {n:Nat}(m:Nat)(f:Grid.Faces n):Prop:=¬line n m f.1.val ∨ ¬line n m f.2.val
def pivot {n:Nat}(m:Nat)(f:Grid.Faces n):Edge:=if line n m f.1.val then
 Edge.h (f.1.val*m) (f.2.val*m) else Edge.v (f.1.val*m) (f.2.val*m)
def rank {n:Nat}(f:Grid.Faces n):Nat:=f.1.val+f.2.val
theorem firstH (x y w:Nat)(pos:0<w):Edge.h x y∈hor x y w:=
 List.mem_map.mpr ⟨0,List.mem_range.mpr pos,by simp⟩
theorem used {n m:Nat}(hm:0<m)(f:Grid.Faces n):
 pivot m f∈(word (cell m hm f)).map Prod.fst:=by
 rw [names];simp only [List.mem_append,List.mem_reverse];unfold pivot;split
 · exact .inl (.inl (.inl (firstH _ _ _ hm)))
 · exact .inr (firstV _ _ _ hm)
theorem free_old {n m:Nat}(f:Grid.Faces n)(hf:good m f)(e:Grid.Edges m):
 lacks (pivot m f) (pieces n e):=by
 intro p;cases e with
 | inl xy=>
   rcases xy with ⟨i,j⟩;change pivot m f∈(flag true (hor _ _ n)).map Prod.fst at p
   simp [flag,List.map_map,Function.comp_def] at p
   obtain ⟨s,eq⟩:=hlabel _ _ _ p;unfold pivot at eq;split at eq
   · rename_i hx;exact (hf.resolve_left (fun h=>h hx)) ⟨j.val,(Edge.h.inj eq).2⟩
   · cases eq
 | inr xy=>
   rcases xy with ⟨i,j⟩;change pivot m f∈(flag true (ver _ _ n)).map Prod.fst at p
   simp [flag,List.map_map,Function.comp_def] at p
   obtain ⟨s,eq⟩:=vlabel _ _ _ p;unfold pivot at eq;split at eq
   · cases eq
   · rename_i hx;exact hx ⟨i.val,(Edge.v.inj eq).1⟩
private theorem bucket {a b k m:Nat}(small:k<m)(eq:a*m=b*m+k):a=b:=by
 have hm:0<m:=by omega
 by_cases x:a<b
 · have lo:=Nat.mul_lt_mul_of_pos_right x hm;omega
 · by_cases y:b<a
   · have step:=Nat.mul_le_mul_right m (show b+1≤a by omega)
     rw [Nat.succ_mul] at step;omega
   · omega
private theorem vTouches {a b c d m:Nat}(hp:0<m)
 (p:Edge.v (a*m) (b*m)∈(word ⟨c*m,d*m,m,hp⟩).map Prod.fst):
 (a=c ∨ a=c+1) ∧ b=d:=by
 rw [names] at p;simp only [List.mem_append,List.mem_reverse] at p
 rcases p with ((p|p)|p)|p
 · obtain ⟨_,e⟩:=hlabel _ _ _ p;cases e
 · obtain ⟨k,h,e⟩:=List.mem_map.mp p;have z:=Edge.v.inj e
   exact ⟨.inr (Nat.eq_of_mul_eq_mul_right hp (by rw [Nat.succ_mul];exact z.1.symm)),bucket (List.mem_range.mp h) z.2.symm⟩
 · obtain ⟨_,e⟩:=hlabel _ _ _ p;cases e
 · obtain ⟨k,h,e⟩:=List.mem_map.mp p;have z:=Edge.v.inj e
   exact ⟨.inl (Nat.eq_of_mul_eq_mul_right hp z.1.symm),bucket (List.mem_range.mp h) z.2.symm⟩
private theorem hTouches {a b c d m:Nat}(hp:0<m)
 (p:Edge.h (a*m) (b*m)∈(word ⟨c*m,d*m,m,hp⟩).map Prod.fst):
 a=c ∧ (b=d ∨ b=d+1):=by
 rw [names] at p;simp only [List.mem_append,List.mem_reverse] at p
 rcases p with ((p|p)|p)|p
 · obtain ⟨k,h,e⟩:=List.mem_map.mp p;have z:=Edge.h.inj e
   exact ⟨bucket (List.mem_range.mp h) z.1.symm,.inl (Nat.eq_of_mul_eq_mul_right hp z.2.symm)⟩
 · obtain ⟨_,e⟩:=vlabel _ _ _ p;cases e
 · obtain ⟨k,h,e⟩:=List.mem_map.mp p;have z:=Edge.h.inj e
   exact ⟨bucket (List.mem_range.mp h) z.1.symm,.inr (Nat.eq_of_mul_eq_mul_right hp (by rw [Nat.succ_mul];exact z.2.symm))⟩
 · obtain ⟨_,e⟩:=vlabel _ _ _ p;cases e
theorem triangle {n m:Nat}(hm:0<m)(f g:Grid.Faces n)
 (p:pivot m f∈(word (cell m hm g)).map Prod.fst):f=g ∨ rank g<rank f:=by
 unfold pivot at p;split at p
 · obtain ⟨x,y|y⟩:=hTouches hm p
   · exact .inl (Prod.ext (Fin.ext x) (Fin.ext y))
   · right;unfold rank;omega
 · obtain ⟨x|x,y⟩:=vTouches hm p
   · exact .inl (Prod.ext (Fin.ext x) (Fin.ext y))
   · right;unfold rank;omega
#print axioms free_old
#print axioms triangle
end LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
