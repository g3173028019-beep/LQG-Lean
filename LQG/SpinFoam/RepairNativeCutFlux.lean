import LQG.SpinFoam.RepairNativeCutGeometry
import LQG.SpinFoam.TetraAdmissibility
namespace LQG.SpinFoam.RepairNativeCutGeometry
open Finset
open RepairNativeReflectionParity
noncomputable section

abbrev MaskTriangle:=ℕ×ℕ×ℕ
abbrev MaskTet:=ℕ×ℕ×ℕ×ℕ
def cutTets:List MaskTet:=[(0,3,7,15),(0,3,11,15),(0,4,7,15),
  (0,4,12,15),(0,8,11,15),(0,8,12,15)]
def tetFaces(t:MaskTet):List MaskTriangle:=
  [(t.1,t.2.1,t.2.2.1),(t.1,t.2.1,t.2.2.2),
    (t.1,t.2.2.1,t.2.2.2),(t.2.1,t.2.2.1,t.2.2.2)]
def tetParity(p:MaskTriangle → Parity)(t:MaskTet):Parity:=
  (tetFaces t |>.map p).sum

-- Six actual square faces, each containing its two true diagonal triangles.
def Xlow(p:MaskTriangle → Parity):Parity:=p (0,4,12)+p (0,8,12)
def Xhigh(p:MaskTriangle → Parity):Parity:=p (3,7,15)+p (3,11,15)
def Ilow(p:MaskTriangle → Parity):Parity:=p (0,3,11)+p (0,8,11)
def Ihigh(p:MaskTriangle → Parity):Parity:=p (4,7,15)+p (4,12,15)
def Llow(p:MaskTriangle → Parity):Parity:=p (0,3,7)+p (0,4,7)
def Lhigh(p:MaskTriangle → Parity):Parity:=p (8,11,15)+p (8,12,15)

/-- Multiply the six actual cut tetrahedron Gauss parity equations:
every inner triangle occurs twice, each boundary triangle once. -/
theorem true_cube_flux(p:MaskTriangle → Parity)
    (h:∀t∈cutTets,tetParity p t=0):
    Xlow p+Xhigh p+Ilow p+Ihigh p+Llow p+Lhigh p=0 := by
  have h0:=h (0,3,7,15) (by decide)
  have h1:=h (0,3,11,15) (by decide)
  have h2:=h (0,4,7,15) (by decide)
  have h3:=h (0,4,12,15) (by decide)
  have h4:=h (0,8,11,15) (by decide)
  have h5:=h (0,8,12,15) (by decide)
  have e:(tetParity p (0,3,7,15)+tetParity p (0,3,11,15)+tetParity p (0,4,7,15)+
    tetParity p (0,4,12,15)+tetParity p (0,8,11,15)+tetParity p (0,8,12,15))=
      Xlow p+Xhigh p+Ilow p+Ihigh p+Llow p+Lhigh p := by
    simp only [tetParity,tetFaces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Xlow,Xhigh,Ilow,Ihigh,Llow,Lhigh]
    ring_nf
    simp [show (2:Parity)=0 by decide]
  rw [←e,h0,h1,h2,h3,h4,h5]
  simp

/-- Every nonzero true four-leg compact invariant enforces the
cut tetrahedron Gauss parity, not a separate model condition. -/
theorem physical_tetra_parity (s:Edge.Spins)
    (h:0<Module.finrank ℂ (Edge.intertwinerSpace s)) :
    (s 0+s 1+s 2+s 3:Parity)=0 := by
  have hh:Edge.fourAdmissible (s 0) (s 1) (s 2) (s 3):=
    (Edge.nonzero_intertwiner_iff s).mp h
  have he:(s 0+s 1+s 2+s 3)%2=0:=hh.1
  simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)

def triangleAt(p:Point)(t:MaskTriangle):Triangle:=
  {vtx p t.1,vtx p t.2.1,vtx p t.2.2}

def nextCube(p:Point)(i:Fin 4):Point:=fun j=>p j+if j=i then 1 else 0

/-- These are the actual complementary triangles on neighbouring
transverse cut squares: the upper selected triangle is the unselected
lower triangle in the adjacent physical cube. -/
theorem transverse_i_complement(p:Point):
    triangleAt p (4,7,15)=triangleAt (nextCube p 2) (0,3,11) := by
  have h0:vtx p 4=vtx (nextCube p 2) 0:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  have h1:vtx p 7=vtx (nextCube p 2) 3:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  have h2:vtx p 15=vtx (nextCube p 2) 11:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  simp [triangleAt,h0,h1,h2]

theorem transverse_l_complement(p:Point):
    triangleAt p (8,11,15)=triangleAt (nextCube p 3) (0,3,7) := by
  have h0:vtx p 8=vtx (nextCube p 3) 0:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  have h1:vtx p 11=vtx (nextCube p 3) 3:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  have h2:vtx p 15=vtx (nextCube p 3) 7:=by funext j;fin_cases j <;> simp [vtx,nextCube,bit] <;> omega
  simp [triangleAt,h0,h1,h2]

#print axioms true_cube_flux
#print axioms physical_tetra_parity
#print axioms transverse_i_complement
#print axioms transverse_l_complement
end
end LQG.SpinFoam.RepairNativeCutGeometry
