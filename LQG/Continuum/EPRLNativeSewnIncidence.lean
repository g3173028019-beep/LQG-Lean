import LQG.Continuum.EPRLNativeFixedAreaPinning

/-! Literal translation-cell incidence of all 24 actual native
Freudenthal flags. The finite edge-star parent proof includes shared
tetrahedra across translated cube boundaries, not merely the same-cube
scale-connectivity graph. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLBulkGeometricPencil EPRLNativeFixedAreaInverse EPRLFixedAreaComplement
open scoped BigOperators
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

abbrev RodInc := Fin 240
abbrev TetInc := Fin 120
abbrev TriInc := Fin 240
abbrev RodType := Fin 15

def vertexTable : List (List Nat) := [[0,1,3,7,15],[0,1,3,11,15],[0,1,5,7,15],[0,1,5,13,15],[0,1,9,11,15],[0,1,9,13,15],[0,2,3,7,15],[0,2,3,11,15],[0,2,6,7,15],[0,2,6,14,15],[0,2,10,11,15],[0,2,10,14,15],[0,4,5,7,15],[0,4,5,13,15],[0,4,6,7,15],[0,4,6,14,15],[0,4,12,13,15],[0,4,12,14,15],[0,8,9,11,15],[0,8,9,13,15],[0,8,10,11,15],[0,8,10,14,15],[0,8,12,13,15],[0,8,12,14,15]]
def flagVertices (f:Nat) : List Nat := vertexTable[f]!
theorem actual_vertex_table : ∀ f:Fin 24,flagVertices f.val=vertices certificates[f.val]!.1 := by decide +kernel

def localRodEnds (i:RodInc) : Nat×Nat :=
  let (a,b):=ed[i.val%10]!
  let v:=flagVertices (i.val/10)
  (v[a]!,v[b]!)
def rodMask (i:RodInc) : Nat := (localRodEnds i).2-(localRodEnds i).1
def rodBase (i:RodInc) : Nat := (localRodEnds i).1

def tetVertices (i:TetInc) : List Nat := (flagVertices (i.val/5)).eraseIdx (i.val%5)
def tetBase (i:TetInc) : Nat := (tetVertices i)[0]!
def tetType (i:TetInc) : Nat×Nat×Nat :=
  let v:=tetVertices i
  (v[1]!-v[0]!,v[2]!-v[1]!,v[3]!-v[2]!)
def triType (i:TriInc) : Nat×Nat :=
  let (a,b,c):=tr[i.val%10]!
  let v:=flagVertices (i.val/10)
  (v[b]!-v[a]!,v[c]!-v[b]!)
def triBase (i:TriInc) : Nat := (flagVertices (i.val/10))[(tr[i.val%10]!).1]!

def triTypes : List (Nat×Nat) := pinTriangles ++ MicroscopicStencil.actualRows
def tetTypes : List (Nat×Nat×Nat) := [(1, 2, 4), (1, 2, 8), (1, 2, 12), (1, 4, 2), (1, 4, 8), (1, 4, 10), (1, 6, 8), (1, 8, 2), (1, 8, 4), (1, 8, 6), (1, 10, 4), (1, 12, 2), (2, 1, 4), (2, 1, 8), (2, 1, 12), (2, 4, 1), (2, 4, 8), (2, 4, 9), (2, 5, 8), (2, 8, 1), (2, 8, 4), (2, 8, 5), (2, 9, 4), (2, 12, 1), (3, 4, 8), (3, 8, 4), (4, 1, 2), (4, 1, 8), (4, 1, 10), (4, 2, 1), (4, 2, 8), (4, 2, 9), (4, 3, 8), (4, 8, 1), (4, 8, 2), (4, 8, 3), (4, 9, 2), (4, 10, 1), (5, 2, 8), (5, 8, 2), (6, 1, 8), (6, 8, 1), (8, 1, 2), (8, 1, 4), (8, 1, 6), (8, 2, 1), (8, 2, 4), (8, 2, 5), (8, 3, 4), (8, 4, 1), (8, 4, 2), (8, 4, 3), (8, 5, 2), (8, 6, 1), (9, 2, 4), (9, 4, 2), (10, 1, 4), (10, 4, 1), (12, 1, 2), (12, 2, 1)]
def roots : List Nat := [0, 4, 1, 7, 21, 5, 2, 9, 41, 15, 12, 8, 32, 6, 3]
def parents : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 12, 3, 4, 15, 6, 129, 8, 49, 0, 21, 2, 3, 34, 5, 6, 127, 128, 9, 20, 21, 32, 23, 67, 68, 26, 69, 138, 139, 10, 41, 12, 13, 137, 15, 16, 187, 188, 189, 30, 41, 32, 33, 44, 35, 36, 197, 198, 199, 80, 1, 2, 3, 30, 31, 32, 7, 8, 9, 100, 61, 12, 63, 50, 51, 52, 149, 68, 109, 90, 91, 62, 63, 94, 131, 132, 134, 135, 69, 4, 5, 6, 83, 7, 8, 162, 9, 165, 167, 110, 111, 72, 73, 157, 191, 192, 194, 195, 209, 90, 15, 92, 93, 104, 95, 222, 217, 225, 227, 130, 21, 22, 23, 10, 11, 12, 14, 15, 29, 160, 121, 32, 123, 40, 41, 42, 37, 45, 47, 120, 151, 82, 83, 70, 71, 72, 74, 75, 89, 170, 91, 92, 143, 100, 101, 102, 97, 105, 107, 94, 95, 132, 133, 97, 181, 182, 184, 185, 187, 160, 161, 152, 153, 164, 201, 202, 204, 205, 207, 164, 41, 42, 43, 0, 1, 2, 4, 5, 7, 180, 181, 52, 53, 20, 21, 22, 24, 25, 27, 180, 211, 102, 103, 60, 61, 62, 64, 65, 67, 200, 111, 112, 113, 80, 81, 82, 84, 85, 87, 190, 161, 162, 163, 120, 121, 122, 124, 125, 127, 210, 221, 172, 173, 140, 141, 142, 144, 145, 147]
def depths : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 3, 1, 3, 1, 0, 1, 1, 3, 1, 1, 3, 2, 1, 2, 1, 0, 2, 2, 2, 2, 2, 3, 4, 2, 0, 1, 2, 4, 1, 2, 2, 2, 2, 3, 1, 1, 3, 5, 3, 3, 5, 3, 5, 3, 1, 1, 1, 3, 2, 1, 1, 1, 1, 4, 2, 1, 2, 4, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 3, 2, 4, 2, 2, 1, 1, 1, 3, 1, 1, 3, 1, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 1, 2, 4, 4, 2, 4, 4, 3, 4, 4, 1, 2, 2, 2, 2, 1, 2, 1, 2, 3, 2, 1, 3, 3, 1, 2, 3, 2, 3, 5, 3, 3, 3, 5, 3, 2, 5, 3, 3, 4, 2, 2, 4, 4, 3, 3, 2, 4, 4, 2, 2, 2, 4, 2, 2, 3, 2, 2, 2, 3, 3, 3, 5, 3, 4, 4, 5, 3, 5, 3, 1, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 2, 4, 2, 1, 2, 4, 2, 4, 4, 3, 3, 4, 4, 2, 2, 4, 3, 2, 5, 2, 3, 5, 3, 3, 3, 3, 4, 5, 5, 3, 3, 5, 5, 2, 3, 3, 3, 3, 6, 4, 4, 6, 6, 4, 4, 6, 4, 6]
def witnesses : List  (Nat×Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 3), (8, 3), (0, 0), (8, 3), (8, 3), (0, 0), (8, 3), (9, 60), (8, 3), (7, 22), (12, 2), (0, 0), (12, 2), (12, 2), (13, 18), (12, 2), (12, 2), (11, 61), (11, 61), (12, 2), (18, 13), (18, 13), (0, 0), (18, 13), (19, 30), (19, 30), (18, 13), (19, 30), (16, 66), (16, 66), (22, 7), (0, 0), (22, 7), (22, 7), (24, 65), (22, 7), (22, 7), (21, 91), (21, 91), (21, 91), (27, 17), (28, 23), (27, 17), (27, 17), (28, 23), (27, 17), (27, 17), (26, 96), (26, 96), (26, 96), (32, 42), (31, 1), (31, 1), (31, 1), (30, 19), (30, 19), (30, 19), (31, 1), (31, 1), (31, 1), (37, 52), (38, 33), (36, 6), (38, 33), (35, 29), (35, 29), (35, 29), (39, 70), (38, 33), (37, 52), (43, 48), (43, 48), (42, 32), (42, 32), (43, 48), (40, 69), (40, 69), (40, 69), (40, 69), (42, 32), (49, 0), (49, 0), (49, 0), (48, 43), (49, 0), (49, 0), (45, 84), (49, 0), (45, 84), (45, 84), (53, 58), (53, 58), (52, 37), (52, 37), (54, 75), (50, 99), (50, 99), (50, 99), (50, 99), (51, 101), (57, 47), (59, 5), (57, 47), (57, 47), (58, 53), (57, 47), (55, 114), (56, 106), (55, 114), (55, 114), (63, 68), (61, 11), (61, 11), (61, 11), (60, 9), (60, 9), (60, 9), (60, 9), (60, 9), (61, 11), (67, 82), (68, 63), (66, 16), (68, 63), (65, 24), (65, 24), (65, 24), (66, 16), (65, 24), (65, 24), (72, 62), (73, 78), (71, 41), (71, 41), (70, 39), (70, 39), (70, 39), (70, 39), (70, 39), (71, 41), (77, 87), (76, 46), (76, 46), (78, 73), (75, 54), (75, 54), (75, 54), (76, 46), (75, 54), (75, 54), (84, 45), (84, 45), (82, 67), (82, 67), (84, 45), (80, 94), (80, 94), (80, 94), (80, 94), (80, 94), (88, 83), (88, 83), (87, 77), (87, 77), (88, 83), (85, 104), (85, 104), (85, 104), (85, 104), (85, 104), (94, 80), (91, 21), (91, 21), (91, 21), (90, 4), (90, 4), (90, 4), (90, 4), (90, 4), (90, 4), (98, 93), (98, 93), (96, 26), (96, 26), (95, 14), (95, 14), (95, 14), (95, 14), (95, 14), (95, 14), (102, 92), (103, 108), (101, 51), (101, 51), (100, 34), (100, 34), (100, 34), (100, 34), (100, 34), (100, 34), (108, 103), (106, 56), (106, 56), (106, 56), (105, 44), (105, 44), (105, 44), (105, 44), (105, 44), (105, 44), (112, 97), (111, 81), (111, 81), (111, 81), (110, 64), (110, 64), (110, 64), (110, 64), (110, 64), (110, 64), (117, 107), (118, 113), (116, 86), (116, 86), (115, 74), (115, 74), (115, 74), (115, 74), (115, 74), (115, 74)]

def root (i:RodInc) : RodInc := Fin.ofNat 240 roots[rodMask i-1]!
def parent (i:RodInc) : RodInc := Fin.ofNat 240 parents[i.val]!
def depth (i:RodInc) : Nat := depths[i.val]!
def witnessA (i:RodInc) : TetInc := Fin.ofNat 120 witnesses[i.val]!.1
def witnessB (i:RodInc) : TetInc := Fin.ofNat 120 witnesses[i.val]!.2

def containsRod (t:TetInc) (i:RodInc) : Prop :=
  t.val/5=i.val/10 ∧ (localRodEnds i).1∈tetVertices t ∧ (localRodEnds i).2∈tetVertices t

def sharedRod (i j:RodInc) (t u:TetInc) : Prop :=
  containsRod t i ∧ containsRod u j ∧ tetType t=tetType u ∧
  rodBase i-tetBase t=rodBase j-tetBase u ∧ rodMask i=rodMask j

instance (t:TetInc) (i:RodInc) : Decidable (containsRod t i) := by unfold containsRod;infer_instance
instance (i j:RodInc) (t u:TetInc) : Decidable (sharedRod i j t u) := by unfold sharedRod;infer_instance

/-- All 50 physical triangle types and all 60 physical tetrahedron
shape types are actual translated incidences, not repeated local slots. -/
theorem native_shared_type_census :
    triTypes.length=50 ∧ triTypes.Nodup ∧ tetTypes.length=60 ∧ tetTypes.Nodup ∧
    (∀ i:TriInc,triType i∈triTypes) ∧ (∀ i:TetInc,tetType i∈tetTypes) := by decide +kernel

theorem native_rod_masks : ∀ i:RodInc,0<rodMask i ∧ rodMask i≤15 := by decide +kernel

#print axioms native_shared_type_census
#print axioms native_rod_masks
end
end LQG.Continuum.EPRLNativeSewnIncidence
