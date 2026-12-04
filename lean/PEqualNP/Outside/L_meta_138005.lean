import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138005_aux
open PEqualNP.AndCount

def selectVars (U : List (Fin 8)) (B : Finset (Fin 8)) : Bool :=
  U.any (fun v => decide (v ∈ B))

def selectEarlier {k : Nat} (F : Finset (Fin k)) (i : Fin k)
    (val : Fin k → Bool) : Bool :=
  (List.finRange k).any (fun j => (decide (j ∈ F) && decide (j < i)) && val j)

def selectOutputs {k : Nat} (F : Finset (Fin k)) (val : Fin k → Bool) : Bool :=
  (List.finRange k).any (fun j => decide (j ∈ F) && val j)

lemma selectVars_eq (U : List (Fin 8)) (B : Finset (Fin 8)) :
    selectVars U B = decide (∃ v ∈ B, v ∈ U.toFinset) := by
  rw [Bool.eq_iff_iff]
  simp only [selectVars, List.any_eq_true, decide_eq_true_eq, List.mem_toFinset]
  exact ⟨fun ⟨v, hU, hB⟩ => ⟨v, hB, hU⟩, fun ⟨v, hB, hU⟩ => ⟨v, hU, hB⟩⟩

lemma selectEarlier_eq {k : Nat} (F : Finset (Fin k)) (i : Fin k) (val : Fin k → Bool) :
    selectEarlier F i val = decide (∃ j ∈ F, j < i ∧ val j = true) := by
  rw [Bool.eq_iff_iff]
  simp [selectEarlier, List.any_eq_true, Bool.and_eq_true, and_assoc]

lemma selectOutputs_eq {k : Nat} (F : Finset (Fin k)) (val : Fin k → Bool) :
    selectOutputs F val = decide (∃ j ∈ F, val j = true) := by
  rw [Bool.eq_iff_iff]
  simp [selectOutputs, List.any_eq_true, Bool.and_eq_true]

lemma reflectSide {k : Nat} (U : List (Fin 8)) (B : Finset (Fin 8))
    (F : Finset (Fin k)) (i : Fin k) (val : Fin k → Bool) :
    AndCountCircuit.sideTrue U.toFinset B F i val = (selectVars U B || selectEarlier F i val) := by
  rw [selectVars_eq, selectEarlier_eq, AndCountCircuit.sideTrue]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true]

def evalListGate (C : AndCountCircuit 8) (U : List (Fin 8)) :
    Nat → Fin C.size → Bool
  | 0, _ => false
  | f + 1, i =>
      (selectVars U (C.leftVars i) || selectEarlier (C.leftGates i) i (evalListGate C U f)) &&
      (selectVars U (C.rightVars i) || selectEarlier (C.rightGates i) i (evalListGate C U f))

lemma reflectFuel (C : AndCountCircuit 8) (U : List (Fin 8)) (f : Nat) (i : Fin C.size) :
    C.gateValFuel U.toFinset f i = evalListGate C U f i := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih =>
    have h := funext ih
    simp only [AndCountCircuit.gateValFuel, evalListGate, reflectSide, h]

def evalList (C : AndCountCircuit 8) (U : List (Fin 8)) : Bool :=
  selectVars U C.outVars || selectOutputs C.outGates (evalListGate C U C.size)

lemma reflectEval (C : AndCountCircuit 8) (U : List (Fin 8)) :
    C.eval U.toFinset = evalList C U := by
  have h : C.gateVal U.toFinset = evalListGate C U C.size := by
    funext j
    exact reflectFuel C U C.size j
  rw [AndCountCircuit.eval, evalList, ← h, selectVars_eq, selectOutputs_eq, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]

abbrev adjacent : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def Promised (I : Finset (Fin 8)) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, ¬ adjacent a b) ∧
  (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adjacent u a)

def world11 : List (Fin 8) := [0, 1, 3]
lemma promised11 : Promised world11.toFinset := by
  constructor
  · simp [world11, adjacent]
  · intro u hu
    fin_cases u
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨0, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

def world19 : List (Fin 8) := [0, 1, 4]
lemma promised19 : Promised world19.toFinset := by
  constructor
  · simp [world19, adjacent]
  · intro u hu
    fin_cases u
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

def world22 : List (Fin 8) := [1, 2, 4]
lemma promised22 : Promised world22.toFinset := by
  constructor
  · simp [world22, adjacent]
  · intro u hu
    fin_cases u
    · exact ⟨2, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨2, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

def world67 : List (Fin 8) := [0, 1, 6]
lemma promised67 : Promised world67.toFinset := by
  constructor
  · simp [world67, adjacent]
  · intro u hu
    fin_cases u
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨0, by decide, by decide⟩

def world132 : List (Fin 8) := [2, 7]
lemma promised132 : Promised world132.toFinset := by
  constructor
  · simp [world132, adjacent]
  · intro u hu
    fin_cases u
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hu (by decide)).elim

def world23 : List (Fin 8) := [0, 1, 2, 4]
lemma inserted23 : insert (2 : Fin 8) world19.toFinset = world23.toFinset := by decide +kernel
lemma absent23 : (2 : Fin 8) ∉ world19.toFinset := by decide +kernel

def world27 : List (Fin 8) := [0, 1, 3, 4]
lemma inserted27 : insert (4 : Fin 8) world11.toFinset = world27.toFinset := by decide +kernel
lemma absent27 : (4 : Fin 8) ∉ world11.toFinset := by decide +kernel

def world75 : List (Fin 8) := [0, 1, 3, 6]
lemma inserted75 : insert (6 : Fin 8) world11.toFinset = world75.toFinset := by decide +kernel
lemma absent75 : (6 : Fin 8) ∉ world11.toFinset := by decide +kernel

def world83 : List (Fin 8) := [0, 1, 4, 6]
lemma inserted83 : insert (6 : Fin 8) world19.toFinset = world83.toFinset := by decide +kernel
lemma absent83 : (6 : Fin 8) ∉ world19.toFinset := by decide +kernel

def world134 : List (Fin 8) := [1, 2, 7]
lemma inserted134 : insert (1 : Fin 8) world132.toFinset = world134.toFinset := by decide +kernel
lemma absent134 : (1 : Fin 8) ∉ world132.toFinset := by decide +kernel

lemma range0 : List.finRange 0 = [] := by decide +kernel
lemma eval0 (lv rv : Fin 0 → Finset (Fin 8)) (lg rg : Fin 0 → Finset (Fin 0))
    (ov : Finset (Fin 8)) (og : Finset (Fin 0)) (U : List (Fin 8)) :
    evalList (⟨0, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U =
      (selectVars U ov) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range0, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc]

lemma range1 : List.finRange 1 = [0] := by decide +kernel
lemma gateLt100 : decide ((0 : Fin 1) < 0) = false := by decide +kernel
lemma eval1 (lv rv : Fin 1 → Finset (Fin 8)) (lg rg : Fin 1 → Finset (Fin 1))
    (ov : Finset (Fin 8)) (og : Finset (Fin 1)) (U : List (Fin 8)) :
    evalList (⟨1, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U =
      (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range1, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt100]

lemma range2 : List.finRange 2 = [0, 1] := by decide +kernel
lemma gateLt200 : decide ((0 : Fin 2) < 0) = false := by decide +kernel
lemma gateLt210 : decide ((1 : Fin 2) < 0) = false := by decide +kernel
lemma gateLt201 : decide ((0 : Fin 2) < 1) = true := by decide +kernel
lemma gateLt211 : decide ((1 : Fin 2) < 1) = false := by decide +kernel
lemma eval2 (lv rv : Fin 2 → Finset (Fin 8)) (lg rg : Fin 2 → Finset (Fin 2))
    (ov : Finset (Fin 8)) (og : Finset (Fin 2)) (U : List (Fin 8)) :
    evalList (⟨2, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U =
      (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ og) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range2, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt200, gateLt210, gateLt201, gateLt211]

lemma range3 : List.finRange 3 = [0, 1, 2] := by decide +kernel
lemma gateLt300 : decide ((0 : Fin 3) < 0) = false := by decide +kernel
lemma gateLt310 : decide ((1 : Fin 3) < 0) = false := by decide +kernel
lemma gateLt320 : decide ((2 : Fin 3) < 0) = false := by decide +kernel
lemma gateLt301 : decide ((0 : Fin 3) < 1) = true := by decide +kernel
lemma gateLt311 : decide ((1 : Fin 3) < 1) = false := by decide +kernel
lemma gateLt321 : decide ((2 : Fin 3) < 1) = false := by decide +kernel
lemma gateLt302 : decide ((0 : Fin 3) < 2) = true := by decide +kernel
lemma gateLt312 : decide ((1 : Fin 3) < 2) = true := by decide +kernel
lemma gateLt322 : decide ((2 : Fin 3) < 2) = false := by decide +kernel
lemma eval3 (lv rv : Fin 3 → Finset (Fin 8)) (lg rg : Fin 3 → Finset (Fin 3))
    (ov : Finset (Fin 8)) (og : Finset (Fin 3)) (U : List (Fin 8)) :
    evalList (⟨3, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U =
      (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ og) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))) || (decide (2 ∈ og) && ((selectVars U (lv 2) || (decide (0 ∈ lg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) && (selectVars U (rv 2) || (decide (0 ∈ rg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range3, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt300, gateLt310, gateLt320, gateLt301, gateLt311, gateLt321, gateLt302, gateLt312, gateLt322]

def Contradiction0 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 : Bool),
    (o0 || o1 || o3) = false →
    (o0 || o1 || o4) = false →
    (o1 || o2 || o4) = false →
    (o0 || o1 || o6) = false →
    (o2 || o7) = false →
    (o0 || o1 || o2 || o4) = true →
    (o0 || o1 || o3 || o4) = true →
    (o0 || o1 || o3 || o6) = true →
    (o0 || o1 || o4 || o6) = true →
    (o1 || o2 || o7) = true →
    False

def Contradiction1 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 : Bool),
    (o0 || o1 || o3 || (z0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))) = false →
    (o0 || o1 || o4 || (z0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))) = false →
    (o1 || o2 || o4 || (z0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))) = false →
    (o0 || o1 || o6 || (z0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))) = false →
    (o2 || o7 || (z0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))) = false →
    (o0 || o1 || o2 || o4 || (z0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))) = true →
    (o0 || o1 || o3 || o4 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))) = true →
    (o0 || o1 || o3 || o6 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))) = true →
    (o0 || o1 || o4 || o6 || (z0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))) = true →
    (o1 || o2 || o7 || (z0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))) = true →
    False

def Contradiction2 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 : Bool),
    (o0 || o1 || o3 || (z0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))) || (z1 && ((l1v0 || l1v1 || l1v3 || (l1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))) && (r1v0 || r1v1 || r1v3 || (r1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))))))) = false →
    (o0 || o1 || o4 || (z0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))) && (r1v0 || r1v1 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))))))) = false →
    (o1 || o2 || o4 || (z0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))) || (z1 && ((l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))) && (r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))))))) = false →
    (o0 || o1 || o6 || (z0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))) && (r1v0 || r1v1 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))))))) = false →
    (o2 || o7 || (z0 && ((l0v2 || l0v7) && (r0v2 || r0v7))) || (z1 && ((l1v2 || l1v7 || (l1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))) && (r1v2 || r1v7 || (r1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7))))))) = false →
    (o0 || o1 || o2 || o4 || (z0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))) && (r1v0 || r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))))))) = true →
    (o0 || o1 || o3 || o4 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v3 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))) && (r1v0 || r1v1 || r1v3 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))))))) = true →
    (o0 || o1 || o3 || o6 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v3 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))) && (r1v0 || r1v1 || r1v3 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))))))) = true →
    (o0 || o1 || o4 || o6 || (z0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v4 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))) && (r1v0 || r1v1 || r1v4 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))))))) = true →
    (o1 || o2 || o7 || (z0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))) || (z1 && ((l1v1 || l1v2 || l1v7 || (l1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))) && (r1v1 || r1v2 || r1v7 || (r1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))))))) = true →
    False

def Contradiction3 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 : Bool),
    (o0 || o1 || o3 || (z0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))) || (z1 && ((l1v0 || l1v1 || l1v3 || (l1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))) && (r1v0 || r1v1 || r1v3 || (r1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))))) || (z2 && ((l2v0 || l2v1 || l2v3 || (l2g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))) || (l2g1 && ((l1v0 || l1v1 || l1v3 || (l1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))) && (r1v0 || r1v1 || r1v3 || (r1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))))))) && (r2v0 || r2v1 || r2v3 || (r2g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3))) || (r2g1 && ((l1v0 || l1v1 || l1v3 || (l1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))) && (r1v0 || r1v1 || r1v3 || (r1g0 && ((l0v0 || l0v1 || l0v3) && (r0v0 || r0v1 || r0v3)))))))))) = false →
    (o0 || o1 || o4 || (z0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))) && (r1v0 || r1v1 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))))) || (z2 && ((l2v0 || l2v1 || l2v4 || (l2g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))) || (l2g1 && ((l1v0 || l1v1 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))) && (r1v0 || r1v1 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))))))) && (r2v0 || r2v1 || r2v4 || (r2g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4))) || (r2g1 && ((l1v0 || l1v1 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))) && (r1v0 || r1v1 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v4) && (r0v0 || r0v1 || r0v4)))))))))) = false →
    (o1 || o2 || o4 || (z0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))) || (z1 && ((l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))) && (r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))))) || (z2 && ((l2v1 || l2v2 || l2v4 || (l2g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))) || (l2g1 && ((l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))) && (r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))))))) && (r2v1 || r2v2 || r2v4 || (r2g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4))) || (r2g1 && ((l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))) && (r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v1 || l0v2 || l0v4) && (r0v1 || r0v2 || r0v4)))))))))) = false →
    (o0 || o1 || o6 || (z0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))) && (r1v0 || r1v1 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))))) || (z2 && ((l2v0 || l2v1 || l2v6 || (l2g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))) || (l2g1 && ((l1v0 || l1v1 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))) && (r1v0 || r1v1 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))))))) && (r2v0 || r2v1 || r2v6 || (r2g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6))) || (r2g1 && ((l1v0 || l1v1 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))) && (r1v0 || r1v1 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v6) && (r0v0 || r0v1 || r0v6)))))))))) = false →
    (o2 || o7 || (z0 && ((l0v2 || l0v7) && (r0v2 || r0v7))) || (z1 && ((l1v2 || l1v7 || (l1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))) && (r1v2 || r1v7 || (r1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))))) || (z2 && ((l2v2 || l2v7 || (l2g0 && ((l0v2 || l0v7) && (r0v2 || r0v7))) || (l2g1 && ((l1v2 || l1v7 || (l1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))) && (r1v2 || r1v7 || (r1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7))))))) && (r2v2 || r2v7 || (r2g0 && ((l0v2 || l0v7) && (r0v2 || r0v7))) || (r2g1 && ((l1v2 || l1v7 || (l1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))) && (r1v2 || r1v7 || (r1g0 && ((l0v2 || l0v7) && (r0v2 || r0v7)))))))))) = false →
    (o0 || o1 || o2 || o4 || (z0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))) && (r1v0 || r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))))) || (z2 && ((l2v0 || l2v1 || l2v2 || l2v4 || (l2g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))) || (l2g1 && ((l1v0 || l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))) && (r1v0 || r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))))))) && (r2v0 || r2v1 || r2v2 || r2v4 || (r2g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4))) || (r2g1 && ((l1v0 || l1v1 || l1v2 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))) && (r1v0 || r1v1 || r1v2 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v2 || l0v4) && (r0v0 || r0v1 || r0v2 || r0v4)))))))))) = true →
    (o0 || o1 || o3 || o4 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))) || (z1 && ((l1v0 || l1v1 || l1v3 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))) && (r1v0 || r1v1 || r1v3 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))))) || (z2 && ((l2v0 || l2v1 || l2v3 || l2v4 || (l2g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))) || (l2g1 && ((l1v0 || l1v1 || l1v3 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))) && (r1v0 || r1v1 || r1v3 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))))))) && (r2v0 || r2v1 || r2v3 || r2v4 || (r2g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4))) || (r2g1 && ((l1v0 || l1v1 || l1v3 || l1v4 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))) && (r1v0 || r1v1 || r1v3 || r1v4 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v4) && (r0v0 || r0v1 || r0v3 || r0v4)))))))))) = true →
    (o0 || o1 || o3 || o6 || (z0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v3 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))) && (r1v0 || r1v1 || r1v3 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))))) || (z2 && ((l2v0 || l2v1 || l2v3 || l2v6 || (l2g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))) || (l2g1 && ((l1v0 || l1v1 || l1v3 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))) && (r1v0 || r1v1 || r1v3 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))))))) && (r2v0 || r2v1 || r2v3 || r2v6 || (r2g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6))) || (r2g1 && ((l1v0 || l1v1 || l1v3 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))) && (r1v0 || r1v1 || r1v3 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v3 || l0v6) && (r0v0 || r0v1 || r0v3 || r0v6)))))))))) = true →
    (o0 || o1 || o4 || o6 || (z0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))) || (z1 && ((l1v0 || l1v1 || l1v4 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))) && (r1v0 || r1v1 || r1v4 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))))) || (z2 && ((l2v0 || l2v1 || l2v4 || l2v6 || (l2g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))) || (l2g1 && ((l1v0 || l1v1 || l1v4 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))) && (r1v0 || r1v1 || r1v4 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))))))) && (r2v0 || r2v1 || r2v4 || r2v6 || (r2g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6))) || (r2g1 && ((l1v0 || l1v1 || l1v4 || l1v6 || (l1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))) && (r1v0 || r1v1 || r1v4 || r1v6 || (r1g0 && ((l0v0 || l0v1 || l0v4 || l0v6) && (r0v0 || r0v1 || r0v4 || r0v6)))))))))) = true →
    (o1 || o2 || o7 || (z0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))) || (z1 && ((l1v1 || l1v2 || l1v7 || (l1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))) && (r1v1 || r1v2 || r1v7 || (r1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))))) || (z2 && ((l2v1 || l2v2 || l2v7 || (l2g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))) || (l2g1 && ((l1v1 || l1v2 || l1v7 || (l1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))) && (r1v1 || r1v2 || r1v7 || (r1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))))))) && (r2v1 || r2v2 || r2v7 || (r2g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7))) || (r2g1 && ((l1v1 || l1v2 || l1v7 || (l1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))) && (r1v1 || r1v2 || r1v7 || (r1g0 && ((l0v1 || l0v2 || l0v7) && (r0v1 || r0v2 || r0v7)))))))))) = true →
    False

theorem finishBridge
    (contradiction0 : Contradiction0)
    (contradiction1 : Contradiction1)
    (contradiction2 : Contradiction2)
    (contradiction3 : Contradiction3)
    : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro existsCircuit
  rcases existsCircuit with ⟨⟨k, lv, lg, rv, rg, ov, og⟩, _, hb, evaluation⟩
  change k ≤ 3 at hb
  interval_cases k
  · refine contradiction0 (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval0] at h
      simpa only [world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval0] at h
      simpa only [world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval0] at h
      simpa only [world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval0] at h
      simpa only [world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval0] at h
      simpa only [world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval0] at h
      simpa only [world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 4 absent27
      rw [inserted27] at h
      rw [reflectEval, eval0] at h
      simpa only [world27, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval0] at h
      simpa only [world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval0] at h
      simpa only [world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval0] at h
      simpa only [world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction1 (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval1] at h
      simpa only [world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval1] at h
      simpa only [world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval1] at h
      simpa only [world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval1] at h
      simpa only [world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval1] at h
      simpa only [world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval1] at h
      simpa only [world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 4 absent27
      rw [inserted27] at h
      rw [reflectEval, eval1] at h
      simpa only [world27, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval1] at h
      simpa only [world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval1] at h
      simpa only [world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval1] at h
      simpa only [world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction2 (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (1 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) (decide (0 ∈ lv 1)) (decide (1 ∈ lv 1)) (decide (2 ∈ lv 1)) (decide (3 ∈ lv 1)) (decide (4 ∈ lv 1)) (decide (5 ∈ lv 1)) (decide (6 ∈ lv 1)) (decide (7 ∈ lv 1)) (decide (0 ∈ lg 1)) (decide (0 ∈ rv 1)) (decide (1 ∈ rv 1)) (decide (2 ∈ rv 1)) (decide (3 ∈ rv 1)) (decide (4 ∈ rv 1)) (decide (5 ∈ rv 1)) (decide (6 ∈ rv 1)) (decide (7 ∈ rv 1)) (decide (0 ∈ rg 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval2] at h
      simpa only [world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval2] at h
      simpa only [world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval2] at h
      simpa only [world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval2] at h
      simpa only [world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval2] at h
      simpa only [world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval2] at h
      simpa only [world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 4 absent27
      rw [inserted27] at h
      rw [reflectEval, eval2] at h
      simpa only [world27, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval2] at h
      simpa only [world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval2] at h
      simpa only [world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval2] at h
      simpa only [world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction3 (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (1 ∈ og)) (decide (2 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) (decide (0 ∈ lv 1)) (decide (1 ∈ lv 1)) (decide (2 ∈ lv 1)) (decide (3 ∈ lv 1)) (decide (4 ∈ lv 1)) (decide (5 ∈ lv 1)) (decide (6 ∈ lv 1)) (decide (7 ∈ lv 1)) (decide (0 ∈ lg 1)) (decide (0 ∈ rv 1)) (decide (1 ∈ rv 1)) (decide (2 ∈ rv 1)) (decide (3 ∈ rv 1)) (decide (4 ∈ rv 1)) (decide (5 ∈ rv 1)) (decide (6 ∈ rv 1)) (decide (7 ∈ rv 1)) (decide (0 ∈ rg 1)) (decide (0 ∈ lv 2)) (decide (1 ∈ lv 2)) (decide (2 ∈ lv 2)) (decide (3 ∈ lv 2)) (decide (4 ∈ lv 2)) (decide (5 ∈ lv 2)) (decide (6 ∈ lv 2)) (decide (7 ∈ lv 2)) (decide (0 ∈ lg 2)) (decide (1 ∈ lg 2)) (decide (0 ∈ rv 2)) (decide (1 ∈ rv 2)) (decide (2 ∈ rv 2)) (decide (3 ∈ rv 2)) (decide (4 ∈ rv 2)) (decide (5 ∈ rv 2)) (decide (6 ∈ rv 2)) (decide (7 ∈ rv 2)) (decide (0 ∈ rg 2)) (decide (1 ∈ rg 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval3] at h
      simpa only [world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval3] at h
      simpa only [world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval3] at h
      simpa only [world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval3] at h
      simpa only [world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval3] at h
      simpa only [world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval3] at h
      simpa only [world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 4 absent27
      rw [inserted27] at h
      rw [reflectEval, eval3] at h
      simpa only [world27, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval3] at h
      simpa only [world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval3] at h
      simpa only [world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval3] at h
      simpa only [world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h

end PEqualNP.Outside.L_meta_138005_aux

namespace PEqualNP.Outside.L_meta_138005_aux.Semantic

def columns : List Nat := [491,1007,564,193,358,0,392,528]

inductive OrFrom : List Nat → Nat → Prop where
  | nil : OrFrom [] 0
  | skip {w : Nat} {ws : List Nat} {m : Nat} (h : OrFrom ws m) : OrFrom (w :: ws) m
  | take {w : Nat} {ws : List Nat} {m : Nat} (h : OrFrom ws m) : OrFrom (w :: ws) (w ||| m)

def GateFrom (ws : List Nat) (g : Nat) : Prop :=
  ∃ l r, OrFrom ws l ∧ OrFrom ws r ∧ g = l &&& r

def SemanticImpossible : Prop :=
  ∀ g0 g1 g2 : Nat,
    GateFrom columns g0 →
    GateFrom (columns ++ [g0]) g1 →
    GateFrom (columns ++ [g0,g1]) g2 →
    OrFrom (columns ++ [g0,g1,g2]) 992 →
    False

def chosen (s : Bool) (x : Nat) : Nat := if s then x else 0

def baseMasks : List Nat := [0,193,358,392,457,487,491,494,495,528,564,721,757,886,920,956,985,1007,1015,1019,1021,1022,1023]
def firstMasks : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
def disjointMasks : Array Nat := #[4294967295,1431655765,858993459,286331153,252645135,84215045,50529027,16843009,16711935,5570645,3342387,1114129,983055,327685,196611,65537,65535,21845,13107,4369,3855,1285,771,257,255,85,51,17,15,5,3,1]

def pack (xs : List Nat) : Nat := xs.foldr (fun x acc => 2^x ||| acc) 0

theorem pack_bit (xs : List Nat) (x : Nat) : (pack xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [pack]
  | cons y ys ih =>
    change ((2^y ||| pack ys).testBit x = true ↔ x ∈ y :: ys)
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def sideMasks (a b : Nat) : List Nat :=
  baseMasks.flatMap (fun x => [x, x ||| a, x ||| b, x ||| a ||| b])

def firstCoverage : Bool :=
  let packed := pack firstMasks
  baseMasks.all (fun l => baseMasks.all (fun r => packed.testBit (l &&& r)))

def secondCoverage (a : Nat) (second : List Nat) : Bool :=
  let packed := pack second
  let sides := baseMasks.flatMap (fun x => [x, x ||| a])
  sides.all (fun l => sides.all (fun r => packed.testBit (l &&& r)))

def safeMask (m : Nat) : Nat := if m &&& 31 == 0 then m else 0

def needMask (a b : Nat) : Nat := 992 &&& (992 ^^^ (safeMask a ||| safeMask b))

def projection (need : Nat) (sides : List Nat) : List Nat :=
  (sides.filter (fun x => x &&& need == need)).map (fun x => x &&& 31)

def checkPair (a b : Nat) : Bool :=
  let packed := pack (projection (needMask a b) (sideMasks a b))
  (List.range 32).all (fun l => !packed.testBit l || (packed &&& disjointMasks[l]!) == 0)

def ValidFirst (a : Nat) : Prop :=
  ∃ second : List Nat, secondCoverage a second = true ∧ second.all (checkPair a) = true

theorem validListCons {a : Nat} {xs : List Nat} (ha : ValidFirst a)
    (hs : ∀ x ∈ xs, ValidFirst x) : ∀ x ∈ a :: xs, ValidFirst x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hs x hx

theorem baseClosed : columns.all
    (fun c => baseMasks.all (fun b => baseMasks.contains (c ||| b))) = true := by decide +kernel

theorem fromColumns {xs : List Nat} {m : Nat} (h : OrFrom xs m)
    (sub : ∀ c ∈ xs, c ∈ columns) : m ∈ baseMasks := by
  induction h with
  | nil => decide
  | skip h ih => exact ih (fun c hc => sub c (List.mem_cons_of_mem _ hc))
  | @take w ws m h ih =>
    have hw := sub w (List.mem_cons_self ..)
    have hm := ih (fun c hc => sub c (List.mem_cons_of_mem _ hc))
    have hc := List.all_eq_true.mp (List.all_eq_true.mp baseClosed w hw) m hm
    exact List.contains_iff_mem.mp hc

theorem orAppend {xs ys : List Nat} {m : Nat} (h : OrFrom (xs ++ ys) m) :
    ∃ a b, OrFrom xs a ∧ OrFrom ys b ∧ m = a ||| b := by
  induction xs generalizing m with
  | nil => exact ⟨0, m, .nil, h, (Nat.zero_or m).symm⟩
  | cons x xs ih =>
    change OrFrom (x :: (xs ++ ys)) m at h
    cases h with
    | skip h =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih h
      exact ⟨a, b, .skip ha, hb, rfl⟩
    | take h =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih h
      exact ⟨x ||| a, b, .take ha, hb, (Nat.or_assoc x a b).symm⟩

theorem orCons {w : Nat} {xs : List Nat} {m : Nat} (h : OrFrom (w :: xs) m) :
    ∃ s r, OrFrom xs r ∧ m = chosen s w ||| r := by
  cases h with
  | skip h => exact ⟨false, _, h, by simp [chosen]⟩
  | take h => exact ⟨true, _, h, rfl⟩

theorem orNil {m : Nat} (h : OrFrom [] m) : m = 0 := by cases h; rfl

theorem secondSide {a w : Nat} (h : OrFrom (columns ++ [a]) w) :
    w ∈ baseMasks.flatMap (fun x => [x, x ||| a]) := by
  obtain ⟨b, q, hb, hq, rfl⟩ := orAppend h
  obtain ⟨s, r, hr, rfl⟩ := orCons hq
  rw [orNil hr]
  refine List.mem_flatMap.mpr ⟨b, fromColumns hb (fun _ hc => hc), ?_⟩
  cases s <;> simp [chosen]

theorem thirdSide {a b w : Nat} (h : OrFrom (columns ++ [a,b]) w) : w ∈ sideMasks a b := by
  obtain ⟨x, q, hx, hq, rfl⟩ := orAppend h
  obtain ⟨s, r, hr, rfl⟩ := orCons hq
  obtain ⟨t, q, htail, rfl⟩ := orCons hr
  have hzero := orNil htail
  subst q
  refine List.mem_flatMap.mpr ⟨x, fromColumns hx (fun _ hc => hc), ?_⟩
  cases s <;> cases t <;> simp [chosen, ← Nat.or_assoc]

theorem orOutput {a b c : Nat} (h : OrFrom (columns ++ [a,b,c]) 992) :
    ∃ x ∈ baseMasks, ∃ s t u : Bool, x ||| chosen s a ||| chosen t b ||| chosen u c = 992 := by
  obtain ⟨x, q, hx, hq, he⟩ := orAppend h
  obtain ⟨s, r, hr, rfl⟩ := orCons hq
  obtain ⟨t, v, hv, rfl⟩ := orCons hr
  obtain ⟨u, w, hw, rfl⟩ := orCons hv
  have hzero := orNil hw
  subst w
  refine ⟨x, fromColumns hx (fun _ hc => hc), s, t, u, ?_⟩
  simpa only [Nat.or_zero, Nat.or_assoc] using he.symm

theorem baseSafe : baseMasks.all (fun x => x == 0 || x &&& 31 != 0) = true := by decide +kernel

theorem outputSafe {x a b c : Nat} {s t u : Bool} (hx : x ∈ baseMasks)
    (h : x ||| chosen s a ||| chosen t b ||| chosen u c = 992) :
    x = 0 ∧ chosen s a &&& 31 = 0 ∧ chosen t b &&& 31 = 0 ∧ chosen u c &&& 31 = 0 := by
  have hm := congrArg (fun y : Nat => y &&& 31) h
  simp only [Nat.and_or_distrib_right, show 992 &&& 31 = 0 by decide, Nat.or_eq_zero_iff] at hm
  obtain ⟨⟨⟨hn, ha⟩, hb⟩, hc⟩ := hm
  have hk := List.all_eq_true.mp baseSafe x hx
  simp [hn] at hk
  exact ⟨hk, ha, hb, hc⟩

theorem selectedSafe {a : Nat} {s : Bool} (h : chosen s a &&& 31 = 0) :
    chosen s a &&& safeMask a = chosen s a := by
  cases s with
  | false => simp [chosen]
  | true => simp [chosen, safeMask, show a &&& 31 = 0 from h]

theorem missingCovered {a b c : Nat} {s t u : Bool}
    (ha : chosen s a &&& 31 = 0) (hb : chosen t b &&& 31 = 0)
    (h : chosen s a ||| chosen t b ||| chosen u c = 992) :
    chosen u c &&& needMask a b = needMask a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x : Nat => x.testBit i) h
  have hai := congrArg (fun x : Nat => x.testBit i) (selectedSafe ha)
  have hbi := congrArg (fun x : Nat => x.testBit i) (selectedSafe hb)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, needMask] at hi hai hbi ⊢
  generalize (chosen s a).testBit i = aa at hi hai
  generalize (chosen t b).testBit i = bb at hi hbi
  generalize (chosen u c).testBit i = cc at hi ⊢
  generalize (safeMask a).testBit i = sa at hai ⊢
  generalize (safeMask b).testBit i = sb at hbi ⊢
  generalize (992 : Nat).testBit i = target at hi ⊢
  cases aa <;> cases bb <;> cases cc <;> cases sa <;> cases sb <;>
    cases target <;> simp_all

theorem hFirstCoverage : firstCoverage = true := by decide +kernel

def second0 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers0 : secondCoverage 0 second0 = true := by decide +kernel
theorem valid0 : (second0.all (checkPair 0)) = true := by decide +kernel
def second32 : List Nat := [0,32,36,64,96,100,128,160,192,193,224,225,228,229,256,288,292,320,352,354,356,358,384,392,416,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,544,548,560,564,592,624,628,656,688,692,705,720,721,737,741,752,753,756,757,784,816,820,848,870,880,882,884,886,904,912,920,936,940,944,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers32 : secondCoverage 32 second32 = true := by decide +kernel
theorem valid32 : (second32.all (checkPair 32)) = true := by decide +kernel
def second36 : List Nat := [0,32,36,64,100,128,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers36 : secondCoverage 36 second36 = true := by decide +kernel
theorem valid36 : (second36.all (checkPair 36)) = true := by decide +kernel
def second64 : List Nat := [0,32,36,64,96,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,576,592,612,624,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers64 : secondCoverage 64 second64 = true := by decide +kernel
theorem valid64 : (second64.all (checkPair 64)) = true := by decide +kernel
def second100 : List Nat := [0,32,36,64,96,100,128,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,612,624,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers100 : secondCoverage 100 second100 = true := by decide +kernel
theorem valid100 : (second100.all (checkPair 100)) = true := by decide +kernel
def second128 : List Nat := [0,32,36,64,100,128,160,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,640,656,676,688,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1005,1006,1007,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers128 : secondCoverage 128 second128 = true := by decide +kernel
theorem valid128 : (second128.all (checkPair 128)) = true := by decide +kernel
def second192 : List Nat := [0,32,36,64,100,128,192,193,224,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,704,705,720,721,740,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,998,999,1003,1004,1005,1006,1007,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers192 : secondCoverage 192 second192 = true := by decide +kernel
theorem valid192 : (second192.all (checkPair 192)) = true := by decide +kernel
def second193 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers193 : secondCoverage 193 second193 = true := by decide +kernel
theorem valid193 : (second193.all (checkPair 193)) = true := by decide +kernel
def second225 : List Nat := [0,32,36,64,96,100,128,160,192,193,224,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,624,628,656,688,692,705,720,721,737,741,752,753,756,757,784,820,848,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers225 : secondCoverage 225 second225 = true := by decide +kernel
theorem valid225 : (second225.all (checkPair 225)) = true := by decide +kernel
def second228 : List Nat := [0,32,36,64,100,128,164,192,193,224,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,740,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1004,1005,1006,1007,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers228 : secondCoverage 228 second228 = true := by decide +kernel
theorem valid228 : (second228.all (checkPair 228)) = true := by decide +kernel
def second229 : List Nat := [0,32,36,64,100,128,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers229 : secondCoverage 229 second229 = true := by decide +kernel
theorem valid229 : (second229.all (checkPair 229)) = true := by decide +kernel
def second256 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,288,292,320,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,768,784,804,816,820,848,870,882,884,886,904,912,920,940,948,952,956,961,969,976,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers256 : secondCoverage 256 second256 = true := by decide +kernel
theorem valid256 : (second256.all (checkPair 256)) = true := by decide +kernel
def second292 : List Nat := [0,32,36,64,100,128,164,192,193,225,228,229,256,288,292,320,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,804,816,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers292 : secondCoverage 292 second292 = true := by decide +kernel
theorem valid292 : (second292.all (checkPair 292)) = true := by decide +kernel
def second320 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,832,848,868,870,880,882,884,886,904,912,920,940,948,952,956,961,968,969,976,977,984,985,997,999,1003,1004,1005,1006,1007,1009,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers320 : secondCoverage 320 second320 = true := by decide +kernel
theorem valid320 : (second320.all (checkPair 320)) = true := by decide +kernel
def second354 : List Nat := [0,32,36,64,96,100,128,192,193,224,225,228,229,256,288,292,320,352,354,356,358,384,392,416,420,424,428,449,456,457,481,482,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,624,628,656,692,705,720,721,741,752,753,756,757,784,816,820,848,866,870,880,882,884,886,904,912,920,940,944,948,952,956,969,977,984,985,995,999,1002,1003,1005,1006,1007,1009,1010,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers354 : secondCoverage 354 second354 = true := by decide +kernel
theorem valid354 : (second354.all (checkPair 354)) = true := by decide +kernel
def second356 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,868,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1004,1005,1006,1007,1009,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers356 : secondCoverage 356 second356 = true := by decide +kernel
theorem valid356 : (second356.all (checkPair 356)) = true := by decide +kernel
def second358 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers358 : secondCoverage 358 second358 = true := by decide +kernel
theorem valid358 : (second358.all (checkPair 358)) = true := by decide +kernel
def second384 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,416,420,424,428,448,449,456,457,481,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,896,904,912,920,932,940,944,948,952,956,961,969,976,977,984,985,997,998,999,1003,1005,1006,1007,1009,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers384 : secondCoverage 384 second384 = true := by decide +kernel
theorem valid384 : (second384.all (checkPair 384)) = true := by decide +kernel
def second392 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers392 : secondCoverage 392 second392 = true := by decide +kernel
theorem valid392 : (second392.all (checkPair 392)) = true := by decide +kernel
def second420 : List Nat := [0,32,36,64,100,128,164,192,193,225,228,229,256,292,320,354,356,358,384,392,416,420,424,428,448,449,456,457,481,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,932,940,944,948,952,956,969,976,977,984,985,997,998,999,1003,1005,1006,1007,1009,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers420 : secondCoverage 420 second420 = true := by decide +kernel
theorem valid420 : (second420.all (checkPair 420)) = true := by decide +kernel
def second424 : List Nat := [0,32,36,64,100,128,160,192,193,225,228,229,256,288,292,320,352,354,356,358,384,392,416,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,688,692,705,720,721,741,753,756,757,784,816,820,848,870,880,882,884,886,904,912,920,936,940,944,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers424 : secondCoverage 424 second424 = true := by decide +kernel
theorem valid424 : (second424.all (checkPair 424)) = true := by decide +kernel
def second428 : List Nat := [0,32,36,64,100,128,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers428 : secondCoverage 428 second428 = true := by decide +kernel
theorem valid428 : (second428.all (checkPair 428)) = true := by decide +kernel
def second449 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,961,969,976,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers449 : secondCoverage 449 second449 = true := by decide +kernel
theorem valid449 : (second449.all (checkPair 449)) = true := by decide +kernel
def second456 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers456 : secondCoverage 456 second456 = true := by decide +kernel
theorem valid456 : (second456.all (checkPair 456)) = true := by decide +kernel
def second457 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers457 : secondCoverage 457 second457 = true := by decide +kernel
theorem valid457 : (second457.all (checkPair 457)) = true := by decide +kernel
def second483 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,416,420,424,428,449,456,457,481,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,944,948,952,956,969,977,984,985,995,999,1003,1005,1006,1007,1009,1010,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers483 : secondCoverage 483 second483 = true := by decide +kernel
theorem valid483 : (second483.all (checkPair 483)) = true := by decide +kernel
def second485 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers485 : secondCoverage 485 second485 = true := by decide +kernel
theorem valid485 : (second485.all (checkPair 485)) = true := by decide +kernel
def second486 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1005,1006,1007,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers486 : secondCoverage 486 second486 = true := by decide +kernel
theorem valid486 : (second486.all (checkPair 486)) = true := by decide +kernel
def second487 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers487 : secondCoverage 487 second487 = true := by decide +kernel
theorem valid487 : (second487.all (checkPair 487)) = true := by decide +kernel
def second489 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers489 : secondCoverage 489 second489 = true := by decide +kernel
theorem valid489 : (second489.all (checkPair 489)) = true := by decide +kernel
def second490 : List Nat := [0,32,36,64,100,128,192,193,224,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,482,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1002,1003,1005,1006,1007,1010,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers490 : secondCoverage 490 second490 = true := by decide +kernel
theorem valid490 : (second490.all (checkPair 490)) = true := by decide +kernel
def second491 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers491 : secondCoverage 491 second491 = true := by decide +kernel
theorem valid491 : (second491.all (checkPair 491)) = true := by decide +kernel
def second492 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers492 : secondCoverage 492 second492 = true := by decide +kernel
theorem valid492 : (second492.all (checkPair 492)) = true := by decide +kernel
def second493 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers493 : secondCoverage 493 second493 = true := by decide +kernel
theorem valid493 : (second493.all (checkPair 493)) = true := by decide +kernel
def second494 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers494 : secondCoverage 494 second494 = true := by decide +kernel
theorem valid494 : (second494.all (checkPair 494)) = true := by decide +kernel
def second495 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers495 : secondCoverage 495 second495 = true := by decide +kernel
theorem valid495 : (second495.all (checkPair 495)) = true := by decide +kernel
def second512 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,576,592,612,628,640,656,692,704,705,720,721,737,740,741,753,756,757,768,784,804,820,832,848,866,868,870,882,884,886,896,904,912,920,932,936,940,948,952,956,961,968,969,977,984,985,995,997,998,999,1001,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers512 : secondCoverage 512 second512 = true := by decide +kernel
theorem valid512 : (second512.all (checkPair 512)) = true := by decide +kernel
def second528 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers528 : secondCoverage 528 second528 = true := by decide +kernel
theorem valid528 : (second528.all (checkPair 528)) = true := by decide +kernel
def second548 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,576,592,612,628,640,656,676,692,704,705,720,721,737,740,741,753,756,757,768,784,804,820,832,848,866,868,870,882,884,886,896,904,912,920,932,936,940,948,952,956,961,968,969,977,984,985,995,997,998,999,1001,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers548 : secondCoverage 548 second548 = true := by decide +kernel
theorem valid548 : (second548.all (checkPair 548)) = true := by decide +kernel
def second560 : List Nat := [0,32,36,64,96,100,128,192,193,224,225,228,229,256,288,292,320,352,354,356,358,384,392,416,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,544,548,560,564,592,624,628,656,688,692,705,720,721,737,741,752,753,756,757,784,816,820,848,870,880,882,884,886,904,912,920,936,940,944,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers560 : secondCoverage 560 second560 = true := by decide +kernel
theorem valid560 : (second560.all (checkPair 560)) = true := by decide +kernel
def second564 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers564 : secondCoverage 564 second564 = true := by decide +kernel
theorem valid564 : (second564.all (checkPair 564)) = true := by decide +kernel
def second592 : List Nat := [0,32,36,64,96,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,576,592,612,624,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers592 : secondCoverage 592 second592 = true := by decide +kernel
theorem valid592 : (second592.all (checkPair 592)) = true := by decide +kernel
def second628 : List Nat := [0,32,36,64,96,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,612,624,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers628 : secondCoverage 628 second628 = true := by decide +kernel
theorem valid628 : (second628.all (checkPair 628)) = true := by decide +kernel
def second656 : List Nat := [0,32,36,64,100,128,160,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,640,656,676,688,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1005,1006,1007,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers656 : secondCoverage 656 second656 = true := by decide +kernel
theorem valid656 : (second656.all (checkPair 656)) = true := by decide +kernel
def second692 : List Nat := [0,32,36,64,100,128,160,164,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,676,688,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1005,1006,1007,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers692 : secondCoverage 692 second692 = true := by decide +kernel
theorem valid692 : (second692.all (checkPair 692)) = true := by decide +kernel
def second705 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,576,592,628,640,656,692,704,705,720,721,737,741,753,756,757,784,820,832,848,866,870,882,884,886,896,904,912,920,932,936,940,948,952,956,961,968,969,977,984,985,995,997,998,999,1001,1002,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers705 : secondCoverage 705 second705 = true := by decide +kernel
theorem valid705 : (second705.all (checkPair 705)) = true := by decide +kernel
def second720 : List Nat := [0,32,36,64,100,128,192,193,224,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,704,705,720,721,740,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,998,999,1003,1004,1005,1006,1007,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers720 : secondCoverage 720 second720 = true := by decide +kernel
theorem valid720 : (second720.all (checkPair 720)) = true := by decide +kernel
def second721 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers721 : secondCoverage 721 second721 = true := by decide +kernel
theorem valid721 : (second721.all (checkPair 721)) = true := by decide +kernel
def second741 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,612,628,640,656,676,692,705,720,721,737,740,741,753,756,757,784,820,848,868,870,882,884,886,896,904,912,920,932,940,948,952,956,961,969,977,984,985,995,997,998,999,1001,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers741 : secondCoverage 741 second741 = true := by decide +kernel
theorem valid741 : (second741.all (checkPair 741)) = true := by decide +kernel
def second753 : List Nat := [0,32,36,64,96,100,128,192,193,224,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,624,628,656,688,692,705,720,721,737,741,752,753,756,757,784,820,848,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers753 : secondCoverage 753 second753 = true := by decide +kernel
theorem valid753 : (second753.all (checkPair 753)) = true := by decide +kernel
def second756 : List Nat := [0,32,36,64,100,128,192,193,224,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,740,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1004,1005,1006,1007,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers756 : secondCoverage 756 second756 = true := by decide +kernel
theorem valid756 : (second756.all (checkPair 756)) = true := by decide +kernel
def second757 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers757 : secondCoverage 757 second757 = true := by decide +kernel
theorem valid757 : (second757.all (checkPair 757)) = true := by decide +kernel
def second784 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,288,292,320,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,768,784,804,816,820,848,870,882,884,886,904,912,920,940,948,952,956,961,969,976,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers784 : secondCoverage 784 second784 = true := by decide +kernel
theorem valid784 : (second784.all (checkPair 784)) = true := by decide +kernel
def second820 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,288,292,320,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,804,816,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers820 : secondCoverage 820 second820 = true := by decide +kernel
theorem valid820 : (second820.all (checkPair 820)) = true := by decide +kernel
def second848 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,832,848,868,870,880,882,884,886,904,912,920,940,948,952,956,961,968,969,976,977,984,985,997,999,1003,1004,1005,1006,1007,1009,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers848 : secondCoverage 848 second848 = true := by decide +kernel
theorem valid848 : (second848.all (checkPair 848)) = true := by decide +kernel
def second870 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,576,592,612,628,656,692,704,705,720,721,740,741,753,756,757,768,784,804,820,832,848,866,868,870,882,884,886,896,904,912,920,932,940,948,952,956,961,968,969,977,984,985,995,997,998,999,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers870 : secondCoverage 870 second870 = true := by decide +kernel
theorem valid870 : (second870.all (checkPair 870)) = true := by decide +kernel
def second882 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,624,628,656,692,705,720,721,741,752,753,756,757,784,816,820,848,866,870,880,882,884,886,904,912,920,940,944,948,952,956,969,977,984,985,995,999,1002,1003,1005,1006,1007,1009,1010,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers882 : secondCoverage 882 second882 = true := by decide +kernel
theorem valid882 : (second882.all (checkPair 882)) = true := by decide +kernel
def second884 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,868,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1004,1005,1006,1007,1009,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers884 : secondCoverage 884 second884 = true := by decide +kernel
theorem valid884 : (second884.all (checkPair 884)) = true := by decide +kernel
def second886 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers886 : secondCoverage 886 second886 = true := by decide +kernel
theorem valid886 : (second886.all (checkPair 886)) = true := by decide +kernel
def second904 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,592,628,640,656,692,704,705,720,721,737,740,741,753,756,757,768,784,820,832,848,866,870,882,884,886,896,904,912,920,936,940,948,952,956,961,968,969,977,984,985,995,998,999,1001,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers904 : secondCoverage 904 second904 = true := by decide +kernel
theorem valid904 : (second904.all (checkPair 904)) = true := by decide +kernel
def second912 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,416,420,424,428,448,449,456,457,481,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,896,904,912,920,932,940,944,948,952,956,961,969,976,977,984,985,997,998,999,1003,1005,1006,1007,1009,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers912 : secondCoverage 912 second912 = true := by decide +kernel
theorem valid912 : (second912.all (checkPair 912)) = true := by decide +kernel
def second920 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers920 : secondCoverage 920 second920 = true := by decide +kernel
theorem valid920 : (second920.all (checkPair 920)) = true := by decide +kernel
def second940 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,640,656,676,692,704,705,720,721,740,741,753,756,757,784,804,820,848,868,870,882,884,886,904,912,920,932,936,940,948,952,956,968,969,977,984,985,997,998,999,1001,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers940 : secondCoverage 940 second940 = true := by decide +kernel
theorem valid940 : (second940.all (checkPair 940)) = true := by decide +kernel
def second948 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,416,420,424,428,448,449,456,457,481,482,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,932,940,944,948,952,956,969,976,977,984,985,997,998,999,1003,1005,1006,1007,1009,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers948 : secondCoverage 948 second948 = true := by decide +kernel
theorem valid948 : (second948.all (checkPair 948)) = true := by decide +kernel
def second952 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,288,292,320,352,354,356,358,384,392,416,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,688,692,705,720,721,741,753,756,757,784,816,820,848,870,880,882,884,886,904,912,920,936,940,944,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers952 : secondCoverage 952 second952 = true := by decide +kernel
theorem valid952 : (second952.all (checkPair 952)) = true := by decide +kernel
def second956 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers956 : secondCoverage 956 second956 = true := by decide +kernel
theorem valid956 : (second956.all (checkPair 956)) = true := by decide +kernel
def second969 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,592,628,656,692,705,720,721,737,741,753,756,757,784,820,832,848,866,870,882,884,886,904,912,920,936,940,948,952,956,961,968,969,977,984,985,995,999,1001,1002,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers969 : secondCoverage 969 second969 = true := by decide +kernel
theorem valid969 : (second969.all (checkPair 969)) = true := by decide +kernel
def second977 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,961,969,976,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers977 : secondCoverage 977 second977 = true := by decide +kernel
theorem valid977 : (second977.all (checkPair 977)) = true := by decide +kernel
def second984 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,976,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers984 : secondCoverage 984 second984 = true := by decide +kernel
theorem valid984 : (second984.all (checkPair 984)) = true := by decide +kernel
def second985 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers985 : secondCoverage 985 second985 = true := by decide +kernel
theorem valid985 : (second985.all (checkPair 985)) = true := by decide +kernel
def second999 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,896,904,912,920,932,940,948,952,956,961,969,977,984,985,995,997,998,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers999 : secondCoverage 999 second999 = true := by decide +kernel
theorem valid999 : (second999.all (checkPair 999)) = true := by decide +kernel
def second1003 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,544,548,560,564,592,628,656,692,705,720,721,737,741,753,756,757,784,820,848,866,870,882,884,886,904,912,920,936,940,948,952,956,969,977,984,985,995,999,1001,1002,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1003 : secondCoverage 1003 second1003 = true := by decide +kernel
theorem valid1003 : (second1003.all (checkPair 1003)) = true := by decide +kernel
def second1005 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,868,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1001,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1005 : secondCoverage 1005 second1005 = true := by decide +kernel
theorem valid1005 : (second1005.all (checkPair 1005)) = true := by decide +kernel
def second1006 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,704,705,720,721,740,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,968,969,977,984,985,998,999,1002,1003,1004,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1006 : secondCoverage 1006 second1006 = true := by decide +kernel
theorem valid1006 : (second1006.all (checkPair 1006)) = true := by decide +kernel
def second1007 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1007 : secondCoverage 1007 second1007 = true := by decide +kernel
theorem valid1007 : (second1007.all (checkPair 1007)) = true := by decide +kernel
def second1011 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,944,948,952,956,969,977,984,985,995,999,1003,1005,1006,1007,1009,1010,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1011 : secondCoverage 1011 second1011 = true := by decide +kernel
theorem valid1011 : (second1011.all (checkPair 1011)) = true := by decide +kernel
def second1013 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,481,483,484,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,997,999,1003,1005,1006,1007,1009,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1013 : secondCoverage 1013 second1013 = true := by decide +kernel
theorem valid1013 : (second1013.all (checkPair 1013)) = true := by decide +kernel
def second1014 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,448,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,976,977,984,985,998,999,1003,1005,1006,1007,1010,1011,1012,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1014 : secondCoverage 1014 second1014 = true := by decide +kernel
theorem valid1014 : (second1014.all (checkPair 1014)) = true := by decide +kernel
def second1015 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1015 : secondCoverage 1015 second1015 = true := by decide +kernel
theorem valid1015 : (second1015.all (checkPair 1015)) = true := by decide +kernel
def second1017 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,352,354,356,358,384,392,420,424,428,449,456,457,481,483,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,880,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1001,1003,1005,1006,1007,1009,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers1017 : secondCoverage 1017 second1017 = true := by decide +kernel
theorem valid1017 : (second1017.all (checkPair 1017)) = true := by decide +kernel
def second1018 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,482,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,752,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1002,1003,1005,1006,1007,1010,1011,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers1018 : secondCoverage 1018 second1018 = true := by decide +kernel
theorem valid1018 : (second1018.all (checkPair 1018)) = true := by decide +kernel
def second1019 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1019 : secondCoverage 1019 second1019 = true := by decide +kernel
theorem valid1019 : (second1019.all (checkPair 1019)) = true := by decide +kernel
def second1020 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,484,485,486,487,488,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1004,1005,1006,1007,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem covers1020 : secondCoverage 1020 second1020 = true := by decide +kernel
theorem valid1020 : (second1020.all (checkPair 1020)) = true := by decide +kernel
def second1021 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1021 : secondCoverage 1021 second1021 = true := by decide +kernel
theorem valid1021 : (second1021.all (checkPair 1021)) = true := by decide +kernel
def second1022 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1022 : secondCoverage 1022 second1022 = true := by decide +kernel
theorem valid1022 : (second1022.all (checkPair 1022)) = true := by decide +kernel
def second1023 : List Nat := [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023]
theorem covers1023 : secondCoverage 1023 second1023 = true := by decide +kernel
theorem valid1023 : (second1023.all (checkPair 1023)) = true := by decide +kernel
theorem allFirst : ∀ a ∈ firstMasks, ValidFirst a := by
  change ∀ a ∈ [0,32,36,64,100,128,192,193,225,228,229,256,292,320,354,356,358,384,392,420,424,428,449,456,457,483,485,486,487,489,490,491,492,493,494,495,512,528,548,560,564,592,628,656,692,705,720,721,741,753,756,757,784,820,848,870,882,884,886,904,912,920,940,948,952,956,969,977,984,985,999,1003,1005,1006,1007,1011,1013,1014,1015,1017,1018,1019,1020,1021,1022,1023], ValidFirst a
  refine validListCons ⟨second0, covers0, valid0⟩ ?_
  refine validListCons ⟨second32, covers32, valid32⟩ ?_
  refine validListCons ⟨second36, covers36, valid36⟩ ?_
  refine validListCons ⟨second64, covers64, valid64⟩ ?_
  refine validListCons ⟨second100, covers100, valid100⟩ ?_
  refine validListCons ⟨second128, covers128, valid128⟩ ?_
  refine validListCons ⟨second192, covers192, valid192⟩ ?_
  refine validListCons ⟨second193, covers193, valid193⟩ ?_
  refine validListCons ⟨second225, covers225, valid225⟩ ?_
  refine validListCons ⟨second228, covers228, valid228⟩ ?_
  refine validListCons ⟨second229, covers229, valid229⟩ ?_
  refine validListCons ⟨second256, covers256, valid256⟩ ?_
  refine validListCons ⟨second292, covers292, valid292⟩ ?_
  refine validListCons ⟨second320, covers320, valid320⟩ ?_
  refine validListCons ⟨second354, covers354, valid354⟩ ?_
  refine validListCons ⟨second356, covers356, valid356⟩ ?_
  refine validListCons ⟨second358, covers358, valid358⟩ ?_
  refine validListCons ⟨second384, covers384, valid384⟩ ?_
  refine validListCons ⟨second392, covers392, valid392⟩ ?_
  refine validListCons ⟨second420, covers420, valid420⟩ ?_
  refine validListCons ⟨second424, covers424, valid424⟩ ?_
  refine validListCons ⟨second428, covers428, valid428⟩ ?_
  refine validListCons ⟨second449, covers449, valid449⟩ ?_
  refine validListCons ⟨second456, covers456, valid456⟩ ?_
  refine validListCons ⟨second457, covers457, valid457⟩ ?_
  refine validListCons ⟨second483, covers483, valid483⟩ ?_
  refine validListCons ⟨second485, covers485, valid485⟩ ?_
  refine validListCons ⟨second486, covers486, valid486⟩ ?_
  refine validListCons ⟨second487, covers487, valid487⟩ ?_
  refine validListCons ⟨second489, covers489, valid489⟩ ?_
  refine validListCons ⟨second490, covers490, valid490⟩ ?_
  refine validListCons ⟨second491, covers491, valid491⟩ ?_
  refine validListCons ⟨second492, covers492, valid492⟩ ?_
  refine validListCons ⟨second493, covers493, valid493⟩ ?_
  refine validListCons ⟨second494, covers494, valid494⟩ ?_
  refine validListCons ⟨second495, covers495, valid495⟩ ?_
  refine validListCons ⟨second512, covers512, valid512⟩ ?_
  refine validListCons ⟨second528, covers528, valid528⟩ ?_
  refine validListCons ⟨second548, covers548, valid548⟩ ?_
  refine validListCons ⟨second560, covers560, valid560⟩ ?_
  refine validListCons ⟨second564, covers564, valid564⟩ ?_
  refine validListCons ⟨second592, covers592, valid592⟩ ?_
  refine validListCons ⟨second628, covers628, valid628⟩ ?_
  refine validListCons ⟨second656, covers656, valid656⟩ ?_
  refine validListCons ⟨second692, covers692, valid692⟩ ?_
  refine validListCons ⟨second705, covers705, valid705⟩ ?_
  refine validListCons ⟨second720, covers720, valid720⟩ ?_
  refine validListCons ⟨second721, covers721, valid721⟩ ?_
  refine validListCons ⟨second741, covers741, valid741⟩ ?_
  refine validListCons ⟨second753, covers753, valid753⟩ ?_
  refine validListCons ⟨second756, covers756, valid756⟩ ?_
  refine validListCons ⟨second757, covers757, valid757⟩ ?_
  refine validListCons ⟨second784, covers784, valid784⟩ ?_
  refine validListCons ⟨second820, covers820, valid820⟩ ?_
  refine validListCons ⟨second848, covers848, valid848⟩ ?_
  refine validListCons ⟨second870, covers870, valid870⟩ ?_
  refine validListCons ⟨second882, covers882, valid882⟩ ?_
  refine validListCons ⟨second884, covers884, valid884⟩ ?_
  refine validListCons ⟨second886, covers886, valid886⟩ ?_
  refine validListCons ⟨second904, covers904, valid904⟩ ?_
  refine validListCons ⟨second912, covers912, valid912⟩ ?_
  refine validListCons ⟨second920, covers920, valid920⟩ ?_
  refine validListCons ⟨second940, covers940, valid940⟩ ?_
  refine validListCons ⟨second948, covers948, valid948⟩ ?_
  refine validListCons ⟨second952, covers952, valid952⟩ ?_
  refine validListCons ⟨second956, covers956, valid956⟩ ?_
  refine validListCons ⟨second969, covers969, valid969⟩ ?_
  refine validListCons ⟨second977, covers977, valid977⟩ ?_
  refine validListCons ⟨second984, covers984, valid984⟩ ?_
  refine validListCons ⟨second985, covers985, valid985⟩ ?_
  refine validListCons ⟨second999, covers999, valid999⟩ ?_
  refine validListCons ⟨second1003, covers1003, valid1003⟩ ?_
  refine validListCons ⟨second1005, covers1005, valid1005⟩ ?_
  refine validListCons ⟨second1006, covers1006, valid1006⟩ ?_
  refine validListCons ⟨second1007, covers1007, valid1007⟩ ?_
  refine validListCons ⟨second1011, covers1011, valid1011⟩ ?_
  refine validListCons ⟨second1013, covers1013, valid1013⟩ ?_
  refine validListCons ⟨second1014, covers1014, valid1014⟩ ?_
  refine validListCons ⟨second1015, covers1015, valid1015⟩ ?_
  refine validListCons ⟨second1017, covers1017, valid1017⟩ ?_
  refine validListCons ⟨second1018, covers1018, valid1018⟩ ?_
  refine validListCons ⟨second1019, covers1019, valid1019⟩ ?_
  refine validListCons ⟨second1020, covers1020, valid1020⟩ ?_
  refine validListCons ⟨second1021, covers1021, valid1021⟩ ?_
  refine validListCons ⟨second1022, covers1022, valid1022⟩ ?_
  refine validListCons ⟨second1023, covers1023, valid1023⟩ ?_
  exact fun _ h => False.elim (List.not_mem_nil h)

theorem firstComplete {a : Nat} (h : GateFrom columns a) : a ∈ firstMasks := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  apply (pack_bit firstMasks (l &&& r)).mp
  exact List.all_eq_true.mp (List.all_eq_true.mp hFirstCoverage l (fromColumns hl (fun _ hm => hm)))
    r (fromColumns hr (fun _ hm => hm))

theorem secondComplete {a b : Nat} {xs : List Nat} (h : GateFrom (columns ++ [a]) b)
    (hc : secondCoverage a xs = true) : b ∈ xs := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  apply (pack_bit xs (l &&& r)).mp
  exact List.all_eq_true.mp (List.all_eq_true.mp hc l (secondSide hl)) r (secondSide hr)

def disjointCoverage : Bool :=
  (List.range 32).all fun l => (List.range 32).all fun r =>
    (l &&& r != 0) || disjointMasks[l]!.testBit r

theorem disjointCoverageValid : disjointCoverage = true := by decide +kernel

theorem maskDisjoint {l r : Nat} (hl : l < 32) (hr : r < 32) (h : l &&& r = 0) :
    disjointMasks[l]!.testBit r = true := by
  have hm := List.all_eq_true.mp (List.all_eq_true.mp disjointCoverageValid l (List.mem_range.mpr hl))
    r (List.mem_range.mpr hr)
  simpa [h] using hm

theorem checkExcludes {a b l r : Nat} (hCheck : checkPair a b = true)
    (hl : l ∈ sideMasks a b) (hr : r ∈ sideMasks a b)
    (hlNeed : l &&& needMask a b = needMask a b) (hrNeed : r &&& needMask a b = needMask a b)
    (hbad : (l &&& 31) &&& (r &&& 31) = 0) : False := by
  let packed := pack (projection (needMask a b) (sideMasks a b))
  let lp := l &&& 31
  let rp := r &&& 31
  have hlBound : lp < 32 := Nat.lt_succ_of_le Nat.and_le_right
  have hrBound : rp < 32 := Nat.lt_succ_of_le Nat.and_le_right
  have hlMem : packed.testBit lp = true := by
    apply (pack_bit _ _).mpr
    exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hlNeed]⟩, rfl⟩
  have hrMem : packed.testBit rp = true := by
    apply (pack_bit _ _).mpr
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hrNeed]⟩, rfl⟩
  have hZero : (packed &&& disjointMasks[lp]!) = 0 := by
    have h := List.all_eq_true.mp hCheck lp (List.mem_range.mpr hlBound)
    change (!packed.testBit lp || (packed &&& disjointMasks[lp]!) == 0) = true at h
    simpa [hlMem] using h
  have hit := congrArg (fun x : Nat => x.testBit rp) hZero
  simp [Nat.testBit_and, hrMem, maskDisjoint hlBound hrBound hbad] at hit

theorem factorNeed {l r needed : Nat} (h : (l &&& r) &&& needed = needed) :
    l &&& needed = needed ∧ r &&& needed = needed := by
  constructor
  · calc
      l &&& needed = l &&& ((l &&& r) &&& needed) := congrArg (fun x => l &&& x) h.symm
      _ = (l &&& r) &&& needed := by rw [← Nat.and_assoc l (l &&& r), ← Nat.and_assoc l l, Nat.and_self]
      _ = needed := h
  · calc
      r &&& needed = r &&& ((l &&& r) &&& needed) := congrArg (fun x => r &&& x) h.symm
      _ = (l &&& r) &&& needed := by rw [← Nat.and_assoc, Nat.and_comm l r, ← Nat.and_assoc r r, Nat.and_self]
      _ = needed := h

theorem factorNeg (l r : Nat) : (l &&& 31) &&& (r &&& 31) = (l &&& r) &&& 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  generalize l.testBit i = a
  generalize r.testBit i = b
  generalize (31 : Nat).testBit i = c
  cases a <;> cases b <;> cases c <;> decide

theorem zeroSide (a b : Nat) : 0 ∈ sideMasks a b := by
  exact List.mem_flatMap.mpr ⟨0, by decide, List.mem_cons_self ..⟩

theorem semanticImpossible : SemanticImpossible := by
  intro a b c ha hb hc hOut
  obtain ⟨xs, covers, valid⟩ := allFirst a (firstComplete ha)
  have hCheck := List.all_eq_true.mp valid b (secondComplete hb covers)
  obtain ⟨x, hx, s, t, u, hOutput⟩ := orOutput hOut
  obtain ⟨h0, hnA, hnB, hnC⟩ := outputSafe hx hOutput
  have hOut' : chosen s a ||| chosen t b ||| chosen u c = 992 := by simpa [h0] using hOutput
  have hNeed := missingCovered hnA hnB hOut'
  cases u with
  | false =>
    have hEmpty : needMask a b = 0 := by simpa [chosen] using hNeed.symm
    exact checkExcludes hCheck (zeroSide a b) (zeroSide a b) (by simp [hEmpty])
      (by simp [hEmpty]) (by decide)
  | true =>
    obtain ⟨l, r, hl, hr, rfl⟩ := hc
    have hNeed' : (l &&& r) &&& needMask a b = needMask a b := by simpa [chosen] using hNeed
    have hNeg : (l &&& r) &&& 31 = 0 := by simpa [chosen] using hnC
    obtain ⟨hlNeed, hrNeed⟩ := factorNeed hNeed'
    exact checkExcludes hCheck (thirdSide hl) (thirdSide hr) hlNeed hrNeed (by rwa [factorNeg])

end PEqualNP.Outside.L_meta_138005_aux.Semantic


namespace PEqualNP.Outside.L_meta_138005_aux
open Semantic
private def baseMasks : List Nat :=
  [0,193,358,392,457,487,491,494,495,528,564,721,757,886,920,956,985,1007,1015,1019,1021,1022,1023]

def bareMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) : Nat :=
  chosen p0 491 ||| chosen p1 1007 ||| chosen p2 564 ||| chosen p3 193 |||
    chosen p4 358 ||| chosen p5 0 ||| chosen p6 392 ||| chosen p7 528

private theorem bareMem :
    ∀ p0 p1 p2 p3 p4 p5 p6 p7 : Bool, bareMask p0 p1 p2 p3 p4 p5 p6 p7 ∈ baseMasks := by
  decide +kernel

private theorem chosenBit (s : Bool) (x i : Nat) :
    (chosen s x).testBit i = (s && x.testBit i) := by
  cases s <;> simp [chosen]

private def columnsAt (i : Nat) : List Bool :=
  [(491 : Nat).testBit i, (1007 : Nat).testBit i, (564 : Nat).testBit i,
    (193 : Nat).testBit i, (358 : Nat).testBit i, (0 : Nat).testBit i,
    (392 : Nat).testBit i, (528 : Nat).testBit i]

private def gatedColumns (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) (cs : List Bool) : Bool :=
  ((p0 && cs[0]!) || (p1 && cs[1]!) || (p2 && cs[2]!) ||
    (p3 && cs[3]!) || (p4 && cs[4]!) || (p5 && cs[5]!) ||
    (p6 && cs[6]!) || (p7 && cs[7]!))

private theorem bareBit (i : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    (bareMask p0 p1 p2 p3 p4 p5 p6 p7).testBit i =
      gatedColumns p0 p1 p2 p3 p4 p5 p6 p7 (columnsAt i) := by
  simp only [bareMask, Nat.testBit_or, chosenBit]
  rfl

private def extendMask (x a b : Nat) (s t : Bool) : Nat :=
  x ||| chosen s a ||| chosen t b

private theorem chooseFrom (w m : Nat) (s : Bool) {ws : List Nat} (h : OrFrom ws m) :
    OrFrom (w :: ws) (chosen s w ||| m) := by
  cases s
  · simpa only [chosen, Bool.false_eq_true, if_false, Nat.zero_or] using OrFrom.skip (w := w) h
  · simpa only [chosen, if_true] using OrFrom.take (w := w) h

private theorem appendFrom {ys zs : List Nat} {y z : Nat}
    (hy : OrFrom ys y) (hz : OrFrom zs z) : OrFrom (ys ++ zs) (y ||| z) := by
  induction hy with
  | nil => simpa only [List.nil_append, Nat.zero_or] using hz
  | skip _ ih => exact .skip ih
  | take _ ih => simpa only [List.cons_append, Nat.or_assoc] using OrFrom.take ih

private theorem bareFrom (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    OrFrom columns (bareMask p0 p1 p2 p3 p4 p5 p6 p7) := by
  simpa only [columns, bareMask, Nat.or_assoc, Nat.or_zero] using
    chooseFrom 491 _ p0 (chooseFrom 1007 _ p1 (chooseFrom 564 _ p2 (chooseFrom 193 _ p3
      (chooseFrom 358 _ p4 (chooseFrom 0 _ p5 (chooseFrom 392 _ p6 (chooseFrom 528 _ p7 .nil)))))))

private theorem oneFrom {x a : Nat} (s : Bool) (hx : OrFrom columns x) :
    OrFrom (columns ++ [a]) (extendMask x a 0 s false) := by
  have hh : chosen false 0 = 0 := rfl
  simpa only [extendMask, hh, Nat.or_zero] using
    appendFrom hx (chooseFrom a _ s .nil)

private theorem twoFrom {x a b : Nat} (s t : Bool) (hx : OrFrom columns x) :
    OrFrom (columns ++ [a,b]) (extendMask x a b s t) := by
  simpa only [extendMask, Nat.or_assoc, Nat.or_zero] using
    appendFrom hx (chooseFrom a _ s (chooseFrom b _ t .nil))

private theorem smallBase (x : Nat) (hx : x ∈ baseMasks) : x < 2 ^ 10 := by
  have h : baseMasks.all (fun y => decide (y < 2 ^ 10)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem smallChosen (s : Bool) (x : Nat) (hx : x < 2 ^ 10) :
    chosen s x < 2 ^ 10 := by
  cases s <;> simp_all [chosen]

private theorem smallExtend (x a b : Nat) (s t : Bool)
    (hx : x < 2 ^ 10) (ha : a < 2 ^ 10) (hb : b < 2 ^ 10) :
    extendMask x a b s t < 2 ^ 10 :=
  Nat.or_lt_two_pow (Nat.or_lt_two_pow hx (smallChosen s a ha)) (smallChosen t b hb)

private theorem exactMask (x : Nat) (hx : x < 2 ^ 10)
    (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false) (h2 : x.testBit 2 = false)
    (h3 : x.testBit 3 = false) (h4 : x.testBit 4 = false) (h5 : x.testBit 5 = true)
    (h6 : x.testBit 6 = true) (h7 : x.testBit 7 = true) (h8 : x.testBit 8 = true)
    (h9 : x.testBit 9 = true) : x = 992 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> assumption
  · have hpow : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 992 < 2 ^ 10) hpow)]

private theorem onlyZeroBare (x : Nat) (hx : x ∈ baseMasks) (h : x &&& 992 = x) : x = 0 := by
  have all : baseMasks.all (fun y => decide (y &&& 992 = y → y = 0)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp all x hx)) h

private theorem outputAbsorbs (x a b c : Nat) :
    x &&& (x ||| a ||| b ||| c) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases x.testBit i <;> simp


private theorem cols0 : columnsAt 0 = [true,true,false,true,false,false,false,false] := rfl
private theorem cols1 : columnsAt 1 = [true,true,false,false,true,false,false,false] := rfl
private theorem cols2 : columnsAt 2 = [false,true,true,false,true,false,false,false] := rfl
private theorem cols3 : columnsAt 3 = [true,true,false,false,false,false,true,false] := rfl
private theorem cols4 : columnsAt 4 = [false,false,true,false,false,false,false,true] := rfl
private theorem cols5 : columnsAt 5 = [true,true,true,false,true,false,false,false] := rfl
private theorem cols6 : columnsAt 6 = [true,true,false,true,true,false,false,false] := rfl
private theorem cols7 : columnsAt 7 = [true,true,false,true,false,false,true,false] := rfl
private theorem cols8 : columnsAt 8 = [true,true,false,false,true,false,true,false] := rfl
private theorem cols9 : columnsAt 9 = [false,true,true,false,false,false,false,true] := rfl

theorem contradiction3_of_masks (semanticImpossible : SemanticImpossible) : Contradiction3 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  let outputBase := bareMask o0 o1 o2 o3 o4 o5 o6 o7
  have outputBaseMem : outputBase ∈ baseMasks := bareMem o0 o1 o2 o3 o4 o5 o6 o7
  have outputBaseFrom : OrFrom columns outputBase := bareFrom o0 o1 o2 o3 o4 o5 o6 o7
  let left0 := bareMask l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7
  have left0Mem : left0 ∈ baseMasks := bareMem l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7
  have left0From : OrFrom columns left0 := bareFrom l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7
  let right0 := bareMask r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7
  have right0Mem : right0 ∈ baseMasks := bareMem r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7
  have right0From : OrFrom columns right0 := bareFrom r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7
  let left1Base := bareMask l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7
  have left1BaseMem : left1Base ∈ baseMasks := bareMem l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7
  have left1BaseFrom : OrFrom columns left1Base := bareFrom l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7
  let right1Base := bareMask r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7
  have right1BaseMem : right1Base ∈ baseMasks := bareMem r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7
  have right1BaseFrom : OrFrom columns right1Base := bareFrom r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7
  let left2Base := bareMask l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7
  have left2BaseMem : left2Base ∈ baseMasks := bareMem l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7
  have left2BaseFrom : OrFrom columns left2Base := bareFrom l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7
  let right2Base := bareMask r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7
  have right2BaseMem : right2Base ∈ baseMasks := bareMem r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7
  have right2BaseFrom : OrFrom columns right2Base := bareFrom r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7
  let a := left0 &&& right0
  let left1 := extendMask left1Base a 0 l1g0 false
  let right1 := extendMask right1Base a 0 r1g0 false
  let b := left1 &&& right1
  let left2 := extendMask left2Base a b l2g0 l2g1
  let right2 := extendMask right2Base a b r2g0 r2g1
  let c := left2 &&& right2
  let full := outputBase ||| chosen z0 a ||| chosen z1 b ||| chosen z2 c
  have haa : GateFrom columns a := ⟨left0, right0, left0From, right0From, rfl⟩
  have hbb : GateFrom (columns ++ [a]) b := ⟨left1, right1, oneFrom l1g0 left1BaseFrom,
    oneFrom r1g0 right1BaseFrom, rfl⟩
  have hcc : GateFrom (columns ++ [a,b]) c := ⟨left2, right2, twoFrom l2g0 l2g1 left2BaseFrom,
    twoFrom r2g0 r2g1 right2BaseFrom, rfl⟩
  have asmall : a < 2 ^ 10 := Nat.and_lt_two_pow left0 (smallBase right0 right0Mem)
  have bsmall : b < 2 ^ 10 := Nat.and_lt_two_pow left1
    (smallExtend right1Base a 0 r1g0 false (smallBase right1Base right1BaseMem) asmall (by decide))
  have csmall : c < 2 ^ 10 := Nat.and_lt_two_pow left2
    (smallExtend right2Base a b r2g0 r2g1 (smallBase right2Base right2BaseMem) asmall bsmall)
  have fsmall : full < 2 ^ 10 := Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (smallBase outputBase outputBaseMem) (smallChosen z0 a asmall))
    (smallChosen z1 b bsmall)) (smallChosen z2 c csmall)
  have e0 : full.testBit 0 = false := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols0, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h0
  have e1 : full.testBit 1 = false := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols1, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h1
  have e2 : full.testBit 2 = false := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols2, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h2
  have e3 : full.testBit 3 = false := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols3, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h3
  have e4 : full.testBit 4 = false := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols4, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h4
  have e5 : full.testBit 5 = true := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols5, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h5
  have e6 : full.testBit 6 = true := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols6, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h6
  have e7 : full.testBit 7 = true := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols7, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h7
  have e8 : full.testBit 8 = true := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols8, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h8
  have e9 : full.testBit 9 = true := by
    simp only [full, a, b, c, left0, right0, left1, right1, left2, right2, outputBase,
      left1Base, right1Base, left2Base, right2Base, extendMask, Nat.testBit_or,
      Nat.testBit_and, chosenBit, bareBit, cols9, gatedColumns,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]
    exact h9
  have hf : full = 992 := exactMask full fsmall e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have ha0 : outputBase &&& full = outputBase := outputAbsorbs outputBase
    (chosen z0 a) (chosen z1 b) (chosen z2 c)
  rw [hf] at ha0
  have hzero := onlyZeroBare outputBase outputBaseMem ha0
  have hgate : chosen z0 a ||| chosen z1 b ||| chosen z2 c = 992 := by
    change outputBase ||| chosen z0 a ||| chosen z1 b ||| chosen z2 c = 992 at hf
    simpa only [hzero, Nat.zero_or] using hf
  have hzeroFrom : OrFrom columns 0 := hzero ▸ outputBaseFrom
  have hs : OrFrom (columns ++ [a,b,c]) (chosen z0 a ||| chosen z1 b ||| chosen z2 c) := by
    simpa only [Nat.zero_or, Nat.or_zero, Nat.or_assoc] using
      appendFrom hzeroFrom (chooseFrom a _ z0 (chooseFrom b _ z1 (chooseFrom c _ z2 .nil)))
  exact semanticImpossible a b c haa hbb hcc (hgate ▸ hs)

theorem contradiction0_of_three (h : Contradiction3) : Contradiction0 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine h o0 o1 o2 o3 o4 o5 o6 o7 false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [Bool.false_and, Bool.or_false] using h0 | simpa only [Bool.false_and, Bool.or_false] using h1 | simpa only [Bool.false_and, Bool.or_false] using h2 | simpa only [Bool.false_and, Bool.or_false] using h3 | simpa only [Bool.false_and, Bool.or_false] using h4 | simpa only [Bool.false_and, Bool.or_false] using h5 | simpa only [Bool.false_and, Bool.or_false] using h6 | simpa only [Bool.false_and, Bool.or_false] using h7 | simpa only [Bool.false_and, Bool.or_false] using h8 | simpa only [Bool.false_and, Bool.or_false] using h9

theorem contradiction1_of_three (h : Contradiction3) : Contradiction1 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine h o0 o1 o2 o3 o4 o5 o6 o7 z0 false false l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [Bool.false_and, Bool.or_false] using h0 | simpa only [Bool.false_and, Bool.or_false] using h1 | simpa only [Bool.false_and, Bool.or_false] using h2 | simpa only [Bool.false_and, Bool.or_false] using h3 | simpa only [Bool.false_and, Bool.or_false] using h4 | simpa only [Bool.false_and, Bool.or_false] using h5 | simpa only [Bool.false_and, Bool.or_false] using h6 | simpa only [Bool.false_and, Bool.or_false] using h7 | simpa only [Bool.false_and, Bool.or_false] using h8 | simpa only [Bool.false_and, Bool.or_false] using h9

theorem contradiction2_of_three (h : Contradiction3) : Contradiction2 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine h o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 false l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [Bool.false_and, Bool.or_false] using h0 | simpa only [Bool.false_and, Bool.or_false] using h1 | simpa only [Bool.false_and, Bool.or_false] using h2 | simpa only [Bool.false_and, Bool.or_false] using h3 | simpa only [Bool.false_and, Bool.or_false] using h4 | simpa only [Bool.false_and, Bool.or_false] using h5 | simpa only [Bool.false_and, Bool.or_false] using h6 | simpa only [Bool.false_and, Bool.or_false] using h7 | simpa only [Bool.false_and, Bool.or_false] using h8 | simpa only [Bool.false_and, Bool.or_false] using h9

end PEqualNP.Outside.L_meta_138005_aux

namespace PEqualNP.Outside.L_meta_138005_aux

theorem contradiction3 : Contradiction3 :=
  contradiction3_of_masks Semantic.semanticImpossible

theorem contradiction0 : Contradiction0 := contradiction0_of_three contradiction3
theorem contradiction1 : Contradiction1 := contradiction1_of_three contradiction3
theorem contradiction2 : Contradiction2 := contradiction2_of_three contradiction3

end PEqualNP.Outside.L_meta_138005_aux

theorem PEqualNP.Outside.L_meta_138005 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) :=
  PEqualNP.Outside.L_meta_138005_aux.finishBridge
    PEqualNP.Outside.L_meta_138005_aux.contradiction0
    PEqualNP.Outside.L_meta_138005_aux.contradiction1
    PEqualNP.Outside.L_meta_138005_aux.contradiction2
    PEqualNP.Outside.L_meta_138005_aux.contradiction3
