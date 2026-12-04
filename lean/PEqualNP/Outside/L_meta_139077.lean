import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139077_aux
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

abbrev adjacent : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5)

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

def world14 : List (Fin 8) := [1, 2, 3]
lemma promised14 : Promised world14.toFinset := by
  constructor
  · simp [world14, adjacent]
  · intro u hu
    fin_cases u
    · exact ⟨2, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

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
    · exact ⟨4, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

def world41 : List (Fin 8) := [0, 3, 5]
lemma promised41 : Promised world41.toFinset := by
  constructor
  · simp [world41, adjacent]
  · intro u hu
    fin_cases u
    · exact (hu (by decide)).elim
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨3, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

def world49 : List (Fin 8) := [0, 4, 5]
lemma promised49 : Promised world49.toFinset := by
  constructor
  · simp [world49, adjacent]
  · intro u hu
    fin_cases u
    · exact (hu (by decide)).elim
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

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
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hu (by decide)).elim

def world192 : List (Fin 8) := [6, 7]
lemma promised192 : Promised world192.toFinset := by
  constructor
  · simp [world192, adjacent]
  · intro u hu
    fin_cases u
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact (hu (by decide)).elim
    · exact (hu (by decide)).elim

def world15 : List (Fin 8) := [0, 1, 2, 3]
lemma inserted15 : insert (2 : Fin 8) world11.toFinset = world15.toFinset := by decide +kernel
lemma absent15 : (2 : Fin 8) ∉ world11.toFinset := by decide +kernel

def world23 : List (Fin 8) := [0, 1, 2, 4]
lemma inserted23 : insert (2 : Fin 8) world19.toFinset = world23.toFinset := by decide +kernel
lemma absent23 : (2 : Fin 8) ∉ world19.toFinset := by decide +kernel

def world30 : List (Fin 8) := [1, 2, 3, 4]
lemma inserted30 : insert (4 : Fin 8) world14.toFinset = world30.toFinset := by decide +kernel
lemma absent30 : (4 : Fin 8) ∉ world14.toFinset := by decide +kernel

def world43 : List (Fin 8) := [0, 1, 3, 5]
lemma inserted43 : insert (5 : Fin 8) world11.toFinset = world43.toFinset := by decide +kernel
lemma absent43 : (5 : Fin 8) ∉ world11.toFinset := by decide +kernel

def world51 : List (Fin 8) := [0, 1, 4, 5]
lemma inserted51 : insert (5 : Fin 8) world19.toFinset = world51.toFinset := by decide +kernel
lemma absent51 : (5 : Fin 8) ∉ world19.toFinset := by decide +kernel

def world57 : List (Fin 8) := [0, 3, 4, 5]
lemma inserted57 : insert (4 : Fin 8) world41.toFinset = world57.toFinset := by decide +kernel
lemma absent57 : (4 : Fin 8) ∉ world41.toFinset := by decide +kernel

def world75 : List (Fin 8) := [0, 1, 3, 6]
lemma inserted75 : insert (6 : Fin 8) world11.toFinset = world75.toFinset := by decide +kernel
lemma absent75 : (6 : Fin 8) ∉ world11.toFinset := by decide +kernel

def world83 : List (Fin 8) := [0, 1, 4, 6]
lemma inserted83 : insert (6 : Fin 8) world19.toFinset = world83.toFinset := by decide +kernel
lemma absent83 : (6 : Fin 8) ∉ world19.toFinset := by decide +kernel

def world99 : List (Fin 8) := [0, 1, 5, 6]
lemma inserted99 : insert (5 : Fin 8) world67.toFinset = world99.toFinset := by decide +kernel
lemma absent99 : (5 : Fin 8) ∉ world67.toFinset := by decide +kernel

def world134 : List (Fin 8) := [1, 2, 7]
lemma inserted134 : insert (1 : Fin 8) world132.toFinset = world134.toFinset := by decide +kernel
lemma absent134 : (1 : Fin 8) ∉ world132.toFinset := by decide +kernel

def world140 : List (Fin 8) := [2, 3, 7]
lemma inserted140 : insert (3 : Fin 8) world132.toFinset = world140.toFinset := by decide +kernel
lemma absent140 : (3 : Fin 8) ∉ world132.toFinset := by decide +kernel

def world148 : List (Fin 8) := [2, 4, 7]
lemma inserted148 : insert (4 : Fin 8) world132.toFinset = world148.toFinset := by decide +kernel
lemma absent148 : (4 : Fin 8) ∉ world132.toFinset := by decide +kernel

def world164 : List (Fin 8) := [2, 5, 7]
lemma inserted164 : insert (5 : Fin 8) world132.toFinset = world164.toFinset := by decide +kernel
lemma absent164 : (5 : Fin 8) ∉ world132.toFinset := by decide +kernel

def world169 : List (Fin 8) := [0, 3, 5, 7]
lemma inserted169 : insert (7 : Fin 8) world41.toFinset = world169.toFinset := by decide +kernel
lemma absent169 : (7 : Fin 8) ∉ world41.toFinset := by decide +kernel

def world193 : List (Fin 8) := [0, 6, 7]
lemma inserted193 : insert (0 : Fin 8) world192.toFinset = world193.toFinset := by decide +kernel
lemma absent193 : (0 : Fin 8) ∉ world192.toFinset := by decide +kernel

def world194 : List (Fin 8) := [1, 6, 7]
lemma inserted194 : insert (1 : Fin 8) world192.toFinset = world194.toFinset := by decide +kernel
lemma absent194 : (1 : Fin 8) ∉ world192.toFinset := by decide +kernel

def world196 : List (Fin 8) := [2, 6, 7]
lemma inserted196 : insert (6 : Fin 8) world132.toFinset = world196.toFinset := by decide +kernel
lemma absent196 : (6 : Fin 8) ∉ world132.toFinset := by decide +kernel

def world200 : List (Fin 8) := [3, 6, 7]
lemma inserted200 : insert (3 : Fin 8) world192.toFinset = world200.toFinset := by decide +kernel
lemma absent200 : (3 : Fin 8) ∉ world192.toFinset := by decide +kernel

def world208 : List (Fin 8) := [4, 6, 7]
lemma inserted208 : insert (4 : Fin 8) world192.toFinset = world208.toFinset := by decide +kernel
lemma absent208 : (4 : Fin 8) ∉ world192.toFinset := by decide +kernel

def world224 : List (Fin 8) := [5, 6, 7]
lemma inserted224 : insert (5 : Fin 8) world192.toFinset = world224.toFinset := by decide +kernel
lemma absent224 : (5 : Fin 8) ∉ world192.toFinset := by decide +kernel

lemma range0 : List.finRange 0 = [] := by decide +kernel
lemma eval0 (lv rv : Fin 0 → Finset (Fin 8)) (lg rg : Fin 0 → Finset (Fin 0))
    (ov : Finset (Fin 8)) (og : Finset (Fin 0)) (U : List (Fin 8)) :
    evalList (⟨0, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U = (selectVars U ov) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range0, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc]

def fixedEval0 (out : Bool) : Bool :=
  (out)

def Contradiction0 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 : Bool),
    fixedEval0 (o0 || o1 || o3) = false →
    fixedEval0 (o1 || o2 || o3) = false →
    fixedEval0 (o0 || o1 || o4) = false →
    fixedEval0 (o1 || o2 || o4) = false →
    fixedEval0 (o0 || o3 || o5) = false →
    fixedEval0 (o0 || o4 || o5) = false →
    fixedEval0 (o0 || o1 || o6) = false →
    fixedEval0 (o2 || o7) = false →
    fixedEval0 (o6 || o7) = false →
    fixedEval0 (o0 || o1 || o2 || o3) = true →
    fixedEval0 (o0 || o1 || o2 || o4) = true →
    fixedEval0 (o1 || o2 || o3 || o4) = true →
    fixedEval0 (o0 || o1 || o3 || o5) = true →
    fixedEval0 (o0 || o1 || o4 || o5) = true →
    fixedEval0 (o0 || o3 || o4 || o5) = true →
    fixedEval0 (o0 || o1 || o3 || o6) = true →
    fixedEval0 (o0 || o1 || o4 || o6) = true →
    fixedEval0 (o0 || o1 || o5 || o6) = true →
    fixedEval0 (o1 || o2 || o7) = true →
    fixedEval0 (o2 || o3 || o7) = true →
    fixedEval0 (o2 || o4 || o7) = true →
    fixedEval0 (o2 || o5 || o7) = true →
    fixedEval0 (o0 || o3 || o5 || o7) = true →
    fixedEval0 (o0 || o6 || o7) = true →
    fixedEval0 (o1 || o6 || o7) = true →
    fixedEval0 (o2 || o6 || o7) = true →
    fixedEval0 (o3 || o6 || o7) = true →
    fixedEval0 (o4 || o6 || o7) = true →
    fixedEval0 (o5 || o6 || o7) = true →
    False

lemma range1 : List.finRange 1 = [0] := by decide +kernel
lemma gateLt100 : decide ((0 : Fin 1) < 0) = false := by decide +kernel
lemma eval1 (lv rv : Fin 1 → Finset (Fin 8)) (lg rg : Fin 1 → Finset (Fin 1))
    (ov : Finset (Fin 8)) (og : Finset (Fin 1)) (U : List (Fin 8)) :
    evalList (⟨1, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U = (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range1, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt100]

def fixedEval1 (out l0b r0b z0 : Bool) : Bool :=
  let g0 := (l0b) && (r0b)
  (out || (z0 && g0))

def Contradiction1 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 : Bool),
    fixedEval1 (o0 || o1 || o3) (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3) z0 = false →
    fixedEval1 (o1 || o2 || o3) (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3) z0 = false →
    fixedEval1 (o0 || o1 || o4) (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4) z0 = false →
    fixedEval1 (o1 || o2 || o4) (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4) z0 = false →
    fixedEval1 (o0 || o3 || o5) (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5) z0 = false →
    fixedEval1 (o0 || o4 || o5) (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5) z0 = false →
    fixedEval1 (o0 || o1 || o6) (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6) z0 = false →
    fixedEval1 (o2 || o7) (l0v2 || l0v7) (r0v2 || r0v7) z0 = false →
    fixedEval1 (o6 || o7) (l0v6 || l0v7) (r0v6 || r0v7) z0 = false →
    fixedEval1 (o0 || o1 || o2 || o3) (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3) z0 = true →
    fixedEval1 (o0 || o1 || o2 || o4) (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4) z0 = true →
    fixedEval1 (o1 || o2 || o3 || o4) (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4) z0 = true →
    fixedEval1 (o0 || o1 || o3 || o5) (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5) z0 = true →
    fixedEval1 (o0 || o1 || o4 || o5) (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5) z0 = true →
    fixedEval1 (o0 || o3 || o4 || o5) (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5) z0 = true →
    fixedEval1 (o0 || o1 || o3 || o6) (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6) z0 = true →
    fixedEval1 (o0 || o1 || o4 || o6) (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6) z0 = true →
    fixedEval1 (o0 || o1 || o5 || o6) (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6) z0 = true →
    fixedEval1 (o1 || o2 || o7) (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7) z0 = true →
    fixedEval1 (o2 || o3 || o7) (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7) z0 = true →
    fixedEval1 (o2 || o4 || o7) (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7) z0 = true →
    fixedEval1 (o2 || o5 || o7) (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7) z0 = true →
    fixedEval1 (o0 || o3 || o5 || o7) (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7) z0 = true →
    fixedEval1 (o0 || o6 || o7) (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7) z0 = true →
    fixedEval1 (o1 || o6 || o7) (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7) z0 = true →
    fixedEval1 (o2 || o6 || o7) (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7) z0 = true →
    fixedEval1 (o3 || o6 || o7) (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7) z0 = true →
    fixedEval1 (o4 || o6 || o7) (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7) z0 = true →
    fixedEval1 (o5 || o6 || o7) (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7) z0 = true →
    False

lemma range2 : List.finRange 2 = [0, 1] := by decide +kernel
lemma gateLt200 : decide ((0 : Fin 2) < 0) = false := by decide +kernel
lemma gateLt210 : decide ((1 : Fin 2) < 0) = false := by decide +kernel
lemma gateLt201 : decide ((0 : Fin 2) < 1) = true := by decide +kernel
lemma gateLt211 : decide ((1 : Fin 2) < 1) = false := by decide +kernel
lemma eval2 (lv rv : Fin 2 → Finset (Fin 8)) (lg rg : Fin 2 → Finset (Fin 2))
    (ov : Finset (Fin 8)) (og : Finset (Fin 2)) (U : List (Fin 8)) :
    evalList (⟨2, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U = (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ og) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range2, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt200, gateLt210, gateLt201, gateLt211]

def fixedEval2 (out l0b r0b l1b r1b z0 z1 l1g0 r1g0 : Bool) : Bool :=
  let g0 := (l0b) && (r0b)
  let g1 := (l1b || (l1g0 && g0)) && (r1b || (r1g0 && g0))
  (out || (z0 && g0) || (z1 && g1))

def Contradiction2 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 : Bool),
    fixedEval2 (o0 || o1 || o3) (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3) (l1v0 || l1v1 || l1v3) (r1v0 || r1v1 || r1v3) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o1 || o2 || o3) (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3) (l1v1 || l1v2 || l1v3) (r1v1 || r1v2 || r1v3) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o0 || o1 || o4) (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4) (l1v0 || l1v1 || l1v4) (r1v0 || r1v1 || r1v4) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o1 || o2 || o4) (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4) (l1v1 || l1v2 || l1v4) (r1v1 || r1v2 || r1v4) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o0 || o3 || o5) (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5) (l1v0 || l1v3 || l1v5) (r1v0 || r1v3 || r1v5) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o0 || o4 || o5) (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5) (l1v0 || l1v4 || l1v5) (r1v0 || r1v4 || r1v5) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o0 || o1 || o6) (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6) (l1v0 || l1v1 || l1v6) (r1v0 || r1v1 || r1v6) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o2 || o7) (l0v2 || l0v7) (r0v2 || r0v7) (l1v2 || l1v7) (r1v2 || r1v7) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o6 || o7) (l0v6 || l0v7) (r0v6 || r0v7) (l1v6 || l1v7) (r1v6 || r1v7) z0 z1 l1g0 r1g0 = false →
    fixedEval2 (o0 || o1 || o2 || o3) (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3) (l1v0 || l1v1 || l1v2 || l1v3) (r1v0 || r1v1 || r1v2 || r1v3) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o2 || o4) (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4) (l1v0 || l1v1 || l1v2 || l1v4) (r1v0 || r1v1 || r1v2 || r1v4) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o1 || o2 || o3 || o4) (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4) (l1v1 || l1v2 || l1v3 || l1v4) (r1v1 || r1v2 || r1v3 || r1v4) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o3 || o5) (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5) (l1v0 || l1v1 || l1v3 || l1v5) (r1v0 || r1v1 || r1v3 || r1v5) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o4 || o5) (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5) (l1v0 || l1v1 || l1v4 || l1v5) (r1v0 || r1v1 || r1v4 || r1v5) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o3 || o4 || o5) (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5) (l1v0 || l1v3 || l1v4 || l1v5) (r1v0 || r1v3 || r1v4 || r1v5) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o3 || o6) (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6) (l1v0 || l1v1 || l1v3 || l1v6) (r1v0 || r1v1 || r1v3 || r1v6) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o4 || o6) (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6) (l1v0 || l1v1 || l1v4 || l1v6) (r1v0 || r1v1 || r1v4 || r1v6) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o1 || o5 || o6) (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6) (l1v0 || l1v1 || l1v5 || l1v6) (r1v0 || r1v1 || r1v5 || r1v6) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o1 || o2 || o7) (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7) (l1v1 || l1v2 || l1v7) (r1v1 || r1v2 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o2 || o3 || o7) (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7) (l1v2 || l1v3 || l1v7) (r1v2 || r1v3 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o2 || o4 || o7) (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7) (l1v2 || l1v4 || l1v7) (r1v2 || r1v4 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o2 || o5 || o7) (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7) (l1v2 || l1v5 || l1v7) (r1v2 || r1v5 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o3 || o5 || o7) (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7) (l1v0 || l1v3 || l1v5 || l1v7) (r1v0 || r1v3 || r1v5 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o0 || o6 || o7) (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7) (l1v0 || l1v6 || l1v7) (r1v0 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o1 || o6 || o7) (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7) (l1v1 || l1v6 || l1v7) (r1v1 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o2 || o6 || o7) (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7) (l1v2 || l1v6 || l1v7) (r1v2 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o3 || o6 || o7) (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7) (l1v3 || l1v6 || l1v7) (r1v3 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o4 || o6 || o7) (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7) (l1v4 || l1v6 || l1v7) (r1v4 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    fixedEval2 (o5 || o6 || o7) (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7) (l1v5 || l1v6 || l1v7) (r1v5 || r1v6 || r1v7) z0 z1 l1g0 r1g0 = true →
    False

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
    evalList (⟨3, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U = (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ og) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))) || (decide (2 ∈ og) && ((selectVars U (lv 2) || (decide (0 ∈ lg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) && (selectVars U (rv 2) || (decide (0 ∈ rg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range3, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt300, gateLt310, gateLt320, gateLt301, gateLt311, gateLt321, gateLt302, gateLt312, gateLt322]

def fixedEval3 (out l0b r0b l1b r1b l2b r2b z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 : Bool) : Bool :=
  let g0 := (l0b) && (r0b)
  let g1 := (l1b || (l1g0 && g0)) && (r1b || (r1g0 && g0))
  let g2 := (l2b || (l2g0 && g0) || (l2g1 && g1)) && (r2b || (r2g0 && g0) || (r2g1 && g1))
  (out || (z0 && g0) || (z1 && g1) || (z2 && g2))

def Contradiction3 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 : Bool),
    fixedEval3 (o0 || o1 || o3) (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3) (l1v0 || l1v1 || l1v3) (r1v0 || r1v1 || r1v3) (l2v0 || l2v1 || l2v3) (r2v0 || r2v1 || r2v3) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o1 || o2 || o3) (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3) (l1v1 || l1v2 || l1v3) (r1v1 || r1v2 || r1v3) (l2v1 || l2v2 || l2v3) (r2v1 || r2v2 || r2v3) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o0 || o1 || o4) (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4) (l1v0 || l1v1 || l1v4) (r1v0 || r1v1 || r1v4) (l2v0 || l2v1 || l2v4) (r2v0 || r2v1 || r2v4) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o1 || o2 || o4) (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4) (l1v1 || l1v2 || l1v4) (r1v1 || r1v2 || r1v4) (l2v1 || l2v2 || l2v4) (r2v1 || r2v2 || r2v4) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o0 || o3 || o5) (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5) (l1v0 || l1v3 || l1v5) (r1v0 || r1v3 || r1v5) (l2v0 || l2v3 || l2v5) (r2v0 || r2v3 || r2v5) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o0 || o4 || o5) (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5) (l1v0 || l1v4 || l1v5) (r1v0 || r1v4 || r1v5) (l2v0 || l2v4 || l2v5) (r2v0 || r2v4 || r2v5) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o0 || o1 || o6) (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6) (l1v0 || l1v1 || l1v6) (r1v0 || r1v1 || r1v6) (l2v0 || l2v1 || l2v6) (r2v0 || r2v1 || r2v6) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o2 || o7) (l0v2 || l0v7) (r0v2 || r0v7) (l1v2 || l1v7) (r1v2 || r1v7) (l2v2 || l2v7) (r2v2 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o6 || o7) (l0v6 || l0v7) (r0v6 || r0v7) (l1v6 || l1v7) (r1v6 || r1v7) (l2v6 || l2v7) (r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = false →
    fixedEval3 (o0 || o1 || o2 || o3) (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3) (l1v0 || l1v1 || l1v2 || l1v3) (r1v0 || r1v1 || r1v2 || r1v3) (l2v0 || l2v1 || l2v2 || l2v3) (r2v0 || r2v1 || r2v2 || r2v3) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o2 || o4) (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4) (l1v0 || l1v1 || l1v2 || l1v4) (r1v0 || r1v1 || r1v2 || r1v4) (l2v0 || l2v1 || l2v2 || l2v4) (r2v0 || r2v1 || r2v2 || r2v4) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o1 || o2 || o3 || o4) (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4) (l1v1 || l1v2 || l1v3 || l1v4) (r1v1 || r1v2 || r1v3 || r1v4) (l2v1 || l2v2 || l2v3 || l2v4) (r2v1 || r2v2 || r2v3 || r2v4) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o3 || o5) (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5) (l1v0 || l1v1 || l1v3 || l1v5) (r1v0 || r1v1 || r1v3 || r1v5) (l2v0 || l2v1 || l2v3 || l2v5) (r2v0 || r2v1 || r2v3 || r2v5) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o4 || o5) (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5) (l1v0 || l1v1 || l1v4 || l1v5) (r1v0 || r1v1 || r1v4 || r1v5) (l2v0 || l2v1 || l2v4 || l2v5) (r2v0 || r2v1 || r2v4 || r2v5) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o3 || o4 || o5) (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5) (l1v0 || l1v3 || l1v4 || l1v5) (r1v0 || r1v3 || r1v4 || r1v5) (l2v0 || l2v3 || l2v4 || l2v5) (r2v0 || r2v3 || r2v4 || r2v5) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o3 || o6) (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6) (l1v0 || l1v1 || l1v3 || l1v6) (r1v0 || r1v1 || r1v3 || r1v6) (l2v0 || l2v1 || l2v3 || l2v6) (r2v0 || r2v1 || r2v3 || r2v6) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o4 || o6) (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6) (l1v0 || l1v1 || l1v4 || l1v6) (r1v0 || r1v1 || r1v4 || r1v6) (l2v0 || l2v1 || l2v4 || l2v6) (r2v0 || r2v1 || r2v4 || r2v6) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o1 || o5 || o6) (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6) (l1v0 || l1v1 || l1v5 || l1v6) (r1v0 || r1v1 || r1v5 || r1v6) (l2v0 || l2v1 || l2v5 || l2v6) (r2v0 || r2v1 || r2v5 || r2v6) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o1 || o2 || o7) (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7) (l1v1 || l1v2 || l1v7) (r1v1 || r1v2 || r1v7) (l2v1 || l2v2 || l2v7) (r2v1 || r2v2 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o2 || o3 || o7) (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7) (l1v2 || l1v3 || l1v7) (r1v2 || r1v3 || r1v7) (l2v2 || l2v3 || l2v7) (r2v2 || r2v3 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o2 || o4 || o7) (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7) (l1v2 || l1v4 || l1v7) (r1v2 || r1v4 || r1v7) (l2v2 || l2v4 || l2v7) (r2v2 || r2v4 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o2 || o5 || o7) (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7) (l1v2 || l1v5 || l1v7) (r1v2 || r1v5 || r1v7) (l2v2 || l2v5 || l2v7) (r2v2 || r2v5 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o3 || o5 || o7) (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7) (l1v0 || l1v3 || l1v5 || l1v7) (r1v0 || r1v3 || r1v5 || r1v7) (l2v0 || l2v3 || l2v5 || l2v7) (r2v0 || r2v3 || r2v5 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o0 || o6 || o7) (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7) (l1v0 || l1v6 || l1v7) (r1v0 || r1v6 || r1v7) (l2v0 || l2v6 || l2v7) (r2v0 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o1 || o6 || o7) (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7) (l1v1 || l1v6 || l1v7) (r1v1 || r1v6 || r1v7) (l2v1 || l2v6 || l2v7) (r2v1 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o2 || o6 || o7) (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7) (l1v2 || l1v6 || l1v7) (r1v2 || r1v6 || r1v7) (l2v2 || l2v6 || l2v7) (r2v2 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o3 || o6 || o7) (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7) (l1v3 || l1v6 || l1v7) (r1v3 || r1v6 || r1v7) (l2v3 || l2v6 || l2v7) (r2v3 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o4 || o6 || o7) (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7) (l1v4 || l1v6 || l1v7) (r1v4 || r1v6 || r1v7) (l2v4 || l2v6 || l2v7) (r2v4 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    fixedEval3 (o5 || o6 || o7) (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7) (l1v5 || l1v6 || l1v7) (r1v5 || r1v6 || r1v7) (l2v5 || l2v6 || l2v7) (r2v5 || r2v6 || r2v7) z0 z1 z2 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 = true →
    False

lemma range4 : List.finRange 4 = [0, 1, 2, 3] := by decide +kernel
lemma gateLt400 : decide ((0 : Fin 4) < 0) = false := by decide +kernel
lemma gateLt410 : decide ((1 : Fin 4) < 0) = false := by decide +kernel
lemma gateLt420 : decide ((2 : Fin 4) < 0) = false := by decide +kernel
lemma gateLt430 : decide ((3 : Fin 4) < 0) = false := by decide +kernel
lemma gateLt401 : decide ((0 : Fin 4) < 1) = true := by decide +kernel
lemma gateLt411 : decide ((1 : Fin 4) < 1) = false := by decide +kernel
lemma gateLt421 : decide ((2 : Fin 4) < 1) = false := by decide +kernel
lemma gateLt431 : decide ((3 : Fin 4) < 1) = false := by decide +kernel
lemma gateLt402 : decide ((0 : Fin 4) < 2) = true := by decide +kernel
lemma gateLt412 : decide ((1 : Fin 4) < 2) = true := by decide +kernel
lemma gateLt422 : decide ((2 : Fin 4) < 2) = false := by decide +kernel
lemma gateLt432 : decide ((3 : Fin 4) < 2) = false := by decide +kernel
lemma gateLt403 : decide ((0 : Fin 4) < 3) = true := by decide +kernel
lemma gateLt413 : decide ((1 : Fin 4) < 3) = true := by decide +kernel
lemma gateLt423 : decide ((2 : Fin 4) < 3) = true := by decide +kernel
lemma gateLt433 : decide ((3 : Fin 4) < 3) = false := by decide +kernel
lemma eval4 (lv rv : Fin 4 → Finset (Fin 8)) (lg rg : Fin 4 → Finset (Fin 4))
    (ov : Finset (Fin 8)) (og : Finset (Fin 4)) (U : List (Fin 8)) :
    evalList (⟨4, lv, lg, rv, rg, ov, og⟩ : AndCountCircuit 8) U = (selectVars U ov || (decide (0 ∈ og) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ og) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))) || (decide (2 ∈ og) && ((selectVars U (lv 2) || (decide (0 ∈ lg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) && (selectVars U (rv 2) || (decide (0 ∈ rg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))))) || (decide (3 ∈ og) && ((selectVars U (lv 3) || (decide (0 ∈ lg 3) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 3) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))) || (decide (2 ∈ lg 3) && ((selectVars U (lv 2) || (decide (0 ∈ lg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) && (selectVars U (rv 2) || (decide (0 ∈ rg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))))))) && (selectVars U (rv 3) || (decide (0 ∈ rg 3) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 3) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))))) || (decide (2 ∈ rg 3) && ((selectVars U (lv 2) || (decide (0 ∈ lg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ lg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))) && (selectVars U (rv 2) || (decide (0 ∈ rg 2) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))) || (decide (1 ∈ rg 2) && ((selectVars U (lv 1) || (decide (0 ∈ lg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0))))) && (selectVars U (rv 1) || (decide (0 ∈ rg 1) && ((selectVars U (lv 0)) && (selectVars U (rv 0)))))))))))))) := by
  simp only [evalList, selectOutputs, evalListGate, selectEarlier, range4, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_assoc, gateLt400, gateLt410, gateLt420, gateLt430, gateLt401, gateLt411, gateLt421, gateLt431, gateLt402, gateLt412, gateLt422, gateLt432, gateLt403, gateLt413, gateLt423, gateLt433]

def fixedEval4 (out l0b r0b l1b r1b l2b r2b l3b r3b z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 : Bool) : Bool :=
  let g0 := (l0b) && (r0b)
  let g1 := (l1b || (l1g0 && g0)) && (r1b || (r1g0 && g0))
  let g2 := (l2b || (l2g0 && g0) || (l2g1 && g1)) && (r2b || (r2g0 && g0) || (r2g1 && g1))
  let g3 := (l3b || (l3g0 && g0) || (l3g1 && g1) || (l3g2 && g2)) && (r3b || (r3g0 && g0) || (r3g1 && g1) || (r3g2 && g2))
  (out || (z0 && g0) || (z1 && g1) || (z2 && g2) || (z3 && g3))

def Contradiction4 : Prop :=
  ∀ (o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 z3 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7 l3g0 l3g1 l3g2 r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7 r3g0 r3g1 r3g2 : Bool),
    fixedEval4 (o0 || o1 || o3) (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3) (l1v0 || l1v1 || l1v3) (r1v0 || r1v1 || r1v3) (l2v0 || l2v1 || l2v3) (r2v0 || r2v1 || r2v3) (l3v0 || l3v1 || l3v3) (r3v0 || r3v1 || r3v3) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o1 || o2 || o3) (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3) (l1v1 || l1v2 || l1v3) (r1v1 || r1v2 || r1v3) (l2v1 || l2v2 || l2v3) (r2v1 || r2v2 || r2v3) (l3v1 || l3v2 || l3v3) (r3v1 || r3v2 || r3v3) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o0 || o1 || o4) (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4) (l1v0 || l1v1 || l1v4) (r1v0 || r1v1 || r1v4) (l2v0 || l2v1 || l2v4) (r2v0 || r2v1 || r2v4) (l3v0 || l3v1 || l3v4) (r3v0 || r3v1 || r3v4) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o1 || o2 || o4) (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4) (l1v1 || l1v2 || l1v4) (r1v1 || r1v2 || r1v4) (l2v1 || l2v2 || l2v4) (r2v1 || r2v2 || r2v4) (l3v1 || l3v2 || l3v4) (r3v1 || r3v2 || r3v4) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o0 || o3 || o5) (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5) (l1v0 || l1v3 || l1v5) (r1v0 || r1v3 || r1v5) (l2v0 || l2v3 || l2v5) (r2v0 || r2v3 || r2v5) (l3v0 || l3v3 || l3v5) (r3v0 || r3v3 || r3v5) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o0 || o4 || o5) (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5) (l1v0 || l1v4 || l1v5) (r1v0 || r1v4 || r1v5) (l2v0 || l2v4 || l2v5) (r2v0 || r2v4 || r2v5) (l3v0 || l3v4 || l3v5) (r3v0 || r3v4 || r3v5) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o0 || o1 || o6) (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6) (l1v0 || l1v1 || l1v6) (r1v0 || r1v1 || r1v6) (l2v0 || l2v1 || l2v6) (r2v0 || r2v1 || r2v6) (l3v0 || l3v1 || l3v6) (r3v0 || r3v1 || r3v6) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o2 || o7) (l0v2 || l0v7) (r0v2 || r0v7) (l1v2 || l1v7) (r1v2 || r1v7) (l2v2 || l2v7) (r2v2 || r2v7) (l3v2 || l3v7) (r3v2 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o6 || o7) (l0v6 || l0v7) (r0v6 || r0v7) (l1v6 || l1v7) (r1v6 || r1v7) (l2v6 || l2v7) (r2v6 || r2v7) (l3v6 || l3v7) (r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = false →
    fixedEval4 (o0 || o1 || o2 || o3) (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3) (l1v0 || l1v1 || l1v2 || l1v3) (r1v0 || r1v1 || r1v2 || r1v3) (l2v0 || l2v1 || l2v2 || l2v3) (r2v0 || r2v1 || r2v2 || r2v3) (l3v0 || l3v1 || l3v2 || l3v3) (r3v0 || r3v1 || r3v2 || r3v3) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o2 || o4) (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4) (l1v0 || l1v1 || l1v2 || l1v4) (r1v0 || r1v1 || r1v2 || r1v4) (l2v0 || l2v1 || l2v2 || l2v4) (r2v0 || r2v1 || r2v2 || r2v4) (l3v0 || l3v1 || l3v2 || l3v4) (r3v0 || r3v1 || r3v2 || r3v4) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o1 || o2 || o3 || o4) (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4) (l1v1 || l1v2 || l1v3 || l1v4) (r1v1 || r1v2 || r1v3 || r1v4) (l2v1 || l2v2 || l2v3 || l2v4) (r2v1 || r2v2 || r2v3 || r2v4) (l3v1 || l3v2 || l3v3 || l3v4) (r3v1 || r3v2 || r3v3 || r3v4) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o3 || o5) (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5) (l1v0 || l1v1 || l1v3 || l1v5) (r1v0 || r1v1 || r1v3 || r1v5) (l2v0 || l2v1 || l2v3 || l2v5) (r2v0 || r2v1 || r2v3 || r2v5) (l3v0 || l3v1 || l3v3 || l3v5) (r3v0 || r3v1 || r3v3 || r3v5) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o4 || o5) (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5) (l1v0 || l1v1 || l1v4 || l1v5) (r1v0 || r1v1 || r1v4 || r1v5) (l2v0 || l2v1 || l2v4 || l2v5) (r2v0 || r2v1 || r2v4 || r2v5) (l3v0 || l3v1 || l3v4 || l3v5) (r3v0 || r3v1 || r3v4 || r3v5) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o3 || o4 || o5) (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5) (l1v0 || l1v3 || l1v4 || l1v5) (r1v0 || r1v3 || r1v4 || r1v5) (l2v0 || l2v3 || l2v4 || l2v5) (r2v0 || r2v3 || r2v4 || r2v5) (l3v0 || l3v3 || l3v4 || l3v5) (r3v0 || r3v3 || r3v4 || r3v5) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o3 || o6) (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6) (l1v0 || l1v1 || l1v3 || l1v6) (r1v0 || r1v1 || r1v3 || r1v6) (l2v0 || l2v1 || l2v3 || l2v6) (r2v0 || r2v1 || r2v3 || r2v6) (l3v0 || l3v1 || l3v3 || l3v6) (r3v0 || r3v1 || r3v3 || r3v6) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o4 || o6) (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6) (l1v0 || l1v1 || l1v4 || l1v6) (r1v0 || r1v1 || r1v4 || r1v6) (l2v0 || l2v1 || l2v4 || l2v6) (r2v0 || r2v1 || r2v4 || r2v6) (l3v0 || l3v1 || l3v4 || l3v6) (r3v0 || r3v1 || r3v4 || r3v6) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o1 || o5 || o6) (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6) (l1v0 || l1v1 || l1v5 || l1v6) (r1v0 || r1v1 || r1v5 || r1v6) (l2v0 || l2v1 || l2v5 || l2v6) (r2v0 || r2v1 || r2v5 || r2v6) (l3v0 || l3v1 || l3v5 || l3v6) (r3v0 || r3v1 || r3v5 || r3v6) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o1 || o2 || o7) (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7) (l1v1 || l1v2 || l1v7) (r1v1 || r1v2 || r1v7) (l2v1 || l2v2 || l2v7) (r2v1 || r2v2 || r2v7) (l3v1 || l3v2 || l3v7) (r3v1 || r3v2 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o2 || o3 || o7) (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7) (l1v2 || l1v3 || l1v7) (r1v2 || r1v3 || r1v7) (l2v2 || l2v3 || l2v7) (r2v2 || r2v3 || r2v7) (l3v2 || l3v3 || l3v7) (r3v2 || r3v3 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o2 || o4 || o7) (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7) (l1v2 || l1v4 || l1v7) (r1v2 || r1v4 || r1v7) (l2v2 || l2v4 || l2v7) (r2v2 || r2v4 || r2v7) (l3v2 || l3v4 || l3v7) (r3v2 || r3v4 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o2 || o5 || o7) (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7) (l1v2 || l1v5 || l1v7) (r1v2 || r1v5 || r1v7) (l2v2 || l2v5 || l2v7) (r2v2 || r2v5 || r2v7) (l3v2 || l3v5 || l3v7) (r3v2 || r3v5 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o3 || o5 || o7) (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7) (l1v0 || l1v3 || l1v5 || l1v7) (r1v0 || r1v3 || r1v5 || r1v7) (l2v0 || l2v3 || l2v5 || l2v7) (r2v0 || r2v3 || r2v5 || r2v7) (l3v0 || l3v3 || l3v5 || l3v7) (r3v0 || r3v3 || r3v5 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o0 || o6 || o7) (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7) (l1v0 || l1v6 || l1v7) (r1v0 || r1v6 || r1v7) (l2v0 || l2v6 || l2v7) (r2v0 || r2v6 || r2v7) (l3v0 || l3v6 || l3v7) (r3v0 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o1 || o6 || o7) (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7) (l1v1 || l1v6 || l1v7) (r1v1 || r1v6 || r1v7) (l2v1 || l2v6 || l2v7) (r2v1 || r2v6 || r2v7) (l3v1 || l3v6 || l3v7) (r3v1 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o2 || o6 || o7) (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7) (l1v2 || l1v6 || l1v7) (r1v2 || r1v6 || r1v7) (l2v2 || l2v6 || l2v7) (r2v2 || r2v6 || r2v7) (l3v2 || l3v6 || l3v7) (r3v2 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o3 || o6 || o7) (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7) (l1v3 || l1v6 || l1v7) (r1v3 || r1v6 || r1v7) (l2v3 || l2v6 || l2v7) (r2v3 || r2v6 || r2v7) (l3v3 || l3v6 || l3v7) (r3v3 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o4 || o6 || o7) (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7) (l1v4 || l1v6 || l1v7) (r1v4 || r1v6 || r1v7) (l2v4 || l2v6 || l2v7) (r2v4 || r2v6 || r2v7) (l3v4 || l3v6 || l3v7) (r3v4 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    fixedEval4 (o5 || o6 || o7) (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7) (l1v5 || l1v6 || l1v7) (r1v5 || r1v6 || r1v7) (l2v5 || l2v6 || l2v7) (r2v5 || r2v6 || r2v7) (l3v5 || l3v6 || l3v7) (r3v5 || r3v6 || r3v7) z0 z1 z2 z3 l1g0 r1g0 l2g0 l2g1 r2g0 r2g1 l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 = true →
    False

theorem contradiction0_of_four (h : Contradiction4) : Contradiction0 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  refine h o0 o1 o2 o3 o4 o5 o6 o7 false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h0 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h1 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h2 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h3 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h4 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h5 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h6 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h7 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h8 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h9 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h10 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h11 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h12 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h13 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h14 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h15 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h16 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h17 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h18 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h19 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h20 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h21 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h22 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h23 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h24 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h25 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h26 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h27 | simpa only [fixedEval0, fixedEval4, Bool.false_and, Bool.or_false] using h28

theorem contradiction1_of_four (h : Contradiction4) : Contradiction1 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  refine h o0 o1 o2 o3 o4 o5 o6 o7 z0 false false false l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h0 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h1 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h2 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h3 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h4 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h5 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h6 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h7 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h8 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h9 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h10 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h11 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h12 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h13 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h14 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h15 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h16 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h17 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h18 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h19 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h20 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h21 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h22 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h23 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h24 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h25 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h26 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h27 | simpa only [fixedEval1, fixedEval4, Bool.false_and, Bool.or_false] using h28

theorem contradiction2_of_four (h : Contradiction4) : Contradiction2 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  refine h o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 false false l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h0 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h1 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h2 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h3 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h4 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h5 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h6 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h7 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h8 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h9 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h10 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h11 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h12 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h13 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h14 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h15 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h16 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h17 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h18 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h19 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h20 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h21 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h22 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h23 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h24 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h25 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h26 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h27 | simpa only [fixedEval2, fixedEval4, Bool.false_and, Bool.or_false] using h28

theorem contradiction3_of_four (h : Contradiction4) : Contradiction3 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  refine h o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 false l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 false false false false false false false false false false false false false false false false false false false false false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h0 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h1 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h2 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h3 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h4 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h5 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h6 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h7 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h8 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h9 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h10 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h11 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h12 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h13 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h14 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h15 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h16 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h17 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h18 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h19 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h20 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h21 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h22 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h23 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h24 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h25 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h26 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h27 | simpa only [fixedEval3, fixedEval4, Bool.false_and, Bool.or_false] using h28

theorem finishBridge (hfour : Contradiction4)
    : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro existsCircuit
  rcases existsCircuit with ⟨⟨k, lv, lg, rv, rg, ov, og⟩, _, hb, evaluation⟩
  change k ≤ 4 at hb
  interval_cases k
  · refine contradiction0_of_four hfour (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world14, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world41, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world49.toFinset promised49).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world49, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).1
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world192, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 2 absent15
      rw [inserted15] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world15, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).2 4 absent30
      rw [inserted30] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world30, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 5 absent43
      rw [inserted43] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world43, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 5 absent51
      rw [inserted51] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world51, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 4 absent57
      rw [inserted57] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world57, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).2 5 absent99
      rw [inserted99] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world99, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 3 absent140
      rw [inserted140] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world140, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 4 absent148
      rw [inserted148] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world148, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 5 absent164
      rw [inserted164] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world164, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 7 absent169
      rw [inserted169] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world169, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 0 absent193
      rw [inserted193] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world193, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 1 absent194
      rw [inserted194] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world194, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 6 absent196
      rw [inserted196] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world196, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 3 absent200
      rw [inserted200] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world200, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 4 absent208
      rw [inserted208] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world208, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 5 absent224
      rw [inserted224] at h
      rw [reflectEval, eval0] at h
      simpa only [fixedEval0, world224, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction1_of_four hfour (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world14, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world41, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world49.toFinset promised49).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world49, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).1
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world192, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 2 absent15
      rw [inserted15] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world15, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).2 4 absent30
      rw [inserted30] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world30, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 5 absent43
      rw [inserted43] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world43, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 5 absent51
      rw [inserted51] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world51, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 4 absent57
      rw [inserted57] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world57, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).2 5 absent99
      rw [inserted99] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world99, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 3 absent140
      rw [inserted140] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world140, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 4 absent148
      rw [inserted148] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world148, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 5 absent164
      rw [inserted164] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world164, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 7 absent169
      rw [inserted169] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world169, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 0 absent193
      rw [inserted193] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world193, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 1 absent194
      rw [inserted194] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world194, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 6 absent196
      rw [inserted196] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world196, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 3 absent200
      rw [inserted200] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world200, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 4 absent208
      rw [inserted208] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world208, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 5 absent224
      rw [inserted224] at h
      rw [reflectEval, eval1] at h
      simpa only [fixedEval1, world224, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction2_of_four hfour (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (1 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) (decide (0 ∈ lv 1)) (decide (1 ∈ lv 1)) (decide (2 ∈ lv 1)) (decide (3 ∈ lv 1)) (decide (4 ∈ lv 1)) (decide (5 ∈ lv 1)) (decide (6 ∈ lv 1)) (decide (7 ∈ lv 1)) (decide (0 ∈ lg 1)) (decide (0 ∈ rv 1)) (decide (1 ∈ rv 1)) (decide (2 ∈ rv 1)) (decide (3 ∈ rv 1)) (decide (4 ∈ rv 1)) (decide (5 ∈ rv 1)) (decide (6 ∈ rv 1)) (decide (7 ∈ rv 1)) (decide (0 ∈ rg 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world14, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world41, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world49.toFinset promised49).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world49, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).1
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world192, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 2 absent15
      rw [inserted15] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world15, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).2 4 absent30
      rw [inserted30] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world30, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 5 absent43
      rw [inserted43] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world43, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 5 absent51
      rw [inserted51] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world51, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 4 absent57
      rw [inserted57] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world57, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).2 5 absent99
      rw [inserted99] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world99, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 3 absent140
      rw [inserted140] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world140, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 4 absent148
      rw [inserted148] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world148, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 5 absent164
      rw [inserted164] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world164, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 7 absent169
      rw [inserted169] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world169, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 0 absent193
      rw [inserted193] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world193, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 1 absent194
      rw [inserted194] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world194, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 6 absent196
      rw [inserted196] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world196, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 3 absent200
      rw [inserted200] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world200, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 4 absent208
      rw [inserted208] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world208, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 5 absent224
      rw [inserted224] at h
      rw [reflectEval, eval2] at h
      simpa only [fixedEval2, world224, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine contradiction3_of_four hfour (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (1 ∈ og)) (decide (2 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) (decide (0 ∈ lv 1)) (decide (1 ∈ lv 1)) (decide (2 ∈ lv 1)) (decide (3 ∈ lv 1)) (decide (4 ∈ lv 1)) (decide (5 ∈ lv 1)) (decide (6 ∈ lv 1)) (decide (7 ∈ lv 1)) (decide (0 ∈ lg 1)) (decide (0 ∈ rv 1)) (decide (1 ∈ rv 1)) (decide (2 ∈ rv 1)) (decide (3 ∈ rv 1)) (decide (4 ∈ rv 1)) (decide (5 ∈ rv 1)) (decide (6 ∈ rv 1)) (decide (7 ∈ rv 1)) (decide (0 ∈ rg 1)) (decide (0 ∈ lv 2)) (decide (1 ∈ lv 2)) (decide (2 ∈ lv 2)) (decide (3 ∈ lv 2)) (decide (4 ∈ lv 2)) (decide (5 ∈ lv 2)) (decide (6 ∈ lv 2)) (decide (7 ∈ lv 2)) (decide (0 ∈ lg 2)) (decide (1 ∈ lg 2)) (decide (0 ∈ rv 2)) (decide (1 ∈ rv 2)) (decide (2 ∈ rv 2)) (decide (3 ∈ rv 2)) (decide (4 ∈ rv 2)) (decide (5 ∈ rv 2)) (decide (6 ∈ rv 2)) (decide (7 ∈ rv 2)) (decide (0 ∈ rg 2)) (decide (1 ∈ rg 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world14, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world41, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world49.toFinset promised49).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world49, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).1
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world192, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 2 absent15
      rw [inserted15] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world15, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).2 4 absent30
      rw [inserted30] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world30, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 5 absent43
      rw [inserted43] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world43, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 5 absent51
      rw [inserted51] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world51, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 4 absent57
      rw [inserted57] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world57, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).2 5 absent99
      rw [inserted99] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world99, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 3 absent140
      rw [inserted140] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world140, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 4 absent148
      rw [inserted148] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world148, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 5 absent164
      rw [inserted164] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world164, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 7 absent169
      rw [inserted169] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world169, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 0 absent193
      rw [inserted193] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world193, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 1 absent194
      rw [inserted194] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world194, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 6 absent196
      rw [inserted196] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world196, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 3 absent200
      rw [inserted200] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world200, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 4 absent208
      rw [inserted208] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world208, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 5 absent224
      rw [inserted224] at h
      rw [reflectEval, eval3] at h
      simpa only [fixedEval3, world224, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
  · refine hfour (decide (0 ∈ ov)) (decide (1 ∈ ov)) (decide (2 ∈ ov)) (decide (3 ∈ ov)) (decide (4 ∈ ov)) (decide (5 ∈ ov)) (decide (6 ∈ ov)) (decide (7 ∈ ov)) (decide (0 ∈ og)) (decide (1 ∈ og)) (decide (2 ∈ og)) (decide (3 ∈ og)) (decide (0 ∈ lv 0)) (decide (1 ∈ lv 0)) (decide (2 ∈ lv 0)) (decide (3 ∈ lv 0)) (decide (4 ∈ lv 0)) (decide (5 ∈ lv 0)) (decide (6 ∈ lv 0)) (decide (7 ∈ lv 0)) (decide (0 ∈ rv 0)) (decide (1 ∈ rv 0)) (decide (2 ∈ rv 0)) (decide (3 ∈ rv 0)) (decide (4 ∈ rv 0)) (decide (5 ∈ rv 0)) (decide (6 ∈ rv 0)) (decide (7 ∈ rv 0)) (decide (0 ∈ lv 1)) (decide (1 ∈ lv 1)) (decide (2 ∈ lv 1)) (decide (3 ∈ lv 1)) (decide (4 ∈ lv 1)) (decide (5 ∈ lv 1)) (decide (6 ∈ lv 1)) (decide (7 ∈ lv 1)) (decide (0 ∈ lg 1)) (decide (0 ∈ rv 1)) (decide (1 ∈ rv 1)) (decide (2 ∈ rv 1)) (decide (3 ∈ rv 1)) (decide (4 ∈ rv 1)) (decide (5 ∈ rv 1)) (decide (6 ∈ rv 1)) (decide (7 ∈ rv 1)) (decide (0 ∈ rg 1)) (decide (0 ∈ lv 2)) (decide (1 ∈ lv 2)) (decide (2 ∈ lv 2)) (decide (3 ∈ lv 2)) (decide (4 ∈ lv 2)) (decide (5 ∈ lv 2)) (decide (6 ∈ lv 2)) (decide (7 ∈ lv 2)) (decide (0 ∈ lg 2)) (decide (1 ∈ lg 2)) (decide (0 ∈ rv 2)) (decide (1 ∈ rv 2)) (decide (2 ∈ rv 2)) (decide (3 ∈ rv 2)) (decide (4 ∈ rv 2)) (decide (5 ∈ rv 2)) (decide (6 ∈ rv 2)) (decide (7 ∈ rv 2)) (decide (0 ∈ rg 2)) (decide (1 ∈ rg 2)) (decide (0 ∈ lv 3)) (decide (1 ∈ lv 3)) (decide (2 ∈ lv 3)) (decide (3 ∈ lv 3)) (decide (4 ∈ lv 3)) (decide (5 ∈ lv 3)) (decide (6 ∈ lv 3)) (decide (7 ∈ lv 3)) (decide (0 ∈ lg 3)) (decide (1 ∈ lg 3)) (decide (2 ∈ lg 3)) (decide (0 ∈ rv 3)) (decide (1 ∈ rv 3)) (decide (2 ∈ rv 3)) (decide (3 ∈ rv 3)) (decide (4 ∈ rv 3)) (decide (5 ∈ rv 3)) (decide (6 ∈ rv 3)) (decide (7 ∈ rv 3)) (decide (0 ∈ rg 3)) (decide (1 ∈ rg 3)) (decide (2 ∈ rg 3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := (evaluation world11.toFinset promised11).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world11, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world14, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world19, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world22.toFinset promised22).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world22, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world41, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world49.toFinset promised49).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world49, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world67, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world132, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).1
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world192, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 2 absent15
      rw [inserted15] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world15, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 2 absent23
      rw [inserted23] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world23, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world14.toFinset promised14).2 4 absent30
      rw [inserted30] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world30, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 5 absent43
      rw [inserted43] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world43, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 5 absent51
      rw [inserted51] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world51, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 4 absent57
      rw [inserted57] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world57, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world11.toFinset promised11).2 6 absent75
      rw [inserted75] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world75, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world19.toFinset promised19).2 6 absent83
      rw [inserted83] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world83, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world67.toFinset promised67).2 5 absent99
      rw [inserted99] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world99, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 1 absent134
      rw [inserted134] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world134, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 3 absent140
      rw [inserted140] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world140, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 4 absent148
      rw [inserted148] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world148, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 5 absent164
      rw [inserted164] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world164, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world41.toFinset promised41).2 7 absent169
      rw [inserted169] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world169, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 0 absent193
      rw [inserted193] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world193, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 1 absent194
      rw [inserted194] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world194, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world132.toFinset promised132).2 6 absent196
      rw [inserted196] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world196, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 3 absent200
      rw [inserted200] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world200, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 4 absent208
      rw [inserted208] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world208, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
    · have h := (evaluation world192.toFinset promised192).2 5 absent224
      rw [inserted224] at h
      rw [reflectEval, eval4] at h
      simpa only [fixedEval4, world224, selectVars, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using h
end PEqualNP.Outside.L_meta_139077_aux

namespace PEqualNP.Outside.L_meta_139077_aux

def output4 (z0 z1 z2 z3 a0 a1 a2 a3 : Bool) : Bool :=
  (z0 && a0) || (z1 && a1) || (z2 && a2) || (z3 && a3)

def removeRead (safe read : Bool) : Bool := read && !safe

def safeOf (values : List Bool) : Bool := !(values.any id)

theorem noRemovedRead (safe read : Bool) : (safe && removeRead safe read) = false := by
  cases safe <;> simp [removeRead]

private theorem removedTerm (safe read value : Bool) (h : (safe && value) = false) :
    (removeRead safe read && value) = (read && value) := by
  cases safe <;> cases value <;> simp_all [removeRead]

private theorem negativeParts (bare z0 z1 z2 z3 a0 a1 a2 a3 : Bool)
    (h : (bare || output4 z0 z1 z2 z3 a0 a1 a2 a3) = false) :
    bare = false ∧ (z0 && a0) = false ∧ (z1 && a1) = false ∧
      (z2 && a2) = false ∧ (z3 && a3) = false := by
  simp only [output4, Bool.or_eq_false_iff] at h
  exact ⟨h.1, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

private theorem safeZero (value : Bool) {values : List Bool} (h : value ∈ values) :
    (safeOf values && value) = false := by
  cases value
  · simp
  · have hh : values.any id = true := List.any_eq_true.mpr ⟨true, h, rfl⟩
    simp [safeOf, hh]

private theorem safeClause (values : List Bool) : (safeOf values || values.any id) = true :=
  Bool.not_or_self _

private theorem outputMonotone (z0 z1 z2 z3 s0 s1 s2 s3 a0 a1 a2 a3 : Bool)
    (hz0 : z0 = true → s0 = true) (hz1 : z1 = true → s1 = true)
    (hz2 : z2 = true → s2 = true) (hz3 : z3 = true → s3 = true)
    (h : output4 z0 z1 z2 z3 a0 a1 a2 a3 = true) :
    output4 s0 s1 s2 s3 a0 a1 a2 a3 = true := by
  simp only [output4, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ((⟨hz,ha⟩ | ⟨hz,ha⟩) | ⟨hz,ha⟩) | ⟨hz,ha⟩
  · exact Or.inl (Or.inl (Or.inl ⟨hz0 hz,ha⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hz1 hz,ha⟩))
  · exact Or.inl (Or.inr ⟨hz2 hz,ha⟩)
  · exact Or.inr ⟨hz3 hz,ha⟩

private theorem preserveEarliest (s0 s1 s2 s3 a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (e0 : b0 = a0)
    (e1 : (s0 && a0) = false → b1 = a1)
    (e2 : (s0 && a0) = false → (s1 && a1) = false → b2 = a2)
    (e3 : (s0 && a0) = false → (s1 && a1) = false → (s2 && a2) = false → b3 = a3) :
    output4 s0 s1 s2 s3 b0 b1 b2 b3 = output4 s0 s1 s2 s3 a0 a1 a2 a3 := by
  unfold output4
  rw [e0]
  cases h0 : (s0 && a0)
  · rw [e1 h0]
    cases h1 : (s1 && a1)
    · rw [e2 h0 h1]
      cases h2 : (s2 && a2)
      · rw [e3 h0 h1 h2]
      · simp
    · simp
  · simp

def normalGate0 (lb rb : Bool) : Bool := (lb) && (rb)

def normalGate1 (lb rb lg0 rg0 a0 : Bool) : Bool := (lb || (lg0 && a0)) && (rb || (rg0 && a0))

def normalGate2 (lb rb lg0 lg1 rg0 rg1 a0 a1 : Bool) : Bool := (lb || (lg0 && a0) || (lg1 && a1)) && (rb || (rg0 && a0) || (rg1 && a1))

def normalGate3 (lb rb lg0 lg1 lg2 rg0 rg1 rg2 a0 a1 a2 : Bool) : Bool := (lb || (lg0 && a0) || (lg1 && a1) || (lg2 && a2)) && (rb || (rg0 && a0) || (rg1 && a1) || (rg2 && a2))

structure GateFlags where
  l0 : List Bool
  r0 : List Bool
  l1 : List Bool
  r1 : List Bool
  l2 : List Bool
  r2 : List Bool
  l3 : List Bool
  r3 : List Bool
  l1g0 : Bool
  r1g0 : Bool
  l2g0 : Bool
  l2g1 : Bool
  r2g0 : Bool
  r2g1 : Bool
  l3g0 : Bool
  l3g1 : Bool
  l3g2 : Bool
  r3g0 : Bool
  r3g1 : Bool
  r3g2 : Bool

def sideValue (bits : List Bool) (world : List Nat) : Bool :=
  world.foldl (fun acc v => acc || (bits[v]?).getD false) false

def worldGates (p : GateFlags) (w : List Nat) : Bool × Bool × Bool × Bool :=
  let a0 := normalGate0 (sideValue p.l0 w) (sideValue p.r0 w)
  let a1 := normalGate1 (sideValue p.l1 w) (sideValue p.r1 w) p.l1g0 p.r1g0 a0
  let a2 := normalGate2 (sideValue p.l2 w) (sideValue p.r2 w) p.l2g0 p.l2g1 p.r2g0 p.r2g1 a0 a1
  let a3 := normalGate3 (sideValue p.l3 w) (sideValue p.r3 w) p.l3g0 p.l3g1 p.l3g2 p.r3g0 p.r3g1 p.r3g2 a0 a1 a2
  (a0,a1,a2,a3)

def normalWorld (p : GateFlags) (w : List Nat) (z0 z1 z2 z3 : Bool) : Bool :=
  let a := worldGates p w
  output4 z0 z1 z2 z3 a.1 a.2.1 a.2.2.1 a.2.2.2

def NormalizedBody (p : GateFlags) (z0 z1 z2 z3 : Bool) : Prop :=
    (z0 && p.l1g0) = false →
    (z0 && p.r1g0) = false →
    (z0 && p.l2g0) = false →
    (z0 && p.r2g0) = false →
    (z1 && p.l2g1) = false →
    (z1 && p.r2g1) = false →
    (z0 && p.l3g0) = false →
    (z0 && p.r3g0) = false →
    (z1 && p.l3g1) = false →
    (z1 && p.r3g1) = false →
    (z2 && p.l3g2) = false →
    (z2 && p.r3g2) = false →
    normalWorld p [0, 1, 3] z0 z1 z2 z3 = false →
    normalWorld p [1, 2, 3] z0 z1 z2 z3 = false →
    normalWorld p [0, 1, 4] z0 z1 z2 z3 = false →
    normalWorld p [1, 2, 4] z0 z1 z2 z3 = false →
    normalWorld p [0, 3, 5] z0 z1 z2 z3 = false →
    normalWorld p [0, 4, 5] z0 z1 z2 z3 = false →
    normalWorld p [0, 1, 6] z0 z1 z2 z3 = false →
    normalWorld p [2, 7] z0 z1 z2 z3 = false →
    normalWorld p [6, 7] z0 z1 z2 z3 = false →
    normalWorld p [0, 1, 2, 3] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 2, 4] z0 z1 z2 z3 = true →
    normalWorld p [1, 2, 3, 4] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 3, 5] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 4, 5] z0 z1 z2 z3 = true →
    normalWorld p [0, 3, 4, 5] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 3, 6] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 4, 6] z0 z1 z2 z3 = true →
    normalWorld p [0, 1, 5, 6] z0 z1 z2 z3 = true →
    normalWorld p [1, 2, 7] z0 z1 z2 z3 = true →
    normalWorld p [2, 3, 7] z0 z1 z2 z3 = true →
    normalWorld p [2, 4, 7] z0 z1 z2 z3 = true →
    normalWorld p [2, 5, 7] z0 z1 z2 z3 = true →
    normalWorld p [0, 3, 5, 7] z0 z1 z2 z3 = true →
    normalWorld p [0, 6, 7] z0 z1 z2 z3 = true →
    normalWorld p [1, 6, 7] z0 z1 z2 z3 = true →
    normalWorld p [2, 6, 7] z0 z1 z2 z3 = true →
    normalWorld p [3, 6, 7] z0 z1 z2 z3 = true →
    normalWorld p [4, 6, 7] z0 z1 z2 z3 = true →
    normalWorld p [5, 6, 7] z0 z1 z2 z3 = true →
    (z0 || ([(worldGates p [0, 1, 3]).1, (worldGates p [1, 2, 3]).1, (worldGates p [0, 1, 4]).1, (worldGates p [1, 2, 4]).1, (worldGates p [0, 3, 5]).1, (worldGates p [0, 4, 5]).1, (worldGates p [0, 1, 6]).1, (worldGates p [2, 7]).1, (worldGates p [6, 7]).1] : List Bool).any id) = true →
    (z1 || ([(worldGates p [0, 1, 3]).2.1, (worldGates p [1, 2, 3]).2.1, (worldGates p [0, 1, 4]).2.1, (worldGates p [1, 2, 4]).2.1, (worldGates p [0, 3, 5]).2.1, (worldGates p [0, 4, 5]).2.1, (worldGates p [0, 1, 6]).2.1, (worldGates p [2, 7]).2.1, (worldGates p [6, 7]).2.1] : List Bool).any id) = true →
    (z2 || ([(worldGates p [0, 1, 3]).2.2.1, (worldGates p [1, 2, 3]).2.2.1, (worldGates p [0, 1, 4]).2.2.1, (worldGates p [1, 2, 4]).2.2.1, (worldGates p [0, 3, 5]).2.2.1, (worldGates p [0, 4, 5]).2.2.1, (worldGates p [0, 1, 6]).2.2.1, (worldGates p [2, 7]).2.2.1, (worldGates p [6, 7]).2.2.1] : List Bool).any id) = true →
    (z3 || ([(worldGates p [0, 1, 3]).2.2.2, (worldGates p [1, 2, 3]).2.2.2, (worldGates p [0, 1, 4]).2.2.2, (worldGates p [1, 2, 4]).2.2.2, (worldGates p [0, 3, 5]).2.2.2, (worldGates p [0, 4, 5]).2.2.2, (worldGates p [0, 1, 6]).2.2.2, (worldGates p [2, 7]).2.2.2, (worldGates p [6, 7]).2.2.2] : List Bool).any id) = true →
    False

def NormalizedContradiction4 : Prop :=
  ∀ (l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7 l3g0 l3g1 l3g2 r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7 r3g0 r3g1 r3g2 z0 z1 z2 z3 : Bool),
    NormalizedBody ⟨[l0v0, l0v1, l0v2, l0v3, l0v4, l0v5, l0v6, l0v7], [r0v0, r0v1, r0v2, r0v3, r0v4, r0v5, r0v6, r0v7], [l1v0, l1v1, l1v2, l1v3, l1v4, l1v5, l1v6, l1v7], [r1v0, r1v1, r1v2, r1v3, r1v4, r1v5, r1v6, r1v7], [l2v0, l2v1, l2v2, l2v3, l2v4, l2v5, l2v6, l2v7], [r2v0, r2v1, r2v2, r2v3, r2v4, r2v5, r2v6, r2v7], [l3v0, l3v1, l3v2, l3v3, l3v4, l3v5, l3v6, l3v7], [r3v0, r3v1, r3v2, r3v3, r3v4, r3v5, r3v6, r3v7], l1g0, r1g0, l2g0, l2g1, r2g0, r2g1, l3g0, l3g1, l3g2, r3g0, r3g1, r3g2⟩ z0 z1 z2 z3

end PEqualNP.Outside.L_meta_139077_aux

namespace PEqualNP.Outside.L_meta_139077_aux

theorem normalizeContradiction4 (H : NormalizedContradiction4) : Contradiction4 := by
  intro o0 o1 o2 o3 o4 o5 o6 o7 z0 z1 z2 z3 l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7 l3g0 l3g1 l3g2 r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7 r3g0 r3g1 r3g2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  let a0_0 := normalGate0 (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3)
  let a0_1 := normalGate1 (l1v0 || l1v1 || l1v3) (r1v0 || r1v1 || r1v3) l1g0 r1g0 a0_0
  let a0_2 := normalGate2 (l2v0 || l2v1 || l2v3) (r2v0 || r2v1 || r2v3) l2g0 l2g1 r2g0 r2g1 a0_0 a0_1
  let a0_3 := normalGate3 (l3v0 || l3v1 || l3v3) (r3v0 || r3v1 || r3v3) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a0_0 a0_1 a0_2
  have original0 : ((o0 || o1 || o3) || output4 z0 z1 z2 z3 a0_0 a0_1 a0_2 a0_3) = false := by
    change ((o0 || o1 || o3) || (z0 && a0_0) || (z1 && a0_1) || (z2 && a0_2) || (z3 && a0_3)) = false at h0
    simpa only [output4, Bool.or_assoc] using h0
  have parts0 := negativeParts (o0 || o1 || o3) z0 z1 z2 z3 a0_0 a0_1 a0_2 a0_3 original0
  let a1_0 := normalGate0 (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3)
  let a1_1 := normalGate1 (l1v1 || l1v2 || l1v3) (r1v1 || r1v2 || r1v3) l1g0 r1g0 a1_0
  let a1_2 := normalGate2 (l2v1 || l2v2 || l2v3) (r2v1 || r2v2 || r2v3) l2g0 l2g1 r2g0 r2g1 a1_0 a1_1
  let a1_3 := normalGate3 (l3v1 || l3v2 || l3v3) (r3v1 || r3v2 || r3v3) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a1_0 a1_1 a1_2
  have original1 : ((o1 || o2 || o3) || output4 z0 z1 z2 z3 a1_0 a1_1 a1_2 a1_3) = false := by
    change ((o1 || o2 || o3) || (z0 && a1_0) || (z1 && a1_1) || (z2 && a1_2) || (z3 && a1_3)) = false at h1
    simpa only [output4, Bool.or_assoc] using h1
  have parts1 := negativeParts (o1 || o2 || o3) z0 z1 z2 z3 a1_0 a1_1 a1_2 a1_3 original1
  let a2_0 := normalGate0 (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4)
  let a2_1 := normalGate1 (l1v0 || l1v1 || l1v4) (r1v0 || r1v1 || r1v4) l1g0 r1g0 a2_0
  let a2_2 := normalGate2 (l2v0 || l2v1 || l2v4) (r2v0 || r2v1 || r2v4) l2g0 l2g1 r2g0 r2g1 a2_0 a2_1
  let a2_3 := normalGate3 (l3v0 || l3v1 || l3v4) (r3v0 || r3v1 || r3v4) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a2_0 a2_1 a2_2
  have original2 : ((o0 || o1 || o4) || output4 z0 z1 z2 z3 a2_0 a2_1 a2_2 a2_3) = false := by
    change ((o0 || o1 || o4) || (z0 && a2_0) || (z1 && a2_1) || (z2 && a2_2) || (z3 && a2_3)) = false at h2
    simpa only [output4, Bool.or_assoc] using h2
  have parts2 := negativeParts (o0 || o1 || o4) z0 z1 z2 z3 a2_0 a2_1 a2_2 a2_3 original2
  let a3_0 := normalGate0 (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4)
  let a3_1 := normalGate1 (l1v1 || l1v2 || l1v4) (r1v1 || r1v2 || r1v4) l1g0 r1g0 a3_0
  let a3_2 := normalGate2 (l2v1 || l2v2 || l2v4) (r2v1 || r2v2 || r2v4) l2g0 l2g1 r2g0 r2g1 a3_0 a3_1
  let a3_3 := normalGate3 (l3v1 || l3v2 || l3v4) (r3v1 || r3v2 || r3v4) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a3_0 a3_1 a3_2
  have original3 : ((o1 || o2 || o4) || output4 z0 z1 z2 z3 a3_0 a3_1 a3_2 a3_3) = false := by
    change ((o1 || o2 || o4) || (z0 && a3_0) || (z1 && a3_1) || (z2 && a3_2) || (z3 && a3_3)) = false at h3
    simpa only [output4, Bool.or_assoc] using h3
  have parts3 := negativeParts (o1 || o2 || o4) z0 z1 z2 z3 a3_0 a3_1 a3_2 a3_3 original3
  let a4_0 := normalGate0 (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5)
  let a4_1 := normalGate1 (l1v0 || l1v3 || l1v5) (r1v0 || r1v3 || r1v5) l1g0 r1g0 a4_0
  let a4_2 := normalGate2 (l2v0 || l2v3 || l2v5) (r2v0 || r2v3 || r2v5) l2g0 l2g1 r2g0 r2g1 a4_0 a4_1
  let a4_3 := normalGate3 (l3v0 || l3v3 || l3v5) (r3v0 || r3v3 || r3v5) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a4_0 a4_1 a4_2
  have original4 : ((o0 || o3 || o5) || output4 z0 z1 z2 z3 a4_0 a4_1 a4_2 a4_3) = false := by
    change ((o0 || o3 || o5) || (z0 && a4_0) || (z1 && a4_1) || (z2 && a4_2) || (z3 && a4_3)) = false at h4
    simpa only [output4, Bool.or_assoc] using h4
  have parts4 := negativeParts (o0 || o3 || o5) z0 z1 z2 z3 a4_0 a4_1 a4_2 a4_3 original4
  let a5_0 := normalGate0 (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5)
  let a5_1 := normalGate1 (l1v0 || l1v4 || l1v5) (r1v0 || r1v4 || r1v5) l1g0 r1g0 a5_0
  let a5_2 := normalGate2 (l2v0 || l2v4 || l2v5) (r2v0 || r2v4 || r2v5) l2g0 l2g1 r2g0 r2g1 a5_0 a5_1
  let a5_3 := normalGate3 (l3v0 || l3v4 || l3v5) (r3v0 || r3v4 || r3v5) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a5_0 a5_1 a5_2
  have original5 : ((o0 || o4 || o5) || output4 z0 z1 z2 z3 a5_0 a5_1 a5_2 a5_3) = false := by
    change ((o0 || o4 || o5) || (z0 && a5_0) || (z1 && a5_1) || (z2 && a5_2) || (z3 && a5_3)) = false at h5
    simpa only [output4, Bool.or_assoc] using h5
  have parts5 := negativeParts (o0 || o4 || o5) z0 z1 z2 z3 a5_0 a5_1 a5_2 a5_3 original5
  let a6_0 := normalGate0 (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6)
  let a6_1 := normalGate1 (l1v0 || l1v1 || l1v6) (r1v0 || r1v1 || r1v6) l1g0 r1g0 a6_0
  let a6_2 := normalGate2 (l2v0 || l2v1 || l2v6) (r2v0 || r2v1 || r2v6) l2g0 l2g1 r2g0 r2g1 a6_0 a6_1
  let a6_3 := normalGate3 (l3v0 || l3v1 || l3v6) (r3v0 || r3v1 || r3v6) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a6_0 a6_1 a6_2
  have original6 : ((o0 || o1 || o6) || output4 z0 z1 z2 z3 a6_0 a6_1 a6_2 a6_3) = false := by
    change ((o0 || o1 || o6) || (z0 && a6_0) || (z1 && a6_1) || (z2 && a6_2) || (z3 && a6_3)) = false at h6
    simpa only [output4, Bool.or_assoc] using h6
  have parts6 := negativeParts (o0 || o1 || o6) z0 z1 z2 z3 a6_0 a6_1 a6_2 a6_3 original6
  let a7_0 := normalGate0 (l0v2 || l0v7) (r0v2 || r0v7)
  let a7_1 := normalGate1 (l1v2 || l1v7) (r1v2 || r1v7) l1g0 r1g0 a7_0
  let a7_2 := normalGate2 (l2v2 || l2v7) (r2v2 || r2v7) l2g0 l2g1 r2g0 r2g1 a7_0 a7_1
  let a7_3 := normalGate3 (l3v2 || l3v7) (r3v2 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a7_0 a7_1 a7_2
  have original7 : ((o2 || o7) || output4 z0 z1 z2 z3 a7_0 a7_1 a7_2 a7_3) = false := by
    change ((o2 || o7) || (z0 && a7_0) || (z1 && a7_1) || (z2 && a7_2) || (z3 && a7_3)) = false at h7
    simpa only [output4, Bool.or_assoc] using h7
  have parts7 := negativeParts (o2 || o7) z0 z1 z2 z3 a7_0 a7_1 a7_2 a7_3 original7
  let a8_0 := normalGate0 (l0v6 || l0v7) (r0v6 || r0v7)
  let a8_1 := normalGate1 (l1v6 || l1v7) (r1v6 || r1v7) l1g0 r1g0 a8_0
  let a8_2 := normalGate2 (l2v6 || l2v7) (r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a8_0 a8_1
  let a8_3 := normalGate3 (l3v6 || l3v7) (r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a8_0 a8_1 a8_2
  have original8 : ((o6 || o7) || output4 z0 z1 z2 z3 a8_0 a8_1 a8_2 a8_3) = false := by
    change ((o6 || o7) || (z0 && a8_0) || (z1 && a8_1) || (z2 && a8_2) || (z3 && a8_3)) = false at h8
    simpa only [output4, Bool.or_assoc] using h8
  have parts8 := negativeParts (o6 || o7) z0 z1 z2 z3 a8_0 a8_1 a8_2 a8_3 original8
  let a9_0 := normalGate0 (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3)
  let a9_1 := normalGate1 (l1v0 || l1v1 || l1v2 || l1v3) (r1v0 || r1v1 || r1v2 || r1v3) l1g0 r1g0 a9_0
  let a9_2 := normalGate2 (l2v0 || l2v1 || l2v2 || l2v3) (r2v0 || r2v1 || r2v2 || r2v3) l2g0 l2g1 r2g0 r2g1 a9_0 a9_1
  let a9_3 := normalGate3 (l3v0 || l3v1 || l3v2 || l3v3) (r3v0 || r3v1 || r3v2 || r3v3) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a9_0 a9_1 a9_2
  have original9 : ((o0 || o1 || o2 || o3) || output4 z0 z1 z2 z3 a9_0 a9_1 a9_2 a9_3) = true := by
    change ((o0 || o1 || o2 || o3) || (z0 && a9_0) || (z1 && a9_1) || (z2 && a9_2) || (z3 && a9_3)) = true at h9
    simpa only [output4, Bool.or_assoc] using h9
  let a10_0 := normalGate0 (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4)
  let a10_1 := normalGate1 (l1v0 || l1v1 || l1v2 || l1v4) (r1v0 || r1v1 || r1v2 || r1v4) l1g0 r1g0 a10_0
  let a10_2 := normalGate2 (l2v0 || l2v1 || l2v2 || l2v4) (r2v0 || r2v1 || r2v2 || r2v4) l2g0 l2g1 r2g0 r2g1 a10_0 a10_1
  let a10_3 := normalGate3 (l3v0 || l3v1 || l3v2 || l3v4) (r3v0 || r3v1 || r3v2 || r3v4) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a10_0 a10_1 a10_2
  have original10 : ((o0 || o1 || o2 || o4) || output4 z0 z1 z2 z3 a10_0 a10_1 a10_2 a10_3) = true := by
    change ((o0 || o1 || o2 || o4) || (z0 && a10_0) || (z1 && a10_1) || (z2 && a10_2) || (z3 && a10_3)) = true at h10
    simpa only [output4, Bool.or_assoc] using h10
  let a11_0 := normalGate0 (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4)
  let a11_1 := normalGate1 (l1v1 || l1v2 || l1v3 || l1v4) (r1v1 || r1v2 || r1v3 || r1v4) l1g0 r1g0 a11_0
  let a11_2 := normalGate2 (l2v1 || l2v2 || l2v3 || l2v4) (r2v1 || r2v2 || r2v3 || r2v4) l2g0 l2g1 r2g0 r2g1 a11_0 a11_1
  let a11_3 := normalGate3 (l3v1 || l3v2 || l3v3 || l3v4) (r3v1 || r3v2 || r3v3 || r3v4) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a11_0 a11_1 a11_2
  have original11 : ((o1 || o2 || o3 || o4) || output4 z0 z1 z2 z3 a11_0 a11_1 a11_2 a11_3) = true := by
    change ((o1 || o2 || o3 || o4) || (z0 && a11_0) || (z1 && a11_1) || (z2 && a11_2) || (z3 && a11_3)) = true at h11
    simpa only [output4, Bool.or_assoc] using h11
  let a12_0 := normalGate0 (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5)
  let a12_1 := normalGate1 (l1v0 || l1v1 || l1v3 || l1v5) (r1v0 || r1v1 || r1v3 || r1v5) l1g0 r1g0 a12_0
  let a12_2 := normalGate2 (l2v0 || l2v1 || l2v3 || l2v5) (r2v0 || r2v1 || r2v3 || r2v5) l2g0 l2g1 r2g0 r2g1 a12_0 a12_1
  let a12_3 := normalGate3 (l3v0 || l3v1 || l3v3 || l3v5) (r3v0 || r3v1 || r3v3 || r3v5) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a12_0 a12_1 a12_2
  have original12 : ((o0 || o1 || o3 || o5) || output4 z0 z1 z2 z3 a12_0 a12_1 a12_2 a12_3) = true := by
    change ((o0 || o1 || o3 || o5) || (z0 && a12_0) || (z1 && a12_1) || (z2 && a12_2) || (z3 && a12_3)) = true at h12
    simpa only [output4, Bool.or_assoc] using h12
  let a13_0 := normalGate0 (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5)
  let a13_1 := normalGate1 (l1v0 || l1v1 || l1v4 || l1v5) (r1v0 || r1v1 || r1v4 || r1v5) l1g0 r1g0 a13_0
  let a13_2 := normalGate2 (l2v0 || l2v1 || l2v4 || l2v5) (r2v0 || r2v1 || r2v4 || r2v5) l2g0 l2g1 r2g0 r2g1 a13_0 a13_1
  let a13_3 := normalGate3 (l3v0 || l3v1 || l3v4 || l3v5) (r3v0 || r3v1 || r3v4 || r3v5) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a13_0 a13_1 a13_2
  have original13 : ((o0 || o1 || o4 || o5) || output4 z0 z1 z2 z3 a13_0 a13_1 a13_2 a13_3) = true := by
    change ((o0 || o1 || o4 || o5) || (z0 && a13_0) || (z1 && a13_1) || (z2 && a13_2) || (z3 && a13_3)) = true at h13
    simpa only [output4, Bool.or_assoc] using h13
  let a14_0 := normalGate0 (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5)
  let a14_1 := normalGate1 (l1v0 || l1v3 || l1v4 || l1v5) (r1v0 || r1v3 || r1v4 || r1v5) l1g0 r1g0 a14_0
  let a14_2 := normalGate2 (l2v0 || l2v3 || l2v4 || l2v5) (r2v0 || r2v3 || r2v4 || r2v5) l2g0 l2g1 r2g0 r2g1 a14_0 a14_1
  let a14_3 := normalGate3 (l3v0 || l3v3 || l3v4 || l3v5) (r3v0 || r3v3 || r3v4 || r3v5) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a14_0 a14_1 a14_2
  have original14 : ((o0 || o3 || o4 || o5) || output4 z0 z1 z2 z3 a14_0 a14_1 a14_2 a14_3) = true := by
    change ((o0 || o3 || o4 || o5) || (z0 && a14_0) || (z1 && a14_1) || (z2 && a14_2) || (z3 && a14_3)) = true at h14
    simpa only [output4, Bool.or_assoc] using h14
  let a15_0 := normalGate0 (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6)
  let a15_1 := normalGate1 (l1v0 || l1v1 || l1v3 || l1v6) (r1v0 || r1v1 || r1v3 || r1v6) l1g0 r1g0 a15_0
  let a15_2 := normalGate2 (l2v0 || l2v1 || l2v3 || l2v6) (r2v0 || r2v1 || r2v3 || r2v6) l2g0 l2g1 r2g0 r2g1 a15_0 a15_1
  let a15_3 := normalGate3 (l3v0 || l3v1 || l3v3 || l3v6) (r3v0 || r3v1 || r3v3 || r3v6) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a15_0 a15_1 a15_2
  have original15 : ((o0 || o1 || o3 || o6) || output4 z0 z1 z2 z3 a15_0 a15_1 a15_2 a15_3) = true := by
    change ((o0 || o1 || o3 || o6) || (z0 && a15_0) || (z1 && a15_1) || (z2 && a15_2) || (z3 && a15_3)) = true at h15
    simpa only [output4, Bool.or_assoc] using h15
  let a16_0 := normalGate0 (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6)
  let a16_1 := normalGate1 (l1v0 || l1v1 || l1v4 || l1v6) (r1v0 || r1v1 || r1v4 || r1v6) l1g0 r1g0 a16_0
  let a16_2 := normalGate2 (l2v0 || l2v1 || l2v4 || l2v6) (r2v0 || r2v1 || r2v4 || r2v6) l2g0 l2g1 r2g0 r2g1 a16_0 a16_1
  let a16_3 := normalGate3 (l3v0 || l3v1 || l3v4 || l3v6) (r3v0 || r3v1 || r3v4 || r3v6) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a16_0 a16_1 a16_2
  have original16 : ((o0 || o1 || o4 || o6) || output4 z0 z1 z2 z3 a16_0 a16_1 a16_2 a16_3) = true := by
    change ((o0 || o1 || o4 || o6) || (z0 && a16_0) || (z1 && a16_1) || (z2 && a16_2) || (z3 && a16_3)) = true at h16
    simpa only [output4, Bool.or_assoc] using h16
  let a17_0 := normalGate0 (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6)
  let a17_1 := normalGate1 (l1v0 || l1v1 || l1v5 || l1v6) (r1v0 || r1v1 || r1v5 || r1v6) l1g0 r1g0 a17_0
  let a17_2 := normalGate2 (l2v0 || l2v1 || l2v5 || l2v6) (r2v0 || r2v1 || r2v5 || r2v6) l2g0 l2g1 r2g0 r2g1 a17_0 a17_1
  let a17_3 := normalGate3 (l3v0 || l3v1 || l3v5 || l3v6) (r3v0 || r3v1 || r3v5 || r3v6) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a17_0 a17_1 a17_2
  have original17 : ((o0 || o1 || o5 || o6) || output4 z0 z1 z2 z3 a17_0 a17_1 a17_2 a17_3) = true := by
    change ((o0 || o1 || o5 || o6) || (z0 && a17_0) || (z1 && a17_1) || (z2 && a17_2) || (z3 && a17_3)) = true at h17
    simpa only [output4, Bool.or_assoc] using h17
  let a18_0 := normalGate0 (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7)
  let a18_1 := normalGate1 (l1v1 || l1v2 || l1v7) (r1v1 || r1v2 || r1v7) l1g0 r1g0 a18_0
  let a18_2 := normalGate2 (l2v1 || l2v2 || l2v7) (r2v1 || r2v2 || r2v7) l2g0 l2g1 r2g0 r2g1 a18_0 a18_1
  let a18_3 := normalGate3 (l3v1 || l3v2 || l3v7) (r3v1 || r3v2 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a18_0 a18_1 a18_2
  have original18 : ((o1 || o2 || o7) || output4 z0 z1 z2 z3 a18_0 a18_1 a18_2 a18_3) = true := by
    change ((o1 || o2 || o7) || (z0 && a18_0) || (z1 && a18_1) || (z2 && a18_2) || (z3 && a18_3)) = true at h18
    simpa only [output4, Bool.or_assoc] using h18
  let a19_0 := normalGate0 (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7)
  let a19_1 := normalGate1 (l1v2 || l1v3 || l1v7) (r1v2 || r1v3 || r1v7) l1g0 r1g0 a19_0
  let a19_2 := normalGate2 (l2v2 || l2v3 || l2v7) (r2v2 || r2v3 || r2v7) l2g0 l2g1 r2g0 r2g1 a19_0 a19_1
  let a19_3 := normalGate3 (l3v2 || l3v3 || l3v7) (r3v2 || r3v3 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a19_0 a19_1 a19_2
  have original19 : ((o2 || o3 || o7) || output4 z0 z1 z2 z3 a19_0 a19_1 a19_2 a19_3) = true := by
    change ((o2 || o3 || o7) || (z0 && a19_0) || (z1 && a19_1) || (z2 && a19_2) || (z3 && a19_3)) = true at h19
    simpa only [output4, Bool.or_assoc] using h19
  let a20_0 := normalGate0 (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7)
  let a20_1 := normalGate1 (l1v2 || l1v4 || l1v7) (r1v2 || r1v4 || r1v7) l1g0 r1g0 a20_0
  let a20_2 := normalGate2 (l2v2 || l2v4 || l2v7) (r2v2 || r2v4 || r2v7) l2g0 l2g1 r2g0 r2g1 a20_0 a20_1
  let a20_3 := normalGate3 (l3v2 || l3v4 || l3v7) (r3v2 || r3v4 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a20_0 a20_1 a20_2
  have original20 : ((o2 || o4 || o7) || output4 z0 z1 z2 z3 a20_0 a20_1 a20_2 a20_3) = true := by
    change ((o2 || o4 || o7) || (z0 && a20_0) || (z1 && a20_1) || (z2 && a20_2) || (z3 && a20_3)) = true at h20
    simpa only [output4, Bool.or_assoc] using h20
  let a21_0 := normalGate0 (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7)
  let a21_1 := normalGate1 (l1v2 || l1v5 || l1v7) (r1v2 || r1v5 || r1v7) l1g0 r1g0 a21_0
  let a21_2 := normalGate2 (l2v2 || l2v5 || l2v7) (r2v2 || r2v5 || r2v7) l2g0 l2g1 r2g0 r2g1 a21_0 a21_1
  let a21_3 := normalGate3 (l3v2 || l3v5 || l3v7) (r3v2 || r3v5 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a21_0 a21_1 a21_2
  have original21 : ((o2 || o5 || o7) || output4 z0 z1 z2 z3 a21_0 a21_1 a21_2 a21_3) = true := by
    change ((o2 || o5 || o7) || (z0 && a21_0) || (z1 && a21_1) || (z2 && a21_2) || (z3 && a21_3)) = true at h21
    simpa only [output4, Bool.or_assoc] using h21
  let a22_0 := normalGate0 (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7)
  let a22_1 := normalGate1 (l1v0 || l1v3 || l1v5 || l1v7) (r1v0 || r1v3 || r1v5 || r1v7) l1g0 r1g0 a22_0
  let a22_2 := normalGate2 (l2v0 || l2v3 || l2v5 || l2v7) (r2v0 || r2v3 || r2v5 || r2v7) l2g0 l2g1 r2g0 r2g1 a22_0 a22_1
  let a22_3 := normalGate3 (l3v0 || l3v3 || l3v5 || l3v7) (r3v0 || r3v3 || r3v5 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a22_0 a22_1 a22_2
  have original22 : ((o0 || o3 || o5 || o7) || output4 z0 z1 z2 z3 a22_0 a22_1 a22_2 a22_3) = true := by
    change ((o0 || o3 || o5 || o7) || (z0 && a22_0) || (z1 && a22_1) || (z2 && a22_2) || (z3 && a22_3)) = true at h22
    simpa only [output4, Bool.or_assoc] using h22
  let a23_0 := normalGate0 (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7)
  let a23_1 := normalGate1 (l1v0 || l1v6 || l1v7) (r1v0 || r1v6 || r1v7) l1g0 r1g0 a23_0
  let a23_2 := normalGate2 (l2v0 || l2v6 || l2v7) (r2v0 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a23_0 a23_1
  let a23_3 := normalGate3 (l3v0 || l3v6 || l3v7) (r3v0 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a23_0 a23_1 a23_2
  have original23 : ((o0 || o6 || o7) || output4 z0 z1 z2 z3 a23_0 a23_1 a23_2 a23_3) = true := by
    change ((o0 || o6 || o7) || (z0 && a23_0) || (z1 && a23_1) || (z2 && a23_2) || (z3 && a23_3)) = true at h23
    simpa only [output4, Bool.or_assoc] using h23
  let a24_0 := normalGate0 (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7)
  let a24_1 := normalGate1 (l1v1 || l1v6 || l1v7) (r1v1 || r1v6 || r1v7) l1g0 r1g0 a24_0
  let a24_2 := normalGate2 (l2v1 || l2v6 || l2v7) (r2v1 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a24_0 a24_1
  let a24_3 := normalGate3 (l3v1 || l3v6 || l3v7) (r3v1 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a24_0 a24_1 a24_2
  have original24 : ((o1 || o6 || o7) || output4 z0 z1 z2 z3 a24_0 a24_1 a24_2 a24_3) = true := by
    change ((o1 || o6 || o7) || (z0 && a24_0) || (z1 && a24_1) || (z2 && a24_2) || (z3 && a24_3)) = true at h24
    simpa only [output4, Bool.or_assoc] using h24
  let a25_0 := normalGate0 (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7)
  let a25_1 := normalGate1 (l1v2 || l1v6 || l1v7) (r1v2 || r1v6 || r1v7) l1g0 r1g0 a25_0
  let a25_2 := normalGate2 (l2v2 || l2v6 || l2v7) (r2v2 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a25_0 a25_1
  let a25_3 := normalGate3 (l3v2 || l3v6 || l3v7) (r3v2 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a25_0 a25_1 a25_2
  have original25 : ((o2 || o6 || o7) || output4 z0 z1 z2 z3 a25_0 a25_1 a25_2 a25_3) = true := by
    change ((o2 || o6 || o7) || (z0 && a25_0) || (z1 && a25_1) || (z2 && a25_2) || (z3 && a25_3)) = true at h25
    simpa only [output4, Bool.or_assoc] using h25
  let a26_0 := normalGate0 (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7)
  let a26_1 := normalGate1 (l1v3 || l1v6 || l1v7) (r1v3 || r1v6 || r1v7) l1g0 r1g0 a26_0
  let a26_2 := normalGate2 (l2v3 || l2v6 || l2v7) (r2v3 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a26_0 a26_1
  let a26_3 := normalGate3 (l3v3 || l3v6 || l3v7) (r3v3 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a26_0 a26_1 a26_2
  have original26 : ((o3 || o6 || o7) || output4 z0 z1 z2 z3 a26_0 a26_1 a26_2 a26_3) = true := by
    change ((o3 || o6 || o7) || (z0 && a26_0) || (z1 && a26_1) || (z2 && a26_2) || (z3 && a26_3)) = true at h26
    simpa only [output4, Bool.or_assoc] using h26
  let a27_0 := normalGate0 (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7)
  let a27_1 := normalGate1 (l1v4 || l1v6 || l1v7) (r1v4 || r1v6 || r1v7) l1g0 r1g0 a27_0
  let a27_2 := normalGate2 (l2v4 || l2v6 || l2v7) (r2v4 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a27_0 a27_1
  let a27_3 := normalGate3 (l3v4 || l3v6 || l3v7) (r3v4 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a27_0 a27_1 a27_2
  have original27 : ((o4 || o6 || o7) || output4 z0 z1 z2 z3 a27_0 a27_1 a27_2 a27_3) = true := by
    change ((o4 || o6 || o7) || (z0 && a27_0) || (z1 && a27_1) || (z2 && a27_2) || (z3 && a27_3)) = true at h27
    simpa only [output4, Bool.or_assoc] using h27
  let a28_0 := normalGate0 (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7)
  let a28_1 := normalGate1 (l1v5 || l1v6 || l1v7) (r1v5 || r1v6 || r1v7) l1g0 r1g0 a28_0
  let a28_2 := normalGate2 (l2v5 || l2v6 || l2v7) (r2v5 || r2v6 || r2v7) l2g0 l2g1 r2g0 r2g1 a28_0 a28_1
  let a28_3 := normalGate3 (l3v5 || l3v6 || l3v7) (r3v5 || r3v6 || r3v7) l3g0 l3g1 l3g2 r3g0 r3g1 r3g2 a28_0 a28_1 a28_2
  have original28 : ((o5 || o6 || o7) || output4 z0 z1 z2 z3 a28_0 a28_1 a28_2 a28_3) = true := by
    change ((o5 || o6 || o7) || (z0 && a28_0) || (z1 && a28_1) || (z2 && a28_2) || (z3 && a28_3)) = true at h28
    simpa only [output4, Bool.or_assoc] using h28
  have o0zero : o0 = false := by
    have h := parts0.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o1zero : o1 = false := by
    have h := parts0.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o2zero : o2 = false := by
    have h := parts1.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o3zero : o3 = false := by
    have h := parts0.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o4zero : o4 = false := by
    have h := parts2.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o5zero : o5 = false := by
    have h := parts4.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o6zero : o6 = false := by
    have h := parts6.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  have o7zero : o7 = false := by
    have h := parts7.1
    simp only [Bool.or_eq_false_iff] at h
    tauto
  let negs0 : List Bool := [a0_0, a1_0, a2_0, a3_0, a4_0, a5_0, a6_0, a7_0, a8_0]
  let s0 := safeOf negs0
  have lift0 (hz : z0 = true) : s0 = true := by
    have p0 : a0_0 = false := by
      simpa only [hz, Bool.true_and] using parts0.2.1
    have p1 : a1_0 = false := by
      simpa only [hz, Bool.true_and] using parts1.2.1
    have p2 : a2_0 = false := by
      simpa only [hz, Bool.true_and] using parts2.2.1
    have p3 : a3_0 = false := by
      simpa only [hz, Bool.true_and] using parts3.2.1
    have p4 : a4_0 = false := by
      simpa only [hz, Bool.true_and] using parts4.2.1
    have p5 : a5_0 = false := by
      simpa only [hz, Bool.true_and] using parts5.2.1
    have p6 : a6_0 = false := by
      simpa only [hz, Bool.true_and] using parts6.2.1
    have p7 : a7_0 = false := by
      simpa only [hz, Bool.true_and] using parts7.2.1
    have p8 : a8_0 = false := by
      simpa only [hz, Bool.true_and] using parts8.2.1
    simp only [s0, safeOf, negs0, List.any_cons, List.any_nil, id_eq, p0, p1, p2, p3, p4, p5, p6, p7, p8,
      Bool.false_or, Bool.not_false]
  let negs1 : List Bool := [a0_1, a1_1, a2_1, a3_1, a4_1, a5_1, a6_1, a7_1, a8_1]
  let s1 := safeOf negs1
  have lift1 (hz : z1 = true) : s1 = true := by
    have p0 : a0_1 = false := by
      simpa only [hz, Bool.true_and] using parts0.2.2.1
    have p1 : a1_1 = false := by
      simpa only [hz, Bool.true_and] using parts1.2.2.1
    have p2 : a2_1 = false := by
      simpa only [hz, Bool.true_and] using parts2.2.2.1
    have p3 : a3_1 = false := by
      simpa only [hz, Bool.true_and] using parts3.2.2.1
    have p4 : a4_1 = false := by
      simpa only [hz, Bool.true_and] using parts4.2.2.1
    have p5 : a5_1 = false := by
      simpa only [hz, Bool.true_and] using parts5.2.2.1
    have p6 : a6_1 = false := by
      simpa only [hz, Bool.true_and] using parts6.2.2.1
    have p7 : a7_1 = false := by
      simpa only [hz, Bool.true_and] using parts7.2.2.1
    have p8 : a8_1 = false := by
      simpa only [hz, Bool.true_and] using parts8.2.2.1
    simp only [s1, safeOf, negs1, List.any_cons, List.any_nil, id_eq, p0, p1, p2, p3, p4, p5, p6, p7, p8,
      Bool.false_or, Bool.not_false]
  let negs2 : List Bool := [a0_2, a1_2, a2_2, a3_2, a4_2, a5_2, a6_2, a7_2, a8_2]
  let s2 := safeOf negs2
  have lift2 (hz : z2 = true) : s2 = true := by
    have p0 : a0_2 = false := by
      simpa only [hz, Bool.true_and] using parts0.2.2.2.1
    have p1 : a1_2 = false := by
      simpa only [hz, Bool.true_and] using parts1.2.2.2.1
    have p2 : a2_2 = false := by
      simpa only [hz, Bool.true_and] using parts2.2.2.2.1
    have p3 : a3_2 = false := by
      simpa only [hz, Bool.true_and] using parts3.2.2.2.1
    have p4 : a4_2 = false := by
      simpa only [hz, Bool.true_and] using parts4.2.2.2.1
    have p5 : a5_2 = false := by
      simpa only [hz, Bool.true_and] using parts5.2.2.2.1
    have p6 : a6_2 = false := by
      simpa only [hz, Bool.true_and] using parts6.2.2.2.1
    have p7 : a7_2 = false := by
      simpa only [hz, Bool.true_and] using parts7.2.2.2.1
    have p8 : a8_2 = false := by
      simpa only [hz, Bool.true_and] using parts8.2.2.2.1
    simp only [s2, safeOf, negs2, List.any_cons, List.any_nil, id_eq, p0, p1, p2, p3, p4, p5, p6, p7, p8,
      Bool.false_or, Bool.not_false]
  let negs3 : List Bool := [a0_3, a1_3, a2_3, a3_3, a4_3, a5_3, a6_3, a7_3, a8_3]
  let s3 := safeOf negs3
  have lift3 (hz : z3 = true) : s3 = true := by
    have p0 : a0_3 = false := by
      simpa only [hz, Bool.true_and] using parts0.2.2.2.2
    have p1 : a1_3 = false := by
      simpa only [hz, Bool.true_and] using parts1.2.2.2.2
    have p2 : a2_3 = false := by
      simpa only [hz, Bool.true_and] using parts2.2.2.2.2
    have p3 : a3_3 = false := by
      simpa only [hz, Bool.true_and] using parts3.2.2.2.2
    have p4 : a4_3 = false := by
      simpa only [hz, Bool.true_and] using parts4.2.2.2.2
    have p5 : a5_3 = false := by
      simpa only [hz, Bool.true_and] using parts5.2.2.2.2
    have p6 : a6_3 = false := by
      simpa only [hz, Bool.true_and] using parts6.2.2.2.2
    have p7 : a7_3 = false := by
      simpa only [hz, Bool.true_and] using parts7.2.2.2.2
    have p8 : a8_3 = false := by
      simpa only [hz, Bool.true_and] using parts8.2.2.2.2
    simp only [s3, safeOf, negs3, List.any_cons, List.any_nil, id_eq, p0, p1, p2, p3, p4, p5, p6, p7, p8,
      Bool.false_or, Bool.not_false]
  let b0_0 := normalGate0 (l0v0 || l0v1 || l0v3) (r0v0 || r0v1 || r0v3)
  have same0_0 : b0_0 = a0_0 := rfl
  let b0_1 := normalGate1 (l1v0 || l1v1 || l1v3) (r1v0 || r1v1 || r1v3) (removeRead s0 l1g0) (removeRead s0 r1g0) b0_0
  have same0_1 (q0 : (s0 && a0_0) = false) : b0_1 = a0_1 := by
    have e0 : b0_0 = a0_0 := same0_0
    simp only [b0_1, a0_1, normalGate1, e0, removedTerm s0 _ a0_0 q0]
  let b0_2 := normalGate2 (l2v0 || l2v1 || l2v3) (r2v0 || r2v1 || r2v3) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b0_0 b0_1
  have same0_2 (q0 : (s0 && a0_0) = false) (q1 : (s1 && a0_1) = false) : b0_2 = a0_2 := by
    have e0 : b0_0 = a0_0 := same0_0
    have e1 : b0_1 = a0_1 := same0_1 q0
    simp only [b0_2, a0_2, normalGate2, e0, e1, removedTerm s0 _ a0_0 q0, removedTerm s1 _ a0_1 q1]
  let b0_3 := normalGate3 (l3v0 || l3v1 || l3v3) (r3v0 || r3v1 || r3v3) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b0_0 b0_1 b0_2
  have same0_3 (q0 : (s0 && a0_0) = false) (q1 : (s1 && a0_1) = false) (q2 : (s2 && a0_2) = false) : b0_3 = a0_3 := by
    have e0 : b0_0 = a0_0 := same0_0
    have e1 : b0_1 = a0_1 := same0_1 q0
    have e2 : b0_2 = a0_2 := same0_2 q0 q1
    simp only [b0_3, a0_3, normalGate3, e0, e1, e2, removedTerm s0 _ a0_0 q0, removedTerm s1 _ a0_1 q1, removedTerm s2 _ a0_2 q2]
  have zero0_0 : (s0 && a0_0) = false :=
    safeZero (values := negs0) a0_0 (by simp [negs0])
  have zero0_1 : (s1 && a0_1) = false :=
    safeZero (values := negs1) a0_1 (by simp [negs1])
  have zero0_2 : (s2 && a0_2) = false :=
    safeZero (values := negs2) a0_2 (by simp [negs2])
  have zero0_3 : (s3 && a0_3) = false :=
    safeZero (values := negs3) a0_3 (by simp [negs3])
  have negSame0_0 : b0_0 = a0_0 := same0_0
  have negSame0_1 : b0_1 = a0_1 := same0_1 zero0_0
  have negSame0_2 : b0_2 = a0_2 := same0_2 zero0_0 zero0_1
  have negSame0_3 : b0_3 = a0_3 := same0_3 zero0_0 zero0_1 zero0_2
  have oldSafe0 : output4 s0 s1 s2 s3 a0_0 a0_1 a0_2 a0_3 = false := by
    simp only [output4, zero0_0, zero0_1, zero0_2, zero0_3, Bool.false_or]
  have normalized0 : output4 s0 s1 s2 s3 b0_0 b0_1 b0_2 b0_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a0_0 a0_1 a0_2 a0_3 b0_0 b0_1 b0_2 b0_3 same0_0 same0_1 same0_2 same0_3).trans oldSafe0
  let b1_0 := normalGate0 (l0v1 || l0v2 || l0v3) (r0v1 || r0v2 || r0v3)
  have same1_0 : b1_0 = a1_0 := rfl
  let b1_1 := normalGate1 (l1v1 || l1v2 || l1v3) (r1v1 || r1v2 || r1v3) (removeRead s0 l1g0) (removeRead s0 r1g0) b1_0
  have same1_1 (q0 : (s0 && a1_0) = false) : b1_1 = a1_1 := by
    have e0 : b1_0 = a1_0 := same1_0
    simp only [b1_1, a1_1, normalGate1, e0, removedTerm s0 _ a1_0 q0]
  let b1_2 := normalGate2 (l2v1 || l2v2 || l2v3) (r2v1 || r2v2 || r2v3) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b1_0 b1_1
  have same1_2 (q0 : (s0 && a1_0) = false) (q1 : (s1 && a1_1) = false) : b1_2 = a1_2 := by
    have e0 : b1_0 = a1_0 := same1_0
    have e1 : b1_1 = a1_1 := same1_1 q0
    simp only [b1_2, a1_2, normalGate2, e0, e1, removedTerm s0 _ a1_0 q0, removedTerm s1 _ a1_1 q1]
  let b1_3 := normalGate3 (l3v1 || l3v2 || l3v3) (r3v1 || r3v2 || r3v3) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b1_0 b1_1 b1_2
  have same1_3 (q0 : (s0 && a1_0) = false) (q1 : (s1 && a1_1) = false) (q2 : (s2 && a1_2) = false) : b1_3 = a1_3 := by
    have e0 : b1_0 = a1_0 := same1_0
    have e1 : b1_1 = a1_1 := same1_1 q0
    have e2 : b1_2 = a1_2 := same1_2 q0 q1
    simp only [b1_3, a1_3, normalGate3, e0, e1, e2, removedTerm s0 _ a1_0 q0, removedTerm s1 _ a1_1 q1, removedTerm s2 _ a1_2 q2]
  have zero1_0 : (s0 && a1_0) = false :=
    safeZero (values := negs0) a1_0 (by simp [negs0])
  have zero1_1 : (s1 && a1_1) = false :=
    safeZero (values := negs1) a1_1 (by simp [negs1])
  have zero1_2 : (s2 && a1_2) = false :=
    safeZero (values := negs2) a1_2 (by simp [negs2])
  have zero1_3 : (s3 && a1_3) = false :=
    safeZero (values := negs3) a1_3 (by simp [negs3])
  have negSame1_0 : b1_0 = a1_0 := same1_0
  have negSame1_1 : b1_1 = a1_1 := same1_1 zero1_0
  have negSame1_2 : b1_2 = a1_2 := same1_2 zero1_0 zero1_1
  have negSame1_3 : b1_3 = a1_3 := same1_3 zero1_0 zero1_1 zero1_2
  have oldSafe1 : output4 s0 s1 s2 s3 a1_0 a1_1 a1_2 a1_3 = false := by
    simp only [output4, zero1_0, zero1_1, zero1_2, zero1_3, Bool.false_or]
  have normalized1 : output4 s0 s1 s2 s3 b1_0 b1_1 b1_2 b1_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a1_0 a1_1 a1_2 a1_3 b1_0 b1_1 b1_2 b1_3 same1_0 same1_1 same1_2 same1_3).trans oldSafe1
  let b2_0 := normalGate0 (l0v0 || l0v1 || l0v4) (r0v0 || r0v1 || r0v4)
  have same2_0 : b2_0 = a2_0 := rfl
  let b2_1 := normalGate1 (l1v0 || l1v1 || l1v4) (r1v0 || r1v1 || r1v4) (removeRead s0 l1g0) (removeRead s0 r1g0) b2_0
  have same2_1 (q0 : (s0 && a2_0) = false) : b2_1 = a2_1 := by
    have e0 : b2_0 = a2_0 := same2_0
    simp only [b2_1, a2_1, normalGate1, e0, removedTerm s0 _ a2_0 q0]
  let b2_2 := normalGate2 (l2v0 || l2v1 || l2v4) (r2v0 || r2v1 || r2v4) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b2_0 b2_1
  have same2_2 (q0 : (s0 && a2_0) = false) (q1 : (s1 && a2_1) = false) : b2_2 = a2_2 := by
    have e0 : b2_0 = a2_0 := same2_0
    have e1 : b2_1 = a2_1 := same2_1 q0
    simp only [b2_2, a2_2, normalGate2, e0, e1, removedTerm s0 _ a2_0 q0, removedTerm s1 _ a2_1 q1]
  let b2_3 := normalGate3 (l3v0 || l3v1 || l3v4) (r3v0 || r3v1 || r3v4) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b2_0 b2_1 b2_2
  have same2_3 (q0 : (s0 && a2_0) = false) (q1 : (s1 && a2_1) = false) (q2 : (s2 && a2_2) = false) : b2_3 = a2_3 := by
    have e0 : b2_0 = a2_0 := same2_0
    have e1 : b2_1 = a2_1 := same2_1 q0
    have e2 : b2_2 = a2_2 := same2_2 q0 q1
    simp only [b2_3, a2_3, normalGate3, e0, e1, e2, removedTerm s0 _ a2_0 q0, removedTerm s1 _ a2_1 q1, removedTerm s2 _ a2_2 q2]
  have zero2_0 : (s0 && a2_0) = false :=
    safeZero (values := negs0) a2_0 (by simp [negs0])
  have zero2_1 : (s1 && a2_1) = false :=
    safeZero (values := negs1) a2_1 (by simp [negs1])
  have zero2_2 : (s2 && a2_2) = false :=
    safeZero (values := negs2) a2_2 (by simp [negs2])
  have zero2_3 : (s3 && a2_3) = false :=
    safeZero (values := negs3) a2_3 (by simp [negs3])
  have negSame2_0 : b2_0 = a2_0 := same2_0
  have negSame2_1 : b2_1 = a2_1 := same2_1 zero2_0
  have negSame2_2 : b2_2 = a2_2 := same2_2 zero2_0 zero2_1
  have negSame2_3 : b2_3 = a2_3 := same2_3 zero2_0 zero2_1 zero2_2
  have oldSafe2 : output4 s0 s1 s2 s3 a2_0 a2_1 a2_2 a2_3 = false := by
    simp only [output4, zero2_0, zero2_1, zero2_2, zero2_3, Bool.false_or]
  have normalized2 : output4 s0 s1 s2 s3 b2_0 b2_1 b2_2 b2_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a2_0 a2_1 a2_2 a2_3 b2_0 b2_1 b2_2 b2_3 same2_0 same2_1 same2_2 same2_3).trans oldSafe2
  let b3_0 := normalGate0 (l0v1 || l0v2 || l0v4) (r0v1 || r0v2 || r0v4)
  have same3_0 : b3_0 = a3_0 := rfl
  let b3_1 := normalGate1 (l1v1 || l1v2 || l1v4) (r1v1 || r1v2 || r1v4) (removeRead s0 l1g0) (removeRead s0 r1g0) b3_0
  have same3_1 (q0 : (s0 && a3_0) = false) : b3_1 = a3_1 := by
    have e0 : b3_0 = a3_0 := same3_0
    simp only [b3_1, a3_1, normalGate1, e0, removedTerm s0 _ a3_0 q0]
  let b3_2 := normalGate2 (l2v1 || l2v2 || l2v4) (r2v1 || r2v2 || r2v4) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b3_0 b3_1
  have same3_2 (q0 : (s0 && a3_0) = false) (q1 : (s1 && a3_1) = false) : b3_2 = a3_2 := by
    have e0 : b3_0 = a3_0 := same3_0
    have e1 : b3_1 = a3_1 := same3_1 q0
    simp only [b3_2, a3_2, normalGate2, e0, e1, removedTerm s0 _ a3_0 q0, removedTerm s1 _ a3_1 q1]
  let b3_3 := normalGate3 (l3v1 || l3v2 || l3v4) (r3v1 || r3v2 || r3v4) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b3_0 b3_1 b3_2
  have same3_3 (q0 : (s0 && a3_0) = false) (q1 : (s1 && a3_1) = false) (q2 : (s2 && a3_2) = false) : b3_3 = a3_3 := by
    have e0 : b3_0 = a3_0 := same3_0
    have e1 : b3_1 = a3_1 := same3_1 q0
    have e2 : b3_2 = a3_2 := same3_2 q0 q1
    simp only [b3_3, a3_3, normalGate3, e0, e1, e2, removedTerm s0 _ a3_0 q0, removedTerm s1 _ a3_1 q1, removedTerm s2 _ a3_2 q2]
  have zero3_0 : (s0 && a3_0) = false :=
    safeZero (values := negs0) a3_0 (by simp [negs0])
  have zero3_1 : (s1 && a3_1) = false :=
    safeZero (values := negs1) a3_1 (by simp [negs1])
  have zero3_2 : (s2 && a3_2) = false :=
    safeZero (values := negs2) a3_2 (by simp [negs2])
  have zero3_3 : (s3 && a3_3) = false :=
    safeZero (values := negs3) a3_3 (by simp [negs3])
  have negSame3_0 : b3_0 = a3_0 := same3_0
  have negSame3_1 : b3_1 = a3_1 := same3_1 zero3_0
  have negSame3_2 : b3_2 = a3_2 := same3_2 zero3_0 zero3_1
  have negSame3_3 : b3_3 = a3_3 := same3_3 zero3_0 zero3_1 zero3_2
  have oldSafe3 : output4 s0 s1 s2 s3 a3_0 a3_1 a3_2 a3_3 = false := by
    simp only [output4, zero3_0, zero3_1, zero3_2, zero3_3, Bool.false_or]
  have normalized3 : output4 s0 s1 s2 s3 b3_0 b3_1 b3_2 b3_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a3_0 a3_1 a3_2 a3_3 b3_0 b3_1 b3_2 b3_3 same3_0 same3_1 same3_2 same3_3).trans oldSafe3
  let b4_0 := normalGate0 (l0v0 || l0v3 || l0v5) (r0v0 || r0v3 || r0v5)
  have same4_0 : b4_0 = a4_0 := rfl
  let b4_1 := normalGate1 (l1v0 || l1v3 || l1v5) (r1v0 || r1v3 || r1v5) (removeRead s0 l1g0) (removeRead s0 r1g0) b4_0
  have same4_1 (q0 : (s0 && a4_0) = false) : b4_1 = a4_1 := by
    have e0 : b4_0 = a4_0 := same4_0
    simp only [b4_1, a4_1, normalGate1, e0, removedTerm s0 _ a4_0 q0]
  let b4_2 := normalGate2 (l2v0 || l2v3 || l2v5) (r2v0 || r2v3 || r2v5) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b4_0 b4_1
  have same4_2 (q0 : (s0 && a4_0) = false) (q1 : (s1 && a4_1) = false) : b4_2 = a4_2 := by
    have e0 : b4_0 = a4_0 := same4_0
    have e1 : b4_1 = a4_1 := same4_1 q0
    simp only [b4_2, a4_2, normalGate2, e0, e1, removedTerm s0 _ a4_0 q0, removedTerm s1 _ a4_1 q1]
  let b4_3 := normalGate3 (l3v0 || l3v3 || l3v5) (r3v0 || r3v3 || r3v5) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b4_0 b4_1 b4_2
  have same4_3 (q0 : (s0 && a4_0) = false) (q1 : (s1 && a4_1) = false) (q2 : (s2 && a4_2) = false) : b4_3 = a4_3 := by
    have e0 : b4_0 = a4_0 := same4_0
    have e1 : b4_1 = a4_1 := same4_1 q0
    have e2 : b4_2 = a4_2 := same4_2 q0 q1
    simp only [b4_3, a4_3, normalGate3, e0, e1, e2, removedTerm s0 _ a4_0 q0, removedTerm s1 _ a4_1 q1, removedTerm s2 _ a4_2 q2]
  have zero4_0 : (s0 && a4_0) = false :=
    safeZero (values := negs0) a4_0 (by simp [negs0])
  have zero4_1 : (s1 && a4_1) = false :=
    safeZero (values := negs1) a4_1 (by simp [negs1])
  have zero4_2 : (s2 && a4_2) = false :=
    safeZero (values := negs2) a4_2 (by simp [negs2])
  have zero4_3 : (s3 && a4_3) = false :=
    safeZero (values := negs3) a4_3 (by simp [negs3])
  have negSame4_0 : b4_0 = a4_0 := same4_0
  have negSame4_1 : b4_1 = a4_1 := same4_1 zero4_0
  have negSame4_2 : b4_2 = a4_2 := same4_2 zero4_0 zero4_1
  have negSame4_3 : b4_3 = a4_3 := same4_3 zero4_0 zero4_1 zero4_2
  have oldSafe4 : output4 s0 s1 s2 s3 a4_0 a4_1 a4_2 a4_3 = false := by
    simp only [output4, zero4_0, zero4_1, zero4_2, zero4_3, Bool.false_or]
  have normalized4 : output4 s0 s1 s2 s3 b4_0 b4_1 b4_2 b4_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a4_0 a4_1 a4_2 a4_3 b4_0 b4_1 b4_2 b4_3 same4_0 same4_1 same4_2 same4_3).trans oldSafe4
  let b5_0 := normalGate0 (l0v0 || l0v4 || l0v5) (r0v0 || r0v4 || r0v5)
  have same5_0 : b5_0 = a5_0 := rfl
  let b5_1 := normalGate1 (l1v0 || l1v4 || l1v5) (r1v0 || r1v4 || r1v5) (removeRead s0 l1g0) (removeRead s0 r1g0) b5_0
  have same5_1 (q0 : (s0 && a5_0) = false) : b5_1 = a5_1 := by
    have e0 : b5_0 = a5_0 := same5_0
    simp only [b5_1, a5_1, normalGate1, e0, removedTerm s0 _ a5_0 q0]
  let b5_2 := normalGate2 (l2v0 || l2v4 || l2v5) (r2v0 || r2v4 || r2v5) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b5_0 b5_1
  have same5_2 (q0 : (s0 && a5_0) = false) (q1 : (s1 && a5_1) = false) : b5_2 = a5_2 := by
    have e0 : b5_0 = a5_0 := same5_0
    have e1 : b5_1 = a5_1 := same5_1 q0
    simp only [b5_2, a5_2, normalGate2, e0, e1, removedTerm s0 _ a5_0 q0, removedTerm s1 _ a5_1 q1]
  let b5_3 := normalGate3 (l3v0 || l3v4 || l3v5) (r3v0 || r3v4 || r3v5) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b5_0 b5_1 b5_2
  have same5_3 (q0 : (s0 && a5_0) = false) (q1 : (s1 && a5_1) = false) (q2 : (s2 && a5_2) = false) : b5_3 = a5_3 := by
    have e0 : b5_0 = a5_0 := same5_0
    have e1 : b5_1 = a5_1 := same5_1 q0
    have e2 : b5_2 = a5_2 := same5_2 q0 q1
    simp only [b5_3, a5_3, normalGate3, e0, e1, e2, removedTerm s0 _ a5_0 q0, removedTerm s1 _ a5_1 q1, removedTerm s2 _ a5_2 q2]
  have zero5_0 : (s0 && a5_0) = false :=
    safeZero (values := negs0) a5_0 (by simp [negs0])
  have zero5_1 : (s1 && a5_1) = false :=
    safeZero (values := negs1) a5_1 (by simp [negs1])
  have zero5_2 : (s2 && a5_2) = false :=
    safeZero (values := negs2) a5_2 (by simp [negs2])
  have zero5_3 : (s3 && a5_3) = false :=
    safeZero (values := negs3) a5_3 (by simp [negs3])
  have negSame5_0 : b5_0 = a5_0 := same5_0
  have negSame5_1 : b5_1 = a5_1 := same5_1 zero5_0
  have negSame5_2 : b5_2 = a5_2 := same5_2 zero5_0 zero5_1
  have negSame5_3 : b5_3 = a5_3 := same5_3 zero5_0 zero5_1 zero5_2
  have oldSafe5 : output4 s0 s1 s2 s3 a5_0 a5_1 a5_2 a5_3 = false := by
    simp only [output4, zero5_0, zero5_1, zero5_2, zero5_3, Bool.false_or]
  have normalized5 : output4 s0 s1 s2 s3 b5_0 b5_1 b5_2 b5_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a5_0 a5_1 a5_2 a5_3 b5_0 b5_1 b5_2 b5_3 same5_0 same5_1 same5_2 same5_3).trans oldSafe5
  let b6_0 := normalGate0 (l0v0 || l0v1 || l0v6) (r0v0 || r0v1 || r0v6)
  have same6_0 : b6_0 = a6_0 := rfl
  let b6_1 := normalGate1 (l1v0 || l1v1 || l1v6) (r1v0 || r1v1 || r1v6) (removeRead s0 l1g0) (removeRead s0 r1g0) b6_0
  have same6_1 (q0 : (s0 && a6_0) = false) : b6_1 = a6_1 := by
    have e0 : b6_0 = a6_0 := same6_0
    simp only [b6_1, a6_1, normalGate1, e0, removedTerm s0 _ a6_0 q0]
  let b6_2 := normalGate2 (l2v0 || l2v1 || l2v6) (r2v0 || r2v1 || r2v6) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b6_0 b6_1
  have same6_2 (q0 : (s0 && a6_0) = false) (q1 : (s1 && a6_1) = false) : b6_2 = a6_2 := by
    have e0 : b6_0 = a6_0 := same6_0
    have e1 : b6_1 = a6_1 := same6_1 q0
    simp only [b6_2, a6_2, normalGate2, e0, e1, removedTerm s0 _ a6_0 q0, removedTerm s1 _ a6_1 q1]
  let b6_3 := normalGate3 (l3v0 || l3v1 || l3v6) (r3v0 || r3v1 || r3v6) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b6_0 b6_1 b6_2
  have same6_3 (q0 : (s0 && a6_0) = false) (q1 : (s1 && a6_1) = false) (q2 : (s2 && a6_2) = false) : b6_3 = a6_3 := by
    have e0 : b6_0 = a6_0 := same6_0
    have e1 : b6_1 = a6_1 := same6_1 q0
    have e2 : b6_2 = a6_2 := same6_2 q0 q1
    simp only [b6_3, a6_3, normalGate3, e0, e1, e2, removedTerm s0 _ a6_0 q0, removedTerm s1 _ a6_1 q1, removedTerm s2 _ a6_2 q2]
  have zero6_0 : (s0 && a6_0) = false :=
    safeZero (values := negs0) a6_0 (by simp [negs0])
  have zero6_1 : (s1 && a6_1) = false :=
    safeZero (values := negs1) a6_1 (by simp [negs1])
  have zero6_2 : (s2 && a6_2) = false :=
    safeZero (values := negs2) a6_2 (by simp [negs2])
  have zero6_3 : (s3 && a6_3) = false :=
    safeZero (values := negs3) a6_3 (by simp [negs3])
  have negSame6_0 : b6_0 = a6_0 := same6_0
  have negSame6_1 : b6_1 = a6_1 := same6_1 zero6_0
  have negSame6_2 : b6_2 = a6_2 := same6_2 zero6_0 zero6_1
  have negSame6_3 : b6_3 = a6_3 := same6_3 zero6_0 zero6_1 zero6_2
  have oldSafe6 : output4 s0 s1 s2 s3 a6_0 a6_1 a6_2 a6_3 = false := by
    simp only [output4, zero6_0, zero6_1, zero6_2, zero6_3, Bool.false_or]
  have normalized6 : output4 s0 s1 s2 s3 b6_0 b6_1 b6_2 b6_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a6_0 a6_1 a6_2 a6_3 b6_0 b6_1 b6_2 b6_3 same6_0 same6_1 same6_2 same6_3).trans oldSafe6
  let b7_0 := normalGate0 (l0v2 || l0v7) (r0v2 || r0v7)
  have same7_0 : b7_0 = a7_0 := rfl
  let b7_1 := normalGate1 (l1v2 || l1v7) (r1v2 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b7_0
  have same7_1 (q0 : (s0 && a7_0) = false) : b7_1 = a7_1 := by
    have e0 : b7_0 = a7_0 := same7_0
    simp only [b7_1, a7_1, normalGate1, e0, removedTerm s0 _ a7_0 q0]
  let b7_2 := normalGate2 (l2v2 || l2v7) (r2v2 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b7_0 b7_1
  have same7_2 (q0 : (s0 && a7_0) = false) (q1 : (s1 && a7_1) = false) : b7_2 = a7_2 := by
    have e0 : b7_0 = a7_0 := same7_0
    have e1 : b7_1 = a7_1 := same7_1 q0
    simp only [b7_2, a7_2, normalGate2, e0, e1, removedTerm s0 _ a7_0 q0, removedTerm s1 _ a7_1 q1]
  let b7_3 := normalGate3 (l3v2 || l3v7) (r3v2 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b7_0 b7_1 b7_2
  have same7_3 (q0 : (s0 && a7_0) = false) (q1 : (s1 && a7_1) = false) (q2 : (s2 && a7_2) = false) : b7_3 = a7_3 := by
    have e0 : b7_0 = a7_0 := same7_0
    have e1 : b7_1 = a7_1 := same7_1 q0
    have e2 : b7_2 = a7_2 := same7_2 q0 q1
    simp only [b7_3, a7_3, normalGate3, e0, e1, e2, removedTerm s0 _ a7_0 q0, removedTerm s1 _ a7_1 q1, removedTerm s2 _ a7_2 q2]
  have zero7_0 : (s0 && a7_0) = false :=
    safeZero (values := negs0) a7_0 (by simp [negs0])
  have zero7_1 : (s1 && a7_1) = false :=
    safeZero (values := negs1) a7_1 (by simp [negs1])
  have zero7_2 : (s2 && a7_2) = false :=
    safeZero (values := negs2) a7_2 (by simp [negs2])
  have zero7_3 : (s3 && a7_3) = false :=
    safeZero (values := negs3) a7_3 (by simp [negs3])
  have negSame7_0 : b7_0 = a7_0 := same7_0
  have negSame7_1 : b7_1 = a7_1 := same7_1 zero7_0
  have negSame7_2 : b7_2 = a7_2 := same7_2 zero7_0 zero7_1
  have negSame7_3 : b7_3 = a7_3 := same7_3 zero7_0 zero7_1 zero7_2
  have oldSafe7 : output4 s0 s1 s2 s3 a7_0 a7_1 a7_2 a7_3 = false := by
    simp only [output4, zero7_0, zero7_1, zero7_2, zero7_3, Bool.false_or]
  have normalized7 : output4 s0 s1 s2 s3 b7_0 b7_1 b7_2 b7_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a7_0 a7_1 a7_2 a7_3 b7_0 b7_1 b7_2 b7_3 same7_0 same7_1 same7_2 same7_3).trans oldSafe7
  let b8_0 := normalGate0 (l0v6 || l0v7) (r0v6 || r0v7)
  have same8_0 : b8_0 = a8_0 := rfl
  let b8_1 := normalGate1 (l1v6 || l1v7) (r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b8_0
  have same8_1 (q0 : (s0 && a8_0) = false) : b8_1 = a8_1 := by
    have e0 : b8_0 = a8_0 := same8_0
    simp only [b8_1, a8_1, normalGate1, e0, removedTerm s0 _ a8_0 q0]
  let b8_2 := normalGate2 (l2v6 || l2v7) (r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b8_0 b8_1
  have same8_2 (q0 : (s0 && a8_0) = false) (q1 : (s1 && a8_1) = false) : b8_2 = a8_2 := by
    have e0 : b8_0 = a8_0 := same8_0
    have e1 : b8_1 = a8_1 := same8_1 q0
    simp only [b8_2, a8_2, normalGate2, e0, e1, removedTerm s0 _ a8_0 q0, removedTerm s1 _ a8_1 q1]
  let b8_3 := normalGate3 (l3v6 || l3v7) (r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b8_0 b8_1 b8_2
  have same8_3 (q0 : (s0 && a8_0) = false) (q1 : (s1 && a8_1) = false) (q2 : (s2 && a8_2) = false) : b8_3 = a8_3 := by
    have e0 : b8_0 = a8_0 := same8_0
    have e1 : b8_1 = a8_1 := same8_1 q0
    have e2 : b8_2 = a8_2 := same8_2 q0 q1
    simp only [b8_3, a8_3, normalGate3, e0, e1, e2, removedTerm s0 _ a8_0 q0, removedTerm s1 _ a8_1 q1, removedTerm s2 _ a8_2 q2]
  have zero8_0 : (s0 && a8_0) = false :=
    safeZero (values := negs0) a8_0 (by simp [negs0])
  have zero8_1 : (s1 && a8_1) = false :=
    safeZero (values := negs1) a8_1 (by simp [negs1])
  have zero8_2 : (s2 && a8_2) = false :=
    safeZero (values := negs2) a8_2 (by simp [negs2])
  have zero8_3 : (s3 && a8_3) = false :=
    safeZero (values := negs3) a8_3 (by simp [negs3])
  have negSame8_0 : b8_0 = a8_0 := same8_0
  have negSame8_1 : b8_1 = a8_1 := same8_1 zero8_0
  have negSame8_2 : b8_2 = a8_2 := same8_2 zero8_0 zero8_1
  have negSame8_3 : b8_3 = a8_3 := same8_3 zero8_0 zero8_1 zero8_2
  have oldSafe8 : output4 s0 s1 s2 s3 a8_0 a8_1 a8_2 a8_3 = false := by
    simp only [output4, zero8_0, zero8_1, zero8_2, zero8_3, Bool.false_or]
  have normalized8 : output4 s0 s1 s2 s3 b8_0 b8_1 b8_2 b8_3 = false :=
    (preserveEarliest s0 s1 s2 s3 a8_0 a8_1 a8_2 a8_3 b8_0 b8_1 b8_2 b8_3 same8_0 same8_1 same8_2 same8_3).trans oldSafe8
  let b9_0 := normalGate0 (l0v0 || l0v1 || l0v2 || l0v3) (r0v0 || r0v1 || r0v2 || r0v3)
  have same9_0 : b9_0 = a9_0 := rfl
  let b9_1 := normalGate1 (l1v0 || l1v1 || l1v2 || l1v3) (r1v0 || r1v1 || r1v2 || r1v3) (removeRead s0 l1g0) (removeRead s0 r1g0) b9_0
  have same9_1 (q0 : (s0 && a9_0) = false) : b9_1 = a9_1 := by
    have e0 : b9_0 = a9_0 := same9_0
    simp only [b9_1, a9_1, normalGate1, e0, removedTerm s0 _ a9_0 q0]
  let b9_2 := normalGate2 (l2v0 || l2v1 || l2v2 || l2v3) (r2v0 || r2v1 || r2v2 || r2v3) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b9_0 b9_1
  have same9_2 (q0 : (s0 && a9_0) = false) (q1 : (s1 && a9_1) = false) : b9_2 = a9_2 := by
    have e0 : b9_0 = a9_0 := same9_0
    have e1 : b9_1 = a9_1 := same9_1 q0
    simp only [b9_2, a9_2, normalGate2, e0, e1, removedTerm s0 _ a9_0 q0, removedTerm s1 _ a9_1 q1]
  let b9_3 := normalGate3 (l3v0 || l3v1 || l3v2 || l3v3) (r3v0 || r3v1 || r3v2 || r3v3) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b9_0 b9_1 b9_2
  have same9_3 (q0 : (s0 && a9_0) = false) (q1 : (s1 && a9_1) = false) (q2 : (s2 && a9_2) = false) : b9_3 = a9_3 := by
    have e0 : b9_0 = a9_0 := same9_0
    have e1 : b9_1 = a9_1 := same9_1 q0
    have e2 : b9_2 = a9_2 := same9_2 q0 q1
    simp only [b9_3, a9_3, normalGate3, e0, e1, e2, removedTerm s0 _ a9_0 q0, removedTerm s1 _ a9_1 q1, removedTerm s2 _ a9_2 q2]
  have oldSafe9 : output4 s0 s1 s2 s3 a9_0 a9_1 a9_2 a9_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a9_0 a9_1 a9_2 a9_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o2zero, o3zero, Bool.false_or] using original9)
  have normalized9 : output4 s0 s1 s2 s3 b9_0 b9_1 b9_2 b9_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a9_0 a9_1 a9_2 a9_3 b9_0 b9_1 b9_2 b9_3 same9_0 same9_1 same9_2 same9_3).trans oldSafe9
  let b10_0 := normalGate0 (l0v0 || l0v1 || l0v2 || l0v4) (r0v0 || r0v1 || r0v2 || r0v4)
  have same10_0 : b10_0 = a10_0 := rfl
  let b10_1 := normalGate1 (l1v0 || l1v1 || l1v2 || l1v4) (r1v0 || r1v1 || r1v2 || r1v4) (removeRead s0 l1g0) (removeRead s0 r1g0) b10_0
  have same10_1 (q0 : (s0 && a10_0) = false) : b10_1 = a10_1 := by
    have e0 : b10_0 = a10_0 := same10_0
    simp only [b10_1, a10_1, normalGate1, e0, removedTerm s0 _ a10_0 q0]
  let b10_2 := normalGate2 (l2v0 || l2v1 || l2v2 || l2v4) (r2v0 || r2v1 || r2v2 || r2v4) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b10_0 b10_1
  have same10_2 (q0 : (s0 && a10_0) = false) (q1 : (s1 && a10_1) = false) : b10_2 = a10_2 := by
    have e0 : b10_0 = a10_0 := same10_0
    have e1 : b10_1 = a10_1 := same10_1 q0
    simp only [b10_2, a10_2, normalGate2, e0, e1, removedTerm s0 _ a10_0 q0, removedTerm s1 _ a10_1 q1]
  let b10_3 := normalGate3 (l3v0 || l3v1 || l3v2 || l3v4) (r3v0 || r3v1 || r3v2 || r3v4) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b10_0 b10_1 b10_2
  have same10_3 (q0 : (s0 && a10_0) = false) (q1 : (s1 && a10_1) = false) (q2 : (s2 && a10_2) = false) : b10_3 = a10_3 := by
    have e0 : b10_0 = a10_0 := same10_0
    have e1 : b10_1 = a10_1 := same10_1 q0
    have e2 : b10_2 = a10_2 := same10_2 q0 q1
    simp only [b10_3, a10_3, normalGate3, e0, e1, e2, removedTerm s0 _ a10_0 q0, removedTerm s1 _ a10_1 q1, removedTerm s2 _ a10_2 q2]
  have oldSafe10 : output4 s0 s1 s2 s3 a10_0 a10_1 a10_2 a10_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a10_0 a10_1 a10_2 a10_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o2zero, o4zero, Bool.false_or] using original10)
  have normalized10 : output4 s0 s1 s2 s3 b10_0 b10_1 b10_2 b10_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a10_0 a10_1 a10_2 a10_3 b10_0 b10_1 b10_2 b10_3 same10_0 same10_1 same10_2 same10_3).trans oldSafe10
  let b11_0 := normalGate0 (l0v1 || l0v2 || l0v3 || l0v4) (r0v1 || r0v2 || r0v3 || r0v4)
  have same11_0 : b11_0 = a11_0 := rfl
  let b11_1 := normalGate1 (l1v1 || l1v2 || l1v3 || l1v4) (r1v1 || r1v2 || r1v3 || r1v4) (removeRead s0 l1g0) (removeRead s0 r1g0) b11_0
  have same11_1 (q0 : (s0 && a11_0) = false) : b11_1 = a11_1 := by
    have e0 : b11_0 = a11_0 := same11_0
    simp only [b11_1, a11_1, normalGate1, e0, removedTerm s0 _ a11_0 q0]
  let b11_2 := normalGate2 (l2v1 || l2v2 || l2v3 || l2v4) (r2v1 || r2v2 || r2v3 || r2v4) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b11_0 b11_1
  have same11_2 (q0 : (s0 && a11_0) = false) (q1 : (s1 && a11_1) = false) : b11_2 = a11_2 := by
    have e0 : b11_0 = a11_0 := same11_0
    have e1 : b11_1 = a11_1 := same11_1 q0
    simp only [b11_2, a11_2, normalGate2, e0, e1, removedTerm s0 _ a11_0 q0, removedTerm s1 _ a11_1 q1]
  let b11_3 := normalGate3 (l3v1 || l3v2 || l3v3 || l3v4) (r3v1 || r3v2 || r3v3 || r3v4) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b11_0 b11_1 b11_2
  have same11_3 (q0 : (s0 && a11_0) = false) (q1 : (s1 && a11_1) = false) (q2 : (s2 && a11_2) = false) : b11_3 = a11_3 := by
    have e0 : b11_0 = a11_0 := same11_0
    have e1 : b11_1 = a11_1 := same11_1 q0
    have e2 : b11_2 = a11_2 := same11_2 q0 q1
    simp only [b11_3, a11_3, normalGate3, e0, e1, e2, removedTerm s0 _ a11_0 q0, removedTerm s1 _ a11_1 q1, removedTerm s2 _ a11_2 q2]
  have oldSafe11 : output4 s0 s1 s2 s3 a11_0 a11_1 a11_2 a11_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a11_0 a11_1 a11_2 a11_3 lift0 lift1 lift2 lift3
      (by simpa only [o1zero, o2zero, o3zero, o4zero, Bool.false_or] using original11)
  have normalized11 : output4 s0 s1 s2 s3 b11_0 b11_1 b11_2 b11_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a11_0 a11_1 a11_2 a11_3 b11_0 b11_1 b11_2 b11_3 same11_0 same11_1 same11_2 same11_3).trans oldSafe11
  let b12_0 := normalGate0 (l0v0 || l0v1 || l0v3 || l0v5) (r0v0 || r0v1 || r0v3 || r0v5)
  have same12_0 : b12_0 = a12_0 := rfl
  let b12_1 := normalGate1 (l1v0 || l1v1 || l1v3 || l1v5) (r1v0 || r1v1 || r1v3 || r1v5) (removeRead s0 l1g0) (removeRead s0 r1g0) b12_0
  have same12_1 (q0 : (s0 && a12_0) = false) : b12_1 = a12_1 := by
    have e0 : b12_0 = a12_0 := same12_0
    simp only [b12_1, a12_1, normalGate1, e0, removedTerm s0 _ a12_0 q0]
  let b12_2 := normalGate2 (l2v0 || l2v1 || l2v3 || l2v5) (r2v0 || r2v1 || r2v3 || r2v5) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b12_0 b12_1
  have same12_2 (q0 : (s0 && a12_0) = false) (q1 : (s1 && a12_1) = false) : b12_2 = a12_2 := by
    have e0 : b12_0 = a12_0 := same12_0
    have e1 : b12_1 = a12_1 := same12_1 q0
    simp only [b12_2, a12_2, normalGate2, e0, e1, removedTerm s0 _ a12_0 q0, removedTerm s1 _ a12_1 q1]
  let b12_3 := normalGate3 (l3v0 || l3v1 || l3v3 || l3v5) (r3v0 || r3v1 || r3v3 || r3v5) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b12_0 b12_1 b12_2
  have same12_3 (q0 : (s0 && a12_0) = false) (q1 : (s1 && a12_1) = false) (q2 : (s2 && a12_2) = false) : b12_3 = a12_3 := by
    have e0 : b12_0 = a12_0 := same12_0
    have e1 : b12_1 = a12_1 := same12_1 q0
    have e2 : b12_2 = a12_2 := same12_2 q0 q1
    simp only [b12_3, a12_3, normalGate3, e0, e1, e2, removedTerm s0 _ a12_0 q0, removedTerm s1 _ a12_1 q1, removedTerm s2 _ a12_2 q2]
  have oldSafe12 : output4 s0 s1 s2 s3 a12_0 a12_1 a12_2 a12_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a12_0 a12_1 a12_2 a12_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o3zero, o5zero, Bool.false_or] using original12)
  have normalized12 : output4 s0 s1 s2 s3 b12_0 b12_1 b12_2 b12_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a12_0 a12_1 a12_2 a12_3 b12_0 b12_1 b12_2 b12_3 same12_0 same12_1 same12_2 same12_3).trans oldSafe12
  let b13_0 := normalGate0 (l0v0 || l0v1 || l0v4 || l0v5) (r0v0 || r0v1 || r0v4 || r0v5)
  have same13_0 : b13_0 = a13_0 := rfl
  let b13_1 := normalGate1 (l1v0 || l1v1 || l1v4 || l1v5) (r1v0 || r1v1 || r1v4 || r1v5) (removeRead s0 l1g0) (removeRead s0 r1g0) b13_0
  have same13_1 (q0 : (s0 && a13_0) = false) : b13_1 = a13_1 := by
    have e0 : b13_0 = a13_0 := same13_0
    simp only [b13_1, a13_1, normalGate1, e0, removedTerm s0 _ a13_0 q0]
  let b13_2 := normalGate2 (l2v0 || l2v1 || l2v4 || l2v5) (r2v0 || r2v1 || r2v4 || r2v5) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b13_0 b13_1
  have same13_2 (q0 : (s0 && a13_0) = false) (q1 : (s1 && a13_1) = false) : b13_2 = a13_2 := by
    have e0 : b13_0 = a13_0 := same13_0
    have e1 : b13_1 = a13_1 := same13_1 q0
    simp only [b13_2, a13_2, normalGate2, e0, e1, removedTerm s0 _ a13_0 q0, removedTerm s1 _ a13_1 q1]
  let b13_3 := normalGate3 (l3v0 || l3v1 || l3v4 || l3v5) (r3v0 || r3v1 || r3v4 || r3v5) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b13_0 b13_1 b13_2
  have same13_3 (q0 : (s0 && a13_0) = false) (q1 : (s1 && a13_1) = false) (q2 : (s2 && a13_2) = false) : b13_3 = a13_3 := by
    have e0 : b13_0 = a13_0 := same13_0
    have e1 : b13_1 = a13_1 := same13_1 q0
    have e2 : b13_2 = a13_2 := same13_2 q0 q1
    simp only [b13_3, a13_3, normalGate3, e0, e1, e2, removedTerm s0 _ a13_0 q0, removedTerm s1 _ a13_1 q1, removedTerm s2 _ a13_2 q2]
  have oldSafe13 : output4 s0 s1 s2 s3 a13_0 a13_1 a13_2 a13_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a13_0 a13_1 a13_2 a13_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o4zero, o5zero, Bool.false_or] using original13)
  have normalized13 : output4 s0 s1 s2 s3 b13_0 b13_1 b13_2 b13_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a13_0 a13_1 a13_2 a13_3 b13_0 b13_1 b13_2 b13_3 same13_0 same13_1 same13_2 same13_3).trans oldSafe13
  let b14_0 := normalGate0 (l0v0 || l0v3 || l0v4 || l0v5) (r0v0 || r0v3 || r0v4 || r0v5)
  have same14_0 : b14_0 = a14_0 := rfl
  let b14_1 := normalGate1 (l1v0 || l1v3 || l1v4 || l1v5) (r1v0 || r1v3 || r1v4 || r1v5) (removeRead s0 l1g0) (removeRead s0 r1g0) b14_0
  have same14_1 (q0 : (s0 && a14_0) = false) : b14_1 = a14_1 := by
    have e0 : b14_0 = a14_0 := same14_0
    simp only [b14_1, a14_1, normalGate1, e0, removedTerm s0 _ a14_0 q0]
  let b14_2 := normalGate2 (l2v0 || l2v3 || l2v4 || l2v5) (r2v0 || r2v3 || r2v4 || r2v5) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b14_0 b14_1
  have same14_2 (q0 : (s0 && a14_0) = false) (q1 : (s1 && a14_1) = false) : b14_2 = a14_2 := by
    have e0 : b14_0 = a14_0 := same14_0
    have e1 : b14_1 = a14_1 := same14_1 q0
    simp only [b14_2, a14_2, normalGate2, e0, e1, removedTerm s0 _ a14_0 q0, removedTerm s1 _ a14_1 q1]
  let b14_3 := normalGate3 (l3v0 || l3v3 || l3v4 || l3v5) (r3v0 || r3v3 || r3v4 || r3v5) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b14_0 b14_1 b14_2
  have same14_3 (q0 : (s0 && a14_0) = false) (q1 : (s1 && a14_1) = false) (q2 : (s2 && a14_2) = false) : b14_3 = a14_3 := by
    have e0 : b14_0 = a14_0 := same14_0
    have e1 : b14_1 = a14_1 := same14_1 q0
    have e2 : b14_2 = a14_2 := same14_2 q0 q1
    simp only [b14_3, a14_3, normalGate3, e0, e1, e2, removedTerm s0 _ a14_0 q0, removedTerm s1 _ a14_1 q1, removedTerm s2 _ a14_2 q2]
  have oldSafe14 : output4 s0 s1 s2 s3 a14_0 a14_1 a14_2 a14_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a14_0 a14_1 a14_2 a14_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o3zero, o4zero, o5zero, Bool.false_or] using original14)
  have normalized14 : output4 s0 s1 s2 s3 b14_0 b14_1 b14_2 b14_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a14_0 a14_1 a14_2 a14_3 b14_0 b14_1 b14_2 b14_3 same14_0 same14_1 same14_2 same14_3).trans oldSafe14
  let b15_0 := normalGate0 (l0v0 || l0v1 || l0v3 || l0v6) (r0v0 || r0v1 || r0v3 || r0v6)
  have same15_0 : b15_0 = a15_0 := rfl
  let b15_1 := normalGate1 (l1v0 || l1v1 || l1v3 || l1v6) (r1v0 || r1v1 || r1v3 || r1v6) (removeRead s0 l1g0) (removeRead s0 r1g0) b15_0
  have same15_1 (q0 : (s0 && a15_0) = false) : b15_1 = a15_1 := by
    have e0 : b15_0 = a15_0 := same15_0
    simp only [b15_1, a15_1, normalGate1, e0, removedTerm s0 _ a15_0 q0]
  let b15_2 := normalGate2 (l2v0 || l2v1 || l2v3 || l2v6) (r2v0 || r2v1 || r2v3 || r2v6) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b15_0 b15_1
  have same15_2 (q0 : (s0 && a15_0) = false) (q1 : (s1 && a15_1) = false) : b15_2 = a15_2 := by
    have e0 : b15_0 = a15_0 := same15_0
    have e1 : b15_1 = a15_1 := same15_1 q0
    simp only [b15_2, a15_2, normalGate2, e0, e1, removedTerm s0 _ a15_0 q0, removedTerm s1 _ a15_1 q1]
  let b15_3 := normalGate3 (l3v0 || l3v1 || l3v3 || l3v6) (r3v0 || r3v1 || r3v3 || r3v6) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b15_0 b15_1 b15_2
  have same15_3 (q0 : (s0 && a15_0) = false) (q1 : (s1 && a15_1) = false) (q2 : (s2 && a15_2) = false) : b15_3 = a15_3 := by
    have e0 : b15_0 = a15_0 := same15_0
    have e1 : b15_1 = a15_1 := same15_1 q0
    have e2 : b15_2 = a15_2 := same15_2 q0 q1
    simp only [b15_3, a15_3, normalGate3, e0, e1, e2, removedTerm s0 _ a15_0 q0, removedTerm s1 _ a15_1 q1, removedTerm s2 _ a15_2 q2]
  have oldSafe15 : output4 s0 s1 s2 s3 a15_0 a15_1 a15_2 a15_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a15_0 a15_1 a15_2 a15_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o3zero, o6zero, Bool.false_or] using original15)
  have normalized15 : output4 s0 s1 s2 s3 b15_0 b15_1 b15_2 b15_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a15_0 a15_1 a15_2 a15_3 b15_0 b15_1 b15_2 b15_3 same15_0 same15_1 same15_2 same15_3).trans oldSafe15
  let b16_0 := normalGate0 (l0v0 || l0v1 || l0v4 || l0v6) (r0v0 || r0v1 || r0v4 || r0v6)
  have same16_0 : b16_0 = a16_0 := rfl
  let b16_1 := normalGate1 (l1v0 || l1v1 || l1v4 || l1v6) (r1v0 || r1v1 || r1v4 || r1v6) (removeRead s0 l1g0) (removeRead s0 r1g0) b16_0
  have same16_1 (q0 : (s0 && a16_0) = false) : b16_1 = a16_1 := by
    have e0 : b16_0 = a16_0 := same16_0
    simp only [b16_1, a16_1, normalGate1, e0, removedTerm s0 _ a16_0 q0]
  let b16_2 := normalGate2 (l2v0 || l2v1 || l2v4 || l2v6) (r2v0 || r2v1 || r2v4 || r2v6) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b16_0 b16_1
  have same16_2 (q0 : (s0 && a16_0) = false) (q1 : (s1 && a16_1) = false) : b16_2 = a16_2 := by
    have e0 : b16_0 = a16_0 := same16_0
    have e1 : b16_1 = a16_1 := same16_1 q0
    simp only [b16_2, a16_2, normalGate2, e0, e1, removedTerm s0 _ a16_0 q0, removedTerm s1 _ a16_1 q1]
  let b16_3 := normalGate3 (l3v0 || l3v1 || l3v4 || l3v6) (r3v0 || r3v1 || r3v4 || r3v6) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b16_0 b16_1 b16_2
  have same16_3 (q0 : (s0 && a16_0) = false) (q1 : (s1 && a16_1) = false) (q2 : (s2 && a16_2) = false) : b16_3 = a16_3 := by
    have e0 : b16_0 = a16_0 := same16_0
    have e1 : b16_1 = a16_1 := same16_1 q0
    have e2 : b16_2 = a16_2 := same16_2 q0 q1
    simp only [b16_3, a16_3, normalGate3, e0, e1, e2, removedTerm s0 _ a16_0 q0, removedTerm s1 _ a16_1 q1, removedTerm s2 _ a16_2 q2]
  have oldSafe16 : output4 s0 s1 s2 s3 a16_0 a16_1 a16_2 a16_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a16_0 a16_1 a16_2 a16_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o4zero, o6zero, Bool.false_or] using original16)
  have normalized16 : output4 s0 s1 s2 s3 b16_0 b16_1 b16_2 b16_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a16_0 a16_1 a16_2 a16_3 b16_0 b16_1 b16_2 b16_3 same16_0 same16_1 same16_2 same16_3).trans oldSafe16
  let b17_0 := normalGate0 (l0v0 || l0v1 || l0v5 || l0v6) (r0v0 || r0v1 || r0v5 || r0v6)
  have same17_0 : b17_0 = a17_0 := rfl
  let b17_1 := normalGate1 (l1v0 || l1v1 || l1v5 || l1v6) (r1v0 || r1v1 || r1v5 || r1v6) (removeRead s0 l1g0) (removeRead s0 r1g0) b17_0
  have same17_1 (q0 : (s0 && a17_0) = false) : b17_1 = a17_1 := by
    have e0 : b17_0 = a17_0 := same17_0
    simp only [b17_1, a17_1, normalGate1, e0, removedTerm s0 _ a17_0 q0]
  let b17_2 := normalGate2 (l2v0 || l2v1 || l2v5 || l2v6) (r2v0 || r2v1 || r2v5 || r2v6) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b17_0 b17_1
  have same17_2 (q0 : (s0 && a17_0) = false) (q1 : (s1 && a17_1) = false) : b17_2 = a17_2 := by
    have e0 : b17_0 = a17_0 := same17_0
    have e1 : b17_1 = a17_1 := same17_1 q0
    simp only [b17_2, a17_2, normalGate2, e0, e1, removedTerm s0 _ a17_0 q0, removedTerm s1 _ a17_1 q1]
  let b17_3 := normalGate3 (l3v0 || l3v1 || l3v5 || l3v6) (r3v0 || r3v1 || r3v5 || r3v6) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b17_0 b17_1 b17_2
  have same17_3 (q0 : (s0 && a17_0) = false) (q1 : (s1 && a17_1) = false) (q2 : (s2 && a17_2) = false) : b17_3 = a17_3 := by
    have e0 : b17_0 = a17_0 := same17_0
    have e1 : b17_1 = a17_1 := same17_1 q0
    have e2 : b17_2 = a17_2 := same17_2 q0 q1
    simp only [b17_3, a17_3, normalGate3, e0, e1, e2, removedTerm s0 _ a17_0 q0, removedTerm s1 _ a17_1 q1, removedTerm s2 _ a17_2 q2]
  have oldSafe17 : output4 s0 s1 s2 s3 a17_0 a17_1 a17_2 a17_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a17_0 a17_1 a17_2 a17_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o1zero, o5zero, o6zero, Bool.false_or] using original17)
  have normalized17 : output4 s0 s1 s2 s3 b17_0 b17_1 b17_2 b17_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a17_0 a17_1 a17_2 a17_3 b17_0 b17_1 b17_2 b17_3 same17_0 same17_1 same17_2 same17_3).trans oldSafe17
  let b18_0 := normalGate0 (l0v1 || l0v2 || l0v7) (r0v1 || r0v2 || r0v7)
  have same18_0 : b18_0 = a18_0 := rfl
  let b18_1 := normalGate1 (l1v1 || l1v2 || l1v7) (r1v1 || r1v2 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b18_0
  have same18_1 (q0 : (s0 && a18_0) = false) : b18_1 = a18_1 := by
    have e0 : b18_0 = a18_0 := same18_0
    simp only [b18_1, a18_1, normalGate1, e0, removedTerm s0 _ a18_0 q0]
  let b18_2 := normalGate2 (l2v1 || l2v2 || l2v7) (r2v1 || r2v2 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b18_0 b18_1
  have same18_2 (q0 : (s0 && a18_0) = false) (q1 : (s1 && a18_1) = false) : b18_2 = a18_2 := by
    have e0 : b18_0 = a18_0 := same18_0
    have e1 : b18_1 = a18_1 := same18_1 q0
    simp only [b18_2, a18_2, normalGate2, e0, e1, removedTerm s0 _ a18_0 q0, removedTerm s1 _ a18_1 q1]
  let b18_3 := normalGate3 (l3v1 || l3v2 || l3v7) (r3v1 || r3v2 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b18_0 b18_1 b18_2
  have same18_3 (q0 : (s0 && a18_0) = false) (q1 : (s1 && a18_1) = false) (q2 : (s2 && a18_2) = false) : b18_3 = a18_3 := by
    have e0 : b18_0 = a18_0 := same18_0
    have e1 : b18_1 = a18_1 := same18_1 q0
    have e2 : b18_2 = a18_2 := same18_2 q0 q1
    simp only [b18_3, a18_3, normalGate3, e0, e1, e2, removedTerm s0 _ a18_0 q0, removedTerm s1 _ a18_1 q1, removedTerm s2 _ a18_2 q2]
  have oldSafe18 : output4 s0 s1 s2 s3 a18_0 a18_1 a18_2 a18_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a18_0 a18_1 a18_2 a18_3 lift0 lift1 lift2 lift3
      (by simpa only [o1zero, o2zero, o7zero, Bool.false_or] using original18)
  have normalized18 : output4 s0 s1 s2 s3 b18_0 b18_1 b18_2 b18_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a18_0 a18_1 a18_2 a18_3 b18_0 b18_1 b18_2 b18_3 same18_0 same18_1 same18_2 same18_3).trans oldSafe18
  let b19_0 := normalGate0 (l0v2 || l0v3 || l0v7) (r0v2 || r0v3 || r0v7)
  have same19_0 : b19_0 = a19_0 := rfl
  let b19_1 := normalGate1 (l1v2 || l1v3 || l1v7) (r1v2 || r1v3 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b19_0
  have same19_1 (q0 : (s0 && a19_0) = false) : b19_1 = a19_1 := by
    have e0 : b19_0 = a19_0 := same19_0
    simp only [b19_1, a19_1, normalGate1, e0, removedTerm s0 _ a19_0 q0]
  let b19_2 := normalGate2 (l2v2 || l2v3 || l2v7) (r2v2 || r2v3 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b19_0 b19_1
  have same19_2 (q0 : (s0 && a19_0) = false) (q1 : (s1 && a19_1) = false) : b19_2 = a19_2 := by
    have e0 : b19_0 = a19_0 := same19_0
    have e1 : b19_1 = a19_1 := same19_1 q0
    simp only [b19_2, a19_2, normalGate2, e0, e1, removedTerm s0 _ a19_0 q0, removedTerm s1 _ a19_1 q1]
  let b19_3 := normalGate3 (l3v2 || l3v3 || l3v7) (r3v2 || r3v3 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b19_0 b19_1 b19_2
  have same19_3 (q0 : (s0 && a19_0) = false) (q1 : (s1 && a19_1) = false) (q2 : (s2 && a19_2) = false) : b19_3 = a19_3 := by
    have e0 : b19_0 = a19_0 := same19_0
    have e1 : b19_1 = a19_1 := same19_1 q0
    have e2 : b19_2 = a19_2 := same19_2 q0 q1
    simp only [b19_3, a19_3, normalGate3, e0, e1, e2, removedTerm s0 _ a19_0 q0, removedTerm s1 _ a19_1 q1, removedTerm s2 _ a19_2 q2]
  have oldSafe19 : output4 s0 s1 s2 s3 a19_0 a19_1 a19_2 a19_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a19_0 a19_1 a19_2 a19_3 lift0 lift1 lift2 lift3
      (by simpa only [o2zero, o3zero, o7zero, Bool.false_or] using original19)
  have normalized19 : output4 s0 s1 s2 s3 b19_0 b19_1 b19_2 b19_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a19_0 a19_1 a19_2 a19_3 b19_0 b19_1 b19_2 b19_3 same19_0 same19_1 same19_2 same19_3).trans oldSafe19
  let b20_0 := normalGate0 (l0v2 || l0v4 || l0v7) (r0v2 || r0v4 || r0v7)
  have same20_0 : b20_0 = a20_0 := rfl
  let b20_1 := normalGate1 (l1v2 || l1v4 || l1v7) (r1v2 || r1v4 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b20_0
  have same20_1 (q0 : (s0 && a20_0) = false) : b20_1 = a20_1 := by
    have e0 : b20_0 = a20_0 := same20_0
    simp only [b20_1, a20_1, normalGate1, e0, removedTerm s0 _ a20_0 q0]
  let b20_2 := normalGate2 (l2v2 || l2v4 || l2v7) (r2v2 || r2v4 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b20_0 b20_1
  have same20_2 (q0 : (s0 && a20_0) = false) (q1 : (s1 && a20_1) = false) : b20_2 = a20_2 := by
    have e0 : b20_0 = a20_0 := same20_0
    have e1 : b20_1 = a20_1 := same20_1 q0
    simp only [b20_2, a20_2, normalGate2, e0, e1, removedTerm s0 _ a20_0 q0, removedTerm s1 _ a20_1 q1]
  let b20_3 := normalGate3 (l3v2 || l3v4 || l3v7) (r3v2 || r3v4 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b20_0 b20_1 b20_2
  have same20_3 (q0 : (s0 && a20_0) = false) (q1 : (s1 && a20_1) = false) (q2 : (s2 && a20_2) = false) : b20_3 = a20_3 := by
    have e0 : b20_0 = a20_0 := same20_0
    have e1 : b20_1 = a20_1 := same20_1 q0
    have e2 : b20_2 = a20_2 := same20_2 q0 q1
    simp only [b20_3, a20_3, normalGate3, e0, e1, e2, removedTerm s0 _ a20_0 q0, removedTerm s1 _ a20_1 q1, removedTerm s2 _ a20_2 q2]
  have oldSafe20 : output4 s0 s1 s2 s3 a20_0 a20_1 a20_2 a20_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a20_0 a20_1 a20_2 a20_3 lift0 lift1 lift2 lift3
      (by simpa only [o2zero, o4zero, o7zero, Bool.false_or] using original20)
  have normalized20 : output4 s0 s1 s2 s3 b20_0 b20_1 b20_2 b20_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a20_0 a20_1 a20_2 a20_3 b20_0 b20_1 b20_2 b20_3 same20_0 same20_1 same20_2 same20_3).trans oldSafe20
  let b21_0 := normalGate0 (l0v2 || l0v5 || l0v7) (r0v2 || r0v5 || r0v7)
  have same21_0 : b21_0 = a21_0 := rfl
  let b21_1 := normalGate1 (l1v2 || l1v5 || l1v7) (r1v2 || r1v5 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b21_0
  have same21_1 (q0 : (s0 && a21_0) = false) : b21_1 = a21_1 := by
    have e0 : b21_0 = a21_0 := same21_0
    simp only [b21_1, a21_1, normalGate1, e0, removedTerm s0 _ a21_0 q0]
  let b21_2 := normalGate2 (l2v2 || l2v5 || l2v7) (r2v2 || r2v5 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b21_0 b21_1
  have same21_2 (q0 : (s0 && a21_0) = false) (q1 : (s1 && a21_1) = false) : b21_2 = a21_2 := by
    have e0 : b21_0 = a21_0 := same21_0
    have e1 : b21_1 = a21_1 := same21_1 q0
    simp only [b21_2, a21_2, normalGate2, e0, e1, removedTerm s0 _ a21_0 q0, removedTerm s1 _ a21_1 q1]
  let b21_3 := normalGate3 (l3v2 || l3v5 || l3v7) (r3v2 || r3v5 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b21_0 b21_1 b21_2
  have same21_3 (q0 : (s0 && a21_0) = false) (q1 : (s1 && a21_1) = false) (q2 : (s2 && a21_2) = false) : b21_3 = a21_3 := by
    have e0 : b21_0 = a21_0 := same21_0
    have e1 : b21_1 = a21_1 := same21_1 q0
    have e2 : b21_2 = a21_2 := same21_2 q0 q1
    simp only [b21_3, a21_3, normalGate3, e0, e1, e2, removedTerm s0 _ a21_0 q0, removedTerm s1 _ a21_1 q1, removedTerm s2 _ a21_2 q2]
  have oldSafe21 : output4 s0 s1 s2 s3 a21_0 a21_1 a21_2 a21_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a21_0 a21_1 a21_2 a21_3 lift0 lift1 lift2 lift3
      (by simpa only [o2zero, o5zero, o7zero, Bool.false_or] using original21)
  have normalized21 : output4 s0 s1 s2 s3 b21_0 b21_1 b21_2 b21_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a21_0 a21_1 a21_2 a21_3 b21_0 b21_1 b21_2 b21_3 same21_0 same21_1 same21_2 same21_3).trans oldSafe21
  let b22_0 := normalGate0 (l0v0 || l0v3 || l0v5 || l0v7) (r0v0 || r0v3 || r0v5 || r0v7)
  have same22_0 : b22_0 = a22_0 := rfl
  let b22_1 := normalGate1 (l1v0 || l1v3 || l1v5 || l1v7) (r1v0 || r1v3 || r1v5 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b22_0
  have same22_1 (q0 : (s0 && a22_0) = false) : b22_1 = a22_1 := by
    have e0 : b22_0 = a22_0 := same22_0
    simp only [b22_1, a22_1, normalGate1, e0, removedTerm s0 _ a22_0 q0]
  let b22_2 := normalGate2 (l2v0 || l2v3 || l2v5 || l2v7) (r2v0 || r2v3 || r2v5 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b22_0 b22_1
  have same22_2 (q0 : (s0 && a22_0) = false) (q1 : (s1 && a22_1) = false) : b22_2 = a22_2 := by
    have e0 : b22_0 = a22_0 := same22_0
    have e1 : b22_1 = a22_1 := same22_1 q0
    simp only [b22_2, a22_2, normalGate2, e0, e1, removedTerm s0 _ a22_0 q0, removedTerm s1 _ a22_1 q1]
  let b22_3 := normalGate3 (l3v0 || l3v3 || l3v5 || l3v7) (r3v0 || r3v3 || r3v5 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b22_0 b22_1 b22_2
  have same22_3 (q0 : (s0 && a22_0) = false) (q1 : (s1 && a22_1) = false) (q2 : (s2 && a22_2) = false) : b22_3 = a22_3 := by
    have e0 : b22_0 = a22_0 := same22_0
    have e1 : b22_1 = a22_1 := same22_1 q0
    have e2 : b22_2 = a22_2 := same22_2 q0 q1
    simp only [b22_3, a22_3, normalGate3, e0, e1, e2, removedTerm s0 _ a22_0 q0, removedTerm s1 _ a22_1 q1, removedTerm s2 _ a22_2 q2]
  have oldSafe22 : output4 s0 s1 s2 s3 a22_0 a22_1 a22_2 a22_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a22_0 a22_1 a22_2 a22_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o3zero, o5zero, o7zero, Bool.false_or] using original22)
  have normalized22 : output4 s0 s1 s2 s3 b22_0 b22_1 b22_2 b22_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a22_0 a22_1 a22_2 a22_3 b22_0 b22_1 b22_2 b22_3 same22_0 same22_1 same22_2 same22_3).trans oldSafe22
  let b23_0 := normalGate0 (l0v0 || l0v6 || l0v7) (r0v0 || r0v6 || r0v7)
  have same23_0 : b23_0 = a23_0 := rfl
  let b23_1 := normalGate1 (l1v0 || l1v6 || l1v7) (r1v0 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b23_0
  have same23_1 (q0 : (s0 && a23_0) = false) : b23_1 = a23_1 := by
    have e0 : b23_0 = a23_0 := same23_0
    simp only [b23_1, a23_1, normalGate1, e0, removedTerm s0 _ a23_0 q0]
  let b23_2 := normalGate2 (l2v0 || l2v6 || l2v7) (r2v0 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b23_0 b23_1
  have same23_2 (q0 : (s0 && a23_0) = false) (q1 : (s1 && a23_1) = false) : b23_2 = a23_2 := by
    have e0 : b23_0 = a23_0 := same23_0
    have e1 : b23_1 = a23_1 := same23_1 q0
    simp only [b23_2, a23_2, normalGate2, e0, e1, removedTerm s0 _ a23_0 q0, removedTerm s1 _ a23_1 q1]
  let b23_3 := normalGate3 (l3v0 || l3v6 || l3v7) (r3v0 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b23_0 b23_1 b23_2
  have same23_3 (q0 : (s0 && a23_0) = false) (q1 : (s1 && a23_1) = false) (q2 : (s2 && a23_2) = false) : b23_3 = a23_3 := by
    have e0 : b23_0 = a23_0 := same23_0
    have e1 : b23_1 = a23_1 := same23_1 q0
    have e2 : b23_2 = a23_2 := same23_2 q0 q1
    simp only [b23_3, a23_3, normalGate3, e0, e1, e2, removedTerm s0 _ a23_0 q0, removedTerm s1 _ a23_1 q1, removedTerm s2 _ a23_2 q2]
  have oldSafe23 : output4 s0 s1 s2 s3 a23_0 a23_1 a23_2 a23_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a23_0 a23_1 a23_2 a23_3 lift0 lift1 lift2 lift3
      (by simpa only [o0zero, o6zero, o7zero, Bool.false_or] using original23)
  have normalized23 : output4 s0 s1 s2 s3 b23_0 b23_1 b23_2 b23_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a23_0 a23_1 a23_2 a23_3 b23_0 b23_1 b23_2 b23_3 same23_0 same23_1 same23_2 same23_3).trans oldSafe23
  let b24_0 := normalGate0 (l0v1 || l0v6 || l0v7) (r0v1 || r0v6 || r0v7)
  have same24_0 : b24_0 = a24_0 := rfl
  let b24_1 := normalGate1 (l1v1 || l1v6 || l1v7) (r1v1 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b24_0
  have same24_1 (q0 : (s0 && a24_0) = false) : b24_1 = a24_1 := by
    have e0 : b24_0 = a24_0 := same24_0
    simp only [b24_1, a24_1, normalGate1, e0, removedTerm s0 _ a24_0 q0]
  let b24_2 := normalGate2 (l2v1 || l2v6 || l2v7) (r2v1 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b24_0 b24_1
  have same24_2 (q0 : (s0 && a24_0) = false) (q1 : (s1 && a24_1) = false) : b24_2 = a24_2 := by
    have e0 : b24_0 = a24_0 := same24_0
    have e1 : b24_1 = a24_1 := same24_1 q0
    simp only [b24_2, a24_2, normalGate2, e0, e1, removedTerm s0 _ a24_0 q0, removedTerm s1 _ a24_1 q1]
  let b24_3 := normalGate3 (l3v1 || l3v6 || l3v7) (r3v1 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b24_0 b24_1 b24_2
  have same24_3 (q0 : (s0 && a24_0) = false) (q1 : (s1 && a24_1) = false) (q2 : (s2 && a24_2) = false) : b24_3 = a24_3 := by
    have e0 : b24_0 = a24_0 := same24_0
    have e1 : b24_1 = a24_1 := same24_1 q0
    have e2 : b24_2 = a24_2 := same24_2 q0 q1
    simp only [b24_3, a24_3, normalGate3, e0, e1, e2, removedTerm s0 _ a24_0 q0, removedTerm s1 _ a24_1 q1, removedTerm s2 _ a24_2 q2]
  have oldSafe24 : output4 s0 s1 s2 s3 a24_0 a24_1 a24_2 a24_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a24_0 a24_1 a24_2 a24_3 lift0 lift1 lift2 lift3
      (by simpa only [o1zero, o6zero, o7zero, Bool.false_or] using original24)
  have normalized24 : output4 s0 s1 s2 s3 b24_0 b24_1 b24_2 b24_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a24_0 a24_1 a24_2 a24_3 b24_0 b24_1 b24_2 b24_3 same24_0 same24_1 same24_2 same24_3).trans oldSafe24
  let b25_0 := normalGate0 (l0v2 || l0v6 || l0v7) (r0v2 || r0v6 || r0v7)
  have same25_0 : b25_0 = a25_0 := rfl
  let b25_1 := normalGate1 (l1v2 || l1v6 || l1v7) (r1v2 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b25_0
  have same25_1 (q0 : (s0 && a25_0) = false) : b25_1 = a25_1 := by
    have e0 : b25_0 = a25_0 := same25_0
    simp only [b25_1, a25_1, normalGate1, e0, removedTerm s0 _ a25_0 q0]
  let b25_2 := normalGate2 (l2v2 || l2v6 || l2v7) (r2v2 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b25_0 b25_1
  have same25_2 (q0 : (s0 && a25_0) = false) (q1 : (s1 && a25_1) = false) : b25_2 = a25_2 := by
    have e0 : b25_0 = a25_0 := same25_0
    have e1 : b25_1 = a25_1 := same25_1 q0
    simp only [b25_2, a25_2, normalGate2, e0, e1, removedTerm s0 _ a25_0 q0, removedTerm s1 _ a25_1 q1]
  let b25_3 := normalGate3 (l3v2 || l3v6 || l3v7) (r3v2 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b25_0 b25_1 b25_2
  have same25_3 (q0 : (s0 && a25_0) = false) (q1 : (s1 && a25_1) = false) (q2 : (s2 && a25_2) = false) : b25_3 = a25_3 := by
    have e0 : b25_0 = a25_0 := same25_0
    have e1 : b25_1 = a25_1 := same25_1 q0
    have e2 : b25_2 = a25_2 := same25_2 q0 q1
    simp only [b25_3, a25_3, normalGate3, e0, e1, e2, removedTerm s0 _ a25_0 q0, removedTerm s1 _ a25_1 q1, removedTerm s2 _ a25_2 q2]
  have oldSafe25 : output4 s0 s1 s2 s3 a25_0 a25_1 a25_2 a25_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a25_0 a25_1 a25_2 a25_3 lift0 lift1 lift2 lift3
      (by simpa only [o2zero, o6zero, o7zero, Bool.false_or] using original25)
  have normalized25 : output4 s0 s1 s2 s3 b25_0 b25_1 b25_2 b25_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a25_0 a25_1 a25_2 a25_3 b25_0 b25_1 b25_2 b25_3 same25_0 same25_1 same25_2 same25_3).trans oldSafe25
  let b26_0 := normalGate0 (l0v3 || l0v6 || l0v7) (r0v3 || r0v6 || r0v7)
  have same26_0 : b26_0 = a26_0 := rfl
  let b26_1 := normalGate1 (l1v3 || l1v6 || l1v7) (r1v3 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b26_0
  have same26_1 (q0 : (s0 && a26_0) = false) : b26_1 = a26_1 := by
    have e0 : b26_0 = a26_0 := same26_0
    simp only [b26_1, a26_1, normalGate1, e0, removedTerm s0 _ a26_0 q0]
  let b26_2 := normalGate2 (l2v3 || l2v6 || l2v7) (r2v3 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b26_0 b26_1
  have same26_2 (q0 : (s0 && a26_0) = false) (q1 : (s1 && a26_1) = false) : b26_2 = a26_2 := by
    have e0 : b26_0 = a26_0 := same26_0
    have e1 : b26_1 = a26_1 := same26_1 q0
    simp only [b26_2, a26_2, normalGate2, e0, e1, removedTerm s0 _ a26_0 q0, removedTerm s1 _ a26_1 q1]
  let b26_3 := normalGate3 (l3v3 || l3v6 || l3v7) (r3v3 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b26_0 b26_1 b26_2
  have same26_3 (q0 : (s0 && a26_0) = false) (q1 : (s1 && a26_1) = false) (q2 : (s2 && a26_2) = false) : b26_3 = a26_3 := by
    have e0 : b26_0 = a26_0 := same26_0
    have e1 : b26_1 = a26_1 := same26_1 q0
    have e2 : b26_2 = a26_2 := same26_2 q0 q1
    simp only [b26_3, a26_3, normalGate3, e0, e1, e2, removedTerm s0 _ a26_0 q0, removedTerm s1 _ a26_1 q1, removedTerm s2 _ a26_2 q2]
  have oldSafe26 : output4 s0 s1 s2 s3 a26_0 a26_1 a26_2 a26_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a26_0 a26_1 a26_2 a26_3 lift0 lift1 lift2 lift3
      (by simpa only [o3zero, o6zero, o7zero, Bool.false_or] using original26)
  have normalized26 : output4 s0 s1 s2 s3 b26_0 b26_1 b26_2 b26_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a26_0 a26_1 a26_2 a26_3 b26_0 b26_1 b26_2 b26_3 same26_0 same26_1 same26_2 same26_3).trans oldSafe26
  let b27_0 := normalGate0 (l0v4 || l0v6 || l0v7) (r0v4 || r0v6 || r0v7)
  have same27_0 : b27_0 = a27_0 := rfl
  let b27_1 := normalGate1 (l1v4 || l1v6 || l1v7) (r1v4 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b27_0
  have same27_1 (q0 : (s0 && a27_0) = false) : b27_1 = a27_1 := by
    have e0 : b27_0 = a27_0 := same27_0
    simp only [b27_1, a27_1, normalGate1, e0, removedTerm s0 _ a27_0 q0]
  let b27_2 := normalGate2 (l2v4 || l2v6 || l2v7) (r2v4 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b27_0 b27_1
  have same27_2 (q0 : (s0 && a27_0) = false) (q1 : (s1 && a27_1) = false) : b27_2 = a27_2 := by
    have e0 : b27_0 = a27_0 := same27_0
    have e1 : b27_1 = a27_1 := same27_1 q0
    simp only [b27_2, a27_2, normalGate2, e0, e1, removedTerm s0 _ a27_0 q0, removedTerm s1 _ a27_1 q1]
  let b27_3 := normalGate3 (l3v4 || l3v6 || l3v7) (r3v4 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b27_0 b27_1 b27_2
  have same27_3 (q0 : (s0 && a27_0) = false) (q1 : (s1 && a27_1) = false) (q2 : (s2 && a27_2) = false) : b27_3 = a27_3 := by
    have e0 : b27_0 = a27_0 := same27_0
    have e1 : b27_1 = a27_1 := same27_1 q0
    have e2 : b27_2 = a27_2 := same27_2 q0 q1
    simp only [b27_3, a27_3, normalGate3, e0, e1, e2, removedTerm s0 _ a27_0 q0, removedTerm s1 _ a27_1 q1, removedTerm s2 _ a27_2 q2]
  have oldSafe27 : output4 s0 s1 s2 s3 a27_0 a27_1 a27_2 a27_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a27_0 a27_1 a27_2 a27_3 lift0 lift1 lift2 lift3
      (by simpa only [o4zero, o6zero, o7zero, Bool.false_or] using original27)
  have normalized27 : output4 s0 s1 s2 s3 b27_0 b27_1 b27_2 b27_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a27_0 a27_1 a27_2 a27_3 b27_0 b27_1 b27_2 b27_3 same27_0 same27_1 same27_2 same27_3).trans oldSafe27
  let b28_0 := normalGate0 (l0v5 || l0v6 || l0v7) (r0v5 || r0v6 || r0v7)
  have same28_0 : b28_0 = a28_0 := rfl
  let b28_1 := normalGate1 (l1v5 || l1v6 || l1v7) (r1v5 || r1v6 || r1v7) (removeRead s0 l1g0) (removeRead s0 r1g0) b28_0
  have same28_1 (q0 : (s0 && a28_0) = false) : b28_1 = a28_1 := by
    have e0 : b28_0 = a28_0 := same28_0
    simp only [b28_1, a28_1, normalGate1, e0, removedTerm s0 _ a28_0 q0]
  let b28_2 := normalGate2 (l2v5 || l2v6 || l2v7) (r2v5 || r2v6 || r2v7) (removeRead s0 l2g0) (removeRead s1 l2g1) (removeRead s0 r2g0) (removeRead s1 r2g1) b28_0 b28_1
  have same28_2 (q0 : (s0 && a28_0) = false) (q1 : (s1 && a28_1) = false) : b28_2 = a28_2 := by
    have e0 : b28_0 = a28_0 := same28_0
    have e1 : b28_1 = a28_1 := same28_1 q0
    simp only [b28_2, a28_2, normalGate2, e0, e1, removedTerm s0 _ a28_0 q0, removedTerm s1 _ a28_1 q1]
  let b28_3 := normalGate3 (l3v5 || l3v6 || l3v7) (r3v5 || r3v6 || r3v7) (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) b28_0 b28_1 b28_2
  have same28_3 (q0 : (s0 && a28_0) = false) (q1 : (s1 && a28_1) = false) (q2 : (s2 && a28_2) = false) : b28_3 = a28_3 := by
    have e0 : b28_0 = a28_0 := same28_0
    have e1 : b28_1 = a28_1 := same28_1 q0
    have e2 : b28_2 = a28_2 := same28_2 q0 q1
    simp only [b28_3, a28_3, normalGate3, e0, e1, e2, removedTerm s0 _ a28_0 q0, removedTerm s1 _ a28_1 q1, removedTerm s2 _ a28_2 q2]
  have oldSafe28 : output4 s0 s1 s2 s3 a28_0 a28_1 a28_2 a28_3 = true :=
    outputMonotone z0 z1 z2 z3 s0 s1 s2 s3 a28_0 a28_1 a28_2 a28_3 lift0 lift1 lift2 lift3
      (by simpa only [o5zero, o6zero, o7zero, Bool.false_or] using original28)
  have normalized28 : output4 s0 s1 s2 s3 b28_0 b28_1 b28_2 b28_3 = true :=
    (preserveEarliest s0 s1 s2 s3 a28_0 a28_1 a28_2 a28_3 b28_0 b28_1 b28_2 b28_3 same28_0 same28_1 same28_2 same28_3).trans oldSafe28
  have newSafe0 : (s0 || ([b0_0, b1_0, b2_0, b3_0, b4_0, b5_0, b6_0, b7_0, b8_0] : List Bool).any id) = true := by
    rw [negSame0_0, negSame1_0, negSame2_0, negSame3_0, negSame4_0, negSame5_0, negSame6_0, negSame7_0, negSame8_0]
    exact safeClause negs0
  have newSafe1 : (s1 || ([b0_1, b1_1, b2_1, b3_1, b4_1, b5_1, b6_1, b7_1, b8_1] : List Bool).any id) = true := by
    rw [negSame0_1, negSame1_1, negSame2_1, negSame3_1, negSame4_1, negSame5_1, negSame6_1, negSame7_1, negSame8_1]
    exact safeClause negs1
  have newSafe2 : (s2 || ([b0_2, b1_2, b2_2, b3_2, b4_2, b5_2, b6_2, b7_2, b8_2] : List Bool).any id) = true := by
    rw [negSame0_2, negSame1_2, negSame2_2, negSame3_2, negSame4_2, negSame5_2, negSame6_2, negSame7_2, negSame8_2]
    exact safeClause negs2
  have newSafe3 : (s3 || ([b0_3, b1_3, b2_3, b3_3, b4_3, b5_3, b6_3, b7_3, b8_3] : List Bool).any id) = true := by
    rw [negSame0_3, negSame1_3, negSame2_3, negSame3_3, negSame4_3, negSame5_3, negSame6_3, negSame7_3, negSame8_3]
    exact safeClause negs3
  exact H l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 (removeRead s0 l1g0) r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 (removeRead s0 r1g0) l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 (removeRead s0 l2g0) (removeRead s1 l2g1) r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 (removeRead s0 r2g0) (removeRead s1 r2g1) l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7 (removeRead s0 l3g0) (removeRead s1 l3g1) (removeRead s2 l3g2) r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7 (removeRead s0 r3g0) (removeRead s1 r3g1) (removeRead s2 r3g2) s0 s1 s2 s3
    (noRemovedRead s0 l1g0)
    (noRemovedRead s0 r1g0)
    (noRemovedRead s0 l2g0)
    (noRemovedRead s0 r2g0)
    (noRemovedRead s1 l2g1)
    (noRemovedRead s1 r2g1)
    (noRemovedRead s0 l3g0)
    (noRemovedRead s0 r3g0)
    (noRemovedRead s1 l3g1)
    (noRemovedRead s1 r3g1)
    (noRemovedRead s2 l3g2)
    (noRemovedRead s2 r3g2)
    normalized0
    normalized1
    normalized2
    normalized3
    normalized4
    normalized5
    normalized6
    normalized7
    normalized8
    normalized9
    normalized10
    normalized11
    normalized12
    normalized13
    normalized14
    normalized15
    normalized16
    normalized17
    normalized18
    normalized19
    normalized20
    normalized21
    normalized22
    normalized23
    normalized24
    normalized25
    normalized26
    normalized27
    normalized28
    newSafe0
    newSafe1
    newSafe2
    newSafe3

end PEqualNP.Outside.L_meta_139077_aux

namespace PEqualNP.Outside.L_meta_139077_aux.Semantic
inductive OrFrom : List Nat → Nat → Prop where
  | nil : OrFrom [] 0
  | skip {w : Nat} {ws : List Nat} {m : Nat} (h : OrFrom ws m) : OrFrom (w :: ws) m
  | take {w : Nat} {ws : List Nat} {m : Nat} (h : OrFrom ws m) : OrFrom (w :: ws) (w ||| m)

def GateFrom (ws : List Nat) (g : Nat) : Prop :=
  ∃ l r, OrFrom ws l ∧ OrFrom ws r ∧ g = l &&& r

def Impossible4 (columns : List Nat) (target : Nat) : Prop :=
  ∀ g0 g1 g2 g3 : Nat,
    GateFrom columns g0 →
    GateFrom (columns ++ [g0]) g1 →
    GateFrom (columns ++ [g0,g1]) g2 →
    GateFrom (columns ++ [g0,g1,g2]) g3 →
    OrFrom (columns ++ [g0,g1,g2,g3]) target →
    False

def chosen (s : Bool) (x : Nat) : Nat := if s then x else 0

def BelowBits (x y : Nat) : Prop := ∀ i : Nat, x.testBit i = true → y.testBit i = true

theorem belowRefl (x : Nat) : BelowBits x x := fun _ h => h

theorem belowZero (x : Nat) : BelowBits 0 x := by
  intro i h
  simp at h

theorem belowTrans {a b c : Nat} (h : BelowBits a b) (g : BelowBits b c) : BelowBits a c :=
  fun i p => g i (h i p)

theorem belowOrL (a b : Nat) : BelowBits a (a ||| b) := by
  intro i h
  simp [h]

theorem belowOrR (a b : Nat) : BelowBits b (a ||| b) := by
  intro i h
  simp [h]

theorem orBelow {x y z : Nat} (hx : BelowBits x z) (hy : BelowBits y z) : BelowBits (x ||| y) z := by
  intro i h
  have hs : (x.testBit i || y.testBit i) = true := by simpa only [Nat.testBit_or] using h
  rcases Bool.or_eq_true_iff.mp hs with hi | hi
  · exact hx i hi
  · exact hy i hi

theorem meetBelow {a b c d : Nat} (hl : BelowBits a c) (hr : BelowBits b d) :
    BelowBits (a &&& b) (c &&& d) := by
  intro i h
  have hs : (a.testBit i && b.testBit i) = true := by simpa only [Nat.testBit_and] using h
  have both := Bool.and_eq_true_iff.mp hs
  simp [hl i both.1, hr i both.2]

theorem belowMeetEq {a b : Nat} (h : BelowBits a b) : a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases e : a.testBit i with
  | false => simp [Nat.testBit_and, e]
  | true => simp [Nat.testBit_and, e, h i e]

theorem fitsBelow {x y forbidden : Nat} (xy : BelowBits x y) (hy : y &&& forbidden = 0) :
    x &&& forbidden = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hx : x.testBit i = true
  · have h := congrArg (fun z : Nat => z.testBit i) hy
    simpa [Nat.testBit_and, hx, xy i hx] using h
  · have hz : x.testBit i = false := Bool.eq_false_of_not_eq_true hx
    simp [Nat.testBit_and, hz]

def maxSide (forbidden : Nat) (ws : List Nat) : Nat :=
  ws.foldr (fun x seen => if x &&& forbidden == 0 then x ||| seen else seen) 0

theorem sideMax {ws : List Nat} {w forbidden : Nat} (hw : OrFrom ws w)
    (hf : w &&& forbidden = 0) : BelowBits w (maxSide forbidden ws) := by
  induction hw with
  | nil => exact belowZero _
  | @skip x xs m h ih =>
    have hp := ih hf
    change BelowBits m (if x &&& forbidden == 0 then x ||| maxSide forbidden xs else maxSide forbidden xs)
    split
    · exact belowTrans hp (belowOrR _ _)
    · exact hp
  | @take x xs m h ih =>
    have ht := Nat.or_eq_zero_iff.mp (by simpa only [Nat.and_or_distrib_right] using hf)
    change BelowBits (x ||| m) (if x &&& forbidden == 0 then x ||| maxSide forbidden xs else maxSide forbidden xs)
    rw [ht.1]
    change BelowBits (x ||| m) (x ||| maxSide forbidden xs)
    exact orBelow (belowOrL _ _) (belowTrans (ih ht.2) (belowOrR _ _))

theorem zeroOrFrom (xs : List Nat) : OrFrom xs 0 := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem zeroGateFrom (xs : List Nat) : GateFrom xs 0 :=
  ⟨0, 0, zeroOrFrom xs, zeroOrFrom xs, rfl⟩

def safety (negative x : Nat) : Nat := if x &&& negative == 0 then x else 0

theorem chosenBelowSafety {negative x : Nat} {s : Bool}
    (h : chosen s x &&& negative = 0) : BelowBits (chosen s x) (safety negative x) := by
  cases s with
  | false => exact belowZero _
  | true =>
    have h' : x &&& negative = 0 := h
    simpa [chosen,safety,h'] using belowRefl x

def minusBits (x y : Nat) : Nat := x &&& (x ^^^ y)

theorem minusPartition {l r negative : Nat} (h : (l &&& r) &&& negative = 0) :
    l &&& minusBits negative (l &&& negative) = 0 ∧ r &&& (l &&& negative) = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [minusBits,Nat.testBit_and,Nat.testBit_xor]
    cases l.testBit i <;> cases negative.testBit i <;> simp
  · rw [← Nat.and_assoc, Nat.and_comm r l, h]

theorem missingFits {target covered last largest : Nat} (h : covered ||| last = target)
    (hd : BelowBits last largest) : (minusBits target covered) &&& largest = minusBits target covered := by
  apply belowMeetEq
  intro i hm
  have ht := congrArg (fun z : Nat => z.testBit i) h
  simp only [minusBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or] at ht hm
  apply hd i
  generalize he : covered.testBit i = p at ht hm
  generalize hl : last.testBit i = l at ht ⊢
  generalize target.testBit i = t at ht hm
  cases p <;> cases l <;> cases t <;> simp_all

theorem belowJoin {a b c d : Nat} (hl : BelowBits a c) (hr : BelowBits b d) :
    BelowBits (a ||| b) (c ||| d) :=
  orBelow (belowTrans hl (belowOrL _ _)) (belowTrans hr (belowOrR _ _))

theorem missingFitsLarger {target covered upper last largest : Nat} (h : covered ||| last = target)
    (hc : BelowBits covered upper) (hd : BelowBits last largest) :
    (minusBits target upper) &&& largest = minusBits target upper := by
  apply belowMeetEq
  intro i hm
  have ht := congrArg (fun z : Nat => z.testBit i) h
  have hc' := hc i
  simp only [minusBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or] at ht hm
  apply hd i
  generalize covered.testBit i = b at ht hc'
  generalize upper.testBit i = u at hm hc'
  generalize last.testBit i = l at ht ⊢
  generalize target.testBit i = t at ht hm
  cases b <;> cases u <;> cases l <;> cases t <;> simp_all

theorem splitOr {xs ys : List Nat} {m : Nat} (h : OrFrom (xs ++ ys) m) :
    ∃ a b, OrFrom xs a ∧ OrFrom ys b ∧ m = a ||| b := by
  induction xs generalizing m with
  | nil => exact ⟨0,m,.nil,h,(Nat.zero_or m).symm⟩
  | cons x xs ih =>
    change OrFrom (x :: (xs ++ ys)) m at h
    cases h with
    | skip h =>
      obtain ⟨a,b,ha,hb,rfl⟩ := ih h
      exact ⟨a,b,.skip ha,hb,rfl⟩
    | take h =>
      obtain ⟨a,b,ha,hb,rfl⟩ := ih h
      exact ⟨x ||| a,b,.take ha,hb,(Nat.or_assoc x a b).symm⟩

theorem choseAndRest {x : Nat} {xs : List Nat} {m : Nat} (h : OrFrom (x::xs) m) :
    ∃ yes rest, OrFrom xs rest ∧ m = chosen yes x ||| rest := by
  cases h with
  | skip h => exact ⟨false,_,h,by simp [chosen]⟩
  | take h => exact ⟨true,_,h,rfl⟩

theorem noRest {m : Nat} (h : OrFrom [] m) : m = 0 := by cases h; rfl

theorem choseFour {a b c d m : Nat} (h : OrFrom [a,b,c,d] m) :
    ∃ s t u v : Bool, m = chosen s a ||| chosen t b ||| chosen u c ||| chosen v d := by
  obtain ⟨s,w,hw,rfl⟩ := choseAndRest h
  obtain ⟨t,x,hx,rfl⟩ := choseAndRest hw
  obtain ⟨u,y,hy,rfl⟩ := choseAndRest hx
  obtain ⟨v,z,hz,rfl⟩ := choseAndRest hy
  rw [noRest hz]
  exact ⟨s,t,u,v,by simp [Nat.or_assoc]⟩

def maxEarlier (columns : List Nat) (negative a b c : Nat) : Nat :=
  maxSide negative columns ||| safety negative a ||| safety negative b ||| safety negative c

def lastFits (columns : List Nat) (negative target a b c : Nat) : Bool :=
  let inputWires := columns ++ [a,b,c]
  let missing := minusBits target (maxEarlier columns negative a b c)
  (List.range (negative+1)).any (fun partition =>
    let l := maxSide (minusBits negative partition) inputWires
    let r := maxSide partition inputWires
    missing &&& (l &&& r) == missing)

theorem lastFitsSound {columns : List Nat} {negative target a b c d : Nat}
    (hSign : target &&& negative = 0)
    (hGate : GateFrom (columns ++ [a,b,c]) d)
    (hOut : OrFrom (columns ++ [a,b,c,d]) target) :
    lastFits columns negative target a b c = true := by
  obtain ⟨x,y,hx,hy,hxy⟩ := splitOr hOut
  obtain ⟨s,t,u,v,hy'⟩ := choseFour hy
  rw [hy'] at hxy
  have hJoin : (x ||| chosen s a ||| chosen t b ||| chosen u c) ||| chosen v d = target := by
    simpa only [Nat.or_assoc] using hxy.symm
  have hAll := congrArg (fun z : Nat => z &&& negative) hJoin
  simp only [Nat.and_or_distrib_right,hSign,Nat.or_eq_zero_iff] at hAll
  obtain ⟨⟨⟨⟨hnx,hna⟩,hnb⟩,hnc⟩,hnd⟩ := hAll
  have hUpper : BelowBits (x ||| chosen s a ||| chosen t b ||| chosen u c)
      (maxEarlier columns negative a b c) :=
    belowJoin (belowJoin (belowJoin (sideMax hx hnx) (chosenBelowSafety hna))
      (chosenBelowSafety hnb)) (chosenBelowSafety hnc)
  have hLast : GateFrom (columns ++ [a,b,c]) (chosen v d) := by
    cases v with
    | false => exact zeroGateFrom _
    | true => exact hGate
  obtain ⟨l,r,hl,hr,he⟩ := hLast
  rw [he] at hJoin hnd
  have hParts := minusPartition hnd
  have lm := sideMax hl hParts.1
  have rm := sideMax hr hParts.2
  have hlargest := meetBelow lm rm
  have hCovered := missingFitsLarger hJoin hUpper hlargest
  have hBound : l &&& negative < negative+1 := Nat.lt_succ_of_le Nat.and_le_right
  apply List.any_eq_true.mpr
  refine ⟨l &&& negative,List.mem_range.mpr hBound,?_⟩
  simpa only [beq_iff_eq] using hCovered

def fixedInputs : List Nat := [12842613, 17284687, 37490314, 71883283, 135359532, 274886704, 528712000, 536609152]
def fixedNegative : Nat := 511
def fixedTarget : Nat := 536870400
def options : List Nat := [17182720, 35653120, 71878656, 135350272, 274870272, 283117056, 477855744, 503054336, 503545856]

def partOutput (p : Nat) : Nat :=
  maxSide (minusBits fixedNegative p) fixedInputs &&& maxSide p fixedInputs

theorem coversParts : (List.range (fixedNegative+1)).all
    (fun p => options.any (fun m => let req := partOutput p &&& fixedTarget; req &&& m == req)) = true :=
  by decide +kernel

theorem coversFourFalse : options.all (fun a => options.all (fun b => options.all (fun c =>
    options.all (fun d => ((a ||| b ||| c ||| d) &&& fixedTarget) != fixedTarget)))) = true :=
  by decide +kernel

theorem belowOfMeet {x y : Nat} (h : x &&& y = x) : BelowBits x y := by
  intro i hi
  have eq := congrArg (fun z : Nat => z.testBit i) h
  simpa [hi] using eq

theorem safeInOptions {g : Nat} (hGate : GateFrom fixedInputs g) (hSafe : g &&& fixedNegative = 0) :
    ∃ m ∈ options, BelowBits (g &&& fixedTarget) m := by
  obtain ⟨l,r,hl,hr,rfl⟩ := hGate
  have hh := minusPartition hSafe
  have hp := meetBelow (sideMax hl hh.1) (sideMax hr hh.2)
  have inRange : l &&& fixedNegative ∈ List.range (fixedNegative+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le Nat.and_le_right)
  obtain ⟨m,hm,hthere⟩ := List.any_eq_true.mp (List.all_eq_true.mp coversParts _ inRange)
  have hthere' : ((partOutput (l &&& fixedNegative) &&& fixedTarget) &&& m) =
      (partOutput (l &&& fixedNegative) &&& fixedTarget) := by simpa only [beq_iff_eq] using hthere
  have hHere : BelowBits ((l &&& r) &&& fixedTarget)
      (partOutput (l &&& fixedNegative) &&& fixedTarget) := meetBelow hp (belowRefl _)
  exact ⟨m,hm,belowTrans hHere (belowOfMeet hthere')⟩

theorem filterJoin (t a b c d : Nat) :
    (a &&& t) ||| (b &&& t) ||| (c &&& t) ||| (d &&& t) = (a ||| b ||| c ||| d) &&& t := by
  simp only [Nat.and_or_distrib_right]

theorem allSafeFourImpossible {a b c d : Nat}
    (ha : GateFrom fixedInputs a) (hb : GateFrom fixedInputs b)
    (hc : GateFrom fixedInputs c) (hd : GateFrom fixedInputs d)
    (targetEq : a ||| b ||| c ||| d = fixedTarget) : False := by
  have ht := congrArg (fun x : Nat => x &&& fixedNegative) targetEq
  simp only [Nat.and_or_distrib_right,show fixedTarget &&& fixedNegative = 0 by decide,Nat.or_eq_zero_iff] at ht
  obtain ⟨⟨⟨sa,sb⟩,sc⟩,sd⟩ := ht
  obtain ⟨ma,hma,va⟩ := safeInOptions ha sa
  obtain ⟨mb,hmb,vb⟩ := safeInOptions hb sb
  obtain ⟨mc,hmc,vc⟩ := safeInOptions hc sc
  obtain ⟨md,hmd,vd⟩ := safeInOptions hd sd
  have hall := belowJoin (belowJoin (belowJoin va vb) vc) vd
  rw [filterJoin,targetEq,Nat.and_self] at hall
  have eq := Nat.and_comm (ma ||| mb ||| mc ||| md) fixedTarget |>.trans (belowMeetEq hall)
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp coversFourFalse ma hma) mb hmb) mc hmc) md hmd
  simp [eq] at check

def boundaryWord : Nat := 0x448da130000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d8588116c2c83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa33c39be1e61cdf0f30e6f879c7bfe3f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107be4f0000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000054ffe5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d858917fe6f83138184189c0c20c4e06146afa338313818438fd9d60c4e0614ebfe7783138184189c0c20c4e06146afa33c39be1e63cff9f70e6f879dfffe7f00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a0000000000000004781d1423c0e8a0000000000000000000000448da130000000000000000000000448da130000000000000004781d1467cde9b0000000000000004781d1467cde9b00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a408b6162045b0b147add5ca3d6eae83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c24fcfd7567efebbc39be1e61cdf0f34fefd7de7ffebf00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a0000000000000004781d1433fbecf0000000000000000000000448da130000000000000000000000448da130000000000000004781d1467cde9b0000000000000004781d1477ffedf00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a408b6162045b0b147add5cb3ffeef83138184189c0c20c4e06146afa338313818438fd9d60c4e0614ebfe7783138184189c0c24fcfd7567efebbc39be1e63cff9f74fefd7dffffeff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000448da130000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d8588116c2c83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa33c39be1e61cdf0f30e6f879c7bfe3ffc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f87bf4ffc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcfff5ffc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc9f6b67e4fb5b3f27dad9f97ff6fff1f8b87f8fc5c3fc7e2e1febfb73ff1f8b87f8fddd7fc7e2e1febff77ff1f8b87f8fc5c3fc7e2e1febfb73ff9febe7fcffdf7fe7faf9fffff7fffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff81f15ffc0f8affe00c07ff00603ff81f15ffc0f8affe00c07ff00603ff80301ffcdb93ffe00c07ff00603ff80301ffcdb93ffe00c07ff00603ff81f15ffcdf9bffe00c07ff00603ff81f15ffcdf9bffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff81f15ffc0f8affeb6d67ff5b6b3ffadf5dffd6faefff38d87ff9c6c3ffce361ffefbb3fff38d87ff9c6c3ffce361ffefbb3fff38d87ff9c6c3ffcff75ffeffbbfffbede7ffdf6f3ffeff7dfffffbffffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff1f95fff8fcafffc0e07ffe0703fff1f95fffbfcffffc0e07ffe0703fff0381fffdbd3fffc0e07ffe0703fff0381fffdbd3fffc0e07ffe0703fff1f95fffdfdbfffc0e07ffe0703fff1f95fffffdffffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff1f95fff8fcaffff6f67fffb7b3fffdfddfffffefffff8f87fffc7c3fffe3e1ffffbf3ffff8f87fffdfd7fffe3e1ffffff7ffff8f87fffc7c3ffffff5ffffffbffffefe7ffffff7ffffffdfffffff
def boundary (p : Nat) : Nat := (boundaryWord >>> (29*p)) &&& 536870911

theorem boundariesMatch : (List.range (fixedNegative + 1)).all
    (fun p => boundary p == maxSide p fixedInputs) = true := by decide +kernel

theorem boundaryEq {p : Nat} (hp : p < fixedNegative + 1) :
    boundary p = maxSide p fixedInputs :=
  of_decide_eq_true (by simpa only [beq_iff_eq, decide_eq_true_eq] using
    (List.all_eq_true.mp boundariesMatch p (List.mem_range.mpr hp)))

abbrev Affine := Nat × Nat

def subsetMask (x y : Nat) : Bool := x &&& y == x

def coversAffine (a b : Affine) : Bool :=
  subsetMask a.1 b.1 && subsetMask a.2 (b.1 ||| b.2)

def affineAt (k p : Nat) : Affine :=
  let q := minusBits fixedNegative p
  let l := boundary p &&& fixedTarget
  let r := boundary q &&& fixedTarget
  let base := l &&& r
  let gain := if k &&& p == 0 then r else if k &&& q == 0 then l else 0
  (base, minusBits gain base)

def coversCuts (k : Nat) (effects : List Affine) : Bool :=
  (List.range (fixedNegative + 1)).all fun p =>
    effects.any (coversAffine (affineAt k p))

def tripleMissing (a b c : Affine) : Nat := minusBits fixedTarget (a.1 ||| b.1 ||| c.1)

def coversNeeds (effects : List Affine) (needed : List Nat) : Bool :=
  effects.all fun a => effects.all fun b => effects.all fun c =>
    let missing := tripleMissing a b c
    !(subsetMask missing (a.2 ||| b.2 ||| c.2)) ||
      needed.any (fun m => subsetMask m missing)

def excludesFirst (k : Nat) (needed : List Nat) : Bool :=
  let outside := minusBits fixedNegative k
  if needed.isEmpty then true else
    (List.range (fixedNegative + 1)).all fun p =>
      let maxFirst := boundary p &&& boundary (minusBits outside p)
      !subsetMask p outside || !subsetMask k maxFirst ||
        needed.all (fun m => !subsetMask m maxFirst)

structure UnsafeGroup where
  keys : List Nat
  minima : List Nat
  effects : List Affine
  needed : List Nat

def checkGroup (s : UnsafeGroup) : Bool :=
  (coversNeeds s.effects s.needed &&
    s.minima.all (fun k => (k != 0 && k ≤ fixedNegative) && coversCuts k s.effects)) &&
    s.keys.all (fun k => s.minima.any (fun m => subsetMask m k) && excludesFirst k s.needed)

def nonSafeGroup0 : UnsafeGroup := ⟨[1],[1],[(0,536870400),(17182720,519585792),(35651584,499380224),(35653120,1837056),(71878656,464987136),(135350272,9216),(274857984,261983744),(274870272,16384),(283117056,253495296),(410189824,31744),(436404224,8158720),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[13824,260096,1591296,8407040,11535872,17070080,18100224,25440256,26478080,33572864,50606080,84848640,109610496,160759808,168886272,412155904]⟩
theorem checkUnsafeGroup0 : checkGroup nonSafeGroup0 = true := by decide +kernel

def nonSafeGroup1 : UnsafeGroup := ⟨[2],[2],[(0,536870400),(17182720,519585792),(35653120,499380224),(71878656,464987136),(135350272,9216),(274870272,16384),(283117056,258048),(410189824,31744),(418381824,261632),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[32256,63488,176128,208896,544256,17053184,17070080,18100224,25440256,33574400,33621504,50606080,67749888,76072960,101220352,160759808,168886272,348684288,412155904]⟩
theorem checkUnsafeGroup1 : checkGroup nonSafeGroup1 = true := by decide +kernel

def nonSafeGroup2 : UnsafeGroup := ⟨[3],[3],[(0,536869888),(17182720,519585792),(35651584,499380224),(35653120,0),(71878656,464987136),(135350272,9216),(274870272,16384),(283117056,0),(410189824,31744),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[260096,18642944,25440256,50606080,152514560,160759808,168886272,412155904]⟩
theorem checkUnsafeGroup2 : checkGroup nonSafeGroup2 = true := by decide +kernel

def nonSafeGroup3 : UnsafeGroup := ⟨[4],[4],[(0,536870400),(17182720,519585792),(35651584,499380224),(35653120,1837056),(71878656,4608),(135350272,401510912),(274857984,261983744),(274870272,16384),(283117056,253495296),(342523904,31232),(369262592,8158720),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[13824,260096,1591296,8407040,15205888,17070080,17575936,25440256,25953792,33572864,50606080,93093888,101220352,152514560,177276416,348684288]⟩
theorem checkUnsafeGroup3 : checkGroup nonSafeGroup3 = true := by decide +kernel

def nonSafeGroup4 : UnsafeGroup := ⟨[5],[5],[(0,536870400),(17182720,519585792),(35651584,499380224),(35653120,1837056),(71878656,0),(135350272,0),(274857984,261983744),(274870272,16384),(283117056,253495296),(302120960,8158720),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[32256,260096,1591296,8407040,17070080,25441792,33572864,33732096,33764864,84848640,109610496,152514560,177276416]⟩
theorem checkUnsafeGroup4 : checkGroup nonSafeGroup4 = true := by decide +kernel

def nonSafeGroup5 : UnsafeGroup := ⟨[6,7,9,11,13,14,15],[6,9],[(0,536866816),(17182720,519585792),(35651584,499380224),(35653120,0),(71878656,0),(135350272,0),(274870272,16384),(283117056,0),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[118403072,186068992,365867008,429338624]⟩
theorem checkUnsafeGroup5 : checkGroup nonSafeGroup5 = true := by decide +kernel

def nonSafeGroup6 : UnsafeGroup := ⟨[8],[8],[(0,536870400),(17182720,519585792),(35653120,499380224),(71878656,4608),(135350272,401510912),(274870272,16384),(283117056,258048),(342523904,31232),(350748672,261632),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[32256,96256,176128,208896,1068544,17053184,17070080,17575936,25440256,33574400,33588736,50606080,93093888,101220352,135383040,143738880,168886272,348684288,412155904]⟩
theorem checkUnsafeGroup6 : checkGroup nonSafeGroup6 = true := by decide +kernel

def nonSafeGroup7 : UnsafeGroup := ⟨[10],[10],[(0,536868352),(17182720,519585792),(35653120,499380224),(71878656,0),(135350272,0),(274870272,16384),(283117056,258048),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[176128,208896,25440256,50606080,101220352,168886272,348684288,412155904]⟩
theorem checkUnsafeGroup7 : checkGroup nonSafeGroup7 = true := by decide +kernel

def nonSafeGroup8 : UnsafeGroup := ⟨[12],[12],[(0,536869376),(17182720,519585792),(35651584,499380224),(35653120,0),(71878656,4608),(135350272,401510912),(274870272,16384),(283117056,0),(342523904,31232),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[260096,18642944,25440256,50606080,84848640,93093888,101220352,348684288]⟩
theorem checkUnsafeGroup8 : checkGroup nonSafeGroup8 = true := by decide +kernel

def nonSafeGroup9 : UnsafeGroup := ⟨[16],[16],[(0,536870400),(17182720,101888),(35653120,1837056),(71878656,464987136),(135350272,9216),(152305664,261632),(167837696,3960320),(274870272,261983744),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[32256,52736,260096,555008,8408576,8419328,10499584,11535872,25953792,26478080,33585152,33588736,33621504,33763328,41944576,68732928,76138496,93093888,101220352,160759808,168886272,277032960,412155904]⟩
theorem checkUnsafeGroup9 : checkGroup nonSafeGroup9 = true := by decide +kernel

def nonSafeGroup10 : UnsafeGroup := ⟨[17],[17],[(0,536866304),(17182720,0),(35653120,1837056),(71878656,464987136),(135350272,9216),(167837696,3960320),(274857984,261983744),(274870272,0),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[8408576,26478080,33672704,109610496,160759808,168886272,279971328,412155904]⟩
theorem checkUnsafeGroup10 : checkGroup nonSafeGroup10 = true := by decide +kernel

def nonSafeGroup11 : UnsafeGroup := ⟨[18,19],[18],[(17182720,0),(35653120,0),(71878656,464987136),(135350272,9216),(274870272,0),(283117056,0),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[160759808,168886272,412155904]⟩
theorem checkUnsafeGroup11 : checkGroup nonSafeGroup11 = true := by decide +kernel

def nonSafeGroup12 : UnsafeGroup := ⟨[20,21,33,37,49,52,53],[20,33],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,0),(274857984,261983744),(274870272,0),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[109610496,177276416]⟩
theorem checkUnsafeGroup12 : checkGroup nonSafeGroup12 = true := by decide +kernel

def nonSafeGroup13 : UnsafeGroup := ⟨[22,23,24,25,26,27,28,29,30,31,34,35,38,39,41,42,43,45,46,47,50,51,54,55,56,57,58,59,60,61,62,63],[22,24,34,41],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[]⟩
theorem checkUnsafeGroup13 : checkGroup nonSafeGroup13 = true := by decide +kernel

def nonSafeGroup14 : UnsafeGroup := ⟨[32],[32],[(0,536870400),(17182720,101888),(35653120,1837056),(71878656,4608),(88866816,261632),(100696064,8150528),(135350272,401510912),(274870272,261983744),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[32256,85504,260096,1079296,8408576,8419328,10499584,15205888,25953792,26478080,33585152,33588736,33621504,33730560,41944576,93093888,101220352,135874560,143771648,160759808,168886272,277000192,348684288]⟩
theorem checkUnsafeGroup14 : checkGroup nonSafeGroup14 = true := by decide +kernel

def nonSafeGroup15 : UnsafeGroup := ⟨[36],[36],[(0,536862208),(17182720,0),(35653120,1837056),(71878656,4608),(100696064,8150528),(135350272,401510912),(274857984,261983744),(274870272,0),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[8408576,25953792,33672704,93093888,101220352,177276416,283641344,348684288]⟩
theorem checkUnsafeGroup15 : checkGroup nonSafeGroup15 = true := by decide +kernel

def nonSafeGroup16 : UnsafeGroup := ⟨[40,44],[40],[(17182720,0),(35653120,0),(71878656,4608),(135350272,401510912),(274870272,0),(283117056,0),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[93093888,101220352,348684288]⟩
theorem checkUnsafeGroup16 : checkGroup nonSafeGroup16 = true := by decide +kernel

def nonSafeGroup17 : UnsafeGroup := ⟨[48],[48],[(17182720,101888),(35653120,1837056),(71878656,0),(135350272,0),(274870272,261983744),(283117056,253495296),(477855744,58982400),(503054336,33554432),(503545856,25165824)],[25953792,26478080,33588736,33621504,41944576,93093888,101220352,160759808,168886272]⟩
theorem checkUnsafeGroup17 : checkGroup nonSafeGroup17 = true := by decide +kernel

def nonSafeGroup18 : UnsafeGroup := ⟨[64],[64],[(0,536870400),(17182720,519585792),(35653120,1837056),(71845888,464856064),(71878656,4608),(135284736,401379840),(135350272,9216),(274870272,16384),(283117056,253495296),(477855744,32256),(503054336,33554432),(503545856,8158720)],[13824,19968,30720,1591296,8407040,11535872,15205888,17575936,18100224,25440256,25953792,26478080,33572864,41944576,50606080]⟩
theorem checkUnsafeGroup18 : checkGroup nonSafeGroup18 = true := by decide +kernel

def nonSafeGroup19 : UnsafeGroup := ⟨[65],[65],[(0,536837632),(17182720,519585792),(35653120,1837056),(71845888,464856064),(71878656,0),(135350272,9216),(274870272,16384),(283117056,253495296),(410189824,31744),(436404224,8158720),(477855744,0),(503054336,33554432),(503545856,0)],[13824,1591296,8407040,11535872,17070080,18100224,33572864,50606080,194315776]⟩
theorem checkUnsafeGroup19 : checkGroup nonSafeGroup19 = true := by decide +kernel

def nonSafeGroup20 : UnsafeGroup := ⟨[66,67],[66],[(0,536837120),(17182720,519585792),(35653120,0),(71845888,464856064),(71878656,0),(135350272,9216),(274870272,16384),(283117056,0),(410189824,31744),(477855744,0),(503054336,33554432),(503545856,0)],[18642944,25458688,50624512,186068992,429338624]⟩
theorem checkUnsafeGroup20 : checkGroup nonSafeGroup20 = true := by decide +kernel

def nonSafeGroup21 : UnsafeGroup := ⟨[68],[68],[(0,536804864),(17182720,519585792),(35653120,1837056),(71878656,4608),(135284736,401379840),(135350272,0),(274870272,16384),(283117056,253495296),(342523904,31232),(369262592,8158720),(477855744,0),(503054336,33554432),(503545856,0)],[13824,1591296,8407040,15205888,17070080,17575936,33572864,50606080,126649856]⟩
theorem checkUnsafeGroup21 : checkGroup nonSafeGroup21 = true := by decide +kernel

def nonSafeGroup22 : UnsafeGroup := ⟨[69],[69],[(0,536772096),(17182720,519585792),(35653120,1837056),(71878656,0),(135350272,0),(274870272,16384),(283117056,253495296),(302120960,8158720),(477855744,0),(503054336,33554432),(503545856,0)],[32256,1591296,8407040,17070080,28587520,32257536,33572864,58996224]⟩
theorem checkUnsafeGroup22 : checkGroup nonSafeGroup22 = true := by decide +kernel

def nonSafeGroup23 : UnsafeGroup := ⟨[70,71,73,74,75,77,78,79],[70,73,74],[(17182720,519585792),(35653120,0),(71878656,0),(135350272,0),(274870272,16384),(283117056,0),(477855744,0),(503054336,33554432),(503545856,0)],[]⟩
theorem checkUnsafeGroup23 : checkGroup nonSafeGroup23 = true := by decide +kernel

def nonSafeGroup24 : UnsafeGroup := ⟨[72,76],[72],[(0,536803840),(17182720,519585792),(35653120,0),(71878656,4608),(135284736,401379840),(135350272,0),(274870272,16384),(283117056,0),(342523904,31232),(477855744,0),(503054336,33554432),(503545856,0)],[18642944,25458688,50624512,118403072,365867008]⟩
theorem checkUnsafeGroup24 : checkGroup nonSafeGroup24 = true := by decide +kernel

def nonSafeGroup25 : UnsafeGroup := ⟨[80,81],[80],[(0,536702464),(17182720,0),(35653120,1837056),(71845888,464856064),(71878656,0),(135350272,9216),(167837696,3960320),(274870272,0),(283117056,253495296),(477855744,0),(503054336,33554432),(503545856,0)],[16272896,27020800,41963008,194315776,447809024]⟩
theorem checkUnsafeGroup25 : checkGroup nonSafeGroup25 = true := by decide +kernel

def nonSafeGroup26 : UnsafeGroup := ⟨[82,83],[82],[(17182720,0),(35653120,0),(71845888,464856064),(71878656,0),(135350272,9216),(274870272,0),(283117056,0),(477855744,0),(503054336,33554432),(503545856,0)],[]⟩
theorem checkUnsafeGroup26 : checkGroup nonSafeGroup26 = true := by decide +kernel

def nonSafeGroup27 : UnsafeGroup := ⟨[84,85,97,101,112,113,116,117],[84,97,112],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,0),(274870272,0),(283117056,253495296),(477855744,0),(503054336,33554432),(503545856,0)],[]⟩
theorem checkUnsafeGroup27 : checkGroup nonSafeGroup27 = true := by decide +kernel

def nonSafeGroup28 : UnsafeGroup := ⟨[86,87,88,89,90,91,92,93,94,95,98,99,102,103,105,106,107,109,110,111,114,115,118,119,120,121,122,123,124,125,126,127],[86,88,98,105],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,33554432),(503545856,0)],[]⟩
theorem checkUnsafeGroup28 : checkGroup nonSafeGroup28 = true := by decide +kernel

def nonSafeGroup29 : UnsafeGroup := ⟨[96,100],[96],[(0,536665600),(17182720,0),(35653120,1837056),(71878656,4608),(100696064,8150528),(135284736,401379840),(135350272,0),(274870272,0),(283117056,253495296),(477855744,0),(503054336,33554432),(503545856,0)],[16272896,27020800,41963008,126649856,384337408]⟩
theorem checkUnsafeGroup29 : checkGroup nonSafeGroup29 = true := by decide +kernel

def nonSafeGroup30 : UnsafeGroup := ⟨[104,108],[104],[(17182720,0),(35653120,0),(71878656,4608),(135284736,401379840),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,33554432),(503545856,0)],[]⟩
theorem checkUnsafeGroup30 : checkGroup nonSafeGroup30 = true := by decide +kernel

def nonSafeGroup31 : UnsafeGroup := ⟨[128],[128],[(0,536870400),(17182720,101888),(35653120,499380224),(67160064,462627840),(71878656,4608),(134301696,399151616),(135350272,9216),(268578816,260410880),(274870272,16384),(283117056,258048),(477855744,32256),(503054336,261632),(503545856,25165824)],[13824,19968,30720,116736,176128,208896,8407040,33588736,33621504,41944576,50612224]⟩
theorem checkUnsafeGroup31 : checkGroup nonSafeGroup31 = true := by decide +kernel

def nonSafeGroup32 : UnsafeGroup := ⟨[129,131],[129],[(0,536083456),(17182720,0),(35651584,499380224),(35653120,0),(67160064,462627840),(71878656,0),(135350272,9216),(274870272,16384),(283117056,0),(410189824,31744),(477855744,0),(503054336,0),(503545856,25165824)],[260096]⟩
theorem checkUnsafeGroup32 : checkGroup nonSafeGroup32 = true := by decide +kernel

def nonSafeGroup33 : UnsafeGroup := ⟨[130],[130],[(0,536083968),(17182720,0),(35653120,499380224),(67160064,462627840),(71878656,0),(135350272,9216),(274870272,16384),(283117056,258048),(410189824,31744),(418381824,261632),(477855744,0),(503054336,0),(503545856,25165824)],[32256,63488,176128,208896,33672704,41963008,447809024]⟩
theorem checkUnsafeGroup33 : checkGroup nonSafeGroup33 = true := by decide +kernel

def nonSafeGroup34 : UnsafeGroup := ⟨[132,140],[132],[(0,535558656),(17182720,0),(35651584,499380224),(35653120,0),(71878656,4608),(134301696,399151616),(135350272,0),(274870272,16384),(283117056,0),(342523904,31232),(477855744,0),(503054336,0),(503545856,25165824)],[260096]⟩
theorem checkUnsafeGroup34 : checkGroup nonSafeGroup34 = true := by decide +kernel

def nonSafeGroup35 : UnsafeGroup := ⟨[133,134,135,137,139,141,142,143],[133,134,137],[(17182720,0),(35651584,499380224),(35653120,0),(71878656,0),(135350272,0),(274870272,16384),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[]⟩
theorem checkUnsafeGroup35 : checkGroup nonSafeGroup35 = true := by decide +kernel

def nonSafeGroup36 : UnsafeGroup := ⟨[136],[136],[(0,535559680),(17182720,0),(35653120,499380224),(71878656,4608),(134301696,399151616),(135350272,0),(274870272,16384),(283117056,258048),(342523904,31232),(350748672,261632),(477855744,0),(503054336,0),(503545856,25165824)],[32256,96256,176128,208896,33672704,41963008,384337408]⟩
theorem checkUnsafeGroup36 : checkGroup nonSafeGroup36 = true := by decide +kernel

def nonSafeGroup37 : UnsafeGroup := ⟨[138],[138],[(17182720,0),(35653120,499380224),(71878656,0),(135350272,0),(274870272,16384),(283117056,258048),(477855744,0),(503054336,0),(503545856,25165824)],[176128,208896]⟩
theorem checkUnsafeGroup37 : checkGroup nonSafeGroup37 = true := by decide +kernel

def nonSafeGroup38 : UnsafeGroup := ⟨[144],[144],[(0,530054656),(17182720,101888),(35653120,0),(67160064,462627840),(71878656,0),(135350272,9216),(152305664,261632),(268578816,260410880),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[32256,260096,25458688,33588736,33621504,41944576,50624512,186068992,429338624]⟩
theorem checkUnsafeGroup38 : checkGroup nonSafeGroup38 = true := by decide +kernel

def nonSafeGroup39 : UnsafeGroup := ⟨[145,146,147],[145,146],[(17182720,0),(35653120,0),(67160064,462627840),(71878656,0),(135350272,9216),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[]⟩
theorem checkUnsafeGroup39 : checkGroup nonSafeGroup39 = true := by decide +kernel

def nonSafeGroup40 : UnsafeGroup := ⟨[148,149,150,151,152,153,154,155,156,157,158,159,161,162,163,165,166,167,169,170,171,173,174,175,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191],[148,152,161,162],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[]⟩
theorem checkUnsafeGroup40 : checkGroup nonSafeGroup40 = true := by decide +kernel

def nonSafeGroup41 : UnsafeGroup := ⟨[160],[160],[(0,533724672),(17182720,101888),(35653120,0),(71878656,4608),(88866816,261632),(134301696,399151616),(135350272,0),(268578816,260410880),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[32256,260096,25458688,33588736,33621504,41944576,50624512,118403072,365867008]⟩
theorem checkUnsafeGroup41 : checkGroup nonSafeGroup41 = true := by decide +kernel

def nonSafeGroup42 : UnsafeGroup := ⟨[164,168,172],[164,168],[(17182720,0),(35653120,0),(71878656,4608),(134301696,399151616),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[]⟩
theorem checkUnsafeGroup42 : checkGroup nonSafeGroup42 = true := by decide +kernel

def nonSafeGroup43 : UnsafeGroup := ⟨[176],[176],[(17182720,101888),(35653120,0),(71878656,0),(135350272,0),(268578816,260410880),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,25165824)],[33588736,33621504,58983936]⟩
theorem checkUnsafeGroup43 : checkGroup nonSafeGroup43 = true := by decide +kernel

def nonSafeGroup44 : UnsafeGroup := ⟨[192,448],[192],[(17182720,0),(35653120,0),(71878656,4608),(135350272,9216),(274870272,16384),(283117056,0),(477855744,32256),(503054336,0),(503545856,0)],[30720]⟩
theorem checkUnsafeGroup44 : checkGroup nonSafeGroup44 = true := by decide +kernel

def nonSafeGroup45 : UnsafeGroup := ⟨[193,194,195,259,322,323,385,387,449,450,451],[193,194,259,322,385],[(17182720,0),(35653120,0),(71878656,0),(135350272,9216),(274870272,16384),(283117056,0),(410189824,31744),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup45 : checkGroup nonSafeGroup45 = true := by decide +kernel

def nonSafeGroup46 : UnsafeGroup := ⟨[196,200,204,268,328,332,388,396,452,456,460],[196,200,268,328,388],[(17182720,0),(35653120,0),(71878656,4608),(135350272,0),(274870272,16384),(283117056,0),(342523904,31232),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup46 : checkGroup nonSafeGroup46 = true := by decide +kernel

def nonSafeGroup47 : UnsafeGroup := ⟨[197,198,199,201,202,203,205,206,207,262,263,265,267,269,270,271,326,327,329,330,331,333,334,335,389,390,391,393,395,397,398,399,453,454,455,457,458,459,461,462,463],[197,198,201,202,262,265,330,389],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,16384),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup47 : checkGroup nonSafeGroup47 = true := by decide +kernel

def nonSafeGroup48 : UnsafeGroup := ⟨[208,209,210,211,274,275,338,339,401,402,403,464,465,466,467],[208,274,401],[(17182720,0),(35653120,0),(71878656,0),(135350272,9216),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup48 : checkGroup nonSafeGroup48 = true := by decide +kernel

def nonSafeGroup49 : UnsafeGroup := ⟨[212,213,214,215,216,217,218,219,220,221,222,223,225,226,227,229,230,231,233,234,235,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,278,279,280,281,282,283,284,285,286,287,290,291,294,295,297,298,299,301,302,303,306,307,310,311,312,313,314,315,316,317,318,319,342,343,344,345,346,347,348,349,350,351,354,355,358,359,361,362,363,365,366,367,370,371,374,375,376,377,378,379,380,381,382,383,404,405,406,407,408,409,410,411,412,413,414,415,417,418,419,421,422,423,425,426,427,429,430,431,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,468,469,470,471,472,473,474,475,476,477,478,479,481,482,483,485,486,487,489,490,491,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511],[212,216,225,226,240,278,280,290,297,404,417],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup49 : checkGroup nonSafeGroup49 = true := by decide +kernel

def nonSafeGroup50 : UnsafeGroup := ⟨[224,228,232,236,296,300,360,364,420,424,428,480,484,488,492],[224,296,420],[(17182720,0),(35653120,0),(71878656,4608),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup50 : checkGroup nonSafeGroup50 = true := by decide +kernel

def nonSafeGroup51 : UnsafeGroup := ⟨[256],[256],[(0,536870400),(2240512,52268544),(17182720,101888),(35653120,1837056),(71878656,4608),(135350272,9216),(274870272,16384),(283117056,258048),(477855744,32256),(503054336,261632),(503545856,8158720)],[13824,19968,30720,116736,176128,208896,1591296,33588736,33621504,50612224]⟩
theorem checkUnsafeGroup51 : checkGroup nonSafeGroup51 = true := by decide +kernel

def nonSafeGroup52 : UnsafeGroup := ⟨[257,321],[257],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,9216),(274870272,16384),(283117056,0),(410189824,31744),(436404224,8158720),(477855744,0),(503054336,0),(503545856,0)],[13824]⟩
theorem checkUnsafeGroup52 : checkGroup nonSafeGroup52 = true := by decide +kernel

def nonSafeGroup53 : UnsafeGroup := ⟨[258,386],[258],[(17182720,0),(35653120,0),(71878656,0),(135350272,9216),(274870272,16384),(283117056,258048),(410189824,31744),(418381824,261632),(477855744,0),(503054336,0),(503545856,0)],[32256,260096]⟩
theorem checkUnsafeGroup53 : checkGroup nonSafeGroup53 = true := by decide +kernel

def nonSafeGroup54 : UnsafeGroup := ⟨[260,324],[260],[(17182720,0),(35653120,1837056),(71878656,4608),(135350272,0),(274870272,16384),(283117056,0),(342523904,31232),(369262592,8158720),(477855744,0),(503054336,0),(503545856,0)],[13824]⟩
theorem checkUnsafeGroup54 : checkGroup nonSafeGroup54 = true := by decide +kernel

def nonSafeGroup55 : UnsafeGroup := ⟨[261,325],[261],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,0),(274870272,16384),(283117056,0),(302120960,8158720),(477855744,0),(503054336,0),(503545856,0)],[32256]⟩
theorem checkUnsafeGroup55 : checkGroup nonSafeGroup55 = true := by decide +kernel

def nonSafeGroup56 : UnsafeGroup := ⟨[264,392],[264],[(17182720,0),(35653120,0),(71878656,4608),(135350272,0),(274870272,16384),(283117056,258048),(342523904,31232),(350748672,261632),(477855744,0),(503054336,0),(503545856,0)],[32256,260096]⟩
theorem checkUnsafeGroup56 : checkGroup nonSafeGroup56 = true := by decide +kernel

def nonSafeGroup57 : UnsafeGroup := ⟨[266,394],[266],[(17182720,0),(35653120,0),(71878656,0),(135350272,0),(274870272,16384),(283117056,258048),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup57 : checkGroup nonSafeGroup57 = true := by decide +kernel

def nonSafeGroup58 : UnsafeGroup := ⟨[272],[272],[(0,188743168),(2240512,52268544),(17182720,101888),(35653120,1837056),(71878656,0),(135350272,9216),(152305664,261632),(167837696,3960320),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[32256,52736,260096,18642944,33588736,33621504,50624512,186068992]⟩
theorem checkUnsafeGroup58 : checkGroup nonSafeGroup58 = true := by decide +kernel

def nonSafeGroup59 : UnsafeGroup := ⟨[273,336,337],[273,336],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,9216),(167837696,3960320),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup59 : checkGroup nonSafeGroup59 = true := by decide +kernel

def nonSafeGroup60 : UnsafeGroup := ⟨[276,277,289,293,305,308,309,340,341,353,357,368,369,372,373],[276,289,368],[(17182720,0),(35653120,1837056),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup60 : checkGroup nonSafeGroup60 = true := by decide +kernel

def nonSafeGroup61 : UnsafeGroup := ⟨[288],[288],[(0,125828608),(2240512,52268544),(17182720,101888),(35653120,1837056),(71878656,4608),(88866816,261632),(100696064,8150528),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[32256,85504,260096,18642944,33588736,33621504,50624512,118403072]⟩
theorem checkUnsafeGroup61 : checkGroup nonSafeGroup61 = true := by decide +kernel

def nonSafeGroup62 : UnsafeGroup := ⟨[292,352,356],[292,352],[(17182720,0),(35653120,1837056),(71878656,4608),(100696064,8150528),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup62 : checkGroup nonSafeGroup62 = true := by decide +kernel

def nonSafeGroup63 : UnsafeGroup := ⟨[304],[304],[(2240512,52268544),(17182720,101888),(35653120,1837056),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[33588736,33621504]⟩
theorem checkUnsafeGroup63 : checkGroup nonSafeGroup63 = true := by decide +kernel

def nonSafeGroup64 : UnsafeGroup := ⟨[320],[320],[(17182720,0),(35653120,1837056),(71878656,4608),(135350272,9216),(274870272,16384),(283117056,0),(477855744,32256),(503054336,0),(503545856,8158720)],[13824,19968,30720,1591296]⟩
theorem checkUnsafeGroup64 : checkGroup nonSafeGroup64 = true := by decide +kernel

def nonSafeGroup65 : UnsafeGroup := ⟨[384],[384],[(17182720,101888),(35653120,0),(71878656,4608),(135350272,9216),(274870272,16384),(283117056,258048),(477855744,32256),(503054336,261632),(503545856,0)],[13824,19968,30720,116736,176128,208896]⟩
theorem checkUnsafeGroup65 : checkGroup nonSafeGroup65 = true := by decide +kernel

def nonSafeGroup66 : UnsafeGroup := ⟨[400],[400],[(17182720,101888),(35653120,0),(71878656,0),(135350272,9216),(152305664,261632),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[32256,260096]⟩
theorem checkUnsafeGroup66 : checkGroup nonSafeGroup66 = true := by decide +kernel

def nonSafeGroup67 : UnsafeGroup := ⟨[416],[416],[(17182720,101888),(35653120,0),(71878656,4608),(88866816,261632),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[32256,260096]⟩
theorem checkUnsafeGroup67 : checkGroup nonSafeGroup67 = true := by decide +kernel

def nonSafeGroup68 : UnsafeGroup := ⟨[432],[432],[(17182720,101888),(35653120,0),(71878656,0),(135350272,0),(274870272,0),(283117056,0),(477855744,0),(503054336,0),(503545856,0)],[]⟩
theorem checkUnsafeGroup68 : checkGroup nonSafeGroup68 = true := by decide +kernel

def nonSafeGroups : List UnsafeGroup := [nonSafeGroup0,nonSafeGroup1,nonSafeGroup2,nonSafeGroup3,nonSafeGroup4,nonSafeGroup5,nonSafeGroup6,nonSafeGroup7,nonSafeGroup8,nonSafeGroup9,nonSafeGroup10,nonSafeGroup11,nonSafeGroup12,nonSafeGroup13,nonSafeGroup14,nonSafeGroup15,nonSafeGroup16,nonSafeGroup17,nonSafeGroup18,nonSafeGroup19,nonSafeGroup20,nonSafeGroup21,nonSafeGroup22,nonSafeGroup23,nonSafeGroup24,nonSafeGroup25,nonSafeGroup26,nonSafeGroup27,nonSafeGroup28,nonSafeGroup29,nonSafeGroup30,nonSafeGroup31,nonSafeGroup32,nonSafeGroup33,nonSafeGroup34,nonSafeGroup35,nonSafeGroup36,nonSafeGroup37,nonSafeGroup38,nonSafeGroup39,nonSafeGroup40,nonSafeGroup41,nonSafeGroup42,nonSafeGroup43,nonSafeGroup44,nonSafeGroup45,nonSafeGroup46,nonSafeGroup47,nonSafeGroup48,nonSafeGroup49,nonSafeGroup50,nonSafeGroup51,nonSafeGroup52,nonSafeGroup53,nonSafeGroup54,nonSafeGroup55,nonSafeGroup56,nonSafeGroup57,nonSafeGroup58,nonSafeGroup59,nonSafeGroup60,nonSafeGroup61,nonSafeGroup62,nonSafeGroup63,nonSafeGroup64,nonSafeGroup65,nonSafeGroup66,nonSafeGroup67,nonSafeGroup68]
theorem allUnsafeGroups : nonSafeGroups.all checkGroup = true := by
  simp only [nonSafeGroups, List.all_cons, List.all_nil, Bool.and_true,
    checkUnsafeGroup0, checkUnsafeGroup1, checkUnsafeGroup2, checkUnsafeGroup3, checkUnsafeGroup4, checkUnsafeGroup5, checkUnsafeGroup6, checkUnsafeGroup7, checkUnsafeGroup8, checkUnsafeGroup9, checkUnsafeGroup10, checkUnsafeGroup11, checkUnsafeGroup12, checkUnsafeGroup13, checkUnsafeGroup14, checkUnsafeGroup15, checkUnsafeGroup16, checkUnsafeGroup17, checkUnsafeGroup18, checkUnsafeGroup19, checkUnsafeGroup20, checkUnsafeGroup21, checkUnsafeGroup22, checkUnsafeGroup23, checkUnsafeGroup24, checkUnsafeGroup25, checkUnsafeGroup26, checkUnsafeGroup27, checkUnsafeGroup28, checkUnsafeGroup29, checkUnsafeGroup30, checkUnsafeGroup31, checkUnsafeGroup32, checkUnsafeGroup33, checkUnsafeGroup34, checkUnsafeGroup35, checkUnsafeGroup36, checkUnsafeGroup37, checkUnsafeGroup38, checkUnsafeGroup39, checkUnsafeGroup40, checkUnsafeGroup41, checkUnsafeGroup42, checkUnsafeGroup43, checkUnsafeGroup44, checkUnsafeGroup45, checkUnsafeGroup46, checkUnsafeGroup47, checkUnsafeGroup48, checkUnsafeGroup49, checkUnsafeGroup50, checkUnsafeGroup51, checkUnsafeGroup52, checkUnsafeGroup53, checkUnsafeGroup54, checkUnsafeGroup55, checkUnsafeGroup56, checkUnsafeGroup57, checkUnsafeGroup58, checkUnsafeGroup59, checkUnsafeGroup60, checkUnsafeGroup61, checkUnsafeGroup62, checkUnsafeGroup63, checkUnsafeGroup64, checkUnsafeGroup65, checkUnsafeGroup66, checkUnsafeGroup67, checkUnsafeGroup68]

theorem nonSafeKeys : (List.range (fixedNegative + 1)).all
    (fun k => k == 0 || nonSafeGroups.any (fun s => s.keys.contains k)) = true := by decide +kernel
def applyAffine (g : Nat) (e : Affine) : Nat := e.1 ||| (g &&& e.2)

private theorem subsetSound {x y : Nat} (h : subsetMask x y = true) : BelowBits x y :=
  belowOfMeet (of_decide_eq_true (by simpa only [subsetMask, beq_iff_eq, decide_eq_true_eq] using h))

private theorem subsetComplete {x y : Nat} (h : BelowBits x y) : subsetMask x y = true := by
  simp [subsetMask, belowMeetEq h]

private theorem meetBelowL (x y : Nat) : BelowBits (x &&& y) x := by
  intro i h
  exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using h)).1

private theorem meetBelowR (x y : Nat) : BelowBits (x &&& y) y := by
  intro i h
  exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using h)).2

private theorem missBelowL (x y : Nat) : BelowBits (minusBits x y) x := meetBelowL _ _

private theorem affineMonotone {e f : Affine} (h : coversAffine e f = true) (g : Nat) :
    BelowBits (applyAffine g e) (applyAffine g f) := by
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp h
  have hb' := subsetSound hb
  have hg' := subsetSound hg
  apply orBelow (belowTrans hb' (belowOrL _ _))
  intro i hi
  have hi' := Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hi :
    (g.testBit i && e.2.testBit i) = true)
  have he := hg' i hi'.2
  rw [Nat.testBit_or] at he
  rcases Bool.or_eq_true_iff.mp he with hz | hz
  · simp [applyAffine, hz]
  · simp [applyAffine, hi'.1, hz]

private theorem maxSideAppend (cut : Nat) (xs ys : List Nat) :
    maxSide cut (xs ++ ys) = maxSide cut xs ||| maxSide cut ys := by
  induction xs with
  | nil => simp [maxSide]
  | cons x xs ih =>
    change (if x &&& cut == 0 then x ||| maxSide cut (xs ++ ys) else maxSide cut (xs ++ ys)) =
      (if x &&& cut == 0 then x ||| maxSide cut xs else maxSide cut xs) ||| maxSide cut ys
    rw [ih]
    split <;> simp_all [Nat.or_assoc]

private theorem trimCut {x p : Nat} (h : BelowBits p fixedNegative) :
    x &&& p = (x &&& fixedNegative) &&& p := by
  rw [Nat.and_assoc, Nat.and_comm fixedNegative p, belowMeetEq h]

private theorem partitionJoin {p : Nat} (h : BelowBits p fixedNegative) :
    p ||| minusBits fixedNegative p = fixedNegative := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [minusBits,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
  cases hp : p.testBit i
  · simp
  · simp [h i hp]

private theorem cutAlgebra (l r t g : Nat) (left right : Bool)
    (h : (left && right) = false) :
    (((l ||| chosen left g) &&& (r ||| chosen right g)) &&& t) =
      let L := l &&& t
      let R := r &&& t
      let base := L &&& R
      let gain := if left then R else if right then L else 0
      applyAffine g (base, minusBits gain base) := by
  cases left <;> cases right
  all_goals simp only [Bool.and_self, Bool.true_and, Bool.false_and] at h
  all_goals try contradiction
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [chosen, Bool.false_eq_true, if_false, if_true, applyAffine, minusBits,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases l.testBit i <;> cases r.testBit i <;> cases t.testBit i <;> cases g.testBit i <;> simp

private theorem sideAt {g p : Nat} (hp : BelowBits p fixedNegative) (hb : p < fixedNegative + 1) :
    maxSide p (fixedInputs ++ [g]) =
      boundary p ||| chosen (((g &&& fixedNegative) &&& p) == 0) g := by
  rw [maxSideAppend,boundaryEq hb]
  congr 1
  unfold maxSide chosen
  simp only [List.foldr_cons, List.foldr_nil, Nat.or_zero]
  rw [← trimCut hp]

private theorem safeAffine {g z : Nat} (ug : g &&& fixedNegative ≠ 0)
    (h : GateFrom (fixedInputs ++ [g]) z) (hs : z &&& fixedNegative = 0) :
    ∃ p < fixedNegative + 1, BelowBits (z &&& fixedTarget) (applyAffine g (affineAt (g &&& fixedNegative) p)) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  let p := l &&& fixedNegative
  let q := minusBits fixedNegative p
  have hp := meetBelowR l fixedNegative
  have hq := missBelowL fixedNegative p
  have np : p < fixedNegative + 1 := Nat.lt_succ_of_le Nat.and_le_right
  have nq : q < fixedNegative + 1 := Nat.lt_succ_of_le Nat.and_le_left
  have hparts := minusPartition hs
  have al := sideMax hl hparts.1
  have ar := sideMax hr hparts.2
  rw [sideAt hq nq] at al
  rw [sideAt hp np] at ar
  have upper := meetBelow (meetBelow ar al) (belowRefl fixedTarget)
  have notBoth :
      ((((g &&& fixedNegative) &&& p) == 0) && (((g &&& fixedNegative) &&& q) == 0)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hab
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
    have hna : (g &&& fixedNegative) &&& p = 0 := Nat.eq_of_beq_eq_true ha
    have hnb : (g &&& fixedNegative) &&& q = 0 := Nat.eq_of_beq_eq_true hb
    have hc : (g &&& fixedNegative) &&& (p ||| q) = 0 := by
      rw [Nat.and_or_distrib_left,hna,hnb,Nat.zero_or]
    rw [partitionJoin hp, Nat.and_assoc, Nat.and_self] at hc
    exact ug hc
  refine ⟨p,np,?_⟩
  have eq := cutAlgebra (boundary p) (boundary q) fixedTarget g
    (((g &&& fixedNegative) &&& p) == 0) (((g &&& fixedNegative) &&& q) == 0) notBoth
  rw [eq] at upper
  simpa only [Nat.and_comm l r, affineAt] using upper

private theorem allUnsafeShapes {k : Nat} (hk0 : k ≠ 0) (hk : k < fixedNegative + 1) :
    ∃ s ∈ nonSafeGroups, k ∈ s.keys := by
  have h := List.all_eq_true.mp nonSafeKeys k (List.mem_range.mpr hk)
  have nonzero : (k == 0) = false := by
    cases z : (k == 0)
    · rfl
    · exact (hk0 (Nat.eq_of_beq_eq_true z)).elim
  simp only [nonzero, Bool.false_or] at h
  obtain ⟨s,hs,hk'⟩ := List.any_eq_true.mp h
  exact ⟨s,hs,List.contains_iff_mem.mp hk'⟩

private theorem belowSmallCut {x : Nat} (h : x ≤ fixedNegative) : BelowBits x fixedNegative := by
  intro i hi
  by_cases hb : i < 9
  · exact (Nat.testBit_two_pow_sub_one 9 i).trans (decide_eq_true hb)
  · have hp : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : x < 2 ^ 9 := Nat.lt_of_le_of_lt h (by decide)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hp)] at hi
    contradiction

private theorem coversAffineRefl (e : Affine) : coversAffine e e = true := by
  simp only [coversAffine, subsetComplete (belowRefl _), subsetComplete (belowOrR _ _), Bool.and_self]

private theorem affineAtMono {m k p : Nat} (mono : BelowBits m k) (hm0 : m ≠ 0)
    (hm : m ≤ fixedNegative) (hp : p ≤ fixedNegative) :
    coversAffine (affineAt k p) (affineAt m p) = true := by
  let q := minusBits fixedNegative p
  let L := boundary p &&& fixedTarget
  let R := boundary q &&& fixedTarget
  let b := L &&& R
  change coversAffine
    (b, minusBits (if k &&& p == 0 then R else if k &&& q == 0 then L else 0) b)
    (b, minusBits (if m &&& p == 0 then R else if m &&& q == 0 then L else 0) b) = true
  by_cases kl : k &&& p == 0
  · have ml := fitsBelow mono (Nat.eq_of_beq_eq_true kl)
    have ml' : (m &&& p == 0) = true := by simp [ml]
    rw [if_pos kl, if_pos ml']
    exact coversAffineRefl _
  · rw [if_neg kl]
    by_cases kr : k &&& q == 0
    · have mr := fitsBelow mono (Nat.eq_of_beq_eq_true kr)
      have mr' : (m &&& q == 0) = true := by simp [mr]
      have ml : ¬ (m &&& p == 0) = true := by
        intro hl
        have both : m &&& (p ||| q) = 0 := by
          rw [Nat.and_or_distrib_left, Nat.eq_of_beq_eq_true hl,mr,Nat.zero_or]
        rw [partitionJoin (belowSmallCut hp), belowMeetEq (belowSmallCut hm)] at both
        exact hm0 both
      rw [if_pos kr, if_neg ml, if_pos mr']
      exact coversAffineRefl _
    · rw [if_neg kr]
      simp only [coversAffine, subsetComplete (belowRefl _), Bool.true_and]
      exact subsetComplete (by
        intro i hi
        simp [minusBits] at hi)

private theorem effectOfGate {g z : Nat} {s : UnsafeGroup} (ug : g &&& fixedNegative ≠ 0)
    {m : Nat} (hm0 : m ≠ 0) (hm : m ≤ fixedNegative)
    (hmono : BelowBits m (g &&& fixedNegative))
    (cutCheck : coversCuts m s.effects = true)
    (h : GateFrom (fixedInputs ++ [g]) z) (hz : z &&& fixedNegative = 0) :
    ∃ e ∈ s.effects, BelowBits (z &&& fixedTarget) (applyAffine g e) := by
  obtain ⟨p,hp,hle⟩ := safeAffine ug h hz
  have hh := List.all_eq_true.mp cutCheck p (List.mem_range.mpr hp)
  obtain ⟨e,he,hdom⟩ := List.any_eq_true.mp hh
  have down := affineMonotone (affineAtMono hmono hm0 hm (Nat.le_of_lt_succ hp)) g
  exact ⟨e,he,belowTrans (belowTrans hle down) (affineMonotone hdom g)⟩

private theorem joinedAffine (g : Nat) (a b c : Affine) :
    applyAffine g a ||| applyAffine g b ||| applyAffine g c =
      (a.1 ||| b.1 ||| c.1) ||| (g &&& (a.2 ||| b.2 ||| c.2)) := by
  simp only [applyAffine, Nat.and_or_distrib_left]
  ac_rfl

private theorem firstCandidate {g : Nat} (h : GateFrom fixedInputs g) :
    let k := g &&& fixedNegative
    let outside := minusBits fixedNegative k
    ∃ p < fixedNegative + 1, BelowBits p outside ∧
      BelowBits g (boundary p &&& boundary (minusBits outside p)) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  let k := (l &&& r) &&& fixedNegative
  let outside := minusBits fixedNegative k
  let p := l &&& outside
  change ∃ p0 < fixedNegative + 1, BelowBits p0 outside ∧
    BelowBits (l &&& r) (boundary p0 &&& boundary (minusBits outside p0))
  have noOutside : (l &&& r) &&& outside = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [outside,k,minusBits,Nat.testBit_and,Nat.testBit_xor]
    cases l.testBit i <;> cases r.testBit i <;> cases fixedNegative.testBit i <;> simp
  have parts := minusPartition noOutside
  have outLe : outside ≤ fixedNegative := Nat.and_le_left
  have pLe : p ≤ outside := Nat.and_le_right
  have p'Le : minusBits outside p ≤ outside := Nat.and_le_left
  have pb : p < fixedNegative + 1 := Nat.lt_succ_of_le (Nat.le_trans pLe outLe)
  have p'b : minusBits outside p < fixedNegative + 1 := Nat.lt_succ_of_le (Nat.le_trans p'Le outLe)
  refine ⟨p,pb,meetBelowR l outside,?_⟩
  rw [boundaryEq pb,boundaryEq p'b,Nat.and_comm l r]
  exact meetBelow (sideMax hr parts.2) (sideMax hl parts.1)

theorem oneUnsafeFourImpossible {g a b c : Nat}
    (hg : GateFrom fixedInputs g) (hu : g &&& fixedNegative ≠ 0)
    (ha : GateFrom (fixedInputs ++ [g]) a) (hb : GateFrom (fixedInputs ++ [g]) b)
    (hc : GateFrom (fixedInputs ++ [g]) c) (hout : a ||| b ||| c = fixedTarget) : False := by
  have ht := congrArg (fun x : Nat => x &&& fixedNegative) hout
  simp only [Nat.and_or_distrib_right,show fixedTarget &&& fixedNegative = 0 by decide,Nat.or_eq_zero_iff] at ht
  obtain ⟨⟨sa,sb⟩,sc⟩ := ht
  obtain ⟨s,hs,hm⟩ := allUnsafeShapes hu (Nat.lt_succ_of_le Nat.and_le_right)
  have checked := List.all_eq_true.mp allUnsafeGroups s hs
  obtain ⟨leftCheck,keys⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨needs,mchecked⟩ := Bool.and_eq_true_iff.mp leftCheck
  obtain ⟨chooseMin,first⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp keys _ hm)
  obtain ⟨m,hmMin,hmono⟩ := List.any_eq_true.mp chooseMin
  obtain ⟨mbounds,cuts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mchecked _ hmMin)
  have ⟨m0, mN⟩ : m ≠ 0 ∧ m ≤ fixedNegative := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] using mbounds
  obtain ⟨ea,ha',da⟩ := effectOfGate hu m0 mN (subsetSound hmono) cuts ha sa
  obtain ⟨eb,hb',db⟩ := effectOfGate hu m0 mN (subsetSound hmono) cuts hb sb
  obtain ⟨ec,hc',dc⟩ := effectOfGate hu m0 mN (subsetSound hmono) cuts hc sc
  have hall := belowJoin (belowJoin da db) dc
  have filt : (a &&& fixedTarget) ||| (b &&& fixedTarget) ||| (c &&& fixedTarget) = fixedTarget := by
    rw [← Nat.and_or_distrib_right,← Nat.and_or_distrib_right,hout,Nat.and_self]
  rw [filt,joinedAffine] at hall
  have miss : BelowBits (tripleMissing ea eb ec) (g &&& (ea.2 ||| eb.2 ||| ec.2)) := by
    intro i hi
    have hh := hall i ((missBelowL _ _) i hi)
    simp only [tripleMissing,minusBits,Nat.testBit_and,Nat.testBit_xor] at hi
    rw [Nat.testBit_or] at hh
    cases hb : (ea.1 ||| eb.1 ||| ec.1).testBit i <;> simp_all
  have nn := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp needs ea ha') eb hb') ec hc'
  have tests : s.needed.any (fun m => subsetMask m (tripleMissing ea eb ec)) = true := by
    simpa only [subsetComplete (belowTrans miss (meetBelowR _ _)), Bool.not_true, Bool.false_or] using nn
  obtain ⟨m,hm',hmC⟩ := List.any_eq_true.mp tests
  have mg := belowTrans (subsetSound hmC) (belowTrans miss (meetBelowL _ _))
  obtain ⟨p,hp,ho,dominates⟩ := firstCandidate hg
  have hn : s.needed.isEmpty = false := by
    cases hv : s.needed with
    | nil => simp [hv] at hm'
    | cons h t => rfl
  simp only [excludesFirst, hn, Bool.false_eq_true, if_false] at first
  have pp := List.all_eq_true.mp first p (List.mem_range.mpr hp)
  have kg := meetBelowL g fixedNegative
  have allNo : s.needed.all (fun m =>
      !subsetMask m (boundary p &&& boundary (minusBits (minusBits fixedNegative (g &&& fixedNegative)) p))) = true := by
    simpa only [subsetComplete ho,subsetComplete (belowTrans kg dominates),
      Bool.not_true,Bool.false_or] using pp
  have hNo := List.all_eq_true.mp allNo m hm'
  simp only [subsetComplete (belowTrans mg dominates), Bool.not_true, Bool.false_eq_true] at hNo

def OneSafeNumeric : Prop :=
  ∀ u0 u1 u2 a : Nat,
    GateFrom fixedInputs u0 → GateFrom (fixedInputs ++ [u0]) u1 →
    GateFrom (fixedInputs ++ [u0,u1]) u2 →
    u0 &&& fixedNegative ≠ 0 → u1 &&& fixedNegative ≠ 0 → u2 &&& fixedNegative ≠ 0 →
    GateFrom (fixedInputs ++ [u0,u1,u2]) a → a = fixedTarget → False

def TwoSafeNumeric : Prop :=
  ∀ u0 u1 a b : Nat,
    GateFrom fixedInputs u0 → GateFrom (fixedInputs ++ [u0]) u1 →
    u0 &&& fixedNegative ≠ 0 → u1 &&& fixedNegative ≠ 0 →
    GateFrom (fixedInputs ++ [u0,u1]) a → GateFrom (fixedInputs ++ [u0,u1]) b →
    a ||| b = fixedTarget → False

def nonSafeWires : List (Bool × Nat) → List Nat
  | [] => []
  | (safe,word) :: rest => (if safe then [] else [word]) ++ nonSafeWires rest

private theorem orFromAppend {xs ys : List Nat} {x y : Nat}
    (hx : OrFrom xs x) (hy : OrFrom ys y) : OrFrom (xs ++ ys) (x ||| y) := by
  induction hx with
  | nil => simpa only [List.nil_append, Nat.zero_or] using hy
  | skip _ ih => exact .skip ih
  | take _ ih => simpa only [List.cons_append, Nat.or_assoc] using OrFrom.take ih

private theorem gateFromExtend {xs : List Nat} {g : Nat}
    (h : GateFrom xs g) (more : List Nat) : GateFrom (xs ++ more) g := by
  obtain ⟨l,r,hl,hr,he⟩ := h
  have zero := zeroOrFrom more
  have l' : OrFrom (xs ++ more) l := by
    simpa only [Nat.or_zero] using orFromAppend hl zero
  have r' : OrFrom (xs ++ more) r := by
    simpa only [Nat.or_zero] using orFromAppend hr zero
  exact ⟨l,r,l',r',he⟩

private theorem pickWire (on : Bool) (v tail : Nat) {xs : List Nat} (h : OrFrom xs tail) :
    OrFrom (v :: xs) (chosen on v ||| tail) := by
  cases on
  · simpa [chosen] using OrFrom.skip (w := v) h
  · exact OrFrom.take h

private theorem pickUnsafe (safe on : Bool) (v tail : Nat) {ys : List (Bool × Nat)}
    (h : (safe && on) = false) (ht : OrFrom (nonSafeWires ys) tail) :
    OrFrom (nonSafeWires ((safe,v) :: ys)) (chosen on v ||| tail) := by
  cases safe
  · exact pickWire on v tail ht
  · have ho : on = false := by simpa using h
    simpa only [nonSafeWires, if_true, List.nil_append, ho, chosen, Bool.false_eq_true, if_false, Nat.zero_or] using ht

theorem nonSafeWiresSublist (ys : List (Bool × Nat)) : List.Sublist (nonSafeWires ys) (ys.map Prod.snd) := by
  induction ys with
  | nil => exact .slnil
  | cons item rest ih =>
    obtain ⟨safe,v⟩ := item
    cases safe
    · exact .cons_cons v ih
    · exact .cons v ih

theorem dispatchNumeric (one : OneSafeNumeric) (two : TwoSafeNumeric)
    (g0 g1 g2 g3 : Nat) (z0 z1 z2 z3 : Bool)
    (g0From : GateFrom fixedInputs g0)
    (g1From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0)]) g1)
    (g2From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1)]) g2)
    (g3From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1), (z2,g2)]) g3)
    (u0 : z0 = false → g0 &&& fixedNegative ≠ 0)
    (u1 : z1 = false → g1 &&& fixedNegative ≠ 0)
    (u2 : z2 = false → g2 &&& fixedNegative ≠ 0)
    (u3 : z3 = false → g3 &&& fixedNegative ≠ 0)
    (whole : chosen z0 g0 ||| chosen z1 g1 ||| chosen z2 g2 ||| chosen z3 g3 = fixedTarget) : False := by
  cases z0 <;> cases z1 <;> cases z2 <;> cases z3
  all_goals simp only [nonSafeWires, chosen, Bool.false_eq_true, if_false, if_true,
    List.nil_append, List.cons_append, List.append_nil, Nat.zero_or, Nat.or_zero] at g1From g2From g3From whole
  · exact (by decide : 0 ≠ fixedTarget) whole
  · skip
    have moved3 : GateFrom (fixedInputs ++ [g0, g1, g2]) g3 := g3From
    exact one g0 g1 g2 g3 g0From g1From g2From (u0 rfl) (u1 rfl) (u2 rfl) moved3 whole
  · skip
    have moved2 : GateFrom (fixedInputs ++ [g0, g1, g3]) g2 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g2From [g3]
    exact one g0 g1 g3 g2 g0From g1From g3From (u0 rfl) (u1 rfl) (u3 rfl) moved2 whole
  · skip
    have moved2 : GateFrom (fixedInputs ++ [g0, g1]) g2 := g2From
    have moved3 : GateFrom (fixedInputs ++ [g0, g1]) g3 := g3From
    exact two g0 g1 g2 g3 g0From g1From (u0 rfl) (u1 rfl) moved2 moved3 whole
  · skip
    have moved1 : GateFrom (fixedInputs ++ [g0, g2, g3]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g2, g3]
    exact one g0 g2 g3 g1 g0From g2From g3From (u0 rfl) (u2 rfl) (u3 rfl) moved1 whole
  · skip
    have moved1 : GateFrom (fixedInputs ++ [g0, g2]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g2]
    have moved3 : GateFrom (fixedInputs ++ [g0, g2]) g3 := g3From
    exact two g0 g2 g1 g3 g0From g2From (u0 rfl) (u2 rfl) moved1 moved3 whole
  · skip
    have moved1 : GateFrom (fixedInputs ++ [g0, g3]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g3]
    have moved2 : GateFrom (fixedInputs ++ [g0, g3]) g2 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g2From [g3]
    exact two g0 g3 g1 g2 g0From g3From (u0 rfl) (u3 rfl) moved1 moved2 whole
  · skip
    have moved1 : GateFrom (fixedInputs ++ [g0]) g1 := g1From
    have moved2 : GateFrom (fixedInputs ++ [g0]) g2 := g2From
    have moved3 : GateFrom (fixedInputs ++ [g0]) g3 := g3From
    exact oneUnsafeFourImpossible g0From (u0 rfl) moved1 moved2 moved3 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g1, g2, g3]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g1, g2, g3]
    exact one g1 g2 g3 g0 g1From g2From g3From (u1 rfl) (u2 rfl) (u3 rfl) moved0 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g1, g2]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g1, g2]
    have moved3 : GateFrom (fixedInputs ++ [g1, g2]) g3 := g3From
    exact two g1 g2 g0 g3 g1From g2From (u1 rfl) (u2 rfl) moved0 moved3 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g1, g3]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g1, g3]
    have moved2 : GateFrom (fixedInputs ++ [g1, g3]) g2 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g2From [g3]
    exact two g1 g3 g0 g2 g1From g3From (u1 rfl) (u3 rfl) moved0 moved2 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g1]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g1]
    have moved2 : GateFrom (fixedInputs ++ [g1]) g2 := g2From
    have moved3 : GateFrom (fixedInputs ++ [g1]) g3 := g3From
    exact oneUnsafeFourImpossible g1From (u1 rfl) moved0 moved2 moved3 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g2, g3]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g2, g3]
    have moved1 : GateFrom (fixedInputs ++ [g2, g3]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g2, g3]
    exact two g2 g3 g0 g1 g2From g3From (u2 rfl) (u3 rfl) moved0 moved1 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g2]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g2]
    have moved1 : GateFrom (fixedInputs ++ [g2]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g2]
    have moved3 : GateFrom (fixedInputs ++ [g2]) g3 := g3From
    exact oneUnsafeFourImpossible g2From (u2 rfl) moved0 moved1 moved3 whole
  · skip
    have moved0 : GateFrom (fixedInputs ++ [g3]) g0 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g0From [g3]
    have moved1 : GateFrom (fixedInputs ++ [g3]) g1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g1From [g3]
    have moved2 : GateFrom (fixedInputs ++ [g3]) g2 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        gateFromExtend g2From [g3]
    exact oneUnsafeFourImpossible g3From (u3 rfl) moved0 moved1 moved2 whole
  · skip
    have moved0 : GateFrom fixedInputs g0 := g0From
    have moved1 : GateFrom fixedInputs g1 := g1From
    have moved2 : GateFrom fixedInputs g2 := g2From
    have moved3 : GateFrom fixedInputs g3 := g3From
    exact allSafeFourImpossible moved0 moved1 moved2 moved3 whole

end PEqualNP.Outside.L_meta_139077_aux.Semantic

namespace PEqualNP.Outside.L_meta_139077_aux
open Semantic
private theorem chosenBit (s : Bool) (x i : Nat) :
    (chosen s x).testBit i = (s && x.testBit i) := by
  cases s <;> simp [chosen]

private def gatedColumns (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) (cs : List Bool) : Bool :=
  ((p0 && cs[0]!) || (p1 && cs[1]!) || (p2 && cs[2]!) ||
    (p3 && cs[3]!) || (p4 && cs[4]!) || (p5 && cs[5]!) ||
    (p6 && cs[6]!) || (p7 && cs[7]!))

private theorem smallChosen (s : Bool) {x n : Nat} (hx : x < 2 ^ n) :
    chosen s x < 2 ^ n := by
  cases s
  · exact Nat.two_pow_pos _
  · exact hx

private theorem orFromSmall {ws : List Nat} {g n : Nat} (hg : OrFrom ws g)
    (h : ∀ x ∈ ws, x < 2 ^ n) : g < 2 ^ n := by
  induction hg with
  | nil => exact Nat.two_pow_pos _
  | skip _ ih => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | take _ ih =>
    exact Nat.or_lt_two_pow (h _ (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private def bareMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) : Nat :=
  chosen p0 12842613 ||| chosen p1 17284687 ||| chosen p2 37490314 ||| chosen p3 71883283 ||| chosen p4 135359532 ||| chosen p5 274886704 ||| chosen p6 528712000 ||| chosen p7 536609152

private def columnsAt (i : Nat) : List Bool :=
  [(12842613 : Nat).testBit i, (17284687 : Nat).testBit i, (37490314 : Nat).testBit i, (71883283 : Nat).testBit i, (135359532 : Nat).testBit i, (274886704 : Nat).testBit i, (528712000 : Nat).testBit i, (536609152 : Nat).testBit i]
private theorem bareBit (i : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    (bareMask p0 p1 p2 p3 p4 p5 p6 p7).testBit i = gatedColumns p0 p1 p2 p3 p4 p5 p6 p7 (columnsAt i) := by
  simp only [bareMask, Nat.testBit_or, chosenBit]
  rfl

private theorem bareFrom (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) : OrFrom fixedInputs (bareMask p0 p1 p2 p3 p4 p5 p6 p7) := by
  simpa only [fixedInputs,bareMask,Nat.or_assoc,Nat.or_zero] using
    (pickWire p0 12842613 _ (pickWire p1 17284687 _ (pickWire p2 37490314 _ (pickWire p3 71883283 _ (pickWire p4 135359532 _ (pickWire p5 274886704 _ (pickWire p6 528712000 _ (pickWire p7 536609152 _ .nil))))))))

private theorem fixedInputSmall (x : Nat) (hx : x ∈ fixedInputs) : x < 2 ^ 29 := by
  have h : fixedInputs.all (fun y => decide (y < 2 ^ 29)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem exactChosenMask (x : Nat) (hx : x < 2 ^ 29)
    (h0 : x.testBit 0 = false)
    (h1 : x.testBit 1 = false)
    (h2 : x.testBit 2 = false)
    (h3 : x.testBit 3 = false)
    (h4 : x.testBit 4 = false)
    (h5 : x.testBit 5 = false)
    (h6 : x.testBit 6 = false)
    (h7 : x.testBit 7 = false)
    (h8 : x.testBit 8 = false)
    (h9 : x.testBit 9 = true)
    (h10 : x.testBit 10 = true)
    (h11 : x.testBit 11 = true)
    (h12 : x.testBit 12 = true)
    (h13 : x.testBit 13 = true)
    (h14 : x.testBit 14 = true)
    (h15 : x.testBit 15 = true)
    (h16 : x.testBit 16 = true)
    (h17 : x.testBit 17 = true)
    (h18 : x.testBit 18 = true)
    (h19 : x.testBit 19 = true)
    (h20 : x.testBit 20 = true)
    (h21 : x.testBit 21 = true)
    (h22 : x.testBit 22 = true)
    (h23 : x.testBit 23 = true)
    (h24 : x.testBit 24 = true)
    (h25 : x.testBit 25 = true)
    (h26 : x.testBit 26 = true)
    (h27 : x.testBit 27 = true)
    (h28 : x.testBit 28 = true)
    : x = fixedTarget := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 29
  · interval_cases i <;> assumption
  · have sameBound : 2 ^ 29 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx sameBound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : fixedTarget < 2 ^ 29) sameBound)]

private theorem cols0 : columnsAt 0 = [true, true, false, true, false, false, false, false] := rfl
private theorem cols1 : columnsAt 1 = [false, true, true, true, false, false, false, false] := rfl
private theorem cols2 : columnsAt 2 = [true, true, false, false, true, false, false, false] := rfl
private theorem cols3 : columnsAt 3 = [false, true, true, false, true, false, false, false] := rfl
private theorem cols4 : columnsAt 4 = [true, false, false, true, false, true, false, false] := rfl
private theorem cols5 : columnsAt 5 = [true, false, false, false, true, true, false, false] := rfl
private theorem cols6 : columnsAt 6 = [true, true, false, false, false, false, true, false] := rfl
private theorem cols7 : columnsAt 7 = [false, false, true, false, false, false, false, true] := rfl
private theorem cols8 : columnsAt 8 = [false, false, false, false, false, false, true, true] := rfl
private theorem cols9 : columnsAt 9 = [true, true, true, true, false, false, false, false] := rfl
private theorem cols10 : columnsAt 10 = [true, true, true, false, true, false, false, false] := rfl
private theorem cols11 : columnsAt 11 = [false, true, true, true, true, false, false, false] := rfl
private theorem cols12 : columnsAt 12 = [true, true, false, true, false, true, false, false] := rfl
private theorem cols13 : columnsAt 13 = [true, true, false, false, true, true, false, false] := rfl
private theorem cols14 : columnsAt 14 = [true, false, false, true, true, true, false, false] := rfl
private theorem cols15 : columnsAt 15 = [true, true, false, true, false, false, true, false] := rfl
private theorem cols16 : columnsAt 16 = [true, true, false, false, true, false, true, false] := rfl
private theorem cols17 : columnsAt 17 = [true, true, false, false, false, true, true, false] := rfl
private theorem cols18 : columnsAt 18 = [false, true, true, false, false, false, false, true] := rfl
private theorem cols19 : columnsAt 19 = [false, false, true, true, false, false, false, true] := rfl
private theorem cols20 : columnsAt 20 = [false, false, true, false, true, false, false, true] := rfl
private theorem cols21 : columnsAt 21 = [false, false, true, false, false, true, false, true] := rfl
private theorem cols22 : columnsAt 22 = [true, false, false, true, false, true, false, true] := rfl
private theorem cols23 : columnsAt 23 = [true, false, false, false, false, false, true, true] := rfl
private theorem cols24 : columnsAt 24 = [false, true, false, false, false, false, true, true] := rfl
private theorem cols25 : columnsAt 25 = [false, false, true, false, false, false, true, true] := rfl
private theorem cols26 : columnsAt 26 = [false, false, false, true, false, false, true, true] := rfl
private theorem cols27 : columnsAt 27 = [false, false, false, false, true, false, true, true] := rfl
private theorem cols28 : columnsAt 28 = [false, false, false, false, false, true, true, true] := rfl

private theorem negativeBitFalse {g i : Nat}
    (h : g &&& fixedNegative = 0) (sign : fixedNegative.testBit i = true) :
    g.testBit i = false := by
  have eq := congrArg (fun x : Nat => x.testBit i) h
  simpa only [Nat.testBit_and,sign,Bool.and_true,Nat.zero_testBit] using eq

private theorem outputBitOfWorld {p : GateFlags} {i g0 g1 g2 g3 : Nat}
    {w : List Nat} {z0 z1 z2 z3 b : Bool}
    (row : (g0.testBit i,g1.testBit i,g2.testBit i,g3.testBit i) = worldGates p w)
    (h : normalWorld p w z0 z1 z2 z3 = b) :
    (chosen z0 g0 ||| chosen z1 g1 ||| chosen z2 g2 ||| chosen z3 g3).testBit i = b := by
  unfold normalWorld at h
  rw [← row] at h
  simpa only [Nat.testBit_or,chosenBit,output4] using h

theorem normalizedImpossibleOfNumeric (one : OneSafeNumeric) (two : TwoSafeNumeric) :
    NormalizedContradiction4 := by
  intro l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7 r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7 l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7 l1g0 r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7 r1g0 l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7 l2g0 l2g1 r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7 r2g0 r2g1 l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7 l3g0 l3g1 l3g2 r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7 r3g0 r3g1 r3g2 z0 z1 z2 z3 depl1_0 depr1_0 depl2_0 depr2_0 depl2_1 depr2_1 depl3_0 depr3_0 depl3_1 depr3_1 depl3_2 depr3_2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 safe0 safe1 safe2 safe3
  let p : GateFlags := ⟨[l0v0, l0v1, l0v2, l0v3, l0v4, l0v5, l0v6, l0v7], [r0v0, r0v1, r0v2, r0v3, r0v4, r0v5, r0v6, r0v7], [l1v0, l1v1, l1v2, l1v3, l1v4, l1v5, l1v6, l1v7], [r1v0, r1v1, r1v2, r1v3, r1v4, r1v5, r1v6, r1v7], [l2v0, l2v1, l2v2, l2v3, l2v4, l2v5, l2v6, l2v7], [r2v0, r2v1, r2v2, r2v3, r2v4, r2v5, r2v6, r2v7], [l3v0, l3v1, l3v2, l3v3, l3v4, l3v5, l3v6, l3v7], [r3v0, r3v1, r3v2, r3v3, r3v4, r3v5, r3v6, r3v7], l1g0, r1g0, l2g0, l2g1, r2g0, r2g1, l3g0, l3g1, l3g2, r3g0, r3g1, r3g2⟩
  let l0Base := bareMask l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7
  let l0Mask := l0Base
  have l0From : OrFrom fixedInputs l0Mask := bareFrom l0v0 l0v1 l0v2 l0v3 l0v4 l0v5 l0v6 l0v7
  let r0Base := bareMask r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7
  let r0Mask := r0Base
  have r0From : OrFrom fixedInputs r0Mask := bareFrom r0v0 r0v1 r0v2 r0v3 r0v4 r0v5 r0v6 r0v7
  let g0 := l0Mask &&& r0Mask
  have g0From : GateFrom fixedInputs g0 := ⟨l0Mask, r0Mask, l0From, r0From, rfl⟩
  have g0Small : g0 < 2 ^ 29 := Nat.and_lt_two_pow l0Mask (orFromSmall r0From fixedInputSmall)
  let l1Base := bareMask l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7
  let l1Mask := l1Base ||| chosen l1g0 g0
  have l1From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0)]) l1Mask := by
    simpa only [l1Mask, l1Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom l1v0 l1v1 l1v2 l1v3 l1v4 l1v5 l1v6 l1v7) (pickUnsafe z0 l1g0 g0 _ (ys := []) depl1_0 (.nil : OrFrom (nonSafeWires []) 0))
  let r1Base := bareMask r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7
  let r1Mask := r1Base ||| chosen r1g0 g0
  have r1From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0)]) r1Mask := by
    simpa only [r1Mask, r1Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom r1v0 r1v1 r1v2 r1v3 r1v4 r1v5 r1v6 r1v7) (pickUnsafe z0 r1g0 g0 _ (ys := []) depr1_0 (.nil : OrFrom (nonSafeWires []) 0))
  let g1 := l1Mask &&& r1Mask
  have g1From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0)]) g1 := ⟨l1Mask, r1Mask, l1From, r1From, rfl⟩
  have wires1Small : ∀ x ∈ (fixedInputs ++ nonSafeWires [(z0,g0)]), x < 2 ^ 29 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fixedInputSmall x hx
    · have hList := nonSafeWiresSublist [(z0,g0)]
      have hx' := hList.subset hx
      change x ∈ [g0] at hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl
      · exact g0Small
  have g1Small : g1 < 2 ^ 29 := Nat.and_lt_two_pow l1Mask (orFromSmall r1From wires1Small)
  let l2Base := bareMask l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7
  let l2Mask := l2Base ||| chosen l2g0 g0 ||| chosen l2g1 g1
  have l2From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1)]) l2Mask := by
    simpa only [l2Mask, l2Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom l2v0 l2v1 l2v2 l2v3 l2v4 l2v5 l2v6 l2v7) (pickUnsafe z0 l2g0 g0 _ (ys := [(z1,g1)]) depl2_0 (pickUnsafe z1 l2g1 g1 _ (ys := []) depl2_1 (.nil : OrFrom (nonSafeWires []) 0)))
  let r2Base := bareMask r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7
  let r2Mask := r2Base ||| chosen r2g0 g0 ||| chosen r2g1 g1
  have r2From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1)]) r2Mask := by
    simpa only [r2Mask, r2Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom r2v0 r2v1 r2v2 r2v3 r2v4 r2v5 r2v6 r2v7) (pickUnsafe z0 r2g0 g0 _ (ys := [(z1,g1)]) depr2_0 (pickUnsafe z1 r2g1 g1 _ (ys := []) depr2_1 (.nil : OrFrom (nonSafeWires []) 0)))
  let g2 := l2Mask &&& r2Mask
  have g2From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1)]) g2 := ⟨l2Mask, r2Mask, l2From, r2From, rfl⟩
  have wires2Small : ∀ x ∈ (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1)]), x < 2 ^ 29 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fixedInputSmall x hx
    · have hList := nonSafeWiresSublist [(z0,g0), (z1,g1)]
      have hx' := hList.subset hx
      change x ∈ [g0, g1] at hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact g0Small
      · exact g1Small
  have g2Small : g2 < 2 ^ 29 := Nat.and_lt_two_pow l2Mask (orFromSmall r2From wires2Small)
  let l3Base := bareMask l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7
  let l3Mask := l3Base ||| chosen l3g0 g0 ||| chosen l3g1 g1 ||| chosen l3g2 g2
  have l3From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1), (z2,g2)]) l3Mask := by
    simpa only [l3Mask, l3Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom l3v0 l3v1 l3v2 l3v3 l3v4 l3v5 l3v6 l3v7) (pickUnsafe z0 l3g0 g0 _ (ys := [(z1,g1), (z2,g2)]) depl3_0 (pickUnsafe z1 l3g1 g1 _ (ys := [(z2,g2)]) depl3_1 (pickUnsafe z2 l3g2 g2 _ (ys := []) depl3_2 (.nil : OrFrom (nonSafeWires []) 0))))
  let r3Base := bareMask r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7
  let r3Mask := r3Base ||| chosen r3g0 g0 ||| chosen r3g1 g1 ||| chosen r3g2 g2
  have r3From : OrFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1), (z2,g2)]) r3Mask := by
    simpa only [r3Mask, r3Base, Nat.or_assoc, Nat.or_zero] using
      orFromAppend (bareFrom r3v0 r3v1 r3v2 r3v3 r3v4 r3v5 r3v6 r3v7) (pickUnsafe z0 r3g0 g0 _ (ys := [(z1,g1), (z2,g2)]) depr3_0 (pickUnsafe z1 r3g1 g1 _ (ys := [(z2,g2)]) depr3_1 (pickUnsafe z2 r3g2 g2 _ (ys := []) depr3_2 (.nil : OrFrom (nonSafeWires []) 0))))
  let g3 := l3Mask &&& r3Mask
  have g3From : GateFrom (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1), (z2,g2)]) g3 := ⟨l3Mask, r3Mask, l3From, r3From, rfl⟩
  have wires3Small : ∀ x ∈ (fixedInputs ++ nonSafeWires [(z0,g0), (z1,g1), (z2,g2)]), x < 2 ^ 29 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fixedInputSmall x hx
    · have hList := nonSafeWiresSublist [(z0,g0), (z1,g1), (z2,g2)]
      have hx' := hList.subset hx
      change x ∈ [g0, g1, g2] at hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact g0Small
      · exact g1Small
      · exact g2Small
  have g3Small : g3 < 2 ^ 29 := Nat.and_lt_two_pow l3Mask (orFromSmall r3From wires3Small)
  let full := chosen z0 g0 ||| chosen z1 g1 ||| chosen z2 g2 ||| chosen z3 g3
  have fsmall : full < 2 ^ 29 := Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (smallChosen z0 g0Small) (smallChosen z1 g1Small))
    (smallChosen z2 g2Small)) (smallChosen z3 g3Small)
  have row0 : (g0.testBit 0, g1.testBit 0, g2.testBit 0, g3.testBit 0) = worldGates p [0, 1, 3] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols0,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e0 : full.testBit 0 = false :=
    outputBitOfWorld row0 (show normalWorld p [0, 1, 3] z0 z1 z2 z3 = false from h0)
  have row1 : (g0.testBit 1, g1.testBit 1, g2.testBit 1, g3.testBit 1) = worldGates p [1, 2, 3] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols1,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e1 : full.testBit 1 = false :=
    outputBitOfWorld row1 (show normalWorld p [1, 2, 3] z0 z1 z2 z3 = false from h1)
  have row2 : (g0.testBit 2, g1.testBit 2, g2.testBit 2, g3.testBit 2) = worldGates p [0, 1, 4] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols2,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e2 : full.testBit 2 = false :=
    outputBitOfWorld row2 (show normalWorld p [0, 1, 4] z0 z1 z2 z3 = false from h2)
  have row3 : (g0.testBit 3, g1.testBit 3, g2.testBit 3, g3.testBit 3) = worldGates p [1, 2, 4] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols3,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e3 : full.testBit 3 = false :=
    outputBitOfWorld row3 (show normalWorld p [1, 2, 4] z0 z1 z2 z3 = false from h3)
  have row4 : (g0.testBit 4, g1.testBit 4, g2.testBit 4, g3.testBit 4) = worldGates p [0, 3, 5] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols4,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e4 : full.testBit 4 = false :=
    outputBitOfWorld row4 (show normalWorld p [0, 3, 5] z0 z1 z2 z3 = false from h4)
  have row5 : (g0.testBit 5, g1.testBit 5, g2.testBit 5, g3.testBit 5) = worldGates p [0, 4, 5] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols5,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e5 : full.testBit 5 = false :=
    outputBitOfWorld row5 (show normalWorld p [0, 4, 5] z0 z1 z2 z3 = false from h5)
  have row6 : (g0.testBit 6, g1.testBit 6, g2.testBit 6, g3.testBit 6) = worldGates p [0, 1, 6] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols6,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e6 : full.testBit 6 = false :=
    outputBitOfWorld row6 (show normalWorld p [0, 1, 6] z0 z1 z2 z3 = false from h6)
  have row7 : (g0.testBit 7, g1.testBit 7, g2.testBit 7, g3.testBit 7) = worldGates p [2, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols7,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e7 : full.testBit 7 = false :=
    outputBitOfWorld row7 (show normalWorld p [2, 7] z0 z1 z2 z3 = false from h7)
  have row8 : (g0.testBit 8, g1.testBit 8, g2.testBit 8, g3.testBit 8) = worldGates p [6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols8,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e8 : full.testBit 8 = false :=
    outputBitOfWorld row8 (show normalWorld p [6, 7] z0 z1 z2 z3 = false from h8)
  have row9 : (g0.testBit 9, g1.testBit 9, g2.testBit 9, g3.testBit 9) = worldGates p [0, 1, 2, 3] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols9,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e9 : full.testBit 9 = true :=
    outputBitOfWorld row9 (show normalWorld p [0, 1, 2, 3] z0 z1 z2 z3 = true from h9)
  have row10 : (g0.testBit 10, g1.testBit 10, g2.testBit 10, g3.testBit 10) = worldGates p [0, 1, 2, 4] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols10,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e10 : full.testBit 10 = true :=
    outputBitOfWorld row10 (show normalWorld p [0, 1, 2, 4] z0 z1 z2 z3 = true from h10)
  have row11 : (g0.testBit 11, g1.testBit 11, g2.testBit 11, g3.testBit 11) = worldGates p [1, 2, 3, 4] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols11,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e11 : full.testBit 11 = true :=
    outputBitOfWorld row11 (show normalWorld p [1, 2, 3, 4] z0 z1 z2 z3 = true from h11)
  have row12 : (g0.testBit 12, g1.testBit 12, g2.testBit 12, g3.testBit 12) = worldGates p [0, 1, 3, 5] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols12,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e12 : full.testBit 12 = true :=
    outputBitOfWorld row12 (show normalWorld p [0, 1, 3, 5] z0 z1 z2 z3 = true from h12)
  have row13 : (g0.testBit 13, g1.testBit 13, g2.testBit 13, g3.testBit 13) = worldGates p [0, 1, 4, 5] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols13,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e13 : full.testBit 13 = true :=
    outputBitOfWorld row13 (show normalWorld p [0, 1, 4, 5] z0 z1 z2 z3 = true from h13)
  have row14 : (g0.testBit 14, g1.testBit 14, g2.testBit 14, g3.testBit 14) = worldGates p [0, 3, 4, 5] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols14,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e14 : full.testBit 14 = true :=
    outputBitOfWorld row14 (show normalWorld p [0, 3, 4, 5] z0 z1 z2 z3 = true from h14)
  have row15 : (g0.testBit 15, g1.testBit 15, g2.testBit 15, g3.testBit 15) = worldGates p [0, 1, 3, 6] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols15,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e15 : full.testBit 15 = true :=
    outputBitOfWorld row15 (show normalWorld p [0, 1, 3, 6] z0 z1 z2 z3 = true from h15)
  have row16 : (g0.testBit 16, g1.testBit 16, g2.testBit 16, g3.testBit 16) = worldGates p [0, 1, 4, 6] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols16,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e16 : full.testBit 16 = true :=
    outputBitOfWorld row16 (show normalWorld p [0, 1, 4, 6] z0 z1 z2 z3 = true from h16)
  have row17 : (g0.testBit 17, g1.testBit 17, g2.testBit 17, g3.testBit 17) = worldGates p [0, 1, 5, 6] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols17,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e17 : full.testBit 17 = true :=
    outputBitOfWorld row17 (show normalWorld p [0, 1, 5, 6] z0 z1 z2 z3 = true from h17)
  have row18 : (g0.testBit 18, g1.testBit 18, g2.testBit 18, g3.testBit 18) = worldGates p [1, 2, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols18,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e18 : full.testBit 18 = true :=
    outputBitOfWorld row18 (show normalWorld p [1, 2, 7] z0 z1 z2 z3 = true from h18)
  have row19 : (g0.testBit 19, g1.testBit 19, g2.testBit 19, g3.testBit 19) = worldGates p [2, 3, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols19,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e19 : full.testBit 19 = true :=
    outputBitOfWorld row19 (show normalWorld p [2, 3, 7] z0 z1 z2 z3 = true from h19)
  have row20 : (g0.testBit 20, g1.testBit 20, g2.testBit 20, g3.testBit 20) = worldGates p [2, 4, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols20,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e20 : full.testBit 20 = true :=
    outputBitOfWorld row20 (show normalWorld p [2, 4, 7] z0 z1 z2 z3 = true from h20)
  have row21 : (g0.testBit 21, g1.testBit 21, g2.testBit 21, g3.testBit 21) = worldGates p [2, 5, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols21,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e21 : full.testBit 21 = true :=
    outputBitOfWorld row21 (show normalWorld p [2, 5, 7] z0 z1 z2 z3 = true from h21)
  have row22 : (g0.testBit 22, g1.testBit 22, g2.testBit 22, g3.testBit 22) = worldGates p [0, 3, 5, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols22,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e22 : full.testBit 22 = true :=
    outputBitOfWorld row22 (show normalWorld p [0, 3, 5, 7] z0 z1 z2 z3 = true from h22)
  have row23 : (g0.testBit 23, g1.testBit 23, g2.testBit 23, g3.testBit 23) = worldGates p [0, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols23,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e23 : full.testBit 23 = true :=
    outputBitOfWorld row23 (show normalWorld p [0, 6, 7] z0 z1 z2 z3 = true from h23)
  have row24 : (g0.testBit 24, g1.testBit 24, g2.testBit 24, g3.testBit 24) = worldGates p [1, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols24,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e24 : full.testBit 24 = true :=
    outputBitOfWorld row24 (show normalWorld p [1, 6, 7] z0 z1 z2 z3 = true from h24)
  have row25 : (g0.testBit 25, g1.testBit 25, g2.testBit 25, g3.testBit 25) = worldGates p [2, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols25,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e25 : full.testBit 25 = true :=
    outputBitOfWorld row25 (show normalWorld p [2, 6, 7] z0 z1 z2 z3 = true from h25)
  have row26 : (g0.testBit 26, g1.testBit 26, g2.testBit 26, g3.testBit 26) = worldGates p [3, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols26,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e26 : full.testBit 26 = true :=
    outputBitOfWorld row26 (show normalWorld p [3, 6, 7] z0 z1 z2 z3 = true from h26)
  have row27 : (g0.testBit 27, g1.testBit 27, g2.testBit 27, g3.testBit 27) = worldGates p [4, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols27,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e27 : full.testBit 27 = true :=
    outputBitOfWorld row27 (show normalWorld p [4, 6, 7] z0 z1 z2 z3 = true from h27)
  have row28 : (g0.testBit 28, g1.testBit 28, g2.testBit 28, g3.testBit 28) = worldGates p [5, 6, 7] := by
    simp only [g0,g1,g2,g3,l0Mask,r0Mask,l1Mask,r1Mask,l2Mask,r2Mask,l3Mask,r3Mask,
      l0Base,r0Base,l1Base,r1Base,l2Base,r2Base,l3Base,r3Base,Nat.testBit_or,
      Nat.testBit_and,chosenBit,bareBit,cols28,gatedColumns,
      List.getElem!_cons_zero,List.getElem!_cons_succ,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.or_false,Bool.false_or] <;> rfl
  have e28 : full.testBit 28 = true :=
    outputBitOfWorld row28 (show normalWorld p [5, 6, 7] z0 z1 z2 z3 = true from h28)
  have result : full = fixedTarget := exactChosenMask full fsmall e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28
  have u0 (hz : z0 = false) (hzero : g0 &&& fixedNegative = 0) : False := by
    have w0 : (worldGates p [0, 1, 3]).1 = false := by
      rw [← row0]
      exact negativeBitFalse hzero (by decide)
    have w1 : (worldGates p [1, 2, 3]).1 = false := by
      rw [← row1]
      exact negativeBitFalse hzero (by decide)
    have w2 : (worldGates p [0, 1, 4]).1 = false := by
      rw [← row2]
      exact negativeBitFalse hzero (by decide)
    have w3 : (worldGates p [1, 2, 4]).1 = false := by
      rw [← row3]
      exact negativeBitFalse hzero (by decide)
    have w4 : (worldGates p [0, 3, 5]).1 = false := by
      rw [← row4]
      exact negativeBitFalse hzero (by decide)
    have w5 : (worldGates p [0, 4, 5]).1 = false := by
      rw [← row5]
      exact negativeBitFalse hzero (by decide)
    have w6 : (worldGates p [0, 1, 6]).1 = false := by
      rw [← row6]
      exact negativeBitFalse hzero (by decide)
    have w7 : (worldGates p [2, 7]).1 = false := by
      rw [← row7]
      exact negativeBitFalse hzero (by decide)
    have w8 : (worldGates p [6, 7]).1 = false := by
      rw [← row8]
      exact negativeBitFalse hzero (by decide)
    have h : (z0 || ([(worldGates p [0, 1, 3]).1,(worldGates p [1, 2, 3]).1,(worldGates p [0, 1, 4]).1,(worldGates p [1, 2, 4]).1,(worldGates p [0, 3, 5]).1,(worldGates p [0, 4, 5]).1,(worldGates p [0, 1, 6]).1,(worldGates p [2, 7]).1,(worldGates p [6, 7]).1] : List Bool).any id) = true := safe0
    simp only [hz,w0, w1, w2, w3, w4, w5, w6, w7, w8,List.any_cons,List.any_nil,id_eq,Bool.false_or,
      Bool.false_eq_true] at h
  have u1 (hz : z1 = false) (hzero : g1 &&& fixedNegative = 0) : False := by
    have w0 : (worldGates p [0, 1, 3]).2.1 = false := by
      rw [← row0]
      exact negativeBitFalse hzero (by decide)
    have w1 : (worldGates p [1, 2, 3]).2.1 = false := by
      rw [← row1]
      exact negativeBitFalse hzero (by decide)
    have w2 : (worldGates p [0, 1, 4]).2.1 = false := by
      rw [← row2]
      exact negativeBitFalse hzero (by decide)
    have w3 : (worldGates p [1, 2, 4]).2.1 = false := by
      rw [← row3]
      exact negativeBitFalse hzero (by decide)
    have w4 : (worldGates p [0, 3, 5]).2.1 = false := by
      rw [← row4]
      exact negativeBitFalse hzero (by decide)
    have w5 : (worldGates p [0, 4, 5]).2.1 = false := by
      rw [← row5]
      exact negativeBitFalse hzero (by decide)
    have w6 : (worldGates p [0, 1, 6]).2.1 = false := by
      rw [← row6]
      exact negativeBitFalse hzero (by decide)
    have w7 : (worldGates p [2, 7]).2.1 = false := by
      rw [← row7]
      exact negativeBitFalse hzero (by decide)
    have w8 : (worldGates p [6, 7]).2.1 = false := by
      rw [← row8]
      exact negativeBitFalse hzero (by decide)
    have h : (z1 || ([(worldGates p [0, 1, 3]).2.1,(worldGates p [1, 2, 3]).2.1,(worldGates p [0, 1, 4]).2.1,(worldGates p [1, 2, 4]).2.1,(worldGates p [0, 3, 5]).2.1,(worldGates p [0, 4, 5]).2.1,(worldGates p [0, 1, 6]).2.1,(worldGates p [2, 7]).2.1,(worldGates p [6, 7]).2.1] : List Bool).any id) = true := safe1
    simp only [hz,w0, w1, w2, w3, w4, w5, w6, w7, w8,List.any_cons,List.any_nil,id_eq,Bool.false_or,
      Bool.false_eq_true] at h
  have u2 (hz : z2 = false) (hzero : g2 &&& fixedNegative = 0) : False := by
    have w0 : (worldGates p [0, 1, 3]).2.2.1 = false := by
      rw [← row0]
      exact negativeBitFalse hzero (by decide)
    have w1 : (worldGates p [1, 2, 3]).2.2.1 = false := by
      rw [← row1]
      exact negativeBitFalse hzero (by decide)
    have w2 : (worldGates p [0, 1, 4]).2.2.1 = false := by
      rw [← row2]
      exact negativeBitFalse hzero (by decide)
    have w3 : (worldGates p [1, 2, 4]).2.2.1 = false := by
      rw [← row3]
      exact negativeBitFalse hzero (by decide)
    have w4 : (worldGates p [0, 3, 5]).2.2.1 = false := by
      rw [← row4]
      exact negativeBitFalse hzero (by decide)
    have w5 : (worldGates p [0, 4, 5]).2.2.1 = false := by
      rw [← row5]
      exact negativeBitFalse hzero (by decide)
    have w6 : (worldGates p [0, 1, 6]).2.2.1 = false := by
      rw [← row6]
      exact negativeBitFalse hzero (by decide)
    have w7 : (worldGates p [2, 7]).2.2.1 = false := by
      rw [← row7]
      exact negativeBitFalse hzero (by decide)
    have w8 : (worldGates p [6, 7]).2.2.1 = false := by
      rw [← row8]
      exact negativeBitFalse hzero (by decide)
    have h : (z2 || ([(worldGates p [0, 1, 3]).2.2.1,(worldGates p [1, 2, 3]).2.2.1,(worldGates p [0, 1, 4]).2.2.1,(worldGates p [1, 2, 4]).2.2.1,(worldGates p [0, 3, 5]).2.2.1,(worldGates p [0, 4, 5]).2.2.1,(worldGates p [0, 1, 6]).2.2.1,(worldGates p [2, 7]).2.2.1,(worldGates p [6, 7]).2.2.1] : List Bool).any id) = true := safe2
    simp only [hz,w0, w1, w2, w3, w4, w5, w6, w7, w8,List.any_cons,List.any_nil,id_eq,Bool.false_or,
      Bool.false_eq_true] at h
  have u3 (hz : z3 = false) (hzero : g3 &&& fixedNegative = 0) : False := by
    have w0 : (worldGates p [0, 1, 3]).2.2.2 = false := by
      rw [← row0]
      exact negativeBitFalse hzero (by decide)
    have w1 : (worldGates p [1, 2, 3]).2.2.2 = false := by
      rw [← row1]
      exact negativeBitFalse hzero (by decide)
    have w2 : (worldGates p [0, 1, 4]).2.2.2 = false := by
      rw [← row2]
      exact negativeBitFalse hzero (by decide)
    have w3 : (worldGates p [1, 2, 4]).2.2.2 = false := by
      rw [← row3]
      exact negativeBitFalse hzero (by decide)
    have w4 : (worldGates p [0, 3, 5]).2.2.2 = false := by
      rw [← row4]
      exact negativeBitFalse hzero (by decide)
    have w5 : (worldGates p [0, 4, 5]).2.2.2 = false := by
      rw [← row5]
      exact negativeBitFalse hzero (by decide)
    have w6 : (worldGates p [0, 1, 6]).2.2.2 = false := by
      rw [← row6]
      exact negativeBitFalse hzero (by decide)
    have w7 : (worldGates p [2, 7]).2.2.2 = false := by
      rw [← row7]
      exact negativeBitFalse hzero (by decide)
    have w8 : (worldGates p [6, 7]).2.2.2 = false := by
      rw [← row8]
      exact negativeBitFalse hzero (by decide)
    have h : (z3 || ([(worldGates p [0, 1, 3]).2.2.2,(worldGates p [1, 2, 3]).2.2.2,(worldGates p [0, 1, 4]).2.2.2,(worldGates p [1, 2, 4]).2.2.2,(worldGates p [0, 3, 5]).2.2.2,(worldGates p [0, 4, 5]).2.2.2,(worldGates p [0, 1, 6]).2.2.2,(worldGates p [2, 7]).2.2.2,(worldGates p [6, 7]).2.2.2] : List Bool).any id) = true := safe3
    simp only [hz,w0, w1, w2, w3, w4, w5, w6, w7, w8,List.any_cons,List.any_nil,id_eq,Bool.false_or,
      Bool.false_eq_true] at h
  exact dispatchNumeric one two g0 g1 g2 g3 z0 z1 z2 z3 g0From g1From g2From g3From u0 u1 u2 u3 result

end PEqualNP.Outside.L_meta_139077_aux

namespace PEqualNP.Outside.L_meta_139077_aux
open Semantic

theorem exactWithNumeric (one : OneSafeNumeric) (two : TwoSafeNumeric) :
    ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) :=
  finishBridge (normalizeContradiction4 (normalizedImpossibleOfNumeric one two))

end PEqualNP.Outside.L_meta_139077_aux

namespace PEqualNP.Outside.L_meta_139077_aux.Semantic

theorem maxSideAppendOne (f : Nat) (xs : List Nat) (v : Nat) :
    maxSide f (xs ++ [v]) = maxSide f xs ||| (if v &&& f == 0 then v else 0) := by
  induction xs with
  | nil => simp [maxSide]
  | cons x xs ih =>
    by_cases h : x &&& f = 0
    · change (if x &&& f == 0 then x ||| maxSide f (xs ++ [v]) else maxSide f (xs ++ [v])) =
        (if x &&& f == 0 then x ||| maxSide f xs else maxSide f xs) ||| (if v &&& f == 0 then v else 0)
      simp [h,ih,Nat.or_assoc]
    · change (if x &&& f == 0 then x ||| maxSide f (xs ++ [v]) else maxSide f (xs ++ [v])) =
        (if x &&& f == 0 then x ||| maxSide f xs else maxSide f xs) ||| (if v &&& f == 0 then v else 0)
      simp [h,ih]

theorem projectedOr (domain : Nat) {ws : List Nat} {s : Nat} (h : OrFrom ws s) :
    OrFrom (ws.map (· &&& domain)) (s &&& domain) := by
  induction h with
  | nil => simpa using OrFrom.nil
  | skip _ ih => exact OrFrom.skip ih
  | take _ ih =>
    rw [Nat.and_or_distrib_right]
    exact OrFrom.take ih

theorem projectedGate (domain : Nat) {ws : List Nat} {g : Nat} (h : GateFrom ws g) :
    GateFrom (ws.map (· &&& domain)) (g &&& domain) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  refine ⟨l &&& domain, r &&& domain, projectedOr domain hl, projectedOr domain hr, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases l.testBit i <;> cases r.testBit i <;> cases domain.testBit i <;> decide

def safeCut (n : Nat) (ws : List Nat) (p : Nat) : Nat :=
  maxSide p ws &&& maxSide (minusBits n p) ws

theorem safeGateUpper {n : Nat} {ws : List Nat} {g : Nat}
    (h : GateFrom ws g) (zero : g &&& n = 0) :
    ∃ p, p &&& n = p ∧ BelowBits g (safeCut n ws p) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  let p := l &&& n
  obtain ⟨hnl,hnr⟩ := minusPartition zero
  refine ⟨p, by simp [p], ?_⟩
  change BelowBits (l &&& r) (maxSide p ws &&& maxSide (minusBits n p) ws)
  simpa only [Nat.and_comm l r] using meetBelow (sideMax hr hnr) (sideMax hl hnl)

theorem twoSafeCutCover {n target gx gy : Nat} {ws : List Nat}
    (hx : GateFrom ws gx) (hy : GateFrom ws gy)
    (sx : gx &&& n = 0) (sy : gy &&& n = 0) (h : BelowBits target (gx ||| gy)) :
    ∃ p q, p &&& n = p ∧ q &&& n = q ∧
      BelowBits target (safeCut n ws p ||| safeCut n ws q) := by
  obtain ⟨p,hp,px⟩ := safeGateUpper hx sx
  obtain ⟨q,hq,qy⟩ := safeGateUpper hy sy
  exact ⟨p,q,hp,hq,belowTrans h (belowJoin px qy)⟩
structure CutEffect where
  fixed : Nat
  extra : Nat
  forbid : Nat

def effectFor (p q target l r : Nat) (left right : Bool) : CutEffect :=
  let fixed := l &&& r &&& target
  let extra := if left then (if right then target else r &&& target)
    else (if right then l &&& target else 0)
  ⟨fixed, minusBits extra fixed, chosen left p ||| chosen right q⟩

def evalEffect (e : CutEffect) (b : Nat) : Nat := e.fixed ||| (e.extra &&& b)

theorem evalEffect_eq (p q t l r b : Nat) (left right : Bool) :
    evalEffect (effectFor p q t l r left right) b =
      ((l ||| chosen left b) &&& (r ||| chosen right b)) &&& t := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases left <;> cases right <;>
    simp [effectFor,evalEffect,chosen,minusBits,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases l.testBit i <;> cases r.testBit i <;> cases t.testBit i <;>
    cases b.testBit i <;> decide

theorem splitLastOr {ws : List Nat} {b x : Nat} (h : OrFrom (ws ++ [b]) x) :
    ∃ a s, OrFrom ws a ∧ x = a ||| chosen s b := by
  obtain ⟨a,y,ha,hy,rfl⟩ := splitOr h
  obtain ⟨s,w,hw,hyeq⟩ := choseAndRest hy
  rw [noRest hw,Nat.or_zero] at hyeq
  exact ⟨a,s,ha,by rw [hyeq]⟩

theorem maxSideWithLast {ws : List Nat} {p a b : Nat} {s : Bool}
    (h : OrFrom ws a) (z : (a ||| chosen s b) &&& p = 0) :
    BelowBits (a ||| chosen s b) (maxSide p ws ||| chosen s b) ∧
      b &&& chosen s p = 0 := by
  refine ⟨belowJoin (sideMax h (fitsBelow (belowOrL _ _) z)) (belowRefl _), ?_⟩
  cases s
  · simp [chosen]
  · have hh : BelowBits b (a ||| chosen true b) := by
      simpa [chosen] using belowOrR a b
    simpa [chosen] using fitsBelow hh z

def effectAt (n t : Nat) (ws : List Nat) (p : Nat) (left right : Bool) : CutEffect :=
  let q := minusBits n p
  effectFor p q t (maxSide p ws) (maxSide q ws) left right

theorem safeGateHasEffect {ws : List Nat} {n target b g : Nat}
    (h : GateFrom (ws ++ [b]) g) (zero : g &&& n = 0) :
    ∃ p left right, p &&& n = p ∧ b &&& (effectAt n target ws p left right).forbid = 0 ∧
      BelowBits (g &&& target) (evalEffect (effectAt n target ws p left right) b) := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  let p := l &&& n
  let q := minusBits n p
  obtain ⟨zeroL,zeroR⟩ := minusPartition zero
  obtain ⟨rl,sl,hrl,rEq⟩ := splitLastOr hr
  obtain ⟨rr,sr,hrr,lEq⟩ := splitLastOr hl
  obtain ⟨boundL,forbidL⟩ := maxSideWithLast hrl (by rw [←rEq]; exact zeroR)
  obtain ⟨boundR,forbidR⟩ := maxSideWithLast hrr (by rw [←lEq]; exact zeroL)
  refine ⟨p,sl,sr,by simp [p], ?_, ?_⟩
  · change b &&& (chosen sl p ||| chosen sr q) = 0
    rw [Nat.and_or_distrib_left,forbidL,forbidR]
    decide
  · dsimp [effectAt]
    rw [evalEffect_eq,rEq,lEq,Nat.and_comm (rr ||| chosen sr b) (rl ||| chosen sl b)]
    exact meetBelow (meetBelow boundL boundR) (belowRefl _)

theorem requiredByEffects {t b : Nat} {x y : CutEffect}
    (h : BelowBits t (evalEffect x b ||| evalEffect y b)) :
    let k := minusBits t (x.fixed ||| y.fixed)
    BelowBits k b ∧ BelowBits k (x.extra ||| y.extra) := by
  dsimp
  have one (i : Nat) (hi : (minusBits t (x.fixed ||| y.fixed)).testBit i = true) :
      b.testBit i = true ∧ (x.extra ||| y.extra).testBit i = true := by
    have targetBit : t.testBit i = true := by
      simpa [minusBits,Nat.testBit_and] using (Bool.and_eq_true_iff.mp
        (by simpa only [minusBits,Nat.testBit_and] using hi :
          (t.testBit i && (t ^^^ (x.fixed ||| y.fixed)).testBit i) = true)).1
    have cover := h i targetBit
    simp only [minusBits,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at hi
    simp only [evalEffect,Nat.testBit_and,Nat.testBit_or] at cover
    simp only [Nat.testBit_or]
    cases hxf : x.fixed.testBit i <;> cases hyf : y.fixed.testBit i <;>
      cases hxe : x.extra.testBit i <;> cases hye : y.extra.testBit i <;>
      cases hbb : b.testBit i <;> simp_all
  exact ⟨fun i hi => (one i hi).1,fun i hi => (one i hi).2⟩

theorem twoOutputsForceCut {ws : List Nat} {n target b gx gy : Nat}
    (hb : GateFrom ws b)
    (hx : GateFrom (ws ++ [b]) gx) (hy : GateFrom (ws ++ [b]) gy)
    (zx : gx &&& n = 0) (zy : gy &&& n = 0)
    (h : BelowBits target (gx ||| gy)) :
    ∃ p q l₁ r₁ l₂ r₂, p &&& n = p ∧ q &&& n = q ∧
      let x := effectAt n target ws p l₁ r₁
      let y := effectAt n target ws q l₂ r₂
      let needed := minusBits target (x.fixed ||| y.fixed)
      let forbidden := x.forbid ||| y.forbid
      BelowBits needed (x.extra ||| y.extra) ∧
      ∃ s, s &&& forbidden = s ∧ BelowBits needed (safeCut forbidden ws s) := by
  obtain ⟨p,l₁,r₁,hp,bx,px⟩ := safeGateHasEffect hx zx (target:=target)
  obtain ⟨q,l₂,r₂,hq,byy,py⟩ := safeGateHasEffect hy zy (target:=target)
  let x := effectAt n target ws p l₁ r₁
  let y := effectAt n target ws q l₂ r₂
  let forbidden := x.forbid ||| y.forbid
  let needed := minusBits target (x.fixed ||| y.fixed)
  have joined : BelowBits target ((gx &&& target) ||| (gy &&& target)) := by
    simpa only [Nat.and_or_distrib_right, Nat.and_self] using meetBelow h (belowRefl target)
  have ⟨bd,ex⟩ : BelowBits needed b ∧ BelowBits needed (x.extra ||| y.extra) :=
    requiredByEffects (belowTrans joined (belowJoin px py))
  have bz : b &&& forbidden = 0 := by
    change b &&& (x.forbid ||| y.forbid) = 0
    rw [Nat.and_or_distrib_left,bx,byy]
    decide
  obtain ⟨s,hs,sb⟩ := safeGateUpper hb bz
  exact ⟨p,q,l₁,r₁,l₂,r₂,hp,hq,ex,s,hs,belowTrans bd sb⟩

namespace Semi
def width : Nat := 29
def inputs : List Nat := [12842613, 17284687, 37490314, 71883283, 135359532, 274886704, 528712000, 536609152]
def maskTable : Nat := 0x448da130000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d8588116c2c83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa33c39be1e61cdf0f30e6f879c7bfe3f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107be4f0000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000054ffe5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d858917fe6f83138184189c0c20c4e06146afa338313818438fd9d60c4e0614ebfe7783138184189c0c20c4e06146afa33c39be1e63cff9f70e6f879dfffe7f00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a0000000000000004781d1423c0e8a0000000000000000000000448da130000000000000000000000448da130000000000000004781d1467cde9b0000000000000004781d1467cde9b00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a408b6162045b0b147add5ca3d6eae83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c24fcfd7567efebbc39be1e61cdf0f34fefd7de7ffebf00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a0000000000000004781d1433fbecf0000000000000000000000448da130000000000000000000000448da130000000000000004781d1467cde9b0000000000000004781d1477ffedf00000000000000000000000000000000000000000000000000000000000000000000000004781d1423c0e8a408b6162045b0b147add5cb3ffeef83138184189c0c20c4e06146afa338313818438fd9d60c4e0614ebfe7783138184189c0c24fcfd7567efebbc39be1e63cff9f74fefd7dffffeff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000448da130000000000000000000000448da130000000000000000000000448da130000000000000000000000448da13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408b6162045b0b1022d8588116c2c83138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa3383138184189c0c20c4e06146afa33c39be1e61cdf0f30e6f879c7bfe3ffc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f87bf4ffc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcbdb53fc1c0a07e0e0503f070281fcfff5ffc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc1c0a07e0e0503f070281f838140fc9f6b67e4fb5b3f27dad9f97ff6fff1f8b87f8fc5c3fc7e2e1febfb73ff1f8b87f8fddd7fc7e2e1febff77ff1f8b87f8fc5c3fc7e2e1febfb73ff9febe7fcffdf7fe7faf9fffff7fffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff81f15ffc0f8affe00c07ff00603ff81f15ffc0f8affe00c07ff00603ff80301ffcdb93ffe00c07ff00603ff80301ffcdb93ffe00c07ff00603ff81f15ffcdf9bffe00c07ff00603ff81f15ffcdf9bffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff80301ffc0180ffe00c07ff00603ff81f15ffc0f8affeb6d67ff5b6b3ffadf5dffd6faefff38d87ff9c6c3ffce361ffefbb3fff38d87ff9c6c3ffce361ffefbb3fff38d87ff9c6c3ffcff75ffeffbbfffbede7ffdf6f3ffeff7dfffffbffffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff1f95fff8fcafffc0e07ffe0703fff1f95fffbfcffffc0e07ffe0703fff0381fffdbd3fffc0e07ffe0703fff0381fffdbd3fffc0e07ffe0703fff1f95fffdfdbfffc0e07ffe0703fff1f95fffffdffffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff0381fff81c0fffc0e07ffe0703fff1f95fff8fcaffff6f67fffb7b3fffdfddfffffefffff8f87fffc7c3fffe3e1ffffbf3ffff8f87fffdfd7fffe3e1ffffff7ffff8f87fffc7c3ffffff5ffffffbffffefe7ffffff7ffffffdfffffff
def bare (p : Nat) : Nat := (maskTable >>> (p*width)) &&& 536870911

def recompute (p : Nat) : Nat :=
  inputs.foldl (fun acc w => if p &&& w == 0 then acc ||| w else acc) 0

theorem boundaryValidated :
    (List.range 512).all (fun p => bare p == recompute p) = true := by decide +kernel

structure Scope where
  first : Nat
  negative : Nat
  target : Nat

def side (s : Scope) (p : Nat) : Nat :=
  bare p ||| (if p &&& s.first == 0 then s.first else 0)

structure Effect where
  fixed : Nat
  extra : Nat
  forbidden : Nat

def subset (x y : Nat) : Bool := x &&& y == x

def covers (large small : Effect) : Bool :=
  subset large.forbidden small.forbidden &&
    subset small.fixed large.fixed &&
    subset small.extra (large.fixed ||| large.extra)

def outside (a b : Nat) : Nat := a &&& (a ^^^ b)

def subsets (word : Nat) : List Nat :=
  (List.range 9).foldl (fun (values : List Nat) i =>
    if word.testBit i then values ++ values.map (fun x => x ||| (1 <<< i)) else values) [0]

def effectsAt (s : Scope) (p : Nat) : List Effect :=
  let q := s.negative ^^^ p
  let l := side s p &&& s.target
  let r := side s q &&& s.target
  let common := l &&& r
  [⟨common,0,0⟩,⟨common,outside r common,p⟩,⟨common,outside l common,q⟩,
    ⟨common,outside s.target common,s.negative⟩]

def effectSeeds (s : Scope) : List Effect :=
  ((subsets s.negative).filter (fun p => p <= (s.negative ^^^ p))).flatMap (effectsAt s)

def insertEffect (es : List Effect) (e : Effect) : List Effect :=
  if es.any (fun f => covers f e) then es
  else e :: es.filter (fun f => !covers e f)

def effectFrontier (s : Scope) : List Effect := (effectSeeds s).foldl insertEffect []

structure Need where
  rows : Nat
  forbidden : Nat

def insertNeed (ns : List Need) (r : Need) : List Need :=
  if ns.any (fun h => subset h.rows r.rows && subset h.forbidden r.forbidden) then ns
  else r :: ns.filter (fun h => !(subset r.rows h.rows && subset r.forbidden h.forbidden))

def addPair (s : Scope) (ns : List Need) (e f : Effect) : List Need :=
  let missing := outside s.target (e.fixed ||| f.fixed)
  if subset missing (e.extra ||| f.extra) then
    insertNeed ns ⟨missing, e.forbidden ||| f.forbidden⟩
  else ns

def combine (s : Scope) (xs : List Effect) (found : List Need) : List Need :=
  match xs with
  | [] => found
  | e :: rest => combine s rest (xs.foldl (fun ns f => addPair s ns e f) found)

def possible (s : Scope) (r : Need) : Bool :=
  let f := r.forbidden
  (subsets f).any fun p =>
    let q := f ^^^ p
    if p > q then false else subset r.rows (side s p &&& side s q)

def noPartialCircuit (s : Scope) : Bool :=
  (combine s (effectFrontier s) []).all (fun r => !possible s r)
theorem fromSubset {x y : Nat} (h : subset x y = true) : BelowBits x y := by
  have eq : x &&& y = x := beq_iff_eq.mp h
  intro i hi
  have z := congrArg (fun v => v.testBit i) eq
  simpa only [Nat.testBit_and,hi,Bool.true_and] using z

theorem toSubset {x y : Nat} (h : BelowBits x y) : subset x y = true :=
  beq_iff_eq.mpr (belowMeetEq h)

theorem subsetTrans {x y z : Nat} (h : subset x y = true) (j : subset y z = true) :
    subset x z = true := toSubset (belowTrans (fromSubset h) (fromSubset j))

def Has (xs : List α) (h : α → Prop) : Prop := ∃ x ∈ xs, h x

theorem foldKeeps {xs : List α} {op : β → α → β} {p : β → Prop}
    (keep : ∀ a b, p b → p (op b a)) {base : β} (initial : p base) :
    p (xs.foldl op base) := by
  induction xs generalizing base with
  | nil => exact initial
  | cons a xs ih => exact ih (keep a base initial)

theorem foldMakes {xs : List α} {op : β → α → β} {p : β → Prop} {a : α}
    (keep : ∀ a b, p b → p (op b a)) (make : ∀ b, p (op b a))
    (ha : a ∈ xs) (base : β) : p (xs.foldl op base) := by
  induction xs generalizing base with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | inTail
    · exact foldKeeps (xs:=xs) keep (make base)
    · exact ih inTail (op base x)

theorem coversReflexive (e : Effect) : covers e e = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨toSubset (belowRefl _), toSubset (belowRefl _)⟩, toSubset (belowOrR _ _)⟩

theorem coversTransitive {a b c : Effect} (ab : covers a b = true) (bc : covers b c = true) :
    covers a c = true := by
  obtain ⟨h1,abe⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨abf,abb⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨h2,bce⟩ := Bool.and_eq_true_iff.mp bc
  obtain ⟨bcf,bcb⟩ := Bool.and_eq_true_iff.mp h2
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨subsetTrans abf bcf, subsetTrans bcb abb⟩, ?_⟩
  apply toSubset
  exact belowTrans (fromSubset bce) (orBelow (belowTrans (fromSubset abb) (belowOrL _ _)) (fromSubset abe))

theorem insertEffectMakes (es : List Effect) (e : Effect) :
    Has (insertEffect es e) (fun x => covers x e = true) := by
  by_cases hh : es.any (fun f => covers f e) = true
  · simpa [insertEffect,hh,Has] using List.any_eq_true.mp hh
  · refine ⟨e, ?_, coversReflexive e⟩
    simp [insertEffect,hh]

theorem insertEffectKeeps (es : List Effect) (e goal : Effect)
    (h : Has es (fun x => covers x goal = true)) :
    Has (insertEffect es e) (fun x => covers x goal = true) := by
  obtain ⟨x,hx,hgoal⟩ := h
  by_cases hh : es.any (fun f => covers f e) = true
  · exact ⟨x, by simpa [insertEffect,hh] using hx, hgoal⟩
  · by_cases rr : covers e x = true
    · exact ⟨e, by simp [insertEffect,hh], coversTransitive rr hgoal⟩
    · exact ⟨x, by simp [insertEffect,hh,hx,rr], hgoal⟩

theorem effectCovered {s : Scope} {e : Effect} (h : e ∈ effectSeeds s) :
    Has (effectFrontier s) (fun x => covers x e = true) :=
  foldMakes (fun a b => insertEffectKeeps b a e) (fun b => insertEffectMakes b e) h []

def needCovers (x y : Need) : Bool :=
  subset x.rows y.rows && subset x.forbidden y.forbidden

theorem needCoversRefl (r : Need) : needCovers r r = true :=
  Bool.and_eq_true_iff.mpr ⟨toSubset (belowRefl _),toSubset (belowRefl _)⟩

theorem needCoversTrans {x y z : Need} (a : needCovers x y = true) (b : needCovers y z = true) :
    needCovers x z = true := by
  obtain ⟨ar,af⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨br,bf⟩ := Bool.and_eq_true_iff.mp b
  exact Bool.and_eq_true_iff.mpr ⟨subsetTrans ar br,subsetTrans af bf⟩

theorem insertNeedMakes (rs : List Need) (r : Need) :
    Has (insertNeed rs r) (fun x => needCovers x r = true) := by
  change Has (if rs.any (fun x => needCovers x r) then rs else
    r :: rs.filter (fun x => !needCovers r x)) _
  by_cases hh : rs.any (fun x => needCovers x r) = true
  · simpa [hh,Has] using List.any_eq_true.mp hh
  · exact ⟨r,by simp [hh],needCoversRefl r⟩

theorem insertNeedKeeps (rs : List Need) (r goal : Need)
    (h : Has rs (fun x => needCovers x goal = true)) :
    Has (insertNeed rs r) (fun x => needCovers x goal = true) := by
  change Has (if rs.any (fun x => needCovers x r) then rs else
    r :: rs.filter (fun x => !needCovers r x)) _
  obtain ⟨x,hx,hgoal⟩ := h
  by_cases hh : rs.any (fun y => needCovers y r) = true
  · exact ⟨x,by simpa [hh] using hx,hgoal⟩
  · by_cases rr : needCovers r x = true
    · exact ⟨r,by simp [hh],needCoversTrans rr hgoal⟩
    · exact ⟨x,by simp [hh,hx,rr],hgoal⟩

def needFor (s : Scope) (e f : Effect) : Need :=
  ⟨outside s.target (e.fixed ||| f.fixed),e.forbidden ||| f.forbidden⟩

def validPair (s : Scope) (e f : Effect) : Bool :=
  subset (needFor s e f).rows (e.extra ||| f.extra)

theorem addPairKeeps (s : Scope) (rs : List Need) (e f : Effect) (goal : Need)
    (h : Has rs (fun r => needCovers r goal = true)) :
    Has (addPair s rs e f) (fun r => needCovers r goal = true) := by
  change Has (if validPair s e f then insertNeed rs (needFor s e f) else rs) _
  by_cases hh : validPair s e f = true
  · simpa [hh] using insertNeedKeeps rs (needFor s e f) goal h
  · simpa [hh] using h

theorem addPairMakes (s : Scope) (rs : List Need) (e f : Effect)
    (h : validPair s e f = true) :
    Has (addPair s rs e f) (fun r => needCovers r (needFor s e f) = true) := by
  change Has (if validPair s e f then insertNeed rs (needFor s e f) else rs) _
  simpa [h] using insertNeedMakes rs (needFor s e f)

theorem combineKeeps (s : Scope) (xs : List Effect) (rs : List Need) (goal : Need)
    (h : Has rs (fun r => needCovers r goal = true)) :
    Has (combine s xs rs) (fun r => needCovers r goal = true) := by
  induction xs generalizing rs with
  | nil => exact h
  | cons e xs ih => exact ih _ (foldKeeps (fun f l => addPairKeeps s l e f goal) h)

theorem needForSwap (s : Scope) (e f : Effect) : needFor s e f = needFor s f e := by
  simp only [needFor,Nat.or_comm e.fixed f.fixed,Nat.or_comm e.forbidden f.forbidden]

theorem validPairSwap (s : Scope) (e f : Effect) : validPair s e f = validPair s f e := by
  simp only [validPair,needForSwap s e f,Nat.or_comm e.extra f.extra]

theorem combineMakes (s : Scope) (xs : List Effect) (rs : List Need) {e f : Effect}
    (he : e ∈ xs) (hf : f ∈ xs) (h : validPair s e f = true) :
    Has (combine s xs rs) (fun r => needCovers r (needFor s e f) = true) := by
  induction xs generalizing rs with
  | nil => simp at he
  | cons x xs ih =>
    change Has (combine s xs (List.foldl (fun ns f => addPair s ns x f) rs (x::xs))) _
    rcases List.mem_cons.mp he with rfl | he'
    · apply combineKeeps
      exact foldMakes (fun a b => addPairKeeps s b e a (needFor s e f)) (fun b => addPairMakes s b e f h) hf rs
    · rcases List.mem_cons.mp hf with rfl | hf'
      · rw [needForSwap s e f]
        apply combineKeeps
        have hswap : validPair s f e = true := by rwa [← validPairSwap s e f]
        exact foldMakes (fun a b => addPairKeeps s b f a (needFor s f e)) (fun b => addPairMakes s b f e hswap)
          (List.mem_cons_of_mem _ he') rs
      · exact ih _ he' hf'
theorem subsetsUpTo {k w p : Nat} (hp : p < 2 ^ k) (contained : BelowBits p w) :
    p ∈ (List.range k).foldl (fun (values : List Nat) i =>
      if w.testBit i then values ++ values.map (fun x => x ||| (1 <<< i)) else values) [0] := by
  induction k generalizing p with
  | zero =>
    have : p = 0 := by simp at hp; omega
    subst p
    simp
  | succ k ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    by_cases small : p < 2 ^ k
    · have h := ih small contained
      split <;> simp_all
    · have ge : 2 ^ k ≤ p := Nat.le_of_not_gt small
      have wp : w.testBit k = true := contained _ (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hp)
      let q := p - 2 ^ k
      have hq : q < 2 ^ k := by
        dsimp [q]
        rw [Nat.pow_succ] at hp
        omega
      have identity : q ||| 1 <<< k = p := by
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.or_two_pow_eq_add_of_lt hq]
        dsimp [q]
        omega
      have qb : BelowBits q p := by
        rw [← identity]
        exact belowOrL _ _
      rw [if_pos wp,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨q,ih hq (belowTrans qb contained),identity⟩)

theorem subsetsComplete {w p : Nat} (hw : w < 512) (hp : BelowBits p w) : p ∈ subsets w := by
  have p_lt : p < 2^9 := by
    have := Nat.and_le_right (n:=p) (m:=w)
    rw [belowMeetEq hp] at this
    exact lt_of_le_of_lt this hw
  exact subsetsUpTo p_lt hp

theorem complementXor {n p : Nat} (sub : p &&& n = p) : minusBits n p = n ^^^ p := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x => x.testBit i) sub
  simp only [minusBits,Nat.testBit_and,Nat.testBit_xor] at h ⊢
  cases hN : n.testBit i <;> cases hP : p.testBit i <;> simp_all

theorem xorBound {n p : Nat} (h : p &&& n = p) : (n ^^^ p) &&& n = n ^^^ p := by
  rw [← complementXor h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [minusBits,Nat.testBit_and,Nat.testBit_xor]
  cases n.testBit i <;> cases p.testBit i <;> decide

theorem invXor (n p : Nat) : n ^^^ (n ^^^ p) = p := by simp [← Nat.xor_assoc]

theorem cutMaskLower {a b : Nat} : BelowBits (a &&& b) a := by
  intro i h
  exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using h)).1

theorem bareAgrees :
    (List.range 512).all (fun p => bare p == maxSide p inputs) = true := by decide +kernel

theorem bareEq {p : Nat} (hp : p < 512) : bare p = maxSide p inputs :=
  beq_iff_eq.mp (List.all_eq_true.mp bareAgrees _ (List.mem_range.mpr hp))

theorem sideEq {p : Nat} (s : Scope) (hp : p < 512) : side s p = maxSide p (inputs ++ [s.first]) := by
  rw [side,maxSideAppendOne,bareEq hp,Nat.and_comm p s.first]

theorem possibleOfGate {s : Scope} {r : Need} {g : Nat}
    (bounded : r.forbidden < 512) (h : GateFrom (inputs ++ [s.first]) g)
    (avoids : g &&& r.forbidden = 0) (coversRows : BelowBits r.rows g) : possible s r = true := by
  obtain ⟨p,hp,pBound⟩ := safeGateUpper h avoids
  let f := r.forbidden
  let q := f ^^^ p
  have qsub : q &&& f = q := xorBound hp
  have pSub : BelowBits p f := fromSubset (beq_iff_eq.mpr hp)
  have qSub : BelowBits q f := fromSubset (beq_iff_eq.mpr qsub)
  have pp := subsetsComplete bounded pSub
  have qq := subsetsComplete bounded qSub
  have pf : p &&& f = p := hp
  have pl : p < 512 := lt_of_le_of_lt (by rw [←pf]; exact Nat.and_le_right) bounded
  have ql : q < 512 := lt_of_le_of_lt (by rw [←qsub]; exact Nat.and_le_right) bounded
  have hh : BelowBits r.rows (side s p &&& side s q) := by
    rw [sideEq s pl,sideEq s ql]
    simpa only [safeCut,complementXor hp] using belowTrans coversRows pBound
  apply List.any_eq_true.mpr
  by_cases order : p ≤ q
  · exact ⟨p,pp, by
      change (if p > q then false else subset r.rows (side s p &&& side s q)) = true
      simpa [show ¬ p > q by omega] using toSubset hh⟩
  · exact ⟨q,qq, by
      change (if q > (f ^^^ q) then false else subset r.rows (side s q &&& side s (f ^^^ q))) = true
      rw [show f ^^^ q = p by exact invXor f p, Nat.and_comm (side s q) (side s p)]
      simpa [show ¬ q > p by omega] using toSubset hh⟩
def asEffect (e : CutEffect) : Effect := ⟨e.fixed,e.extra,e.forbid⟩
def asCut (e : Effect) : CutEffect := ⟨e.fixed,e.extra,e.forbidden⟩

theorem effectFlip {n t : Nat} {ws : List Nat} {p : Nat} (hp : p &&& n = p) (l r : Bool) :
    effectAt n t ws p l r = effectAt n t ws (n ^^^ p) r l := by
  have hq := xorBound hp
  cases l <;> cases r <;>
    simp [effectAt,effectFor,complementXor hp,complementXor hq,chosen,Nat.and_comm,Nat.or_comm]

theorem effectsAtMember {s : Scope} {p : Nat}
    (bounded : s.negative < 512) (hp : p &&& s.negative = p) (l r : Bool) :
    asEffect (effectAt s.negative s.target (inputs ++ [s.first]) p l r) ∈ effectsAt s p := by
  let q := s.negative ^^^ p
  have hq : q &&& s.negative = q := xorBound hp
  have p_lt : p < 512 := lt_of_le_of_lt (by rw [←hp]; exact Nat.and_le_right) bounded
  have q_lt : q < 512 := lt_of_le_of_lt (by rw [←hq]; exact Nat.and_le_right) bounded
  have qEq : maxSide (s.negative ^^^ p) (inputs ++ [s.first]) = side s (s.negative ^^^ p) :=
    (sideEq s q_lt).symm
  have union : p ||| (s.negative ^^^ p) = s.negative := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := congrArg (fun w => w.testBit i) hp
    simp only [Nat.testBit_and] at hh
    simp only [Nat.testBit_or,Nat.testBit_xor]
    cases hs : s.negative.testBit i <;> cases hP : p.testBit i <;> simp_all
  have mask (a b t : Nat) : (a &&& t) &&& (b &&& t) = a &&& b &&& t := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> cases t.testBit i <;> decide
  simp only [effectAt, complementXor hp,(sideEq s p_lt).symm,qEq]
  cases l <;> cases r <;>
    simp [effectsAt,effectFor,asEffect,mask,chosen,outside,minusBits,union]

theorem effectSeedComplete {s : Scope} {p : Nat}
    (bounded : s.negative < 512) (hp : p &&& s.negative = p) (l r : Bool) :
    asEffect (effectAt s.negative s.target (inputs ++ [s.first]) p l r) ∈ effectSeeds s := by
  let q := s.negative ^^^ p
  have hq : q &&& s.negative = q := xorBound hp
  by_cases order : p ≤ q
  · apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_filter.mpr ⟨subsetsComplete bounded (fromSubset (beq_iff_eq.mpr hp)),?_⟩,
      effectsAtMember bounded hp l r⟩
    simpa [q] using order
  · rw [effectFlip hp l r]
    apply List.mem_flatMap.mpr
    refine ⟨q,List.mem_filter.mpr ⟨subsetsComplete bounded (fromSubset (beq_iff_eq.mpr hq)),?_⟩,
      effectsAtMember bounded hq r l⟩
    simp only [q, invXor, decide_eq_true_eq]
    omega

theorem effectForbidBound {n t : Nat} {ws : List Nat} {p : Nat} (hp : p &&& n = p) (l r : Bool) :
    BelowBits (effectAt n t ws p l r).forbid n := by
  have lp : BelowBits p n := fromSubset (beq_iff_eq.mpr hp)
  have rp : BelowBits (minusBits n p) n := by
    rw [complementXor hp]
    exact fromSubset (beq_iff_eq.mpr (xorBound hp))
  cases l <;> cases r <;> simp [effectAt,effectFor,chosen, lp, rp, belowZero,orBelow lp rp]

theorem improvesEffect {small large : Effect} {b : Nat} (h : covers large small = true)
    (avoids : b &&& small.forbidden = 0) :
    b &&& large.forbidden = 0 ∧ BelowBits (evalEffect (asCut small) b) (evalEffect (asCut large) b) ∧
      BelowBits large.forbidden small.forbidden := by
  obtain ⟨h1,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp h1
  have lower := fromSubset hf
  refine ⟨?_,?_,lower⟩
  · rw [Nat.and_comm b large.forbidden]
    exact fitsBelow lower (by rwa [Nat.and_comm])
  · have m := meetBelow (fromSubset hl) (belowRefl b)
    rw [Nat.and_or_distrib_right] at m
    change BelowBits (small.fixed ||| (small.extra &&& b)) (large.fixed ||| (large.extra &&& b))
    refine orBelow (belowTrans (fromSubset hs) (belowOrL _ _)) (belowTrans m ?_)
    exact belowJoin cutMaskLower (belowRefl _)

structure ScopeCertificate (s : Scope) (effects : List Effect) (needs : List Need) : Prop where
  coverEffects : ∀ e ∈ effectSeeds s, Has effects (fun larger => covers larger e = true)
  coverPairs : ∀ e ∈ effects, ∀ f ∈ effects, validPair s e f = true →
    Has needs (fun r => needCovers r (needFor s e f) = true)
  closedNeeds : needs.all (fun r => !possible s r) = true

theorem certifiedScope {s : Scope} {effects : List Effect} {needs : List Need}
    (h : ScopeCertificate s effects needs) (bounded : s.negative < 512)
    {b gx gy : Nat} (hb : GateFrom (inputs ++ [s.first]) b)
    (hx : GateFrom (inputs ++ [s.first,b]) gx) (hy : GateFrom (inputs ++ [s.first,b]) gy)
    (zx : gx &&& s.negative = 0) (zy : gy &&& s.negative = 0)
    (hh : BelowBits s.target (gx ||| gy)) : False := by
  have xg : GateFrom ((inputs ++ [s.first]) ++ [b]) gx := by rw [List.append_assoc]; exact hx
  have yg : GateFrom ((inputs ++ [s.first]) ++ [b]) gy := by rw [List.append_assoc]; exact hy
  obtain ⟨p,lp,rp,hp,xv,xc⟩ := safeGateHasEffect xg zx (target:=s.target)
  obtain ⟨q,lq,rq,hq,yv,yc⟩ := safeGateHasEffect yg zy (target:=s.target)
  let x := effectAt s.negative s.target (inputs ++ [s.first]) p lp rp
  let y := effectAt s.negative s.target (inputs ++ [s.first]) q lq rq
  obtain ⟨ex,he,hxe⟩ := h.coverEffects (asEffect x) (effectSeedComplete bounded hp lp rp)
  obtain ⟨ey,hf,hye⟩ := h.coverEffects (asEffect y) (effectSeedComplete bounded hq lq rq)
  obtain ⟨xeZero,xeBelow,xeForbid⟩ := improvesEffect hxe xv
  obtain ⟨yeZero,yeBelow,yeForbid⟩ := improvesEffect hye yv
  have joined : BelowBits s.target ((gx &&& s.target) ||| (gy &&& s.target)) := by
    simpa only [Nat.and_or_distrib_right,Nat.and_self] using meetBelow hh (belowRefl s.target)
  have full : BelowBits s.target (evalEffect (asCut ex) b ||| evalEffect (asCut ey) b) :=
    belowTrans joined (belowJoin (belowTrans xc xeBelow) (belowTrans yc yeBelow))
  obtain ⟨wanted,avail⟩ : BelowBits (needFor s ex ey).rows b ∧
      BelowBits (needFor s ex ey).rows (ex.extra ||| ey.extra) := requiredByEffects full
  obtain ⟨r,hr,hsmall⟩ := h.coverPairs ex he ey hf (toSubset avail)
  obtain ⟨rows,neg⟩ := Bool.and_eq_true_iff.mp hsmall
  have availSmall : BelowBits r.rows b := belowTrans (fromSubset rows) wanted
  have avoidPair : b &&& (needFor s ex ey).forbidden = 0 := by
    change b &&& (ex.forbidden ||| ey.forbidden) = 0
    rw [Nat.and_or_distrib_left,xeZero,yeZero]
    decide
  have avoidSmall : b &&& r.forbidden = 0 := by
    have conj : (needFor s ex ey).forbidden &&& b = 0 := by rwa [Nat.and_comm]
    have small : r.forbidden &&& b = 0 := fitsBelow (fromSubset neg) conj
    simpa only [Nat.and_comm] using small
  have sideNeg : BelowBits (needFor s ex ey).forbidden s.negative :=
    orBelow (belowTrans xeForbid (effectForbidBound (t:=s.target) (ws:=inputs ++ [s.first]) hp lp rp)) (belowTrans yeForbid (effectForbidBound (t:=s.target) (ws:=inputs ++ [s.first]) hq lq rq))
  have smallNeg := belowMeetEq (belowTrans (fromSubset neg) sideNeg)
  have lt : r.forbidden < 512 :=
    lt_of_le_of_lt (by rw [←smallNeg]; exact Nat.and_le_right) bounded
  have yes := possibleOfGate lt hb avoidSmall availSmall
  have no := List.all_eq_true.mp h.closedNeeds r hr
  simp [yes] at no

theorem checkedScopeCertificate {s : Scope} (h : noPartialCircuit s = true) :
    ScopeCertificate s (effectFrontier s) (combine s (effectFrontier s) []) :=
  ⟨fun _ h => effectCovered h, fun _ e _ f v => combineMakes s _ [] e f v, h⟩
def ScopedLE (n t x y : Nat) : Prop :=
  (∀ i, n.testBit i = true → y.testBit i = true → x.testBit i = true) ∧
  (∀ i, t.testBit i = true → x.testBit i = true → y.testBit i = true)

theorem scopedRefl (n t x : Nat) : ScopedLE n t x x :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem scopedJoin {n t a b c d : Nat} (h : ScopedLE n t a c) (j : ScopedLE n t b d) :
    ScopedLE n t (a ||| b) (c ||| d) := by
  constructor
  · intro i row gate
    simp only [Nat.testBit_or,Bool.or_eq_true] at gate ⊢
    exact gate.elim (fun x => Or.inl (h.1 i row x)) (fun x => Or.inr (j.1 i row x))
  · intro i row gate
    simp only [Nat.testBit_or,Bool.or_eq_true] at gate ⊢
    exact gate.elim (fun x => Or.inl (h.2 i row x)) (fun x => Or.inr (j.2 i row x))

theorem scopedMeet {n t a b c d : Nat} (h : ScopedLE n t a c) (j : ScopedLE n t b d) :
    ScopedLE n t (a &&& b) (c &&& d) := by
  constructor
  · intro i row gate
    simp only [Nat.testBit_and,Bool.and_eq_true] at gate ⊢
    exact ⟨h.1 i row gate.1,j.1 i row gate.2⟩
  · intro i row gate
    simp only [Nat.testBit_and,Bool.and_eq_true] at gate ⊢
    exact ⟨h.2 i row gate.1,j.2 i row gate.2⟩

theorem scopedLiftOr {n t : Nat} {xs ys : List Nat} {x : Nat}
    (h : OrFrom xs x) (related : List.Forall₂ (ScopedLE n t) xs ys) :
    ∃ y, OrFrom ys y ∧ ScopedLE n t x y := by
  induction h generalizing ys with
  | nil =>
    cases related
    exact ⟨0,.nil,scopedRefl _ _ _⟩
  | skip h ih =>
    cases related with
    | cons hHere hRest =>
      obtain ⟨y,hy,hd⟩ := ih hRest
      exact ⟨y,.skip hy,hd⟩
  | take h ih =>
    cases related with
    | cons hHere hRest =>
      obtain ⟨y,hy,hd⟩ := ih hRest
      exact ⟨_,.take hy,scopedJoin hHere hd⟩

theorem scopedLiftGate {n t : Nat} {xs ys : List Nat} {x : Nat}
    (h : GateFrom xs x) (related : List.Forall₂ (ScopedLE n t) xs ys) :
    ∃ y, GateFrom ys y ∧ ScopedLE n t x y := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  obtain ⟨a,ha,la⟩ := scopedLiftOr hl related
  obtain ⟨b,hb,rb⟩ := scopedLiftOr hr related
  exact ⟨a &&& b,⟨a,b,ha,hb,rfl⟩,scopedMeet la rb⟩

theorem scopedPrefix (n t : Nat) (ws : List Nat)
    {xs ys : List Nat} (h : List.Forall₂ (ScopedLE n t) xs ys) :
    List.Forall₂ (ScopedLE n t) (ws ++ xs) (ws ++ ys) := by
  induction ws with
  | nil => exact h
  | cons x ws ih => exact List.Forall₂.cons (scopedRefl n t x) ih

theorem scopedSafety {n t x y : Nat} (h : ScopedLE n t x y) (zero : x &&& n = 0) : y &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hN : n.testBit i
  · simp [Nat.testBit_and,hN]
  · have old := congrArg (fun v => v.testBit i) zero
    simp only [Nat.testBit_and,hN,Bool.and_true,Nat.testBit_zero] at old
    have dont : y.testBit i = false := Bool.eq_false_of_not_eq_true (by
      intro one
      have := h.1 i hN one
      simp [old] at this)
    simp [Nat.testBit_and,hN,dont]

theorem transportScope {s : Scope} {effects : List Effect} {needs : List Need}
    (cert : ScopeCertificate s effects needs) (bound : s.negative < 512)
    {a b x y : Nat} (ha : ScopedLE s.negative s.target a s.first)
    (hb : GateFrom (inputs ++ [a]) b)
    (hx : GateFrom (inputs ++ [a,b]) x) (hy : GateFrom (inputs ++ [a,b]) y)
    (zx : x &&& s.negative = 0) (zy : y &&& s.negative = 0)
    (target : BelowBits s.target (x ||| y)) : False := by
  obtain ⟨b',hb',comp⟩ := scopedLiftGate hb (scopedPrefix _ _ inputs (.cons ha .nil))
  have p := scopedPrefix _ _ inputs (.cons ha (.cons comp .nil))
  obtain ⟨x',hx',xc⟩ := scopedLiftGate hx p
  obtain ⟨y',hy',yc⟩ := scopedLiftGate hy p
  apply certifiedScope cert bound hb' hx' hy' (scopedSafety xc zx) (scopedSafety yc zy)
  intro i bit
  exact (scopedJoin xc yc).2 i bit (target i bit)

theorem maxSideSafe (f : Nat) (ws : List Nat) : maxSide f ws &&& f = 0 := by
  induction ws with
  | nil => simp [maxSide]
  | cons x xs ih =>
    change (if x &&& f == 0 then x ||| maxSide f xs else maxSide f xs) &&& f = 0
    by_cases h : x &&& f = 0
    · simp [h, Nat.and_or_distrib_right, ih]
    · simpa [h] using ih

theorem minusSelfMeet (a n : Nat) : a &&& minusBits n (a &&& n) = 0 := by
  exact (minusPartition (l:=a) (r:=0) (negative:=n) (by simp)).1

theorem meetBoundPartition {x y n : Nat} (hx : x &&& minusBits n (x &&& n) = 0)
    (hy : y &&& (x &&& n) = 0) : (x &&& y) &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have p := congrArg (fun z : Nat => z.testBit i) hx
  have q := congrArg (fun z : Nat => z.testBit i) hy
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,minusBits] at p q ⊢
  generalize x.testBit i = b at p q ⊢
  generalize y.testBit i = c at p q ⊢
  generalize n.testBit i = s at p q ⊢
  cases b <;> cases c <;> cases s <;> simp_all

theorem cutSafe {n p x y : Nat} (hp : p &&& n = p) (hx : x &&& p = 0)
    (hy : y &&& minusBits n p = 0) : (x &&& y) &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun z : Nat => z.testBit i) hp
  have h2 := congrArg (fun z : Nat => z.testBit i) hx
  have h3 := congrArg (fun z : Nat => z.testBit i) hy
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,minusBits] at h1 h2 h3 ⊢
  generalize n.testBit i = v at h1 h2 h3 ⊢
  generalize p.testBit i = w at h1 h2 h3
  generalize x.testBit i = b at h2 ⊢
  generalize y.testBit i = c at h3 ⊢
  cases v <;> cases w <;> cases b <;> cases c <;> simp_all

theorem exactNegative {g candidate n : Nat} (h : BelowBits g candidate)
    (hAvoid : candidate &&& minusBits n (g &&& n) = 0) : candidate &&& n = g &&& n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hB := h i
  have h0 := congrArg (fun z : Nat => z.testBit i) hAvoid
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,minusBits] at h0 ⊢
  generalize n.testBit i = p at h0 ⊢
  generalize g.testBit i = b at h0 hB ⊢
  generalize candidate.testBit i = c at h0 hB ⊢
  cases p <;> cases b <;> cases c <;> simp_all

def code : Array Nat := #[0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121, 243, 244, 246, 247, 252, 253, 255, 256, 270, 271, 273, 274, 279, 280, 282, 283, 324, 325, 327, 328, 333, 334, 336, 337, 351, 352, 354, 355, 360, 361, 363, 364, 729, 730, 732, 733, 738, 739, 741, 742, 756, 757, 759, 760, 765, 766, 768, 769, 810, 811, 813, 814, 819, 820, 822, 823, 837, 838, 840, 841, 846, 847, 849, 850, 972, 973, 975, 976, 981, 982, 984, 985, 999, 1000, 1002, 1003, 1008, 1009, 1011, 1012, 1053, 1054, 1056, 1057, 1062, 1063, 1065, 1066, 1080, 1081, 1083, 1084, 1089, 1090, 1092, 1093, 2187, 2188, 2190, 2191, 2196, 2197, 2199, 2200, 2214, 2215, 2217, 2218, 2223, 2224, 2226, 2227, 2268, 2269, 2271, 2272, 2277, 2278, 2280, 2281, 2295, 2296, 2298, 2299, 2304, 2305, 2307, 2308, 2430, 2431, 2433, 2434, 2439, 2440, 2442, 2443, 2457, 2458, 2460, 2461, 2466, 2467, 2469, 2470, 2511, 2512, 2514, 2515, 2520, 2521, 2523, 2524, 2538, 2539, 2541, 2542, 2547, 2548, 2550, 2551, 2916, 2917, 2919, 2920, 2925, 2926, 2928, 2929, 2943, 2944, 2946, 2947, 2952, 2953, 2955, 2956, 2997, 2998, 3000, 3001, 3006, 3007, 3009, 3010, 3024, 3025, 3027, 3028, 3033, 3034, 3036, 3037, 3159, 3160, 3162, 3163, 3168, 3169, 3171, 3172, 3186, 3187, 3189, 3190, 3195, 3196, 3198, 3199, 3240, 3241, 3243, 3244, 3249, 3250, 3252, 3253, 3267, 3268, 3270, 3271, 3276, 3277, 3279, 3280, 6561, 6562, 6564, 6565, 6570, 6571, 6573, 6574, 6588, 6589, 6591, 6592, 6597, 6598, 6600, 6601, 6642, 6643, 6645, 6646, 6651, 6652, 6654, 6655, 6669, 6670, 6672, 6673, 6678, 6679, 6681, 6682, 6804, 6805, 6807, 6808, 6813, 6814, 6816, 6817, 6831, 6832, 6834, 6835, 6840, 6841, 6843, 6844, 6885, 6886, 6888, 6889, 6894, 6895, 6897, 6898, 6912, 6913, 6915, 6916, 6921, 6922, 6924, 6925, 7290, 7291, 7293, 7294, 7299, 7300, 7302, 7303, 7317, 7318, 7320, 7321, 7326, 7327, 7329, 7330, 7371, 7372, 7374, 7375, 7380, 7381, 7383, 7384, 7398, 7399, 7401, 7402, 7407, 7408, 7410, 7411, 7533, 7534, 7536, 7537, 7542, 7543, 7545, 7546, 7560, 7561, 7563, 7564, 7569, 7570, 7572, 7573, 7614, 7615, 7617, 7618, 7623, 7624, 7626, 7627, 7641, 7642, 7644, 7645, 7650, 7651, 7653, 7654, 8748, 8749, 8751, 8752, 8757, 8758, 8760, 8761, 8775, 8776, 8778, 8779, 8784, 8785, 8787, 8788, 8829, 8830, 8832, 8833, 8838, 8839, 8841, 8842, 8856, 8857, 8859, 8860, 8865, 8866, 8868, 8869, 8991, 8992, 8994, 8995, 9000, 9001, 9003, 9004, 9018, 9019, 9021, 9022, 9027, 9028, 9030, 9031, 9072, 9073, 9075, 9076, 9081, 9082, 9084, 9085, 9099, 9100, 9102, 9103, 9108, 9109, 9111, 9112, 9477, 9478, 9480, 9481, 9486, 9487, 9489, 9490, 9504, 9505, 9507, 9508, 9513, 9514, 9516, 9517, 9558, 9559, 9561, 9562, 9567, 9568, 9570, 9571, 9585, 9586, 9588, 9589, 9594, 9595, 9597, 9598, 9720, 9721, 9723, 9724, 9729, 9730, 9732, 9733, 9747, 9748, 9750, 9751, 9756, 9757, 9759, 9760, 9801, 9802, 9804, 9805, 9810, 9811, 9813, 9814, 9828, 9829, 9831, 9832, 9837, 9838, 9840, 9841]
def maskRows : Nat := 0x361b0d86c361b0d86c361b0d86c361b0d86c361b000000000ffffc01ffffd7c375f0dfffff5fffffebf5fafd7fffffafffffe000000001ffff803ffffaf86ebe1bffffebfffffffffffffffffffffffffc000000000361b0006c361b0186c00000006c061b0d86c361b0d86c361b0d8000000005168a00e3f1c06c361800000001f1f8f47e3f1e8b45a2d1f8fc7000000000afd7c01dfff86d86db00000001be3ffffffffffffffffffffffe0000000001b0d800361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c000000003ffff007ffff5f6df7c37ffffd7fffffaff7fbf5fffffebfffff8000000007fffe00ffffebedbef86fffffaffffffffffffffffffffffffff00000002d028b47e051f86c361b0d86c363f0d8fc361b0d8fc3e3f1f87c7e00000000bffff817ffffaf86ebe1bffffebfffffd7ebf5faffffff5fffffc0000000b7ffff1ffffff5f0dd7c37ffffdffffffffffffffffffffffffff80000000287c3e3f0f8fc36000d80000001f8007e1b0d86c3e1f0f8fc3e3f000000005a2d140b45a28000000000000000000028b45a2d168b45a2d168a00000000b5faf8febfff0d801b600000007e00ffffffffffffffffffffffc0000000b43e3f1f87c7e1b0d86c361b0d8fc363f0d86c363f0f8fc7e1f1f800000002ffffe05ffffebedbef86fffffaffffff5feff7ebfffffd7fffff00000002dffffc7fffffd7db7df0dfffff7fffffffffffffffffffffffffe00000005a05168fc0e3f0d86c361b0d86c7e1f1f86c361b1f87c7e3f0f8fc000000017ffff03fffff5f0dd7c37ffffd7fffffafd7ebf5fffffebfffff800000016ffffe3fffffebe1baf86fffffbffffffffffffffffffffffffff0000000050f87c7e1f1f86c061b00000003f038fc361b0d87c3e1f1f87c7e00000000b45a281f8fc701b0d8600000000fc7e3d1f8fc7a2d168b47e3f1c000000016bf5f1ff7ffe1b61b6c0000000ff8fffffffffffffffffffffff80000001687c7e3f0f8fc361b0d86c361b1f87c7e1b0d86c7e1f1f8fc3e3f000000005ffffc0fffffd7db7df0dfffff5fffffebfdfefd7fffffafffffe00000005bffff8ffffffafb6fbe1bffffeffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d86c361b0d86c361b0d86c361b0d86c361b0d86c000000003ffff007ffff5f0dd7c37ffffd7fffffafd7ebf5fffffebfffff8000000007fffe00ffffebe1baf86fffffaffffffffffffffffffffffffffffd17ff45afd7fff5fffffc07ff0000001ff01fffff5fffd7ebf5fffd7fff45a2d168b45a2d178fc701b0d86000000007c7e3d1f8fc7a2d168b47e3f1fff45ffd16bf5ffff7fffff61ffc0000007ff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168145a3f038fc361b0d86c361b1f87c7e1b0d86c7e1f1f8fc3e3f000000005ffffc0fffffd7c375f0dfffff5fffffebf5fafd7fffffafffffe00000005bffff8ffffffaf86ebe1bffffeffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc00000000000000000001ffffffc0000007fc01c5
def rowOffsets : Nat := 0xc39e1af09f833c0fdfd6f79782bb6dcf6dff6c9b5edabed2b681b36d976c73627b005796b4b592abcd572a8152ca7c52fa91b46fa1e4ff27a93ba9cdcdde6c733297dcb1254927491b47da3c71d08dc466230d1848b9458226f12a87543321510888324126036fe07d2be21ea6f14770bb31d5ae8a738b905c1edd86dcb615a96d0b67ab361982c9d64731e98b0c3d60cb01178eba25bf2d7d678b25578aae9500a6051727bd3629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c53629b14d8a6c535698e4b8a57d2668fb46122ad0fa83f3ff9f3cf6277d3a69cbce406fc3681a6ccf26392fc96e4af253927c92e48f24391fc8ee46f234f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c67831d17d0b7c56227f12388a43e81bb0bd85b42da16d0b685b42da16d0b685b42da16d0aa04501a809403d01e80f407a02380a4030000
def usedIndices : Nat := 0x4b4b4b064b4b4b4b4b4b4b064b4b4b4b4b4b4b4b4b4b4b4b4b4b4b064b4b4b4b4b4b4b064b084b064b4b4b064b084b064b084b064b4b4b064b084b064b084b064b4b4b064b084b06bebebebebebebebebebebebebebebebebebe4c4c4cbebebe4c4c4c0a4c0abebebe0a4c0ae3e34b4be34b064b4b4b4be3e34b4be34b064b4b4b4bbebebebececebececebebebebececebececee3e34b4be34b064c4c4cbecece4c5c5c0a4c0abecece0a5c1635354b4b354b0635354b4b354b0635354b4b354b0635354b4b354b06d2bed2bececed2ce4ed2bed2bececed2ce4e35354b4b354b06644c64becece645c1d0a4c0abecece0a5c16bebebebebebebebebe0fbe0f0fbe0f0fbe0f4c4c4cbebebe4c4c4c0a0a0a0a0a0a0a0a0a77775f5f775f064b4b4b4b77775f5f775f064b4b4b4bbebebebececebececebebebebececebecece77775f5f775f064c4c4cbecece4c5c5c0a0a0a0ac2c20a191635353535600835600635353535606035600635353535600835600635353535600835600661616161d3d361d34e10611010d39810d34e35353535600835600653535361d3d3534f1d0a0a0a0a28980a4f16e3e3e3d0e3e3e3d0e3e3dfd15d5d5e634b4b4b4b4b4b4b4b4b4b4b4b4b4b01017d7d19194b4b4b0635354b064b4b4b063535350635353507353535074b4b4b06353503070c0c0d1dbebebe79bebebe794c014c4c01794c014c4c01794b4b68687474686874744b4b0101010101010101010101013535354b063568e43574063568e435740635353506d208d207d208d2073535354b06640109640107640109640107bebe7777be777bbebe7777be777b4c4c4c77774c047b0a0a0a0a81810a0e225f5f5f5f686874747171828283835f5f5f5f0101010101010a7f7f0a52520a0e0e35353535606035600635dcd435767635780635d56935101035119a3535353535353535066176083576766176076176083576766176073535353560603560060505093576760503070a0d9b0a0c0c0a0d1de5e5e5d0e544e58ee5e550505d8f50504b4b4b064b4b4b4b4b4b4b064b4b4b4b85858585858585854b4b4b0685855050151518504b084b064b4b4b064b084b064b084b061a1a1a1e1a1b1a1e4b084b061a1a1e1d1c1f1e1dbebebebe8585be8517bebebebe8585be85174c4c4cbe85854c50170a4c0abe85850a5050e3e34b4be34b06737312128686e373131212e3868b4b4b4b4bbe1212be8585be8585be1212be8585be8585e3e34b4be34b064c8787be85854c86860a878fbe85850a868e35354b4b354b063573621212358617357313121235861e35354b4b354b06d21225be8585d28517d21225be8585d2851735354b4b354b0664871fbe85856486170a871fbe85850a861dbebebebe9494be94360fbe0f0f94210f94364c4c4cbe94944c50360a0a0a0a95aa0a502277775f5f775f0673731212868677d61324247718364b4b4b4bbe1212be8585be8585be1212be8585be858577775f5f775f064c8787be85854c86860a8daa0a15150a1822353535356008356006355757351212351e1e355713352627351e1e353535356008356006611225611a1a611a1e101227101a1b101a1e35353535600835600653201f611a1a531e1d0a201f0a1c1f0a1e1da8a874745b5ba8a874740101010101015b5b0101010101014b4b4b064a4a4a4a4b4b4b064a4a4a4a4a4a4a4a4a4a4a4a01cfcf01cf794a4a4a4a01cfcf01cf794b084b064b4b4b064b084b06a8c07c74c006c0c05bc006a8c07c74c00601dd0901dd07c0c05bc00601dd0901dd075b5bbe4abe4a4a4a5b4a5bbe4abe4a4a4a5b4a5b0101be4abe4a4a4a5b4a5b0a4a0a4a4a4a0b4a0be3e34a4ae34a064a4a4a4ae3e34a4ae34a064a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4ae3e34a4a024a7a4a4a4a4a4a4a4a4a4a0a4a0a4a4a4a0b4a8a35354a4a354a0635354a4a354a0635354a4a354a0635354a4a5b4a06d24ad24a4a4a5b4ac4d24ad24a4a4a5b4ac435354a4a024a07d24ad24a4a4a5b4ac40a4a0a4a4a4a0b4a1da8a87474be4dbe4d4d4dde4dde0f4d0f0f4d0f0f4d0f010101010101be4dbe4d4d4dde4dde0a0a0a0f0a0f0b0a0b77775f5f775f064a4a4a4a77775f5f775f064a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a777752c5c502c57a4a4a4a4a4a4a4a4a4a0a0a0a0ac5c50bc52235353535600835600635353535606035600635353535600835600635353535c17c78c106616161c1c1c16bc19a10611084c19811c198353535056a09026a07616161c1c1c16bc19a0a0a0a0d28980b281d4b4be3e34be306e3e34be306010101010101e3e34be306010a0a010a164b4b4b4b4b4b4b4b014c4c014c4c010a0a010a0a4b4b4b06353535064b4b4b0635354b350635354b350635354b350601646401640635354b3506010a0a010a164b4b4b4b4b064b4b4b064b4b4b4b4b064b4b4b0635353506350835063508350635354b064b084b064b084b0635354b064b084b064b084b064b4b5f5f77775f77065f5f77775f77060101010101015f5f77775f77060a0a0a0a0a0a0b0a165f5f5f5f0f0f0f0f0f0f4c4c4c4c4c4c0a0a0a0a0a0a0a0a0a35353535606035600635350835353535350635106935101035104e3535353535356035066035083535356035066035083535356035063535350505050205066035083535356035060a0a980a0a0a0b0a16a8a8747412125b128ba8121374128b01010101010112125b128b01898f0189504b4b4b064a4a4a4a4b4b4b064a4a4a4a121212121212121201cfcf01cf79121212120115150115504b084b064b4b4b064b084b06a8c07c74c00612125b121ea8121374121e01dd0901dd0712125b121e011c1f011c1d5b5bbe4abe4a12125b1217be4abe4a12125b12170101be4abe4a12125b12170a4a0a4a12120b1250e3e34a4ae34a06121212121212e312131212e3128b4a4a4a4a4a12124a12124a12124a12124a12124a1212e3e34a4a024a7a4a12124a12124a12120a128f4a12120b128e35354a4a354a063512251212351217351213121235121e35354a4a5b4a06d212254a12125b1217d212254a12125b121735354a4a024a07d212254a12125b12170a121f4a12120b121da8a87474be4dbe4d1212de12360f4d0f0f12130f1236010101010101be4dbe4d1212de12360a0a0a0f89aa0b892277775f5f775f0612121212121277121324247724364a4a4a4a4a12124a12124a12124a12124a12124a1212777752c5c502c57a4a12124a12124a12120a15aa0a15150b152235353535600835600635122535121235121e35121335262735261e35353535c17c78c106611225c112126b121e10122784121311121e353535056a09026a07611225c112126b121e0a1c1f0d1c1f0b1c1da8a874747474a8a874740101010101010101010101010101014b4b4b064b4b4b4b4b4b4b06c7c7c7c7c7c7c7c7c7c7c7c701656501cc79c7c701545401656501cc794b084b064b4b4b064b084b06a8c87c74c807c8c874c807a8c87c74c807016c09015107c8c8015107016c090151077474bebebec7c7c7d8c7d8bebebec7c7c7d8c7d80101014c4c4cc7c7c75854580a4c0ac7c7c70b540be3e34b4be34b064b4b4b4be3e34b4be34b06c7c7c7c7bebebec7c7c7c7c7c7bebebec7c7c7c7c7c7e3e3c7c702547a4c4c4cc7c7c75454540a4c0ac7c7c70b548a35354b4b354b0635354b4b354b0635354b4b354b063535c7c755c707d2bed2c7c7c755c746d2bed2c7c7c755c7463535c7c7025407644c64c7c7c766541d0a4c0ac7c7c70b541da8a87474bebebec9c9c96dc96d0fbe0f0fc90f0fc90f0101010101014c4c4cc9c9c95858580a0a0a0f0f0f0b0b0b77775f5f775f064b4b4b4b77775f5f775f06c7c7c7c7bebebec7c7c7c7c7c7bebebec7c7c7c7c7c7777752565602cc7a4c4c4cc7c7c75454540a0a0a0f56560b192235353535600835600635353535606035600635353535600835600635353535ca7c78ca07616161cacacae1ca4610611084ca9811ca4635353505e009025107535353cacacac3c31d0a0a0a0d28980bba1d74749c9c749c9d9c9c749c9d0101010101019c9c01299d012a2a019ea04b4b4b4b4b4b4b4b4b4b016565010202010101012a2a0119194b4b4b0635354b064b4b4b06353574350735357435073535743507016c6c0102073535010307010c0c010d1d7474bebed879bebed8790101014c014c0201794c014c0201794b4b68687474686874740101010101010101010101010101013535354b063568e43574063568e435740635355507d2085507d208550735350201076401090201076401090201077474bebe77776d777bbebe77776d777b0101010101014c4c4c777702047b0a0a0a0f2a2a0b0e225f5f5f5f686874747171828283835252520202020101010101010a7f7f0f2a2a0b0e0e35353535606035600635dcd435767635780635d56935101035119a3535353535357835076176083576767876076176083576767876073535350505050202070505093576760203070a0d9b0c0c0c0b0d1da8a874742b2b742b2da82b44742b2d0101010101012b2b01502d012c8f01502d4b4b4b064b4b4b4b4b4b4b06c7c7c7c72b2b2b2b2b2b2b2b01656501cc792b2b01505001151501182d4b084b064b4b4b064b084b06a8c87c74c8071a1a741a1ea81a1b741a1e016c090151071a1a011e1d011c1f011e1d7474bebebec72b2bd82b17bebebec72b2bd82b170101014c4c4cc72b2b5850170a4c0ac72b2b0b502de3e34b4be34b06737312128686e373131212e3868bc7c7c7c7be1212c72b2bc72b2bbe1212c72b2bc72b2be3e3c7c702547a4c8787c72b2b5454540a878fc72b2b0b542d35354b4b354b063573621212358617357313121235861e3535c7c755c707d21225c72b2b552b17d21225c72b2b552b173535c7c702540764871fc72b2b6654170a871fc72b2b0b541da8a87474bebebec92b2b6d2b2d0fbe0f0f2b210f2b2d0101010101014c4c4cc92b2b58502d0a0a0a0f2caa0b502277775f5f775f0673731212868677d6132424771836c7c7c7c7be1212c72b2bc72b2bbe1212c72b2bc72b2b777752565602cc7a4c8787c72b2b5454540a8daa0f15150b1822353535356008356006355757351212351e1e355713352627351e1e35353535ca7c78ca07611225ca1a1ae11a1e101227841a1b111a1e35353505e00902510753201fca1a1ac31e1d0a201f0d1c1f0b1e1d4b4b4b064b4b4b4b4b4b4b064b4b4b4b4b4b4b4b4b4b4b4b4b4b4b064b4b4b4b4b4b4b064b084b064b4b4b064b084b064b084b064b4b4b064b084b064b084b064b4b4b064b084b06bebebebebebebebebebebebebebebebebebe4c4c4cbebebe4c4c4c0a4c0abebebe0a4c0ae3e34b4be34b064b4b4b4be3e34b4be34b064b4b4b4bbebebebececebececebebebebececebececee3e34b4be34b064c4c4cbecece4c5c5c0a4c0abecece0a5c1635354b4b354b0635354b4b354b0635354b4b354b0635354b4b354b06d2bed2bececed2ce4ed2bed2bececed2ce4e35354b4b354b06644c64becece645c1d0a4c0abecece0a5c16bebebebebebebebebe0fbe0f0fbe0f0fbe0f4c4c4cbebebe4c4c4c0a0a0a0a0a0a0a0a0a77775f5f775f064b4b4b4b77775f5f775f064b4b4b4bbebebebececebececebebebebececebecece77775f5f775f064c4c4cbecece4c5c5c0a0a0a0ac2c20a191635353535600835600635353535606035600635353535600835600635353535600835600661616161d3d361d34e10611010d39810d34e35353535600835600653535361d3d3534f1d0a0a0a0a28980a4f164a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a30304a30314a4a30304a30314a4a4a4a4a4a4a4a4a4a4a30304aa4314a4a4a4aa5a54a32374a4a4a4a6e6e4a3f3f3f3f4a4a4a4a6e6e4a3f3f4a4a4a4a6e6e4a3f3f01014a4a4a4a3e3e4a19194a4a4a4a41414a3fb24a4a30304a3f064a4a4a4a41414a3fb24a4a30304a30064a4a30304a30074a4a30304a30074a4a4a4a41414a3fb24a4a30304a03074a4a4a4a0c0c4a0d1d4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4adadada31dadada314a4a4a4a3a013a3a01313a013a3a01313f3fabab7474abab74743f3f0101010101010101010101014949493f0649ab2e49740649ab2e4974064949490649084907490849074949493f063b01093b01073b01093b01074a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a3c3c30303c30313c3c30303c30314a4a4a4a4a4a4a4a4a3a3a3a30303a04313e0a3e0a81813e0e224d4d4d4dbdbd4d4040abab74744da2a24d82824d83834d4d4d4dbdbd4d40400101010101010a7f7f0a3e3e0a0e0ec142c1424242c1409a3d382e3030303d7806c12fa3421010c1119a3d303d3030303d30063d30083030303d30073d30083030303d3007c142c1424242c1409a3b05093030303b0307280d450a0c0c280d1d12121212121212121212121212121212121212121212121212121212121212121212121212121212a6a612a6a712121212a64712a68e12121212121212121212121212a6a612343412121212338f123434121212127272121417121212121212121414121212127272121417121212121212121212121212128585128585121212128585128585121212127272121417121212128585123434121212121515121834121212122325121e17121212121212121e17121212122325121e17121212121225121217121212121a1a121a1e121212121a1b121a1e121212122325121e17121212121a1a121e1d121212121c1f121e1d12121212121212121212121212121212121212121212121212121212121212121212121259125912858559851759125912858559851712121212121212121259595912858559341715591512858515343412121212121212148b12acac12121212868612ac1312121212868b12121212121212121212121212858512858512121212858512858512121212121212148b59878712858559343433878f12858533343412121212121212141e12ac3912121212861712ac1312121212861e12121212121212121723122512858523851723122512858523851712121212121212141e1c871f1285851c34171c871f1285851c341d1212121212121212121212121212121212121212121212121212121212121212121212125912591294945994362412241294212494361212121212121212125959591294945934341515151533aa15342212121212727212143612acac12121212868612ac13122424121836121212121212121212121212128585128585121212128585128585121212127272121436598787128585593434338daa151515331822121212129925121e1e123939121212121e1e123913122627121e1e12121212122512121e991225121a1a991a1e261227121a1b261a1e121212129925121e1e1c201f121a1a1c1e1d1c201f1c1c1f1c1e1dabab74743f3fabab7474010101010101010101010101010101e6e6bb31c7c7bbbbe6e6bb31c7c7c7c7c7c7c7c7c7c7c7c7013a3a01ae31c7c7015454013a3a01ae31490855074949550749085507ab492e74490749493f4907ab492e744907013b090151074949015107013b090151073f3fcdc7cdc7c7c73fc73fcdc7cdc7c7c73fc73f010101484848c7c7c7b354b32a482ac7c7c71954193030c7c730bb31c7c7bbbb3030c7c730bb31c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c73030c7c7295431484848c7c7c75454542a482ac7c7c73254373030c7c730bb073030c7c730bb073030c7c730bb073030c7c73fc70741c741c7c7c73fc74641c741c7c7c73fc7463030c7c7035407484848c7c7c766541d0c480cc7c7c70d541dabab7474bdbdbdbdbdbd40bd4082bd82a2bda283bd83010101010101484848bdbdbdb4b4b42a2a2a7f2a7f0e0e0e30303c3c30b031c7c7bbbb30303c3c30b031c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c730303a3a3a04ae31484848c7c7c75454542a2a2a2a3e3e0e1922303030303d0830b107303030303d3d30b107303030303d0830b107303030383d2e783d07424242426f6f406f461042102f6fa3116f46303030053b09035107484848426f6fb4bc1d0c0c0c0d28450dba1d2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2bac2bac862b862b2b2b2b2b2b142b2d2b2b2bac2b47862b2d2b2b2b875a873434342b2b2b2b2b2b34342d2b2b2b872c8f34342d2b2b2b2b5a5a2b14172b2b2b2b2b2b2b14142b2b2b2b5a5a2b14172b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b5a5a5a3434172b2b2b2b2b2b3434342b2b2b5a151534182d2b2b2b2b23252b1e172b2b2b2b1a1a2b1e172b2b2b2b23252b1e172b2b2bac1a39861a172b2b2b2b1a1a141a1e2b2b2bac1a1b861a1e2b2b2b871c1f341e172b2b2b2b1a1a341e1d2b2b2b871c1f341e1d2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2bac2bac862b865a2b5a2b2b2b142b2d242b24ac2b21182b2d2b2b2b875a873434345656562b2b2b34342d1515158d2caa1834221a1a1a1a99251a1e1e1a39391a1a1a1a1e1e1a391b1a26271a1e1e1a1a1a201c1f1e1e1d1c201f1e1d

def bitCount64 (x : Nat) : Nat :=
  let a := x - ((x >>> 1) &&& 6148914691236517205)
  let b := (a &&& 3689348814741910323) + ((a >>> 2) &&& 3689348814741910323)
  let c := (b + (b >>> 4)) &&& 1085102592571150095
  ((c * 72340172838076673) >>> 56) &&& 127

def indexAt (i : Nat) : Nat :=
  let row := i >>> 6
  let bit := i &&& 63
  let mask := (maskRows >>> (row <<< 6)) &&& 18446744073709551615
  if mask.testBit bit then
    let off := (rowOffsets >>> (13 * row)) &&& 8191
    let rank := bitCount64 (mask &&& ((1 <<< bit) - 1))
    (usedIndices >>> ((off + rank) <<< 3)) &&& 255
  else 0

def firstWord : Nat := 0xe5006000006080000121100000003800060002aa16400ce0b80020705000500880018030000063070008981e00040003119540180a82004441100061190000cc6800056310002818000100400007416000120300006040000000071803002040c8a042c5dd0061c2c0030c140018509000c004000442aa8020d8500085a12002c55d00043030000e0600005010000040100000001000c2402058b8a10244c10046b2b001130240019b2f000698ca00194e10008a308002d2a400068510046c4c800a66440043222000d8d10002c2810322a208181400400080000671b400314c40000000080c5a18406050020212181000b0a040e89a8205049000b15940058a8f002c16280142a3800915060040080000ea1e800748cc003a0e0001d035000e0300006a9a800350d8001a060000cd2d0006694c003349e001985c000ca268006491c00318980018a4a000c5218006283c00310980018848000c2240006090800300800015034000a1130005009000250580011a1e0008606000428380021018000d01100055118002282c001140600052320001010000040400001414000020200003200e0405000004848000000070018d82e00040002a814400cc098000a819000380e0000646a0000000700008000642a68030191001108180020d0780060944000c060000503000020100000f03800048180000e0a00005010e32070070102802040a8a040c3380061b2a0030b5240180e8a0088c1c004420a001135340058e4a000c51d0002684c000c0400000808000000000000000800a2202050988040c8a280266a4c003a67a00190450004d91a00184c100082208002922400048110042430800a26040041202000c8c1000242010322a00801110002c5878006698c00020201018b4a080c4a604042c3820116061000100040a89a0203444400b158600588cc002c060001422300081514001e034000e93a800741d0003a0a2001c064000e0280006a8bc00344ca0019c58000cd2c8006694800334360019858000c92a80064140003181c0018a46000c5218006283c00310980018842000c12280060100002a46c0015034000a0120004a8b80023838001181c000850700042030001a832000d0110004d098002280c000a8700002a2a0000d0d0000282800008100000000
def negativeWord : Nat := 0x7fc00003f400001fb00000fd000007fc00003fe00001ff00000fd000007fc00003fe00001fa00000df8000075800003fc00000fe000007f800007f800003fc00001fb00000fd000007f800003f600001bb00000ef000007e800003a600001de00000fd800002f8000017c00000be000005f000007ec000017600000be00000fd80000778000017c00000be00000ef0000074c00002fa00001cf00000e7800003bc00003bc000017f00000bf800005f400002fa000016f00000b78000057c00002ee000017700000af8000057c00002be000015f00000af800001fc00000fe000015f00000a78000053c000029e000014f00000ba800005d4000019e00000cf00000678000033c000019e00000cf000003e800001dc00000ee0000175000003b800001bc00000de000006f000002f8000017c00000be000005f000003e800001dc00000be000005f00000678000053c000019e000005f000003e800001dc00000be0000175000003b800001dc00000de000005f000002f8000017c00000be000017500000378000053c00000de000007700000378000017c00000be000007700000fd000007fc00003fc00001ff00000ff800007ac00003fe00001ff00000ff800007fc00003fe00001fa00000df800007ec00001fc00000ff00000df800007ec00003fc00001fb00000fd800007f8000037c00001fa00000f58000074c00003a600001db00000fd000002ec000017c00000be00000fd800007ec00003be00001fa00000fd8000076c000017c00001db00000f6000002f800002ee00001cf00000bf8000037c00002fe000017f00000bf800005f400002fa000016f00000b78000057c00002ee000017700000af8000057c00002be000015f00000e7800001fc00002be000014f00000a78000053c000029e000014f00000ba800005d4000019e00000cf00000678000033c000019e0000077000003b800001dc00000fa0000077000003b800001bc00000de000005f000002f8000017c00000be000005f000002f8000017c00000be000005f00000378000033c00000be000005f00000678000033c00000ee000007700000ba800001bc00000be000005f00000a78000033c00000fa000007d000002f8000033c00000fa000006f000002f8000053c00000fa000005f
def targetWord : Nat := 0xe545000530fc006193a0014ce7003800e80002ba80000de200142e7000057500001bc40021d8e007020d001e3448000333800018be0000cce0000667001011cc0041156001422f000a238800822740029856000468f000a11780071924002851c00042c5000061f800030fc000187e0000c3f0000466800030fc000187e00042c5000a147000030fc000187e001428e000e324801001e8002058a00102c6000046b00001338000019a00000e90020039001001c800800ac00400560010046800802a40040152002008d001004680010330000819800040cc000006700000334000819800080c5000406280020314001018a00040e8000207400000b14000058a00002c5000016280000b14000058a00000ea0000074800003a400081d000000e9000006a8000035400001aa00000cd000006680000334000019a00000ea000007480000338000019a00002c5000406280000b14000019a00000ea00000748000033400081d000000e9000007480000354000019a00000ce00000668000033400081d000000d500040628000035400001d200000d500000668000033400001d20070e1f000e545001431780039514007001d002e52880002ba80000de20000aea0000378801c00740021db8007020d000066a8000327c00019aa007020d000066a800511c4002915400148aa002022f000530cc002845e0004a57000e32480071924002849a00042c7000061f800030fc000187e00008cd000046680001334000858e00042c5000a126800030fc002849a001ca92000061f800802e4002058a00040cc0000266800003a4000819800000cd0020039001001c800800ac00400560010046800802a40040152002008d001004680010330000819800002c5000006680010330001018a00080c5000406280020314001018a00040e8000207400000b14000058a00002c5000016280000b1400001e200000e90000074800003a800001d200000f1000006a80000354000019c00000cd000006680000334000019a00000cd000006680000338000019a00000d5000016280000334000019c00002c50000162800003a400001d200040e8000006a80000338000019a00080c50000162800003a800001d400000cd0000162800003a800001aa00000cd0004062800003a8000019a00

def entry (w i : Nat) : Nat := (w >>> (29*i)) &&& 536870911

def verifyPair (p r : Nat) : Bool :=
  if p > r then true else
  let chosen := indexAt (code[p]! + 2 * code[r]!)
  let later := entry firstWord chosen
  let negative := entry negativeWord chosen
  let target := entry targetWord chosen
  let trueFirst := bare p &&& bare r
  chosen < 231 && subset (later &&& negative) trueFirst &&
      subset (trueFirst &&& target) later

def everyFirstCovered : Bool :=
  (List.range 512).all fun p =>
    (subsets (511 ^^^ p)).all (verifyPair p)

theorem everyFirstCoveredTrue : everyFirstCovered = true := by decide +kernel
theorem rightInComplement {p q n : Nat} (hq : q &&& n = q) (disjoint : p &&& q = 0) :
    q &&& (n ^^^ p) = q := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hn := congrArg (fun w => w.testBit i) hq
  have h0 := congrArg (fun w => w.testBit i) disjoint
  simp only [Nat.testBit_and,Nat.testBit_zero] at hn h0
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases hQ : q.testBit i <;> cases hN : n.testBit i <;> cases hP : p.testBit i <;> simp_all

theorem inNineBits {x : Nat} (h : x &&& 511 = x) : x < 512 := by
  have b : x &&& 511 ≤ 511 := Nat.and_le_right
  rw [h] at b
  omega

theorem firstCutExact {g : Nat} (hg : GateFrom inputs g) :
    ∃ p q, p &&& 511 = p ∧ q &&& 511 = q ∧ p &&& q = 0 ∧
      BelowBits g (bare p &&& bare q) ∧ (bare p &&& bare q) &&& 511 = g &&& 511 := by
  obtain ⟨l,r,hl,hr,rfl⟩ := hg
  let k := (l &&& r) &&& 511
  let d := minusBits 511 k
  let p := l &&& d
  let q := minusBits d p
  have notD : (l &&& r) &&& d = 0 := minusSelfMeet _ _
  obtain ⟨left,right⟩ := minusPartition notD
  have pd : p &&& d = p := by simp [p,Nat.and_assoc]
  have qd : q &&& d = q := by
    change (minusBits d p) &&& d = minusBits d p
    rw [complementXor pd]
    exact xorBound pd
  have dn : BelowBits d 511 := cutMaskLower
  have pn : p &&& 511 = p := belowMeetEq (belowTrans (fromSubset (beq_iff_eq.mpr pd)) dn)
  have qn : q &&& 511 = q := belowMeetEq (belowTrans (fromSubset (beq_iff_eq.mpr qd)) dn)
  have p_lt : p < 512 := inNineBits pn
  have q_lt : q < 512 := inNineBits qn
  have disjoint : p &&& q = 0 := by
    have := minusSelfMeet p d
    rwa [pd] at this
  have below : BelowBits (l &&& r) (maxSide p inputs &&& maxSide q inputs) := by
    simpa only [Nat.and_comm l r] using meetBelow (sideMax hr right) (sideMax hl left)
  have zero : (maxSide p inputs &&& maxSide q inputs) &&& d = 0 :=
    cutSafe pd (maxSideSafe p inputs) (maxSideSafe q inputs)
  have exactSigns := exactNegative below zero
  refine ⟨p,q,pn,qn,disjoint,?_,?_⟩
  · rw [bareEq p_lt,bareEq q_lt]
    exact below
  · rw [bareEq p_lt,bareEq q_lt]
    exact exactSigns

def scopeAt (i : Nat) : Scope := ⟨entry firstWord i, entry negativeWord i, entry targetWord i⟩

theorem scopesInside :
    (List.range 231).all (fun i => subset (scopeAt i).negative 511 &&
      subset (scopeAt i).target 536870400) = true := by decide +kernel

theorem scopeInside {i : Nat} (hi : i < 231) :
    BelowBits (scopeAt i).negative 511 ∧ BelowBits (scopeAt i).target 536870400 := by
  have h := List.all_eq_true.mp scopesInside _ (List.mem_range.mpr hi)
  obtain ⟨n,t⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fromSubset n,fromSubset t⟩

theorem orderedFirstScope {a p q : Nat} (hn : p &&& 511 = p) (hcomp : q &&& (511 ^^^ p) = q)
    (pq : p ≤ q) (upper : BelowBits a (bare p &&& bare q))
    (exactSigns : (bare p &&& bare q) &&& 511 = a &&& 511) :
    ∃ i < 231, ScopedLE (scopeAt i).negative (scopeAt i).target a (scopeAt i).first := by
  have p_lt : p < 512 := inNineBits hn
  have complementLt : (511 ^^^ p) < 512 := inNineBits (xorBound hn)
  have member : q ∈ subsets (511 ^^^ p) := subsetsComplete complementLt (fromSubset (beq_iff_eq.mpr hcomp))
  have group := List.all_eq_true.mp everyFirstCoveredTrue _ (List.mem_range.mpr p_lt)
  have row := List.all_eq_true.mp group _ member
  let i := indexAt (code[p]! + 2 * code[q]!)
  have hrow : (decide (i < 231) && subset ((scopeAt i).first &&& (scopeAt i).negative) (bare p &&& bare q) &&
        subset ((bare p &&& bare q) &&& (scopeAt i).target) (scopeAt i).first) = true := by
    unfold verifyPair at row
    split at row
    · omega
    · exact row
  obtain ⟨first,pos⟩ := Bool.and_eq_true_iff.mp hrow
  obtain ⟨ci,neg⟩ := Bool.and_eq_true_iff.mp first
  have hi : i < 231 := of_decide_eq_true ci
  have hn' := fromSubset neg
  have hp' := fromSubset pos
  refine ⟨i,hi,?_,?_⟩
  · intro j rowNeg picked
    have upperBit := hn' j (by simp [Nat.testBit_and,picked,rowNeg])
    have ambient := (scopeInside hi).1 j rowNeg
    have signs := congrArg (fun value => value.testBit j) exactSigns
    simpa [Nat.testBit_and,upperBit,ambient] using signs.symm
  · intro j rowPos actual
    exact hp' j (by simp [Nat.testBit_and,upper _ actual,rowPos])

theorem selectFirstScope {a : Nat} (ha : GateFrom inputs a) :
    ∃ i < 231, ScopedLE (scopeAt i).negative (scopeAt i).target a (scopeAt i).first := by
  obtain ⟨p,q,hp,hq,disjoint,upper,exactSigns⟩ := firstCutExact ha
  by_cases order : p ≤ q
  · exact orderedFirstScope hp (rightInComplement hq disjoint) order upper exactSigns
  · have swapped : q &&& p = 0 := by rwa [Nat.and_comm]
    exact orderedFirstScope hq (rightInComplement hp swapped) (by omega)
      (by simpa only [Nat.and_comm (bare p) (bare q)] using upper)
      (by simpa only [Nat.and_comm (bare p) (bare q)] using exactSigns)

def ScopeClosed (s : Scope) : Prop := ∃ es ns, ScopeCertificate s es ns

theorem twoOutputsFromScopes (cert : ∀ i < 231, ScopeClosed (scopeAt i)) {a b x y : Nat}
    (ha : GateFrom inputs a) (hb : GateFrom (inputs ++ [a]) b)
    (hx : GateFrom (inputs ++ [a,b]) x) (hy : GateFrom (inputs ++ [a,b]) y)
    (ho : x ||| y = 536870400) : False := by
  obtain ⟨i,hi,rel⟩ := selectFirstScope ha
  obtain ⟨es,ns,proof⟩ := cert i hi
  obtain ⟨hn,ht⟩ := scopeInside hi
  have bound : (scopeAt i).negative < 512 :=
    inNineBits (belowMeetEq hn)
  have safe : (x ||| y) &&& 511 = 0 := by rw [ho]; decide
  have small : (x ||| y) &&& (scopeAt i).negative = 0 := by
    rw [Nat.and_comm]
    exact fitsBelow hn (by rwa [Nat.and_comm])
  exact transportScope proof bound rel hb hx hy
    (fitsBelow (belowOrL _ _) small) (fitsBelow (belowOrR _ _) small) (by rw [ho]; exact ht)
def seedChunkCheck (s : Scope) (es : List Effect) (k : Nat) : Bool :=
  ((subsets s.negative).filter (fun p => p <= (s.negative ^^^ p) && p%8 == k)).all
    (fun p => (effectsAt s p).all (fun e => es.any (fun h => covers h e)))

def pairChecked (s : Scope) (ns : List Need) (e f : Effect) : Bool :=
  if validPair s e f then ns.any (fun h => needCovers h (needFor s e f)) else true

theorem preparedScopeCertificate {s : Scope} {es : List Effect} {ns : List Need}
    (seedProof : ∀ k : Fin 8, seedChunkCheck s es k = true)
    (pairProof : es.all (fun e => es.all (pairChecked s ns e)) = true)
    (needProof : ns.all (fun r => !possible s r) = true) : ScopeCertificate s es ns := by
  refine ⟨?_,?_,needProof⟩
  · intro e he
    obtain ⟨p,hp,eh⟩ := List.mem_flatMap.mp he
    obtain ⟨ps,ordered⟩ := List.mem_filter.mp hp
    let k : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩
    have mem : p ∈ (subsets s.negative).filter (fun r => r <= (s.negative ^^^ r) && r%8 == (k:Nat)) :=
      List.mem_filter.mpr ⟨ps, Bool.and_eq_true_iff.mpr ⟨ordered,by simp [k]⟩⟩
    have pp := List.all_eq_true.mp (seedProof k) _ mem
    exact List.any_eq_true.mp (List.all_eq_true.mp pp _ eh)
  · intro e he f hf valid
    have row := List.all_eq_true.mp (List.all_eq_true.mp pairProof _ he) _ hf
    apply List.any_eq_true.mp
    simpa [pairChecked,valid] using row

theorem scopeCheckClosed {s : Scope} (h : noPartialCircuit s = true) : ScopeClosed s :=
  ⟨_,_,checkedScopeCertificate h⟩

theorem scopeHead {s : Scope} {rest : List Scope}
    (head : ScopeClosed s) (tail : ∀ w ∈ rest, ScopeClosed w) :
    ∀ x ∈ s :: rest, ScopeClosed x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | inTail
  · exact head
  · exact tail x inTail

theorem scopeNil : ∀ x ∈ ([] : List Scope), ScopeClosed x := by simp

theorem readyAppend {xs ys : List Scope} (xOK : ∀ x ∈ xs, ScopeClosed x)
    (yOK : ∀ y ∈ ys, ScopeClosed y) :
    ∀ w ∈ xs ++ ys, ScopeClosed w := by
  intro w hw
  exact (List.mem_append.mp hw).elim (xOK w) (yOK w)

def scope110 : Scope := ⟨234881408,511,234895872⟩
def proveEffects110 : List Effect := [⟨67110912,0,0⟩,⟨67110912,4608,19⟩,⟨67110912,167784960,511⟩,⟨134219776,0,0⟩,⟨134219776,8192,44⟩,⟨134219776,100676096,511⟩,⟨12288,0,0⟩,⟨67108864,14848,51⟩,⟨134217728,14336,60⟩,⟨201326592,14848,63⟩,⟨0,234895360,444⟩,⟨0,234895872,442⟩,⟨0,234895872,435⟩,⟨12288,2560,79⟩,⟨12288,234881024,432⟩,⟨0,234891776,430⟩,⟨67110912,167780352,428⟩,⟨67108864,14848,95⟩,⟨134219776,100667904,403⟩,⟨134217728,14848,111⟩,⟨512,12288,117⟩,⟨512,234883072,394⟩,⟨134217728,14848,125⟩,⟨0,234895872,381⟩,⟨0,234895360,380⟩,⟨33554944,0,0⟩,⟨33554944,2048,138⟩,⟨33554944,201338880,373⟩,⟨33554944,201340928,511⟩,⟨0,234895872,371⟩,⟨33554432,201338880,368⟩,⟨67110912,167780352,364⟩,⟨100663296,6656,155⟩,⟨134219776,100667904,339⟩,⟨167772160,10752,174⟩,⟨12288,234883584,335⟩,⟨33554432,14848,186⟩,⟨100663296,14848,187⟩,⟨167772160,14848,190⟩,⟨234881024,0,0⟩,⟨234881024,14848,191⟩,⟨12288,33556992,207⟩,⟨0,100678144,223⟩,⟨0,167787008,239⟩]
def proveNeeds110 : List Need := [⟨167784960,442⟩,⟨134230016,373⟩,⟨167772672,335⟩,⟨12800,190⟩,⟨167784960,239⟩,⟨167772672,435⟩,⟨134230528,371⟩,⟨100676096,442⟩,⟨67121152,373⟩,⟨100663808,335⟩,⟨12800,187⟩,⟨100676096,223⟩,⟨100663808,403⟩,⟨234883072,394⟩,⟨234883584,381⟩,⟨100663808,339⟩,⟨2560,191⟩,⟨33567232,435⟩,⟨33567232,371⟩,⟨14848,51⟩,⟨14336,63⟩,⟨201340928,444⟩,⟨201340928,435⟩,⟨2560,79⟩,⟨100665856,509⟩,⟨201328640,442⟩,⟨134220288,443⟩,⟨67111424,446⟩,⟨167786496,479⟩,⟨33567232,351⟩,⟨100677632,495⟩,⟨33567232,367⟩,⟨134232064,443⟩,⟨67123200,446⟩,⟨33567232,381⟩,⟨14848,125⟩,⟨201340928,380⟩,⟨201340928,371⟩,⟨201328640,335⟩,⟨67121664,371⟩,⟨14848,186⟩]
theorem seeds110_0 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 0)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_1 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 1)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_2 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 2)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_3 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 3)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_4 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 4)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_5 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 5)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_6 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 6)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds110_7 :
    ((subsets scope110.negative).filter (fun p => p <= (scope110.negative ^^^ p) && p%8 == 7)).all
      (fun p => (effectsAt scope110 p).all (fun e => proveEffects110.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem pairs110_0 :
    ((proveEffects110.drop 0).take 12).all (fun e =>
      proveEffects110.all (pairChecked scope110 proveNeeds110 e)) = true := by decide +kernel
theorem pairs110_12 :
    ((proveEffects110.drop 12).take 12).all (fun e =>
      proveEffects110.all (pairChecked scope110 proveNeeds110 e)) = true := by decide +kernel
theorem pairs110_24 :
    ((proveEffects110.drop 24).take 12).all (fun e =>
      proveEffects110.all (pairChecked scope110 proveNeeds110 e)) = true := by decide +kernel
theorem pairs110_36 :
    ((proveEffects110.drop 36).take 12).all (fun e =>
      proveEffects110.all (pairChecked scope110 proveNeeds110 e)) = true := by decide +kernel
theorem needs110 : proveNeeds110.all (fun r => !possible scope110 r) = true :=
  by decide +kernel

def scope111 : Scope := ⟨0,506,43634176⟩
def proveEffects111 : List Effect := [⟨0,43634176,504⟩,⟨0,43634176,498⟩,⟨0,43632128,496⟩,⟨0,43634176,490⟩,⟨575488,0,0⟩,⟨575488,512,18⟩,⟨575488,43058176,488⟩,⟨575488,43058688,506⟩,⟨0,43634176,474⟩,⟨1132544,0,0⟩,⟨1132544,1024,40⟩,⟨1132544,42500608,466⟩,⟨1132544,42501632,506⟩,⟨0,43617792,458⟩,⟨1671168,0,0⟩,⟨1671168,19968,58⟩,⟨1671168,41943040,448⟩,⟨1671168,41963008,506⟩,⟨0,43634176,442⟩,⟨0,101888,74⟩,⟨0,43532288,432⟩,⟨0,43601408,426⟩,⟨542720,43058176,424⟩,⟨524288,118272,90⟩,⟨0,43568640,410⟩,⟨1067008,42500608,402⟩,⟨1048576,118272,106⟩,⟨8390144,0,0⟩,⟨8390144,114688,112⟩,⟨8390144,35129344,394⟩,⟨8390144,35244032,506⟩,⟨8912896,118272,114⟩,⟨9437184,118272,120⟩,⟨9961472,0,0⟩,⟨9961472,118272,122⟩,⟨9961472,33554432,384⟩,⟨9961472,33672704,506⟩,⟨0,43634176,378⟩,⟨0,43109888,376⟩,⟨0,42585600,370⟩,⟨33555968,0,0⟩,⟨33555968,1574912,138⟩,⟨33555968,8503296,368⟩,⟨33555968,10078208,506⟩,⟨0,43109888,362⟩,⟨51200,43058176,360⟩,⟨33587200,1592832,154⟩,⟨0,42585600,346⟩,⟨83968,42500608,338⟩,⟨33619968,1592832,170⟩,⟨0,42044928,330⟩,⟨33652736,0,0⟩,⟨33652736,1592832,186⟩,⟨33652736,8388608,320⟩,⟨33652736,9981440,506⟩,⟨0,35229184,202⟩,⟨0,35245568,218⟩,⟨0,35245568,234⟩,⟨0,43634176,250⟩]
def proveNeeds111 : List Need := [⟨9981440,504⟩,⟨9981440,498⟩,⟨43058688,496⟩,⟨42501632,496⟩,⟨43058688,458⟩,⟨43058688,426⟩,⟨43058688,376⟩,⟨43058688,362⟩,⟨43058688,250⟩,⟨42010112,490⟩,⟨34668544,488⟩,⟨33621504,504⟩,⟨9502720,488⟩,⟨9438720,490⟩,⟨42501632,458⟩,⟨42501632,410⟩,⟨42501632,370⟩,⟨42501632,346⟩,⟨42501632,250⟩,⟨41977344,474⟩,⟨34111488,466⟩,⟨33588736,498⟩,⟨8945664,466⟩,⟨8914432,474⟩,⟨41963008,426⟩,⟨41963008,410⟩,⟨41963008,376⟩,⟨41963008,370⟩,⟨41963008,362⟩,⟨41963008,346⟩,⟨41944576,442⟩,⟨33572864,442⟩,⟨8407040,378⟩,⟨41944576,378⟩,⟨33574400,498⟩,⟨33574400,504⟩,⟨8408576,474⟩,⟨8408576,490⟩,⟨9981440,426⟩,⟨9438720,442⟩,⟨34719744,474⟩,⟨9981440,410⟩,⟨8914432,442⟩,⟨34195456,490⟩,⟨1591296,186⟩,⟨35244032,218⟩,⟨35244032,234⟩,⟨33672704,376⟩,⟨33672704,370⟩,⟨33672704,362⟩,⟨33672704,346⟩,⟨19968,186⟩,⟨33672704,218⟩,⟨33672704,234⟩,⟨116736,122⟩,⟨33621504,378⟩,⟨33588736,378⟩,⟨19968,122⟩]
theorem seeds111_0 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 0)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_1 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 1)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_2 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 2)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_3 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 3)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_4 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 4)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_5 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 5)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_6 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 6)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds111_7 :
    ((subsets scope111.negative).filter (fun p => p <= (scope111.negative ^^^ p) && p%8 == 7)).all
      (fun p => (effectsAt scope111 p).all (fun e => proveEffects111.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem pairs111_0 :
    ((proveEffects111.drop 0).take 12).all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by decide +kernel
theorem pairs111_12 :
    ((proveEffects111.drop 12).take 12).all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by decide +kernel
theorem pairs111_24 :
    ((proveEffects111.drop 24).take 12).all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by decide +kernel
theorem pairs111_36 :
    ((proveEffects111.drop 36).take 12).all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by decide +kernel
theorem pairs111_48 :
    ((proveEffects111.drop 48).take 12).all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by decide +kernel
theorem needs111 : proveNeeds111.all (fun r => !possible scope111 r) = true :=
  by decide +kernel

def scope112 : Scope := ⟨4625,507,102316544⟩
def proveEffects112 : List Effect := [⟨0,102316544,499⟩,⟨0,102314496,497⟩,⟨0,102313984,496⟩,⟨512,4096,17⟩,⟨67635200,0,0⟩,⟨67635200,4608,19⟩,⟨67635200,34681344,507⟩,⟨1116160,0,0⟩,⟨1116160,8192,40⟩,⟨1116160,101192192,467⟩,⟨1116160,101200384,507⟩,⟨1114112,101192192,465⟩,⟨12288,0,0⟩,⟨12288,102304256,459⟩,⟨512,12288,49⟩,⟨512,102303744,458⟩,⟨67633152,14848,51⟩,⟨1114112,14336,56⟩,⟨1114112,14848,57⟩,⟨68747264,0,0⟩,⟨68747264,14848,59⟩,⟨68747264,33554432,448⟩,⟨68747264,33569280,507⟩,⟨0,102316544,442⟩,⟨0,102316544,441⟩,⟨0,102316032,440⟩,⟨0,102251008,435⟩,⟨0,102248960,433⟩,⟨12288,68096,75⟩,⟨12288,102236160,432⟩,⟨512,102311936,426⟩,⟨67635200,34676736,424⟩,⟨67633152,80384,91⟩,⟨1050624,101192192,403⟩,⟨1048576,101192192,401⟩,⟨1048576,80384,107⟩,⟨512,77824,113⟩,⟨512,102238208,394⟩,⟨67633152,80384,115⟩,⟨68681728,33554432,384⟩,⟨0,102316544,379⟩,⟨0,101792256,377⟩,⟨0,101791744,376⟩,⟨0,101267968,371⟩,⟨33554944,1574912,138⟩,⟨33554944,67186688,369⟩,⟨33554432,67186688,368⟩,⟨0,101792256,363⟩,⟨67110912,34676736,360⟩,⟨100663296,1579520,155⟩,⟨0,101267968,347⟩,⟨67584,101192192,339⟩,⟨33620480,0,0⟩,⟨33620480,1583104,170⟩,⟨33620480,67112960,337⟩,⟨33620480,68696064,507⟩,⟨12288,100731392,331⟩,⟨33619968,1587712,186⟩,⟨100728832,0,0⟩,⟨100728832,1587712,187⟩,⟨12288,35195392,203⟩,⟨0,102316544,219⟩]
def proveNeeds112 : List Need := [⟨34681344,497⟩,⟨34680832,441⟩,⟨34681344,377⟩,⟨34681344,363⟩,⟨1061376,186⟩,⟨34669056,203⟩,⟨1060864,187⟩,⟨101188096,459⟩,⟨101200384,442⟩,⟨101200384,433⟩,⟨101200384,371⟩,⟨101200384,347⟩,⟨537088,187⟩,⟨101200384,219⟩,⟨101188096,467⟩,⟨33567232,499⟩,⟨33567232,475⟩,⟨67645440,499⟩,⟨102303744,458⟩,⟨102303744,426⟩,⟨1575424,187⟩,⟨68683776,459⟩,⟨101267456,491⟩,⟨101201920,442⟩,⟨101190144,441⟩,⟨33567232,441⟩,⟨33569280,435⟩,⟨33569280,377⟩,⟨33569280,371⟩,⟨33556992,331⟩,⟨14848,186⟩,⟨33556992,203⟩,⟨33556992,443⟩,⟨33567232,379⟩,⟨14336,59⟩,⟨1587712,441⟩,⟨68696064,440⟩,⟨68696064,435⟩,⟨1587712,435⟩,⟨34671104,499⟩,⟨68683776,442⟩,⟨33632768,491⟩,⟨1060864,505⟩,⟨1128448,219⟩,⟨67645440,443⟩,⟨68696064,219⟩,⟨1575424,203⟩]
theorem seeds112_0 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 0)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_1 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 1)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_2 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 2)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_3 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 3)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_4 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 4)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_5 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 5)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_6 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 6)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds112_7 :
    ((subsets scope112.negative).filter (fun p => p <= (scope112.negative ^^^ p) && p%8 == 7)).all
      (fun p => (effectsAt scope112 p).all (fun e => proveEffects112.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem pairs112_0 :
    ((proveEffects112.drop 0).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem pairs112_12 :
    ((proveEffects112.drop 12).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem pairs112_24 :
    ((proveEffects112.drop 24).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem pairs112_36 :
    ((proveEffects112.drop 36).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem pairs112_48 :
    ((proveEffects112.drop 48).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem pairs112_60 :
    ((proveEffects112.drop 60).take 12).all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by decide +kernel
theorem needs112 : proveNeeds112.all (fun r => !possible scope112 r) = true :=
  by decide +kernel

def scope113 : Scope := ⟨12352,506,43548160⟩
def proveEffects113 : List Effect := [⟨0,43548160,504⟩,⟨0,43548160,498⟩,⟨0,43546112,496⟩,⟨0,43548160,490⟩,⟨546816,0,0⟩,⟨546816,512,18⟩,⟨546816,43000832,488⟩,⟨546816,43001344,506⟩,⟨0,43548160,474⟩,⟨1075200,0,0⟩,⟨1075200,1024,40⟩,⟨1075200,42471936,466⟩,⟨1075200,42472960,506⟩,⟨12288,16384,48⟩,⟨12288,43519488,458⟩,⟨536576,18944,50⟩,⟨1060864,19456,56⟩,⟨1585152,0,0⟩,⟨1585152,19968,58⟩,⟨1585152,41943040,448⟩,⟨1585152,41963008,506⟩,⟨12288,43535872,442⟩,⟨12288,43535360,440⟩,⟨12288,43534848,434⟩,⟨12288,3584,74⟩,⟨12288,43532288,432⟩,⟨8192,43535872,426⟩,⟨550912,0,0⟩,⟨550912,4608,82⟩,⟨550912,42992640,424⟩,⟨550912,42997248,506⟩,⟨524288,32256,90⟩,⟨4096,43535872,410⟩,⟨1071104,0,0⟩,⟨1071104,9216,104⟩,⟨1071104,42467840,402⟩,⟨1071104,42477056,506⟩,⟨1048576,32256,106⟩,⟨8390144,0,0⟩,⟨8390144,28672,112⟩,⟨8390144,35129344,394⟩,⟨8390144,35158016,506⟩,⟨8912896,32256,114⟩,⟨9437184,32256,120⟩,⟨9961472,0,0⟩,⟨9961472,32256,122⟩,⟨9961472,33554432,384⟩,⟨9961472,33586688,506⟩,⟨0,43548160,378⟩,⟨0,43023872,376⟩,⟨0,42499584,370⟩,⟨33555968,0,0⟩,⟨33555968,1574912,138⟩,⟨33555968,8417280,368⟩,⟨33555968,9992192,506⟩,⟨0,43023872,362⟩,⟨22528,43000832,360⟩,⟨33558528,1592832,154⟩,⟨0,42499584,346⟩,⟨26624,42471936,338⟩,⟨33562624,1592832,170⟩,⟨12288,41946624,330⟩,⟨33566720,0,0⟩,⟨33566720,1592832,186⟩,⟨33566720,8388608,320⟩,⟨33566720,9981440,506⟩,⟨12288,35130880,202⟩,⟨0,35159552,218⟩,⟨0,35159552,234⟩,⟨0,43548160,250⟩]
def proveNeeds113 : List Need := [⟨43001344,496⟩,⟨42472960,496⟩,⟨42997248,496⟩,⟨42477056,496⟩,⟨42993152,458⟩,⟨42993152,426⟩,⟨43001344,376⟩,⟨43001344,362⟩,⟨43001344,250⟩,⟨41952768,490⟩,⟨34611200,488⟩,⟨33564160,504⟩,⟨9445376,488⟩,⟨9438720,490⟩,⟨42468864,458⟩,⟨42468864,410⟩,⟨42472960,370⟩,⟨42472960,346⟩,⟨42472960,250⟩,⟨41948672,474⟩,⟨34082816,466⟩,⟨33560064,498⟩,⟨8916992,466⟩,⟨8914432,474⟩,⟨41963008,426⟩,⟨41963008,410⟩,⟨41963008,376⟩,⟨41963008,370⟩,⟨41963008,362⟩,⟨41963008,346⟩,⟨41944576,442⟩,⟨33572864,442⟩,⟨8407040,378⟩,⟨41944576,378⟩,⟨33574400,498⟩,⟨33574400,504⟩,⟨8408576,474⟩,⟨8408576,490⟩,⟨35145728,440⟩,⟨9979904,440⟩,⟨35145728,434⟩,⟨9979904,434⟩,⟨42468864,426⟩,⟨9981440,426⟩,⟨42993152,410⟩,⟨42997248,376⟩,⟨42997248,362⟩,⟨42997248,250⟩,⟨34607104,474⟩,⟨41948672,490⟩,⟨34607104,504⟩,⟨33560064,504⟩,⟨9441280,504⟩,⟨9438720,442⟩,⟨41952768,474⟩,⟨9981440,410⟩,⟨42477056,370⟩,⟨42477056,346⟩,⟨42477056,250⟩,⟨34086912,490⟩,⟨34086912,498⟩,⟨33564160,498⟩,⟨8921088,498⟩,⟨8914432,442⟩,⟨1591296,186⟩,⟨35158016,218⟩,⟨35158016,234⟩,⟨33586688,376⟩,⟨33586688,370⟩,⟨33586688,362⟩,⟨33586688,346⟩,⟨19968,186⟩,⟨33586688,218⟩,⟨33586688,234⟩,⟨30720,122⟩,⟨33564160,378⟩,⟨33560064,378⟩,⟨19968,122⟩]
theorem seeds113_0 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 0)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_1 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 1)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_2 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 2)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_3 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 3)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_4 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 4)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_5 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 5)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_6 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 6)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem seeds113_7 :
    ((subsets scope113.negative).filter (fun p => p <= (scope113.negative ^^^ p) && p%8 == 7)).all
      (fun p => (effectsAt scope113 p).all (fun e => proveEffects113.any (fun h => covers h e))) = true :=
  by decide +kernel
theorem pairs113_0 :
    ((proveEffects113.drop 0).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem pairs113_12 :
    ((proveEffects113.drop 12).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem pairs113_24 :
    ((proveEffects113.drop 24).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem pairs113_36 :
    ((proveEffects113.drop 36).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem pairs113_48 :
    ((proveEffects113.drop 48).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem pairs113_60 :
    ((proveEffects113.drop 60).take 12).all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by decide +kernel
theorem needs113 : proveNeeds113.all (fun r => !possible scope113 r) = true :=
  by decide +kernel

theorem supportedBySeeds110 : ∀ k : Fin 8, seedChunkCheck scope110 proveEffects110 k = true := by
  intro k
  fin_cases k
  · exact seeds110_0
  · exact seeds110_1
  · exact seeds110_2
  · exact seeds110_3
  · exact seeds110_4
  · exact seeds110_5
  · exact seeds110_6
  · exact seeds110_7

theorem supportedPairs110 : proveEffects110.all (fun e =>
      proveEffects110.all (pairChecked scope110 proveNeeds110 e)) = true := by
  have chunks : proveEffects110 = ((proveEffects110.drop 0).take 12) ++ ((proveEffects110.drop 12).take 12) ++ ((proveEffects110.drop 24).take 12) ++ ((proveEffects110.drop 36).take 12) := rfl
  calc
    _ = (((proveEffects110.drop 0).take 12) ++ ((proveEffects110.drop 12).take 12) ++ ((proveEffects110.drop 24).take 12) ++ ((proveEffects110.drop 36).take 12)).all (fun e => proveEffects110.all (pairChecked scope110 proveNeeds110 e)) :=
      congrArg (fun (l : List Effect) => l.all (fun e => proveEffects110.all
        (pairChecked scope110 proveNeeds110 e))) chunks
    _ = true := by simp only [List.all_append,pairs110_0, pairs110_12, pairs110_24, pairs110_36,Bool.and_self]

theorem preparedClosed110 : ScopeClosed scope110 :=
  ⟨_,_,preparedScopeCertificate supportedBySeeds110 supportedPairs110 needs110⟩

theorem supportedBySeeds111 : ∀ k : Fin 8, seedChunkCheck scope111 proveEffects111 k = true := by
  intro k
  fin_cases k
  · exact seeds111_0
  · exact seeds111_1
  · exact seeds111_2
  · exact seeds111_3
  · exact seeds111_4
  · exact seeds111_5
  · exact seeds111_6
  · exact seeds111_7

theorem supportedPairs111 : proveEffects111.all (fun e =>
      proveEffects111.all (pairChecked scope111 proveNeeds111 e)) = true := by
  have chunks : proveEffects111 = ((proveEffects111.drop 0).take 12) ++ ((proveEffects111.drop 12).take 12) ++ ((proveEffects111.drop 24).take 12) ++ ((proveEffects111.drop 36).take 12) ++ ((proveEffects111.drop 48).take 12) := rfl
  calc
    _ = (((proveEffects111.drop 0).take 12) ++ ((proveEffects111.drop 12).take 12) ++ ((proveEffects111.drop 24).take 12) ++ ((proveEffects111.drop 36).take 12) ++ ((proveEffects111.drop 48).take 12)).all (fun e => proveEffects111.all (pairChecked scope111 proveNeeds111 e)) :=
      congrArg (fun (l : List Effect) => l.all (fun e => proveEffects111.all
        (pairChecked scope111 proveNeeds111 e))) chunks
    _ = true := by simp only [List.all_append,pairs111_0, pairs111_12, pairs111_24, pairs111_36, pairs111_48,Bool.and_self]

theorem preparedClosed111 : ScopeClosed scope111 :=
  ⟨_,_,preparedScopeCertificate supportedBySeeds111 supportedPairs111 needs111⟩

theorem supportedBySeeds112 : ∀ k : Fin 8, seedChunkCheck scope112 proveEffects112 k = true := by
  intro k
  fin_cases k
  · exact seeds112_0
  · exact seeds112_1
  · exact seeds112_2
  · exact seeds112_3
  · exact seeds112_4
  · exact seeds112_5
  · exact seeds112_6
  · exact seeds112_7

theorem supportedPairs112 : proveEffects112.all (fun e =>
      proveEffects112.all (pairChecked scope112 proveNeeds112 e)) = true := by
  have chunks : proveEffects112 = ((proveEffects112.drop 0).take 12) ++ ((proveEffects112.drop 12).take 12) ++ ((proveEffects112.drop 24).take 12) ++ ((proveEffects112.drop 36).take 12) ++ ((proveEffects112.drop 48).take 12) ++ ((proveEffects112.drop 60).take 12) := rfl
  calc
    _ = (((proveEffects112.drop 0).take 12) ++ ((proveEffects112.drop 12).take 12) ++ ((proveEffects112.drop 24).take 12) ++ ((proveEffects112.drop 36).take 12) ++ ((proveEffects112.drop 48).take 12) ++ ((proveEffects112.drop 60).take 12)).all (fun e => proveEffects112.all (pairChecked scope112 proveNeeds112 e)) :=
      congrArg (fun (l : List Effect) => l.all (fun e => proveEffects112.all
        (pairChecked scope112 proveNeeds112 e))) chunks
    _ = true := by simp only [List.all_append,pairs112_0, pairs112_12, pairs112_24, pairs112_36, pairs112_48, pairs112_60,Bool.and_self]

theorem preparedClosed112 : ScopeClosed scope112 :=
  ⟨_,_,preparedScopeCertificate supportedBySeeds112 supportedPairs112 needs112⟩

theorem supportedBySeeds113 : ∀ k : Fin 8, seedChunkCheck scope113 proveEffects113 k = true := by
  intro k
  fin_cases k
  · exact seeds113_0
  · exact seeds113_1
  · exact seeds113_2
  · exact seeds113_3
  · exact seeds113_4
  · exact seeds113_5
  · exact seeds113_6
  · exact seeds113_7

theorem supportedPairs113 : proveEffects113.all (fun e =>
      proveEffects113.all (pairChecked scope113 proveNeeds113 e)) = true := by
  have chunks : proveEffects113 = ((proveEffects113.drop 0).take 12) ++ ((proveEffects113.drop 12).take 12) ++ ((proveEffects113.drop 24).take 12) ++ ((proveEffects113.drop 36).take 12) ++ ((proveEffects113.drop 48).take 12) ++ ((proveEffects113.drop 60).take 12) := rfl
  calc
    _ = (((proveEffects113.drop 0).take 12) ++ ((proveEffects113.drop 12).take 12) ++ ((proveEffects113.drop 24).take 12) ++ ((proveEffects113.drop 36).take 12) ++ ((proveEffects113.drop 48).take 12) ++ ((proveEffects113.drop 60).take 12)).all (fun e => proveEffects113.all (pairChecked scope113 proveNeeds113 e)) :=
      congrArg (fun (l : List Effect) => l.all (fun e => proveEffects113.all
        (pairChecked scope113 proveNeeds113 e))) chunks
    _ = true := by simp only [List.all_append,pairs113_0, pairs113_12, pairs113_24, pairs113_36, pairs113_48, pairs113_60,Bool.and_self]

theorem preparedClosed113 : ScopeClosed scope113 :=
  ⟨_,_,preparedScopeCertificate supportedBySeeds113 supportedPairs113 needs113⟩

def twoNumbers (i : Nat) : Bool :=
  if i == 226 || i == 227 || i == 228 || i == 229 then true
  else noPartialCircuit (scopeAt i)

def twoChunk (c : Nat) : List Nat :=
  List.range' (5*c) (min 5 (231 - 5*c))
theorem twoBlock0 : (twoChunk 0).all twoNumbers = true := by decide +kernel

theorem twoBlock1 : (twoChunk 1).all twoNumbers = true := by decide +kernel

theorem twoBlock2 : (twoChunk 2).all twoNumbers = true := by decide +kernel

theorem twoBlock3 : (twoChunk 3).all twoNumbers = true := by decide +kernel

theorem twoBlock4 : (twoChunk 4).all twoNumbers = true := by decide +kernel

theorem twoBlock5 : (twoChunk 5).all twoNumbers = true := by decide +kernel

theorem twoBlock6 : (twoChunk 6).all twoNumbers = true := by decide +kernel

theorem twoBlock7 : (twoChunk 7).all twoNumbers = true := by decide +kernel

theorem twoBlock8 : (twoChunk 8).all twoNumbers = true := by decide +kernel

theorem twoBlock9 : (twoChunk 9).all twoNumbers = true := by decide +kernel

theorem twoBlock10 : (twoChunk 10).all twoNumbers = true := by decide +kernel

theorem twoBlock11 : (twoChunk 11).all twoNumbers = true := by decide +kernel

theorem twoBlock12 : (twoChunk 12).all twoNumbers = true := by decide +kernel

theorem twoBlock13 : (twoChunk 13).all twoNumbers = true := by decide +kernel

theorem twoBlock14 : (twoChunk 14).all twoNumbers = true := by decide +kernel

theorem twoBlock15 : (twoChunk 15).all twoNumbers = true := by decide +kernel

theorem twoBlock16 : (twoChunk 16).all twoNumbers = true := by decide +kernel

theorem twoBlock17 : (twoChunk 17).all twoNumbers = true := by decide +kernel

theorem twoBlock18 : (twoChunk 18).all twoNumbers = true := by decide +kernel

theorem twoBlock19 : (twoChunk 19).all twoNumbers = true := by decide +kernel

theorem twoBlock20 : (twoChunk 20).all twoNumbers = true := by decide +kernel

theorem twoBlock21 : (twoChunk 21).all twoNumbers = true := by decide +kernel

theorem twoBlock22 : (twoChunk 22).all twoNumbers = true := by decide +kernel

theorem twoBlock23 : (twoChunk 23).all twoNumbers = true := by decide +kernel

theorem twoBlock24 : (twoChunk 24).all twoNumbers = true := by decide +kernel

theorem twoBlock25 : (twoChunk 25).all twoNumbers = true := by decide +kernel

theorem twoBlock26 : (twoChunk 26).all twoNumbers = true := by decide +kernel

theorem twoBlock27 : (twoChunk 27).all twoNumbers = true := by decide +kernel

theorem twoBlock28 : (twoChunk 28).all twoNumbers = true := by decide +kernel

theorem twoBlock29 : (twoChunk 29).all twoNumbers = true := by decide +kernel

theorem twoBlock30 : (twoChunk 30).all twoNumbers = true := by decide +kernel

theorem twoBlock31 : (twoChunk 31).all twoNumbers = true := by decide +kernel

theorem twoBlock32 : (twoChunk 32).all twoNumbers = true := by decide +kernel

theorem twoBlock33 : (twoChunk 33).all twoNumbers = true := by decide +kernel

theorem twoBlock34 : (twoChunk 34).all twoNumbers = true := by decide +kernel

theorem twoBlock35 : (twoChunk 35).all twoNumbers = true := by decide +kernel

theorem twoBlock36 : (twoChunk 36).all twoNumbers = true := by decide +kernel

theorem twoBlock37 : (twoChunk 37).all twoNumbers = true := by decide +kernel

theorem twoBlock38 : (twoChunk 38).all twoNumbers = true := by decide +kernel

theorem twoBlock39 : (twoChunk 39).all twoNumbers = true := by decide +kernel

theorem twoBlock40 : (twoChunk 40).all twoNumbers = true := by decide +kernel

theorem twoBlock41 : (twoChunk 41).all twoNumbers = true := by decide +kernel

theorem twoBlock42 : (twoChunk 42).all twoNumbers = true := by decide +kernel

theorem twoBlock43 : (twoChunk 43).all twoNumbers = true := by decide +kernel

theorem twoBlock44 : (twoChunk 44).all twoNumbers = true := by decide +kernel

theorem twoBlock45 : (twoChunk 45).all twoNumbers = true := by decide +kernel

theorem twoBlock46 : (twoChunk 46).all twoNumbers = true := by decide +kernel

theorem twoChunksChecked (k : Fin 47) : (twoChunk k).all twoNumbers = true := by
  fin_cases k
  · exact twoBlock0
  · exact twoBlock1
  · exact twoBlock2
  · exact twoBlock3
  · exact twoBlock4
  · exact twoBlock5
  · exact twoBlock6
  · exact twoBlock7
  · exact twoBlock8
  · exact twoBlock9
  · exact twoBlock10
  · exact twoBlock11
  · exact twoBlock12
  · exact twoBlock13
  · exact twoBlock14
  · exact twoBlock15
  · exact twoBlock16
  · exact twoBlock17
  · exact twoBlock18
  · exact twoBlock19
  · exact twoBlock20
  · exact twoBlock21
  · exact twoBlock22
  · exact twoBlock23
  · exact twoBlock24
  · exact twoBlock25
  · exact twoBlock26
  · exact twoBlock27
  · exact twoBlock28
  · exact twoBlock29
  · exact twoBlock30
  · exact twoBlock31
  · exact twoBlock32
  · exact twoBlock33
  · exact twoBlock34
  · exact twoBlock35
  · exact twoBlock36
  · exact twoBlock37
  · exact twoBlock38
  · exact twoBlock39
  · exact twoBlock40
  · exact twoBlock41
  · exact twoBlock42
  · exact twoBlock43
  · exact twoBlock44
  · exact twoBlock45
  · exact twoBlock46

theorem twoNumbersChecked (i : Nat) (hi : i < 231) : twoNumbers i = true := by
  let k : Fin 47 := ⟨i/5,by omega⟩
  have within : i ∈ twoChunk k := by
    apply List.mem_range'_1.mpr
    dsimp [twoChunk,k]
    omega
  exact List.all_eq_true.mp (twoChunksChecked k) i within

theorem scopeClosedAt (i : Nat) (hi : i < 231) : ScopeClosed (scopeAt i) := by
  have h := twoNumbersChecked i hi
  by_cases a : i = 226
  · subst i; exact preparedClosed110
  by_cases b : i = 227
  · subst i; exact preparedClosed111
  by_cases c : i = 228
  · subst i; exact preparedClosed112
  by_cases d : i = 229
  · subst i; exact preparedClosed113
  simp [twoNumbers,a,b,c,d] at h
  exact scopeCheckClosed h

theorem noTwoOutputs {a b x y : Nat}
    (ha : GateFrom inputs a) (hb : GateFrom (inputs ++ [a]) b)
    (hx : GateFrom (inputs ++ [a,b]) x) (hy : GateFrom (inputs ++ [a,b]) y)
    (ho : x ||| y = 536870400) : False :=
  twoOutputsFromScopes scopeClosedAt ha hb hx hy ho

end Semi
theorem belowLeftPart {p l r : Nat} (h : BelowBits p (l &&& r)) : BelowBits p l := by
  intro i hi
  have h1 := h i hi
  exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using h1)).1

theorem belowRightPart {p l r : Nat} (h : BelowBits p (l &&& r)) : BelowBits p r := by
  intro i hi
  have h1 := h i hi
  exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using h1)).2
structure OneThirdPattern where
  cut : Nat
  readsLeft : Bool
  readsRight : Bool

structure OnePattern where
  cut : Nat
  readsLeft : Bool
  readsRight : Bool
  third : Option OneThirdPattern

def oneThirdForbid (p : Nat) (m : OneThirdPattern) : Nat :=
  chosen m.readsLeft m.cut ||| chosen m.readsRight (minusBits p m.cut)

def oneForbid (n : Nat) (s : OnePattern) : Nat :=
  (chosen s.readsLeft s.cut ||| chosen s.readsRight (minusBits n s.cut)) |||
    (s.third.elim 0 (oneThirdForbid s.cut))

def oneThirdValue (ws : List Nat) (p : Nat) (m : OneThirdPattern) (b : Nat) : Nat :=
  (maxSide m.cut ws ||| chosen m.readsLeft b) &&&
    (maxSide (minusBits p m.cut) ws ||| chosen m.readsRight b)

def oneFinalValue (ws : List Nat) (n : Nat) (s : OnePattern) (b : Nat) : Nat :=
  ((maxSide s.cut ws ||| chosen s.readsLeft b) |||
    (s.third.elim 0 (fun m => oneThirdValue ws s.cut m b))) &&&
    (maxSide (minusBits n s.cut) ws ||| chosen s.readsRight b)

def OnePattern.Valid (n : Nat) (s : OnePattern) : Prop :=
  s.cut &&& n = s.cut ∧
    ∀ m ∈ s.third, m.cut &&& s.cut = m.cut ∧ m.cut ≤ minusBits s.cut m.cut ∧
      (s.readsLeft = true → m.readsLeft = true ∧ m.readsRight = true)

def oneThirdLive (ws : List Nat) (n : Nat) (s : OnePattern) (b : Nat) : Prop :=
  ∀ m ∈ s.third, oneThirdValue ws s.cut m b &&& n ≠ 0

private theorem symbolicSwapCut {v p : Nat} (h : v &&& p = v) :
    minusBits p v &&& p = minusBits p v ∧ minusBits p (minusBits p v) = v := by
  have hsub : minusBits p v &&& p = minusBits p v := by
    simp [minusBits,Nat.and_comm]
  refine ⟨hsub,?_⟩
  rw [Semi.complementXor hsub,Semi.complementXor h]
  simp

private theorem symbolicThirdCovered {ws : List Nat} {n p b c : Nat}
    (hc : GateFrom (ws ++ [b]) c) (hcut : c &&& p = 0) (hn : c &&& n ≠ 0) :
    ∃ m : OneThirdPattern, m.cut &&& p = m.cut ∧ m.cut ≤ minusBits p m.cut ∧
      b &&& oneThirdForbid p m = 0 ∧ BelowBits c (oneThirdValue ws p m b) ∧
      oneThirdValue ws p m b &&& n ≠ 0 := by
  obtain ⟨l,r,hl,hr,he⟩ := hc
  have hzero : (l &&& r) &&& p = 0 := he ▸ hcut
  obtain ⟨lz,rz⟩ := minusPartition hzero
  let u := l &&& p
  let v := minusBits p u
  have uf : u &&& p = u := by simp [u]
  obtain ⟨rr,rs,hrr,er⟩ := splitLastOr hr
  obtain ⟨ll,ls,hll,el⟩ := splitLastOr hl
  obtain ⟨boundR,forbidR⟩ := maxSideWithLast hrr (by rw [← er]; exact rz)
  obtain ⟨boundL,forbidL⟩ := maxSideWithLast hll (by rw [← el]; exact lz)
  have both : b &&& (chosen rs u ||| chosen ls v) = 0 := by
    rw [Nat.and_or_distrib_left,forbidR,forbidL]
    rfl
  have covered : BelowBits c ((maxSide u ws ||| chosen rs b) &&& (maxSide v ws ||| chosen ls b)) := by
    rw [he,el,er,Nat.and_comm (ll ||| chosen ls b) (rr ||| chosen rs b)]
    exact meetBelow boundR boundL
  have live : ((maxSide u ws ||| chosen rs b) &&& (maxSide v ws ||| chosen ls b)) &&& n ≠ 0 :=
    fun z => hn (fitsBelow covered z)
  by_cases order : u ≤ v
  · exact ⟨⟨u,rs,ls⟩,uf,order,both,covered,live⟩
  · obtain ⟨vf,flip⟩ := symbolicSwapCut uf
    change minusBits p v = u at flip
    refine ⟨⟨v,ls,rs⟩,vf,?_ ,?_ ,?_ ,?_⟩
    · change v ≤ minusBits p v
      rw [flip]
      exact Nat.le_of_not_ge order
    · simpa only [oneThirdForbid,flip,Nat.or_comm (chosen ls v)] using both
    · simpa only [oneThirdValue,flip,Nat.and_comm (maxSide v ws ||| chosen ls b)] using covered
    · simpa only [oneThirdValue,flip,Nat.and_comm (maxSide v ws ||| chosen ls b)] using live

private theorem symbolicReadWiden (flag : Bool) (x : Nat) : BelowBits (chosen flag x) x := by
  cases flag
  · exact belowZero x
  · exact belowRefl x

private theorem symbolicSubmaskBelow {s p : Nat} (h : s &&& p = s) : BelowBits s p := by
  intro i hi
  have j := congrArg (fun x : Nat => x.testBit i) h
  simpa only [Nat.testBit_and,hi,Bool.true_and] using j
private def OneRowwise (f : Nat → Nat) : Prop :=
  ∀ i x y, x.testBit i = y.testBit i → (f x).testBit i = (f y).testBit i

private theorem orRowwise {f g : Nat → Nat} (hf : OneRowwise f) (hg : OneRowwise g) :
    OneRowwise (fun b => f b ||| g b) := by
  intro i x y h
  simp only [Nat.testBit_or,hf i x y h,hg i x y h]

private theorem andRowwise {f g : Nat → Nat} (hf : OneRowwise f) (hg : OneRowwise g) :
    OneRowwise (fun b => f b &&& g b) := by
  intro i x y h
  simp only [Nat.testBit_and,hf i x y h,hg i x y h]

private theorem sideRowwise (fixed : Nat) (flag : Bool) :
    OneRowwise (fun b => fixed ||| chosen flag b) := by
  intro i x y h
  cases flag <;> simp [chosen,Nat.testBit_or,h]

private theorem thirdRowwise (ws : List Nat) (p : Nat) (m : OneThirdPattern) :
    OneRowwise (oneThirdValue ws p m) :=
  andRowwise (sideRowwise _ _) (sideRowwise _ _)

private theorem finalRowwise (ws : List Nat) (n : Nat) (s : OnePattern) :
    OneRowwise (oneFinalValue ws n s) := by
  cases s with
  | mk p readL readR m =>
    cases m with
    | none => exact andRowwise (orRowwise (sideRowwise _ _) (fun _ _ _ _ => rfl)) (sideRowwise _ _)
    | some m => exact andRowwise (orRowwise (sideRowwise _ _) (thirdRowwise ws p m)) (sideRowwise _ _)

private theorem oneReadMono {x y : Nat} (h : BelowBits x y) (fixed : Nat) (flag : Bool) :
    BelowBits (fixed ||| chosen flag x) (fixed ||| chosen flag y) := by
  cases flag
  · exact belowRefl _
  · exact belowJoin (belowRefl _) h

private theorem oneThirdMono {x y : Nat} (h : BelowBits x y) (ws : List Nat) (p : Nat) (m : OneThirdPattern) :
    BelowBits (oneThirdValue ws p m x) (oneThirdValue ws p m y) :=
  meetBelow (oneReadMono h _ _) (oneReadMono h _ _)

private theorem oneFinalMono {x y : Nat} (h : BelowBits x y) (ws : List Nat) (n : Nat) (s : OnePattern) :
    BelowBits (oneFinalValue ws n s x) (oneFinalValue ws n s y) := by
  cases s with
  | mk p readL readR m =>
    cases m with
    | none => exact meetBelow (belowJoin (oneReadMono h _ _) (belowRefl 0)) (oneReadMono h _ _)
    | some m => exact meetBelow (belowJoin (oneReadMono h _ _) (oneThirdMono h ws p m)) (oneReadMono h _ _)

private theorem rowwiseHigh {n b : Nat} {f : Nat → Nat}
    (hr : OneRowwise f) (hm : ∀ {x y}, BelowBits x y → BelowBits (f x) (f y)) :
    BelowBits (f b &&& n) (f n) := by
  intro i hi
  have both : (f b).testBit i = true ∧ n.testBit i = true := by
    simpa only [Nat.testBit_and,Bool.and_eq_true] using hi
  have maskSame : b.testBit i = (b &&& n).testBit i := by simp [Nat.testBit_and,both.2]
  have clip : BelowBits (b &&& n) n := by
    intro j hj
    exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hj)).2
  exact hm clip i ((hr i b (b &&& n) maskSame) ▸ both.1)

private theorem rowwiseTrueRequires {f : Nat → Nat} (hr : OneRowwise f) {i b : Nat}
    (hb : (f b).testBit i = true) (h0 : (f 0).testBit i = false) : b.testBit i = true := by
  cases hx : b.testBit i
  · have eq : b.testBit i = (0 : Nat).testBit i := by simp [hx]
    rw [hr i b 0 eq,h0] at hb
    contradiction
  · rfl

private theorem rowwiseNeeded {f : Nat → Nat} (hr : OneRowwise f) {t b : Nat}
    (hb : BelowBits t (f b)) : BelowBits (minusBits t (f 0)) b := by
  intro i hk
  have hbit : t.testBit i = true ∧ (f 0).testBit i = false := by
    simp only [minusBits,Nat.testBit_and,Nat.testBit_xor] at hk
    cases ea : t.testBit i <;> cases eb : (f 0).testBit i <;> simp_all
  exact rowwiseTrueRequires hr (hb i hbit.1) hbit.2

private theorem existsTrueBit {a : Nat} (nz : a ≠ 0) : ∃ i, a.testBit i = true := by
  by_contra hn
  apply nz
  apply Nat.eq_of_testBit_eq
  intro i
  have ni : a.testBit i ≠ true := fun h => hn ⟨i,h⟩
  simpa using Bool.eq_false_of_not_eq_true ni

private theorem singleRowBelow {i b : Nat} (h : b.testBit i = true) : BelowBits (2 ^ i) b := by
  intro j hj
  have eq : i = j := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  simpa only [← eq] using h

def oneNeedBase (ws : List Nat) (n t : Nat) (s : OnePattern) : Nat :=
  minusBits t (oneFinalValue ws n s 0)
private theorem symbolicMaxSideOrFrom (f : Nat) (ws : List Nat) : OrFrom ws (maxSide f ws) := by
  induction ws with
  | nil => exact .nil
  | cons x xs ih =>
    change OrFrom (x :: xs) (if x &&& f == 0 then x ||| maxSide f xs else maxSide f xs)
    split
    · exact .take ih
    · exact .skip ih
def ProjectedOneNeedAt (ws : List Nat) (safety n t : Nat) (s : OnePattern) (need : Nat) : Prop :=
  (need = oneNeedBase ws safety t s ∧
    (s.third = none ∨ ∃ m ∈ s.third, oneThirdValue ws s.cut m 0 &&& n ≠ 0)) ∨
  (∃ m ∈ s.third, oneThirdValue ws s.cut m 0 &&& n = 0 ∧
    ∃ i, need = oneNeedBase ws safety t s ||| 2 ^ i ∧ n.testBit i = true ∧
      (oneThirdValue ws s.cut m (n ||| t)).testBit i = true ∧
      (oneForbid safety s).testBit i = false)
def oneCoarseRows (ws : List Nat) (n target : Nat) (s : OnePattern) : Nat :=
  minusBits target (maxSide (minusBits n s.cut) ws)

def oneCoarseForbid (n : Nat) (s : OnePattern) : Nat :=
  chosen s.readsLeft s.cut ||| chosen s.readsRight (minusBits n s.cut)

private theorem symbolicDifferenceAnti {target upper lower : Nat} (h : BelowBits lower upper) :
    BelowBits (minusBits target upper) (minusBits target lower) := by
  intro i hi
  have below := h i
  simp only [minusBits,Nat.testBit_and,Nat.testBit_xor] at hi ⊢
  cases t : target.testBit i <;> cases u : upper.testBit i <;> cases l : lower.testBit i <;> simp_all

private theorem coarseReadZero (f : Bool) : chosen f 0 = 0 := by
  cases f <;> rfl

private theorem oneZeroBelowRight (ws : List Nat) (n : Nat) (s : OnePattern) :
    BelowBits (oneFinalValue ws n s 0) (maxSide (minusBits n s.cut) ws) := by
  unfold oneFinalValue
  simpa only [coarseReadZero,Nat.or_zero] using belowRightPart
    (belowRefl (((maxSide s.cut ws ||| chosen s.readsLeft 0) |||
        s.third.elim 0 (fun m => oneThirdValue ws s.cut m 0)) &&&
      (maxSide (minusBits n s.cut) ws ||| chosen s.readsRight 0)))
theorem oneForbidCoversNegative {ws : List Nat} {n f v : Nat}
    (allNegative : BelowBits n f) (cut : v &&& f = v) : safeCut f ws v &&& n = 0 := by
  have h : safeCut f ws v &&& f = 0 := Semi.cutSafe cut (Semi.maxSideSafe _ _) (Semi.maxSideSafe _ _)
  rw [Nat.and_comm]
  exact fitsBelow allNegative (by simpa only [Nat.and_comm] using h)
theorem oneProjectedCoarseCertificateApplies
    {ws : List Nat} {safety n target low forbid : Nat} {s : OnePattern} {need : Nat}
    (h : ProjectedOneNeedAt ws safety n target s need)
    (lowRows : BelowBits low (oneCoarseRows ws safety target s))
    (lowForbid : BelowBits forbid (oneCoarseForbid safety s)) :
    BelowBits low need ∧ BelowBits forbid (oneForbid safety s) := by
  have base : BelowBits (oneCoarseRows ws safety target s) (oneNeedBase ws safety target s) :=
    symbolicDifferenceAnti (oneZeroBelowRight ws safety s)
  have rows := belowTrans lowRows base
  refine ⟨?_,belowTrans lowForbid (belowOrL _ _)⟩
  rcases h with ⟨rfl,_⟩ | ⟨m,hm,zero,i,rfl,hin,high,hf⟩
  · exact rows
  · exact belowTrans rows (belowOrL _ _)
private theorem orderedProjectedCover {ws : List Nat} {safety ambient target output b c l r : Nat} {useC : Bool}
    (hC : GateFrom (ws ++ [b]) c) (hcLive : c &&& ambient ≠ 0)
    (hl : OrFrom (ws ++ [b]) l) (hr : OrFrom (ws ++ [b]) r)
    (he : output = (l ||| chosen useC c) &&& r) (ht : output &&& safety = 0)
    (coversTarget : BelowBits target output) :
    ∃ s : OnePattern, s.Valid safety ∧ b &&& oneForbid safety s = 0 ∧
      BelowBits target (oneFinalValue ws safety s b) ∧ oneThirdLive ws ambient s b := by
  let p := r &&& safety
  let q := minusBits safety p
  have hp : p &&& safety = p := by simp [p]
  have z : (r &&& (l ||| chosen useC c)) &&& safety = 0 := by
    rwa [Nat.and_comm r, ← he]
  obtain ⟨rz,lz⟩ := minusPartition z
  have lF : l &&& p = 0 := fitsBelow (belowOrL _ _) lz
  obtain ⟨baseL,readL,memL,eL⟩ := splitLastOr hl
  obtain ⟨baseR,readR,memR,eR⟩ := splitLastOr hr
  obtain ⟨boundL,fbL⟩ := maxSideWithLast memL (by rwa [← eL])
  obtain ⟨boundR,fbR⟩ := maxSideWithLast memR (by rwa [← eR])
  have fb : b &&& (chosen readL p ||| chosen readR q) = 0 := by
    rw [Nat.and_or_distrib_left,fbL,fbR]
    rfl
  cases useC
  · refine ⟨⟨p,readL,readR,none⟩,⟨hp,by simp⟩,?_ ,?_ ,by simp [oneThirdLive]⟩
    · simpa only [oneForbid,Option.elim_none,Nat.or_zero] using fb
    · simp [chosen] at he
      apply belowTrans coversTarget
      rw [he,eL,eR]
      simpa only [oneFinalValue,Option.elim_none,Nat.or_zero] using meetBelow boundL boundR
  · have cF : c &&& p = 0 := by
      apply fitsBelow _ lz
      simpa only [chosen,if_true] using belowOrR l c
    obtain ⟨m,mu,mo,mB,mc,mLive⟩ := symbolicThirdCovered hC cF hcLive
    let fixed := if readL then (⟨m.cut,true,true⟩ : OneThirdPattern) else m
    have cutEq : fixed.cut = m.cut := by cases readL <;> rfl
    have flags (h : readL = true) : fixed.readsLeft = true ∧ fixed.readsRight = true := by
      simp [fixed,h]
    have fB : b &&& oneThirdForbid p fixed = 0 := by
      cases hRead : readL
      · simpa [fixed,hRead] using mB
      · have bp : b &&& p = 0 := by simpa [chosen,hRead] using fbL
        have lim : BelowBits (m.cut ||| minusBits p m.cut) p :=
          orBelow (symbolicSubmaskBelow mu) (belowLeftPart (belowRefl _))
        have lh : b &&& (m.cut ||| minusBits p m.cut) = 0 := by
          rw [Nat.and_comm]
          exact fitsBelow lim (by simpa only [Nat.and_comm] using bp)
        simpa [fixed,hRead,oneThirdForbid,chosen] using lh
    have fc : BelowBits c (oneThirdValue ws p fixed b) := by
      cases hRead : readL
      · simpa [fixed,hRead] using mc
      · apply belowTrans mc
        simpa only [oneThirdValue,fixed,hRead,ite_true,chosen] using
          meetBelow (belowJoin (belowRefl (maxSide m.cut ws)) (symbolicReadWiden m.readsLeft b))
            (belowJoin (belowRefl (maxSide (minusBits p m.cut) ws)) (symbolicReadWiden m.readsRight b))
    refine ⟨⟨p,readL,readR,some fixed⟩,⟨hp,?_⟩,?_ ,?_ ,?_⟩
    · intro a ha
      have e : fixed = a := by simpa using ha
      subst a
      exact ⟨by rwa [cutEq],by rwa [cutEq],flags⟩
    · change b &&& ((chosen readL p ||| chosen readR q) ||| oneThirdForbid p fixed) = 0
      rw [Nat.and_or_distrib_left,fb,fB]
      rfl
    · simp only [chosen,ite_true] at he
      apply belowTrans coversTarget
      rw [he,eL,eR]
      exact meetBelow (belowJoin boundL fc) boundR
    · intro a ha
      have e : fixed = a := by simpa using ha
      subst a
      exact fun z => hcLive (fitsBelow fc z)

theorem oneProjectedPatternCover {ws : List Nat} {safety n target output b c : Nat}
    (hSafety : BelowBits safety n)
    (hC : GateFrom (ws ++ [b]) c) (hcLive : c &&& n ≠ 0)
    (hOut : GateFrom (ws ++ [b,c]) output) (ht : output &&& n = 0)
    (coversTarget : BelowBits target output) :
    ∃ s : OnePattern, s.Valid safety ∧ b &&& oneForbid safety s = 0 ∧
      BelowBits target (oneFinalValue ws safety s b) ∧ oneThirdLive ws n s b := by
  have safeOnMask : output &&& safety = 0 := by
    rw [Nat.and_comm]
    exact fitsBelow hSafety (by simpa only [Nat.and_comm] using ht)
  have shaped : ws ++ [b,c] = (ws ++ [b]) ++ [c] := by simp
  obtain ⟨l,r,hl,hr,he⟩ := hOut
  rw [shaped] at hl hr
  obtain ⟨ll,ls,hl,el⟩ := splitLastOr hl
  obtain ⟨rr,rs,hr,er⟩ := splitLastOr hr
  rw [el,er] at he
  cases ls <;> cases rs
  · exact orderedProjectedCover (useC := false) hC hcLive hl hr (by simpa [chosen] using he) safeOnMask coversTarget
  · exact orderedProjectedCover (useC := true) hC hcLive hr hl (by simpa [chosen,Nat.and_comm] using he) safeOnMask coversTarget
  · exact orderedProjectedCover (useC := true) hC hcLive hl hr (by simpa [chosen] using he) safeOnMask coversTarget
  · exfalso
    apply hcLive
    have bound : BelowBits c output := by
      rw [he]
      simpa only [chosen,ite_true,Nat.and_self] using meetBelow (belowOrR ll c) (belowOrR rr c)

    exact fitsBelow bound ht

theorem oneProjectedForcesCover {ws : List Nat} {safety n target output b c : Nat}
    (hSafety : BelowBits safety n)
    (hB : GateFrom ws b) (hbLive : b &&& n ≠ 0)
    (hC : GateFrom (ws ++ [b]) c) (hcLive : c &&& n ≠ 0)
    (hOut : GateFrom (ws ++ [b,c]) output) (ht : output &&& n = 0)
    (coversTarget : BelowBits target output) :
    ∃ s : OnePattern, s.Valid safety ∧ BelowBits target (oneFinalValue ws safety s (n ||| target)) ∧
      ∃ need, ProjectedOneNeedAt ws safety n target s need ∧
        ∃ v, v &&& oneForbid safety s = v ∧ BelowBits need (safeCut (oneForbid safety s) ws v) ∧
          safeCut (oneForbid safety s) ws v &&& n ≠ 0 := by
  obtain ⟨s,valid,z,covers,live⟩ := oneProjectedPatternCover hSafety hC hcLive hOut ht coversTarget
  have high : BelowBits target (oneFinalValue ws safety s (n ||| target)) := by
    have hb : BelowBits target (n ||| target) := belowOrR n target
    have low : BelowBits target (oneFinalValue ws safety s b &&& (n ||| target)) := by
      simpa only [Nat.and_self] using meetBelow covers hb
    exact belowTrans low (rowwiseHigh (finalRowwise ws safety s) (fun h => oneFinalMono h ws safety s))
  have needB : BelowBits (oneNeedBase ws safety target s) b := rowwiseNeeded (finalRowwise ws safety s) covers
  obtain ⟨v,hv,upper⟩ := safeGateUpper hB z
  have upperLive : safeCut (oneForbid safety s) ws v &&& n ≠ 0 := fun zu => hbLive (fitsBelow upper zu)
  refine ⟨s,valid,high,?_⟩
  cases hs : s.third with
  | none => exact ⟨oneNeedBase ws safety target s,Or.inl ⟨rfl,Or.inl hs⟩,v,hv,belowTrans needB upper,upperLive⟩
  | some m =>
    have hm : m ∈ s.third := by rw [hs]; simp
    by_cases h0 : oneThirdValue ws s.cut m 0 &&& n = 0
    · obtain ⟨i,hi⟩ := existsTrueBit (live m hm)
      have bits : (oneThirdValue ws s.cut m b).testBit i = true ∧ n.testBit i = true := by
        simpa only [Nat.testBit_and,Bool.and_eq_true] using hi
      have z0 : (oneThirdValue ws s.cut m 0).testBit i = false := by
        simpa only [Nat.testBit_and,bits.2,Bool.and_true,Nat.zero_testBit] using
          congrArg (fun x : Nat => x.testBit i) h0
      have bitB := rowwiseTrueRequires (thirdRowwise ws s.cut m) bits.1 z0
      have notForbidden : (oneForbid safety s).testBit i = false := by
        simpa only [Nat.testBit_and,bitB,Bool.true_and,Nat.zero_testBit] using
          congrArg (fun x : Nat => x.testBit i) z
      have hcHigh := rowwiseHigh (n := n ||| target) (b := b) (thirdRowwise ws s.cut m) (fun h => oneThirdMono h ws s.cut m)
      have bitHigh := hcHigh i (by simp [Nat.testBit_and,Nat.testBit_or,bits.1,bits.2])
      exact ⟨oneNeedBase ws safety target s ||| 2 ^ i,Or.inr ⟨m,hm,h0,i,rfl,bits.2,bitHigh,notForbidden⟩,
        v,hv,belowTrans (orBelow needB (singleRowBelow bitB)) upper,upperLive⟩
    · exact ⟨oneNeedBase ws safety target s,Or.inl ⟨rfl,Or.inr ⟨m,hm,h0⟩⟩,v,hv,
        belowTrans needB upper,upperLive⟩

theorem oneProjectedAntichainCover {ws : List Nat} {safety n target output b c : Nat} {covered : Nat → Nat → Prop}
    (hSafety : BelowBits safety n)
    (coverage : ∀ s : OnePattern, s.Valid safety → BelowBits target (oneFinalValue ws safety s (n ||| target)) →
      ∀ need, ProjectedOneNeedAt ws safety n target s need →
        ∃ low forbid, covered low forbid ∧ BelowBits low need ∧ BelowBits forbid (oneForbid safety s))
    (refuted : ∀ low forbid, covered low forbid → ∀ u, u &&& forbid = u →
      BelowBits low (safeCut forbid ws u) → safeCut forbid ws u &&& n = 0)
    (hB : GateFrom ws b) (hbLive : b &&& n ≠ 0)
    (hC : GateFrom (ws ++ [b]) c) (hcLive : c &&& n ≠ 0)
    (hOut : GateFrom (ws ++ [b,c]) output) (ht : output &&& n = 0)
    (coversTarget : BelowBits target output) : False := by
  obtain ⟨s,valid,high,need,needIn,v,hv,rows,live⟩ :=
    oneProjectedForcesCover hSafety hB hbLive hC hcLive hOut ht coversTarget
  obtain ⟨small,forbid,hCover,low,someForbid⟩ := coverage s valid high need needIn
  let maxB := safeCut (oneForbid safety s) ws v
  have hGate : GateFrom ws maxB :=
    ⟨maxSide v ws, maxSide (minusBits (oneForbid safety s) v) ws,
      symbolicMaxSideOrFrom _ _, symbolicMaxSideOrFrom _ _, rfl⟩
  have allAvoid : maxB &&& oneForbid safety s = 0 :=
    Semi.cutSafe hv (Semi.maxSideSafe _ _) (Semi.maxSideSafe _ _)
  have avoid : maxB &&& forbid = 0 := by
    rw [Nat.and_comm]
    exact fitsBelow someForbid (by simpa only [Nat.and_comm] using allAvoid)
  obtain ⟨u,hu,lim⟩ := safeGateUpper hGate avoid
  have check := refuted small forbid hCover u hu (belowTrans (belowTrans low rows) lim)
  exact live (fitsBelow lim check)

namespace OneOut
open Semi
def ambient : Nat := 511

def flagged (b : Bool) (x : Nat) : Nat := if b then x else 0
def signedPossible (s : Scope) (r : Need) : Bool :=
  let f := r.forbidden
  (subsets f).any fun p =>
    let q := f ^^^ p
    if p > q then false else
    let v := side s p &&& side s q
    v &&& ambient != 0 && subset r.rows v

def preferKnown (data : List Need) (need forbid : Nat) : Bool :=
  data.any (fun n => subset n.rows need && subset n.forbidden forbid)

def checkFinalProposal (s : Scope) (data : List Need) (low high forbid cLow cHigh : Nat)
    (withThird : Bool) : Bool :=
  if forbid == ambient || !subset s.target high then true else
  let want := outside s.target low
  if !withThird || cLow &&& ambient != 0 then preferKnown data want forbid else
    let live := outside (cHigh &&& ambient) forbid
    (List.range 9).all (fun i => !live.testBit i || preferKnown data (want ||| (1 <<< i)) forbid)

def checkInner (s : Scope) (data : List Need) (p otherLow otherHigh directLow directHigh outForbid : Nat)
    (outLeft : Bool) (r : Nat) : Bool :=
  let v := p ^^^ r
  if r > v then true else
  let bmax := ambient ||| s.target
  let l := side s r
  let w := side s v
  let low := l &&& w
  let mode (left right : Bool) :=
    let high := (l ||| flagged left bmax) &&& (w ||| flagged right bmax)
    let cut := outForbid ||| flagged left r ||| flagged right v
    checkFinalProposal s data ((directLow ||| low) &&& otherLow)
      ((directHigh ||| high) &&& otherHigh) cut low high true
  if outLeft then mode true true else mode false false && mode false true && mode true false && mode true true

def checkOuter (s : Scope) (data : List Need) (p : Nat) (outLeft outRight : Bool) : Bool :=
  let q := s.negative ^^^ p
  let bmax := ambient ||| s.target
  let otherLow := side s q
  let otherHigh := otherLow ||| flagged outRight bmax
  if !subset s.target otherHigh then true else
  let directLow := side s p
  let directHigh := directLow ||| flagged outLeft bmax
  let cut := flagged outLeft p ||| flagged outRight q
  if cut == ambient || preferKnown data (outside s.target otherLow) cut then true else
  checkFinalProposal s data (directLow &&& otherLow) (directHigh &&& otherHigh) cut 0 0 false &&
    (p == ambient || (subsets p).all (checkInner s data p otherLow otherHigh directLow directHigh cut outLeft))

def allModes (s : Scope) (data : List Need) (p : Nat) : Bool :=
  checkOuter s data p false false && checkOuter s data p false true &&
    checkOuter s data p true false && checkOuter s data p true true

def checkScopeCoverage (s : Scope) (data : List Need) : Bool :=
  (subsets s.negative).all (allModes s data)

def checkScopeNeeds (s : Scope) (data : List Need) : Bool :=
  data.all (fun r => !signedPossible s r)
private theorem projectedMaskLt {p m k : Nat} (h : BelowBits p m) (hm : m < k) : p < k := by
  have le : p ≤ m := by rw [← belowMeetEq h]; exact Nat.and_le_right
  exact Nat.lt_of_le_of_lt le hm

private theorem projectedAllBits {p : Nat} (h : p < 512) : BelowBits p ambient := by
  intro i hi
  have ai : i < 9 := by
    by_contra hn
    have hb : p < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (i := 9) (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hb] at hi
    contradiction
  change (2 ^ 9 - 1).testBit i = true
  simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using ai

private theorem projectedXorBelow {p m : Nat} (h : p &&& m = p) : BelowBits (m ^^^ p) m :=
  fromSubset (beq_iff_eq.mpr (xorBound h))

private theorem projectedChosen (flag : Bool) (x : Nat) : BelowBits (chosen flag x) x := by
  cases flag
  · exact belowZero x
  · exact belowRefl x

private theorem projectedOuterForbidBelow {s : Scope} {p : Nat} (hp : p &&& s.negative = p)
    (readL readR : Bool) :
    BelowBits (flagged readL p ||| flagged readR (s.negative ^^^ p)) s.negative :=
  orBelow (belowTrans (projectedChosen readL p) (fromSubset (beq_iff_eq.mpr hp)))
    (belowTrans (projectedChosen readR _) (projectedXorBelow hp))

private theorem projectedOuterMode {s : Scope} {data : List Need} {p : Nat}
    (h : allModes s data p = true) (readL readR : Bool) : checkOuter s data p readL readR = true := by
  simp only [allModes,Bool.and_eq_true] at h
  cases readL <;> cases readR <;> tauto

private theorem projectedInnerMode {s : Scope} {data : List Need}
    {p rl rh dl dh f r : Nat} {outer left right : Bool}
    (h : checkInner s data p rl rh dl dh f outer r = true)
    (order : r ≤ p ^^^ r) (flags : outer = true → left = true ∧ right = true) :
    let v := p ^^^ r
    let bmax := ambient ||| s.target
    let l := side s r
    let w := side s v
    let low := l &&& w
    let high := (l ||| flagged left bmax) &&& (w ||| flagged right bmax)
    let cut := f ||| flagged left r ||| flagged right v
    checkFinalProposal s data ((dl ||| low) &&& rl) ((dh ||| high) &&& rh) cut low high true = true := by
  have good : ¬ r > p ^^^ r := by omega
  cases outer
  · simp only [checkInner,if_neg good,Bool.false_eq_true,ite_false,Bool.and_eq_true] at h
    cases left <;> cases right <;> tauto
  · obtain ⟨rfl,rfl⟩ := flags rfl
    simpa [checkInner,good] using h

private theorem projectedFinalSimple {s : Scope} {data : List Need}
    {low high forbid cLow cHigh : Nat} {withThird : Bool}
    (check : checkFinalProposal s data low high forbid cLow cHigh withThird = true)
    (upper : BelowBits s.target high) (small : forbid < ambient)
    (simple : withThird = false ∨ cLow &&& ambient ≠ 0) :
    preferKnown data (outside s.target low) forbid = true := by
  have highOk := toSubset upper
  have forbidNe : forbid ≠ ambient := Nat.ne_of_lt small
  rcases simple with rfl | live
  · simpa [checkFinalProposal,forbidNe,highOk] using check
  · cases withThird <;> simpa [checkFinalProposal,forbidNe,highOk,live] using check

private theorem projectedFinalWitness {s : Scope} {data : List Need}
    {low high forbid cLow cHigh i : Nat}
    (check : checkFinalProposal s data low high forbid cLow cHigh true = true)
    (upper : BelowBits s.target high) (small : forbid < ambient) (zero : cLow &&& ambient = 0)
    (row : ambient.testBit i = true) (highRow : cHigh.testBit i = true) (available : forbid.testBit i = false) :
    preferKnown data (outside s.target low ||| 2 ^ i) forbid = true := by
  have highOk := toSubset upper
  have forbidNe : forbid ≠ ambient := Nat.ne_of_lt small
  have all : (List.range 9).all (fun j => !(outside (cHigh &&& ambient) forbid).testBit j ||
      preferKnown data (outside s.target low ||| (1 <<< j)) forbid) = true := by
    simpa [checkFinalProposal,forbidNe,highOk,zero] using check
  have iBound : i < 9 := by
    change (2 ^ 9 - 1).testBit i = true at row
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using row
  have alive : (outside (cHigh &&& ambient) forbid).testBit i = true := by
    simp [outside,Nat.testBit_and,Nat.testBit_xor,row,highRow,available]
  have here := List.all_eq_true.mp all i (List.mem_range.mpr iBound)
  simpa [alive,Nat.shiftLeft_eq] using here

private theorem projectedPatternForbidBelow {s : Scope} {pat : OnePattern} (h : pat.Valid s.negative) :
    BelowBits (oneForbid s.negative pat) s.negative := by
  cases pat with
  | mk p readL readR third =>
    have hp : p &&& s.negative = p := h.1
    have outer : BelowBits (chosen readL p ||| chosen readR (minusBits s.negative p)) s.negative := by
      simpa only [complementXor hp,flagged,chosen] using projectedOuterForbidBelow hp readL readR
    apply orBelow outer
    cases third with
    | none => exact belowZero _
    | some m =>
      have hr : m.cut &&& p = m.cut := (h.2 m (by simp)).1
      have inner : BelowBits (oneThirdForbid p m) p := by
        unfold oneThirdForbid
        apply orBelow
        · exact belowTrans (projectedChosen _ _) (fromSubset (beq_iff_eq.mpr hr))
        · exact belowTrans (projectedChosen _ _) cutMaskLower
      exact belowTrans inner (fromSubset (beq_iff_eq.mpr hp))

private theorem projectedScopeCoverageKnown {s : Scope} {data : List Need} {pat : OnePattern} {need : Nat}
    (safety : s.negative < ambient) (coverage : checkScopeCoverage s data = true)
    (valid : pat.Valid s.negative)
    (upper : BelowBits s.target (oneFinalValue (inputs ++ [s.first]) s.negative pat (ambient ||| s.target)))
    (needAt : ProjectedOneNeedAt (inputs ++ [s.first]) s.negative ambient s.target pat need) :
    preferKnown data need (oneForbid s.negative pat) = true := by
  let ws := inputs ++ [s.first]
  cases pat with
  | mk p readL readR third =>
    let pat : OnePattern := ⟨p,readL,readR,third⟩
    let q := s.negative ^^^ p
    let bmax := ambient ||| s.target
    let rl := side s q
    let rh := rl ||| flagged readR bmax
    let dl := side s p
    let dh := dl ||| flagged readL bmax
    let out := flagged readL p ||| flagged readR q
    have hp : p &&& s.negative = p := valid.1
    have hpBits : BelowBits p s.negative := fromSubset (beq_iff_eq.mpr hp)
    have hqBits : BelowBits q s.negative := projectedXorBelow hp
    have safety9 : s.negative < 512 := by exact Nat.lt_trans safety (by decide)
    have pmem := subsetsComplete safety9 hpBits
    have ps : p < ambient := projectedMaskLt hpBits safety
    have qs : q < ambient := projectedMaskLt hqBits safety
    have width : ambient < 512 := by decide
    have outSmall : out < ambient := projectedMaskLt (projectedOuterForbidBelow hp readL readR) safety
    have allSmall : oneForbid s.negative pat < ambient :=
      projectedMaskLt (projectedPatternForbidBelow valid) safety
    have pEq : dl = maxSide p ws := sideEq s (Nat.lt_trans ps width)
    have qEq : rl = maxSide (minusBits s.negative p) ws := by
      rw [complementXor hp]
      exact sideEq s (Nat.lt_trans qs width)
    have rhHigh : BelowBits s.target rh := by
      rw [show rh = maxSide (minusBits s.negative p) ws ||| chosen readR bmax from congrArg (· ||| flagged readR bmax) qEq]
      exact belowRightPart upper
    have mode := projectedOuterMode (List.all_eq_true.mp coverage p pmem) readL readR
    have highOk := toSubset rhHigh
    have outNe := Nat.ne_of_lt outSmall
    by_cases coarse : preferKnown data (outside s.target rl) out = true
    · have hRows : outside s.target rl = oneCoarseRows ws s.negative s.target pat := by
        rw [qEq]
        rfl
      have hCut : out = oneCoarseForbid s.negative pat := by
        simp only [oneCoarseForbid,pat,complementXor hp]
        rfl
      rw [hRows,hCut] at coarse
      obtain ⟨entry,mem,found⟩ := List.any_eq_true.mp coarse
      have both := Bool.and_eq_true_iff.mp found
      have covered := oneProjectedCoarseCertificateApplies needAt (fromSubset both.1) (fromSubset both.2)
      exact List.any_eq_true.mpr ⟨entry,mem,Bool.and_eq_true_iff.mpr ⟨toSubset covered.1,toSubset covered.2⟩⟩
    have parts : checkFinalProposal s data (dl &&& rl) (dh &&& rh) out 0 0 false = true ∧
        (subsets p).all (checkInner s data p rl rh dl dh out readL) = true := by
      have pNe : p ≠ ambient := Nat.ne_of_lt ps
      simpa [checkOuter,q,bmax,rl,rh,dl,dh,out,highOk,outNe,coarse,pNe,Bool.and_eq_true] using mode
    change preferKnown data need (oneForbid s.negative pat) = true
    cases third with
    | none =>
      have patEq : pat = ⟨p,readL,readR,none⟩ := rfl
      have needEq : need = outside s.target (dl &&& rl) := by
        have hb : need = oneNeedBase ws s.negative s.target pat := by
          rcases needAt with ⟨h,_⟩ | ⟨m,hm,_⟩
          · exact h
          · have bad : m ∈ (none : Option OneThirdPattern) := by simpa [patEq] using hm
            simp at bad
        rw [hb,patEq,pEq,qEq]
        simp [oneNeedBase,oneFinalValue,outside,minusBits,flagged,chosen]
      have fEq : oneForbid s.negative pat = out := by
        rw [patEq]
        simp [oneForbid,out,q,complementXor hp,flagged,chosen]
      have allHigh : BelowBits s.target (dh &&& rh) := by
        rw [show dh = maxSide p ws ||| chosen readL bmax from congrArg (· ||| flagged readL bmax) pEq,
          show rh = maxSide (minusBits s.negative p) ws ||| chosen readR bmax from congrArg (· ||| flagged readR bmax) qEq]
        simpa [patEq,oneFinalValue] using upper
      rw [needEq,fEq]
      exact projectedFinalSimple parts.1 allHigh outSmall (Or.inl rfl)
    | some m =>
      have patEq : pat = ⟨p,readL,readR,some m⟩ := rfl
      have inPat : m ∈ pat.third := by rw [patEq]; simp
      obtain ⟨hm,order,flags⟩ := valid.2 m inPat
      let v := p ^^^ m.cut
      let lo := side s m.cut &&& side s v
      let hi := (side s m.cut ||| flagged m.readsLeft bmax) &&& (side s v ||| flagged m.readsRight bmax)
      let cut := out ||| flagged m.readsLeft m.cut ||| flagged m.readsRight v
      have rm : BelowBits m.cut p := fromSubset (beq_iff_eq.mpr hm)
      have vm : BelowBits v p := projectedXorBelow hm
      have rEq : side s m.cut = maxSide m.cut ws := sideEq s (projectedMaskLt rm (Nat.lt_trans ps width))
      have vEq : side s v = maxSide (minusBits p m.cut) ws := by
        rw [complementXor hm]
        exact sideEq s (projectedMaskLt vm (Nat.lt_trans ps width))
      have loEq : lo = oneThirdValue ws p m 0 := by
        simp [lo,rEq,vEq,oneThirdValue,chosen]
      have hiEq : hi = oneThirdValue ws p m bmax := by
        simp only [hi,rEq,vEq,oneThirdValue,flagged,chosen]
      have cutEq : oneForbid s.negative pat = cut := by
        rw [patEq]
        simp [oneForbid,oneThirdForbid,cut,out,q,v,complementXor hp,complementXor hm,flagged,chosen,Nat.or_assoc]
      have allHigh : BelowBits s.target ((dh ||| hi) &&& rh) := by
        rw [show dh = maxSide p ws ||| chosen readL bmax from congrArg (· ||| flagged readL bmax) pEq,
          show rh = maxSide (minusBits s.negative p) ws ||| chosen readR bmax from congrArg (· ||| flagged readR bmax) qEq,
          hiEq]
        simpa [patEq,oneFinalValue] using upper
      have baseEq : oneNeedBase ws s.negative s.target pat = outside s.target ((dl ||| lo) &&& rl) := by
        rw [patEq,pEq,qEq,loEq]
        simp [oneNeedBase,oneFinalValue,outside,minusBits,flagged,chosen]
      have inner := List.all_eq_true.mp parts.2 m.cut (subsetsComplete (Nat.lt_trans ps width) rm)
      have checked : checkFinalProposal s data ((dl ||| lo) &&& rl) ((dh ||| hi) &&& rh) cut lo hi true = true :=
        projectedInnerMode inner (by simpa only [complementXor hm] using order) flags
      rw [cutEq] at allSmall ⊢
      rcases needAt with ⟨needEq, absent | ⟨w,hw,live⟩⟩ | ⟨w,hw,zero,i,needEq,bit,hit,free⟩
      · simp at absent
      · have eq : w = m := by simpa [patEq,eq_comm] using hw
        subst w
        rw [needEq,baseEq]
        exact projectedFinalSimple checked allHigh allSmall (Or.inr (by simpa [patEq,loEq] using live))
      · have eq : w = m := by simpa [patEq,eq_comm] using hw
        subst w
        rw [needEq,baseEq]
        apply projectedFinalWitness checked allHigh allSmall
        · simpa [patEq,loEq] using zero
        · exact bit
        · simpa [patEq,hiEq,bmax] using hit
        · change (oneForbid s.negative pat).testBit i = false at free
          simpa only [cutEq] using free

private theorem projectedRefuted {s : Scope} {data : List Need} {r : Need}
    (checks : checkScopeNeeds s data = true) (mem : r ∈ data) (bounded : r.forbidden < 512)
    {u : Nat} (submask : u &&& r.forbidden = u)
    (covers : BelowBits r.rows (safeCut r.forbidden (inputs ++ [s.first]) u)) :
    safeCut r.forbidden (inputs ++ [s.first]) u &&& ambient = 0 := by
  by_contra nonzero
  let f := r.forbidden
  let q := f ^^^ u
  have uBits : BelowBits u f := fromSubset (beq_iff_eq.mpr submask)
  have qBits : BelowBits q f := projectedXorBelow submask
  have uMem := subsetsComplete bounded uBits
  have qMem := subsetsComplete bounded qBits
  have evalEq : side s u &&& side s q = safeCut f (inputs ++ [s.first]) u := by
    rw [sideEq s (projectedMaskLt uBits bounded),sideEq s (projectedMaskLt qBits bounded)]
    simp only [safeCut,f,complementXor submask,q]
  have nz : safeCut f (inputs ++ [s.first]) u &&& ambient ≠ 0 := nonzero
  have rows : subset r.rows (safeCut f (inputs ++ [s.first]) u) = true := toSubset covers
  have found : signedPossible s r = true := by
    apply List.any_eq_true.mpr
    by_cases h : u ≤ q
    · refine ⟨u,uMem,?_⟩
      change (if u > q then false else (side s u &&& side s q) &&& ambient != 0 && subset r.rows (side s u &&& side s q)) = true
      simp [show ¬ u > q by omega,evalEq,nz,rows]
    · refine ⟨q,qMem,?_⟩
      have inv : f ^^^ q = u := invXor f u
      change (if q > f ^^^ q then false else
        (side s q &&& side s (f ^^^ q)) &&& ambient != 0 && subset r.rows (side s q &&& side s (f ^^^ q))) = true
      rw [inv,Nat.and_comm (side s q) (side s u)]
      simp [show ¬ q > u by omega,evalEq,nz,rows]
  have h := List.all_eq_true.mp checks r mem
  rw [found] at h
  contradiction

theorem projectedScopeClosed (s : Scope) (data : List Need) (safety : s.negative < ambient)
    (coverage : checkScopeCoverage s data = true) (checks : checkScopeNeeds s data = true)
    {b c output : Nat}
    (hB : GateFrom (inputs ++ [s.first]) b) (bLive : b &&& ambient ≠ 0)
    (hC : GateFrom ((inputs ++ [s.first]) ++ [b]) c) (cLive : c &&& ambient ≠ 0)
    (hOut : GateFrom ((inputs ++ [s.first]) ++ [b,c]) output) (outputSafe : output &&& ambient = 0)
    (targetCovered : BelowBits s.target output) : False := by
  let covered (rows forbid : Nat) := (⟨rows,forbid⟩ : Need) ∈ data ∧ forbid < 512
  apply oneProjectedAntichainCover (covered := covered) (projectedAllBits (Nat.lt_trans safety (by decide)))
    _ _ hB bLive hC cLive hOut outputSafe targetCovered
  · intro pat vp hp need valid
    obtain ⟨r,mem,found⟩ := List.any_eq_true.mp (projectedScopeCoverageKnown safety coverage vp hp valid)
    have both := Bool.and_eq_true_iff.mp found
    have low := fromSubset both.1
    have forbid := fromSubset both.2
    have fLt : r.forbidden < 512 := projectedMaskLt (belowTrans forbid (projectedPatternForbidBelow vp))
      (Nat.lt_trans safety (by decide))
    exact ⟨r.rows,r.forbidden,⟨by cases r; exact mem,fLt⟩,low,forbid⟩
  · intro rows forbid haveEntry u submask contains
    exact projectedRefuted checks haveEntry.1 haveEntry.2 submask contains
def projectedColumns : List Nat := [9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 26, 27]

def scatter : List Nat → Nat → Nat
  | [],_ => 0
  | bit::rest,w =>
    (if w.testBit 0 then 1 <<< bit else 0) ||| scatter rest (w >>> 1)

def caseHeader : Array Nat := #[0x1a0c3aea3d00d0131c0bcea6e9289213240b2a7667e05a12280a63f3df88d0111c09f4fa1e40c0111c098ad9724000101c091ea6e92010101808c0be19c010102408167da7f83e0f280756bdbcf94e0e2c0682bdbcf10c0c180624be19c10c0c26056ed7bcf8ce0b2c049abdbce00e0a200402f5a7f80e0a1c0394fa1e40040a1c0328fa1e4004081c02bed9724004081c0252a6e9200008280192d7bce88a0316013cde1ac088031a00d8ee1e2002021c006ed9724000021c0002a6e9200202,
  0x1609bcde1ac1ac2f160968de1ac1ac2e160914de1ac12c2c1808baea3e01602c1c084ed97251242c1607f8de1ac0ac2b1607a4de1ac02c2a2606fa7667e06c281a0694ee1e2162262a05c3eddf9160241a055cee1e216024160508de1ac0a82324045e7dc7f86a221c03f2d9724020201c0386a6e9200020160330de1ac020201802d4be19c19c1f180278be19c11c1e18021cbe19c11c1c1601c8be19a19a1b18016cbe19c01c1a1c0100fa1e40c41924005677c7f85c18160000be19a09a13,
  0x1c0b80fa1e418040160b2cde1ac1ac3f160ad8de1ac1ac3e1c0a6cfa1e41e43d1c0a00fa1e41e43c1609acbe19a19a3b1e093677a538523a1c08c8fa1e40643a1c085cfa1e40e4391c07f0fa1e40643822075e7da67864381a06f8ee1e21e2371a0694ee1e2162362a05ce7dc7f876352a0506eddf3972341c0498ee1d21d2331a0434ee1e20623224039a77a57852322a02d2f3df58f4311c0266d9724020301c01faa6e92010302a0127eddf80703026006e77c7f870301c0000fa1e406030,
  0x1c0a2ad97245245c1c09bea6e92e925b1c0952a6e92c925a1c08e6a6e92292591c087aa6e92e925718081cbe19c194551c07b2a6e92e92531c0746a6e92292511806e8be19c1905018068e9e58c58c4f1c0622d97245244e1c05b4fa1e41a44d1c054ad97245244c1c04dea6e924924b1a0476bc7985984a1c0408fa1e41844a1c039cfa1e4184481a0338ee1e21a2471802de9e58c18445180282ea3e01a0451c0216a6e92492431a01b0ee1e2182422c00d7f5df8180402c0002f5dce58040,
  0x1c0962a6e92e92771c08f6d97243247618089aea3e03e0751c082ed9724324741c07c2a6e92e92731c0756a6e92a92721c06eaa6e92292711c067af47e03e0701c060cfa1e41e0701c05a2d97257246f1c0536d97257246e1c04cad97257246d1c045ed97257246c1c03f2d97255246b1c0386d97255246a160330de1ac1ac671c02c6d972432466160270de1ac1a4651c0206d9724324641c019aa6e9249263160144de1ac1a0601c00daa6e92e925f1c006ed97245245e1c0000fa1e41e45d,
  0x240b267da660248c180ac8be19c10c8c260a12d7bcf8ce8b1c09a6d97240048a1c093aa6e920028a2c0866bdbce00e8a2007cef5a7f80e8a1c0760fa1e40048a1c06f6d97240048828064a77a56012831605f4de1ac088831c058aa6e92002822c04afbdbce000801c0440fa1e4000801e03caacf98000801c034af467e000801c02ded97257247f1c0272d97257247e1c0206d97257247d1c019ad97257247c1c012ea6e92e927b1600d8de1ac1ac7a1c006ed9725324791c0002d972532478,
  0x2009f27dc3d82caa1c0986d9724024a81c091aa6e92002a61e08a2acf98100a416084cde1ac0a8a31c07e2a6e92002a216078cde1ac020a01c0722a6e92000a01806c4be19c19c9f180668be19c11c9e18060cbe19c11c9c1605b8be19a19a9b18055cbe19c01c9a2204ca77c3b81a9a1c045ed9724004991c03f2d9724004981c0384ee1d20d2931c031aa6e92892931c02aea6e92012921e0236d37a8080911801d8be19c010901c016ed9724000902400c27da7f83e8f280002bdbcf94e8e,
  0x160984de1ac1acbe1c091ad9725124bd1c08acfa1e41e4bc160858be19a19abb1e07e277a53852ba1c0774fa1e4064ba1c070ad9724024b91c069ed9724024b81c0632a6e92892b71c05c6a6e92012b618056aea3e01e0b51e04f2acf98110b41c0484ee1d21d2b31c041aa6e92012b21e03a2d37a80a0b11e032aacf98010b024027ef5c7f870b01c0210fa1e4060b01601bcde1ac1acaf160168de1ac1acae160114de1ac12cac1c00aad9725124ac160054de1ac0acab160000de1ac02caa,
  0x1609e8de1ac1a0e01c097ea6e92e92df1c0912d9724524de1c08a6d9724524dd1c083ad9724524dc1c07cea6e92e92db1c0762a6e92c92da1c06f6a6e92c92d718069aea3e01e0d51c062ea6e92e92d31805d0be19c190d01805769e58c58ccf1c050ad9724524ce1c049ed9724524cd1c0432d9724524cc1c03c6a6e92492cb1a035ebc798598ca1c02f0fa1e4184ca1c0286a6e92492c718022aea3e01a0c51c01bea6e92492c33000c3bdfdc590c01c0054fa1e4180c0160000de1ac1acbf,
  0x1a098aacf12e01001a0926d36a5601001e08aeacf98e01001a0846acfc2e01001e07ce77a53a01001c0762d9725724ff1c06f6d9725724fe1c068ad9725724fd1c061ed9725724fc1c05b2a6e92e92fb16055cde1ac1acfa1c04f2a6e92e92f7180496ea3e03e0f51c042aa6e92e92f31c03bcfa1e41e0f01c0352d9725724ef1c02e6d9725724ee1c027ad9725524ed1c020ed9725724ec1c01a2d9725524eb1c0136d9725524ea1c00caa6e92492e718006eea3e01e0e51c0002a6e92492e3,
  0x1c09aed9725621231c0942a6e92e03221e08ca77a53a41201c085ed9725621201c07f2a6e92e931f1c0786a6e92e131e1c071aa6e92e111c1c06aea6e92e931b1c0642a6e92e131a1c05d6d9725605191c056ad9725605181c04fea6e92e93131a049ad36a5601121e0422d37a9689111e03aa7da65a41101c033ea6e92e11101802e29e58c58d0f1a027aacfc2f430e1a0212acfc2f410c1a01aad37c56c50b1a0142acfc2e030a1c00d6d9725605081a006ed37c56c1031c0002a6e92e0302,
  0x1c09e6d97257253d1c097ad97257253c1c090ed97256253b1c08a2d97256253a1c0836d9725625391c07cad9725625381c075ea6e92e93371c06f2a6e92e1336180696ea3e03e1351e061eacf98f19341c05b2a6e92e93331c0546a6e92e13321e04ced37a96a9311e045677a53a51301e03deacf98e11301e036677a53a51301c02fad97257252f1c028ed97257252e1c0222d97257252c1c01b6d97256252b1c014ad97256252a1a00e6acf12e01281c007aa6e92e03261e0002acf98f0924,
  0x1c099ad9725705591c092ed9725705581c08c2a6e92e93571c0856a6e92e93551c07eaa6e92e93531a0786d36a5681521c071aa6e92e93511c06aea6e92e91501c0642d97257254f1c05d6d97257254e1c056ad97257254d1c04fed97257254c1c0492a6e92e934b1a042aacfc2f834a1c03bed9725705481c0352a6e92e93471802f6ea3e03a1451c028aa6e92e93431c021ea6e92e83421e01a6acf98f81401a0142d36a5681401a00daacfc2f81401c006ed97257253f1c0002d97257253e,
  0x1c099ea6e92e93731c0932a6e92e93721c08c6a6e92e937118086aea3e03e1701c07fed97257256f1c0792d97257256e1c0726d97257256d1c06bad97257256c1c064ed97257256b1c05e2d97257256a1a057eacf12f01681c0512d9725725671c04a6d9725725661c043ad9725725651c03ced9725725641c0362d9725721631c02f6d9725721621c028ad9725721601c021ed97257255f1c01b2d97257255e1c0146d97257255d1c00dad97257255c1c006ea6e92e935b1c0002a6e92e935a,
  0x1a09eaacfc2e038a1e097277a53a038a1c0906d97256058820088677c1bc09881a081ed37c56c1831c07b2a6e92e03822007327dc2dc09821a06ceacf12e01801a066ad36a5601801e05f2acf98e01801a058aacfc2e01801e051277a53a01801c04a6d97257257f1c043ad97257257e1c03ced97257257d1c0362d97257257c1c02f6d97257257b1c028ad97257257a1c021ed9725725791c01b2d9725725781c0146d9725725771c00dad9725725761c006ed9725725751c0002d972572574,
  0x1c0a6ea6e92e03a61e09f6acf98f09a41c098ad9725621a32808de77a57a43a21e086677a53a41a01c07fad9725621a01c078ea6e92e939f1c0722a6e92e139e1c06b6a6e92e119c1c064aa6e92e939b1c05dea6e92e139a1e05667da65a459a1c04fad97256059926045677a73a51981c03eaa6e92e93931e03727da65a41921e02fad37a9689911e02827da65a41901c0216a6e92e11901801ba9e58c58d8f1a0152acfc2f438e1a00eaacfc2f418c1a0082d37c56c58b20000277c1bc0b8a,
  0x1c0a1ed9725725bc1c09b2a6e92e93bb1e093a77a53a53ba1c08ced9725625b91c0862d9725625b81e07ea77a53a51b81c077ea6e92e93b71c0712a6e92e13b61806b6ea3e03e1b51e063eacf98f19b41c05d2a6e92e93b31c0566a6e92e13b21e04ee7da65a61b21e0476d37a96a9b11e03fe77a53a51b01e0386acf98e11b01e030e77a53a51b01c02a2d9725725af1c0236d9725725ae1c01cad9725725ac1c015ed9725625ab1c00f2d9725625aa1e007a77a53a43aa1e000277a53a41a8,
  0x1c098ed9725705d81c0922a6e92e93d71c08b6a6e92e93d51c084aa6e92e93d31a07e6d36a5681d21c077aa6e92e93d11c070ea6e92e91d01c06a2d9725725cf1c0636d9725725ce1c05cad9725725cd1c055ed9725725cc1c04f2a6e92e93cb1804969e58c58dca1c042ad9725705c81c03bea6e92e93c7180362ea3e03a1c51c02f6a6e92e93c31c028aa6e92e83c21e0212acf98f81c01a01aed36a5681c01a0146acfc2f81c01c00dad9725725bf1c006ed9725725be1c0002d9725725bd,
  0x1c099ea6e92e93f21c0932a6e92e93f11808d6ea3e03e1f01c086ad9725725ef1c07fed9725725ee1c0792d9725725ed1c0726d9725725ec1c06bad9725725eb1c064ed9725725ea1a05eaacf12f01e81c057ed9725725e71c0512d9725725e61c04a6d9725725e51c043ad9725725e41c03ced9725721e31c0362d9725721e21c02f6d9725721e01c028ad9725725df1c021ed9725725de1c01b2d9725725dd1c0146d9725725dc1c00daa6e92e93db1c006ea6e92e93da1c0002d9725705d9,
  0x1c0512d9725725ff1c04a6d9725725fe1c043ad9725725fd1c03ced9725725fc1c0362d9725725fb1c02f6d9725725fa1c028ad9725725f91c021ed9725725f81c01b2d9725725f71c0146d9725725f61c00dad9725725f51c006ed9725725f41c0002a6e92e93f3]
def proofPayload : Array Nat := #[0x1a039422a817408cc1158138852909320ee0316049c07681400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060c8382c0e0380323081d0341501298212508258051600638015c022a4121a028e01831050f8081c0308c1882c03892112861112c0311c00c3800e8c0c432014a2050941042c02234024fe040a4060981888604138038a80d0b016000e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603807482660d2c06c8195069a036814e0136045c02f0142c0b054060c41a07008ac0a42601198204b004950031a005a8090e0089a0184a184e00c1a05432028380300b02907002ac0a12602198204b0088d002e20d0fc08548305c009340385400f286119008f0050d02c15012320303803802a0c41c00ab0311605093010cc10294308b008b10687e042a4102e004aa054340385400f606119008f0050d02c15012320303803803807482660d2c06c8195069a036814e0136045c02f0140150322a0612a01294222b00d0e00334038fc08560509a010e2050a4090c80e3803068160c81a0b001e60c23802202a0c41c00ab0311605093010cc10294308b008b10687e042a4102e004aa054340385400f606119008f0050d02c150123203038038982c0700c0d0109c022a41a0a8025600554150c82849801e30c234012d00916018380283803800e02cc115806e017209541cc414d01b80e581cb013a045c03681200e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603800d503095009541889830928445601a34038fc08560409a010e2050a409148463803068160c81a0b001ea0c2380220700e904cc1a580d506b2063406d0296045c02f01401c0598239029601e411a812d01720e6812b039882b80e380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0x700e904cc1a580d506b2063406d0296045c02f0140700ed04cc1a580d506b2063406d029604780a38050700e904cc1a580d506b2063406d0296045c02f01403806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f0140700e904cc1a580d506b2063406d0296045c02f014320e0b038250815404a508258051600638015c022380331048a8321a028c4141a021d0343806098211c03001c0598239029601e411a812d01720e6812b039882b80e380608c1882c0382a01232031860a11c00c8c0c83800e8c0c432014a2050941042c02234024fe040a4060981888604138038b0160a80d001c0598239029601e411a812d01720e6812b039882b80e38060700e904cc1a580d506b2063406d0296045c02f01423022780d8d02a11810470031a00c94089d0361300a34038c4340a805320a81c00a98084b0049c0113803800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01403807482660d2c06c8195069a036814e0136045c02f01403807482660d2c06c8195069a036814e0136045c02f01403807482660d2c06c8195069a036814e0136045c02f01411824b01a605a8353847106521ae028c81b206340603807482660d2c06c8195069a036814e0136045c02f01400e02cc115806e017209541cc414d01b80e581cb013a045c0368122a0644a0449408438015600a4c0448c082580253008b40386804348323c0881a00cb01a0e00c2c0d01c00c0580e304a605a834d01a608e20ca435c051903640c,
  0xe02cc115806e017209541cc414d01b80e581cb013a045c0368120700e904cc1a580d506b2063406d0296045c02f0140700ed04cc1a580d506b2063406d029604780a380500e02cc115806e017209541cc414d01b80e581cb013a045c03681200e02cc115806e017209541ccc14d01b80e581cb013a047409380611824b01a605a8353847106521ae028c81b20634062c03b02aa812c8348c194c056805c40cc40ae00c64069429a40ae034680600e02cc115806e017209541cc414d01b80e581cb013a045c03681200e02cc115806e017209541cc414d01b80e581cb013a045c03681200e02cc115806e017209541cc414d01b80e581cb013a045c03681201e8243805581a2e0853052d0222c01b408578227005540632029c0186806701a3d010e00c01c0598239029601e411a812d01720e6812b039882b80e380601c0598239029601e411a812d01720e6812b039882b80e3806580e0a834160340e0114604198084a8018d0029c00ab0190e0089500a64110a81a0d00c25022701a0d02a0b004b40a1380304c18838018e007260623201454022b00e2a0822c0228c082c80c720301a009c40a0a804b4068701607001d60621a0123803800b01a6058c139072a04e411680b8872d09520ae038c81aa05340601c0598239029601e411a812d01720e6812b039882b80e380600b00bf044a812460c720d09809dc115408710318814a40a700636084d0096406701a3e010d00c4c0c838018e00aa60623201458062b00e2a0a22c022c40a118105a0109c009a4225c05834068640607001d60621a0123803800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380608c1882c0382a01232031860a11c00c8c0c83800e8c0c432014a2050941042c02234024fe040a4060981888604138038b0160a80d00190582c0704a04194084b005160031c00570044700313004d40c868042d00a1500968150b01a1c068260223803000e02cc115806e017209541cc414d01b80e581cb013a045c036812,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603807482660d2c06c8195069a036814e0136045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603807482660d2c06c8195069a036814e0136045c02f01403806c8156074c12c8295049a076818e0236045c04f01800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380634039421540db032a4326406bc11c424e014e012c818d028700a00e02cc115806e017209541cc414d01b80e581cb013a045c03681200e02cc115806e017209541cc414d01b80e581cb013a045c03681201c0598239029601e411a812d01720e6812b039882b80e380603806c8156074c12c8295049a076818e0236045c04f01803806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c0598239029601e411a812d01720e6812b039882b80e3806320388a0822c0382a012320312c031921888c1881c00c1a00a380389e08432014a80d086041941043402498188fe000a2050b0160a40600260c42c0129410330611601c7e042c82c1883413003d2184fc01160623f0021a00954022c808780b0680d03801550409a01138038,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc11580ba046c10e414a864d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803bc026405c424580e9832c828e011a8316809b012d014700ee01800e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e02cc115806e017209541cc414d01b80e581cb013a045c036812,
  0xe0156068b0294c10b4088b006d02152085c0159044a834640538030d00cc418f01a19012e00c03807482660d2c06c8195069a036814e0136045c02f0140150322a0612a01294222b00d0e00334038fc08560509a010e2050a4090c80e3803068160c81a0b001e60c23802200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380602a0c41c00ab0311605093010cc10294308b008b10687e042a4102e004aa054340385400f606119008f0050d02c150123203038038982c0700c0d0109c022a41a0a8025600554150c82849801e30c234012d00916018380283803800e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060b034640d0d00c580554035409250c59068c8192a02aa0438868c40a520938030c80c6804e810b80d0e00a0700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38069418834038940a88a1848c1021c00a9818898142260212c0222a0079208138012a20d0fe0409404838038a40609818432011b0050a816000e02cc115806e017209541cc414d01b80e581cb013a045c0368123803b012580d98219851c824a842e0146806e064d028e012b062d018700a0380c0e0229838310815802aa0d04c01e3084c8209a012d0122c060e0141c03800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc11580ba046c10e414a864d01b81a700ab045c03340a380600e01cc11580ba046c10e414a864d01b81a700ab045c03340a3806,
  0xc4344604bc070380334034a0493015d03cc4312a02a50c59058d020ac0266023a04800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803b012580d98219851c824a842e0146806e064d028e012b062d018700a0700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603807482660d2c06c8195069a036814e0136045c02f01403807482660d2c06c8195069a036814e0136045c02f01403807482660d2c06c8195069a036814e0136045c02f01411824b01a605a8353847106521ae028c81b206340603807482660d2c06c8195069a036814e0136045c02f0140128121c01cc048b00b1811a81254087e0512811a41a58188d00de828f0247c008e00d306200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600b01c6094c0ad01720e5409680d904710e5812a415c071903540a00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803a812580d98219851c824a862c8146806e068d028e012b042e018700a03807482660d2c06c8195069a036814e0136045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38062c0b054060c41a07008ac0a42601198204b004950031a005a8090e0089a0184a184e00c1a05432028380300b02907002ac0a12602198204b0088d002e20d0fc08548305c009340385400f286119008f0050d02c150123203038038,
  0x700ed04cc1a580d506b2063406d029604780a380500e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e02cc115806e017209541ccc14d01b80e581cb013a047409380611824b01a605a8353847106521ae028c81b20634062c03b02aa812c8348c194c056805c40cc40ae00c64069429a40ae034680600e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c0770183803b012580d98219851c824a842e0146806e064d028e012b062d018700a00b01a6058c139072a04e411680b8872d09520ae038c81aa05340600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803a812580d98219851c824a862c8146806e068d028e012b042e018700a3803b012580d98219851c824a842e0146806e064d028e012b062d018700a260701c03038045303416005541504c00f18110700616014d0191881055004f0150c808560681a0093803800e02cc115806e017209541cc414d01b80e581cb013a045c0368120700e904cc1a580d506b2063406d0296045c02f0140700ed04cc1a580d506b2063406d029604780a38050700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f0140700e904cc1a580d506b2063406d0296045c02f014,
  0x700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603807482660d2c06c8195069a036814e0136045c02f01403806c8156074c12c8295049a076818e0236045c04f01800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380634039421540db032a4326406bc11c424e014e012c818d028700a00e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063401c520181e0049283089e080c50c0870013f00c0940244c0c223040258021a415007000fa010270011a20c87f0100e0071d00a0b00287d0842c0321502a000e02cc115806e017209541cc414d01b80e581cb013a045c0368120700e904cc1a580d506b2063406d0296045c02f014,
  0x1c039822b017208d421a844d00f8196814e01560cb406380601c039822b01720a700aa8659031a037032d0236086c1138033803b012580d98219851c824a842e0146806e064d028e012b062d018700a380398215809c821a841c8246805e064d028b012b062d018700e2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060700e904cc1a580d506b2063406d0296045c02f01400e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e02cc115806e017209541cc414d01b80e581cb013a045c03681200e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a380600e01cc29580ba046c10e40ca814d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38062c03a812c8348c114c056805c434c40ae00c64069429a412b02ae034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b01720a700aa8659031a037032d0236086c1138033803a812580d98219851c824a862c8146806e068d028e012b042e018700a3805b0349821d022580370058c19a834c80ae00c6806c822c41ae034700600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c8295049a076818e0236045c04f018380398215809c821a841c8246805e064d028b012b062d018700e380398215809c821a841c8246805e064d028b012b062d018700e380398215805c824a812a862c814680ee068d021b041d0287009380398215809c821a841c8246805e064d028b012b062d018700e00e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806380398215805c824a812a862c814680ee068d021b041d028700900e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c0770183803b012580d98219851c824a842e0146806e064d028e012b062d018700a00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803a812580d98219851c824a862c8146806e068d028e012b042e018700a2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e03468063803b012580d98219851c824a842e0146806e064d028e012b062d018700a2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b017208d421a844d00f8196814e01560cb406380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803b012580d98219851c824a842e0146806e064d028e012b062d018700a,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b01720a700aa8659031a037032d0236086c11380300e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806380398215809c821a841c8246805e064d028b012b062d018700e00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803b012580d98219851c824a842e0146806e064d028e012b062d018700a01c039822b01720a700aa8659031a037032d0236086c113803380398215809c821a841c8246805e064d028b012b062d018700e00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b017208d421a844d00f8196814e01560cb406380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0x380398215809c821a841c8246805e064d028b012b062d018700e2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806b0349432a8142c051c03980a8c11a8119409a414c42c3406b0329832c82c3806380398215805c824a812a862c814680ee068d021b041d028700900e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806c4348c32d02458051c03d0219809940ac824a81c4c06c4329432b01c5406982101c039822b017208d421a844d00f8196814e01560cb406380601c039822b01720a700aa8659031a037032d0236086c1138033803b012580d98219851c824a842e0146806e064d028e012b062d018700a380398215809c821a841c8246805e064d028b012b062d018700e2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803b012580d98219851c824a842e0146806e064d028e012b062d018700a00e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060c81a1a01aa048580554035819250c59068c8192a02aa0438868c40a520938030c80cd0213402780d0e00a2c03a812c8348c114c056805c434c40ae00c64069429a412b02ae034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806c41a3805b0349821d022580370058c19a834c80ae00c6806c822e034700600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38060581a0d0076062a8114a187408990345402ca146a042d009c4325204a90458814e00c3203b80d0e00c00e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806c41a3805b0349821d022580370058c19a834c80ae00c6806c822e03470063803a812580d98219851c824a862c8146806e068d028e012b042e018700a3805b0349821d022580370058c19a834c80ae00c6806c822c41ae034700600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c8295049a076818e0236045c04f018380398215809c821a841c8246805e064d028b012b062d018700e380398215809c821a841c8246805e064d028b012b062d018700e380398215805c824a812a862c814680ee068d021b041d0287009b0349432a8142c05c82c1c03980a8c11a8119409a414c42c3406b03298323806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38062c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38062c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c0770183803b012580d98219851c824a842e0146806e064d028e012b062d018700a00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806c41a3805b0349821d022580370058c19a834c80ae00c6806c822e03470063803a812580d98219851c824a862c8146806e068d028e012b042e018700a2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e03468063803b012580d98219851c824a842e0146806e064d028e012b062d018700a2c03b02aa812c8348c114c056805c434c40ae00c64069429a412e034680600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38062c03b02aa812c8348c114c056805c434c40ae00c64069429a412e03468062c03b02aa812c8348c114c056805c434c40ae00c64069429a412e0346806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b01720a700aa8659031a037032d0236086c11380300e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c8295049a076818e0236045c04f01800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a38063803b012580d98219851c824a842e0146806e064d028e012b062d018700a01c039822b01720a700aa8659031a037032d0236086c113803380398215809c821a841c8246805e064d028b012b062d018700e00e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380603806c8156074c12c831c046a08b409d0296049c07701800e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380601c039822b017208d421a844d00f8196814e01560cb406380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806,
  0xe01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a380600e01cc21580ba046c10e414a844d01b81a700ab045c03340a3806]
def signatureIndex : Nat := 0x3d43d33d23d13d03cf3ce3cd3cc3cb3ca3c93c83c73c63c53c43c33c23c13c03bf0003be3bd3bc3bb3ba3b93b80003b73b63b53b43b33b23b13b03af3ae0003ad0003ac3ab3aa3a93a83a73a63a53a43a30003a23a10003a000039f39e00079b39a39939839739639539459239139038f38e38d58b38a78738638500038438358100038000037f00037e37d37c00057a37937800037737657437337200000000000037137036f56d36c36b00036a369766000564000000000000363561000b5c35b35a35935835735635535435335235135034f34e34d34c34b34a34934834734600034534434334234134033f00033e33d33c33b33a33933833733633500033400033333233133032f32e32d32c32b32a00032932800032700032632500072232132031f31e31d31c31b31a31931831731631531431371030f30e00030d30c30b00030a0003090003083073060005043033020003013002ff2fe2fd0000000000002fc2fb2fa4f82f72f60002f52f42f30002f20000000000002f12f0000aeb2ea2e92e82e72e62e50000002e40002e30002e20000002e12e02df2de2dd2dc2db0000002da0002d90002d80000002d72d62d52d42d32d22d10000002d00002cf0002ce0000002cd2cc2cb2ca2c92c84c60000002c50002c40002c30000004c12c02bf2be2bd2bc4ba2b92b82b72b62b52b42b32b22b16ae2ad2ac0004aa2a94a70002a60002a50002a42a32a20004a029f29e00029d29c49a29929800000000000049629529449229129000048e28da8800028700000000000048528400088027f27e27d27c27b27a27927827727627527427327227146f26e26d26c26b26a26900000026826726626526400000026326226126025f25e25d25c00025b00025a00025900025825725625525425325245000024f24e00044c00024b24a00064724624524424324244023f43d23c23b23a239238436235a3022f22e00062b22a22900022800022700042522422300062021f21e00021d21c21b21a21900000000000061621541361020f20e00040c20b608000605000000000000403600000000

def metaAt (i : Nat) : Nat := caseHeader[i/24]! >>> (64*(i%24))

def chosenPositivePositions (row : Nat) : List Nat :=
    (projectedColumns.zipIdx).filterMap (fun (p,k) =>
      if row.testBit (21+k) then some p else none)

def expandProjected (w : Nat) : Nat :=
  ((w &&& 255) <<< 9) ||| (((w >>> 8) &&& 3) <<< 23) ||| (((w >>> 10) &&& 3) <<< 26)

def scopeAtOne (i : Nat) : Scope :=
  let word := metaAt i
  ⟨(word &&& 511) ||| expandProjected ((word >>> 9) &&& 4095),
   (word >>> 33) &&& 511,
   expandProjected ((word >>> 21) &&& 4095)⟩

def needAtOne (i : Nat) : List Need :=
  let word := metaAt i
  let safety := (word >>> 33) &&& 511
  let pos := chosenPositivePositions word
  let neg := (List.range 9).filter (fun j => safety.testBit j)
  let m := pos.length
  let width := m+4+neg.length
  let raw := proofPayload[i/24]! >>> (8*((word >>> 42) &&& 32767))
  (List.range ((word >>> 57) &&& 127)).map (fun j =>
    let part := raw >>> (width*j)
    let witness := (part >>> m) &&& 15
    ⟨scatter pos part ||| (if witness==0 then 0 else 1 <<< (witness-1)),
     scatter neg (part >>> (m+4))⟩)

def candidatesForSign (sign : Nat) : List Nat :=
  let entry := (signatureIndex >>> (12*sign)) &&& 4095
  (List.range (entry >>> 9)).map (·+(entry &&& 511))
def firstSuitable (a i : Nat) : Bool :=
  let w := scopeAtOne i
  i < 469 && (w.first &&& 511 == a &&& 511) && subset (a &&& w.target) w.first

def firstOneCovered (a : Nat) : Bool :=
  let sign := a &&& 511
  if sign == 0 then true else
  (candidatesForSign sign).any (firstSuitable a)

def firstOneRow (p : Nat) : Bool :=
  (subsets (511 ^^^ p)).all (fun r => if p > r then true else firstOneCovered (bare p &&& bare r))

def allFirstOneCovered : Bool := (List.range 512).all firstOneRow
theorem allFirstOneCoveredTrue : allFirstOneCovered = true := by decide +kernel

theorem oneScopeBounds :
  (List.range 469).all (fun i =>
    (scopeAtOne i).negative < 511 && subset (scopeAtOne i).target 536870400) = true := by decide +kernel
def SignPreserving (n t x y : Nat) : Prop :=
  ScopedLE n t x y ∧ ScopedLE n 0 y x

theorem signsRefl (n t x : Nat) : SignPreserving n t x x :=
  ⟨scopedRefl _ _ _,scopedRefl _ _ _⟩

theorem signsJoin {n t a b c d : Nat} (h : SignPreserving n t a c) (j : SignPreserving n t b d) :
    SignPreserving n t (a ||| b) (c ||| d) :=
  ⟨scopedJoin h.1 j.1,scopedJoin h.2 j.2⟩

theorem signsMeet {n t a b c d : Nat} (h : SignPreserving n t a c) (j : SignPreserving n t b d) :
    SignPreserving n t (a &&& b) (c &&& d) :=
  ⟨scopedMeet h.1 j.1,scopedMeet h.2 j.2⟩

theorem liftSignsOr {n t : Nat} {xs ys : List Nat} {x : Nat}
    (h : OrFrom xs x) (related : List.Forall₂ (SignPreserving n t) xs ys) :
    ∃ y, OrFrom ys y ∧ SignPreserving n t x y := by
  induction h generalizing ys with
  | nil =>
    cases related
    exact ⟨0,.nil,signsRefl _ _ _⟩
  | skip h ih =>
    cases related with
    | cons hHere hRest =>
      obtain ⟨y,hy,hd⟩ := ih hRest
      exact ⟨y,.skip hy,hd⟩
  | take h ih =>
    cases related with
    | cons hHere hRest =>
      obtain ⟨y,hy,hd⟩ := ih hRest
      exact ⟨_,.take hy,signsJoin hHere hd⟩

theorem liftSignsGate {n t : Nat} {xs ys : List Nat} {x : Nat}
    (h : GateFrom xs x) (related : List.Forall₂ (SignPreserving n t) xs ys) :
    ∃ y, GateFrom ys y ∧ SignPreserving n t x y := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  obtain ⟨a,ha,la⟩ := liftSignsOr hl related
  obtain ⟨b,hb,rb⟩ := liftSignsOr hr related
  exact ⟨a &&& b,⟨a,b,ha,hb,rfl⟩,signsMeet la rb⟩

theorem signsPrefix (n t : Nat) (ws : List Nat)
    {xs ys : List Nat} (h : List.Forall₂ (SignPreserving n t) xs ys) :
    List.Forall₂ (SignPreserving n t) (ws ++ xs) (ws ++ ys) := by
  induction ws with
  | nil => exact h
  | cons x ws ih => exact List.Forall₂.cons (signsRefl n t x) ih

theorem signsOfFirst {a g : Nat} {s : Scope} (upper : BelowBits a g)
    (same : g &&& 511 = a &&& 511) (sameScopeSign : s.first &&& 511 = g &&& 511)
    (pos : BelowBits (g &&& s.target) s.first) : SignPreserving 511 s.target a s.first := by
  have eq := sameScopeSign.trans same
  constructor
  · constructor
    · intro i nBit fBit
      have bits := congrArg (fun w => w.testBit i) eq
      simpa only [Nat.testBit_and,nBit,fBit,Bool.and_true] using bits.symm
    · intro i tBit aBit
      apply pos i
      simpa only [Nat.testBit_and,tBit,Bool.and_true] using upper i aBit
  · constructor
    · intro i nBit aBit
      have bits := congrArg (fun w => w.testBit i) eq
      simpa only [Nat.testBit_and,nBit,aBit,Bool.and_true] using bits
    · intro i zero
      simp at zero

theorem orderedFirstScopeOne {a p q : Nat} (hn : p &&& 511 = p) (hcomp : q &&& (511 ^^^ p) = q)
    (pq : p ≤ q) (nonzero : a &&& 511 ≠ 0) (upper : BelowBits a (bare p &&& bare q))
    (exactSigns : (bare p &&& bare q) &&& 511 = a &&& 511) :
    ∃ i < 469, SignPreserving 511 (scopeAtOne i).target a (scopeAtOne i).first := by
  have member : q ∈ subsets (511 ^^^ p) := subsetsComplete (inNineBits (xorBound hn))
    (fromSubset (beq_iff_eq.mpr hcomp))
  have group := List.all_eq_true.mp allFirstOneCoveredTrue _ (List.mem_range.mpr (inNineBits hn))
  have covered : firstOneCovered (bare p &&& bare q) = true := by
    unfold firstOneRow at group
    have := List.all_eq_true.mp group _ member
    simpa [show ¬ q < p by omega] using this
  have nz : (bare p &&& bare q) &&& 511 ≠ 0 := fun h => nonzero (exactSigns.symm.trans h)
  have found : (candidatesForSign ((bare p &&& bare q) &&& 511)).any
      (firstSuitable (bare p &&& bare q)) = true := by
    simpa [firstOneCovered,nz] using covered
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp found
  obtain ⟨left,pos⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨idx,neg⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨i,of_decide_eq_true idx,signsOfFirst upper exactSigns (beq_iff_eq.mp neg) (fromSubset pos)⟩

theorem selectFirstOne {a : Nat} (ha : GateFrom inputs a) (nonzero : a &&& 511 ≠ 0) :
    ∃ i < 469, SignPreserving 511 (scopeAtOne i).target a (scopeAtOne i).first := by
  obtain ⟨p,q,hp,hq,disjoint,upper,exactSigns⟩ := firstCutExact ha
  by_cases order : p ≤ q
  · exact orderedFirstScopeOne hp (rightInComplement hq disjoint) order nonzero upper exactSigns
  · have swapped : q &&& p = 0 := by rwa [Nat.and_comm]
    exact orderedFirstScopeOne hq (rightInComplement hp swapped) (by omega) nonzero
      (by simpa only [Nat.and_comm (bare p) (bare q)] using upper)
      (by simpa only [Nat.and_comm (bare p) (bare q)] using exactSigns)

def ScopeOneClosed (s : Scope) : Prop :=
  ∀ b c output,
    GateFrom (inputs ++ [s.first]) b → GateFrom (inputs ++ [s.first,b]) c →
    b &&& 511 ≠ 0 → c &&& 511 ≠ 0 →
    GateFrom (inputs ++ [s.first,b,c]) output → output &&& 511 = 0 →
    BelowBits s.target output → False

theorem oneOutputFromScopes (cert : ∀ i < 469, ScopeOneClosed (scopeAtOne i)) {a b c out : Nat}
    (ha : GateFrom inputs a) (hb : GateFrom (inputs ++ [a]) b)
    (hc : GateFrom (inputs ++ [a,b]) c) (na : a &&& 511 ≠ 0)
    (nb : b &&& 511 ≠ 0) (nc : c &&& 511 ≠ 0)
    (hOut : GateFrom (inputs ++ [a,b,c]) out) (hout : out = 536870400) : False := by
  obtain ⟨i,hi,rel⟩ := selectFirstOne ha na
  let s := scopeAtOne i
  have smallTarget : BelowBits s.target 536870400 := by
    have row := List.all_eq_true.mp oneScopeBounds i (List.mem_range.mpr hi)
    exact fromSubset (Bool.and_eq_true_iff.mp row).2
  obtain ⟨b',hb',relB⟩ := liftSignsGate hb (signsPrefix _ _ inputs (.cons rel .nil))
  obtain ⟨c',hc',relC⟩ := liftSignsGate hc (signsPrefix _ _ inputs (.cons rel (.cons relB .nil)))
  obtain ⟨out',ho',relOut⟩ := liftSignsGate hOut (signsPrefix _ _ inputs (.cons rel (.cons relB (.cons relC .nil))))
  have nb' : b' &&& 511 ≠ 0 := fun h => nb (scopedSafety relB.2 h)
  have nc' : c' &&& 511 ≠ 0 := fun h => nc (scopedSafety relC.2 h)
  have ambientSafe : out &&& 511 = 0 := by rw [hout]; decide
  apply cert i hi b' c' out' hb' hc' nb' nc' ho' (scopedSafety relOut.1 ambientSafe)
  intro j hj
  apply relOut.1.2 j hj
  rw [hout]
  exact smallTarget j hj

def oneNumbers (i : Nat) : Bool :=
  let s := scopeAtOne i
  let ns := needAtOne i
  checkScopeCoverage s ns && checkScopeNeeds s ns

def oneChunk (c : Nat) : List Nat :=
  List.range' (6*c) (min 6 (469 - 6*c))

theorem oneBlock0 : (oneChunk 0).all oneNumbers = true := by decide +kernel

theorem oneBlock1 : (oneChunk 1).all oneNumbers = true := by decide +kernel

theorem oneBlock2 : (oneChunk 2).all oneNumbers = true := by decide +kernel

theorem oneBlock3 : (oneChunk 3).all oneNumbers = true := by decide +kernel

theorem oneBlock4 : (oneChunk 4).all oneNumbers = true := by decide +kernel

theorem oneBlock5 : (oneChunk 5).all oneNumbers = true := by decide +kernel

theorem oneBlock6 : (oneChunk 6).all oneNumbers = true := by decide +kernel

theorem oneBlock7 : (oneChunk 7).all oneNumbers = true := by decide +kernel

theorem oneBlock8 : (oneChunk 8).all oneNumbers = true := by decide +kernel

theorem oneBlock9 : (oneChunk 9).all oneNumbers = true := by decide +kernel

theorem oneBlock10 : (oneChunk 10).all oneNumbers = true := by decide +kernel

theorem oneBlock11 : (oneChunk 11).all oneNumbers = true := by decide +kernel

theorem oneBlock12 : (oneChunk 12).all oneNumbers = true := by decide +kernel

theorem oneBlock13 : (oneChunk 13).all oneNumbers = true := by decide +kernel

theorem oneBlock14 : (oneChunk 14).all oneNumbers = true := by decide +kernel

theorem oneBlock15 : (oneChunk 15).all oneNumbers = true := by decide +kernel

theorem oneBlock16 : (oneChunk 16).all oneNumbers = true := by decide +kernel

theorem oneBlock17 : (oneChunk 17).all oneNumbers = true := by decide +kernel

theorem oneBlock18 : (oneChunk 18).all oneNumbers = true := by decide +kernel

theorem oneBlock19 : (oneChunk 19).all oneNumbers = true := by decide +kernel

theorem oneBlock20 : (oneChunk 20).all oneNumbers = true := by decide +kernel

theorem oneBlock21 : (oneChunk 21).all oneNumbers = true := by decide +kernel

theorem oneBlock22 : (oneChunk 22).all oneNumbers = true := by decide +kernel

theorem oneBlock23 : (oneChunk 23).all oneNumbers = true := by decide +kernel

theorem oneBlock24 : (oneChunk 24).all oneNumbers = true := by decide +kernel

theorem oneBlock25 : (oneChunk 25).all oneNumbers = true := by decide +kernel

theorem oneBlock26 : (oneChunk 26).all oneNumbers = true := by decide +kernel

theorem oneBlock27 : (oneChunk 27).all oneNumbers = true := by decide +kernel

theorem oneBlock28 : (oneChunk 28).all oneNumbers = true := by decide +kernel

theorem oneBlock29 : (oneChunk 29).all oneNumbers = true := by decide +kernel

theorem oneBlock30 : (oneChunk 30).all oneNumbers = true := by decide +kernel

theorem oneBlock31 : (oneChunk 31).all oneNumbers = true := by decide +kernel

theorem oneBlock32 : (oneChunk 32).all oneNumbers = true := by decide +kernel

theorem oneBlock33 : (oneChunk 33).all oneNumbers = true := by decide +kernel

theorem oneBlock34 : (oneChunk 34).all oneNumbers = true := by decide +kernel

theorem oneBlock35 : (oneChunk 35).all oneNumbers = true := by decide +kernel

theorem oneBlock36 : (oneChunk 36).all oneNumbers = true := by decide +kernel

theorem oneBlock37 : (oneChunk 37).all oneNumbers = true := by decide +kernel

theorem oneBlock38 : (oneChunk 38).all oneNumbers = true := by decide +kernel

theorem oneBlock39 : (oneChunk 39).all oneNumbers = true := by decide +kernel

theorem oneBlock40 : (oneChunk 40).all oneNumbers = true := by decide +kernel

theorem oneBlock41 : (oneChunk 41).all oneNumbers = true := by decide +kernel

theorem oneBlock42 : (oneChunk 42).all oneNumbers = true := by decide +kernel

theorem oneBlock43 : (oneChunk 43).all oneNumbers = true := by decide +kernel

theorem oneBlock44 : (oneChunk 44).all oneNumbers = true := by decide +kernel

theorem oneBlock45 : (oneChunk 45).all oneNumbers = true := by decide +kernel

theorem oneBlock46 : (oneChunk 46).all oneNumbers = true := by decide +kernel

theorem oneBlock47 : (oneChunk 47).all oneNumbers = true := by decide +kernel

theorem oneBlock48 : (oneChunk 48).all oneNumbers = true := by decide +kernel

theorem oneBlock49 : (oneChunk 49).all oneNumbers = true := by decide +kernel

theorem oneBlock50 : (oneChunk 50).all oneNumbers = true := by decide +kernel

theorem oneBlock51 : (oneChunk 51).all oneNumbers = true := by decide +kernel

theorem oneBlock52 : (oneChunk 52).all oneNumbers = true := by decide +kernel

theorem oneBlock53 : (oneChunk 53).all oneNumbers = true := by decide +kernel

theorem oneBlock54 : (oneChunk 54).all oneNumbers = true := by decide +kernel

theorem oneBlock55 : (oneChunk 55).all oneNumbers = true := by decide +kernel

theorem oneBlock56 : (oneChunk 56).all oneNumbers = true := by decide +kernel

theorem oneBlock57 : (oneChunk 57).all oneNumbers = true := by decide +kernel

theorem oneBlock58 : (oneChunk 58).all oneNumbers = true := by decide +kernel

theorem oneBlock59 : (oneChunk 59).all oneNumbers = true := by decide +kernel

theorem oneBlock60 : (oneChunk 60).all oneNumbers = true := by decide +kernel

theorem oneBlock61 : (oneChunk 61).all oneNumbers = true := by decide +kernel

theorem oneBlock62 : (oneChunk 62).all oneNumbers = true := by decide +kernel

theorem oneBlock63 : (oneChunk 63).all oneNumbers = true := by decide +kernel

theorem oneBlock64 : (oneChunk 64).all oneNumbers = true := by decide +kernel

theorem oneBlock65 : (oneChunk 65).all oneNumbers = true := by decide +kernel

theorem oneBlock66 : (oneChunk 66).all oneNumbers = true := by decide +kernel

theorem oneBlock67 : (oneChunk 67).all oneNumbers = true := by decide +kernel

theorem oneBlock68 : (oneChunk 68).all oneNumbers = true := by decide +kernel

theorem oneBlock69 : (oneChunk 69).all oneNumbers = true := by decide +kernel

theorem oneBlock70 : (oneChunk 70).all oneNumbers = true := by decide +kernel

theorem oneBlock71 : (oneChunk 71).all oneNumbers = true := by decide +kernel

theorem oneBlock72 : (oneChunk 72).all oneNumbers = true := by decide +kernel

theorem oneBlock73 : (oneChunk 73).all oneNumbers = true := by decide +kernel

theorem oneBlock74 : (oneChunk 74).all oneNumbers = true := by decide +kernel

theorem oneBlock75 : (oneChunk 75).all oneNumbers = true := by decide +kernel

theorem oneBlock76 : (oneChunk 76).all oneNumbers = true := by decide +kernel

theorem oneBlock77 : (oneChunk 77).all oneNumbers = true := by decide +kernel

theorem oneBlock78 : (oneChunk 78).all oneNumbers = true := by decide +kernel

theorem oneChunksChecked (k : Fin 79) : (oneChunk k).all oneNumbers = true := by
  fin_cases k
  · exact oneBlock0
  · exact oneBlock1
  · exact oneBlock2
  · exact oneBlock3
  · exact oneBlock4
  · exact oneBlock5
  · exact oneBlock6
  · exact oneBlock7
  · exact oneBlock8
  · exact oneBlock9
  · exact oneBlock10
  · exact oneBlock11
  · exact oneBlock12
  · exact oneBlock13
  · exact oneBlock14
  · exact oneBlock15
  · exact oneBlock16
  · exact oneBlock17
  · exact oneBlock18
  · exact oneBlock19
  · exact oneBlock20
  · exact oneBlock21
  · exact oneBlock22
  · exact oneBlock23
  · exact oneBlock24
  · exact oneBlock25
  · exact oneBlock26
  · exact oneBlock27
  · exact oneBlock28
  · exact oneBlock29
  · exact oneBlock30
  · exact oneBlock31
  · exact oneBlock32
  · exact oneBlock33
  · exact oneBlock34
  · exact oneBlock35
  · exact oneBlock36
  · exact oneBlock37
  · exact oneBlock38
  · exact oneBlock39
  · exact oneBlock40
  · exact oneBlock41
  · exact oneBlock42
  · exact oneBlock43
  · exact oneBlock44
  · exact oneBlock45
  · exact oneBlock46
  · exact oneBlock47
  · exact oneBlock48
  · exact oneBlock49
  · exact oneBlock50
  · exact oneBlock51
  · exact oneBlock52
  · exact oneBlock53
  · exact oneBlock54
  · exact oneBlock55
  · exact oneBlock56
  · exact oneBlock57
  · exact oneBlock58
  · exact oneBlock59
  · exact oneBlock60
  · exact oneBlock61
  · exact oneBlock62
  · exact oneBlock63
  · exact oneBlock64
  · exact oneBlock65
  · exact oneBlock66
  · exact oneBlock67
  · exact oneBlock68
  · exact oneBlock69
  · exact oneBlock70
  · exact oneBlock71
  · exact oneBlock72
  · exact oneBlock73
  · exact oneBlock74
  · exact oneBlock75
  · exact oneBlock76
  · exact oneBlock77
  · exact oneBlock78

theorem oneNumbersChecked (i : Nat) (hi : i < 469) : oneNumbers i = true := by
  let k : Fin 79 := ⟨i/6,by omega⟩
  have within : i ∈ oneChunk k := by
    apply List.mem_range'_1.mpr
    dsimp [oneChunk,k]
    omega
  exact List.all_eq_true.mp (oneChunksChecked k) i within

theorem packedScopeClosed (i : Nat) (hi : i < 469) : ScopeOneClosed (scopeAtOne i) := by
  intro b c out hB hC bLive cLive hOut outSafe targetCovered
  let s := scopeAtOne i
  have h := List.all_eq_true.mp oneScopeBounds i (List.mem_range.mpr hi)
  have bound : s.negative < ambient := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨coverage,checks⟩ := Bool.and_eq_true_iff.mp (oneNumbersChecked i hi)
  have cShape : GateFrom ((inputs ++ [s.first]) ++ [b]) c := by rw [List.append_assoc]; exact hC
  have outShape : GateFrom ((inputs ++ [s.first]) ++ [b,c]) out := by rw [List.append_assoc]; exact hOut
  exact projectedScopeClosed s (needAtOne i) bound coverage checks hB bLive cShape cLive outShape outSafe targetCovered

end OneOut
theorem oneSafeNumeric : OneSafeNumeric := by
  intro a b c out ha hb hc na nb nc final eq
  exact OneOut.oneOutputFromScopes OneOut.packedScopeClosed ha hb hc na nb nc final eq

theorem twoSafeNumeric : TwoSafeNumeric := by
  intro a b x y ga gb _ _ gx gy ho
  exact Semi.noTwoOutputs ga gb gx gy ho

end PEqualNP.Outside.L_meta_139077_aux.Semantic

theorem PEqualNP.Outside.L_meta_139077 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) :=
  PEqualNP.Outside.L_meta_139077_aux.exactWithNumeric PEqualNP.Outside.L_meta_139077_aux.Semantic.oneSafeNumeric PEqualNP.Outside.L_meta_139077_aux.Semantic.twoSafeNumeric
