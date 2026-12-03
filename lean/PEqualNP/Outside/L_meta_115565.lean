import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115565

namespace Geometry.RawEight

abbrev Word := BitVec 64
abbrev Address := BitVec 4

structure Slot where
  op : BitVec 2
  left : Address
  right : Address

def select {α : Type} (fallback : α) (address : Address) (offset : ℕ) : List α → α
  | [] => fallback
  | head :: tail =>
      bif address == BitVec.ofNat 4 offset then head else select fallback address (offset + 1) tail

def value (wires : List Word) (gate : Slot) : Word :=
  let a := select 0 gate.left 0 wires
  let b := select 0 gate.right 0 wires
  if gate.op = 0 then a &&& b else if gate.op = 1 then a ||| b else ~~~a

def initial : List Word :=
  [0, 0xffffffffffffffff, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc,
    0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def hamilton : Word := 0xe888a000c0000000
def triangle : Word := 0x8800880088008800

def run (slots : List Slot) : List Word :=
  slots.foldl (fun wires slot => wires ++ [value wires slot]) initial

end Geometry.RawEight

namespace Geometry.Frontier

open Geometry.RawEight

inductive Op where
  | inv (source : Word)
  | meet (left right : Word)
  | join (left right : Word)

def Op.parents : Op → Finset Word
  | .inv source => {source}
  | .meet left right | .join left right => {left, right}

def Op.result : Op → Word
  | .inv source => ~~~source
  | .meet left right => left &&& right
  | .join left right => left ||| right

def allOnes : Word := 0xffffffffffffffff

def goals : Finset Word := {hamilton, triangle}

def initialValues : Finset Word := (RawEight.initial.drop 2).toFinset

inductive Trace : ℕ → Finset Word → Prop where
  | done : Trace 0 goals
  | step {remaining : ℕ} {before : Finset Word} (op : Op)
      (available : op.parents ⊆ before) (fresh : op.result ∉ before)
      (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
      (removed : Finset Word) (removes : removed ⊆ op.parents)
      (keepsGoals : Disjoint removed goals)
      (tail : Trace remaining (insert op.result (before \ removed))) :
      Trace (remaining + 1) before

end Geometry.Frontier

namespace Geometry.RawEight

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def address (wire : ℕ) : Address := BitVec.ofNat 4 (wire + 2)

def encode : Gate → Slot
  | ⟨.and, a :: b :: _⟩ => ⟨0, address a, address b⟩
  | ⟨.and, [a]⟩ => ⟨0, address a, address a⟩
  | ⟨.and, []⟩ => ⟨0, 1, 1⟩
  | ⟨.or, a :: b :: _⟩ => ⟨1, address a, address b⟩
  | ⟨.or, [a]⟩ => ⟨1, address a, address a⟩
  | ⟨.or, []⟩ => ⟨1, 0, 0⟩
  | ⟨.not, a :: _⟩ => ⟨2, address a, 0⟩
  | ⟨.not, []⟩ => ⟨2, 0, 0⟩
  | _ => ⟨1, 0, 0⟩

def appendSlot (w : List Word) (s : Slot) : List Word := w ++ [value w s]

def inputRow (row : Fin 64) (wire : Fin 6) : Bool := row.val.testBit wire.val

def bits (row : Fin 64) (words : List Word) : List Bool :=
  words.map fun w => w.getLsbD row.val

theorem select_eq_getD {α : Type} (xs : List α) (fallback : α) (a : Address) (offset : ℕ)
    (offset_le : offset ≤ a.toNat) (fits : offset + xs.length ≤ 16) :
    select fallback a offset xs = xs.getD (a.toNat - offset) fallback := by
  induction xs generalizing offset with
  | nil => simp [select]
  | cons w xs ih =>
    have hoff : offset < 16 := by simp at fits; omega
    have tnat : (BitVec.ofNat 4 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hoff)]
    by_cases eq : a.toNat = offset
    · have same : a = BitVec.ofNat 4 offset := BitVec.eq_of_toNat_eq (eq.trans tnat.symm)
      have chosen : (a == BitVec.ofNat 4 offset) = true := by simp [same]
      simp [select, chosen, eq]
    · have different : a ≠ BitVec.ofNat 4 offset := fun h => eq ((congrArg BitVec.toNat h).trans tnat)
      have diff : a.toNat - offset = (a.toNat - (offset + 1)) + 1 := by omega
      have chosen : (a == BitVec.ofNat 4 offset) = false := by simpa using different
      simp [select, chosen, diff, ih (offset+1) (by omega) (by simp at fits; omega)]

private theorem bit_select (r : Fin 64) (w : List Word) (a : Address) (offset : ℕ) :
    (select 0 a offset w).getLsbD r.val = select false a offset (bits r w) := by
  induction w generalizing offset with
  | nil => simp [select, bits]
  | cons head tail ih =>
    simp only [bits, List.map_cons, select]
    cases (a == BitVec.ofNat 4 offset)
    · exact ih (offset+1)
    · rfl

private theorem read_input_bit (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16)
    (a : ℕ) (ha : a < 14) :
    (select 0 (address a) 0 w).getLsbD r.val = x.getD a false := by
  have hlen : (false :: true :: x).length ≤ 16 := by
    rw [← repr]
    simpa [bits] using fits
  have atNat : (address a).toNat = a + 2 := by
    rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact show a + 2 < 16 by omega
  rw [bit_select, repr, select_eq_getD _ _ _ _ (Nat.zero_le _) (by simpa using hlen), atNat]
  simp

private theorem read_constant (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16) :
    (select 0 0 0 w).getLsbD r.val = false ∧ (select 0 1 0 w).getLsbD r.val = true := by
  have hlen : (false :: true :: x).length ≤ 16 := by
    rw [← repr]
    simpa [bits] using fits
  constructor <;> rw [bit_select, repr,
    select_eq_getD _ _ _ _ (Nat.zero_le _) (by simpa using hlen)] <;> rfl

private theorem gate_value (r : Fin 64) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length ≤ 16)
    (g : Gate) (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) (arity : g.inputs.length ≤ 2)
    (reads : ∀ i ∈ g.inputs, i < 14) :
    (value w (encode g)).getLsbD r.val = g.op.eval (g.inputs.map fun i => x.getD i false) := by
  obtain ⟨op, input⟩ := g
  change op = .and ∨ op = .or ∨ op = .not at ops
  have row_bound : r.val < 64 := r.isLt
  have constants := read_constant r w x repr fits
  have read (a : ℕ) (ha : a ∈ input) := read_input_bit r w x repr fits a (reads a ha)
  rcases ops with rfl | rfl | rfl <;>
    rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp_all [encode, value, GateOp.eval]

private theorem initial_bits :
    ∀ r : Fin 64, bits r initial = false :: true :: List.ofFn (inputRow r) := by
  decide +kernel

private theorem targets_bits :
    ∀ r : Fin 64,
      hamilton.getLsbD r.val =
        ((inputRow r 0 && inputRow r 3 && inputRow r 5 && inputRow r 2) ||
          (inputRow r 0 && inputRow r 4 && inputRow r 5 && inputRow r 1) ||
          (inputRow r 1 && inputRow r 3 && inputRow r 4 && inputRow r 2)) ∧
      triangle.getLsbD r.val = (inputRow r 0 && inputRow r 3 && inputRow r 1) := by
  decide +kernel

def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_correct (r : Fin 64) (gs : List Gate) (w : List Word) (x : List Bool)
    (repr : bits r w = false :: true :: x) (fits : w.length + gs.length ≤ 16)
    (valid : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < 14) :
    bits r ((gs.map encode).foldl appendSlot w) = false :: true :: gs.foldl appendGate x := by
  induction gs generalizing w x with
  | nil => exact repr
  | cons g gs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hg := valid g (by simp)
    apply ih
    · simp only [appendSlot, appendGate, bits, List.map_append, List.map_cons, List.map_nil]
      change bits r w ++ _ = _
      rw [repr, gate_value r w x repr (by simp at fits; omega) g hg.1 hg.2.1 hg.2.2]
      rfl
    · simp [appendSlot] at fits ⊢
      omega
    · intro h hh
      exact valid h (by simp [hh])

private theorem append_slots_extends (slots : List Slot) (w : List Word) :
    ∃ tail : List Word, slots.foldl appendSlot w = w ++ tail ∧ tail.length = slots.length := by
  induction slots generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons s ss ih =>
    obtain ⟨tail, hh, length⟩ := ih (appendSlot w s)
    refine ⟨value w s :: tail, ?_, by simp [length]⟩
    rw [List.foldl_cons, hh]
    simp [appendSlot]

private theorem append_gates_length (gs : List Gate) (w : List Bool) :
    (gs.foldl appendGate w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendGate, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem output_in_range (C : Circuit) (p : ℕ)
    (on : (C.wires (List.ofFn fun _ : Fin 6 => true)).getD p false = true) :
    p < 6 + C.gates.length := by
  have length : (C.wires (List.ofFn fun _ : Fin 6 => true)).length = 6 + C.gates.length := by
    change (C.gates.foldl appendGate _).length = _
    simp [append_gates_length]
  by_contra! bad
  rw [List.getD_eq_default _ _ (by omega)] at on
  contradiction

private theorem valid_gates (C : Circuit) (fanin : FanInTwo C) (size : C.size ≤ 8)
    (backwards : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) :
    ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < 14 := by
  have bound : C.gates.length ≤ 8 := size
  intro g member
  have allowed := fanin g member
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp member
  refine ⟨by simpa using allowed.1, allowed.2, ?_⟩
  intro a am
  have hg : C.gates[k]? = some g := List.getElem?_eq_some_iff.mpr ⟨hk, e⟩
  have reader := backwards k g hg a am
  omega

theorem circuit_code (C : Circuit) (fanin : FanInTwo C) (size : C.size ≤ 8)
    (backwards : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k)
    (i j : ℕ)
    (computesH : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false =
      ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) ||
        (x 1 && x 3 && x 4 && x 2)))
    (computesT : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (x 0 && x 3 && x 1)) :
    ∃ code : List Slot, code.length = 8 ∧ ∃ hi ti : Address,
      select 0 hi 0 (run code) = hamilton ∧ select 0 ti 0 (run code) = triangle := by
  have bound : C.gates.length ≤ 8 := size
  have i_ok := output_in_range C i (computesH fun _ => true)
  have j_ok := output_in_range C j (computesT fun _ => true)
  let padding := List.replicate (8 - C.gates.length) (⟨1, 0, 0⟩ : Slot)
  let code := C.gates.map encode ++ padding
  have eight : code.length = 8 := by simp [code, padding]; omega
  let words := (C.gates.map encode).foldl appendSlot initial
  obtain ⟨tail, pad_eq, pad_length⟩ := append_slots_extends padding words
  obtain ⟨old, old_eq, old_length⟩ := append_slots_extends (C.gates.map encode) initial
  have word_len : words.length = 8 + C.gates.length := by
    change ((C.gates.map encode).foldl appendSlot initial).length = _
    rw [old_eq, List.length_append, old_length]
    simp [initial]
  have code_eq : run code = words ++ tail := by
    change code.foldl appendSlot initial = _
    simp only [code, List.foldl_append]
    exact pad_eq
  have total : (run code).length = 16 := by
    rw [code_eq]
    simp [word_len, pad_length, padding]
    omega
  have preserves (r : Fin 64) (p : ℕ) (hp : p < 6 + C.gates.length) :
      (select 0 (address p) 0 (run code)).getLsbD r.val =
        (C.wires (List.ofFn (inputRow r))).getD p false := by
    have q : (address p).toNat = p + 2 := by
      rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact show p + 2 < 16 by omega
    rw [select_eq_getD _ _ _ _ (Nat.zero_le _) (by simp [total]), Nat.sub_zero, q,
      code_eq, List.getD_append _ _ _ _ (by omega)]
    have same := read_input_bit r words _ (fold_correct r C.gates initial _ (initial_bits r)
      (by simp [initial]; omega) (valid_gates C fanin size backwards)) (by omega) p (by omega)
    rw [select_eq_getD _ _ _ _ (Nat.zero_le _) (by simp [word_len]; omega), Nat.sub_zero, q] at same
    exact same
  refine ⟨code, eight, address i, address j, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact (preserves ⟨k, hk⟩ i i_ok).trans ((computesH _).trans (targets_bits ⟨k,hk⟩).1.symm)
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact (preserves ⟨k, hk⟩ j j_ok).trans ((computesT _).trans (targets_bits ⟨k,hk⟩).2.symm)

end Geometry.RawEight

namespace Geometry.Frontier

open Geometry.RawEight

private def withConstants (w : Finset Word) : Finset Word := insert (0#64) (insert allOnes w)

private theorem allOnes_eq : allOnes = BitVec.allOnes 64 := rfl

private theorem select_covered (a : Address) (offset : ℕ) (w : List Word)
    (s : Finset Word) (covers : w.toFinset ⊆ withConstants s) :
    select 0 a offset w ∈ withConstants s := by
  induction w generalizing offset with
  | nil => simp [select, withConstants]
  | cons x xs ih =>
    rw [select]
    cases (a == BitVec.ofNat 4 offset)
    · exact ih (offset + 1) (fun _ h => covers (by simpa using Or.inr h))
    · exact covers (by simp)

private theorem raw_operation (w : List Word) (slot : Slot) (s : Finset Word)
    (covers : w.toFinset ⊆ withConstants s) :
    ∃ op : Op, op.parents ⊆ withConstants s ∧ op.result = value w slot := by
  have hleft := select_covered slot.left 0 w s covers
  have hright := select_covered slot.right 0 w s covers
  by_cases andOp : slot.op = 0
  · exact ⟨.meet (select 0 slot.left 0 w) (select 0 slot.right 0 w),
      by simpa only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hleft hright,
      by simp only [Op.result, value, ite_eq_left andOp]⟩
  by_cases orOp : slot.op = 1
  · exact ⟨.join (select 0 slot.left 0 w) (select 0 slot.right 0 w),
      by simpa only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hleft hright,
      by simp only [Op.result, value, ite_eq_right andOp, ite_eq_left orOp]⟩
  · exact ⟨.inv (select 0 slot.left 0 w), by simpa only [Op.parents, Finset.singleton_subset_iff] using hleft,
      by simp only [Op.result, value, ite_eq_right andOp, ite_eq_right orOp]⟩

private theorem normalized_parents (s : Finset Word) (op : Op)
    (available : op.parents ⊆ withConstants s) (newValue : op.result ∉ withConstants s) : op.parents ⊆ s := by
  cases op with
  | inv a =>
    simp only [Op.parents, Finset.singleton_subset_iff, withConstants, Finset.mem_insert] at available ⊢
    rcases available with rfl | rfl | ha
    · exact False.elim (newValue (by simp only [Op.result, BitVec.not_zero, withConstants,
        allOnes_eq, Finset.mem_insert, true_or, or_true]))
    · exact False.elim (newValue (by simp only [Op.result, allOnes_eq, BitVec.not_allOnes,
        withConstants, Finset.mem_insert, true_or]))
    · exact ha
  | meet a b =>
    simp only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      withConstants, Finset.mem_insert] at available ⊢
    rcases available with ⟨rfl | rfl | ha, rfl | rfl | hb⟩ <;>
      simp only [Op.result, withConstants, allOnes_eq, Finset.mem_insert, BitVec.zero_and,
        BitVec.and_zero, BitVec.allOnes_and, BitVec.and_allOnes] at newValue <;> tauto
  | join a b =>
    simp only [Op.parents, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      withConstants, Finset.mem_insert] at available ⊢
    rcases available with ⟨rfl | rfl | ha, rfl | rfl | hb⟩ <;>
      simp only [Op.result, withConstants, allOnes_eq, Finset.mem_insert, BitVec.zero_or,
        BitVec.or_zero, BitVec.allOnes_or, BitVec.or_allOnes] at newValue <;> tauto

private inductive Build : ℕ → Finset Word → Finset Word → Prop where
  | done (s : Finset Word) : Build 0 s s
  | step {n : ℕ} {s final : Finset Word} (op : Op)
      (available : op.parents ⊆ s) (fresh : op.result ∉ s)
      (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
      (tail : Build n (insert op.result s) final) : Build (n + 1) s final

private theorem normalized_build (slots : List Slot) (w : List Word) (s : Finset Word)
    (covers : w.toFinset ⊆ withConstants s) :
    ∃ n final, n ≤ slots.length ∧ Build n s final ∧
      (slots.foldl appendSlot w).toFinset ⊆ withConstants final := by
  induction slots generalizing w s with
  | nil => exact ⟨0, s, by simp, .done s, covers⟩
  | cons slot tail ih =>
    let v := value w slot
    by_cases found : v ∈ withConstants s
    · have next : (appendSlot w slot).toFinset ⊆ withConstants s := by
        intro a h
        simp only [appendSlot, List.mem_toFinset, List.mem_append, List.mem_singleton] at h
        rcases h with old | rfl
        · exact covers (List.mem_toFinset.mpr old)
        · exact found
      obtain ⟨n, f, small, build, covered⟩ := ih _ _ next
      exact ⟨n, f, by simp; omega, build, covered⟩
    · obtain ⟨op, available, eval⟩ := raw_operation w slot s covers
      have novel : op.result ∉ withConstants s := by rwa [eval]
      have parents := normalized_parents s op available novel
      have next : (appendSlot w slot).toFinset ⊆ withConstants (insert op.result s) := by
        intro a h
        simp only [appendSlot, List.mem_toFinset, List.mem_append, List.mem_singleton] at h
        rcases h with old | rfl
        · have old' := covers (List.mem_toFinset.mpr old)
          simp only [withConstants, Finset.mem_insert] at old' ⊢
          tauto
        · rw [← eval]
          simp only [withConstants, Finset.mem_insert, true_or, or_true]
      obtain ⟨n, f, small, build, covered⟩ := ih _ _ next
      simp only [withConstants, Finset.mem_insert, not_or] at novel
      exact ⟨n + 1, f, by simp; omega, .step op parents novel.2.2 novel.1 novel.2.1 build, covered⟩

private theorem live_trace {n : ℕ} {s final : Finset Word} (build : Build n s final)
    (want : goals ⊆ final) :
    ∃ k before, k ≤ n ∧ before ⊆ s ∧ goals ∩ s ⊆ before ∧ Trace k before := by
  induction build with
  | done s =>
    exact ⟨0, goals, le_rfl, want, Finset.inter_subset_left, .done⟩
  | @step n s final op available fresh notZero notOnes tail ih =>
    obtain ⟨k, after, hk, restricted, preserves, rest⟩ := ih want
    by_cases used : op.result ∈ after
    · let before := after.erase op.result ∪ op.parents
      let removed := op.parents \ after
      have beforeSub : before ⊆ s := by
        intro x h
        simp only [before, Finset.mem_union, Finset.mem_erase] at h
        rcases h with ⟨ne, live⟩ | parent
        · have q := restricted live
          simpa [ne] using q
        · exact available parent
      have preserveBefore : goals ∩ s ⊆ before := by
        intro x h
        obtain ⟨goal, availableNow⟩ := Finset.mem_inter.mp h
        have ne : x ≠ op.result := fun e => fresh (e ▸ availableNow)
        have later := preserves (Finset.mem_inter.mpr ⟨goal, Finset.mem_insert_of_mem availableNow⟩)
        simp [before, ne, later]
      have kept : Disjoint removed goals := by
        apply Finset.disjoint_left.mpr
        intro x hr hgoal
        obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hr
        exact hn (preserves (Finset.mem_inter.mpr ⟨hgoal, Finset.mem_insert_of_mem (available hp)⟩))
      have stepState : insert op.result (before \ removed) = after := by
        ext x
        simp only [before, removed, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        by_cases hit : x = op.result
        · subst x; simp [used]
        · simp only [hit, false_or]; tauto
      refine ⟨k + 1, before, by omega, beforeSub, preserveBefore, ?_⟩
      refine .step op Finset.subset_union_right (fun hit => fresh (beforeSub hit)) notZero notOnes
        removed Finset.sdiff_subset kept ?_
      rwa [stepState]
    · refine ⟨k, after, by omega, ?_, ?_, rest⟩
      · intro x live
        have ne : x ≠ op.result := fun e => used (e ▸ live)
        simpa [ne] using restricted live
      · intro x h
        obtain ⟨goal, old⟩ := Finset.mem_inter.mp h
        exact preserves (Finset.mem_inter.mpr ⟨goal, Finset.mem_insert_of_mem old⟩)

private theorem initial_covered : RawEight.initial.toFinset ⊆ withConstants initialValues := by
  decide +kernel

private theorem goals_nonconstant (g : Word) (hg : g ∈ goals) : g ≠ 0 ∧ g ≠ allOnes := by
  simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> decide +kernel

theorem trace_of_raw (code : List Slot) (a b : Address)
    (h : select 0 a 0 (run code) = hamilton) (t : select 0 b 0 (run code) = triangle) :
    ∃ k before, k ≤ code.length ∧ before ⊆ initialValues ∧ Trace k before := by
  obtain ⟨n, final, hn, build, cover⟩ := normalized_build code RawEight.initial initialValues initial_covered
  change (run code).toFinset ⊆ withConstants final at cover
  have ham := select_covered a 0 (run code) final cover
  have tri := select_covered b 0 (run code) final cover
  rw [h] at ham
  rw [t] at tri
  have all : goals ⊆ final := by
    intro g hg
    have no := goals_nonconstant g hg
    have avail : g ∈ withConstants final := by
      simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> assumption
    simp only [withConstants, Finset.mem_insert] at avail
    exact (avail.resolve_left no.1).resolve_left no.2
  obtain ⟨k, before, hk, sub, _, trace⟩ := live_trace build all
  exact ⟨k, before, hk.trans hn, sub, trace⟩

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

theorem parents_card (op : Op) : op.parents.card ≤ 2 := by
  cases op
  · simp [Op.parents]
  · exact Finset.card_le_two
  · exact Finset.card_le_two

theorem trace_capacity {k : ℕ} {before : Finset Word} (h : Trace k before) :
    before.card ≤ k + 2 := by
  induction h with
  | done => exact Finset.card_le_two
  | @step n s op available fresh _ _ removed removes _ _ ih =>
    have within := removes.trans available
    have maxRemoved := (Finset.card_le_card removes).trans (parents_card op)
    have balance := Finset.card_sdiff_add_card_eq_card within
    have freshAfterRemoval : op.result ∉ s \ removed :=
      fun p => fresh (Finset.mem_sdiff.mp p).1
    rw [Finset.card_insert_of_notMem freshAfterRemoval] at ih
    omega

theorem missing_after_step (before removed : Finset Word) (result : Word)
    (keepsGoals : Disjoint removed goals) :
    goals \ insert result (before \ removed) = (goals \ before).erase result := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  by_cases isGoal : x ∈ goals
  · have notRemoved : x ∉ removed := fun hx => Finset.disjoint_left.mp keepsGoals hx isGoal
    simp only [isGoal, notRemoved, true_and, not_false_eq_true,
      not_or, and_comm]
  · simp [isGoal]

theorem trace_missing_targets {k : ℕ} {before : Finset Word} (h : Trace k before) :
    (goals \ before).card ≤ k := by
  induction h with
  | done => simp
  | @step n s op _ _ _ _ removed _ keep _ ih =>
    rw [missing_after_step s removed op.result keep] at ih
    by_cases made : op.result ∈ goals \ s
    · have step := Finset.card_erase_add_one made
      omega
    · have eq := Finset.erase_eq_of_notMem made
      rw [eq] at ih
      omega

theorem first_is_target_if_saturated {k : ℕ} {before : Finset Word}
    (h : Trace (k + 1) before) (sat : (goals \ before).card = k + 1) :
    ∃ op : Op, op.parents ⊆ before ∧ op.result ∈ goals \ before := by
  cases h with
  | step op available _ _ _ removed _ keep tail =>
    refine ⟨op,available,?_⟩
    have bound := trace_missing_targets tail
    rw [missing_after_step before removed op.result keep] at bound
    by_contra missing
    rw [Finset.erase_eq_of_notMem missing] at bound
    omega

theorem trace_zero {before : Finset Word} (h : Trace 0 before) : before = goals := by
  cases h
  rfl

theorem one_step_is_target {before : Finset Word} (h : Trace 1 before) :
    ∃ op : Op, op.parents ⊆ before ∧ op.result ∈ goals \ before := by
  cases h with
  | step op available fresh _ _ removed _ _ tail =>
    have result : op.result ∈ insert op.result (before \ removed) := Finset.mem_insert_self _ _
    rw [trace_zero tail] at result
    exact ⟨op,available,Finset.mem_sdiff.mpr ⟨result,fresh⟩⟩

theorem saturated_step {n : ℕ} {before removed : Finset Word} {op : Op}
    (available : op.parents ⊆ before) (fresh : op.result ∉ before)
    (removes : removed ⊆ op.parents)
    (tail : Trace n (insert op.result (before \ removed)))
    (capacity : before.card = n + 3) :
    removed = op.parents ∧ (insert op.result (before \ removed)).card = n + 2 := by
  have bound := trace_capacity tail
  have balance := Finset.card_sdiff_add_card_eq_card (removes.trans available)
  have new : op.result ∉ before \ removed := fun h => fresh (Finset.mem_sdiff.mp h).1
  rw [Finset.card_insert_of_notMem new] at bound ⊢
  have fewer := Finset.card_le_card removes
  have maxParents := parents_card op
  refine ⟨Finset.eq_of_subset_of_card_le removes (by omega), by omega⟩

theorem result_agrees (op : Op) {a b : ℕ} (aLt : a < 64) (bLt : b < 64)
    (agrees : ∀ z ∈ op.parents, z.getLsbD a = z.getLsbD b) :
    op.result.getLsbD a = op.result.getLsbD b := by
  cases op with
  | inv src =>
    have eq := agrees src (by simp [Op.parents])
    simp only [Op.result, BitVec.getLsbD_not, aLt, bLt, decide_true, Bool.true_and, eq]
  | meet l r =>
    have le := agrees l (by simp [Op.parents])
    have re := agrees r (by simp [Op.parents])
    simp [Op.result, le, re]
  | join l r =>
    have le := agrees l (by simp [Op.parents])
    have re := agrees r (by simp [Op.parents])
    simp [Op.result, le, re]

theorem saturated_no_shared_separator {k : ℕ} {before : Finset Word} {w : Word}
    {a b c d : ℕ} (trace : Trace k before)
    (capacity : before.card = k + 2)
    (aLt : a < 64) (bLt : b < 64) (cLt : c < 64) (dLt : d < 64)
    (ham : hamilton.getLsbD a ≠ hamilton.getLsbD b)
    (tri : triangle.getLsbD c ≠ triangle.getLsbD d)
    (first : ∀ z ∈ before, z ≠ w → z.getLsbD a = z.getLsbD b)
    (second : ∀ z ∈ before, z ≠ w → z.getLsbD c = z.getLsbD d) :
    False := by
  induction trace generalizing w with
  | done =>
    have eqHam : hamilton = w := by
      by_contra no
      exact ham (first _ (by simp [goals]) no)
    have eqTri : triangle = w := by
      by_contra no
      exact tri (second _ (by simp [goals]) no)
    have different : hamilton ≠ triangle := by decide +kernel
    exact different (eqHam.trans eqTri.symm)
  | @step n s op available fresh _ _ removed removes _ tail ih =>
    have ⟨same, nextCap⟩ := saturated_step available fresh removes tail (by rw [capacity])
    by_cases consumed : w ∈ removed
    · apply ih (w := op.result) nextCap
      · intro z hz diff
        have old := (Finset.mem_insert.mp hz).resolve_left diff
        exact first z (Finset.mem_sdiff.mp old).1 (fun eq => (Finset.mem_sdiff.mp old).2 (eq ▸ consumed))
      · intro z hz diff
        have old := (Finset.mem_insert.mp hz).resolve_left diff
        exact second z (Finset.mem_sdiff.mp old).1 (fun eq => (Finset.mem_sdiff.mp old).2 (eq ▸ consumed))
    · have notParent : w ∉ op.parents := by rwa [← same]
      have outFirst := result_agrees op aLt bLt fun z hz =>
        first z (available hz) (fun eq => notParent (eq ▸ hz))
      have outSecond := result_agrees op cLt dLt fun z hz =>
        second z (available hz) (fun eq => notParent (eq ▸ hz))
      apply ih (w := w) nextCap
      · intro z hz diff
        rcases Finset.mem_insert.mp hz with rfl | old
        · exact outFirst
        · exact first z (Finset.mem_sdiff.mp old).1 diff
      · intro z hz diff
        rcases Finset.mem_insert.mp hz with rfl | old
        · exact outSecond
        · exact second z (Finset.mem_sdiff.mp old).1 diff

theorem targets_agree_of_initial_agree {k : ℕ} {before : Finset Word} (trace : Trace k before)
    {a b : ℕ} (aLt : a < 64) (bLt : b < 64)
    (agrees : ∀ z ∈ before, z.getLsbD a = z.getLsbD b) :
    ∀ t ∈ goals, t.getLsbD a = t.getLsbD b := by
  induction trace with
  | done => exact agrees
  | step op available _ _ _ _ _ _ _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | previous
    · exact result_agrees op aLt bLt (fun p hp => agrees p (available hp))
    · exact agrees z (Finset.mem_sdiff.mp previous).1

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def inputWitnesses : List (Word × ℕ × ℕ) :=
  [(0xaaaaaaaaaaaaaaaa,44,45), (0xcccccccccccccccc,28,30),
    (0xf0f0f0f0f0f0f0f0,26,30), (0xff00ff00ff00ff00,22,30),
    (0xffff0000ffff0000,14,30), (0xffffffff00000000,13,45)]

private theorem covers_check :
    (RawEight.initial.drop 2).all (fun w => inputWitnesses.any (fun v => decide (v.1 = w))) = true := by
  decide +kernel

private theorem sound_check :
    inputWitnesses.all (fun v =>
      decide (v.2.1 < 64 ∧ v.2.2 < 64 ∧
        hamilton.getLsbD v.2.1 ≠ hamilton.getLsbD v.2.2) &&
      (RawEight.initial.drop 2).all (fun w => decide
        (w ≠ v.1 → w.getLsbD v.2.1 = w.getLsbD v.2.2))) = true := by
  decide +kernel

private theorem inputWitnesses_cover (w : Word) (hw : w ∈ initialValues) :
    ∃ witness ∈ inputWitnesses, witness.1 = w := by
  have test := List.all_eq_true.mp covers_check w (List.mem_toFinset.mp hw)
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp test
  exact ⟨v,hv,of_decide_eq_true eq⟩

private theorem inputWitnesses_sound (witness : Word × ℕ × ℕ)
    (present : witness ∈ inputWitnesses) :
    witness.2.1 < 64 ∧ witness.2.2 < 64 ∧
      hamilton.getLsbD witness.2.1 ≠ hamilton.getLsbD witness.2.2 ∧
      ∀ w ∈ initialValues, w ≠ witness.1 →
        w.getLsbD witness.2.1 = w.getLsbD witness.2.2 := by
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sound_check witness present)
  obtain ⟨first,second,diff⟩ := of_decide_eq_true bounds
  refine ⟨first,second,diff,?_⟩
  intro other ho
  exact of_decide_eq_true (List.all_eq_true.mp test other (List.mem_toFinset.mp ho))

theorem trace_requires_all_inputs {k : ℕ} {live : Finset Word}
    (subset : live ⊆ initialValues) (trace : Trace k live) :
    live = initialValues := by
  apply Finset.Subset.antisymm subset
  intro w hw
  by_contra omitted
  obtain ⟨witness,listed,pointsTo⟩ := inputWitnesses_cover w hw
  obtain ⟨firstLt,secondLt,different,agrees⟩ := inputWitnesses_sound witness listed
  apply different
  apply targets_agree_of_initial_agree trace firstLt secondLt _ hamilton (by simp [goals])
  intro v hv
  exact agrees v (subset hv) (fun eq => omitted (eq.trans pointsTo ▸ hv))

end Geometry.Frontier

namespace Geometry.Frontier

inductive CatalogueTree where
  | empty
  | node (key : Nat) (left right : CatalogueTree)
  | branch (pivot : Nat) (left right : CatalogueTree)

namespace CatalogueTree

def entries : CatalogueTree → List Nat
  | .empty => []
  | .node key left right => key :: (left.entries ++ right.entries)
  | .branch _ left right => left.entries ++ right.entries

def contains (tree : CatalogueTree) (wanted : Nat) : Bool :=
  match tree with
  | .empty => false
  | .node key left right =>
    if wanted < key then left.contains wanted
    else if key < wanted then right.contains wanted
    else true
  | .branch pivot left right =>
    if wanted < pivot then left.contains wanted else right.contains wanted

theorem contains_sound {tree : CatalogueTree} {key : Nat} (h : tree.contains key = true) :
    key ∈ tree.entries := by
  induction tree with
  | empty => simp [contains] at h
  | node entry left right leftSound rightSound =>
    unfold contains at h
    split at h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (leftSound h))
    · rename_i notLess
      split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (rightSound h))
      · rename_i notGreater
        have same : key = entry := Nat.le_antisymm
          (Nat.le_of_not_gt notGreater) (Nat.le_of_not_gt notLess)
        subst key
        exact List.mem_cons_self
  | branch pivot left right leftSound rightSound =>
    unfold contains at h
    split at h
    · exact List.mem_append_left _ (leftSound h)
    · exact List.mem_append_right _ (rightSound h)

def all (tree : CatalogueTree) (p : Nat → Bool) : Bool :=
  match tree with
  | .empty => true
  | .node key left right => p key && left.all p && right.all p
  | .branch _ left right => left.all p && right.all p

theorem all_entries (tree : CatalogueTree) (p : Nat → Bool) : tree.all p = tree.entries.all p := by
  induction tree with
  | empty => rfl
  | node key left right leftAll rightAll =>
    simp [all, entries, leftAll, rightAll, List.all_append, Bool.and_assoc]
  | branch pivot left right leftAll rightAll =>
    simp [all, entries, leftAll, rightAll, List.all_append]

theorem all_eq_true {tree : CatalogueTree} {p : Nat → Bool} :
    tree.all p = true ↔ ∀ key ∈ tree.entries, p key = true := by
  rw [all_entries, List.all_eq_true]

end CatalogueTree

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

def directions : List (ℕ × Word) :=
  [(1, 0xaaaaaaaaaaaaaaaa), (2, 0xcccccccccccccccc), (4, 0xf0f0f0f0f0f0f0f0),
    (8, 0xff00ff00ff00ff00), (16, 0xffff0000ffff0000), (32, 0xffffffff00000000)]

def difference (stride : ℕ) (w : Word) : Word := w ^^^ (w >>> stride)

def combinedDifference (stride : ℕ) : List Word → Word
  | [] => 0
  | w :: ws => difference stride w ||| combinedDifference stride ws

def need (target : Word) (direction : ℕ × Word) : Word :=
  difference direction.1 target &&& ~~~direction.2

def hasCoverage (ws : List Word) : Bool :=
  directions.all fun direction =>
    let required := need hamilton direction ||| need triangle direction
    combinedDifference direction.1 ws &&& required == required

def aloneFor (ws : List Word) (w target : Word) : Bool :=
  directions.any fun direction =>
    (need target direction &&& ~~~combinedDifference direction.1 (ws.filter (· != w))) != 0

def prune (remaining : ℕ) (ws : List Word) : Bool :=
  (decide (remaining + 2 < ws.length)) ||
  (decide (remaining < (goals \ ws.toFinset).card)) || !hasCoverage ws ||
  (ws.length == remaining + 2 && ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle)

private theorem get_difference (stride : ℕ) (w : Word) (i : ℕ) :
    (difference stride w).getLsbD i = true ↔ w.getLsbD i ≠ w.getLsbD (stride + i) := by
  rw [difference, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  cases w.getLsbD i <;> cases w.getLsbD (stride + i) <;> decide

private theorem get_combined (stride : ℕ) (ws : List Word) (i : ℕ) :
    (combinedDifference stride ws).getLsbD i = true ↔
      ∃ w ∈ ws, w.getLsbD i ≠ w.getLsbD (stride + i) := by
  induction ws with
  | nil => simp [combinedDifference]
  | cons w ws ih =>
    rw [combinedDifference, BitVec.getLsbD_or, Bool.or_eq_true, get_difference, ih]
    simp [List.mem_cons, or_and_right, exists_or]

private theorem directions_check :
    directions.all (fun d => (List.finRange 64).all fun i =>
      d.2.getLsbD i.val || decide (d.1 + i.val < 64)) = true := by decide +kernel

private theorem valid_delta {d : ℕ × Word} (hd : d ∈ directions) {i : ℕ} (hi : i < 64)
    (low : d.2.getLsbD i = false) : d.1 + i < 64 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp directions_check d hd)
    ⟨i, hi⟩ (by simp)
  simpa [low] using h

private theorem need_bits {target : Word} {d : ℕ × Word} (hd : d ∈ directions)
    {i : ℕ} (hi : i < 64) (needed : (need target d).getLsbD i = true) :
    d.1 + i < 64 ∧ target.getLsbD i ≠ target.getLsbD (d.1 + i) := by
  rw [need, BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true] at needed
  have low : d.2.getLsbD i = false := by simpa [hi] using needed.2
  exact ⟨valid_delta hd hi low, (get_difference d.1 target i).mp needed.1⟩

theorem coverage_of_trace {remaining : ℕ} {ws : List Word}
    (trace : Trace remaining ws.toFinset) : hasCoverage ws = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases req : (need hamilton d ||| need triangle d).getLsbD i
  · simp
  · simp only [Bool.and_true]
    by_contra impossible
    have agrees z (hz : z ∈ ws.toFinset) : z.getLsbD i = z.getLsbD (d.1 + i) := by
      by_contra separated
      exact impossible ((get_combined d.1 ws i).mpr ⟨z, by simpa using hz, separated⟩)
    rw [BitVec.getLsbD_or, Bool.or_eq_true] at req
    rcases req with h | t
    · have ⟨hj, differs⟩ := need_bits hd hi h
      exact differs (targets_agree_of_initial_agree trace hi hj agrees hamilton (by simp [goals]))
    · have ⟨hj, differs⟩ := need_bits hd hi t
      exact differs (targets_agree_of_initial_agree trace hi hj agrees triangle (by simp [goals]))

private theorem bit_of_nonzero (x : Word) (nz : x ≠ 0) : ∃ i < 64, x.getLsbD i = true := by
  by_contra noBit
  apply nz
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases eq : x.getLsbD i
  · simp
  · exact (noBit ⟨i, hi, eq⟩).elim

theorem aloneFor_sound {ws : List Word} {w target : Word} (alone : aloneFor ws w target = true) :
    ∃ a b : ℕ, a < 64 ∧ b < 64 ∧ target.getLsbD a ≠ target.getLsbD b ∧
      ∀ z ∈ ws.toFinset, z ≠ w → z.getLsbD a = z.getLsbD b := by
  obtain ⟨d, hd, used⟩ := List.any_eq_true.mp alone
  have nz : need target d &&& ~~~combinedDifference d.1 (ws.filter (· != w)) ≠ 0 := by
    simpa using used
  obtain ⟨i, hi, bit⟩ := bit_of_nonzero _ nz
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true] at bit
  have ⟨hj, differs⟩ := need_bits hd hi bit.1
  have zero : (combinedDifference d.1 (ws.filter (· != w))).getLsbD i = false := by
    simpa [hi] using bit.2
  refine ⟨i, d.1 + i, hi, hj, differs, ?_⟩
  intro z hz distinct
  by_contra separates
  have mem : z ∈ ws.filter (· != w) := by simp [distinct, show z ∈ ws by simpa using hz]
  have one := (get_combined d.1 (ws.filter (· != w)) i).mpr ⟨z, mem, separates⟩
  simp [zero] at one

theorem prune_sound {remaining : ℕ} {ws : List Word} (nodup : ws.Nodup)
    (trace : Trace remaining ws.toFinset) : prune remaining ws = false := by
  have size : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nodup
  have cap := trace_capacity trace
  have missing := trace_missing_targets trace
  suffices noShare : ws.length = remaining + 2 →
      (ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle) = false by
    unfold prune
    rw [show decide (remaining + 2 < ws.length) = false by simp; omega,
      show decide (remaining < (goals \ ws.toFinset).card) = false by simp; omega,
      coverage_of_trace trace]
    simp only [Bool.false_or, Bool.not_true]
    by_cases filled : ws.length = remaining + 2
    · rw [beq_iff_eq.mpr filled, noShare filled, Bool.true_and]
    · have eq : (ws.length == remaining + 2) = false := by simpa using filled
      rw [eq, Bool.false_and]
  intro filled
  apply List.any_eq_false.mpr
  intro w _ both
  rw [Bool.and_eq_true] at both
  obtain ⟨a, b, ha, hb, ham, onlyFirst⟩ := aloneFor_sound both.1
  obtain ⟨c, d, hc, hd, tri, onlySecond⟩ := aloneFor_sound both.2
  exact saturated_no_shared_separator (w := w) trace (size.trans filled) ha hb hc hd ham tri
    onlyFirst onlySecond

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

def remainingNeed (stride : ℕ) : Word → List Word → Word
  | mask, [] => mask
  | mask, w :: ws =>
    if mask = 0#64 then 0#64 else remainingNeed stride (mask &&& ~~~difference stride w) ws

theorem remainingNeed_eq (stride : ℕ) (ws : List Word) (mask : Word) :
    remainingNeed stride mask ws = mask &&& ~~~combinedDifference stride ws := by
  induction ws generalizing mask with
  | nil =>
    change mask = mask &&& ~~~(0#64)
    simp only [BitVec.not_zero, BitVec.and_allOnes]
  | cons w ws ih =>
    by_cases zero : mask = 0#64
    · rw [zero]
      simp only [remainingNeed, ite_true, BitVec.zero_and]
    · rw [remainingNeed, ite_eq_right zero, ih, combinedDifference, BitVec.not_or, BitVec.and_assoc]

private theorem boolean_mask (a b : Bool) : (a && !b) = false ↔ (b && a) = a := by
  cases a <;> cases b <;> decide

theorem word_mask (a b : Word) : a &&& ~~~b = 0#64 ↔ b &&& a = a := by
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have bit := congrArg (fun w : Word => w.getLsbD i) h
    rw [BitVec.getLsbD_and]
    apply (boolean_mask (a.getLsbD i) (b.getLsbD i)).mp
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and] using bit
  · have bit := congrArg (fun w : Word => w.getLsbD i) h
    have hz := (boolean_mask (a.getLsbD i) (b.getLsbD i)).mpr (by simpa only [BitVec.getLsbD_and] using bit)
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and] using hz

def fastCoverage (ws : List Word) : Bool :=
  directions.all fun direction =>
    let required := need hamilton direction ||| need triangle direction
    remainingNeed direction.1 required ws == 0#64

theorem fastCoverage_eq (ws : List Word) : fastCoverage ws = hasCoverage ws := by
  unfold fastCoverage hasCoverage
  congr 1
  funext direction
  dsimp only
  rw [remainingNeed_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, word_mask]

def missingCount (ws : List Word) : ℕ :=
  (if ws.contains hamilton then 0 else 1) + (if ws.contains triangle then 0 else 1)

private theorem missingCount_eq (ws : List Word) : missingCount ws = (goals \ ws.toFinset).card := by
  have distinct : hamilton ≠ triangle := by decide +kernel
  by_cases hh : hamilton ∈ ws <;> by_cases ht : triangle ∈ ws <;>
    simp [missingCount, goals, hh, ht, distinct, Finset.sdiff_eq_filter,
      Finset.filter_insert, Finset.filter_singleton]

def fastPrune (remaining : ℕ) (ws : List Word) : Bool :=
  (decide (remaining + 2 < ws.length)) ||
  (decide (remaining < missingCount ws)) || !fastCoverage ws ||
  (ws.length == remaining + 2 && ws.any fun w => aloneFor ws w hamilton && aloneFor ws w triangle)

theorem fastPrune_eq (remaining : ℕ) (ws : List Word) : fastPrune remaining ws = prune remaining ws := by
  rw [fastPrune, prune, missingCount_eq, fastCoverage_eq]

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def anyGate (hit : Word → Bool) : List Word → Bool
  | [] => false
  | x :: xs => hit (~~~x) ||
      xs.any (fun y => hit (x &&& y) || hit (x ||| y)) ||
      anyGate hit xs

private theorem anyGate_inv (ws : List Word) {hit : Word → Bool}
    {a : Word} (mem : a ∈ ws) (yes : hit (~~~a) = true) :
    anyGate hit ws = true := by
  induction ws with
  | nil => simp at mem
  | cons w ws ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · simp [anyGate, yes]
    · simp [anyGate, ih old]

private theorem anyGate_binary (ws : List Word) {hit : Word → Bool}
    {a b : Word} (ma : a ∈ ws) (mb : b ∈ ws) (ne : a ≠ b)
    (yes : (hit (a &&& b) || hit (a ||| b)) = true) : anyGate hit ws = true := by
  induction ws with
  | nil => simp at ma
  | cons w tail ih =>
    rcases List.mem_cons.mp ma with rfl | am
    · have old := (List.mem_cons.mp mb).resolve_left (Ne.symm ne)
      have found : tail.any (fun y => hit (a &&& y) || hit (a ||| y)) = true :=
        List.any_eq_true.mpr ⟨b,old,yes⟩
      simp [anyGate, found]
    · rcases List.mem_cons.mp mb with rfl | bm
      · have reversed : (hit (b &&& a) || hit (b ||| a)) = true := by
          rwa [BitVec.and_comm, BitVec.or_comm]
        have found : tail.any (fun y => hit (b &&& y) || hit (b ||| y)) = true :=
          List.any_eq_true.mpr ⟨a,am,reversed⟩
        simp [anyGate, found]
      · simp [anyGate, ih am bm]

private theorem anyGate_complete (ws : List Word) (hit : Word → Bool) (op : Op)
    (parents : op.parents ⊆ ws.toFinset) (fresh : op.result ∉ ws.toFinset)
    (yes : hit op.result = true) : anyGate hit ws = true := by
  cases op with
  | inv a =>
    exact anyGate_inv ws (List.mem_toFinset.mp (parents (by simp [Op.parents]))) yes
  | meet a b =>
    have am := parents (by simp [Op.parents] : a ∈ (Op.meet a b).parents)
    have bm := parents (by simp [Op.parents] : b ∈ (Op.meet a b).parents)
    have ne : a ≠ b := by
      intro same
      subst b
      exact fresh (by simpa [Op.result] using am)
    exact anyGate_binary ws (List.mem_toFinset.mp am) (List.mem_toFinset.mp bm) ne
      (by simp [show hit (a &&& b) = true from yes])
  | join a b =>
    have am := parents (by simp [Op.parents] : a ∈ (Op.join a b).parents)
    have bm := parents (by simp [Op.parents] : b ∈ (Op.join a b).parents)
    have ne : a ≠ b := by
      intro same
      subst b
      exact fresh (by simpa [Op.result] using am)
    exact anyGate_binary ws (List.mem_toFinset.mp am) (List.mem_toFinset.mp bm) ne
      (by simp [show hit (a ||| b) = true from yes])

private def finishOne (ws : List Word) (target : Word) : Bool :=
  ws.contains target || anyGate (· == target) ws

private def finishUsing (ws : List Word) (target mid : Word) : Bool :=
  (~~~mid == target) || ws.any (fun a => ((mid &&& a) == target) || ((mid ||| a) == target))

private def finishTwo (ws : List Word) (target : Word) : Bool :=
  finishOne ws target || anyGate (finishUsing ws target) ws

def fastTerminal (k : ℕ) (ws : List Word) : Bool :=
  let h := ws.contains hamilton
  let t := ws.contains triangle
  if h && t then true else
    match k with
    | 0 => false
    | 1 => if h then finishOne ws triangle else if t then finishOne ws hamilton else false
    | 2 =>
      if h then finishTwo ws triangle else if t then finishTwo ws hamilton else
      anyGate (fun mid => ((mid == hamilton) && finishOne (mid :: ws) triangle) ||
        ((mid == triangle) && finishOne (mid :: ws) hamilton)) ws
    | _ => true

private theorem finishOne_complete (ws : List Word) (target : Word) (op : Op)
    (parents : op.parents ⊆ ws.toFinset) (out : op.result = target) :
    finishOne ws target = true := by
  by_cases mem : target ∈ ws.toFinset
  · simp [finishOne, List.mem_toFinset.mp mem]
  · have found := anyGate_complete ws (· == target) op parents (by rwa [out]) (by simp [out])
    simp [finishOne, found]

private theorem finishUsing_complete (ws : List Word) (mid target : Word) (op : Op)
    (parents : op.parents ⊆ (mid :: ws).toFinset)
    (newUsed : mid ∈ op.parents) (out : op.result = target) (notAlready : mid ≠ target) :
    finishUsing ws target mid = true := by
  cases op with
  | inv a =>
    have eq : a = mid := (Finset.mem_singleton.mp newUsed).symm
    subst a
    simp [finishUsing, show ~~~mid = target from out]
  | meet a b =>
    have full : mid = a ∨ mid = b := by simpa [Op.parents] using newUsed
    have ab : a ≠ b := by
      intro eq
      subst b
      have same := full.elim id id
      subst a
      exact notAlready (by simpa [Op.result] using out)
    rcases full with eq | eq
    · subst mid
      have mb := parents (by simp [Op.parents] : b ∈ (Op.meet a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp mb)).resolve_left (Ne.symm ab)
      have found : ws.any (fun w => ((a &&& w) == target) || ((a ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨b,old,by simp [show a &&& b = target from out]⟩
      simp [finishUsing, found]
    · subst mid
      have ma := parents (by simp [Op.parents] : a ∈ (Op.meet a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp ma)).resolve_left ab
      have eq : b &&& a = target := by rw [BitVec.and_comm]; exact out
      have found : ws.any (fun w => ((b &&& w) == target) || ((b ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨a,old,by simp [eq]⟩
      simp [finishUsing, found]
  | join a b =>
    have full : mid = a ∨ mid = b := by simpa [Op.parents] using newUsed
    have ab : a ≠ b := by
      intro eq
      subst b
      have same := full.elim id id
      subst a
      exact notAlready (by simpa [Op.result] using out)
    rcases full with eq | eq
    · subst mid
      have mb := parents (by simp [Op.parents] : b ∈ (Op.join a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp mb)).resolve_left (Ne.symm ab)
      have found : ws.any (fun w => ((a &&& w) == target) || ((a ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨b,old,by simp [show a ||| b = target from out]⟩
      simp [finishUsing, found]
    · subst mid
      have ma := parents (by simp [Op.parents] : a ∈ (Op.join a b).parents)
      have old := (List.mem_cons.mp (List.mem_toFinset.mp ma)).resolve_left ab
      have eq : b ||| a = target := by rw [BitVec.or_comm]; exact out
      have found : ws.any (fun w => ((b &&& w) == target) || ((b ||| w) == target)) = true :=
        List.any_eq_true.mpr ⟨a,old,by simp [eq]⟩
      simp [finishUsing, found]

private theorem step_info {k : ℕ} {s : Finset Word} (trace : Trace (k+1) s) :
    ∃ (op : Op) (removed : Finset Word), op.parents ⊆ s ∧ op.result ∉ s ∧ Disjoint removed goals ∧
      Trace k (insert op.result (s \ removed)) := by
  cases trace with
  | step op available fresh _ _ removed _ keeps tail =>
    exact ⟨op,removed,available,fresh,keeps,tail⟩

private theorem keeps_target {s removed : Finset Word} {out target : Word}
    (keeps : Disjoint removed goals) (alive : target ∈ s) (goal : target ∈ goals) :
    target ∈ insert out (s \ removed) :=
  Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨alive,
    fun bad => Finset.disjoint_left.mp keeps bad goal⟩)

private theorem relax_parents {s removed : Finset Word} {op : Op} {mid : Word}
    (parents : op.parents ⊆ insert mid (s \ removed)) :
    op.parents ⊆ insert mid s := by
  intro a ha
  rcases Finset.mem_insert.mp (parents ha) with rfl | live
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp live).1

private theorem one_with_other {s : Finset Word} {target other : Word}
    (trace : Trace 1 s) (pair : goals = {target,other}) (known : other ∈ s) :
    ∃ op : Op, op.parents ⊆ s ∧ op.result = target := by
  obtain ⟨op,parents,missing⟩ := one_step_is_target trace
  have ne : op.result ≠ other := fun e => (Finset.mem_sdiff.mp missing).2 (e ▸ known)
  have g := (Finset.mem_sdiff.mp missing).1
  rw [pair] at g
  exact ⟨op,parents,(Finset.mem_insert.mp g).resolve_right
    (fun info => ne (Finset.mem_singleton.mp info))⟩

private theorem finishTwo_complete (ws : List Word) {target other : Word}
    (trace : Trace 2 ws.toFinset) (pair : goals = {target,other})
    (known : other ∈ ws.toFinset) : finishTwo ws target = true := by
  obtain ⟨first,removed,args,fresh,keeps,tail⟩ := step_info trace
  by_cases done : first.result = target
  · simp [finishTwo,finishOne_complete ws target first args done]
  have alive := keeps_target (out := first.result) keeps known (by simp [pair])
  obtain ⟨second,parents,out⟩ := one_with_other tail pair alive
  have args2 := relax_parents parents
  by_cases introduced : first.result ∈ second.parents
  · have valid : finishUsing ws target first.result = true :=
      finishUsing_complete ws first.result target second (by simpa using args2)
        introduced out done
    have has := anyGate_complete ws (finishUsing ws target) first args fresh valid
    simp [finishTwo,has]
  · have old : second.parents ⊆ ws.toFinset :=
      fun v hv => (Finset.mem_insert.mp (args2 hv)).resolve_left (fun eq => introduced (eq ▸ hv))
    simp [finishTwo,finishOne_complete ws target second old out]

private theorem goal_pair_card : goals.card = 2 := by decide +kernel

private theorem both_missing (ws : List Word)
    (trace : Trace 2 ws.toFinset) (hamMissing : hamilton ∉ ws.toFinset)
    (triMissing : triangle ∉ ws.toFinset) :
    anyGate (fun mid => ((mid == hamilton) && finishOne (mid :: ws) triangle) ||
      ((mid == triangle) && finishOne (mid :: ws) hamilton)) ws = true := by
  obtain ⟨first,removed,args,fresh,keeps,tail⟩ := step_info trace
  have absent : goals \ ws.toFinset = goals := by
    apply Finset.Subset.antisymm Finset.sdiff_subset
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨hg, ?_⟩
    simp only [goals,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hamMissing
    · exact triMissing
  have next := trace_missing_targets tail
  rw [missing_after_step _ _ _ keeps,absent] at next
  have made : first.result ∈ goals := by
    by_contra away
    rw [Finset.erase_eq_of_notMem away,goal_pair_card] at next
    omega
  apply anyGate_complete ws _ first args fresh
  simp only [goals,Finset.mem_insert,Finset.mem_singleton] at made
  have after : first.result ∈ insert first.result (ws.toFinset \ removed) :=
    Finset.mem_insert_self _ _
  have pairSwap : goals = {triangle,hamilton} := Finset.pair_comm _ _
  rcases made with ham | tri
  · have alive : hamilton ∈ insert first.result (ws.toFinset \ removed) := ham ▸ after
    obtain ⟨second,parents,out⟩ := one_with_other tail pairSwap alive
    have final := finishOne_complete (first.result :: ws) triangle second
      (by simpa using relax_parents parents) out
    have check : finishOne (hamilton :: ws) triangle = true := by simpa only [ham] using final
    simp [ham, check]
  · have alive : triangle ∈ insert first.result (ws.toFinset \ removed) := tri ▸ after
    obtain ⟨second,parents,out⟩ := one_with_other tail rfl alive
    have final := finishOne_complete (first.result :: ws) hamilton second
      (by simpa using relax_parents parents) out
    have check : finishOne (triangle :: ws) hamilton = true := by simpa only [tri] using final
    simp [tri, check]

theorem fastTerminal_complete (k : ℕ) (ws : List Word) (trace : Trace k ws.toFinset) :
    fastTerminal k ws = true := by
  by_cases h : hamilton ∈ ws <;> by_cases t : triangle ∈ ws
  · simp [fastTerminal,h,t]
  · have hmem := List.mem_toFinset.mpr h
    have pair : goals = {triangle,hamilton} := Finset.pair_comm _ _
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : triangle ∈ goals := by simp [goals]
      exact False.elim (t (List.mem_toFinset.mp (g.symm ▸ yes)))
    · obtain ⟨op,args,out⟩ := one_with_other trace pair hmem
      simp [fastTerminal,h,t,finishOne_complete ws _ op args out]
    · simp [fastTerminal,h,t,finishTwo_complete ws trace pair hmem]
    · simp [fastTerminal,h,t]
  · have tmem := List.mem_toFinset.mpr t
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : hamilton ∈ goals := by simp [goals]
      exact False.elim (h (List.mem_toFinset.mp (g.symm ▸ yes)))
    · obtain ⟨op,args,out⟩ := one_with_other trace rfl tmem
      simp [fastTerminal,h,t,finishOne_complete ws _ op args out]
    · simp [fastTerminal,h,t,finishTwo_complete ws trace rfl tmem]
    · simp [fastTerminal,h,t]
  · have hm : hamilton ∉ ws.toFinset := fun a => h (List.mem_toFinset.mp a)
    have tm : triangle ∉ ws.toFinset := fun a => t (List.mem_toFinset.mp a)
    rcases k with _ | _ | _ | k
    · have g := trace_zero trace
      have yes : hamilton ∈ goals := by simp [goals]
      exact False.elim (hm (g.symm ▸ yes))
    · have subset : goals \ ws.toFinset = goals := by
        apply Finset.Subset.antisymm Finset.sdiff_subset
        intro goal mem
        refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
        simp only [goals,Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl | rfl <;> assumption
      have bound := trace_missing_targets trace
      rw [subset,goal_pair_card] at bound
      omega
    · simp [fastTerminal,h,t,both_missing ws trace hm tm]
    · simp [fastTerminal,h,t]

end Geometry.Frontier

namespace Geometry.Frontier

private def packDead : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + 2^64 * (packDead ws + 1)

private def inputWord0 : ℕ := 0xaaaaaaaaaaaaaaaa
private def inputWord1 : ℕ := 0xcccccccccccccccc
private def inputWord2 : ℕ := 0xf0f0f0f0f0f0f0f0
private def inputWord3 : ℕ := 0xff00ff00ff00ff00
private def inputWord4 : ℕ := 0xffff0000ffff0000
private def inputWord5 : ℕ := 0xffffffff00000000
private def w0 : ℕ := 0x000000000000ffff
private def w1 : ℕ := 0x0000000000ff00ff
private def w2 : ℕ := 0x0000000055555555
private def w3 : ℕ := 0x00000000aaaaaaaa
private def w4 : ℕ := 0x00000000cccccccc
private def w5 : ℕ := 0x00000000eeeeeeee
private def w6 : ℕ := 0x00000000f0f0f0f0
private def w7 : ℕ := 0x00000000fafafafa
private def w8 : ℕ := 0x00000000fcfcfcfc
private def w9 : ℕ := 0x00000000ffccffcc
private def w10 : ℕ := 0x00000000fffff0f0
private def w11 : ℕ := 0x00000000ffffffff
private def w12 : ℕ := 0x000000ffffffffff
private def w13 : ℕ := 0x00000f0fffffffff
private def w14 : ℕ := 0x00005555ffffffff
private def w15 : ℕ := 0x0000cccc0000cccc
private def w16 : ℕ := 0x0000ffff0000ffff
private def w17 : ℕ := 0x0000ffffffff0000
private def w18 : ℕ := 0x0000ffffffffffff
private def w19 : ℕ := 0x0033003300330033
private def w20 : ℕ := 0x00330033ffffffff
private def w21 : ℕ := 0x00550055ffffffff
private def w22 : ℕ := 0x00aa00aa00aa00aa
private def w23 : ℕ := 0x00ee00ee00ee00ee
private def w24 : ℕ := 0x00f000f000f000f0
private def w25 : ℕ := 0x00fa00fa00fa00fa
private def w26 : ℕ := 0x00ff000000ff0000
private def w27 : ℕ := 0x00ff00aa00ff00aa
private def w28 : ℕ := 0x00ff00ff00ff00ff
private def w29 : ℕ := 0x00ff00ff33ff33ff
private def w30 : ℕ := 0x00ff00ffff00ff00
private def w31 : ℕ := 0x00ff00ffffffffff
private def w32 : ℕ := 0x03ff03ff03ff03ff
private def w33 : ℕ := 0x0f0f0f0f0f0f0f0f
private def w34 : ℕ := 0x0f0fffff0f0fffff
private def w35 : ℕ := 0x0fff0fff0fff0fff
private def w36 : ℕ := 0x11ff11ff11ff11ff
private def w37 : ℕ := 0x3030303030303030
private def w38 : ℕ := 0x3333333333333333
private def w39 : ℕ := 0x3333ffff3333ffff
private def w40 : ℕ := 0x33cc33cc33cc33cc
private def w41 : ℕ := 0x33ff33ff33ff33ff
private def w42 : ℕ := 0x4444444444444444
private def w43 : ℕ := 0x5555555555555555
private def w44 : ℕ := 0x55555555aaaaaaaa
private def w45 : ℕ := 0x55555555ffffffff
private def w46 : ℕ := 0x55ff55ff55ff55ff
private def w47 : ℕ := 0x5f5f5f5f5f5f5f5f
private def w48 : ℕ := 0x7777777777777777
private def w49 : ℕ := 0x8080808080808080
private def w50 : ℕ := 0x8800880088008800
private def w51 : ℕ := 0x8888000088880000
private def w52 : ℕ := 0x8888888800000000
private def w53 : ℕ := 0x8888888888888888
private def w54 : ℕ := 0xa0a00000a0a00000
private def w55 : ℕ := 0xa0a0a0a000000000
private def w56 : ℕ := 0xa0a0a0a0a0a0a0a0
private def w57 : ℕ := 0xa8a8a8a800000000
private def w58 : ℕ := 0xa8a8a8a8a8a8a8a8
private def w59 : ℕ := 0xaa00aa0000000000
private def w60 : ℕ := 0xaa00aa00aa00aa00
private def w61 : ℕ := 0xaa88aa8800000000
private def w62 : ℕ := 0xaa88aa8888888888
private def w63 : ℕ := 0xaa88aa88aa88aa88
private def w64 : ℕ := 0xaaa0aaa0aaa0aaa0
private def w65 : ℕ := 0xaaaa000000000000
private def w66 : ℕ := 0xaaaa0000aaaa0000
private def w67 : ℕ := 0xaaaa8888aaaa8888
private def w68 : ℕ := 0xaaaaa0a000000000
private def w69 : ℕ := 0xaaaaa0a0aaaaa0a0
private def w70 : ℕ := 0xaaaaaa0000000000
private def w71 : ℕ := 0xaaaaaa00aaaaaa00
private def w72 : ℕ := 0xaaaaaaaa00000000
private def w73 : ℕ := 0xaaaaaaaa55555555
private def w74 : ℕ := 0xaaaaaaaa88888888
private def w75 : ℕ := 0xaaaaaaaaa0a0a0a0
private def w76 : ℕ := 0xaaaaaaaaaa00aa00
private def w77 : ℕ := 0xaaaaaaaaaaffaaff
private def w78 : ℕ := 0xaaaaaaaaffffffff
private def w79 : ℕ := 0xaaaaaaffaaaaaaff
private def w80 : ℕ := 0xaaaaffff00000000
private def w81 : ℕ := 0xaaaaffffaaaaffff
private def w82 : ℕ := 0xaabbaabbaabbaabb
private def w83 : ℕ := 0xaaffaaff00000000
private def w84 : ℕ := 0xaaffaaffaaffaaff
private def w85 : ℕ := 0xc0c0c0c0c0c0c0c0
private def w86 : ℕ := 0xc888c888c888c888
private def w87 : ℕ := 0xc8c8c8c8c8c8c8c8
private def w88 : ℕ := 0xcc00cc00cc00cc00
private def w89 : ℕ := 0xcc33cc33cc33cc33
private def w90 : ℕ := 0xcc88cc88cc00cc00
private def w91 : ℕ := 0xcc88cc88cc88cc88
private def w92 : ℕ := 0xcccc0000cccc0000
private def w93 : ℕ := 0xcccc8888cccc8888
private def w94 : ℕ := 0xcccccc00cccccc00
private def w95 : ℕ := 0xcccccccc00000000
private def w96 : ℕ := 0xcccccccc88888888
private def w97 : ℕ := 0xcccccccccc00cc00
private def w98 : ℕ := 0xccccccccffffffff
private def w99 : ℕ := 0xe0e0e0e0e0e0e0e0
private def w100 : ℕ := 0xea00ea00ea00ea00
private def w101 : ℕ := 0xeaeaeaea00000000
private def w102 : ℕ := 0xeaeaeaeaeaeaeaea
private def w103 : ℕ := 0xecececec00000000
private def w104 : ℕ := 0xee00aa00ee00aa00
private def w105 : ℕ := 0xee00ee00cc00cc00
private def w106 : ℕ := 0xee00ee00ee00ee00
private def w107 : ℕ := 0xeeaaeeaa00000000
private def w108 : ℕ := 0xeeaaeeaaeeaaeeaa
private def w109 : ℕ := 0xeecceecc00000000
private def w110 : ℕ := 0xeeee0000cccc0000
private def w111 : ℕ := 0xeeee0000eeee0000
private def w112 : ℕ := 0xeeeeaaaa00000000
private def w113 : ℕ := 0xeeeeaaaaeeeeaaaa
private def w114 : ℕ := 0xeeeecccceeeecccc
private def w115 : ℕ := 0xeeeeeeee00000000
private def w116 : ℕ := 0xeeeeeeeeaaaaaaaa
private def w117 : ℕ := 0xeeeeeeeecccccccc
private def w118 : ℕ := 0xeeeeeeeeeeeeeeee
private def w119 : ℕ := 0xf000f000f000f000
private def w120 : ℕ := 0xf0f0000000000000
private def w121 : ℕ := 0xf0f00000f0f00000
private def w122 : ℕ := 0xf0f0a0a0f0f00000
private def w123 : ℕ := 0xf0f0a0a0f0f0a0a0
private def w124 : ℕ := 0xf0f0c0c0f0f0c0c0
private def w125 : ℕ := 0xf0f0f000f0f0f000
private def w126 : ℕ := 0xf0f0f0f000000000
private def w127 : ℕ := 0xf0f0f0f0f0f00000
private def w128 : ℕ := 0xf0f0f0f0f0f0ffff
private def w129 : ℕ := 0xf0f0f0f0f0fff0ff
private def w130 : ℕ := 0xf0f0f0f0f3f3f3f3
private def w131 : ℕ := 0xf0f0f0f0ffffffff
private def w132 : ℕ := 0xf0f3f0f3f0f3f0f3
private def w133 : ℕ := 0xf0faf0faf0faf0fa
private def w134 : ℕ := 0xf0fff0f0f0fff0f0
private def w135 : ℕ := 0xf0fff0fff0fff0ff
private def w136 : ℕ := 0xf1f1f1f1f1f1f1f1
private def w137 : ℕ := 0xf3f3f3f3f3f3f3f3
private def w138 : ℕ := 0xf800f800f800f800
private def w139 : ℕ := 0xf8f8f8f800000000
private def w140 : ℕ := 0xf8f8f8f8f8f8f8f8
private def w141 : ℕ := 0xfa00aa00fa00aa00
private def w142 : ℕ := 0xfa00fa00fa00fa00
private def w143 : ℕ := 0xfaaafaaafaaafaaa
private def w144 : ℕ := 0xfaf0faf0faf0faf0
private def w145 : ℕ := 0xfafa0000f0f00000
private def w146 : ℕ := 0xfafa0000fafa0000
private def w147 : ℕ := 0xfafaaaaa00000000
private def w148 : ℕ := 0xfafaaaaafafaaaaa
private def w149 : ℕ := 0xfafaf0f000000000
private def w150 : ℕ := 0xfafaf0f0fafaf0f0
private def w151 : ℕ := 0xfafafafa00000000
private def w152 : ℕ := 0xfafafafaaaaaaaaa
private def w153 : ℕ := 0xfafafafaf0f0f0f0
private def w154 : ℕ := 0xfafafafafafafafa
private def w155 : ℕ := 0xfc00fc00cc00cc00
private def w156 : ℕ := 0xfc00fc00fc00fc00
private def w157 : ℕ := 0xfcccfccc00000000
private def w158 : ℕ := 0xfcfcf0f000000000
private def w159 : ℕ := 0xfcfcfcfc00000000
private def w160 : ℕ := 0xfcfcfcfccccccccc
private def w161 : ℕ := 0xfcfcfcfcf0f0f0f0
private def w162 : ℕ := 0xfcfcfcfcfcfcfcfc
private def w163 : ℕ := 0xfe00fe00fe00fe00
private def w164 : ℕ := 0xfefefefe00000000
private def w165 : ℕ := 0xfefefefefefefefe
private def w166 : ℕ := 0xff000000ff000000
private def w167 : ℕ := 0xff00aa00ff00aa00
private def w168 : ℕ := 0xff00ee00ff00ee00
private def w169 : ℕ := 0xff00fa00ff00fa00
private def w170 : ℕ := 0xff00fc00ff00fc00
private def w171 : ℕ := 0xff00ff0000000000
private def w172 : ℕ := 0xff00ff0000ff00ff
private def w173 : ℕ := 0xff00ff00cc00cc00
private def w174 : ℕ := 0xff00ff00ff000000
private def w175 : ℕ := 0xff00ff00ff00aa00
private def w176 : ℕ := 0xffaa0000ff000000
private def w177 : ℕ := 0xffaa0000ffaa0000
private def w178 : ℕ := 0xffaaffaa00000000
private def w179 : ℕ := 0xffccffcc00000000
private def w180 : ℕ := 0xffccffcccccccccc
private def w181 : ℕ := 0xffccffccffccffcc
private def w182 : ℕ := 0xffeeffee00000000
private def w183 : ℕ := 0xffeeffeeffeeffee
private def w184 : ℕ := 0xfff0f0f0fff0f0f0
private def w185 : ℕ := 0xfff0fff0fff0fff0
private def w186 : ℕ := 0xfffafffa00000000
private def w187 : ℕ := 0xfffafffafffafffa
private def w188 : ℕ := 0xfffcfffc00000000
private def w189 : ℕ := 0xffff000000000000
private def w190 : ℕ := 0xffff00000000ffff
private def w191 : ℕ := 0xffff0000cccc0000
private def w192 : ℕ := 0xffff0000f0f00000
private def w193 : ℕ := 0xffff0000ff000000
private def w194 : ℕ := 0xfffff0f000000000
private def w195 : ℕ := 0xfffff0f0f0f0f0f0
private def w196 : ℕ := 0xfffff0f0fffff0f0
private def w197 : ℕ := 0xfffffafa00000000
private def w198 : ℕ := 0xfffffafafffffafa
private def w199 : ℕ := 0xfffffcfc00000000
private def w200 : ℕ := 0xfffffcfcfffffcfc
private def w201 : ℕ := 0xfffffffffffff0f0

def deadLayer3Part0 : CatalogueTree :=
  (.node (packDead [w50,w53,w72,w92,w119])
    (.node (packDead [w35,w72,inputWord0,w88,w92])
    (.node (packDead [w50,w72,w92,w119]) .empty .empty)
    (.node (packDead [w28,w53,w72,w92,w119]) .empty .empty))
    (.node (packDead [w11,w50,inputWord0,w92,w119])
    (.node (packDead [w53,w60,w72,w92,w119]) .empty .empty) .empty))

def deadLayer3Part1 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,w88,w92,w119])
    (.node (packDead [w50,w72,inputWord0,w92,w119])
    (.node (packDead [w41,w72,inputWord0,w92,w119]) .empty .empty)
    (.node (packDead [w45,inputWord0,w88,w92,w119]) .empty .empty))
    (.node (packDead [w50,w72,w92,w119,inputWord2])
    (.node (packDead [w28,w50,w72,w92,inputWord2]) .empty .empty) .empty))

def deadLayer3Part2 : CatalogueTree :=
  (.node (packDead [w50,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w39,w50,w72,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w50,w61,w88,inputWord2,inputWord4]) .empty .empty))

def deadLayer4Part0 : CatalogueTree :=
  (.node (packDead [w60,w72,w88,w92,inputWord2])
    (.node (packDead [w72,inputWord0,w88,w92,w119])
    (.node (packDead [w11,inputWord0,w88,w92,w119]) .empty .empty)
    (.node (packDead [w28,w53,w72,w92,inputWord2]) .empty .empty))
    (.node (packDead [w70,w71,inputWord1,inputWord2,w166])
    (.node (packDead [w11,w71,inputWord1,inputWord2,w166]) .empty .empty) .empty))

def deadLayer4Part1 : CatalogueTree :=
  (.node (packDead [w13,inputWord0,inputWord1,w121,inputWord3])
    (.node (packDead [w11,w66,inputWord1,inputWord2,w167])
    (.node (packDead [w71,w72,inputWord1,inputWord2,w166]) .empty .empty)
    (.node (packDead [w66,w72,inputWord1,inputWord2,w167]) .empty .empty))
    (.node (packDead [w65,inputWord0,inputWord1,w122,inputWord3])
    (.node (packDead [w68,inputWord0,inputWord1,w121,inputWord3]) .empty .empty) .empty))

def deadLayer4Part2 : CatalogueTree :=
  (.node (packDead [w50,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w39,w53,w72,inputWord2,inputWord3])
    (.node (packDead [w18,inputWord0,inputWord1,w127,inputWord3]) .empty .empty)
    (.node (packDead [w48,w72,w92,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w67,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w53,w72,w92,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer4Part3 : CatalogueTree :=
  (.node (packDead [w53,w72,w111,inputWord2,inputWord3])
    (.node (packDead [w17,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w66,w72,w93,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w53,w72,w110,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w126,w145,inputWord3])
    (.node (packDead [w53,w111,w115,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer4Part4 : CatalogueTree :=
  (.node (packDead [w60,w72,inputWord1,inputWord2,w177])
    (.node (packDead [w60,w72,inputWord1,inputWord2,w176])
    (.node (packDead [inputWord0,inputWord1,w121,w149,inputWord3]) .empty .empty)
    (.node (packDead [w11,w60,inputWord1,inputWord2,w177]) .empty .empty))
    (.node (packDead [w28,inputWord0,inputWord1,w127,w189])
    (.node (packDead [w60,inputWord1,inputWord2,w177,w178]) .empty .empty) .empty))

def deadLayer4Part5 : CatalogueTree :=
  (.node (packDead [inputWord0,w95,inputWord2,w173,w191])
    (.node (packDead [inputWord0,inputWord1,w127,inputWord3,w189])
    (.node (packDead [w38,inputWord0,w127,inputWord3,w189]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w190]) .empty .empty))
    (.node (packDead [inputWord0,w97,inputWord2,w171,w193])
    (.node (packDead [w74,w95,inputWord2,inputWord3,w191]) .empty .empty) .empty))

def deadLayer4Part6 : CatalogueTree :=
  (.node (packDead [w63,w72,w88,inputWord2,inputWord4])
    (.node (packDead [w11,w63,w88,inputWord2,inputWord4])
    (.node (packDead [w76,inputWord1,inputWord2,w171,w193]) .empty .empty)
    (.node (packDead [w61,w63,w88,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w61,inputWord0,w88,inputWord2,inputWord4])
    (.node (packDead [w20,inputWord0,w88,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer4Part7 : CatalogueTree :=
  (.node (packDead [w60,w72,w91,inputWord2,inputWord4])
    (.node (packDead [w59,inputWord0,w90,inputWord2,inputWord4])
    (.node (packDead [w60,w72,w90,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w11,w60,w91,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w31,inputWord0,w97,inputWord2,inputWord4])
    (.node (packDead [w29,inputWord0,w95,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer4Part8 : CatalogueTree :=
  (.node (packDead [w53,w106,w115,inputWord2,inputWord4])
    (.node (packDead [inputWord0,w95,w105,inputWord2,inputWord4])
    (.node (packDead [w30,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w88,w109,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w88,inputWord2,w157,inputWord4])
    (.node (packDead [inputWord0,w95,inputWord2,w155,inputWord4]) .empty .empty) .empty))

def deadLayer4Part9 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w172,inputWord4])
    (.node (packDead [w76,w97,inputWord2,w171,inputWord4])
    (.node (packDead [w43,w97,inputWord2,w171,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w97,inputWord2,w171,inputWord4]) .empty .empty))
    (.node (packDead [w73,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w44,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer4Part10 : CatalogueTree :=
  (.node (packDead [inputWord0,w88,inputWord2,w179,inputWord4])
    (.node (packDead [w43,w88,inputWord2,w179,inputWord4])
    (.node (packDead [w41,inputWord0,inputWord2,w179,inputWord4]) .empty .empty)
    (.node (packDead [w63,w88,inputWord2,w179,inputWord4]) .empty .empty))
    (.node (packDead [w41,w63,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w36,w53,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer4Part11 : CatalogueTree :=
  (.node (packDead [w63,w88,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w60,w86,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w40,inputWord0,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w62,w88,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w16,w72,inputWord0,w88,inputWord1,w119])
    (.node (packDead [inputWord0,w89,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer4Part12 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,w88,w92,w119,inputWord2])
    (.node (packDead [w60,w72,inputWord0,w92,inputWord1,w119])
    (.node (packDead [w28,w72,inputWord0,w92,inputWord1,w119]) .empty .empty)
    (.node (packDead [w28,w72,inputWord0,w88,w92,inputWord2]) .empty .empty))
    (.node (packDead [w72,inputWord0,w92,inputWord1,w119,inputWord3])
    (.node (packDead [w35,w72,inputWord0,w92,inputWord1,inputWord3]) .empty .empty) .empty))

def deadLayer4Part13 : CatalogueTree :=
  (.node (packDead [w38,w60,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w28,w53,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w39,w72,inputWord0,w88,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w50,w53,w72,w92,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w53,w60,w72,w92,inputWord2,inputWord3])
    (.node (packDead [w50,w60,w72,w92,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer4Part14 : CatalogueTree :=
  (.node (packDead [w60,w72,w88,w92,inputWord2,inputWord3])
    (.node (packDead [w41,w72,inputWord0,w92,inputWord2,inputWord3])
    (.node (packDead [w11,w50,inputWord0,w92,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w50,w72,inputWord0,w92,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w72,inputWord0,w88,w92,inputWord2,inputWord3])
    (.node (packDead [w45,inputWord0,w88,w92,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer4Part15 : CatalogueTree :=
  (.node (packDead [w28,w50,w72,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w11,w53,w60,w88,inputWord2,inputWord4])
    (.node (packDead [w53,w72,w92,w119,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w53,w60,w72,w88,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w45,w50,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w50,w72,inputWord1,w119,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer4Part16 : CatalogueTree :=
  (.node (packDead [w41,w53,w60,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w50,inputWord0,w88,inputWord2,w179,inputWord4])
    (.node (packDead [w50,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w50,w72,w88,inputWord2,w181,inputWord4]) .empty .empty))
    (.node (packDead [w50,w63,w88,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w53,w60,w88,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part0 : CatalogueTree :=
  (.node (packDead [inputWord0,w88,inputWord2,w179,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w127,inputWord3,w189])
    (.node (packDead [w53,w72,w92,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [inputWord0,w97,inputWord2,w171,inputWord4]) .empty .empty))
    (.node (packDead [w11,w16,w28,inputWord0,inputWord1,inputWord2])
    (.node (packDead [w63,w88,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part1 : CatalogueTree :=
  (.node (packDead [w16,w33,w72,inputWord0,inputWord1,inputWord3])
    (.node (packDead [w28,w72,inputWord0,w92,inputWord1,inputWord2])
    (.node (packDead [w16,w28,w72,inputWord0,inputWord1,inputWord2]) .empty .empty)
    (.node (packDead [w11,w16,w33,inputWord0,inputWord1,inputWord3]) .empty .empty))
    (.node (packDead [w72,inputWord0,w92,inputWord1,w119,inputWord3])
    (.node (packDead [w33,w72,inputWord0,w92,inputWord1,inputWord3]) .empty .empty) .empty))

def deadLayer5Part2 : CatalogueTree :=
  (.node (packDead [w11,w53,inputWord0,w92,inputWord2,inputWord3])
    (.node (packDead [w16,w38,w72,inputWord0,inputWord2,inputWord3])
    (.node (packDead [w11,w16,w38,inputWord0,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w11,w38,inputWord0,w92,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w53,w72,inputWord0,w92,inputWord2,inputWord3])
    (.node (packDead [w38,w72,inputWord0,w92,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer5Part3 : CatalogueTree :=
  (.node (packDead [w11,w16,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w72,inputWord0,w88,w92,inputWord2,inputWord3])
    (.node (packDead [w11,inputWord0,w88,w92,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w11,w15,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w15,w72,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w11,w39,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer5Part4 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,w92,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w39,w72,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w16,w72,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w16,inputWord0,w80,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w11,inputWord0,inputWord1,w111,inputWord2,inputWord3])
    (.node (packDead [w72,inputWord0,inputWord1,w110,inputWord2,inputWord3]) .empty .empty) .empty))

def deadLayer5Part5 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w146,inputWord3])
    (.node (packDead [inputWord0,inputWord1,w111,w115,inputWord2,inputWord3])
    (.node (packDead [w72,inputWord0,inputWord1,w111,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w145,inputWord3]) .empty .empty))
    (.node (packDead [w16,inputWord0,inputWord1,inputWord2,w151,inputWord3])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w146,inputWord3]) .empty .empty) .empty))

def deadLayer5Part6 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w177])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w146,w151,inputWord3])
    (.node (packDead [inputWord0,w92,inputWord1,inputWord2,w151,inputWord3]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w176]) .empty .empty))
    (.node (packDead [w16,inputWord0,inputWord1,inputWord2,inputWord3,w178])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w177]) .empty .empty) .empty))

def deadLayer5Part7 : CatalogueTree :=
  (.node (packDead [w0,inputWord0,inputWord1,inputWord2,inputWord3,w189])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w177,w178])
    (.node (packDead [inputWord0,w92,inputWord1,inputWord2,inputWord3,w178]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w121,w126,inputWord3,w189]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w174,inputWord3,w189])
    (.node (packDead [inputWord0,inputWord1,w127,inputWord2,inputWord3,w189]) .empty .empty) .empty))

def deadLayer5Part8 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w192])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w191])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w191]) .empty .empty)
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w192]) .empty .empty))
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w193])
    (.node (packDead [inputWord0,inputWord1,w126,inputWord2,inputWord3,w192]) .empty .empty) .empty))

def deadLayer5Part9 : CatalogueTree :=
  (.node (packDead [w28,w38,w72,inputWord0,inputWord2,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w171,inputWord3,w193])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w193]) .empty .empty)
    (.node (packDead [w11,w28,w38,inputWord0,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w28,w43,w72,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w11,w28,w43,inputWord1,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer5Part10 : CatalogueTree :=
  (.node (packDead [w11,w28,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w28,w60,w72,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w28,w53,w72,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w3,w28,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w28,w72,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w28,w45,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer5Part11 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,w105,inputWord2,inputWord4])
    (.node (packDead [w28,w72,w84,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w28,inputWord0,w83,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w60,w72,w88,inputWord1,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w72,inputWord0,inputWord1,w106,inputWord2,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,w106,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer5Part12 : CatalogueTree :=
  (.node (packDead [w11,w28,inputWord0,inputWord1,w135,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w106,w115,inputWord2,inputWord4])
    (.node (packDead [w28,inputWord0,inputWord1,w115,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w60,w72,inputWord1,w119,inputWord2,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w142,inputWord4])
    (.node (packDead [w28,w72,inputWord0,inputWord1,w135,inputWord4]) .empty .empty) .empty))

def deadLayer5Part13 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w156,inputWord4])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w151,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w142,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w142,w151,inputWord4]) .empty .empty))
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w159,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w156,inputWord4]) .empty .empty) .empty))

def deadLayer5Part14 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w167,inputWord4])
    (.node (packDead [w60,w72,inputWord1,inputWord2,w166,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w156,w159,inputWord4]) .empty .empty)
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w167,inputWord4]) .empty .empty))
    (.node (packDead [w1,inputWord0,inputWord1,inputWord2,w171,inputWord4])
    (.node (packDead [inputWord0,w88,w95,inputWord2,w171,inputWord4]) .empty .empty) .empty))

def deadLayer5Part15 : CatalogueTree :=
  (.node (packDead [inputWord0,w95,inputWord1,inputWord2,w173,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w173,inputWord4])
    (.node (packDead [inputWord0,w97,inputWord1,inputWord2,w171,inputWord4]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w173,inputWord4]) .empty .empty))
    (.node (packDead [w11,w43,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w3,w43,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part16 : CatalogueTree :=
  (.node (packDead [w11,w58,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w43,w45,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w3,w45,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w45,w53,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,w63,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w57,w58,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part17 : CatalogueTree :=
  (.node (packDead [w42,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w2,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w61,w63,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w3,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w46,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w43,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part18 : CatalogueTree :=
  (.node (packDead [w63,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w53,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w50,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w58,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,w74,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w64,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part19 : CatalogueTree :=
  (.node (packDead [w7,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w3,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,w74,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w5,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w9,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w8,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part20 : CatalogueTree :=
  (.node (packDead [w13,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w10,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w12,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w20,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w14,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part21 : CatalogueTree :=
  (.node (packDead [w61,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w45,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w21,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w57,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w68,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part22 : CatalogueTree :=
  (.node (packDead [w72,w84,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w80,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w3,w78,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w83,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w72,w96,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w74,w95,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part23 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w107,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w101,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w4,inputWord0,w98,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w103,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w112,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w109,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part24 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w115,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w43,inputWord1,w115,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w38,inputWord0,w115,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w53,inputWord1,w115,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w53,w72,w117,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord1,w116,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part25 : CatalogueTree :=
  (.node (packDead [w53,w72,w118,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w95,w117,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w52,inputWord0,w117,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w11,w53,w118,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w6,inputWord0,inputWord1,w131,inputWord3,inputWord4])
    (.node (packDead [w53,w115,w118,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part26 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w147,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,w135,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,w135,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w139,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w38,inputWord0,inputWord2,w151,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w149,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part27 : CatalogueTree :=
  (.node (packDead [w72,inputWord1,inputWord2,w152,inputWord3,inputWord4])
    (.node (packDead [w43,inputWord1,inputWord2,w151,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w87,inputWord2,w151,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w151,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w126,w153,inputWord3,inputWord4])
    (.node (packDead [w55,inputWord0,inputWord1,w153,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part28 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w157,inputWord3,inputWord4])
    (.node (packDead [w56,w72,inputWord1,w154,inputWord3,inputWord4])
    (.node (packDead [w11,w56,inputWord1,w154,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w56,inputWord1,w151,w154,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w38,inputWord0,inputWord2,w159,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w158,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part29 : CatalogueTree :=
  (.node (packDead [inputWord0,w95,inputWord2,w160,inputWord3,inputWord4])
    (.node (packDead [w58,inputWord1,inputWord2,w159,inputWord3,inputWord4])
    (.node (packDead [w43,inputWord1,inputWord2,w159,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w159,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,w85,w162,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w126,w161,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part30 : CatalogueTree :=
  (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w179,inputWord4])
    (.node (packDead [inputWord0,w85,w159,w162,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,w85,w162,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w164,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w43,inputWord1,inputWord2,inputWord3,w179,inputWord4])
    (.node (packDead [inputWord0,w88,inputWord1,inputWord2,w179,inputWord4]) .empty .empty) .empty))

def deadLayer5Part31 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,w88,inputWord2,w181,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w179,inputWord4])
    (.node (packDead [w63,inputWord1,inputWord2,inputWord3,w179,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,w95,inputWord2,inputWord3,w180,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,w88,inputWord2,w179,w181,inputWord4])
    (.node (packDead [w72,inputWord0,w88,inputWord2,w181,inputWord4]) .empty .empty) .empty))

def deadLayer5Part32 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w186,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,w119,w185,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w182,inputWord4]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,w119,w185,inputWord4]) .empty .empty))
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,w194])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w188,inputWord4]) .empty .empty) .empty))

def deadLayer5Part33 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,w121,inputWord3,w196])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w194])
    (.node (packDead [w43,inputWord1,inputWord2,inputWord3,inputWord4,w194]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w126,inputWord3,inputWord4,w195]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w121,inputWord3,w194,w196])
    (.node (packDead [w72,inputWord0,inputWord1,w121,inputWord3,w196]) .empty .empty) .empty))

def deadLayer5Part34 : CatalogueTree :=
  (.node (packDead [w28,w38,inputWord0,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w199])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w197]) .empty .empty)
    (.node (packDead [w28,w38,w43,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w53,w60,w88,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,w87,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part35 : CatalogueTree :=
  (.node (packDead [w60,inputWord0,w91,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w63,inputWord0,w88,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w19,inputWord0,w88,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,w91,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w28,inputWord0,w94,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,w93,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part36 : CatalogueTree :=
  (.node (packDead [w27,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w23,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,w97,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w25,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w29,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part37 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w100,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w36,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w32,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w22,w84,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w106,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w104,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part38 : CatalogueTree :=
  (.node (packDead [w28,inputWord0,inputWord1,w133,inputWord4,inputWord5])
    (.node (packDead [w28,w53,w118,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w60,inputWord1,w108,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w53,w106,w118,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w28,w38,inputWord0,w135,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,w134,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part39 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w138,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,w135,inputWord4,inputWord5])
    (.node (packDead [w24,inputWord0,inputWord1,w135,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w119,w135,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w87,inputWord2,w142,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w141,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part40 : CatalogueTree :=
  (.node (packDead [w28,w56,inputWord1,w154,inputWord4,inputWord5])
    (.node (packDead [w60,inputWord1,inputWord2,w143,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w142,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w119,w144,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w163,inputWord4,inputWord5])
    (.node (packDead [w56,inputWord1,w142,w154,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part41 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w169,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w167,inputWord4,inputWord5])
    (.node (packDead [w71,inputWord1,inputWord2,w166,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w168,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w175,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w170,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part42 : CatalogueTree :=
  (.node (packDead [w82,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w77,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w79,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w53,w102,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w53,w99,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part43 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w129,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w53,w118,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w48,w118,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w128,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w132,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w130,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part44 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w135,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w134,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w133,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w38,inputWord0,w135,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w37,inputWord0,w137,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w136,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part45 : CatalogueTree :=
  (.node (packDead [w47,inputWord1,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w38,w56,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w85,w140,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w56,w87,w154,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w35,inputWord0,inputWord1,w185,inputWord4,inputWord5])
    (.node (packDead [w56,inputWord1,w154,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part46 : CatalogueTree :=
  (.node (packDead [w34,inputWord0,inputWord1,inputWord3,w196,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w119,w185,inputWord4,inputWord5])
    (.node (packDead [w38,inputWord0,w119,w185,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,w121,w196,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w121,inputWord3,w196,inputWord5])
    (.node (packDead [w43,inputWord1,w121,inputWord3,w196,inputWord5]) .empty .empty) .empty))

def deadLayer5Part47 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,w92,inputWord1,w119,inputWord2,inputWord3])
    (.node (packDead [w28,w72,inputWord0,w92,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w16,w72,inputWord0,w88,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w60,w72,inputWord0,w92,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w28,w72,inputWord0,w88,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w11,w60,inputWord0,w88,inputWord1,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer5Part48 : CatalogueTree :=
  (.node (packDead [w28,w53,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,w88,inputWord1,w119,inputWord2,inputWord4])
    (.node (packDead [w60,w72,inputWord0,w88,inputWord1,inputWord2,inputWord4]) .empty .empty)
    (.node (packDead [w11,w53,w60,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w53,w60,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w50,w53,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part49 : CatalogueTree :=
  (.node (packDead [w43,w72,w88,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w41,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,w50,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w50,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w53,w72,w88,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w50,w72,w88,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer5Part50 : CatalogueTree :=
  (.node (packDead [w28,w53,inputWord0,w88,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w72,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w45,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w60,w72,w92,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w28,w50,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w53,w60,inputWord0,w88,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer5Part51 : CatalogueTree :=
  (.node (packDead [w50,inputWord0,inputWord1,w119,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w60,inputWord0,w88,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w41,w60,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty)
    (.node (packDead [w50,w53,w118,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w50,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part0 : CatalogueTree :=
  (.node (packDead [w11,w28,inputWord0,inputWord1,inputWord2,inputWord4])
    (.node (packDead [w16,w72,inputWord0,inputWord1,inputWord2,inputWord3])
    (.node (packDead [w11,w16,inputWord0,inputWord1,inputWord2,inputWord3]) .empty .empty)
    (.node (packDead [w72,inputWord0,w92,inputWord1,inputWord2,inputWord3]) .empty .empty))
    (.node (packDead [w11,w43,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w28,w72,inputWord0,inputWord1,inputWord2,inputWord4]) .empty .empty) .empty))

def deadLayer6Part1 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w53,w72,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w43,w72,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w3,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w45,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part2 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w179,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w151,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w115,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w159,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w28,w38,inputWord0,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w194]) .empty .empty) .empty))

def deadLayer6Part3 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w142,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w106,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,w135,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w167,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part4 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w119,w185,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w135,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w53,w118,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w56,inputWord1,w154,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w3,w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,w121,inputWord3,w196,inputWord5]) .empty .empty) .empty))

def deadLayer6Part5 : CatalogueTree :=
  (.node (packDead [w11,w28,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w6,w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w4,w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w11,w16,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,w43,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part6 : CatalogueTree :=
  (.node (packDead [w28,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,w56,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w16,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w45,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w43,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part7 : CatalogueTree :=
  (.node (packDead [w56,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w53,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w52,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w55,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,w85,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,w78,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part8 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,w92,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,w85,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w72,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,w95,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,w92,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part9 : CatalogueTree :=
  (.node (packDead [w11,inputWord0,inputWord1,w118,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,w98,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,w95,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,w117,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w115,w118,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,w118,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part10 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,w126,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w11,inputWord0,inputWord1,w126,inputWord2,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w131,inputWord3,inputWord4])
    (.node (packDead [inputWord0,w95,inputWord1,w126,inputWord2,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part11 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w151,w154,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w154,inputWord3,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w153,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w154,inputWord3,inputWord4]) .empty .empty))
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,w162,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,w162,inputWord3,inputWord4]) .empty .empty) .empty))

def deadLayer6Part12 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w181,inputWord4])
    (.node (packDead [inputWord0,w95,inputWord1,inputWord2,w171,inputWord3,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w159,w162,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w181,inputWord4]) .empty .empty))
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w179,w181,inputWord4]) .empty .empty) .empty))

def deadLayer6Part13 : CatalogueTree :=
  (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w196])
    (.node (packDead [inputWord0,inputWord1,w126,inputWord2,inputWord3,w189,inputWord4])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4]) .empty .empty)
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w196]) .empty .empty))
    (.node (packDead [w11,w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w194,w196]) .empty .empty) .empty))

def deadLayer6Part14 : CatalogueTree :=
  (.node (packDead [w28,w33,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w24,w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w22,w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w26,w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w28,w53,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,w38,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part15 : CatalogueTree :=
  (.node (packDead [w28,w72,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,w60,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,w56,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,w66,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w60,inputWord0,w88,inputWord1,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,w84,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part16 : CatalogueTree :=
  (.node (packDead [w60,inputWord0,inputWord1,w119,inputWord2,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w106,w118,inputWord2,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,w118,inputWord2,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,w119,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w135,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,w121,inputWord2,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part17 : CatalogueTree :=
  (.node (packDead [w60,inputWord0,inputWord1,inputWord2,w166,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w142,w154,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w154,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w166,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w1,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w0,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part18 : CatalogueTree :=
  (.node (packDead [w6,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w3,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w2,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w4,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w18,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part19 : CatalogueTree :=
  (.node (packDead [w26,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w22,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w19,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w24,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w31,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part20 : CatalogueTree :=
  (.node (packDead [w50,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w41,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w35,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w49,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w51,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part21 : CatalogueTree :=
  (.node (packDead [w58,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w55,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w54,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w56,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w64,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w63,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part22 : CatalogueTree :=
  (.node (packDead [w75,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w69,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w74,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,w81,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w78,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part23 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w108,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w99,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,w84,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w102,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,w113,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w111,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part24 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w118,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w38,inputWord0,w118,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w114,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w53,inputWord0,w118,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w43,inputWord1,w121,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w120,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part25 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w125,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w123,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,w124,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w131,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w127,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part26 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w137,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w135,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w28,inputWord0,inputWord1,w135,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w38,inputWord0,inputWord2,w137,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w144,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w140,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part27 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,w153,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w150,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w148,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,w152,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w56,inputWord0,inputWord1,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w33,inputWord0,inputWord1,w154,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part28 : CatalogueTree :=
  (.node (packDead [w43,inputWord1,inputWord2,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w38,inputWord0,inputWord2,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w119,w154,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,w87,inputWord2,w154,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w56,inputWord1,inputWord2,w154,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part29 : CatalogueTree :=
  (.node (packDead [w28,inputWord0,inputWord1,inputWord2,w185,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w183,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,w165,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w184,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w33,inputWord0,inputWord1,inputWord3,w185,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w119,inputWord2,w185,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer6Part30 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w187,inputWord4,inputWord5])
    (.node (packDead [w38,inputWord0,inputWord2,inputWord3,w185,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w119,inputWord3,w185,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w16,inputWord0,inputWord1,inputWord2,inputWord3,w196,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w195,inputWord5]) .empty .empty) .empty))

def deadLayer6Part31 : CatalogueTree :=
  (.node (packDead [w43,inputWord1,inputWord2,inputWord3,inputWord4,w196,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w121,inputWord2,inputWord3,w196,inputWord5])
    (.node (packDead [inputWord0,w92,inputWord1,inputWord2,inputWord3,w196,inputWord5]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,w196,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w198,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w196,inputWord5]) .empty .empty) .empty))

def deadLayer6Part32 : CatalogueTree :=
  (.node (packDead [w50,w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5,w201])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w200,inputWord5]) .empty .empty)
    (.node (packDead [w28,w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w72,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w53,w60,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer7Part0 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) .empty .empty)
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer7Part1 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,w118,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w56,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5])
    (.node (packDead [w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)
    (.node (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty))
    (.node (packDead [inputWord0,inputWord1,inputWord2,w154,inputWord3,inputWord4,inputWord5])
    (.node (packDead [inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty) .empty))

def deadLayer7Part2 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w196,inputWord5])
    (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4,inputWord5]) .empty .empty) .empty)

def deadLayer8Part0 : CatalogueTree :=
  (.node (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) .empty .empty)

def deadTree : ℕ → CatalogueTree
  | 3 => (.branch (packDead [w41,w72,inputWord0,w92,w119]) deadLayer3Part0 (.branch (packDead [w39,w50,w72,inputWord2,inputWord3]) deadLayer3Part1 deadLayer3Part2))
  | 4 => (.branch (packDead [w30,inputWord0,inputWord1,inputWord2,inputWord4]) (.branch (packDead [inputWord0,inputWord1,w121,w149,inputWord3]) (.branch (packDead [w18,inputWord0,inputWord1,w127,inputWord3]) (.branch (packDead [w71,w72,inputWord1,inputWord2,w166]) deadLayer4Part0 deadLayer4Part1) (.branch (packDead [w66,w72,w93,inputWord2,inputWord3]) deadLayer4Part2 deadLayer4Part3)) (.branch (packDead [w76,inputWord1,inputWord2,w171,w193]) (.branch (packDead [w38,inputWord0,w127,inputWord3,w189]) deadLayer4Part4 deadLayer4Part5) (.branch (packDead [w60,w72,w90,inputWord2,inputWord4]) deadLayer4Part6 deadLayer4Part7))) (.branch (packDead [w28,w72,inputWord0,w92,inputWord1,w119]) (.branch (packDead [w41,inputWord0,inputWord2,w179,inputWord4]) (.branch (packDead [w43,w97,inputWord2,w171,inputWord4]) deadLayer4Part8 deadLayer4Part9) (.branch (packDead [w40,inputWord0,inputWord2,inputWord4,inputWord5]) deadLayer4Part10 deadLayer4Part11)) (.branch (packDead [w11,w50,inputWord0,w92,inputWord2,inputWord3]) (.branch (packDead [w39,w72,inputWord0,w88,inputWord2,inputWord3]) deadLayer4Part12 deadLayer4Part13) (.branch (packDead [w53,w72,w92,w119,inputWord2,inputWord3]) deadLayer4Part14 (.branch (packDead [w50,w72,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer4Part15 deadLayer4Part16)))))
  | 5 => (.branch (packDead [w11,inputWord0,inputWord1,w135,inputWord3,inputWord4]) (.branch (packDead [w72,inputWord0,inputWord1,inputWord2,w142,inputWord4]) (.branch (packDead [inputWord0,w92,inputWord1,inputWord2,w151,inputWord3]) (.branch (packDead [w11,inputWord0,w88,w92,inputWord2,inputWord3]) (.branch (packDead [w16,w28,w72,inputWord0,inputWord1,inputWord2]) deadLayer5Part0 (.branch (packDead [w11,w16,w38,inputWord0,inputWord2,inputWord3]) deadLayer5Part1 deadLayer5Part2)) (.branch (packDead [w16,w72,inputWord0,inputWord1,inputWord2,inputWord3]) deadLayer5Part3 (.branch (packDead [w72,inputWord0,inputWord1,w111,inputWord2,inputWord3]) deadLayer5Part4 deadLayer5Part5))) (.branch (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w193]) (.branch (packDead [inputWord0,w92,inputWord1,inputWord2,inputWord3,w178]) deadLayer5Part6 (.branch (packDead [w11,inputWord0,inputWord1,inputWord2,inputWord3,w191]) deadLayer5Part7 deadLayer5Part8)) (.branch (packDead [w28,inputWord0,w83,inputWord1,inputWord2,inputWord4]) (.branch (packDead [w28,w53,w72,inputWord1,inputWord2,inputWord4]) deadLayer5Part9 deadLayer5Part10) (.branch (packDead [w28,inputWord0,inputWord1,w115,inputWord2,inputWord4]) deadLayer5Part11 deadLayer5Part12)))) (.branch (packDead [w72,w74,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w3,w45,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w156,w159,inputWord4]) deadLayer5Part13 (.branch (packDead [inputWord0,w97,inputWord1,inputWord2,w171,inputWord4]) deadLayer5Part14 deadLayer5Part15)) (.branch (packDead [w61,w63,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part16 (.branch (packDead [w50,w72,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part17 deadLayer5Part18))) (.branch (packDead [w3,w78,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w10,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part19 (.branch (packDead [w21,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part20 deadLayer5Part21)) (.branch (packDead [w38,inputWord0,w115,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w4,inputWord0,w98,inputWord2,inputWord3,inputWord4]) deadLayer5Part22 deadLayer5Part23) (.branch (packDead [w52,inputWord0,w117,inputWord2,inputWord3,inputWord4]) deadLayer5Part24 deadLayer5Part25))))) (.branch (packDead [w24,inputWord0,inputWord1,w135,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w182,inputWord4]) (.branch (packDead [w43,inputWord1,inputWord2,w159,inputWord3,inputWord4]) (.branch (packDead [inputWord0,w87,inputWord2,w151,inputWord3,inputWord4]) deadLayer5Part26 (.branch (packDead [w11,w56,inputWord1,w154,inputWord3,inputWord4]) deadLayer5Part27 deadLayer5Part28)) (.branch (packDead [w72,inputWord0,w85,w162,inputWord3,inputWord4]) deadLayer5Part29 (.branch (packDead [w63,inputWord1,inputWord2,inputWord3,w179,inputWord4]) deadLayer5Part30 deadLayer5Part31))) (.branch (packDead [w19,inputWord0,w88,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w43,inputWord1,inputWord2,inputWord3,inputWord4,w194]) deadLayer5Part32 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w197]) deadLayer5Part33 deadLayer5Part34)) (.branch (packDead [w32,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w28,inputWord0,w97,inputWord2,inputWord4,inputWord5]) deadLayer5Part35 deadLayer5Part36) (.branch (packDead [w60,inputWord1,w108,inputWord2,inputWord4,inputWord5]) deadLayer5Part37 deadLayer5Part38)))) (.branch (packDead [inputWord0,w85,w140,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w142,inputWord4,inputWord5]) deadLayer5Part39 (.branch (packDead [w71,inputWord1,inputWord2,w166,inputWord4,inputWord5]) deadLayer5Part40 deadLayer5Part41)) (.branch (packDead [w48,w118,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer5Part42 (.branch (packDead [inputWord0,inputWord1,w133,inputWord3,inputWord4,inputWord5]) deadLayer5Part43 deadLayer5Part44))) (.branch (packDead [w60,w72,inputWord0,w88,inputWord1,inputWord2,inputWord4]) (.branch (packDead [w38,inputWord0,w119,w185,inputWord4,inputWord5]) deadLayer5Part45 (.branch (packDead [w16,w72,inputWord0,w88,inputWord1,inputWord2,inputWord3]) deadLayer5Part46 deadLayer5Part47)) (.branch (packDead [w45,inputWord0,w88,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w11,w50,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer5Part48 deadLayer5Part49) (.branch (packDead [w41,w60,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer5Part50 deadLayer5Part51))))))
  | 6 => (.branch (packDead [w28,inputWord0,inputWord1,w118,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w72,inputWord0,w85,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w53,w118,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w115,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w43,w72,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part0 deadLayer6Part1) (.branch (packDead [w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer6Part2 deadLayer6Part3)) (.branch (packDead [w11,w56,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w4,w11,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part4 deadLayer6Part5) (.branch (packDead [w52,w72,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part6 deadLayer6Part7))) (.branch (packDead [inputWord0,inputWord1,inputWord2,w159,w162,inputWord3,inputWord4]) (.branch (packDead [w11,inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4]) (.branch (packDead [w72,inputWord0,w95,inputWord1,inputWord2,inputWord3,inputWord4]) deadLayer6Part8 deadLayer6Part9) (.branch (packDead [w72,inputWord0,inputWord1,inputWord2,w153,inputWord3,inputWord4]) deadLayer6Part10 deadLayer6Part11)) (.branch (packDead [w22,w28,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) (.branch (packDead [w72,inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4]) deadLayer6Part12 deadLayer6Part13) (.branch (packDead [w28,w56,inputWord0,inputWord1,inputWord2,inputWord4,inputWord5]) deadLayer6Part14 deadLayer6Part15)))) (.branch (packDead [inputWord0,inputWord1,w114,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w35,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w2,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w28,inputWord0,inputWord1,inputWord2,w154,inputWord4,inputWord5]) deadLayer6Part16 deadLayer6Part17) (.branch (packDead [w19,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part18 deadLayer6Part19)) (.branch (packDead [w69,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w54,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part20 deadLayer6Part21) (.branch (packDead [inputWord0,w84,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part22 deadLayer6Part23))) (.branch (packDead [inputWord0,inputWord1,w119,w154,inputWord3,inputWord4,inputWord5]) (.branch (packDead [w28,inputWord0,inputWord1,w135,inputWord3,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,w121,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer6Part24 deadLayer6Part25) (.branch (packDead [inputWord0,inputWord1,inputWord2,w148,inputWord3,inputWord4,inputWord5]) deadLayer6Part26 deadLayer6Part27)) (.branch (packDead [inputWord0,inputWord1,w119,inputWord3,w185,inputWord4,inputWord5]) (.branch (packDead [inputWord0,inputWord1,inputWord2,w165,inputWord3,inputWord4,inputWord5]) deadLayer6Part28 deadLayer6Part29) (.branch (packDead [inputWord0,w92,inputWord1,inputWord2,inputWord3,w196,inputWord5]) deadLayer6Part30 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,w200,inputWord5]) deadLayer6Part31 deadLayer6Part32))))))
  | 7 => (.branch (packDead [w53,inputWord0,inputWord1,inputWord2,inputWord3,inputWord4,inputWord5]) deadLayer7Part0 (.branch (packDead [inputWord0,inputWord1,inputWord2,inputWord3,w185,inputWord4,inputWord5]) deadLayer7Part1 deadLayer7Part2))
  | 8 => deadLayer8Part0
  | _ => .empty

def dead (remaining : ℕ) : Array ℕ :=
  (deadTree remaining).entries.toArray

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private def required (direction : ℕ × Word) : Word :=
  need hamilton direction ||| need triangle direction

private theorem input_directions : directions.all (fun d =>
    (difference d.1 d.2 &&& required d) == required d) = true := by decide +kernel

private theorem combined_keeps_bit (stride i : ℕ) (ws : List Word) (w : Word) (member : w ∈ ws)
    (bit : (difference stride w).getLsbD i = true) :
    (combinedDifference stride ws).getLsbD i = true := by
  induction ws with
  | nil => simp at member
  | cons v vs ih =>
    rw [combinedDifference, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases List.mem_cons.mp member with same | tail
    · exact Or.inl (same ▸ bit)
    · exact Or.inr (ih tail)

private theorem direct_input_covers (ws : List Word) (d : ℕ × Word) (hd : d ∈ directions)
    (present : d.2 ∈ ws) : remainingNeed d.1 (required d) ws = 0#64 := by
  rw [remainingNeed_eq, word_mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases r : (required d).getLsbD i
  · simp
  · have same := beq_iff_eq.mp (List.all_eq_true.mp input_directions d hd)
    have bit : (difference d.1 d.2).getLsbD i = true := by
      simpa only [BitVec.getLsbD_and, r, Bool.and_true] using
        congrArg (fun w : Word => w.getLsbD i) same
    rw [combined_keeps_bit d.1 i ws d.2 present bit]
    rfl

def coverageWithInputs (ws : List Word) : Bool := directions.all fun d =>
  ws.contains d.2 || (remainingNeed d.1 (required d) ws == 0#64)

theorem coverageWithInputs_eq (ws : List Word) : coverageWithInputs ws = fastCoverage ws := by
  unfold coverageWithInputs fastCoverage
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro yes d hd
    change (remainingNeed d.1 (required d) ws == 0#64) = true
    by_cases h : d.2 ∈ ws
    · exact beq_iff_eq.mpr (direct_input_covers ws d hd h)
    · have no : ws.contains d.2 = false := by simpa using h
      simpa only [no, Bool.false_or] using yes d hd
  · intro yes d hd
    rw [Bool.or_eq_true]
    exact Or.inr (yes d hd)

def aloneFast (ws : List Word) (w target : Word) : Bool :=
  let other := ws.filter (· != w)
  directions.any fun d => remainingNeed d.1 (need target d) other != 0#64

theorem aloneFast_eq (ws : List Word) (w target : Word) : aloneFast ws w target = aloneFor ws w target := by
  unfold aloneFast aloneFor
  dsimp only
  congr 1
  funext d
  rw [remainingNeed_eq]
  rfl

def pruneWithInputs (remaining : ℕ) (ws : List Word) : Bool :=
  (decide (remaining + 2 < ws.length)) ||
  (decide (remaining < missingCount ws)) || !coverageWithInputs ws ||
  (ws.length == remaining + 2 && ws.any fun w => aloneFast ws w hamilton && aloneFast ws w triangle)

theorem pruneWithInputs_eq (remaining : ℕ) (ws : List Word) :
    pruneWithInputs remaining ws = fastPrune remaining ws := by
  simp only [pruneWithInputs, fastPrune, coverageWithInputs_eq, aloneFast_eq]

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

private inductive CoordinateSwap where
  | c13 | c24 | c01 | c45 | c03 | c25

private def CoordinateSwap.masks : CoordinateSwap → Nat × Word × Word × Word
  | .c13 => (6, 0xcc33cc33cc33cc33, 0x00cc00cc00cc00cc, 0x3300330033003300)
  | .c24 => (12, 0xf0f00f0ff0f00f0f, 0x0000f0f00000f0f0, 0x0f0f00000f0f0000)
  | .c01 => (1, 0x9999999999999999, 0x2222222222222222, 0x4444444444444444)
  | .c45 => (16, 0xffff00000000ffff, 0x00000000ffff0000, 0x0000ffff00000000)
  | .c03 => (7, 0xaa55aa55aa55aa55, 0x00aa00aa00aa00aa, 0x5500550055005500)
  | .c25 => (28, 0xf0f0f0f00f0f0f0f, 0x00000000f0f0f0f0, 0x0f0f0f0f00000000)

private def CoordinateSwap.shift (s : CoordinateSwap) : Nat := s.masks.1
private def CoordinateSwap.stay (s : CoordinateSwap) : Word := s.masks.2.1
private def CoordinateSwap.low (s : CoordinateSwap) : Word := s.masks.2.2.1
private def CoordinateSwap.high (s : CoordinateSwap) : Word := s.masks.2.2.2

private def CoordinateSwap.apply (s : CoordinateSwap) (w : Word) : Word :=
  (w &&& s.stay) ||| ((w <<< s.shift) &&& s.high) ||| ((w >>> s.shift) &&& s.low)

private def CoordinateSwap.source (s : CoordinateSwap) (i : Nat) : Nat :=
  if s.stay.getLsbD i then i else if s.high.getLsbD i then i - s.shift else s.shift + i

private theorem CoordinateSwap.source_laws (s : CoordinateSwap) :
    ∀ i : Fin 64, s.source i < 64 ∧ s.source (s.source i) = i.val := by
  cases s <;> decide +kernel

private theorem CoordinateSwap.mask_laws (s : CoordinateSwap) : ∀ i : Fin 64,
    (s.stay.getLsbD i = true ∧ s.high.getLsbD i = false ∧ s.low.getLsbD i = false) ∨
    (s.stay.getLsbD i = false ∧ s.high.getLsbD i = true ∧ s.low.getLsbD i = false ∧ ¬ i.val < s.shift) ∨
    (s.stay.getLsbD i = false ∧ s.high.getLsbD i = false ∧ s.low.getLsbD i = true) := by
  cases s <;> decide +kernel

private theorem CoordinateSwap.bits (s : CoordinateSwap) (w : Word) (i : Nat) (bound : i < 64) :
    (s.apply w).getLsbD i = w.getLsbD (s.source i) := by
  have masks := s.mask_laws ⟨i, bound⟩
  rcases masks with ⟨stay, high, low⟩ | ⟨stay, high, low, shift⟩ | ⟨stay, high, low⟩
  · simp only [CoordinateSwap.apply, CoordinateSwap.source, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, stay, high, low, bound, Bool.and_true,
      Bool.and_false, Bool.or_false, ite_true]
  · simp only [CoordinateSwap.apply, CoordinateSwap.source, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, stay, high, low, bound, shift, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and, decide_true, decide_false,
      Bool.not_false, ite_eq_right Bool.false_ne_true, ite_true]
  · simp only [CoordinateSwap.apply, CoordinateSwap.source, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, stay, high, low, bound, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.false_or, ite_eq_right Bool.false_ne_true]

private theorem CoordinateSwap.involutive (s : CoordinateSwap) : Function.Involutive s.apply := by
  intro w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ⟨bound, eq⟩ := s.source_laws ⟨i, hi⟩
  rw [s.bits _ i hi, s.bits _ _ bound, eq]

private theorem CoordinateSwap.mapMeet (s : CoordinateSwap) (a b : Word) :
    s.apply (a &&& b) = s.apply a &&& s.apply b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [s.bits _ i hi, BitVec.getLsbD_and, BitVec.getLsbD_and, s.bits _ i hi, s.bits _ i hi]

private theorem CoordinateSwap.mapJoin (s : CoordinateSwap) (a b : Word) :
    s.apply (a ||| b) = s.apply a ||| s.apply b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [s.bits _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_or, s.bits _ i hi, s.bits _ i hi]

private theorem CoordinateSwap.mapInv (s : CoordinateSwap) (a : Word) :
    s.apply (~~~a) = ~~~s.apply a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsource := (s.source_laws ⟨i, hi⟩).1
  rw [s.bits _ i hi, BitVec.getLsbD_not, BitVec.getLsbD_not, s.bits _ i hi]
  simp only [hsource, hi, decide_true, Bool.true_and]

inductive Symmetry where
  | identity | swap01 | swap12 | swap02 | cycle012 | cycle021

private def Symmetry.coordinates : Symmetry → List CoordinateSwap
  | .identity => []
  | .swap01 => [.c13, .c24]
  | .swap12 => [.c01, .c45]
  | .swap02 => [.c03, .c25]
  | .cycle012 => [.c13, .c24, .c01, .c45]
  | .cycle021 => [.c01, .c45, .c13, .c24]

private def applyCoordinates : List CoordinateSwap → Word → Word
  | [], w => w
  | s :: ss, w => s.apply (applyCoordinates ss w)

def Symmetry.apply (s : Symmetry) (w : Word) : Word := applyCoordinates s.coordinates w

def otherSymmetries : List Symmetry := [.swap01, .swap12, .cycle012, .cycle021, .swap02]

private theorem applyCoordinates_injective (ss : List CoordinateSwap) : Function.Injective (applyCoordinates ss) := by
  induction ss with
  | nil => exact fun _ _ h => h
  | cons s rest ih => exact s.involutive.injective.comp ih

theorem Symmetry.injective (s : Symmetry) : Function.Injective s.apply :=
  applyCoordinates_injective s.coordinates

private theorem coordinates_meet (ss : List CoordinateSwap) (a b : Word) :
    applyCoordinates ss (a &&& b) = applyCoordinates ss a &&& applyCoordinates ss b := by
  induction ss with
  | nil => rfl
  | cons s rest ih => simp only [applyCoordinates, ih, s.mapMeet]

private theorem coordinates_join (ss : List CoordinateSwap) (a b : Word) :
    applyCoordinates ss (a ||| b) = applyCoordinates ss a ||| applyCoordinates ss b := by
  induction ss with
  | nil => rfl
  | cons s rest ih => simp only [applyCoordinates, ih, s.mapJoin]

private theorem coordinates_inv (ss : List CoordinateSwap) (a : Word) :
    applyCoordinates ss (~~~a) = ~~~(applyCoordinates ss a) := by
  induction ss with
  | nil => rfl
  | cons s rest ih => simp only [applyCoordinates, ih, s.mapInv]

theorem Symmetry.apply_zero (s : Symmetry) : s.apply 0 = 0 := by cases s <;> decide +kernel
theorem Symmetry.apply_allOnes (s : Symmetry) : s.apply allOnes = allOnes := by cases s <;> decide +kernel
theorem Symmetry.apply_hamilton (s : Symmetry) : s.apply hamilton = hamilton := by cases s <;> decide +kernel
theorem Symmetry.apply_triangle (s : Symmetry) : s.apply triangle = triangle := by cases s <;> decide +kernel

private def Symmetry.mapOp (s : Symmetry) : Op → Op
  | .inv a => .inv (s.apply a)
  | .meet a b => .meet (s.apply a) (s.apply b)
  | .join a b => .join (s.apply a) (s.apply b)

private theorem Symmetry.mapOp_parents (s : Symmetry) (op : Op) :
    (s.mapOp op).parents = op.parents.image s.apply := by
  cases op <;> simp [Symmetry.mapOp, Op.parents]

private theorem Symmetry.mapOp_result (s : Symmetry) (op : Op) :
    (s.mapOp op).result = s.apply op.result := by
  cases op <;> simp only [Symmetry.mapOp, Op.result, Symmetry.apply, coordinates_inv, coordinates_meet,
    coordinates_join]

theorem Symmetry.image_goals (s : Symmetry) : goals.image s.apply = goals := by
  simp [goals, s.apply_hamilton, s.apply_triangle]

theorem Symmetry.mapTrace (s : Symmetry) {r : Nat} {ws : Finset Word} (trace : Trace r ws) :
    Trace r (ws.image s.apply) := by
  induction trace with
  | done => rw [s.image_goals]; exact Trace.done
  | @step r before op available fresh notZero notOnes removed removes keeps rest ih =>
    refine Trace.step (s.mapOp op) ?_ ?_ ?_ ?_ (removed.image s.apply) ?_ ?_ ?_
    · rw [s.mapOp_parents]
      exact Finset.image_subset_image available
    · rw [s.mapOp_result]
      intro h
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp h
      exact fresh (s.injective eq ▸ hw)
    · rw [s.mapOp_result, ← s.apply_zero]
      exact fun h => notZero (s.injective h)
    · rw [s.mapOp_result, ← s.apply_allOnes]
      exact fun h => notOnes (s.injective h)
    · rw [s.mapOp_parents]
      exact Finset.image_subset_image removes
    · rw [← s.image_goals]
      exact (Finset.disjoint_image s.injective).2 keeps
    · simpa only [Finset.image_insert, Finset.image_sdiff _ _ s.injective, s.mapOp_result] using ih

end Geometry.Frontier

namespace Geometry.Frontier

open Geometry.RawEight

def operations (ws : List Word) : List Op :=
  ws.flatMap fun a => .inv a :: ws.flatMap fun b =>
    if a.toNat ≤ b.toNat then [.meet a b, .join a b] else []

private def dropSets : Op → List (Finset Word)
  | .inv w => [∅, {w}]
  | .meet a b | .join a b => [∅, {a}, {b}, {a, b}]

def dropOptions : Op → List (List Word)
  | .inv w => [[], [w]]
  | .meet a b | .join a b => [[], [a], [b], [a, b]]

def insertSorted (w : Word) : List Word → List Word
  | [] => [w]
  | a :: r => if w.toNat ≤ a.toNat then w :: a :: r else a :: insertSorted w r

def keeps (removed : List Word) : Bool :=
  removed.all fun w => decide (w ≠ hamilton ∧ w ≠ triangle)

def children (remainingChild : ℕ) (ws : List Word) : List (List Word) :=
  (operations ws).flatMap fun op =>
    if op.result ∈ ws ∨ op.result = 0 ∨ op.result = allOnes then []
    else (dropOptions op).filterMap fun removed =>
      if keeps removed && decide (ws.length ≤ remainingChild + 1 + removed.length) then
        some (insertSorted op.result (ws.filter fun w => !removed.contains w))
      else none

private theorem mem_insertSorted (x w : Word) (ws : List Word) :
    x ∈ insertSorted w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    by_cases le : w.toNat ≤ a.toNat
    · simp [insertSorted, le]
    · simp [insertSorted, le, ih, or_left_comm]

private theorem insertSorted_nodup (w : Word) (ws : List Word)
    (nodup : ws.Nodup) (fresh : w ∉ ws) : (insertSorted w ws).Nodup := by
  induction ws with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    rcases List.nodup_cons.mp nodup with ⟨notA, tail⟩
    have h : w ≠ a ∧ w ∉ rest := by simpa using fresh
    by_cases le : w.toNat ≤ a.toNat
    · simpa [insertSorted, le, fresh] using nodup
    · have newNotA : a ∉ insertSorted w rest := by
        rw [mem_insertSorted]
        simp [Ne.symm h.1, notA]
      simpa [insertSorted, le, newNotA] using ih tail h.2

private theorem op_mem {ws : List Word} {op : Op} (available : op.parents ⊆ ws.toFinset) :
    ∃ chosen ∈ operations ws, chosen.parents = op.parents ∧ chosen.result = op.result := by
  cases op with
  | inv a =>
    exact ⟨.inv a, List.mem_flatMap.mpr
      ⟨a, by simpa using available (by simp [Op.parents]), by simp⟩, rfl, rfl⟩
  | meet a b =>
    have ha : a ∈ ws := by simpa using available (by simp [Op.parents])
    have hb : b ∈ ws := by simpa using available (by simp [Op.parents])
    by_cases le : a.toNat ≤ b.toNat
    · exact ⟨.meet a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, hb, by simp [le]⟩)⟩, rfl, rfl⟩
    · have reverse : b.toNat ≤ a.toNat := by omega
      exact ⟨.meet b a, List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, by simp [reverse]⟩)⟩,
        Finset.pair_comm _ _, BitVec.and_comm _ _⟩
  | join a b =>
    have ha : a ∈ ws := by simpa using available (by simp [Op.parents])
    have hb : b ∈ ws := by simpa using available (by simp [Op.parents])
    by_cases le : a.toNat ≤ b.toNat
    · exact ⟨.join a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, hb, by simp [le]⟩)⟩, rfl, rfl⟩
    · have reverse : b.toNat ≤ a.toNat := by omega
      exact ⟨.join b a, List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, by simp [reverse]⟩)⟩,
        Finset.pair_comm _ _, BitVec.or_comm _ _⟩

private theorem empty_or_single {removed : Finset Word} {a : Word}
    (h : removed ⊆ {a}) : removed = ∅ ∨ removed = {a} := by
  by_cases ha : a ∈ removed
  · exact Or.inr (Finset.Subset.antisymm h (by simpa using ha))
  · apply Or.inl
    ext x
    constructor
    · intro hx
      have eq : x = a := by simpa using h hx
      exact (ha (eq ▸ hx)).elim
    · simp

private theorem pair_options {removed : Finset Word} {a b : Word}
    (h : removed ⊆ {a, b}) : removed ∈ ([∅, {a}, {b}, {a, b}] : List (Finset Word)) := by
  by_cases ha : a ∈ removed
  · by_cases hb : b ∈ removed
    · have eq : removed = {a, b} := by
        apply Finset.Subset.antisymm h
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · have eq : x = b := by simpa using hx
          simpa [eq] using hb
      simp [eq]
    · have eq : removed = {a} := by
        apply Finset.Subset.antisymm ?_ (by simpa using ha)
        intro x hx
        have e : x = a ∨ x = b := by simpa using h hx
        exact Finset.mem_singleton.mpr (e.resolve_right (fun eq => hb (eq ▸ hx)))
      simp [eq]
  · have single : removed ⊆ {b} := by
      intro x hx
      have e : x = a ∨ x = b := by simpa using h hx
      exact Finset.mem_singleton.mpr (e.resolve_left (fun eq => ha (eq ▸ hx)))
    rcases empty_or_single single with eq | eq <;> simp [eq]

private theorem drop_mem {op : Op} {removed : Finset Word} (removes : removed ⊆ op.parents) :
    removed ∈ dropSets op := by
  cases op with
  | inv a =>
    rcases empty_or_single (a := a) removes with eq | eq <;> simp [dropSets, eq]
  | meet a b => exact pair_options removes
  | join a b => exact pair_options removes

private theorem raw_drops (op : Op) : (dropOptions op).map List.toFinset = dropSets op := by
  cases op <;> simp [dropOptions, dropSets]

private theorem child_mem {remainingChild : ℕ} {ws : List Word} {op : Op} (wsNodup : ws.Nodup)
    (available : op.parents ⊆ ws.toFinset)
    (fresh : op.result ∉ ws.toFinset) (notZero : op.result ≠ 0) (notOnes : op.result ≠ allOnes)
    {removed : Finset Word} (removes : removed ⊆ op.parents) (goalGuard : Disjoint removed goals)
    (capacity : (insert op.result (ws.toFinset \ removed)).card ≤ remainingChild + 2) :
    ∃ next ∈ children remainingChild ws, next.toFinset = insert op.result (ws.toFinset \ removed) := by
  obtain ⟨chosen, inOps, sameParents, sameResult⟩ := op_mem available
  have covered : removed ⊆ chosen.parents := by rwa [sameParents]
  have listed := drop_mem covered
  rw [← raw_drops] at listed
  obtain ⟨discard, listMem, removedEq⟩ := List.mem_map.mp listed
  have guard : keeps discard = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have discardMem : w ∈ removed := removedEq ▸ List.mem_toFinset.mpr hw
    have disj := Finset.disjoint_left.mp goalGuard discardMem
    simpa [goals, not_or] using disj
  have validDrop : ws.length ≤ remainingChild + 1 + discard.length := by
    rw [Finset.card_insert_of_notMem (fun h => fresh (Finset.mem_sdiff.mp h).1)] at capacity
    have balance := Finset.card_sdiff_add_card_eq_card (removes.trans available)
    rw [List.toFinset_card_of_nodup wsNodup] at balance
    have discardCapacity := List.toFinset_card_le discard
    rw [removedEq] at discardCapacity
    omega
  let next := insertSorted op.result (ws.filter fun w => !discard.contains w)
  refine ⟨next, ?_, ?_⟩
  · unfold children
    apply List.mem_flatMap.mpr
    refine ⟨chosen, inOps, ?_⟩
    rw [sameResult]
    have notListed : op.result ∉ ws := by simpa using fresh
    simp only [notListed, notZero, notOnes, or_self, ite_false]
    apply List.mem_filterMap.mpr
    exact ⟨discard, listMem, by simp [guard, validDrop, next]⟩
  · ext w
    simp [next, mem_insertSorted, ← removedEq]

private theorem child_nodup {remainingChild : ℕ} {ws child : List Word} (oldNodup : ws.Nodup)
    (h : child ∈ children remainingChild ws) : child.Nodup := by
  unfold children at h
  obtain ⟨op, _, hn⟩ := List.mem_flatMap.mp h
  split at hn
  · simp at hn
  · rename_i guard
    obtain ⟨removed, _, someEq⟩ := List.mem_filterMap.mp hn
    by_cases permit : (keeps removed && decide (ws.length ≤ remainingChild + 1 + removed.length)) = true
    · simp only [permit, ite_true, Option.some.injEq] at someEq
      subst child
      apply insertSorted_nodup _ _ (oldNodup.filter _)
      intro h
      exact guard (Or.inl (List.mem_filter.mp h).1)
    · simp [permit] at someEq

def packed : List Word → ℕ
  | [] => 0
  | w :: ws => w.toNat + 2^64 * (packed ws + 1)

def unpack : ℕ → ℕ → List Word
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else
      BitVec.ofNat 64 (n % 2^64) :: unpack fuel (n / 2^64 - 1)

theorem unpack_packed (ws : List Word) (fuel : ℕ) (enough : ws.length ≤ fuel) :
    unpack fuel (packed ws) = ws := by
  induction ws generalizing fuel with
  | nil => cases fuel <;> simp [unpack, packed]
  | cons w ws ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have bitSmall : w.toNat < 2^64 := w.isLt
      have nz : w.toNat + 2^64 * (packed ws + 1) ≠ 0 := by omega
      have quotient : (w.toNat + 2^64 * (packed ws + 1)) / 2^64 = packed ws + 1 := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt bitSmall, zero_add]
      have residue : (w.toNat + 2^64 * (packed ws + 1)) % 2^64 = w.toNat := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bitSmall]
      have word : BitVec.ofNat 64 w.toNat = w := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bitSmall]
      simp only [packed, unpack, ite_eq_right nz, quotient, residue, Nat.add_sub_cancel, word]
      rw [ih fuel (by simpa using enough)]

private def sortWords (ws : List Word) : List Word :=
  ws.foldr insertSorted []

private theorem mem_sortWords (w : Word) (ws : List Word) :
    w ∈ sortWords ws ↔ w ∈ ws := by
  induction ws with
  | nil => rfl
  | cons a tail ih =>
      change w ∈ insertSorted a (sortWords tail) ↔ _
      rw [mem_insertSorted, ih, List.mem_cons]

private theorem sortWords_nodup (ws : List Word) (nd : ws.Nodup) :
    (sortWords ws).Nodup := by
  induction ws with
  | nil => simp [sortWords]
  | cons a tail ih =>
    obtain ⟨noMem,tailDistinct⟩ := List.nodup_cons.mp nd
    change (insertSorted a (sortWords tail)).Nodup
    exact insertSorted_nodup a _ (ih tailDistinct) (fun m => noMem ((mem_sortWords a tail).mp m))

private def orbitLookup (r : ℕ) (ws : List Word) : Bool :=
  let tree := deadTree r
  tree.contains (packed ws) || otherSymmetries.any fun σ =>
    tree.contains (packed (sortWords (ws.map σ.apply)))

private theorem orbitLookup_sound {r : ℕ} {ws : List Word} (distinct : ws.Nodup)
    (trace : Trace r ws.toFinset) (hit : orbitLookup r ws = true) :
    ∃ rep : List Word, packed rep ∈ dead r ∧ rep.Nodup ∧ Trace r rep.toFinset := by
  rw [orbitLookup, Bool.or_eq_true] at hit
  rcases hit with direct | rotated
  · exact ⟨ws, by simpa [dead] using CatalogueTree.contains_sound direct, distinct, trace⟩
  · obtain ⟨σ, _, found⟩ := List.any_eq_true.mp rotated
    let rep := sortWords (ws.map σ.apply)
    have repr : rep.toFinset = ws.toFinset.image σ.apply := by
      ext w
      simp only [List.mem_toFinset, rep, mem_sortWords, List.mem_map, Finset.mem_image]
    exact ⟨rep, by simpa [dead, rep] using CatalogueTree.contains_sound found,
      sortWords_nodup _ (distinct.map σ.injective), repr.symm ▸ σ.mapTrace trace⟩

def blocked (remaining : ℕ) (ws : List Word) : Bool :=
  if remaining ≤ 2 then pruneWithInputs remaining ws || !fastTerminal remaining ws
  else pruneWithInputs remaining ws || orbitLookup remaining ws

def validates (remaining key : ℕ) : Bool :=
  let ws := unpack 12 key
  (children (remaining - 1) ws).all (blocked (remaining - 1))

theorem blocked_sound (checked : ∀ r ≤ 8, ∀ key ∈ dead r, validates r key = true)
    {remaining : ℕ} (bound : remaining ≤ 8) {ws : List Word} (nodup : ws.Nodup)
    (trace : Trace remaining ws.toFinset) : blocked remaining ws = false := by
  induction remaining using Nat.strong_induction_on generalizing ws with
  | ind remaining ih =>
    by_cases small : remaining ≤ 2
    · simp [blocked, small, pruneWithInputs_eq, fastPrune_eq, prune_sound nodup trace,
        fastTerminal_complete remaining ws trace]
    · have notPruned : pruneWithInputs remaining ws = false := by
        rw [pruneWithInputs_eq, fastPrune_eq]
        exact prune_sound nodup trace
      simp only [blocked, small, ite_false, notPruned, Bool.false_or]
      cases result : orbitLookup remaining ws
      · rfl
      · obtain ⟨rep, found, distinct, repTrace⟩ := orbitLookup_sound nodup trace result
        have enough : rep.length ≤ 12 := by
          have cap := trace_capacity repTrace
          rw [List.toFinset_card_of_nodup distinct] at cap
          omega
        have check := checked remaining bound (packed rep) found
        simp only [validates, unpack_packed rep 12 enough] at check
        cases remaining with
        | zero => omega
        | succ r =>
          cases repTrace with
          | step op available fresh notZero notOnes removed removes keeps tail =>
            obtain ⟨next, member, eq⟩ := child_mem distinct available fresh notZero notOnes
              removes keeps (trace_capacity tail)
            have nextTrace : Trace r next.toFinset := eq.symm ▸ tail
            simp only [Nat.add_sub_cancel] at check
            have good := List.all_eq_true.mp check next member
            have bad := ih r (by omega) (by omega) (child_nodup distinct member) nextTrace
            rw [bad] at good
            exact (Bool.false_ne_true good).elim

def orderedInputs : List Word := RawEight.initial.drop 2

def initialBlocked (remaining : ℕ) : Bool :=
  blocked remaining orderedInputs

theorem no_trace_of_checks (checked : ∀ r ≤ 8, ∀ key ∈ dead r, validates r key = true)
    (initialChecked : ∀ r ≤ 8, initialBlocked r = true)
    (remaining : ℕ) (bound : remaining ≤ 8) (live : Finset Word)
    (subset : live ⊆ initialValues) (trace : Trace remaining live) : False := by
  have liveEq := trace_requires_all_inputs subset trace
  have start : Trace remaining orderedInputs.toFinset := by
    change Trace remaining initialValues
    rw [← liveEq]
    exact trace
  have orderedDistinct : orderedInputs.Nodup := by decide +kernel
  have reject := blocked_sound checked bound orderedDistinct start
  have initial := initialChecked remaining bound
  unfold initialBlocked at initial
  rw [reject] at initial
  exact Bool.false_ne_true initial

end Geometry.Frontier

namespace Geometry.Frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part0 : deadLayer3Part0.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part1 : deadLayer3Part1.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer3Part2 : deadLayer3Part2.all (validates 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part0 : deadLayer4Part0.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part1 : deadLayer4Part1.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part2 : deadLayer4Part2.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part3 : deadLayer4Part3.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part4 : deadLayer4Part4.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part5 : deadLayer4Part5.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part6 : deadLayer4Part6.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part7 : deadLayer4Part7.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part8 : deadLayer4Part8.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part9 : deadLayer4Part9.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part10 : deadLayer4Part10.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part11 : deadLayer4Part11.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part12 : deadLayer4Part12.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part13 : deadLayer4Part13.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part14 : deadLayer4Part14.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part15 : deadLayer4Part15.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer4Part16 : deadLayer4Part16.all (validates 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part0 : deadLayer5Part0.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part1 : deadLayer5Part1.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part2 : deadLayer5Part2.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part3 : deadLayer5Part3.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part4 : deadLayer5Part4.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part5 : deadLayer5Part5.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part6 : deadLayer5Part6.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part7 : deadLayer5Part7.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part8 : deadLayer5Part8.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part9 : deadLayer5Part9.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part10 : deadLayer5Part10.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part11 : deadLayer5Part11.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part12 : deadLayer5Part12.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part13 : deadLayer5Part13.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part14 : deadLayer5Part14.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part15 : deadLayer5Part15.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part16 : deadLayer5Part16.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part17 : deadLayer5Part17.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part18 : deadLayer5Part18.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part19 : deadLayer5Part19.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part20 : deadLayer5Part20.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part21 : deadLayer5Part21.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part22 : deadLayer5Part22.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part23 : deadLayer5Part23.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part24 : deadLayer5Part24.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part25 : deadLayer5Part25.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part26 : deadLayer5Part26.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part27 : deadLayer5Part27.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part28 : deadLayer5Part28.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part29 : deadLayer5Part29.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part30 : deadLayer5Part30.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part31 : deadLayer5Part31.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part32 : deadLayer5Part32.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part33 : deadLayer5Part33.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part34 : deadLayer5Part34.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part35 : deadLayer5Part35.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part36 : deadLayer5Part36.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part37 : deadLayer5Part37.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part38 : deadLayer5Part38.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part39 : deadLayer5Part39.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part40 : deadLayer5Part40.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part41 : deadLayer5Part41.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part42 : deadLayer5Part42.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part43 : deadLayer5Part43.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part44 : deadLayer5Part44.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part45 : deadLayer5Part45.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part46 : deadLayer5Part46.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part47 : deadLayer5Part47.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part48 : deadLayer5Part48.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part49 : deadLayer5Part49.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part50 : deadLayer5Part50.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer5Part51 : deadLayer5Part51.all (validates 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part0 : deadLayer6Part0.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part1 : deadLayer6Part1.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part2 : deadLayer6Part2.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part3 : deadLayer6Part3.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part4 : deadLayer6Part4.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part5 : deadLayer6Part5.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part6 : deadLayer6Part6.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part7 : deadLayer6Part7.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part8 : deadLayer6Part8.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part9 : deadLayer6Part9.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part10 : deadLayer6Part10.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part11 : deadLayer6Part11.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part12 : deadLayer6Part12.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part13 : deadLayer6Part13.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part14 : deadLayer6Part14.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part15 : deadLayer6Part15.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part16 : deadLayer6Part16.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part17 : deadLayer6Part17.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part18 : deadLayer6Part18.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part19 : deadLayer6Part19.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part20 : deadLayer6Part20.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part21 : deadLayer6Part21.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part22 : deadLayer6Part22.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part23 : deadLayer6Part23.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part24 : deadLayer6Part24.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part25 : deadLayer6Part25.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part26 : deadLayer6Part26.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part27 : deadLayer6Part27.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part28 : deadLayer6Part28.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part29 : deadLayer6Part29.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part30 : deadLayer6Part30.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part31 : deadLayer6Part31.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer6Part32 : deadLayer6Part32.all (validates 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part0 : deadLayer7Part0.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part1 : deadLayer7Part1.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer7Part2 : deadLayer7Part2.all (validates 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked_deadLayer8Part0 : deadLayer8Part0.all (validates 8) = true := by decide +kernel

theorem checked_layers : ∀ r ≤ 8, (deadTree r).all (validates r) = true := by
  intro r bound
  interval_cases r
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer3Part0, checked_deadLayer3Part1, checked_deadLayer3Part2]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer4Part0, checked_deadLayer4Part1, checked_deadLayer4Part2, checked_deadLayer4Part3, checked_deadLayer4Part4, checked_deadLayer4Part5, checked_deadLayer4Part6, checked_deadLayer4Part7, checked_deadLayer4Part8, checked_deadLayer4Part9, checked_deadLayer4Part10, checked_deadLayer4Part11, checked_deadLayer4Part12, checked_deadLayer4Part13, checked_deadLayer4Part14, checked_deadLayer4Part15, checked_deadLayer4Part16]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer5Part0, checked_deadLayer5Part1, checked_deadLayer5Part2, checked_deadLayer5Part3, checked_deadLayer5Part4, checked_deadLayer5Part5, checked_deadLayer5Part6, checked_deadLayer5Part7, checked_deadLayer5Part8, checked_deadLayer5Part9, checked_deadLayer5Part10, checked_deadLayer5Part11, checked_deadLayer5Part12, checked_deadLayer5Part13, checked_deadLayer5Part14, checked_deadLayer5Part15, checked_deadLayer5Part16, checked_deadLayer5Part17, checked_deadLayer5Part18, checked_deadLayer5Part19, checked_deadLayer5Part20, checked_deadLayer5Part21, checked_deadLayer5Part22, checked_deadLayer5Part23, checked_deadLayer5Part24, checked_deadLayer5Part25, checked_deadLayer5Part26, checked_deadLayer5Part27, checked_deadLayer5Part28, checked_deadLayer5Part29, checked_deadLayer5Part30, checked_deadLayer5Part31, checked_deadLayer5Part32, checked_deadLayer5Part33, checked_deadLayer5Part34, checked_deadLayer5Part35, checked_deadLayer5Part36, checked_deadLayer5Part37, checked_deadLayer5Part38, checked_deadLayer5Part39, checked_deadLayer5Part40, checked_deadLayer5Part41, checked_deadLayer5Part42, checked_deadLayer5Part43, checked_deadLayer5Part44, checked_deadLayer5Part45, checked_deadLayer5Part46, checked_deadLayer5Part47, checked_deadLayer5Part48, checked_deadLayer5Part49, checked_deadLayer5Part50, checked_deadLayer5Part51]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer6Part0, checked_deadLayer6Part1, checked_deadLayer6Part2, checked_deadLayer6Part3, checked_deadLayer6Part4, checked_deadLayer6Part5, checked_deadLayer6Part6, checked_deadLayer6Part7, checked_deadLayer6Part8, checked_deadLayer6Part9, checked_deadLayer6Part10, checked_deadLayer6Part11, checked_deadLayer6Part12, checked_deadLayer6Part13, checked_deadLayer6Part14, checked_deadLayer6Part15, checked_deadLayer6Part16, checked_deadLayer6Part17, checked_deadLayer6Part18, checked_deadLayer6Part19, checked_deadLayer6Part20, checked_deadLayer6Part21, checked_deadLayer6Part22, checked_deadLayer6Part23, checked_deadLayer6Part24, checked_deadLayer6Part25, checked_deadLayer6Part26, checked_deadLayer6Part27, checked_deadLayer6Part28, checked_deadLayer6Part29, checked_deadLayer6Part30, checked_deadLayer6Part31, checked_deadLayer6Part32]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer7Part0, checked_deadLayer7Part1, checked_deadLayer7Part2]
  · simp only [deadTree, CatalogueTree.all, Bool.and_true, checked_deadLayer8Part0]

theorem checked_entries (r : ℕ) (budget : r ≤ 8) (key : ℕ) (found : key ∈ dead r) :
    validates r key = true := by
  exact CatalogueTree.all_eq_true.mp (checked_layers r budget) key (by simpa [dead] using found)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked_initial : ∀ r ≤ 8, initialBlocked r = true := by
  intro r budget
  interval_cases r <;> decide +kernel

theorem no_trace (r : ℕ) (budget : r ≤ 8) (live : Finset Geometry.RawEight.Word)
    (initial : live ⊆ initialValues) (trace : Trace r live) : False :=
  no_trace_of_checks checked_entries checked_initial r budget live initial trace

end Geometry.Frontier

namespace Geometry.Frontier

theorem posted_refutation_if_no_trace
    (no_trace : ∀ k ≤ 8, ∀ live ⊆ initialValues, Trace k live → False) :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1)))) := by
  rintro ⟨C, fanin, size, backwards, i, j, outH, outT⟩
  obtain ⟨code, length, a, b, h, t⟩ := RawEight.circuit_code C fanin size backwards i j outH outT
  obtain ⟨k, live, budget, subset, trace⟩ := trace_of_raw code a b h t
  rw [length] at budget
  exact no_trace k budget live subset trace

end Geometry.Frontier

end PEqualNP.Outside.L_meta_115565

theorem PEqualNP.Outside.L_meta_115565 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1)))) := by
  exact PEqualNP.Outside.L_meta_115565.Geometry.Frontier.posted_refutation_if_no_trace PEqualNP.Outside.L_meta_115565.Geometry.Frontier.no_trace
