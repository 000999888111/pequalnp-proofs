import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124210__k11

namespace BuildSymmetry

variable {α : Type*} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, available => goal ∈ available
  | n + 1, available => build ops goal n available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
        ∃ z ∈ ops a b, build ops goal n (insert z available)

end BuildSymmetry

namespace CircuitSupport

open BuildSymmetry

variable {α : Type*} [DecidableEq α]

def predecessor (after : Finset α) (a b z : α) : Finset α :=
  insert a (insert b (after.erase z))

def Used (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, before => before = {goal}
  | n + 1, before => ∃ (after : Finset α) (a b z : α),
      a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ ops a b ∧ z ∈ after ∧
      Used ops goal n after ∧ before = predecessor after a b z

theorem Used.done {ops : α → α → Finset α} {goal : α} : Used ops goal 0 {goal} := rfl

theorem Used.merge {ops : α → α → Finset α} {goal : α}
    {after : Finset α} {a b z : α} {n : Nat}
    (different : a ≠ b) (newA : z ≠ a) (newB : z ≠ b) (valid : z ∈ ops a b)
    (consumed : z ∈ after) (rest : Used ops goal n after) :
    Used ops goal (n + 1) (predecessor after a b z) :=
  ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩

theorem build_more_inputs (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    {t s : Finset α} (within : t ⊆ s) (h : build ops goal fuel t) :
    build ops goal fuel s := by
  induction fuel generalizing t s with
  | zero => exact within h
  | succ fuel ih =>
      rcases h with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · exact Or.inl (ih within fewer)
      · refine Or.inr ⟨a, within a_mem, b, within b_mem, different, z, valid, ?_⟩
        exact ih (Finset.insert_subset_insert _ within) next

theorem Used.to_build {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : build ops goal n s := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      exact Finset.mem_singleton_self goal
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      refine Or.inr ⟨a, by simp [predecessor], b, by simp [predecessor],
        different, z, valid, ?_⟩
      apply build_more_inputs ops goal n _ (ih rest)
      intro w hw
      by_cases new : w = z
      · subst w
        exact Finset.mem_insert_self _ _
      · simp [predecessor, Finset.mem_insert, Finset.mem_erase, new, hw]

theorem Used.card_le {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : s.card ≤ n + 1 := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      simp
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      have bound := ih rest
      have first := Finset.card_insert_le (s := insert b (after.erase z)) (a := a)
      have second := Finset.card_insert_le (s := after.erase z) (a := b)
      have erased := Finset.card_erase_add_one consumed
      change (insert a (insert b (after.erase z))).card ≤ n + 1 + 1
      omega

theorem extract_used (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    (available : Finset α) (derived : build ops goal fuel available) :
    ∃ n ≤ fuel, ∃ inputs ⊆ available, Used ops goal n inputs := by
  induction fuel generalizing available with
  | zero =>
      exact ⟨0, Nat.le_refl _, {goal}, Finset.singleton_subset_iff.mpr derived, .done⟩
  | succ fuel ih =>
      rcases derived with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih available fewer
        exact ⟨n, by omega, inputs, included, used⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih (insert z available) next
        by_cases needsZ : z ∈ inputs ∧ z ∉ available
        · rcases needsZ with ⟨consumed, fresh⟩
          refine ⟨n + 1, by omega, predecessor inputs a b z, ?_,
            .merge different (fun h => fresh (h.symm ▸ a_mem))
              (fun h => fresh (h.symm ▸ b_mem)) valid consumed used⟩
          intro w hw
          simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | rfl | ⟨neq, mem⟩
          · exact a_mem
          · exact b_mem
          · exact (Finset.mem_insert.mp (included mem)).resolve_left neq
        · refine ⟨n, by omega, inputs, ?_, used⟩
          intro w hw
          rcases Finset.mem_insert.mp (included hw) with rfl | old
          · exact Classical.byContradiction fun fresh => needsZ ⟨hw, fresh⟩
          · exact old

theorem predecessor_excludes_new (after : Finset α) (a b z : α)
    (newA : z ≠ a) (newB : z ≠ b) : z ∉ predecessor after a b z := by
  simp [predecessor, newA, newB]

end CircuitSupport

namespace FrontierChecker

open CircuitSupport
variable {α : Type*} [DecidableEq α]

def retained (A : Finset α) (a b : α) (keepA keepB : Bool) : Finset α :=
  let noA := if keepA then A else A.erase a
  if keepB then noA else noA.erase b

theorem retained_from_predecessor (after : Finset α) (a b z : α)
    (different : a ≠ b) (newA : z ≠ a) (newB : z ≠ b) (existsZ : z ∈ after) :
    insert z (retained (predecessor after a b z) a b (decide (a ∈ after))
      (decide (b ∈ after))) = after := by
  ext w
  by_cases inA : a ∈ after <;> by_cases inB : b ∈ after <;>
    by_cases wa : w = a <;> by_cases wb : w = b <;> by_cases wz : w = z <;>
    subst_vars <;> simp_all [retained, predecessor]

end FrontierChecker

namespace AnchorFrontier

open FrontierChecker
private abbrev Wire := BitVec 25

def retainList (xs : List Wire) (a b : Wire) (keepA keepB : Bool) : List Wire :=
  xs.filter (fun w => (keepA || w != a) && (keepB || w != b))

theorem retainList_set (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    (retainList xs a b keepA keepB).toFinset = retained xs.toFinset a b keepA keepB := by
  cases keepA <;> cases keepB <;>
    ext w <;> simp [retainList, retained, and_comm, and_left_comm, and_assoc]

theorem retainList_swap (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    retainList xs a b keepA keepB = retainList xs b a keepB keepA := by
  simp only [retainList, Bool.and_comm]

def keeps : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)]

theorem pair_keeps (a b : Bool) : (a, b) ∈ keeps := by
  cases a <;> cases b <;> decide

end AnchorFrontier

namespace FrontierCert

variable {width : Nat}

def orderedInsert (x : BitVec width) : List (BitVec width) → List (BitVec width)
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: orderedInsert x ys

def sorted : List (BitVec width) → List (BitVec width)
  | [] => []
  | x :: xs => orderedInsert x (sorted xs)

theorem orderedInsert_toFinset (x : BitVec width) (xs : List (BitVec width)) :
    (orderedInsert x xs).toFinset = insert x xs.toFinset := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons y ys ih =>
      by_cases comparison : x.toNat ≤ y.toNat
      · simp [orderedInsert, comparison]
      · simp [orderedInsert, comparison, ih, Finset.insert_comm]

theorem sorted_toFinset (xs : List (BitVec width)) : (sorted xs).toFinset = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sorted, orderedInsert_toFinset, ih]

end FrontierCert

namespace NormalizeCircuits

open BuildSymmetry PEqualNP.CircuitLowerBounds

def gateValue {ι : Type*} (g : Gate) (wires : ι → List Bool) : ι → Bool := fun i =>
  g.op.eval (g.inputs.map fun j => (wires i).getD j false)

def advance {ι : Type*} (g : Gate) (wires : ι → List Bool) (i : ι) : List Bool :=
  wires i ++ [gateValue g wires i]

variable {α : Type*} [DecidableEq α]

theorem build_more_fuel (ops : α → α → Finset α) (goal : α) (available : Finset α)
    {fuel limit : Nat} (bound : fuel ≤ limit) (hasBuild : build ops goal fuel available) :
    build ops goal limit available := by
  induction limit with
  | zero =>
      have eq : fuel = 0 := by omega
      rwa [← eq]
  | succ limit ih =>
      by_cases last : fuel = limit + 1
      · rwa [← last]
      · exact Or.inl (ih (by omega))

end NormalizeCircuits

namespace PackedPairCover

def packBy {width n : Nat} (pick : Fin n → Fin width) (x : BitVec width) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j => x.getLsbD (pick j).val))).cast List.length_ofFn

theorem packBy_get {width n : Nat} (pick : Fin n → Fin width) (x : BitVec width)
    (j : Fin n) : (packBy pick x).getLsbD j.val = x.getLsbD (pick j).val := by
  have inside : j.val < (List.ofFn (fun i => x.getLsbD (pick i).val)).length := by simp
  simp only [packBy, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, List.getElem_ofFn, Option.getD_some]

end PackedPairCover

namespace PhysicalMono124210

open BuildSymmetry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open NormalizeCircuits (gateValue advance)

abbrev Wire := BitVec 36
def ops {n : Nat} (a b : BitVec n) : Finset (BitVec n) :=
  ({a &&& b, a ||| b} : Finset (BitVec n)).filter (fun z => z ≠ 0 ∧ z ≠ BitVec.allOnes n)

def input (k : Fin 12) : Wire := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040].getD k.val 0
def initial : Finset Wire := insert 0 (Finset.univ.image input)

def Supported (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private abbrev full : Wire := BitVec.allOnes 36

private def Available (wires : Finset Wire) (word : Wire) : Prop :=
  word = full ∨ word ∈ wires

private def Covers (available : Finset Wire) (wires : Fin 36 → List Bool) : Prop :=
  ∀ j, ∃ word, Available available word ∧
    ∀ r : Fin 36, word.getLsbD r.val = (wires r).getD j false

private def Step (before after : Finset Wire) : Prop :=
  after = before ∨ ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧
    ∃ z ∈ ops a b, after = insert z before

private theorem step_subset {before after : Finset Wire} (step : Step before after) :
    before ⊆ after := by
  rcases step with rfl | ⟨_, _, _, _, _, z, _, rfl⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert z before

private theorem step_build {before after : Finset Wire} (step : Step before after)
    (g : Wire) (n : Nat) (w : build ops g n after) :
    build ops g (n + 1) before := by
  rcases step with rfl | ⟨a, aMem, b, bMem, distinct, z, hz, rfl⟩
  · exact Or.inl w
  · exact Or.inr ⟨a, aMem, b, bMem, distinct, z, hz, w⟩

private theorem emit_same {available : Finset Wire} {z : Wire}
    (h : Available available z) : ∃ after, Step available after ∧ Available after z :=
  ⟨available, Or.inl rfl, h⟩

private theorem emit_zero {available : Finset Wire} (anchor : 0 ∈ available) :
    ∃ after, Step available after ∧ Available after 0 := emit_same (Or.inr anchor)

private theorem emit_full (available : Finset Wire) :
    ∃ after, Step available after ∧ Available after full := emit_same (Or.inl rfl)

private theorem emit_regular {available : Finset Wire} (anchor : 0 ∈ available)
    {a b z : Wire} (ha : a ∈ available) (hb : b ∈ available) (distinct : a ≠ b)
    (generated : z ≠ 0 → z ≠ full → z ∈ ops a b) :
    ∃ after, Step available after ∧ Available after z := by
  by_cases zero : z = 0
  · subst z
    exact emit_zero anchor
  by_cases one : z = full
  · subst z
    exact emit_full available
  by_cases already : z ∈ available
  · exact emit_same (Or.inr already)
  exact ⟨insert z available, Or.inr ⟨a, ha, b, hb, distinct, z, generated zero one, rfl⟩,
    Or.inr (Finset.mem_insert_self _ _)⟩

private theorem emit_and {available : Finset Wire} (anchor : 0 ∈ available)
    {a b : Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a &&& b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_and] using emit_same hb
  rcases hb with rfl | hb
  · simpa only [BitVec.and_allOnes] using emit_same (Or.inr ha)
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.and_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Wire) &&& b = 0 from BitVec.zero_and]
    exact emit_zero anchor
  by_cases bz : b = 0
  · subst b
    rw [show a &&& (0 : Wire) = 0 from BitVec.and_zero]
    exact emit_zero anchor
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  simp

private theorem emit_or {available : Finset Wire} (anchor : 0 ∈ available)
    {a b : Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a ||| b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_or] using emit_full available
  rcases hb with rfl | hb
  · simpa only [BitVec.or_allOnes] using emit_full available
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.or_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Wire) ||| b = b from BitVec.zero_or]
    exact emit_same (Or.inr hb)
  by_cases bz : b = 0
  · subst b
    rw [show a ||| (0 : Wire) = a from BitVec.or_zero]
    exact emit_same (Or.inr ha)
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  simp

private theorem emit_gate (g : Gate) (supported : Supported g)
    (available : Finset Wire) (anchor : 0 ∈ available)
    (wires : Fin 36 → List Bool) (covers : Covers available wires) :
    ∃ after word, Step available after ∧ Available after word ∧
      ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r := by
  rcases g with ⟨op, inputs⟩
  rcases supported with ⟨ops, arity⟩
  change inputs.length ≤ 2 at arity
  have falseWord : ∀ r : Fin 36, (0 : Wire).getLsbD r.val = false := by simp
  have trueWord : ∀ r : Fin 36, full.getLsbD r.val = true := by intro r; simp [r.isLt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, full, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_and anchor hu hv
      exact ⟨after, u &&& v, step, adm, by
        intro r
        rw [BitVec.getLsbD_and, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, 0, Or.inl rfl, Or.inr anchor, falseWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_or anchor hu hv
      exact ⟨after, u ||| v, step, adm, by
        intro r
        rw [BitVec.getLsbD_or, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity

private theorem advance_covers (g : Gate) (available after : Finset Wire)
    (wires : Fin 36 → List Bool) (size : Nat) (lengths : ∀ i, (wires i).length = size)
    (covers : Covers available wires) (sub : available ⊆ after) (anchor : 0 ∈ after)
    (word : Wire) (adm : Available after word)
    (value : ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r) :
    Covers after (advance g wires) := by
  intro j
  by_cases earlier : j < size
  · obtain ⟨w, hw, vw⟩ := covers j
    refine ⟨w, hw.imp_right (fun member => sub member), ?_⟩
    intro r
    rw [vw r]
    simp [advance, List.getD_eq_getElem?_getD, List.getElem?_append, lengths, earlier]
  · by_cases current : j = size
    · subst j
      refine ⟨word, adm, ?_⟩
      intro r
      rw [value r]
      simp [advance, List.getD_eq_getElem?_getD, lengths]
    · refine ⟨0, Or.inr anchor, ?_⟩
      intro r
      have out : (advance g wires r).length ≤ j := by
        simp [advance, lengths]
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none out]

private theorem fold (gates : List Gate) (supported : ∀ g ∈ gates, Supported g)
    (available : Finset Wire) (anchor : 0 ∈ available) (wires : Fin 36 → List Bool)
    (size : Nat) (lengths : ∀ r, (wires r).length = size) (covers : Covers available wires)
    (output : Nat) (wanted : Wire) (nonfull : wanted ≠ full)
    (matchRows : ∀ r : Fin 36, wanted.getLsbD r.val = (gates.foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (wires r)).getD output false) :
    build ops wanted gates.length available := by
  induction gates generalizing available wires size with
  | nil =>
      obtain ⟨word, adm, val⟩ := covers output
      have eq : word = wanted := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        exact (val ⟨i, hi⟩).trans (matchRows ⟨i, hi⟩).symm
      subst word
      exact adm.resolve_left nonfull
  | cons g gates ih =>
      obtain ⟨after, word, step, adm, val⟩ := emit_gate g (supported g (by simp)) available anchor wires covers
      have sub := step_subset step
      have nextAnchor := sub anchor
      have next := ih (fun g hg => supported g (by simp [hg])) after nextAnchor (advance g wires)
        (size + 1) (fun r => by simp [advance, lengths])
        (advance_covers g available after wires size lengths covers sub nextAnchor word adm val)
        (by simpa only [List.foldl_cons, advance, gateValue] using matchRows)
      exact step_build step wanted gates.length next

private def left (r : Fin 36) : Fin 6 := ⟨r.val / 6, by have := r.isLt; omega⟩
private def right (r : Fin 36) : Fin 6 := ⟨r.val % 6, by omega⟩
private def row (r : Fin 36) : List Bool := oneEach (left r) (right r)

private theorem rows_cover : Covers initial row := by
  intro j
  by_cases inside : j < 12
  · let k : Fin 12 := ⟨j, inside⟩
    refine ⟨input k, Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    change ∀ r : Fin 36, (input k).getLsbD r.val = (row r).getD k.val false
    clear_value k
    clear inside j
    fin_cases k <;> decide +kernel
  · refine ⟨0, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    intro r
    have hl : (row r).length = 12 := by simp [row, oneEach]
    have late : (row r).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none late]

def table (wanted : Wire) (i j : Fin 6) : Bool :=
  wanted.getLsbD (6 * i.val + j.val)

theorem build_of_representation (wanted : Wire) (nonfull : wanted ≠ full)
    (C : Circuit) (basis : Monotone2 C) (fits : Represents (table wanted) C) :
    build ops wanted C.size initial := by
  apply fold C.gates basis initial (Finset.mem_insert_self _ _) row 12
    (fun r => by simp [row, oneEach]) rows_cover C.output wanted nonfull
  intro r
  change wanted.getLsbD r.val = C.eval (row r)
  unfold row
  rw [fits]
  unfold table
  congr 1
  change r.val = 6 * (r.val / 6) + r.val % 6
  omega

theorem full_build
    (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => (5269300480 : Nat).testBit (6 * i.val + j.val)) C) :
    build ops (5269300480 : Wire) C.size initial := by
  apply build_of_representation _ (by decide) C basis
  intro i j
  rw [fits]
  have bounded : 6 * i.val + j.val < 36 := by omega
  simp only [table, show (5269300480 : Wire) = BitVec.ofNat 36 5269300480 from rfl,
    BitVec.getLsbD_ofNat, bounded, decide_true, Bool.true_and]

end PhysicalMono124210

namespace Projection124210

open BuildSymmetry CircuitSupport

private abbrev Good {w : Nat} (x : BitVec w) : Prop :=
  x ≠ 0 ∧ x ≠ BitVec.allOnes w

private def kept {u v : Nat} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) :
    Finset (BitVec v) := (s.image f).filter Good

private def lost {u v : Nat} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) :
    Finset (BitVec u) := s.filter fun x => f x = 0

private theorem kept_mem {u v : Nat} {f : BitVec u → BitVec v}
    {s : Finset (BitVec u)} {x : BitVec u} (member : x ∈ s) (good : Good (f x)) :
    f x ∈ kept f s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ member, good⟩

private theorem after_to_before {u v : Nat} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u)
    (produced : Good (f z) → f z ∈ kept f (predecessor after a b z)) :
    kept f after ⊆ kept f (predecessor after a b z) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original
    exact produced good
  · apply kept_mem _ good
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,present⟩))

private theorem after_with_new {u v : Nat} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u) :
    kept f after ⊆ insert (f z) (kept f (predecessor after a b z)) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact kept_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,present⟩))) good

private theorem proj_cases {v : Nat} {a b z : BitVec v}
    (rel : z = a &&& b ∨ z = a ||| b)
    (skip : ¬ (Good a ∧ Good b ∧ a ≠ b ∧ Good z))
    (nz : Good z) : z = a ∨ z = b := by
  by_cases aa : Good a
  · by_cases bb : Good b
    · have eq : a = b := by
        by_contra diff
        exact skip ⟨aa,bb,diff,nz⟩
      subst b
      rcases rel with h | h
      · exact Or.inl (h.trans BitVec.and_self)
      · exact Or.inr (h.trans BitVec.or_self)
    · have bad : b = 0 ∨ b = BitVec.allOnes v := by
        by_contra h
        exact h (Or.inl (by
          by_contra b0
          exact bb ⟨b0,fun bf => h (Or.inr bf)⟩))
      rcases bad with rfl | rfl
      · rcases rel with h | h
        · exact False.elim (nz.1 (h.trans BitVec.and_zero))
        · exact Or.inl (h.trans BitVec.or_zero)
      · rcases rel with h | h
        · exact Or.inl (h.trans BitVec.and_allOnes)
        · exact False.elim (nz.2 (h.trans BitVec.or_allOnes))
  · have bad : a = 0 ∨ a = BitVec.allOnes v := by
      by_contra h
      exact h (Or.inl (by
        by_contra a0
        exact aa ⟨a0,fun af => h (Or.inr af)⟩))
    rcases bad with rfl | rfl
    · rcases rel with h | h
      · exact False.elim (nz.1 (h.trans BitVec.zero_and))
      · exact Or.inr (h.trans BitVec.zero_or)
    · rcases rel with h | h
      · exact Or.inr (h.trans BitVec.allOnes_and)
      · exact False.elim (nz.2 (h.trans BitVec.allOnes_or))

private theorem lost_allowed {u v : Nat} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u}
    (notA : f a ≠ 0) (notB : f b ≠ 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨?_,eq⟩
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notA eq)
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notB eq)
  · exact (Finset.mem_erase.mp mem).2

private theorem lost_bound {u v : Nat} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u}
    (consumed : z ∈ after) (zeroResult : f a = 0 → f b = 0 → f z = 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
  classical
  by_cases az : f a = 0
  · by_cases bz : f b = 0
    · have zz := zeroResult az bz
      have contain : lost f (predecessor after a b z) ⊆
          insert a (insert b ((lost f after).erase z)) := by
        intro w mem
        obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · obtain ⟨ne, prior⟩ := Finset.mem_erase.mp old
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨prior,eq⟩⟩))
      have c₀ := Finset.card_le_card contain
      have c₁ := Finset.card_insert_le (s := insert b ((lost f after).erase z)) (a := a)
      have c₂ := Finset.card_insert_le (s := (lost f after).erase z) (a := b)
      have c₃ : ((lost f after).erase z).card + 1 = (lost f after).card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨consumed,zz⟩ : z ∈ lost f after)
      omega
    · have sub : lost f (predecessor after a b z) ⊆ insert a (lost f after) := by
        intro w mem
        obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact False.elim (bz eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2,eq⟩)
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · have sub : lost f (predecessor after a b z) ⊆ insert b (lost f after) := by
      intro w mem
      obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
      rcases Finset.mem_insert.mp old with rfl | old
      · exact False.elim (az eq)
      rcases Finset.mem_insert.mp old with rfl | old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2,eq⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem project_used {u v : Nat} (f : BitVec u → BitVec v)
    (fAnd : ∀ a b, f (a &&& b) = f a &&& f b)
    (fOr : ∀ a b, f (a ||| b) = f a ||| f b)
    {g : BitVec u} (good : Good (f g)) {n : Nat} {s : Finset (BitVec u)}
    (used : Used PhysicalMono124210.ops g n s) :
    ∃ k, k + (lost f s).card ≤ n ∧
      build PhysicalMono124210.ops (f g) k (kept f s) := by
  induction n generalizing s with
  | zero =>
    change s = {g} at used
    subst s
    have empty : lost f ({g} : Finset (BitVec u)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨mem, h0⟩ := Finset.mem_filter.mp hw
      have eq := Finset.mem_singleton.mp mem
      exact good.1 (eq ▸ h0)
    exact ⟨0, by rw [empty]; simp, kept_mem (Finset.mem_singleton_self _) good⟩
  | succ n ih =>
    obtain ⟨after,a,b,z,ab,za,zb,valid,consumed,rest,rfl⟩ := used
    obtain ⟨k, size, derivation⟩ := ih rest
    have rel : f z = f a &&& f b ∨ f z = f a ||| f b := by
      have first := (Finset.mem_filter.mp valid).1
      rcases Finset.mem_insert.mp first with eq| eq
      · exact Or.inl (by rw [eq,fAnd])
      · exact Or.inr (by rw [Finset.mem_singleton.mp eq,fOr])
    by_cases charge : Good (f a) ∧ Good (f b) ∧ f a ≠ f b ∧ Good (f z)
    · obtain ⟨ag,bg,neq,zg⟩ := charge
      have count := lost_allowed (after := after) (z := z) ag.1 bg.1
      refine ⟨k+1, by omega, Or.inr ⟨f a,?_,f b,?_,neq,f z,?_,?_⟩⟩
      · exact kept_mem (Finset.mem_insert_self _ _) ag
      · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) bg
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_insert.mpr (rel.imp_right Finset.mem_singleton.mpr),zg⟩
      · exact build_more_inputs _ _ _ (after_with_new after a b z) derivation
    · have count : (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
        apply lost_bound consumed
        intro az bz
        rcases rel with r|r
        · rw [r,az,bz]
          exact BitVec.zero_and
        · rw [r,az,bz]
          exact BitVec.zero_or
      refine ⟨k, by omega, build_more_inputs _ _ _ (after_to_before after a b z ?_) derivation⟩
      intro nz
      rcases proj_cases rel charge nz with eq|eq
      · rw [eq] at nz ⊢
        exact kept_mem (Finset.mem_insert_self _ _) nz
      · rw [eq] at nz ⊢
        exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) nz


def index (i : Fin 25) : Fin 36 := ⟨6 * (i.val / 5) + i.val % 5, by have := i.isLt; omega⟩

def project (x : BitVec 36) : BitVec 25 := PackedPairCover.packBy index x

theorem project_and (a b : BitVec 36) :
    project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 25 := ⟨i,hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, PackedPairCover.packBy_get, BitVec.getLsbD_and]

theorem project_or (a b : BitVec 36) :
    project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 25 := ⟨i,hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, PackedPairCover.packBy_get, BitVec.getLsbD_or]

open PhysicalMono124210 (input initial)

def goal : BitVec 36 := 5269300480

def projectedGoal : BitVec 25 := 27413120

def projectedInitial : Finset (BitVec 25) :=
  ([31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] :
    List (BitVec 25)).toFinset

theorem goal_projection : project goal = projectedGoal := by decide +kernel

theorem initial_projection : kept project initial ⊆ projectedInitial := by
  have listed : ∀ k : Fin 12, project (input k) = 0 ∨ project (input k) ∈ projectedInitial := by
    intro k
    fin_cases k <;> decide +kernel
  have zeroP : project 0 = 0 := by decide +kernel
  intro w mem
  obtain ⟨him, hw⟩ := Finset.mem_filter.mp mem
  obtain ⟨orig, ori, rfl⟩ := Finset.mem_image.mp him
  rcases Finset.mem_insert.mp ori with rfl | raw
  · exact False.elim (hw.1 zeroP)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact (listed k).resolve_left hw.1

def removedRow : BitVec 36 := input 5
def removedCol : BitVec 36 := input 11

theorem both_removed : project removedRow = 0 ∧ project removedCol = 0 := by decide +kernel

theorem build_order {w p q : Nat} {target : BitVec w} {n : Nat} {s : Finset (BitVec w)}
    (h : build PhysicalMono124210.ops target n s)
    (ord : ∀ x ∈ s, x.getLsbD p ≤ x.getLsbD q) :
    target.getLsbD p ≤ target.getLsbD q := by
  induction n generalizing s with
  | zero => exact ord target h
  | succ n ih =>
    rcases h with smaller | ⟨a,ma,b,mb,_,z,zop,rest⟩
    · exact ih smaller ord
    · apply ih rest
      intro wire member
      rcases Finset.mem_insert.mp member with rfl | old
      · have comp : ∀ a b c d : Bool, a ≤ c → b ≤ d →
            (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
        have both := comp _ _ _ _ (ord a ma) (ord b mb)
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp zop).1 with eq | eq
        · rw [eq]
          simpa only [BitVec.getLsbD_and] using both.1
        · rw [Finset.mem_singleton.mp eq]
          simpa only [BitVec.getLsbD_or] using both.2
      · exact ord wire old

theorem input_forced {p q : Nat} {x : BitVec 36} {s : Finset (BitVec 36)} {n : Nat}
    (b : build PhysicalMono124210.ops goal n s) (sub : s ⊆ initial)
    (ptrue : goal.getLsbD p = true) (qfalse : goal.getLsbD q = false)
    (only : ∀ w ∈ initial, w ≠ x → w.getLsbD p ≤ w.getLsbD q) :
    x ∈ s := by
  by_contra absent
  have contra := build_order b (fun w mem => only w (sub mem) (fun eq => absent (eq ▸ mem)))
  rw [ptrue,qfalse] at contra
  exact (by decide : ¬ true ≤ false) contra

theorem need_row {s : Finset (BitVec 36)} {n : Nat} (b : build PhysicalMono124210.ops goal n s)
    (sub : s ⊆ initial) : removedRow ∈ s := by
  apply input_forced (p := 32) (q := 2) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, input k ≠ removedRow →
      (input k).getLsbD 32 ≤ (input k).getLsbD 2 := by
    intro k
    fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff

theorem need_col {s : Finset (BitVec 36)} {n : Nat} (b : build PhysicalMono124210.ops goal n s)
    (sub : s ⊆ initial) : removedCol ∈ s := by
  apply input_forced (p := 17) (q := 12) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, input k ≠ removedCol →
      (input k).getLsbD 17 ≤ (input k).getLsbD 12 := by
    intro k
    fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff

theorem projected_build {n : Nat} (bound : n ≤ 10)
    (b : build PhysicalMono124210.ops goal n initial) :
    build PhysicalMono124210.ops projectedGoal 8 projectedInitial := by
  obtain ⟨k, k_bound, s, sub, use⟩ := extract_used _ _ _ _ b
  have good : Good (project goal) := by rw [goal_projection]; decide
  obtain ⟨m, m_bound, out⟩ := project_used project project_and project_or good use
  have row := need_row use.to_build sub
  have col := need_col use.to_build sub
  have rr : removedRow ∈ lost project s := Finset.mem_filter.mpr ⟨row,both_removed.1⟩
  have cc : removedCol ∈ lost project s := Finset.mem_filter.mpr ⟨col,both_removed.2⟩
  have subTwo : ({removedRow,removedCol} : Finset (BitVec 36)) ⊆ lost project s := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | r
    · exact rr
    · simpa only [Finset.mem_singleton.mp r] using cc
  have loss : 2 ≤ (lost project s).card := by
    have card : ({removedRow,removedCol} : Finset (BitVec 36)).card = 2 := by decide
    rw [← card]
    exact Finset.card_le_card subTwo
  have included : kept project s ⊆ projectedInitial := by
    intro w mem
    obtain ⟨inImage,good⟩ := Finset.mem_filter.mp mem
    obtain ⟨orig,origMem,rfl⟩ := Finset.mem_image.mp inImage
    exact initial_projection (kept_mem (sub origMem) good)
  rw [goal_projection] at out
  exact NormalizeCircuits.build_more_fuel _ _ _ (by omega)
    (build_more_inputs _ _ _ included out)

open PEqualNP.CircuitLowerBounds PEqualNP.Represents PEqualNP.MetaComplexity

theorem physical_reduction (C : Circuit) (basis : Monotone2 C) (bound : C.size ≤ 10)
    (fits : Represents (fun (i j : Fin 6) => (5269300480 : Nat).testBit (6 * i.val + j.val)) C) :
    build PhysicalMono124210.ops projectedGoal 8 projectedInitial :=
  projected_build bound (PhysicalMono124210.full_build C basis fits)

end Projection124210

namespace Mono124210

open BuildSymmetry CircuitSupport FrontierChecker

abbrev Wire := BitVec 25

def goal : Wire := 27413120

def raw : List Wire := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

def initial : Finset Wire := raw.toFinset

def ops (a b : Wire) : Finset Wire :=
  ({a &&& b, a ||| b} : Finset Wire).filter (fun z => z ≠ 0 ∧ z ≠ 33554431)

theorem legal {a b z : Wire} (h : z ∈ ops a b) :
    (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ 33554431 := by
  simpa only [ops, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using h

theorem preserves_order {a b z : Wire} {p q : Nat} (h : z ∈ ops a b)
    (ha : a.getLsbD p ≤ a.getLsbD q) (hb : b.getLsbD p ≤ b.getLsbD q) :
    z.getLsbD p ≤ z.getLsbD q := by
  have mono : ∀ a b c d : Bool, a ≤ c → b ≤ d →
      (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
  rcases (legal h).1 with rfl | rfl
  · simp only [BitVec.getLsbD_and]
    exact (mono _ _ _ _ ha hb).1
  · simp only [BitVec.getLsbD_or]
    exact (mono _ _ _ _ ha hb).2

theorem build_order {p q : Nat} {n : Nat} {s : Finset Wire}
    (h : build ops goal n s) (order : ∀ w ∈ s, w.getLsbD p ≤ w.getLsbD q) :
    goal.getLsbD p ≤ goal.getLsbD q := by
  induction n generalizing s with
  | zero => exact order goal h
  | succ n ih =>
    rcases h with smaller | ⟨a, a_mem, b, b_mem, _, z, valid, next⟩
    · exact ih smaller order
    · apply ih next
      intro w member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact preserves_order valid (order a a_mem) (order b b_mem)
      · exact order w old

def rise (p q : Nat) (w : Wire) : Bool := w.getLsbD p && !w.getLsbD q

theorem rise_false {p q : Nat} {w : Wire} (h : rise p q w = false) :
    w.getLsbD p ≤ w.getLsbD q := by
  unfold rise at h
  cases hp : w.getLsbD p <;> cases hq : w.getLsbD q <;> simp_all

theorem no_used_of_cut (s : List Wire) (p q n : Nat)
    (ptrue : goal.getLsbD p = true) (qfalse : goal.getLsbD q = false)
    (noRise : s.all (fun w => !rise p q w) = true) :
    ¬ Used ops goal n s.toFinset := by
  intro used
  have ord : ∀ w ∈ s.toFinset, w.getLsbD p ≤ w.getLsbD q := by
    intro w wmem
    apply rise_false
    simpa only [Bool.not_eq_true'] using
      List.all_eq_true.mp noRise w (List.mem_toFinset.mp wmem)
  have impossible := build_order used.to_build ord
  rw [ptrue, qfalse] at impossible
  exact (by decide : ¬ true ≤ false) impossible

def children (n : Nat) (xs : List Wire) : List (List Wire) :=
  xs.flatMap fun a => xs.flatMap fun b =>
    if a.toNat < b.toNat then
      [a &&& b, a ||| b].flatMap fun z =>
        if z != 0 && z != 33554431 && !xs.contains z then
          AnchorFrontier.keeps.filterMap fun (ka,kb) =>
            let ys := z :: AnchorFrontier.retainList xs a b ka kb
            if ys.length ≤ n + 1 then some ys else none
        else []
    else []

theorem candidate (xs : List Wire) (n : Nat) {a b z : Wire} {ka kb : Bool}
    (ha : a ∈ xs) (hb : b ∈ xs) (order : a.toNat < b.toNat)
    (choice : z ∈ [a &&& b, a ||| b]) (nz : z ≠ 0) (nf : z ≠ 33554431)
    (fresh : z ∉ xs) (fits : (z :: AnchorFrontier.retainList xs a b ka kb).length ≤ n + 1) :
    z :: AnchorFrontier.retainList xs a b ka kb ∈ children n xs := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  have ok : (z != 0 && z != 33554431 && !xs.contains z) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨nz,nf⟩,fresh⟩
  simp only [order, ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨z, choice, ?_⟩
  simp only [ok, ite_true]
  exact List.mem_filterMap.mpr ⟨(ka,kb),AnchorFrontier.pair_keeps ka kb, ite_eq_left fits⟩

theorem has_child (xs : List Wire) (nd : xs.Nodup) (n m : Nat) (nm : n ≤ m)
    (h : Used ops goal (n + 1) xs.toFinset) :
    ∃ ys ∈ children m xs, Used ops goal n ys.toFinset := by
  generalize hs : xs.toFinset = s at h
  obtain ⟨after,a,b,z,ab,za,zb,permitted,live,rest,rfl⟩ := h
  let ka := decide (a ∈ after)
  let kb := decide (b ∈ after)
  let ys := z :: AnchorFrontier.retainList xs a b ka kb
  have memA : a ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have memB : b ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have fresh : z ∉ xs := fun h =>
    predecessor_excludes_new after a b z za zb (hs ▸ List.mem_toFinset.mpr h)
  have newND : ys.Nodup :=
    List.nodup_cons.mpr ⟨fun h => fresh (List.mem_of_mem_filter h), nd.filter _⟩
  have eq : ys.toFinset = after := by
    dsimp only [ys]
    rw [List.toFinset_cons, AnchorFrontier.retainList_set, hs]
    exact retained_from_predecessor after a b z ab za zb live
  have fits : ys.length ≤ m + 1 := by
    rw [← List.toFinset_card_of_nodup newND, eq]
    exact rest.card_le.trans (Nat.succ_le_succ nm)
  obtain ⟨choice,nz,nf⟩ := legal permitted
  have allowed : z ∈ [a &&& b,a ||| b] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using choice
  refine ⟨ys,?_,eq.symm ▸ rest⟩
  rcases lt_or_gt_of_ne (fun h => ab (BitVec.toNat_inj.mp h)) with toward | away
  · exact candidate xs m memA memB toward allowed nz nf fresh fits
  · have swapped := AnchorFrontier.retainList_swap xs a b ka kb
    change (z :: AnchorFrontier.retainList xs a b ka kb).length ≤ m + 1 at fits
    change z :: AnchorFrontier.retainList xs a b ka kb ∈ children m xs
    rw [swapped] at fits ⊢
    have allowedSwap : z ∈ [b &&& a,b ||| a] := by
      simpa only [BitVec.and_comm b a,BitVec.or_comm b a] using allowed
    exact candidate xs m memB memA away allowedSwap nz nf fresh fits

def checkedTag (next : Array (List Wire)) (state : List Wire) (reason : Nat) : Bool :=
  if reason < 625 then
    let p := reason / 25
    let q := reason % 25
    goal.getLsbD p && !goal.getLsbD q && state.all (fun w => !rise p q w)
  else
    match next[reason - 625]? with
    | none => false
    | some expected => expected == FrontierCert.sorted state

def allTagged (checks : List Wire → Nat → Bool) : List (List Wire) → List Nat → Bool
  | [], [] => true
  | state :: states, tag :: tags => checks state tag && allTagged checks states tags
  | _, _ => false

theorem tag_for_child (checks : List Wire → Nat → Bool) {xs : List (List Wire)} {tags : List Nat}
    (verified : allTagged checks xs tags = true) {s : List Wire} (mem : s ∈ xs) :
    ∃ t, checks s t = true := by
  induction xs generalizing tags with
  | nil => simp at mem
  | cons x ys ih =>
    cases tags with
    | nil => simp [allTagged] at verified
    | cons t ts =>
      simp only [allTagged, Bool.and_eq_true] at verified
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨t,verified.1⟩
      · exact ih verified.2 rest

def check (nextFuel : Nat) (next : Array (List Wire)) (source : List Wire) (tags : List Nat) : Bool :=
  decide source.Nodup && !source.contains goal &&
    allTagged (checkedTag next) (children nextFuel source) tags

def Excludes (n : Nat) (xs : List (List Wire)) : Prop :=
  ∀ s ∈ xs, ∀ k ≤ n, ¬ Used ops goal k s.toFinset

theorem empty (n : Nat) : Excludes n [] := by intro s h; simp at h

theorem prepend {n : Nat} {s : List Wire} {xs : List (List Wire)}
    (first : ∀ k ≤ n, ¬ Used ops goal k s.toFinset) (more : Excludes n xs) :
    Excludes n (s :: xs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl | elsewhere
  · exact first
  · exact more t elsewhere

theorem validate {fuel : Nat} {next : Array (List Wire)} {source : List Wire} {tags : List Nat}
    (certified : check fuel next source tags = true) (exclusions : Excludes fuel next.toList) :
    ∀ k ≤ fuel+1, ¬ Used ops goal k source.toFinset := by
  intro k bound used
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at certified
  cases k with
  | zero =>
    have absent : goal ∉ source := by
      simpa only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] using certified.1.2
    exact absent (List.mem_toFinset.mp used.to_build)
  | succ k =>
    have kf := Nat.le_of_succ_le_succ bound
    obtain ⟨child,member,tail⟩ := has_child source certified.1.1 k fuel kf used
    obtain ⟨tag,h⟩ := tag_for_child (checkedTag next) certified.2 member
    by_cases cut : tag < 625
    · simp only [checkedTag, cut, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact no_used_of_cut child _ _ k h.1.1 h.1.2 h.2 tail
    · simp only [checkedTag, cut, ite_false] at h
      cases index : next[tag-625]? with
      | none => simp [index] at h
      | some state =>
        rw [index] at h
        have same : state.toFinset = child.toFinset :=
          (congrArg List.toFinset (beq_iff_eq.mp h)).trans (FrontierCert.sorted_toFinset child)
        obtain ⟨inside,found⟩ := Array.getElem?_eq_some_iff.mp index
        have present : state ∈ next.toList := found ▸ Array.getElem_mem_toList inside
        exact exclusions state present k kf (same.symm ▸ tail)

end Mono124210

namespace Mono124210
open BuildSymmetry CircuitSupport

def requirements : List (Wire × Fin 25 × Fin 25) :=
  [(992,7,2), (31744,11,1), (1015808,17,2), (2164802,11,10),
   (4329604,7,5), (8659208,23,20), (17318416,9,5), (32505856,21,1)]

def core : List Wire := requirements.map Prod.fst

def roots : List (List Wire) := [core, core ++ [31], core ++ [1082401]]

theorem demand_data : ∀ t ∈ requirements,
    goal.getLsbD t.2.1.val = true ∧ goal.getLsbD t.2.2.val = false ∧
    ∀ w ∈ raw, rise t.2.1.val t.2.2.val w = true → w = t.1 := by
  have certificate : requirements.all (fun t =>
      (goal.getLsbD t.2.1.val && !goal.getLsbD t.2.2.val) &&
      raw.all (fun w => !rise t.2.1.val t.2.2.val w || w == t.1)) = true := by
    decide +kernel
  intro t tmem
  have fields := List.all_eq_true.mp certificate t tmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at fields
  refine ⟨fields.1.1, fields.1.2, ?_⟩
  intro w wmem rising
  have result := List.all_eq_true.mp fields.2 w wmem
  simpa only [rising, Bool.not_true, Bool.false_or, beq_iff_eq] using result

theorem has_core {k : Nat} {s : Finset Wire} (subset : s ⊆ initial)
    (used : Used ops goal k s) : core.toFinset ⊆ s := by
  intro w h
  obtain ⟨t,tm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨hpos,hneg,unique⟩ := demand_data t tm
  by_contra absent
  have pointwise : ∀ p ∈ s, p.getLsbD t.2.1.val ≤ p.getLsbD t.2.2.val := by
    intro p pm
    apply rise_false
    have pr : p ∈ raw := List.mem_toFinset.mp (subset pm)
    apply Bool.eq_false_iff.mpr
    intro rises
    exact absent ((unique p pr rises) ▸ pm)
  have impossible := build_order used.to_build pointwise
  rw [hpos,hneg] at impossible
  exact (by decide : ¬ true ≤ false) impossible

theorem initial_split :
    initial = insert (31 : Wire) (insert (1082401 : Wire) core.toFinset) := by
  decide +kernel

theorem initial_ten : initial.card = 10 := by decide +kernel

theorem starts_exhaustive {s : Finset Wire} (subset : s ⊆ initial)
    (essential : core.toFinset ⊆ s) (small : s.card ≤ 9) :
    ∃ src ∈ roots, src.toFinset = s := by
  have shape (w : Wire) (mem : w ∈ s) :
      w = 31 ∨ w = 1082401 ∨ w ∈ core.toFinset := by
    have included := subset mem
    rw [initial_split, Finset.mem_insert, Finset.mem_insert] at included
    exact included
  by_cases r : (31 : Wire) ∈ s <;> by_cases c : (1082401 : Wire) ∈ s
  · have all : initial ⊆ s := by
      intro w mem
      rw [initial_split, Finset.mem_insert, Finset.mem_insert] at mem
      rcases mem with rfl | rfl | common
      · exact r
      · exact c
      · exact essential common
    have count := Finset.card_le_card all
    rw [initial_ten] at count
    omega
  · refine ⟨core ++ [31], by simp [roots], Finset.Subset.antisymm ?_ ?_⟩
    · intro w hw
      rcases List.mem_append.mp (List.mem_toFinset.mp hw) with old | new
      · exact essential (List.mem_toFinset.mpr old)
      · exact (List.mem_singleton.mp new).symm ▸ r
    · intro w hw
      rcases shape w hw with rfl | rfl | common
      · simp
      · exact (c hw).elim
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp common))
  · refine ⟨core ++ [1082401], by simp [roots], Finset.Subset.antisymm ?_ ?_⟩
    · intro w hw
      rcases List.mem_append.mp (List.mem_toFinset.mp hw) with old | new
      · exact essential (List.mem_toFinset.mpr old)
      · exact (List.mem_singleton.mp new).symm ▸ c
    · intro w hw
      rcases shape w hw with rfl | rfl | common
      · exact (r hw).elim
      · simp
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp common))
  · refine ⟨core, by simp [roots], Finset.Subset.antisymm essential ?_⟩
    intro w hw
    rcases shape w hw with rfl | rfl | common
    · exact (r hw).elim
    · exact (c hw).elim
    · exact common

theorem excludes_of_roots (verified : Excludes 8 roots) :
    ¬ build ops goal 8 initial := by
  intro built
  obtain ⟨k, kbound, support, hsubset, used⟩ := extract_used ops goal 8 initial built
  have size := used.card_le
  obtain ⟨start,mem,eq⟩ := starts_exhaustive hsubset (has_core hsubset used) (by omega)
  exact verified start mem k kbound (eq.symm ▸ used)
end Mono124210

namespace Mono124210

def Tagged := List Wire × List Nat

def checks (fuel : Nat) (next : Array (List Wire)) (page : List Tagged) : Bool :=
  page.all fun item => check fuel next item.1 item.2

theorem page_excludes {fuel : Nat} {next : Array (List Wire)} {page : List Tagged}
    (checked : checks fuel next page = true)
    (tail : Excludes fuel next.toList) : Excludes (fuel+1) (page.map Prod.fst) := by
  intro source member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  exact validate (List.all_eq_true.mp checked entry present) tail

theorem append_excludes {n : Nat} {a b : List (List Wire)}
    (left : Excludes n a) (right : Excludes n b) : Excludes n (a ++ b) := by
  intro source member
  exact (List.mem_append.mp member).elim (left source) (right source)

end Mono124210

namespace ValueUpper124210

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (i j : Fin 6) : Bool := Nat.testBit 5269300480 (6 * i.val + j.val)

def witnessCircuit : Circuit :=
  ⟨[⟨.or, [1,9]⟩, ⟨.or, [3,7]⟩, ⟨.or, [4,8]⟩, ⟨.or, [2,14]⟩,
    ⟨.or, [13,10]⟩, ⟨.or, [14,10]⟩, ⟨.and, [12,17]⟩, ⟨.or, [16,11]⟩,
    ⟨.or, [19,5]⟩, ⟨.and, [15,20]⟩, ⟨.or, [18,21]⟩], 22⟩

theorem upper :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 11 ∧
      PEqualNP.Represents.Represents target C := by
  refine ⟨witnessCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witnessCircuit, Monotone2]
  · unfold NestedCover.ReadsBack
    decide +kernel

end ValueUpper124210

theorem complete (verified : Mono124210.Excludes 8 Mono124210.roots) :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨ValueUpper124210.upper, ?_⟩
  intro C basis _ represents
  by_contra tooSmall
  have bound : C.size ≤ 10 := by omega
  have built := Projection124210.physical_reduction C basis bound represents
  exact Mono124210.excludes_of_roots verified built

namespace Mono124210

def bank7 : Array (List Wire) := #[]

theorem bank7_ok : Excludes 1 bank7.toList := empty _

def m6p0 : List Tagged := [
  ([10685410,17318416,32668804],[362,244,244,181,181,362]),
  ([2165730,25838096,32668804],[362,244,244,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m6p0_check : checks 1 bank7 m6p0 = true := by decide +kernel

def bank6 : Array (List Wire) := (m6p0.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank6_ok : Excludes 2 bank6.toList := by

  unfold bank6

  exact (page_excludes m6p0_check bank7_ok)

def m5p0 : List Tagged := [
  ([2165730,9404416,17318416,32668804],[244,244,362,244,244,181,362,241,181,447,181,362]),
  ([1015808,10554338,17318416,32668804],[244,244,362,241,181,447,362,244,244,181,181,362]),
  ([1015808,2165730,25707024,32668804],[244,244,362,241,181,447,362,244,244,181,181,362]),
  ([2165730,8519680,17318416,32668804],[625,362,244,244,181,626,181,362]),
  ([31744,10685410,17318416,32641156],[244,281,281,362,181,625,362,244,244,181,181,362]),
  ([31744,2165730,25838096,32641156],[244,281,281,362,181,626,362,244,244,181,181,362]),
  ([3115074,8389600,17318416,32668804],[244,244,362,231,181,181,362,244,244,181,181,362]),
  ([992,11503682,17318416,32668804],[244,244,362,244,244,181,362,231,181,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p0_check : checks 2 bank6 m5p0 = true := by decide +kernel

def m5p1 : List Tagged := [
  ([992,3115074,25707024,32668804],[244,244,362,244,244,181,362,231,181,181,181,362]),
  ([2164802,8389600,17809936,32668804],[244,241,362,231,181,181,362,244,244,181,181,362]),
  ([992,10553410,17809936,32668804],[244,241,362,244,244,181,362,231,181,181,181,362]),
  ([992,2164802,26198544,32668804],[244,241,362,244,244,181,362,231,181,181,181,362]),
  ([2164802,8520672,17318416,32668804],[244,625,231,181,181,362,244,244,181,181,362]),
  ([992,10684482,17318416,32668804],[244,625,362,244,244,181,231,181,181,181,362]),
  ([992,2164802,25838096,32668804],[244,626,362,244,244,181,231,181,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p1_check : checks 2 bank6 m5p1 = true := by decide +kernel

def bank5 : Array (List Wire) := (m5p0.map Prod.fst ++ m5p1.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank5_ok : Excludes 3 bank5.toList := by

  unfold bank5

  exact (append_excludes (page_excludes m5p0_check bank6_ok) (page_excludes m5p1_check bank6_ok))

def m4p0 : List Tagged := [
  ([31744,2165730,9413608,17318416,32641156],[244,281,281,281,281,362,181,588,447,244,362,244,244,181,362,231,531,181,181,362]),
  ([3116002,4357252,8659944,17318416,32505856],[369,181,447,244,362,231,447,447,244,181,181,362,181,588,362,244,244,588,362,619]),
  ([31744,3116002,8659944,17318416,32641156],[447,281,244,281,281,362,181,588,447,244,362,231,588,181,362,244,244,181,181,362]),
  ([3116002,4357252,10824682,17318416,32505856],[369,181,447,244,362,231,447,447,244,181,181,362,181,588,362,244,244,588,362,619]),
  ([2296802,4357252,8659208,17318416,32505856],[244,181,244,288,362,244,244,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([2165730,4357252,8659208,17449488,32505856],[244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,447]),
  ([2165730,4357252,17809936,25977624,32505856],[244,181,447,244,288,244,244,531,181,447,181,369,181,588,447,363,447,447,531,588]),
  ([1015808,2165730,8388608,17318416,32668804],[244,244,625,362,241,181,447,626,362,244,244,181,627,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p0_check : checks 3 bank5 m4p0 = true := by decide +kernel

def m4p1 : List Tagged := [
  ([2165730,4357252,9404416,17318416,32505856],[244,181,244,244,362,244,244,531,181,447,181,362,181,625,362,241,447,447,362,619]),
  ([1015808,4357252,10554338,17318416,32505856],[181,447,244,244,362,241,447,244,181,181,362,181,626,362,244,244,531,362,619]),
  ([1015808,2165730,4357252,25707024,32505856],[244,244,181,447,362,241,447,244,181,362,244,244,531,181,362,181,627,362,597]),
  ([2165730,4357252,9412872,17318416,32641156],[244,281,244,244,362,244,244,531,281,447,281,362,281,588,362,363,531,447,362,362]),
  ([2165730,9412872,17318416,32537600,32641156],[244,244,362,244,244,281,244,181,362,363,281,447,181,447,281,362,181,362,181,588]),
  ([2165730,4329604,9404416,17318416,32537600],[244,181,244,244,362,244,244,281,181,447,362,181,625,362,241,281,447,281,362]),
  ([1015808,4329604,10554338,17318416,32537600],[181,447,244,244,362,241,447,244,181,362,181,626,362,244,244,281,281,362]),
  ([1015808,2165730,4329604,25707024,32537600],[244,244,181,447,362,241,447,244,181,362,244,244,281,362,181,627,281,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p1_check : checks 3 bank5 m4p1 = true := by decide +kernel

def m4p2 : List Tagged := [
  ([31744,3116002,10824682,17318416,32641156],[447,281,244,281,281,362,181,588,447,244,362,231,588,181,362,244,244,181,181,362]),
  ([31744,2165730,11512810,17318416,32641156],[244,281,447,281,281,362,181,588,362,244,244,181,362,231,619,181,181,362]),
  ([31744,2296802,8659208,17318416,32641156],[244,281,281,587,281,362,181,588,244,288,362,244,244,181,363,181,588,181,362]),
  ([31744,2165730,8790280,17318416,32641156],[244,281,281,587,281,362,181,588,244,288,362,244,244,181,363,181,447,181,362]),
  ([31744,2165730,8659208,17449488,32641156],[244,281,281,587,281,362,181,588,244,288,362,244,244,181,363,181,588,181,362]),
  ([2165730,9412872,17318416,32641156,32668804],[244,244,362,244,244,545,244,281,362,363,628,447,281,447,362,362,281,362]),
  ([31744,2165730,17318416,26207000,32641156],[244,281,281,369,281,369,181,588,288,244,447,244,244,181,181,619,181,447]),
  ([31744,2165730,8519680,17318416,32641156],[244,281,587,281,362,181,628,629,362,244,244,181,630,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p2_check : checks 3 bank5 m4p2 = true := by decide +kernel

def m4p3 : List Tagged := [
  ([31744,2165730,17809936,25977624,32641156],[244,281,281,369,281,369,181,588,447,244,288,244,244,181,447,363,181,447,181,588]),
  ([31744,2165730,9404416,17318416,32641156],[244,281,369,281,362,181,625,244,244,362,244,244,181,362,241,181,447,181,362]),
  ([31744,1015808,10554338,17318416,32641156],[369,244,281,281,362,181,626,244,244,362,241,181,447,362,244,244,181,181,362]),
  ([31744,1015808,2165730,25707024,32641156],[369,244,281,281,362,181,627,244,244,362,241,181,447,362,244,244,181,181,362]),
  ([31744,3115074,10824682,17318416,32641156],[447,281,244,281,281,362,181,588,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([31744,2165730,11512138,17318416,32641156],[244,281,447,281,281,362,181,588,244,244,362,244,244,181,362,231,181,181,181,362]),
  ([2165730,4357252,8659944,17809936,32505856],[369,181,288,288,362,231,588,531,281,181,181,362,181,588,362,231,531,588,362,447]),
  ([31744,2165730,8659944,17809936,32641156],[369,281,281,281,281,362,181,588,288,288,362,231,588,181,362,231,531,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p3_check : checks 3 bank5 m4p3 = true := by decide +kernel

def m4p4 : List Tagged := [
  ([3115074,4357252,8659944,17318416,32641156],[369,281,244,244,362,231,588,447,244,281,281,362,281,588,362,244,244,588,362,362]),
  ([3115074,8659944,17318416,32537600,32641156],[244,244,362,231,447,281,181,181,362,244,244,281,244,181,281,362,181,362,181,588]),
  ([31744,8659944,17318416,19909202,32641156],[244,281,281,369,447,281,181,588,597,244,447,244,244,181,181,619,181,181]),
  ([3115074,8659944,17318416,32641156,32668804],[244,244,362,231,588,447,369,281,362,244,244,588,244,281,362,362,281,362]),
  ([31744,2295874,8659944,17318416,32641156],[447,281,244,281,281,362,181,588,244,288,231,181,181,362,244,244,181,181,362]),
  ([31744,2164802,8791016,17318416,32641156],[369,281,244,281,281,362,181,588,244,288,231,181,181,362,244,244,181,181,362]),
  ([31744,2164802,8659944,17449488,32641156],[369,281,244,281,281,362,181,588,244,288,231,181,181,362,244,244,181,181,362]),
  ([31744,8659944,17809936,19483218,32641156],[244,281,281,369,545,281,181,588,447,244,288,244,244,181,447,231,181,447,181,181])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p4_check : checks 3 bank5 m4p4 = true := by decide +kernel

def m4p5 : List Tagged := [
  ([992,4357252,19909202,25977624,32505856],[244,181,447,244,597,244,531,181,181,181,369,181,588,447,231,447,447,531,588]),
  ([992,3115074,8388608,17318416,32668804],[244,244,631,362,244,244,181,632,362,231,181,181,633,181,362]),
  ([3115074,4357252,8389600,17318416,32505856],[181,181,244,244,362,231,447,447,244,181,181,362,181,631,362,244,244,531,362,619]),
  ([992,4357252,11503682,17318416,32505856],[244,181,244,244,362,244,531,181,181,181,362,181,632,362,231,447,447,362,619]),
  ([992,3115074,4357252,25707024,32505856],[244,244,244,181,362,244,531,181,181,362,231,447,447,181,362,181,633,362,597]),
  ([992,4357252,19909202,26207000,32505856],[244,181,288,244,597,244,531,181,181,181,369,181,588,288,231,588,531,531,588]),
  ([992,2164802,8388608,17809936,32668804],[244,241,634,362,244,244,181,635,362,231,181,181,636,181,362]),
  ([2164802,4357252,8389600,17809936,32505856],[181,181,244,241,362,231,288,531,244,181,181,362,181,634,362,244,244,531,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p5_check : checks 3 bank5 m4p5 = true := by decide +kernel

def m4p6 : List Tagged := [
  ([992,4357252,10553410,17809936,32505856],[244,181,244,241,362,244,531,181,181,181,362,181,635,362,231,288,531,362,447]),
  ([992,2164802,4357252,26198544,32505856],[244,241,244,181,362,244,531,181,181,362,231,288,531,181,362,181,636,362,447]),
  ([1015808,2164802,8389600,17318416,32668804],[447,631,244,362,634,181,447,244,626,231,181,181,362,244,244,181,181,362]),
  ([992,2164802,9404416,17318416,32668804],[244,625,244,362,244,244,181,447,632,231,181,181,362,636,181,447,181,362]),
  ([992,1015808,10553410,17318416,32668804],[244,244,626,362,244,244,181,447,632,362,635,181,447,231,181,181,181,362]),
  ([992,1015808,2164802,25707024,32668804],[244,244,627,362,244,244,181,447,633,362,636,181,447,231,181,181,181,362]),
  ([3115074,4329604,8389600,17318416,32537600],[181,181,244,244,362,231,447,281,244,181,362,181,631,362,244,244,281,281,362]),
  ([992,4329604,11503682,17318416,32537600],[244,181,244,244,362,244,281,181,181,362,181,632,362,231,447,281,281,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p6_check : checks 3 bank5 m4p6 = true := by decide +kernel

def m4p7 : List Tagged := [
  ([992,3115074,4329604,25707024,32537600],[244,244,244,181,362,244,281,181,181,362,231,447,281,362,181,633,281,362]),
  ([2164802,4329604,8389600,17809936,32537600],[181,244,241,362,231,369,281,244,181,181,362,181,634,362,244,244,281,281,362]),
  ([992,4329604,10553410,17809936,32537600],[244,181,244,241,362,244,281,181,181,362,181,635,362,231,369,281,281,362]),
  ([992,2164802,4329604,26198544,32537600],[244,241,244,181,362,244,281,181,362,231,369,281,181,362,181,636,281,362]),
  ([992,31744,19909202,25977624,32641156],[281,447,244,597,244,244,181,447,281,281,369,181,588,447,231,181,181,181,588]),
  ([31744,3115074,8389600,17318416,32641156],[447,281,281,281,362,181,631,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([992,31744,11503682,17318416,32641156],[281,244,244,362,244,244,181,447,281,281,362,181,632,362,231,181,181,181,362]),
  ([992,31744,3115074,25707024,32641156],[281,244,244,362,244,244,181,447,281,281,362,181,633,362,231,181,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p7_check : checks 3 bank5 m4p7 = true := by decide +kernel

def m4p8 : List Tagged := [
  ([992,31744,19483218,26207000,32641156],[281,288,244,447,244,244,181,545,281,281,369,181,588,447,231,181,181,181,447]),
  ([992,2164802,8519680,17318416,32668804],[244,628,637,362,244,244,181,638,231,181,181,639,181,362]),
  ([31744,2164802,8520672,17318416,32641156],[369,281,281,281,362,181,637,244,629,231,181,181,362,244,244,181,181,362]),
  ([992,31744,10684482,17318416,32641156],[281,244,629,362,244,244,181,447,281,281,362,181,638,231,181,181,181,362]),
  ([992,31744,2164802,25838096,32641156],[281,244,630,362,244,244,181,369,281,281,362,181,639,231,181,181,181,362]),
  ([992,31744,19909202,26207000,32641156],[281,288,244,597,244,244,181,545,281,281,369,181,588,288,231,181,181,181,588]),
  ([31744,2164802,8389600,17809936,32641156],[369,281,281,281,362,181,634,244,241,362,231,181,181,362,244,244,181,181,362]),
  ([992,31744,10553410,17809936,32641156],[281,244,241,362,244,244,181,369,281,281,362,181,635,362,231,181,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p8_check : checks 3 bank5 m4p8 = true := by decide +kernel

def m4p9 : List Tagged := [
  ([992,31744,2164802,26198544,32641156],[281,244,241,362,244,244,181,369,281,281,362,181,636,362,231,181,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p9_check : checks 3 bank5 m4p9 = true := by decide +kernel

def bank4 : Array (List Wire) := (m4p0.map Prod.fst ++ m4p1.map Prod.fst ++ m4p2.map Prod.fst ++ m4p3.map Prod.fst ++ m4p4.map Prod.fst ++ m4p5.map Prod.fst ++ m4p6.map Prod.fst ++ m4p7.map Prod.fst ++ m4p8.map Prod.fst ++ m4p9.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank4_ok : Excludes 4 bank4.toList := by

  unfold bank4

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m4p0_check bank5_ok) (page_excludes m4p1_check bank5_ok)) (page_excludes m4p2_check bank5_ok)) (page_excludes m4p3_check bank5_ok)) (page_excludes m4p4_check bank5_ok)) (page_excludes m4p5_check bank5_ok)) (page_excludes m4p6_check bank5_ok)) (page_excludes m4p7_check bank5_ok)) (page_excludes m4p8_check bank5_ok)) (page_excludes m4p9_check bank5_ok))

def m3p0 : List Tagged := [
  ([1016800,2165730,4357252,8659208,17318416,32505856],[447,244,281,181,447,438,362,231,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([31744,131200,2165730,8659208,17318416,32505856],[438,244,281,281,283,281,362,588,244,181,438,444,447,244,288,362,244,244,531,363,531,588,362,619]),
  ([31744,2165730,4329604,9413608,17318416,32505856],[244,281,181,438,281,281,281,362,588,244,181,447,244,362,244,244,531,597,181,362,181,625,362,231,447,447,362,619]),
  ([31744,1016800,2165730,8659208,17318416,32641156],[281,244,281,281,587,281,362,181,588,447,244,447,625,362,231,588,181,244,288,362,244,244,181,363,181,588,181,362]),
  ([1016800,2164802,4357252,8659944,17318416,32505856],[447,626,281,181,447,244,362,231,447,181,181,244,288,231,588,531,244,181,181,362,181,588,362,244,244,588,362,619]),
  ([31744,3116002,4329604,8659944,17318416,32505856],[447,281,181,626,244,281,281,362,588,288,181,447,244,362,231,447,447,244,181,362,181,627,362,244,244,588,362,619]),
  ([31744,131200,2164802,8659944,17318416,32505856],[438,369,281,244,281,281,362,588,181,244,181,444,447,244,288,231,588,531,362,244,244,588,362,619]),
  ([31744,1016800,2164802,8659944,17318416,32641156],[281,369,281,244,281,281,362,181,588,447,627,447,244,362,231,588,181,244,288,231,181,181,362,244,244,181,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p0_check : checks 4 bank4 m3p0 = true := by decide +kernel

def m3p1 : List Tagged := [
  ([992,3116002,4357252,8659208,17318416,32505856],[244,181,244,626,362,244,531,369,181,447,288,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,131200,2164802,8682760,17318416,32505856],[244,181,244,283,244,281,362,244,531,181,438,444,447,369,281,231,588,531,281,362,281,588,362,619]),
  ([992,31744,3116002,8659208,17318416,32641156],[281,244,627,362,244,244,181,447,281,281,587,281,362,181,588,447,288,362,231,588,181,363,181,588,181,362]),
  ([992,31744,2164802,9413608,17318416,32641156],[281,244,625,362,244,244,181,369,281,281,281,281,362,181,588,447,288,231,181,181,362,231,531,181,181,362]),
  ([2165730,3116002,4357252,8659208,17318416,32505856],[244,181,244,628,362,244,244,531,369,181,447,438,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([131072,2165730,4357252,8659208,17318416,32505856],[629,438,630,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([1015808,2165730,4357252,9412872,17318416,32505856],[244,244,181,369,362,241,619,244,181,244,244,362,244,244,531,181,369,181,362,181,588,362,363,531,588,362,619]),
  ([2165730,4357252,8659208,17318416,17809936,32505856],[244,181,244,288,288,244,447,244,244,531,181,597,181,369,181,447,181,588,631,447,438,531,588,588,619,447,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p1_check : checks 4 bank4 m3p1 = true := by decide +kernel

def m3p2 : List Tagged := [
  ([1015808,2165730,4357252,10824682,17318416,32505856],[447,628,181,447,447,438,362,241,447,369,181,362,231,588,531,369,181,181,362,181,588,362,231,619,588,362,619]),
  ([1015808,2165730,8659208,17318416,32505856,32668804],[244,244,447,438,362,241,447,181,447,244,288,362,244,244,545,244,181,363,632,588,181,597,362,620,181,362]),
  ([1015808,2165730,4357252,17318416,25977624,32505856],[244,244,181,447,447,631,447,438,447,244,181,288,244,288,244,244,531,181,369,181,369,181,588,588,619,531,588]),
  ([1015808,2165730,4357252,8388608,17318416,32505856],[244,244,181,447,633,362,241,447,244,181,634,362,244,244,531,597,181,362,181,632,635,362,619]),
  ([2165730,4329604,4357252,9412872,17318416,32505856],[244,177,244,281,244,244,362,244,244,531,597,447,362,588,636,281,447,281,362,281,588,362,363,447,447,362,619]),
  ([1015808,2165730,4357252,8659208,17318416,32641156],[244,244,281,447,447,636,362,241,588,447,244,281,244,288,362,244,244,531,281,597,281,362,281,588,363,531,588,362,362]),
  ([1015808,2165730,4357252,8682760,17318416,32505856],[244,244,181,447,447,438,362,241,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,231,362,531,588,362,619]),
  ([2165730,4329604,9412872,17318416,32505856,32537600],[244,181,244,244,362,244,244,545,244,281,181,447,362,181,637,181,438,362,363,447,447,281,447,362,620,281,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p2_check : checks 4 bank4 m3p2 = true := by decide +kernel

def m3p3 : List Tagged := [
  ([1015808,2165730,8659208,17318416,32537600,32641156],[244,244,447,637,362,241,447,181,447,244,288,362,244,244,281,244,181,363,281,597,181,588,281,362,181,362,181,588]),
  ([1015808,2165730,4329604,8388608,17318416,32537600],[244,244,181,447,638,362,241,447,244,181,639,362,244,244,281,597,362,181,632,640,281,362]),
  ([31744,3116002,4329604,10824682,17318416,32505856],[447,281,181,628,244,281,281,362,588,288,181,447,244,362,231,447,447,244,181,362,181,641,362,244,244,588,362,619]),
  ([31744,2165730,4329604,11512810,17318416,32505856],[244,281,181,438,447,281,281,362,588,244,181,362,244,244,531,597,181,362,181,642,362,231,447,447,362,619]),
  ([31744,2165730,3116002,8659208,17318416,32641156],[244,281,447,281,281,587,281,362,181,588,244,641,362,244,244,181,447,642,362,231,588,181,363,181,588,181,362]),
  ([31744,2296802,4329604,8659208,17318416,32505856],[244,281,181,629,281,283,281,362,588,244,181,244,288,362,244,244,447,597,362,181,643,363,531,588,362,619]),
  ([31744,2165730,4329604,8790280,17318416,32505856],[244,281,181,438,281,283,281,362,588,244,181,244,288,362,244,244,531,181,447,362,181,644,363,447,447,362,619]),
  ([31744,2165730,4329604,8659208,17449488,32505856],[244,281,181,630,281,283,281,362,588,244,181,244,288,362,244,244,531,597,181,362,181,645,363,531,588,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p3_check : checks 4 bank4 m3p3 = true := by decide +kernel

def m3p4 : List Tagged := [
  ([31744,131072,2165730,8659208,17318416,32641156],[437,244,281,281,587,281,362,181,588,643,644,645,244,288,362,244,244,181,363,181,588,181,362]),
  ([31744,2165730,9412872,17318416,32641156],[244,244,369,281,288,281,281,447,281,369,587,369,281,231,281,362,362,369,181,181,281,588,588,646,244,447,244,244,642,244,362,362,288,244,231,244,244,588,244,181,181,545,362,362,447,363,363,647,181,181,648,447,588,447,181,181,362,362,619,362]),
  ([31744,2165730,9412872,17318416,32505856,32641156],[244,281,281,369,281,362,637,181,438,244,244,362,244,244,545,244,181,362,363,447,447,181,447,362,620,181,362]),
  ([31744,2165730,4329604,9412872,17318416,32641156],[244,281,281,636,281,369,281,362,281,588,244,177,244,244,362,244,244,531,597,447,362,362,363,531,447,362,362]),
  ([31744,2165730,4329604,17318416,26207000,32505856],[244,281,181,438,281,369,281,369,588,244,181,288,244,447,244,244,531,444,181,447,181,647,588,619,447,447]),
  ([31744,2165730,8659208,9412872,17318416,32641156],[244,281,281,283,281,369,281,362,181,588,244,288,244,244,362,244,244,181,363,181,588,362,363,181,447,181,362]),
  ([31744,1015808,2165730,9412872,17318416,32641156],[369,244,281,281,369,281,362,181,588,244,244,362,241,181,619,244,244,362,244,244,181,362,363,181,588,181,362]),
  ([31744,2165730,8659208,17318416,17809936,32641156],[244,281,281,587,281,369,281,369,181,588,244,288,288,244,447,244,244,181,649,447,647,181,588,181,619,181,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p4_check : checks 4 bank4 m3p4 = true := by decide +kernel

def m3p5 : List Tagged := [
  ([31744,2165730,4329604,17809936,25977624,32505856],[244,281,181,631,281,369,281,369,588,244,181,447,244,288,244,244,531,181,447,597,181,649,447,363,447,447,531,588]),
  ([31744,1015808,2165730,10824682,17318416,32641156],[369,369,281,369,281,281,362,181,588,447,641,447,642,362,241,181,447,362,231,588,181,362,231,619,181,181,362]),
  ([1015808,2165730,8659208,17318416,32641156,32668804],[244,244,447,646,362,241,588,447,281,447,244,288,362,244,244,545,244,281,363,632,588,281,597,362,362,281,362]),
  ([31744,1015808,2165730,17318416,25977624,32641156],[369,244,281,281,369,281,369,181,588,244,244,447,649,447,647,181,447,288,244,288,244,244,181,181,619,181,588]),
  ([31744,1015808,2165730,8388608,17318416,32641156],[369,244,281,587,281,362,181,632,244,244,650,362,241,181,447,651,362,244,244,181,652,181,362]),
  ([1015808,2165730,4329604,8420352,17318416,32505856],[244,244,181,447,369,362,241,447,244,181,244,281,362,244,244,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([31744,2165730,4329604,9404416,17318416,32505856],[244,281,181,633,369,281,362,638,244,181,244,244,362,244,244,531,181,447,362,181,650,362,241,447,447,362,619]),
  ([31744,1015808,4329604,10554338,17318416,32505856],[369,181,634,244,281,281,362,639,181,447,244,244,362,241,447,244,181,362,181,651,362,244,244,531,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p5_check : checks 4 bank4 m3p5 = true := by decide +kernel

def m3p6 : List Tagged := [
  ([31744,1015808,2165730,4329604,25707024,32505856],[369,244,281,181,635,281,362,640,244,244,181,447,362,241,447,244,181,362,244,244,531,362,181,652,362,597]),
  ([2165730,3115074,4357252,8659208,17318416,32505856],[244,244,244,181,244,188,362,244,244,531,181,181,447,438,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([1015808,2165730,4357252,10824010,17318416,32505856],[244,244,181,447,447,438,362,241,447,244,181,244,288,362,244,244,531,181,181,181,362,181,588,231,619,588,362,619]),
  ([2165730,3115074,4329604,8682760,17318416,32505856],[244,244,244,181,244,281,362,244,244,531,181,181,447,281,362,231,447,447,181,597,362,181,587,281,362,281,588,362,619]),
  ([31744,3115074,4329604,10824682,17318416,32505856],[447,281,181,188,244,281,281,362,588,181,181,244,244,362,231,447,447,244,181,362,181,653,362,244,244,588,362,619]),
  ([31744,2165730,4329604,11512138,17318416,32505856],[244,281,181,438,447,281,281,362,588,244,181,244,244,362,244,244,531,181,181,362,181,654,362,231,447,447,362,619]),
  ([31744,2165730,3115074,8659208,17318416,32641156],[244,281,447,281,281,587,281,362,181,588,244,244,244,653,362,244,244,181,447,654,362,231,181,181,363,181,588,181,362]),
  ([31744,2164802,2165730,9412872,17318416,32641156],[369,281,244,281,281,369,281,362,181,588,447,654,231,181,181,244,244,362,244,244,181,362,363,181,447,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p6_check : checks 4 bank4 m3p6 = true := by decide +kernel

def m3p7 : List Tagged := [
  ([31744,1015808,2165730,10824010,17318416,32641156],[369,244,281,369,281,281,362,181,588,244,244,447,654,362,241,181,447,244,288,362,244,244,181,231,181,181,181,362]),
  ([31744,1015808,2164802,10824682,17318416,32641156],[369,369,281,244,281,281,362,181,588,447,653,244,244,362,241,181,447,231,181,181,362,244,244,181,181,362]),
  ([1015808,2165730,4357252,8659944,17318416,32505856],[447,626,181,447,447,438,362,655,447,369,181,288,288,362,231,588,531,281,181,181,362,181,588,362,231,531,588,362,619]),
  ([31744,2165730,4329604,8659944,17809936,32505856],[369,281,181,655,281,281,281,362,588,288,181,288,288,362,231,588,531,597,181,181,362,181,656,362,231,531,588,362,447]),
  ([31744,1015808,2165730,8659944,17318416,32641156],[369,369,281,281,281,281,362,181,588,447,627,447,625,362,656,181,447,288,288,362,231,588,181,362,231,531,181,181,362]),
  ([992,2165730,4357252,8659208,17809936,32505856],[281,181,597,655,362,231,531,369,181,288,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,447]),
  ([992,31744,2165730,9412872,17318416,32641156],[281,447,625,362,231,588,181,369,281,281,369,281,362,181,588,447,288,362,231,588,181,362,363,181,447,181,362]),
  ([992,31744,2165730,8659208,17809936,32641156],[281,597,656,362,231,588,181,369,281,281,587,281,362,181,588,288,288,362,231,588,181,362,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p7_check : checks 4 bank4 m3p7 = true := by decide +kernel

def m3p8 : List Tagged := [
  ([3115074,4329604,4357252,8659944,17318416,32505856],[288,447,369,281,244,244,362,231,447,447,244,597,362,588,657,244,281,281,362,281,588,362,244,244,588,362,619]),
  ([1015808,2164802,4357252,8659944,17318416,32641156],[447,657,281,447,244,244,362,243,588,447,369,281,244,288,231,588,531,244,281,281,362,281,588,362,244,244,588,362,362]),
  ([3115074,4329604,8659944,17318416,32505856,32537600],[181,181,244,244,362,231,447,447,447,281,244,181,362,181,658,181,188,362,244,244,588,244,281,362,620,281,362]),
  ([1015808,2164802,8659944,17318416,32537600,32641156],[447,658,244,244,362,243,447,181,447,244,288,231,369,281,181,181,362,244,244,281,244,181,281,362,181,362,181,588]),
  ([31744,4329604,8659944,17318416,19909202,32505856],[181,188,244,281,281,369,447,281,588,244,181,444,181,181,181,659,597,244,447,244,244,588,588,619,447,447]),
  ([31744,3115074,8659944,17318416,32641156],[447,447,369,281,288,281,244,244,281,281,587,281,281,231,281,362,362,369,181,181,281,588,588,660,244,244,447,244,244,288,362,362,447,231,231,659,181,181,288,181,181,447,362,362,597,244,231,244,244,531,244,181,181,597,181,181,362,362,619,362]),
  ([31744,3115074,8659944,17318416,32505856,32641156],[447,281,244,281,281,362,658,181,188,244,244,362,231,447,447,181,181,362,244,244,597,244,181,362,620,181,362]),
  ([31744,3115074,4329604,8659944,17318416,32641156],[447,281,281,657,244,281,281,362,281,588,288,447,244,244,362,231,588,447,244,597,362,362,244,244,588,362,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p8_check : checks 4 bank4 m3p8 = true := by decide +kernel

def m3p9 : List Tagged := [
  ([31744,2164802,3115074,8659944,17318416,32641156],[369,281,447,281,244,281,281,362,181,588,244,653,231,181,181,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([31744,1015808,3115074,8659944,17318416,32641156],[369,369,281,244,281,281,362,181,588,244,244,362,243,181,619,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([31744,2295874,4329604,8659944,17318416,32505856],[447,281,181,188,244,281,281,362,588,181,181,244,288,231,447,447,244,181,362,181,661,362,244,244,588,362,619]),
  ([31744,2164802,4329604,8791016,17318416,32505856],[369,281,181,438,244,281,281,362,588,181,244,288,231,588,531,244,181,362,181,662,362,244,244,447,362,619]),
  ([31744,2164802,4329604,8659944,17449488,32505856],[369,281,181,188,244,281,281,362,588,181,244,288,231,588,531,244,181,181,362,181,663,362,244,244,588,362,447]),
  ([31744,131072,2164802,8659944,17318416,32641156],[437,369,281,244,281,281,362,181,588,661,662,663,244,288,231,181,181,362,244,244,181,181,362]),
  ([31744,2164802,8659944,9413608,17318416,32641156],[369,281,244,281,281,281,281,362,181,588,244,288,447,288,231,181,181,362,244,244,181,362,231,531,181,181,362]),
  ([31744,4329604,8659944,17809936,19483218,32505856],[181,188,244,281,281,369,545,281,588,244,181,181,447,181,181,664,447,244,288,244,244,588,447,231,447,447,588,531])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p9_check : checks 4 bank4 m3p9 = true := by decide +kernel

def m3p10 : List Tagged := [
  ([31744,2164802,8659944,17318416,17809936,32641156],[369,281,244,281,281,369,281,369,181,588,244,288,664,447,659,181,181,597,244,447,244,244,181,181,619,181,447]),
  ([31744,1015808,8659944,17318416,19483218,32641156],[369,244,281,281,369,545,281,181,588,244,244,447,664,447,659,181,447,597,244,288,244,244,181,181,619,181,181]),
  ([1015808,2164802,8659944,17318416,32641156,32668804],[447,660,244,244,362,243,588,447,281,447,244,288,231,588,545,369,281,362,244,244,588,244,281,362,362,281,362]),
  ([1015808,2164802,8659944,8682760,17318416,32641156],[447,293,244,244,281,369,362,243,181,447,244,288,369,281,231,181,181,244,281,362,244,244,181,281,362,181,588,181,362]),
  ([31744,3115074,8659208,8659944,17318416,32641156],[447,281,281,293,244,281,281,362,181,588,447,288,244,244,362,231,181,181,363,181,588,362,244,244,181,181,362]),
  ([31744,2164802,8659944,9412872,17318416,32641156],[369,281,244,281,281,369,281,362,181,588,244,288,447,288,231,181,181,244,244,362,244,244,181,362,363,181,447,181,362]),
  ([992,3115074,4357252,8659944,17318416,32505856],[447,626,281,181,362,231,531,181,181,447,288,362,231,447,447,281,181,181,362,181,588,362,231,531,588,362,619]),
  ([992,2164802,4357252,8659944,17809936,32505856],[288,655,281,181,362,231,531,181,181,288,288,362,231,588,531,281,181,181,362,181,588,362,231,531,588,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p10_check : checks 4 bank4 m3p10 = true := by decide +kernel

def m3p11 : List Tagged := [
  ([992,31744,3115074,8659944,17318416,32641156],[281,447,627,362,231,588,181,447,281,281,281,281,362,181,588,447,288,362,231,181,181,362,231,531,181,181,362]),
  ([992,31744,2164802,8659944,17809936,32641156],[281,288,656,362,231,588,181,369,281,281,281,281,362,181,588,288,288,362,231,181,181,362,231,531,181,181,362]),
  ([992,3115074,4357252,11512138,17318416,32505856],[244,244,244,181,244,244,362,244,531,181,181,362,231,588,531,181,181,181,362,181,588,362,231,619,588,362,619]),
  ([992,4357252,8659208,17318416,19909202,32505856],[244,181,244,188,177,244,447,244,531,181,597,181,369,181,181,181,588,665,447,288,531,588,588,619,447,447]),
  ([992,3115074,8659208,17318416,32505856,32668804],[244,244,244,188,362,244,197,244,181,447,288,362,231,447,447,181,181,363,666,588,181,597,362,620,181,362]),
  ([992,3115074,4357252,17318416,25977624,32505856],[244,244,244,181,363,244,597,244,531,181,181,447,665,447,288,447,447,181,369,181,369,181,588,588,619,531,588]),
  ([992,3115074,4357252,8388608,17318416,32505856],[244,244,244,181,667,362,244,531,181,181,668,362,231,447,447,597,181,362,181,666,669,362,619]),
  ([992,3115074,4357252,10824010,17318416,32505856],[244,244,244,181,244,188,362,244,531,181,181,447,288,362,231,447,447,181,181,181,362,181,588,231,619,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p11_check : checks 4 bank4 m3p11 = true := by decide +kernel

def m3p12 : List Tagged := [
  ([992,3115074,4357252,9412872,17318416,32505856],[244,244,244,181,244,244,362,244,531,181,181,288,288,362,231,588,531,181,369,181,362,181,588,362,363,531,588,362,619]),
  ([992,3115074,4357252,8659208,17809936,32505856],[244,244,244,181,244,188,362,244,531,181,181,288,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,619]),
  ([132064,2164802,4357252,8659208,17318416,32505856],[244,629,244,181,244,438,362,244,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,2295874,4357252,8659208,17318416,32505856],[244,629,244,181,244,188,362,244,531,181,181,288,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,2164802,4357252,8659208,17449488,32505856],[244,630,244,181,244,188,362,244,531,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,447]),
  ([992,2164802,4357252,9412872,17809936,32505856],[244,241,244,181,244,244,362,244,531,181,181,288,288,362,231,588,531,181,369,181,362,181,588,362,363,531,588,362,619]),
  ([992,2164802,4357252,10824010,17809936,32505856],[244,241,244,181,244,241,362,244,531,181,181,362,231,588,531,181,181,181,362,181,588,362,231,619,588,362,447]),
  ([992,4357252,8659208,17809936,19909202,32505856],[244,181,244,188,177,244,288,244,531,181,597,181,369,181,181,181,588,231,670,288,288,531,588,588,619,588,531])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p12_check : checks 4 bank4 m3p12 = true := by decide +kernel

def m3p13 : List Tagged := [
  ([992,2164802,8659208,17809936,32505856,32668804],[244,241,244,188,362,244,197,244,181,288,362,231,588,545,181,181,362,363,671,588,181,597,362,447,181,362]),
  ([992,2164802,4357252,17809936,26207000,32505856],[244,241,244,181,363,244,597,244,531,181,181,288,670,288,288,588,531,181,369,181,369,181,588,588,619,531,588]),
  ([992,2164802,4357252,8388608,17809936,32505856],[244,241,244,181,672,362,244,531,181,181,673,362,231,288,531,597,181,362,181,671,674,362,447]),
  ([992,4357252,8659208,17809936,19483218,32505856],[244,181,244,188,447,244,288,244,531,181,597,181,447,181,181,181,588,447,438,288,531,588,447,231,447,447,588,531]),
  ([992,2164802,4357252,17809936,25977624,32505856],[244,631,244,181,447,244,597,244,531,181,181,447,665,288,588,531,181,447,181,369,181,588,447,363,447,447,531,588]),
  ([992,1015808,4357252,19483218,25977624,32505856],[244,244,181,288,244,597,244,531,181,447,447,665,447,438,447,181,181,181,369,181,588,288,231,588,531,531,588]),
  ([992,1015808,2164802,8388608,17318416,32668804],[244,244,632,675,362,244,244,181,447,666,676,362,671,181,447,677,231,181,181,678,181,362]),
  ([1015808,2164802,4357252,8389600,17318416,32505856],[447,667,181,447,244,362,672,447,181,181,244,634,231,288,531,244,181,181,362,181,675,362,244,244,531,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p13_check : checks 4 bank4 m3p13 = true := by decide +kernel

def m3p14 : List Tagged := [
  ([992,2164802,4357252,9404416,17318416,32505856],[244,633,244,181,244,362,244,531,181,181,447,668,231,288,531,181,447,181,362,181,676,362,674,447,447,362,619]),
  ([992,1015808,4357252,10553410,17318416,32505856],[244,244,181,244,634,362,244,531,181,447,447,668,362,673,447,181,181,181,362,181,677,231,288,531,362,619]),
  ([992,1015808,2164802,4357252,25707024,32505856],[244,244,635,244,181,362,244,531,447,669,181,447,362,674,447,181,181,231,288,531,181,362,181,678,362,597]),
  ([992,3115074,4357252,8659208,17318416,32641156],[244,244,244,281,244,657,362,244,244,531,369,281,447,288,362,231,588,447,281,597,281,362,281,588,363,531,588,362,362]),
  ([992,2164802,4357252,9412872,17318416,32641156],[244,636,244,281,244,244,362,244,244,531,369,281,447,288,231,588,531,281,447,281,362,281,588,362,363,531,447,362,362]),
  ([992,2164802,4357252,8659208,17809936,32641156],[244,241,244,281,244,243,362,244,244,531,369,281,288,362,231,588,531,281,597,281,362,281,588,362,363,531,588,362,362]),
  ([992,3115074,4357252,8682760,17318416,32505856],[244,244,244,181,244,188,362,244,531,181,181,447,288,362,231,447,447,181,597,181,362,181,588,231,362,531,588,362,619]),
  ([992,2164802,4357252,8682760,17809936,32505856],[244,241,244,181,244,188,362,244,531,181,181,597,288,362,231,588,531,181,597,181,362,181,588,447,362,531,588,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p14_check : checks 4 bank4 m3p14 = true := by decide +kernel

def m3p15 : List Tagged := [
  ([132064,2164802,4329604,8682760,17318416,32505856],[244,283,244,181,244,281,362,244,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,2295874,4329604,8682760,17318416,32505856],[244,283,244,181,244,281,362,244,531,181,181,447,281,231,447,447,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,2164802,4329604,8682760,17449488,32505856],[244,283,244,181,244,281,362,244,531,181,369,281,231,588,531,181,597,181,362,181,587,281,362,281,588,362,447]),
  ([992,4329604,8682760,17809936,19483218,32505856],[244,181,244,281,447,244,288,244,531,181,597,181,447,181,181,587,281,369,597,281,281,588,447,231,447,447,588,531]),
  ([992,2164802,8682760,9412872,17318416,32641156],[244,283,244,281,244,244,362,244,244,181,369,281,447,288,231,181,181,281,369,281,362,181,588,362,363,181,447,181,362]),
  ([992,3115074,8659208,17318416,32537600,32641156],[244,244,244,658,362,244,281,244,181,447,288,362,231,447,281,181,181,363,281,597,181,588,281,362,181,362,181,588]),
  ([992,3115074,4329604,8388608,17318416,32537600],[244,244,244,181,679,362,244,281,181,181,680,362,231,447,281,597,362,181,666,681,281,362]),
  ([992,2164802,9412872,17318416,32537600,32641156],[244,637,244,244,362,244,281,244,181,447,288,231,369,281,181,181,362,363,281,447,181,447,281,362,181,362,181,588])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p15_check : checks 4 bank4 m3p15 = true := by decide +kernel

def m3p16 : List Tagged := [
  ([992,2164802,8659208,17809936,32537600,32641156],[244,241,244,243,362,244,281,244,181,288,362,231,369,281,181,181,362,363,281,597,181,588,281,362,181,362,181,588]),
  ([992,2164802,4329604,8388608,17809936,32537600],[244,241,244,181,682,362,244,281,181,683,362,231,369,281,597,181,362,181,671,684,281,362]),
  ([1015808,2164802,4329604,8389600,17318416,32537600],[447,679,181,447,244,362,682,447,181,244,639,231,369,281,244,181,362,181,675,362,244,244,281,281,362]),
  ([992,2164802,4329604,9404416,17318416,32537600],[244,638,244,181,244,362,244,281,181,447,680,231,369,281,181,447,362,181,676,362,684,281,447,281,362]),
  ([992,1015808,4329604,10553410,17318416,32537600],[244,244,181,244,639,362,244,281,181,447,447,680,362,683,447,181,362,181,677,231,369,281,281,362]),
  ([992,1015808,2164802,4329604,25707024,32537600],[244,244,640,244,181,362,244,281,447,681,181,447,362,684,447,181,231,369,281,362,181,678,281,362]),
  ([992,31744,3115074,11512138,17318416,32641156],[281,244,244,244,244,362,244,244,181,369,281,369,281,281,362,181,588,362,231,181,181,362,231,181,181,181,362]),
  ([992,31744,8659208,17318416,19909202,32641156],[281,244,659,177,244,447,244,244,181,281,587,281,369,447,281,181,588,685,447,288,181,588,181,619,181,181])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p16_check : checks 4 bank4 m3p16 = true := by decide +kernel

def m3p17 : List Tagged := [
  ([992,31744,4329604,19909202,25977624,32505856],[281,244,181,447,244,597,244,531,181,665,447,281,281,369,588,181,181,597,181,685,447,231,447,447,531,588]),
  ([992,3115074,8659208,17318416,32641156,32668804],[244,244,244,660,362,244,244,177,244,281,447,288,362,231,588,447,369,281,363,666,588,281,597,362,362,281,362]),
  ([992,31744,3115074,17318416,25977624,32641156],[281,244,244,363,244,597,244,244,181,447,281,281,369,281,369,181,588,447,685,447,288,181,181,181,619,181,588]),
  ([992,31744,3115074,8388608,17318416,32641156],[281,244,244,686,362,244,244,181,447,281,587,281,362,181,666,687,362,231,181,181,688,181,362]),
  ([31744,3115074,4329604,8389600,17318416,32505856],[447,281,181,667,281,281,362,679,181,181,244,244,362,231,447,447,244,181,362,181,686,362,244,244,531,362,619]),
  ([992,3115074,4329604,8420352,17318416,32505856],[244,244,244,181,281,362,244,531,181,181,447,281,362,231,447,447,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,31744,4329604,11503682,17318416,32505856],[281,244,181,244,244,362,244,531,181,668,447,281,281,362,680,181,181,362,181,687,362,231,447,447,362,619]),
  ([992,31744,3115074,4329604,25707024,32505856],[281,244,244,244,181,362,244,531,447,281,181,669,281,362,681,181,181,362,231,447,447,362,181,688,362,597])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p17_check : checks 4 bank4 m3p17 = true := by decide +kernel

def m3p18 : List Tagged := [
  ([992,31744,3115074,10824010,17318416,32641156],[281,244,244,244,653,362,244,244,181,447,281,369,281,281,362,181,588,447,288,362,231,181,181,231,181,181,181,362]),
  ([992,31744,2164802,11512138,17318416,32641156],[281,244,654,244,244,362,244,244,181,369,281,447,281,281,362,181,588,231,181,181,362,231,181,181,181,362]),
  ([992,31744,3115074,9412872,17318416,32641156],[281,244,244,244,244,362,244,244,181,369,281,281,369,281,362,181,588,288,288,362,231,181,181,362,363,181,588,181,362]),
  ([992,31744,3115074,8659208,17809936,32641156],[281,244,244,244,243,362,244,244,181,369,281,281,587,281,362,181,588,288,288,362,231,181,181,362,363,181,588,181,362]),
  ([31744,132064,2164802,8659208,17318416,32641156],[281,369,281,281,587,281,362,181,588,244,643,244,662,362,244,244,181,288,231,181,181,363,181,588,181,362]),
  ([992,31744,2295874,8659208,17318416,32641156],[281,244,643,244,661,362,244,244,181,447,281,281,587,281,362,181,588,288,231,181,181,363,181,588,181,362]),
  ([992,31744,2164802,8790280,17318416,32641156],[281,244,644,244,662,362,244,244,181,369,281,281,587,281,362,181,588,288,231,181,181,363,181,447,181,362]),
  ([992,31744,2164802,8659208,17449488,32641156],[281,244,645,244,663,362,244,244,181,369,281,281,587,281,362,181,588,288,231,181,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p18_check : checks 4 bank4 m3p18 = true := by decide +kernel

def m3p19 : List Tagged := [
  ([992,31744,9412872,17318416,19483218,32641156],[281,244,244,177,244,288,244,244,181,281,369,281,369,545,281,181,588,447,689,447,288,181,447,181,619,181,181]),
  ([992,31744,4329604,19483218,26207000,32505856],[281,244,181,288,244,447,244,531,181,438,545,281,281,369,588,181,181,447,181,689,447,231,588,531,447,447]),
  ([992,2164802,9412872,17318416,32641156,32668804],[244,646,244,244,362,244,244,177,244,281,447,288,231,588,545,369,281,362,363,690,447,281,447,362,362,281,362]),
  ([992,31744,2164802,17318416,26207000,32641156],[281,244,647,363,244,447,244,244,181,369,281,281,369,281,369,181,588,689,447,288,181,181,181,619,181,447]),
  ([992,31744,2164802,8519680,17318416,32641156],[281,244,648,691,362,244,244,181,369,281,587,281,362,181,690,692,231,181,181,693,181,362]),
  ([992,31744,2164802,9412872,17809936,32641156],[281,244,241,244,244,362,244,244,181,369,281,281,369,281,362,181,588,288,288,362,231,181,181,362,363,181,588,181,362]),
  ([992,31744,2164802,10824010,17809936,32641156],[281,244,241,244,241,362,244,244,181,369,281,369,281,281,362,181,588,362,231,181,181,362,231,181,181,181,362]),
  ([992,31744,8659208,17809936,19909202,32641156],[281,244,243,177,244,288,244,244,181,281,587,281,369,545,281,181,588,231,694,288,288,181,588,181,619,181,181])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p19_check : checks 4 bank4 m3p19 = true := by decide +kernel

def m3p20 : List Tagged := [
  ([992,31744,4329604,19909202,26207000,32505856],[281,244,181,288,244,597,244,531,181,670,545,281,281,369,588,181,181,181,597,181,694,288,231,588,531,531,588]),
  ([992,2164802,8659208,17809936,32641156,32668804],[244,241,244,243,362,244,244,177,244,281,288,362,231,588,545,369,281,362,363,671,588,281,597,362,362,281,362]),
  ([992,31744,2164802,17809936,26207000,32641156],[281,244,241,363,244,597,244,244,181,369,281,281,369,281,369,181,588,288,694,288,288,181,181,181,619,181,588]),
  ([992,31744,2164802,8388608,17809936,32641156],[281,244,241,695,362,244,244,181,369,281,587,281,362,181,671,696,362,231,181,181,697,181,362]),
  ([31744,2164802,4329604,8389600,17809936,32505856],[369,281,181,672,281,281,362,682,181,244,241,362,231,288,531,244,181,181,362,181,695,362,244,244,531,362,447]),
  ([992,2164802,4329604,8420352,17809936,32505856],[244,241,244,181,281,362,244,531,181,369,281,362,231,588,531,181,597,181,362,181,587,281,362,281,588,362,447]),
  ([992,31744,4329604,10553410,17809936,32505856],[281,244,181,244,241,362,244,531,181,673,369,281,281,362,683,181,181,362,181,696,362,231,288,531,362,447]),
  ([992,31744,2164802,4329604,26198544,32505856],[281,244,241,244,181,362,244,531,369,281,181,674,281,362,684,181,362,231,288,531,181,362,181,697,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p20_check : checks 4 bank4 m3p20 = true := by decide +kernel

def m3p21 : List Tagged := [
  ([992,31744,8659208,17809936,19483218,32641156],[281,244,664,447,244,288,244,244,181,281,587,281,369,545,281,181,588,447,689,288,181,588,447,231,181,447,181,181]),
  ([992,31744,2164802,17809936,25977624,32641156],[281,244,649,447,244,597,244,244,181,369,281,281,369,281,369,181,588,447,685,288,181,181,447,363,181,447,181,588]),
  ([992,31744,1015808,19483218,25977624,32641156],[281,244,288,244,597,244,244,181,369,545,281,281,369,181,588,447,685,447,689,181,447,288,231,181,181,181,588]),
  ([31744,1015808,2164802,8389600,17318416,32641156],[369,369,281,281,281,362,181,675,447,686,244,362,695,181,447,244,651,231,181,181,362,244,244,181,181,362]),
  ([992,31744,2164802,9404416,17318416,32641156],[281,244,650,244,362,244,244,181,369,281,369,281,362,181,676,447,687,231,181,181,362,697,181,447,181,362]),
  ([992,31744,1015808,10553410,17318416,32641156],[281,244,244,651,362,244,244,181,369,369,281,281,362,181,677,447,687,362,696,181,447,231,181,181,181,362]),
  ([992,31744,1015808,2164802,25707024,32641156],[281,244,244,652,362,244,244,181,369,369,281,281,362,181,678,447,688,362,697,181,447,231,181,181,181,362]),
  ([1015808,2165730,4357252,8659231,17318416,32505856],[244,244,181,447,447,438,362,241,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,362,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p21_check : checks 4 bank4 m3p21 = true := by decide +kernel

def m3p22 : List Tagged := [
  ([31,31744,2165730,9412872,17318416,32641156],[276,244,177,447,427,362,602,181,526,244,281,281,369,281,362,181,588,244,244,362,244,244,181,362,363,181,447,181,362]),
  ([31,31744,3115074,8659944,17318416,32641156],[276,447,427,244,177,362,602,181,526,447,281,244,281,281,362,181,588,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([992,3115074,4357252,8659231,17318416,32505856],[244,244,244,181,244,177,362,244,531,181,181,447,288,362,231,447,447,181,597,181,362,181,588,362,363,531,588,362,619]),
  ([992,2164802,4357252,8659231,17809936,32505856],[244,241,244,181,244,177,362,244,531,181,181,288,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,447]),
  ([31744,1082401,2165730,9412872,17318416,32641156],[281,280,244,281,281,369,281,362,181,588,244,545,447,595,620,181,180,244,244,362,244,244,181,362,363,181,447,181,362]),
  ([1015808,1113121,2164802,8659944,17318416,32641156],[281,369,447,290,244,244,362,243,181,447,369,281,244,281,281,362,181,588,244,288,231,181,181,362,244,244,181,181,362]),
  ([31744,1082401,3115074,8659944,17318416,32641156],[281,290,447,281,244,281,281,362,181,588,447,545,244,595,620,181,180,244,244,362,231,181,181,362,244,244,181,181,362]),
  ([992,1113121,2164802,9412872,17318416,32641156],[244,281,244,280,244,244,362,244,244,181,369,281,281,369,281,362,181,588,447,288,231,181,181,362,363,181,447,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p22_check : checks 4 bank4 m3p22 = true := by decide +kernel

def bank3 : Array (List Wire) := (m3p0.map Prod.fst ++ m3p1.map Prod.fst ++ m3p2.map Prod.fst ++ m3p3.map Prod.fst ++ m3p4.map Prod.fst ++ m3p5.map Prod.fst ++ m3p6.map Prod.fst ++ m3p7.map Prod.fst ++ m3p8.map Prod.fst ++ m3p9.map Prod.fst ++ m3p10.map Prod.fst ++ m3p11.map Prod.fst ++ m3p12.map Prod.fst ++ m3p13.map Prod.fst ++ m3p14.map Prod.fst ++ m3p15.map Prod.fst ++ m3p16.map Prod.fst ++ m3p17.map Prod.fst ++ m3p18.map Prod.fst ++ m3p19.map Prod.fst ++ m3p20.map Prod.fst ++ m3p21.map Prod.fst ++ m3p22.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank3_ok : Excludes 5 bank3.toList := by

  unfold bank3

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m3p0_check bank4_ok) (page_excludes m3p1_check bank4_ok)) (page_excludes m3p2_check bank4_ok)) (page_excludes m3p3_check bank4_ok)) (page_excludes m3p4_check bank4_ok)) (page_excludes m3p5_check bank4_ok)) (page_excludes m3p6_check bank4_ok)) (page_excludes m3p7_check bank4_ok)) (page_excludes m3p8_check bank4_ok)) (page_excludes m3p9_check bank4_ok)) (page_excludes m3p10_check bank4_ok)) (page_excludes m3p11_check bank4_ok)) (page_excludes m3p12_check bank4_ok)) (page_excludes m3p13_check bank4_ok)) (page_excludes m3p14_check bank4_ok)) (page_excludes m3p15_check bank4_ok)) (page_excludes m3p16_check bank4_ok)) (page_excludes m3p17_check bank4_ok)) (page_excludes m3p18_check bank4_ok)) (page_excludes m3p19_check bank4_ok)) (page_excludes m3p20_check bank4_ok)) (page_excludes m3p21_check bank4_ok)) (page_excludes m3p22_check bank4_ok))

def m2p0 : List Tagged := [
  ([31744,1016800,2165730,4329604,8659208,17318416,32505856],[281,244,281,181,625,281,283,281,362,588,447,244,626,181,447,627,362,231,447,244,181,244,288,362,244,244,531,597,362,181,628,363,531,588,362,619]),
  ([31744,1016800,2164802,4329604,8659944,17318416,32505856],[281,369,281,181,629,244,281,281,362,588,447,630,631,181,447,244,362,231,447,181,244,288,231,588,531,244,181,362,181,632,362,244,244,588,362,619]),
  ([992,1016800,2164802,4357252,8659208,17318416,32505856],[244,625,244,181,244,629,362,244,531,447,633,281,181,447,438,362,231,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1016800,2164802,4329604,8682760,17318416,32505856],[244,283,244,181,244,281,362,244,531,447,283,634,181,281,281,362,231,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,31744,3116002,4329604,8659208,17318416,32505856],[281,244,181,244,630,362,244,531,447,281,181,633,281,283,281,362,588,288,181,447,288,362,231,447,447,597,362,181,635,363,531,588,362,619]),
  ([992,31744,131200,2164802,8659208,17318416,32505856],[281,244,181,244,626,244,631,362,244,531,438,369,281,281,634,281,362,588,181,438,444,447,288,231,588,531,363,531,588,362,619]),
  ([992,31744,2164802,4329604,9413608,17318416,32505856],[281,244,627,244,181,362,244,531,369,281,181,438,281,281,281,362,588,181,447,288,231,588,531,597,181,362,181,636,362,231,447,447,362,619]),
  ([992,31744,1016800,2164802,8659208,17318416,32641156],[281,244,628,244,632,362,244,244,181,281,369,281,281,587,281,362,181,588,447,635,447,636,362,231,588,181,288,231,181,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p0_check : checks 5 bank3 m2p0 = true := by decide +kernel

def m2p1 : List Tagged := [
  ([1015808,2165730,4357252,8659208,17318416,32505856],[244,244,447,244,244,637,181,181,638,447,369,447,447,597,447,438,639,438,362,362,447,241,241,640,447,619,447,244,369,244,181,181,288,244,597,244,288,641,288,362,362,288,244,231,244,244,588,244,531,531,545,181,597,181,597,597,283,181,231,181,362,362,369,181,588,181,588,588,642,363,363,643,531,531,644,588,588,597,362,588,362,619,619,620]),
  ([1015808,2165730,4329604,4357252,8659208,17318416,32505856],[244,244,638,447,281,447,447,645,362,241,447,244,177,244,281,244,288,362,244,244,531,597,362,588,646,281,597,281,362,281,588,363,531,588,362,619]),
  ([31744,1015808,2165730,4357252,8659208,17318416,32505856],[438,244,288,597,647,231,362,588,244,244,181,447,447,438,362,241,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([31744,1015808,2165730,4329604,8682760,17318416,32505856],[437,244,288,181,647,231,362,588,244,244,181,447,447,437,362,241,447,244,181,244,288,362,244,244,531,181,597,362,181,587,231,362,531,588,362,619]),
  ([1015808,2165730,4329604,8659208,17318416,32505856,32537600],[244,244,181,447,447,648,362,241,447,447,244,181,244,288,362,244,244,545,244,281,597,362,181,649,181,642,363,650,588,281,597,362,620,281,362]),
  ([31744,2165730,3116002,4329604,8659208,17318416,32505856],[244,281,447,281,181,637,281,283,281,362,588,244,181,244,651,362,244,244,531,626,181,447,652,362,231,447,447,597,362,181,653,363,531,588,362,619]),
  ([31744,131072,2165730,4329604,8659208,17318416,32505856],[437,244,281,181,638,281,283,281,362,588,654,655,656,447,244,181,244,288,362,244,244,531,597,362,181,657,363,531,588,362,619]),
  ([31744,2165730,4329604,9412872,17318416,32505856],[244,244,369,281,288,281,181,181,281,438,438,645,281,447,281,369,437,369,281,231,281,362,362,369,588,588,648,244,438,244,181,181,177,244,447,244,244,652,244,362,362,288,244,231,244,244,588,244,531,531,545,181,597,181,447,447,438,362,362,444,181,588,181,658,660,659,362,362,447,363,363,661,447,531,447,447,588,447,362,588,362,619,619,620])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p1_check : checks 5 bank3 m2p1 = true := by decide +kernel

def m2p2 : List Tagged := [
  ([31744,2165730,4329604,8659208,9412872,17318416,32505856],[244,281,181,438,281,283,281,369,281,362,588,244,181,244,288,244,244,362,244,244,531,438,181,447,362,181,662,363,531,588,362,363,447,447,362,619]),
  ([31744,1015808,2165730,4329604,9412872,17318416,32505856],[369,244,281,181,639,281,369,281,362,588,244,244,181,444,362,241,619,244,181,244,244,362,244,244,531,181,597,362,181,663,362,363,531,588,362,619]),
  ([31744,2165730,4329604,8659208,17318416,17809936,32505856],[244,281,181,640,281,283,281,369,281,369,588,244,181,244,288,288,244,447,244,244,531,597,444,181,447,181,664,665,447,661,531,588,588,619,447,447]),
  ([31744,1015808,2165730,4329604,10824682,17318416,32505856],[369,369,281,181,641,369,281,281,362,588,447,651,181,447,447,652,362,241,447,288,181,362,231,588,531,597,181,362,181,666,362,231,619,588,362,619]),
  ([31744,1015808,2165730,8659208,17318416,32641156],[369,437,369,244,244,369,281,288,281,281,597,281,587,587,283,281,231,281,362,362,369,181,181,281,588,588,667,244,244,447,244,244,653,447,597,447,658,663,662,362,362,447,241,241,664,181,181,657,447,619,447,244,597,244,288,666,288,362,362,288,244,231,244,244,588,244,181,181,545,363,363,668,181,181,669,588,588,597,181,181,362,362,619,362]),
  ([31744,1015808,2165730,8659208,17318416,32505856,32641156],[369,244,281,281,283,281,362,649,181,642,244,244,447,659,362,241,447,181,447,244,288,362,244,244,545,244,181,363,669,597,181,597,362,620,181,362]),
  ([31744,1015808,2165730,4329604,8659208,17318416,32641156],[369,244,281,281,646,281,587,281,362,281,588,244,244,657,447,447,660,362,241,588,447,244,177,244,288,362,244,244,531,597,362,363,531,588,362,362]),
  ([31744,1015808,2165730,4329604,17318416,25977624,32505856],[369,244,281,181,643,281,369,281,369,588,244,244,181,447,447,665,447,661,447,244,181,288,244,288,244,244,531,444,597,181,668,588,619,531,588])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p2_check : checks 5 bank3 m2p2 = true := by decide +kernel

def m2p3 : List Tagged := [
  ([31744,1015808,2165730,4329604,8388608,17318416,32505856],[369,244,281,181,644,670,281,362,650,244,244,181,447,671,362,241,447,244,181,672,362,244,244,531,597,362,181,669,673,362,619]),
  ([1015808,2164802,2165730,4357252,8659208,17318416,32505856],[447,674,244,244,181,447,447,438,362,241,447,181,181,675,231,588,531,244,181,244,188,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([1015808,2164802,2165730,4329604,8682760,17318416,32505856],[447,676,244,244,181,447,281,369,362,241,447,181,369,281,231,588,531,244,181,244,281,362,244,244,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([31744,2165730,3115074,4329604,8659208,17318416,32505856],[244,281,447,281,181,674,281,676,281,362,588,244,244,244,181,244,677,362,244,244,531,181,181,447,678,362,231,447,447,597,362,181,679,363,531,588,362,619]),
  ([31744,2164802,2165730,4329604,9412872,17318416,32505856],[369,281,244,281,181,438,281,369,281,362,588,181,447,678,231,588,531,244,181,244,244,362,244,244,531,181,447,362,181,680,362,363,447,447,362,619]),
  ([31744,1015808,2165730,4329604,10824010,17318416,32505856],[369,244,281,181,675,369,281,281,362,588,244,244,181,447,447,678,362,241,447,244,181,244,288,362,244,244,531,181,362,181,681,231,619,588,362,619]),
  ([31744,1015808,2164802,4329604,10824682,17318416,32505856],[369,369,281,181,188,244,281,281,362,588,447,677,181,447,244,244,362,241,447,181,231,588,531,244,181,362,181,682,362,244,244,588,362,619]),
  ([31744,1015808,2164802,2165730,8659208,17318416,32641156],[369,369,281,244,281,281,587,281,362,181,588,447,679,244,244,447,680,362,241,181,447,681,231,181,181,244,682,362,244,244,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p3_check : checks 5 bank3 m2p3 = true := by decide +kernel

def m2p4 : List Tagged := [
  ([31744,1015808,2165730,4329604,8659944,17318416,32505856],[369,369,281,181,683,281,281,281,362,588,447,630,181,447,447,627,362,684,447,288,181,288,288,362,231,588,531,597,181,362,181,685,362,231,531,588,362,619]),
  ([992,1015808,2165730,4357252,8659208,17318416,32505856],[625,281,181,597,683,362,231,531,447,633,181,447,447,438,362,686,447,369,181,288,288,362,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,31744,2165730,4329604,9412872,17318416,32505856],[281,438,181,447,627,362,231,531,369,281,181,438,281,369,281,362,588,288,181,447,288,362,231,588,531,181,447,362,181,687,362,363,447,447,362,619]),
  ([992,31744,2165730,4329604,8659208,17809936,32505856],[281,241,181,597,684,362,231,531,369,281,181,686,281,283,281,362,588,288,181,288,288,362,231,588,531,597,181,362,181,688,362,363,531,588,362,447]),
  ([992,31744,1015808,2165730,8659208,17318416,32641156],[281,628,597,685,362,231,588,181,369,369,281,281,587,281,362,181,588,447,635,447,687,362,688,181,447,288,288,362,231,588,181,363,181,588,181,362]),
  ([1015808,2164802,4329604,4357252,8659944,17318416,32505856],[447,689,188,447,281,447,244,244,362,243,447,287,369,281,244,288,231,588,531,244,597,362,588,690,244,281,281,362,281,588,362,244,244,588,362,619]),
  ([1015808,2164802,4329604,8659944,17318416,32505856,32537600],[447,691,181,447,244,244,362,243,447,447,181,244,288,231,588,545,369,281,244,181,362,181,692,181,188,362,244,244,588,244,281,362,620,281,362]),
  ([31744,3115074,4329604,8659944,17318416,32505856],[447,447,369,281,288,281,181,181,281,188,188,689,244,244,281,281,187,281,281,231,281,362,362,369,588,588,691,181,181,288,181,181,447,244,244,447,244,244,288,362,362,447,231,231,693,447,588,447,447,531,447,244,244,444,181,597,181,362,362,444,181,588,181,694,696,695,362,362,597,244,231,244,244,531,244,588,588,597,362,588,362,619,619,620])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p4_check : checks 5 bank3 m2p4 = true := by decide +kernel

def m2p5 : List Tagged := [
  ([31744,2164802,3115074,4329604,8659944,17318416,32505856],[369,281,447,281,181,188,244,281,281,362,588,181,244,677,231,588,531,181,181,244,244,362,231,447,447,244,181,362,181,697,362,244,244,588,362,619]),
  ([31744,1015808,3115074,4329604,8659944,17318416,32505856],[369,369,281,181,188,244,281,281,362,588,181,444,244,244,362,243,619,181,181,244,244,362,231,588,531,244,181,362,181,698,362,244,244,588,362,619]),
  ([31744,131072,2164802,4329604,8659944,17318416,32505856],[437,369,281,181,188,244,281,281,362,588,699,700,701,447,181,244,288,231,588,531,244,181,362,181,702,362,244,244,588,362,619]),
  ([31744,2164802,4329604,8659944,9413608,17318416,32505856],[369,281,181,438,244,281,281,281,281,362,588,181,244,288,447,288,231,588,531,244,181,631,181,362,181,703,362,244,244,588,362,231,447,447,362,619]),
  ([31744,2164802,4329604,8659944,17318416,17809936,32505856],[369,281,181,188,244,281,281,369,281,369,588,181,244,288,704,447,693,588,531,244,181,444,181,447,181,705,597,244,447,244,244,588,588,619,447,447]),
  ([31744,1015808,4329604,8659944,17318416,19483218,32505856],[369,181,188,244,281,281,369,545,281,588,181,447,244,244,447,704,447,693,447,244,181,444,181,181,706,597,244,288,244,244,588,588,619,588,531]),
  ([31744,1015808,2164802,8659944,17318416,32641156],[369,437,369,369,545,369,281,288,281,244,244,281,281,587,281,281,231,281,362,362,369,181,181,281,588,588,707,447,288,447,694,698,697,244,244,447,244,244,703,362,362,447,243,243,705,181,181,702,447,619,447,244,244,288,288,682,288,231,231,706,181,181,288,181,181,545,362,362,597,244,231,244,244,531,244,181,181,597,181,181,362,362,619,362]),
  ([31744,1015808,2164802,8659944,17318416,32505856,32641156],[369,369,281,244,281,281,362,692,181,188,447,695,244,244,362,243,447,181,447,244,288,231,288,545,181,181,362,244,244,597,244,181,362,620,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p5_check : checks 5 bank3 m2p5 = true := by decide +kernel

def m2p6 : List Tagged := [
  ([31744,1015808,2164802,4329604,8659944,17318416,32641156],[369,369,281,281,690,244,281,281,362,281,588,447,696,702,447,244,244,362,243,588,447,287,244,288,231,588,531,244,597,362,362,244,244,588,362,362]),
  ([1015808,2164802,4329604,8659944,8682760,17318416,32505856],[447,293,181,447,244,244,281,369,362,243,447,181,244,288,369,281,231,588,531,244,181,181,188,362,181,708,244,281,362,244,244,588,281,362,281,588,362,619]),
  ([31744,3115074,4329604,8659208,8659944,17318416,32505856],[447,281,181,188,281,293,244,281,281,362,588,181,181,447,288,244,244,362,231,447,447,188,244,181,362,181,709,363,531,588,362,244,244,588,362,619]),
  ([31744,2164802,4329604,8659944,9412872,17318416,32505856],[369,281,181,438,244,281,281,369,281,362,588,181,244,288,447,288,231,588,531,244,181,181,447,362,181,710,244,244,362,244,244,588,362,363,447,447,362,619]),
  ([31744,1015808,2164802,8659208,8659944,17318416,32641156],[369,369,281,281,708,244,281,281,362,181,588,447,709,447,710,244,244,362,243,181,447,288,244,288,231,181,181,363,181,588,362,244,244,181,181,362]),
  ([992,1015808,2164802,4357252,8659944,17318416,32505856],[629,288,683,281,181,362,231,531,447,711,181,447,447,438,362,712,447,181,181,288,288,231,588,531,281,181,181,362,181,588,362,231,531,588,362,619]),
  ([992,31744,3115074,4329604,8659944,17318416,32505856],[281,447,630,444,181,362,231,531,447,281,181,711,281,281,281,362,588,181,181,447,288,362,231,447,447,597,181,362,181,713,362,231,531,588,362,619]),
  ([992,31744,2164802,4329604,8659944,17809936,32505856],[281,288,684,444,181,362,231,531,369,281,181,712,281,281,281,362,588,181,288,288,362,231,588,531,597,181,181,362,181,714,362,231,531,588,362,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p6_check : checks 5 bank3 m2p6 = true := by decide +kernel

def m2p7 : List Tagged := [
  ([992,31744,1015808,2164802,8659944,17318416,32641156],[281,632,288,685,362,231,588,181,369,369,281,281,281,281,362,181,588,447,713,447,636,362,714,181,447,288,288,231,181,181,362,231,531,181,181,362]),
  ([992,3115074,4357252,8659208,17318416,32505856],[244,447,244,244,633,244,244,281,244,181,181,177,244,597,244,188,711,188,362,362,177,244,231,244,531,531,197,181,181,545,181,181,447,447,597,447,288,715,288,362,362,447,231,231,716,447,588,447,447,531,447,181,597,181,597,597,293,181,231,181,362,362,369,181,588,181,588,588,717,363,363,718,531,531,719,588,588,597,362,588,362,619,619,620]),
  ([992,2164802,3115074,4357252,8659208,17318416,32505856],[244,674,244,244,244,181,244,188,362,244,531,181,181,720,231,588,531,181,181,447,438,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1015808,3115074,4357252,8659208,17318416,32505856],[244,244,244,244,181,244,188,362,244,531,181,369,597,721,362,722,619,181,181,288,288,362,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,131072,2164802,4357252,8659208,17318416,32505856],[723,244,638,244,181,244,188,362,244,531,724,438,725,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1015808,2164802,4357252,9412872,17318416,32505856],[244,244,639,244,181,244,244,362,244,531,288,721,181,369,362,726,619,181,181,288,288,231,588,531,181,369,181,362,181,588,362,363,531,588,362,619]),
  ([992,2164802,4357252,8659208,17809936,32505856],[244,288,244,241,686,241,244,281,244,181,181,177,244,597,244,188,712,188,362,362,177,244,231,244,531,531,197,181,181,545,181,181,288,288,727,288,362,362,288,231,231,728,588,588,288,531,531,545,181,597,181,597,597,368,181,231,181,362,362,369,181,588,181,588,588,729,362,362,597,363,363,730,531,531,731,588,588,597,362,588,362,447,619,447]),
  ([992,2164802,4357252,8659208,17318416,17809936,32505856],[244,640,244,181,244,188,177,244,447,244,531,181,181,288,732,447,716,588,531,181,597,181,369,181,447,181,588,733,447,438,531,588,588,619,447,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p7_check : checks 5 bank3 m2p7 = true := by decide +kernel

def m2p8 : List Tagged := [
  ([992,1015808,2164802,4357252,8659208,17809936,32505856],[244,244,241,244,181,244,188,362,244,531,288,722,181,369,597,726,619,181,181,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,619]),
  ([992,1015808,2164802,4357252,10824010,17318416,32505856],[244,244,675,244,181,244,188,362,244,531,447,720,181,447,447,438,362,727,447,181,181,231,588,531,181,181,181,362,181,588,231,619,588,362,619]),
  ([992,1015808,4357252,8659208,17318416,19483218,32505856],[244,244,181,244,188,177,244,288,244,531,181,447,447,438,447,732,447,716,447,181,597,181,369,181,181,181,588,734,288,531,588,588,619,588,531]),
  ([992,1015808,2164802,8659208,17318416,32505856,32668804],[244,244,642,244,188,362,244,197,244,181,447,717,447,438,362,729,447,181,447,288,231,588,545,181,181,363,735,588,181,597,362,620,181,362]),
  ([992,1015808,2164802,4357252,17318416,25977624,32505856],[244,244,643,244,181,363,244,597,244,531,447,718,181,447,447,733,447,438,447,181,181,734,288,588,531,181,369,181,369,181,588,588,619,531,588]),
  ([992,1015808,2164802,4357252,8388608,17318416,32505856],[244,244,644,244,181,736,362,244,531,447,719,181,447,737,362,731,447,181,181,738,231,288,531,597,181,362,181,735,739,362,619]),
  ([992,3115074,4329604,4357252,8659208,17318416,32505856],[244,244,244,177,244,281,244,689,362,244,531,288,447,369,281,447,288,362,231,447,447,597,362,588,740,281,597,281,362,281,588,363,531,588,362,619]),
  ([992,2164802,4329604,4357252,9412872,17318416,32505856],[244,645,244,177,244,281,244,244,362,244,531,287,369,281,447,288,231,588,531,597,447,362,588,741,281,447,281,362,281,588,362,363,447,447,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p8_check : checks 5 bank3 m2p8 = true := by decide +kernel

def m2p9 : List Tagged := [
  ([992,2164802,4329604,4357252,8659208,17809936,32505856],[244,241,244,177,244,281,244,243,362,244,531,287,369,281,288,362,231,588,531,597,362,362,588,742,281,597,281,362,281,588,362,363,531,588,362,447]),
  ([992,1015808,2164802,4357252,8659208,17318416,32641156],[244,244,646,244,281,244,690,362,244,244,531,447,740,281,447,447,741,362,742,588,447,369,281,288,231,588,531,281,597,281,362,281,588,363,531,588,362,362]),
  ([992,1015808,2164802,4357252,8682760,17318416,32505856],[244,244,647,244,181,244,188,362,244,531,447,743,181,447,447,438,362,744,447,181,181,597,288,231,588,531,181,597,181,362,181,588,231,362,531,588,362,619]),
  ([992,31744,3115074,4357252,8659208,17318416,32505856],[188,244,244,244,181,244,188,362,244,531,447,288,597,743,231,362,588,181,181,447,288,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,31744,2164802,4357252,8659208,17809936,32505856],[188,244,241,244,181,244,188,362,244,531,545,288,597,744,447,362,588,181,181,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,447]),
  ([992,2164802,3115074,4329604,8682760,17318416,32505856],[244,676,244,244,244,181,244,281,362,244,531,181,369,281,231,588,531,181,181,447,281,362,231,447,447,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,131072,2164802,4329604,8682760,17318416,32505856],[745,244,283,244,181,244,281,362,244,531,746,437,747,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,2164802,4329604,8682760,17318416,17809936,32505856],[244,283,244,181,244,281,177,244,447,244,531,181,369,281,748,447,293,588,531,181,597,444,181,447,181,587,281,369,281,369,281,588,588,619,447,447])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p9_check : checks 5 bank3 m2p9 = true := by decide +kernel

def m2p10 : List Tagged := [
  ([992,1015808,4329604,8682760,17318416,19483218,32505856],[244,244,181,244,281,177,244,288,244,531,181,447,281,369,447,748,447,293,447,181,597,444,181,181,587,281,369,597,281,281,588,588,619,588,531]),
  ([992,1015808,2164802,8682760,17318416,32505856,32641156],[244,244,283,244,281,362,244,197,244,181,447,293,281,369,362,368,447,181,447,369,281,231,288,545,181,181,281,362,281,597,181,597,362,620,181,362]),
  ([992,2164802,4329604,8682760,9412872,17318416,32505856],[244,283,244,181,244,281,244,244,362,244,531,181,369,281,447,288,231,588,531,181,438,181,447,362,181,749,281,369,281,362,281,588,362,363,447,447,362,619]),
  ([992,1015808,2164802,8659208,8682760,17318416,32641156],[244,244,283,244,708,244,281,362,244,244,181,447,293,447,749,281,369,362,368,181,447,288,369,281,231,181,181,363,181,588,281,362,181,588,181,362]),
  ([992,31744,3115074,4329604,8682760,17318416,32505856],[187,244,244,244,181,244,187,362,244,531,447,288,181,743,231,362,588,181,181,447,288,362,231,447,447,181,597,362,181,587,231,362,531,588,362,619]),
  ([992,31744,2164802,4329604,8682760,17809936,32505856],[187,244,241,244,181,244,243,362,244,531,545,288,181,744,447,362,588,181,597,288,362,231,588,531,181,597,181,362,181,587,447,362,531,588,362,447]),
  ([992,3115074,4329604,8659208,17318416,32505856,32537600],[244,244,244,181,244,691,362,244,197,281,181,181,447,288,362,231,447,447,447,281,597,362,181,750,181,717,363,751,588,281,597,362,620,281,362]),
  ([992,2164802,4329604,9412872,17318416,32505856,32537600],[244,648,244,181,244,244,362,244,197,281,181,447,288,231,588,545,369,281,181,447,362,181,752,181,438,362,363,447,447,281,447,362,620,281,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p10_check : checks 5 bank3 m2p10 = true := by decide +kernel

def m2p11 : List Tagged := [
  ([992,2164802,4329604,8659208,17809936,32505856,32537600],[244,241,244,181,244,243,362,244,197,281,181,288,362,231,588,545,369,281,597,181,362,181,753,181,729,362,363,754,588,281,597,362,447,281,362]),
  ([992,1015808,2164802,8659208,17318416,32537600,32641156],[244,244,649,244,692,362,244,281,244,181,447,750,447,752,362,753,447,181,447,288,231,369,281,181,181,363,281,597,181,588,281,362,181,362,181,588]),
  ([992,1015808,2164802,4329604,8388608,17318416,32537600],[244,244,650,244,181,755,362,244,281,447,751,181,447,756,362,754,447,181,757,231,369,281,597,362,181,735,758,281,362]),
  ([992,31744,3115074,4329604,11512138,17318416,32505856],[281,244,244,244,181,244,244,362,244,531,369,281,181,715,369,281,281,362,588,181,181,362,231,588,531,181,181,362,181,759,362,231,619,588,362,619]),
  ([992,31744,4329604,8659208,17318416,19909202,32505856],[281,244,181,244,693,177,244,447,244,531,181,716,281,293,281,369,447,281,588,597,444,181,181,181,760,761,447,288,531,588,588,619,447,447]),
  ([992,31744,3115074,8659208,17318416,32641156],[281,281,187,244,447,244,244,635,244,244,597,244,694,713,709,362,362,177,244,231,244,244,588,244,181,181,177,447,447,369,281,288,281,281,597,281,587,587,293,281,231,281,362,362,369,181,181,281,588,588,762,447,597,447,288,759,288,362,362,447,231,231,760,181,181,288,181,181,447,363,363,763,181,181,764,588,588,597,181,181,362,362,619,362]),
  ([992,31744,3115074,8659208,17318416,32505856,32641156],[281,244,244,244,695,362,244,197,244,181,447,281,281,293,281,362,750,181,717,447,288,362,231,447,447,181,181,363,764,597,181,597,362,620,181,362]),
  ([992,31744,3115074,4329604,8659208,17318416,32641156],[281,244,244,244,177,244,696,362,244,244,531,447,281,281,740,281,587,281,362,281,588,288,447,447,288,362,231,588,447,597,362,363,531,588,362,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p11_check : checks 5 bank3 m2p11 = true := by decide +kernel

def m2p12 : List Tagged := [
  ([992,31744,3115074,4329604,17318416,25977624,32505856],[281,244,244,244,181,363,244,597,244,531,447,281,181,718,281,369,281,369,588,181,181,447,761,447,288,447,447,444,597,181,763,588,619,531,588]),
  ([992,31744,3115074,4329604,8388608,17318416,32505856],[281,244,244,244,181,765,362,244,531,447,281,181,719,766,281,362,751,181,181,767,362,231,447,447,597,362,181,764,768,362,619]),
  ([992,31744,3115074,4329604,10824010,17318416,32505856],[281,244,244,244,181,244,677,362,244,531,447,281,181,720,369,281,281,362,588,181,181,447,288,362,231,447,447,181,362,181,769,231,619,588,362,619]),
  ([992,31744,2164802,4329604,11512138,17318416,32505856],[281,244,678,244,181,244,244,362,244,531,369,281,181,438,447,281,281,362,588,181,231,588,531,181,181,362,181,770,362,231,447,447,362,619]),
  ([992,31744,2164802,3115074,8659208,17318416,32641156],[281,244,679,244,244,244,697,362,244,244,181,369,281,447,281,281,587,281,362,181,588,769,231,181,181,447,770,362,231,181,181,363,181,588,181,362]),
  ([992,31744,3115074,4329604,9412872,17318416,32505856],[281,244,244,244,181,244,244,362,244,531,369,281,181,721,281,369,281,362,588,181,181,288,288,362,231,588,531,181,597,362,181,771,362,363,531,588,362,619]),
  ([992,31744,3115074,4329604,8659208,17809936,32505856],[281,244,244,244,181,244,243,362,244,531,369,281,181,722,281,293,281,362,588,181,181,288,288,362,231,588,531,597,181,362,181,772,362,363,531,588,362,619]),
  ([992,31744,1015808,3115074,8659208,17318416,32641156],[281,244,244,244,244,698,362,244,244,181,369,369,281,281,587,281,362,181,588,597,771,362,772,181,619,288,288,362,231,181,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p12_check : checks 5 bank3 m2p12 = true := by decide +kernel

def m2p13 : List Tagged := [
  ([31744,132064,2164802,4329604,8659208,17318416,32505856],[281,369,281,181,723,281,745,281,362,588,244,654,244,181,244,700,362,244,447,181,288,231,588,531,597,362,181,773,363,531,588,362,619]),
  ([992,31744,2295874,4329604,8659208,17318416,32505856],[281,244,654,244,181,244,699,362,244,531,447,281,181,724,281,746,281,362,588,181,181,288,231,447,447,597,362,181,774,363,531,588,362,619]),
  ([992,31744,2164802,4329604,8790280,17318416,32505856],[281,244,655,244,181,244,700,362,244,531,369,281,181,438,281,437,281,362,588,181,288,231,588,531,181,447,362,181,775,363,447,447,362,619]),
  ([992,31744,2164802,4329604,8659208,17449488,32505856],[281,244,656,244,181,244,701,362,244,531,369,281,181,725,281,747,281,362,588,181,288,231,588,531,597,181,362,181,776,363,531,588,362,447]),
  ([992,31744,131072,2164802,8659208,17318416,32641156],[281,773,244,657,244,702,362,244,244,181,437,369,281,281,587,281,362,181,588,774,775,776,288,231,181,181,363,181,588,181,362]),
  ([992,31744,4329604,9412872,17318416,19483218,32505856],[281,244,181,244,244,177,244,288,244,531,181,438,281,369,281,369,545,281,588,181,447,444,181,181,777,447,778,447,288,447,447,588,619,588,531]),
  ([992,31744,2164802,9412872,17318416,32641156],[281,281,187,244,288,244,658,687,680,244,447,244,244,636,244,362,362,177,244,231,244,244,588,244,181,181,177,369,545,369,281,288,281,281,447,281,369,587,369,281,231,281,362,362,369,181,181,281,588,588,779,447,447,288,288,770,288,231,231,777,181,181,288,181,181,545,362,362,447,363,363,780,181,181,781,447,588,447,181,181,362,362,619,362]),
  ([992,31744,2164802,9412872,17318416,32505856,32641156],[281,244,659,244,244,362,244,197,244,181,369,281,281,369,281,362,752,181,438,447,288,231,288,545,181,181,362,363,447,447,181,447,362,620,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p13_check : checks 5 bank3 m2p13 = true := by decide +kernel

def m2p14 : List Tagged := [
  ([992,31744,2164802,4329604,9412872,17318416,32641156],[281,244,660,244,177,244,244,362,244,244,531,369,281,281,741,281,369,281,362,281,588,287,447,288,231,588,531,597,447,362,362,363,531,447,362,362]),
  ([992,31744,2164802,4329604,17318416,26207000,32505856],[281,244,661,244,181,363,244,447,244,531,369,281,181,438,281,369,281,369,588,181,778,447,288,588,531,444,181,447,181,780,588,619,447,447]),
  ([992,31744,2164802,8659208,9412872,17318416,32641156],[281,244,662,244,710,244,244,362,244,244,181,369,281,281,749,281,369,281,362,181,588,288,447,288,231,181,181,363,181,588,362,363,181,447,181,362]),
  ([992,31744,2164802,4329604,9412872,17809936,32505856],[281,244,241,244,181,244,244,362,244,531,369,281,181,726,281,369,281,362,588,181,288,288,362,231,588,531,181,597,181,362,181,782,362,363,531,588,362,619]),
  ([992,31744,1015808,2164802,9412872,17318416,32641156],[281,244,244,663,244,244,362,244,244,181,369,369,281,281,369,281,362,181,588,288,771,362,782,181,619,288,288,231,181,181,362,363,181,588,181,362]),
  ([992,31744,2164802,4329604,10824010,17809936,32505856],[281,244,241,244,181,244,241,362,244,531,369,281,181,727,369,281,281,362,588,181,362,231,588,531,181,181,362,181,783,362,231,619,588,362,447]),
  ([992,31744,4329604,8659208,17809936,19909202,32505856],[281,244,181,244,243,177,244,288,244,531,181,728,281,293,281,369,545,281,588,597,181,444,181,181,181,784,231,785,288,288,531,588,588,619,588,531]),
  ([992,31744,2164802,8659208,17809936,32641156],[281,281,187,244,288,244,241,688,241,244,597,244,243,714,243,362,362,177,244,231,244,244,588,244,181,181,177,369,545,369,281,288,281,281,597,281,587,587,368,281,447,281,362,362,369,181,181,281,588,588,786,288,783,288,362,362,288,231,231,784,181,181,288,181,181,545,362,362,597,363,363,787,181,181,788,588,588,597,181,181,362,362,619,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p14_check : checks 5 bank3 m2p14 = true := by decide +kernel

def m2p15 : List Tagged := [
  ([992,31744,2164802,8659208,17809936,32505856,32641156],[281,244,241,244,243,362,244,197,244,181,369,281,281,368,281,362,753,181,729,288,362,231,288,545,181,181,362,363,788,597,181,597,362,447,181,362]),
  ([992,31744,2164802,4329604,8659208,17809936,32641156],[281,244,241,244,177,244,243,362,244,244,531,369,281,281,742,281,587,281,362,281,588,287,288,362,231,588,531,597,362,362,362,363,531,588,362,362]),
  ([992,31744,2164802,4329604,17809936,26207000,32505856],[281,244,241,244,181,363,244,597,244,531,369,281,181,730,281,369,281,369,588,181,288,785,288,288,588,531,181,444,181,597,181,787,588,619,531,588]),
  ([992,31744,2164802,4329604,8388608,17809936,32505856],[281,244,241,244,181,789,362,244,531,369,281,181,731,790,281,362,754,181,791,362,231,288,531,597,181,362,181,788,792,362,447]),
  ([992,31744,4329604,8659208,17809936,19483218,32505856],[281,244,181,244,704,447,244,288,244,531,181,732,281,748,281,369,545,281,588,597,181,447,181,181,793,447,778,288,531,588,447,231,447,447,588,531]),
  ([992,31744,2164802,8659208,17318416,17809936,32641156],[281,244,664,244,705,177,244,447,244,244,181,369,281,281,587,281,369,281,369,181,588,288,793,447,760,181,181,794,447,780,181,588,181,619,181,447]),
  ([992,31744,2164802,4329604,17809936,25977624,32505856],[281,244,665,244,181,447,244,597,244,531,369,281,181,733,281,369,281,369,588,181,447,761,288,588,531,181,447,597,181,794,447,363,447,447,531,588]),
  ([992,31744,1015808,2164802,8659208,17809936,32641156],[281,244,244,241,244,243,362,244,244,181,369,369,281,281,587,281,362,181,588,288,772,597,782,181,619,288,362,231,181,181,362,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p15_check : checks 5 bank3 m2p15 = true := by decide +kernel

def m2p16 : List Tagged := [
  ([992,31744,1015808,2164802,10824010,17318416,32641156],[281,244,244,681,244,682,362,244,244,181,369,369,281,369,281,281,362,181,588,447,769,447,770,362,783,181,447,231,181,181,231,181,181,181,362]),
  ([992,31744,1015808,8659208,17318416,19483218,32641156],[281,244,244,706,177,244,288,244,244,181,369,281,587,281,369,545,281,181,588,447,777,447,793,447,760,181,447,795,288,181,588,181,619,181,181]),
  ([992,31744,1015808,4329604,19483218,25977624,32505856],[281,244,244,181,288,244,597,244,531,369,181,734,545,281,281,369,588,181,447,447,761,447,778,447,181,597,181,795,288,231,588,531,531,588]),
  ([992,1015808,2164802,8659208,17318416,32641156,32668804],[244,244,667,244,707,362,244,244,177,244,281,447,762,447,779,362,786,588,447,281,447,288,231,588,545,369,281,363,735,588,281,597,362,362,281,362]),
  ([992,31744,1015808,2164802,17318416,25977624,32641156],[281,244,244,668,363,244,597,244,244,181,369,369,281,281,369,281,369,181,588,447,763,447,794,447,780,181,447,795,288,181,181,181,619,181,588]),
  ([992,31744,1015808,2164802,8388608,17318416,32641156],[281,244,244,669,796,362,244,244,181,369,369,281,587,281,362,181,735,447,764,797,362,788,181,447,798,231,181,181,799,181,362]),
  ([31744,1015808,2164802,4329604,8389600,17318416,32505856],[369,369,281,181,736,281,281,362,755,447,765,181,447,244,362,789,447,181,244,672,231,288,531,244,181,362,181,796,362,244,244,531,362,619]),
  ([992,1015808,2164802,4329604,8420352,17318416,32505856],[244,244,670,244,181,281,362,244,531,447,766,181,447,369,362,790,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p16_check : checks 5 bank3 m2p16 = true := by decide +kernel

def m2p17 : List Tagged := [
  ([992,31744,2164802,4329604,9404416,17318416,32505856],[281,244,671,244,181,244,362,244,531,369,281,181,737,369,281,362,756,181,447,767,231,288,531,181,447,362,181,797,362,792,447,447,362,619]),
  ([992,31744,1015808,4329604,10553410,17318416,32505856],[281,244,244,181,244,672,362,244,531,369,181,738,369,281,281,362,757,181,447,447,767,362,791,447,181,362,181,798,231,288,531,362,619]),
  ([992,31744,1015808,2164802,4329604,25707024,32505856],[281,244,244,673,244,181,362,244,531,369,369,281,181,739,281,362,758,447,768,181,447,362,792,447,181,231,288,531,362,181,799,362,597]),
  ([31744,1015808,2165730,4329604,8659231,17318416,32505856],[369,244,281,181,800,281,276,281,362,588,244,244,181,447,447,427,362,241,447,244,181,244,288,362,244,244,531,181,597,362,181,577,362,363,531,588,362,619]),
  ([31,1015808,2165730,4357252,8659208,17318416,32505856],[427,244,177,181,276,597,800,362,226,526,244,244,181,447,447,438,362,241,447,244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([31,31744,2165730,4329604,9412872,17318416,32505856],[276,244,177,181,176,447,427,362,226,526,244,281,181,438,281,369,281,362,588,244,181,244,244,362,244,244,531,181,447,362,181,801,362,363,447,447,362,619]),
  ([31,31744,1015808,2165730,8659208,17318416,32641156],[276,427,244,177,597,577,362,602,181,526,369,244,281,281,587,281,362,181,588,244,244,447,801,362,241,181,447,244,288,362,244,244,181,363,181,588,181,362]),
  ([31744,1015808,2164831,4329604,8659944,17318416,32505856],[369,369,281,181,188,244,281,281,362,588,447,427,181,447,244,244,362,243,447,181,181,244,288,362,231,588,531,244,181,362,181,527,362,244,244,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p17_check : checks 5 bank3 m2p17 = true := by decide +kernel

def m2p18 : List Tagged := [
  ([31,31744,3115074,4329604,8659944,17318416,32505856],[276,447,427,181,178,244,177,362,228,526,447,281,181,188,244,281,281,362,588,181,181,244,244,362,231,447,447,244,181,362,181,802,362,244,244,588,362,619]),
  ([31,31744,1015808,2164802,8659944,17318416,32641156],[276,427,288,527,244,177,362,602,181,526,369,369,281,244,281,281,362,181,588,447,802,244,244,362,243,181,447,244,288,231,181,181,362,244,244,181,181,362]),
  ([992,1015808,2164802,4357252,8659231,17318416,32505856],[244,244,800,244,181,244,177,362,244,531,447,803,181,447,447,438,362,804,447,181,181,288,288,231,588,531,181,597,181,362,181,588,362,363,531,588,362,619]),
  ([31,992,3115074,4357252,8659208,17318416,32505856],[177,447,427,181,276,597,803,362,352,526,244,244,244,181,244,188,362,244,531,181,181,447,288,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([31,992,2164802,4357252,8659208,17809936,32505856],[177,288,277,181,276,597,804,362,427,526,244,241,244,181,244,188,362,244,531,181,181,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,447]),
  ([992,1015808,2164802,4329631,8682760,17318416,32505856],[244,244,283,244,181,244,281,362,244,531,447,293,181,447,281,369,362,368,447,181,181,369,281,231,588,531,181,597,181,362,181,587,281,362,281,588,362,619]),
  ([992,31744,3115074,4329604,8659231,17318416,32505856],[281,244,244,244,181,244,177,362,244,531,447,281,181,803,281,276,281,362,588,181,181,447,288,362,231,447,447,181,597,362,181,577,362,363,531,588,362,619]),
  ([992,31744,3115074,4329604,8659208,17318431,32505856],[281,244,244,244,181,244,228,362,244,531,447,281,181,352,281,293,281,362,588,181,181,447,288,362,231,447,447,597,181,362,181,602,362,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p18_check : checks 5 bank3 m2p18 = true := by decide +kernel

def m2p19 : List Tagged := [
  ([31,992,31744,3115074,8659208,17318416,32641156],[177,276,447,427,597,577,362,602,181,526,281,244,244,244,802,362,244,244,181,447,281,281,587,281,362,181,588,447,288,362,231,181,181,363,181,588,181,362]),
  ([992,31744,2164831,4329604,9412872,17318416,32505856],[281,244,177,244,181,244,244,362,244,531,369,281,181,438,281,369,281,362,588,181,181,447,288,362,231,588,531,181,447,362,181,527,362,363,447,447,362,619]),
  ([992,31744,2164802,4329604,9412872,17318431,32505856],[281,244,226,244,181,244,244,362,244,531,369,281,181,438,281,369,281,362,588,181,447,288,362,231,588,531,181,447,181,362,181,602,362,363,447,447,362,619]),
  ([31,992,31744,2164802,9412872,17318416,32641156],[177,276,288,527,447,427,362,602,181,526,281,244,801,244,244,362,244,244,181,369,281,281,369,281,362,181,588,447,288,231,181,181,362,363,181,447,181,362]),
  ([992,31744,2164831,4329604,8659208,17809936,32505856],[281,244,177,244,181,244,243,362,244,531,369,281,181,277,281,368,281,362,588,181,181,288,288,362,231,588,531,597,181,362,181,527,362,363,531,588,362,447]),
  ([992,31744,2164802,4329604,8659231,17809936,32505856],[281,244,241,244,181,244,177,362,244,531,369,281,181,804,281,276,281,362,588,181,288,288,362,231,588,531,181,597,181,362,181,577,362,363,531,588,362,447]),
  ([31,992,31744,2164802,8659208,17809936,32641156],[177,276,288,527,597,577,362,427,181,526,281,244,241,244,243,362,244,244,181,369,281,281,587,281,362,181,588,288,362,231,181,181,362,363,181,588,181,362]),
  ([1015808,1082401,2165730,4357252,8659208,17318416,32505856],[447,435,244,244,181,447,447,438,362,241,447,244,545,181,180,595,620,588,530,244,181,244,288,362,244,244,531,181,597,181,362,181,588,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p19_check : checks 5 bank3 m2p19 = true := by decide +kernel

def m2p20 : List Tagged := [
  ([31744,2065441,2165730,4329604,8659208,17318416,32505856],[281,369,244,281,181,435,281,283,281,362,588,244,244,181,447,447,595,362,241,447,447,244,181,244,288,362,244,244,531,597,362,181,445,363,531,588,362,619]),
  ([31744,1082401,2165730,4329604,9412872,17318416,32505856],[281,280,244,281,181,438,281,369,281,362,588,244,545,180,447,595,620,588,530,244,181,244,244,362,244,244,531,181,447,362,181,805,362,363,447,447,362,619]),
  ([31744,1015808,1082401,2165730,8659208,17318416,32641156],[369,281,280,244,281,281,587,281,362,181,588,447,445,244,244,447,805,362,241,181,447,244,545,595,620,181,180,244,288,362,244,244,181,363,181,588,181,362]),
  ([1015808,1113121,2164802,4329604,8659944,17318416,32505856],[281,369,447,290,181,447,244,244,362,243,447,369,281,181,188,244,281,281,362,281,588,181,244,288,231,588,531,244,181,362,181,806,362,244,244,588,362,619]),
  ([31744,2065441,2164802,4329604,8659944,17318416,32505856],[281,369,369,281,181,188,244,281,281,362,588,447,545,181,447,244,244,362,620,447,447,181,244,288,231,588,531,244,181,362,181,445,362,244,244,588,362,619]),
  ([31744,1082401,3115074,4329604,8659944,17318416,32505856],[281,290,447,281,181,188,244,281,281,362,588,447,545,180,244,595,620,588,540,181,181,244,244,362,231,447,447,244,181,362,181,807,362,244,244,588,362,619]),
  ([31744,1015808,1082401,2164802,8659944,17318416,32641156],[369,281,806,369,281,244,281,281,362,181,588,447,445,447,807,244,244,362,243,181,447,545,244,595,620,181,180,244,288,231,181,181,362,244,244,181,181,362]),
  ([1015808,1083361,2164802,4329604,8682760,17318416,32505856],[244,244,447,293,181,447,281,369,362,368,447,244,545,244,181,244,281,362,244,244,531,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p20_check : checks 5 bank3 m2p20 = true := by decide +kernel

def m2p21 : List Tagged := [
  ([31744,1083361,3115074,4329604,8659208,17318416,32505856],[244,281,447,281,181,185,281,293,281,362,588,244,244,244,181,244,595,362,244,244,531,181,181,447,288,362,231,447,447,597,362,181,195,363,531,588,362,619]),
  ([31744,1083361,2164802,4329604,9412872,17318416,32505856],[244,281,369,281,181,438,281,369,281,362,588,244,545,244,181,244,244,362,244,244,531,181,447,288,231,588,531,181,447,362,181,195,362,363,447,447,362,619]),
  ([992,1082401,3115074,4357252,8659208,17318416,32505856],[244,185,244,244,244,181,244,188,362,244,531,447,545,181,180,595,620,588,540,181,181,447,288,362,231,447,447,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1082401,2164802,4357252,8659208,17809936,32505856],[244,185,244,241,244,181,244,188,362,244,531,545,181,180,595,362,620,588,615,181,181,288,362,231,588,531,181,597,181,362,181,588,362,363,531,588,362,447]),
  ([992,1015808,2164802,4357252,8659208,17318416,32539681],[244,244,530,244,181,244,188,362,244,244,531,447,540,181,447,447,438,362,615,447,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,2065441,2164802,4329604,8682760,17318416,32505856],[244,244,244,283,244,181,244,281,362,244,531,447,545,181,447,281,369,362,620,447,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([992,1113121,2164802,4329604,9412872,17318416,32505856],[244,281,244,280,244,181,244,244,362,244,531,369,281,181,438,281,369,281,362,281,588,181,447,288,231,588,531,181,447,362,181,808,362,363,447,447,362,619]),
  ([992,1015808,1113121,2164802,8659208,17318416,32641156],[244,244,281,244,280,244,806,362,244,244,181,281,369,447,290,447,808,362,365,181,447,369,281,281,587,281,362,181,588,288,231,181,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p21_check : checks 5 bank3 m2p21 = true := by decide +kernel

def m2p22 : List Tagged := [
  ([992,31744,1082401,3115074,8659208,17318416,32641156],[281,244,195,244,244,244,807,362,244,244,181,281,290,447,281,281,587,281,362,181,588,447,545,595,620,181,180,447,288,362,231,181,181,363,181,588,181,362]),
  ([992,31744,1082401,2164802,9412872,17318416,32641156],[281,244,195,244,805,244,244,362,244,244,181,281,808,369,281,281,369,281,362,181,588,545,447,595,620,181,180,447,288,231,181,181,362,363,181,447,181,362]),
  ([992,31744,1082401,2164802,8659208,17809936,32641156],[281,244,195,244,241,244,243,362,244,244,181,281,365,369,281,281,587,281,362,181,588,545,595,362,620,181,180,288,362,231,181,181,362,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p22_check : checks 5 bank3 m2p22 = true := by decide +kernel

def bank2 : Array (List Wire) := (m2p0.map Prod.fst ++ m2p1.map Prod.fst ++ m2p2.map Prod.fst ++ m2p3.map Prod.fst ++ m2p4.map Prod.fst ++ m2p5.map Prod.fst ++ m2p6.map Prod.fst ++ m2p7.map Prod.fst ++ m2p8.map Prod.fst ++ m2p9.map Prod.fst ++ m2p10.map Prod.fst ++ m2p11.map Prod.fst ++ m2p12.map Prod.fst ++ m2p13.map Prod.fst ++ m2p14.map Prod.fst ++ m2p15.map Prod.fst ++ m2p16.map Prod.fst ++ m2p17.map Prod.fst ++ m2p18.map Prod.fst ++ m2p19.map Prod.fst ++ m2p20.map Prod.fst ++ m2p21.map Prod.fst ++ m2p22.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank2_ok : Excludes 6 bank2.toList := by

  unfold bank2

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m2p0_check bank3_ok) (page_excludes m2p1_check bank3_ok)) (page_excludes m2p2_check bank3_ok)) (page_excludes m2p3_check bank3_ok)) (page_excludes m2p4_check bank3_ok)) (page_excludes m2p5_check bank3_ok)) (page_excludes m2p6_check bank3_ok)) (page_excludes m2p7_check bank3_ok)) (page_excludes m2p8_check bank3_ok)) (page_excludes m2p9_check bank3_ok)) (page_excludes m2p10_check bank3_ok)) (page_excludes m2p11_check bank3_ok)) (page_excludes m2p12_check bank3_ok)) (page_excludes m2p13_check bank3_ok)) (page_excludes m2p14_check bank3_ok)) (page_excludes m2p15_check bank3_ok)) (page_excludes m2p16_check bank3_ok)) (page_excludes m2p17_check bank3_ok)) (page_excludes m2p18_check bank3_ok)) (page_excludes m2p19_check bank3_ok)) (page_excludes m2p20_check bank3_ok)) (page_excludes m2p21_check bank3_ok)) (page_excludes m2p22_check bank3_ok))

def m1p0 : List Tagged := [
  ([992,31744,1016800,2164802,4329604,8659208,17318416,32505856],[281,244,625,244,181,244,626,362,244,531,281,369,281,181,627,281,628,281,362,588,447,629,630,181,447,631,362,231,447,181,288,231,588,531,597,362,181,632,363,531,588,362,619]),
  ([31744,1015808,2165730,4329604,8659208,17318416,32505856],[369,437,369,244,244,369,281,288,281,181,181,281,633,635,634,281,597,281,283,636,283,281,231,281,362,362,369,588,588,637,244,244,447,244,244,638,181,181,639,447,444,447,447,597,447,640,642,641,362,362,447,241,241,643,447,619,447,244,444,244,181,181,177,244,597,244,288,644,288,362,362,288,244,231,244,244,588,244,531,531,545,597,597,183,362,362,444,181,588,181,645,647,646,363,363,648,531,531,649,588,588,597,362,588,362,619,619,620]),
  ([31744,1015808,2164802,2165730,4329604,8659208,17318416,32505856],[369,369,281,244,281,181,650,281,651,281,362,588,447,652,244,244,181,447,447,653,362,241,447,181,654,231,588,531,244,181,244,655,362,244,244,531,597,362,181,656,363,531,588,362,619]),
  ([992,31744,1015808,2165730,4329604,8659208,17318416,32505856],[281,625,444,181,597,657,362,231,531,369,369,281,181,658,281,283,281,362,588,447,629,181,447,447,659,362,660,447,288,181,288,288,362,231,588,531,597,362,181,661,363,531,588,362,619]),
  ([31744,1015808,2164802,4329604,8659944,17318416,32505856],[369,437,369,369,545,369,281,288,281,181,181,281,188,188,662,244,244,281,281,187,281,281,231,281,362,362,369,588,588,663,447,288,447,664,666,665,181,181,667,447,444,447,244,244,447,244,244,668,362,362,447,243,243,669,447,619,447,181,181,287,244,244,288,288,655,288,231,231,670,588,588,288,531,531,545,244,244,444,181,597,181,362,362,444,181,588,181,671,673,672,362,362,597,244,231,244,244,531,244,588,588,597,362,588,362,619,619,620]),
  ([31744,1015808,2164802,4329604,8659208,8659944,17318416,32505856],[369,369,281,181,188,281,674,244,281,281,362,588,447,675,181,447,447,676,244,244,362,243,447,181,288,244,288,231,588,531,188,244,181,362,181,677,363,531,588,362,244,244,588,362,619]),
  ([992,31744,1015808,2164802,4329604,8659944,17318416,32505856],[281,626,288,657,444,181,362,231,531,369,369,281,181,678,281,281,281,362,588,447,679,181,447,447,631,362,680,447,181,288,288,231,588,531,597,181,362,181,681,362,231,531,588,362,619]),
  ([992,1015808,2164802,4357252,8659208,17318416,32505856],[244,627,244,244,288,244,633,658,650,244,281,244,181,181,177,244,597,244,188,678,188,362,362,177,244,231,244,531,531,197,447,288,447,682,684,683,181,181,685,447,369,447,447,597,447,438,686,438,362,362,447,687,689,688,447,619,447,181,181,545,181,181,288,288,690,288,231,231,691,588,588,288,531,531,545,181,597,181,597,597,183,181,231,181,362,362,369,181,588,181,588,588,692,363,363,693,531,531,694,588,588,597,362,588,362,619,619,620])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p0_check : checks 6 bank2 m1p0 = true := by decide +kernel

def m1p1 : List Tagged := [
  ([992,1015808,2164802,4329604,4357252,8659208,17318416,32505856],[244,244,634,244,177,244,281,244,662,362,244,531,447,695,685,447,281,447,447,696,362,697,447,287,369,281,288,231,588,531,597,362,588,698,281,597,281,362,281,588,363,531,588,362,619]),
  ([992,31744,1015808,2164802,4357252,8659208,17318416,32505856],[188,244,244,635,244,181,244,188,362,244,531,438,545,288,597,699,231,362,588,447,700,181,447,447,438,362,701,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1015808,2164802,4329604,8682760,17318416,32505856],[244,628,244,244,288,244,283,283,651,244,444,244,181,181,177,244,281,244,281,281,187,362,362,177,244,231,244,531,531,197,447,288,447,293,293,702,181,181,703,447,444,447,281,281,447,369,369,437,362,362,447,368,368,704,447,619,447,181,181,287,369,369,545,281,281,288,231,231,705,588,588,288,531,531,545,181,281,181,597,597,183,362,362,444,181,588,181,587,587,706,281,231,281,362,362,369,281,531,281,588,588,597,362,588,362,619,619,620]),
  ([992,1015808,2164802,4329604,8659208,8682760,17318416,32505856],[244,244,283,244,181,244,674,244,281,362,244,531,447,293,181,447,447,707,281,369,362,368,447,181,288,369,281,231,588,531,183,181,183,362,181,708,363,531,588,281,362,281,588,362,619]),
  ([992,31744,1015808,2164802,4329604,8682760,17318416,32505856],[187,244,244,636,244,181,244,187,362,244,531,437,545,288,181,699,231,362,588,447,709,181,447,447,437,362,710,447,181,597,288,231,588,531,181,597,362,181,587,231,362,531,588,362,619]),
  ([992,1015808,2164802,4329604,8659208,17318416,32505856,32537600],[244,244,637,244,181,244,663,362,244,197,281,447,711,181,447,447,712,362,713,447,447,181,288,231,588,545,369,281,597,362,181,714,181,692,363,715,588,281,597,362,620,281,362]),
  ([992,31744,3115074,4329604,8659208,17318416,32505856],[281,281,187,244,447,244,244,629,244,244,444,244,181,181,177,244,597,244,664,679,675,362,362,177,244,231,244,531,531,197,447,447,369,281,288,281,181,181,281,682,700,695,281,597,281,293,709,293,281,231,281,362,362,369,588,588,711,181,181,288,181,181,447,447,597,447,288,716,288,362,362,447,231,231,717,447,588,447,447,531,447,597,597,183,362,362,444,181,588,181,718,720,719,363,363,721,531,531,722,588,588,597,362,588,362,619,619,620]),
  ([992,31744,2164802,3115074,4329604,8659208,17318416,32505856],[281,244,652,244,244,244,181,244,665,362,244,531,369,281,447,281,181,683,281,702,281,362,588,181,723,231,588,531,181,181,447,724,362,231,447,447,597,362,181,725,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p1_check : checks 6 bank2 m1p1 = true := by decide +kernel

def m1p2 : List Tagged := [
  ([992,31744,1015808,3115074,4329604,8659208,17318416,32505856],[281,244,244,244,244,181,244,666,362,244,531,369,369,281,181,684,281,293,281,362,588,181,444,597,726,362,727,619,181,181,288,288,362,231,588,531,597,362,181,728,363,531,588,362,619]),
  ([992,31744,131072,2164802,4329604,8659208,17318416,32505856],[281,729,244,639,244,181,244,667,362,244,531,437,369,281,181,685,281,703,281,362,588,730,731,732,447,181,288,231,588,531,597,362,181,733,363,531,588,362,619]),
  ([992,31744,2164802,4329604,9412872,17318416,32505856],[281,281,187,244,288,244,640,659,653,244,438,244,181,181,177,244,447,244,244,631,244,362,362,177,244,231,244,531,531,197,369,545,369,281,288,281,181,181,281,438,438,696,281,447,281,369,437,369,281,231,281,362,362,369,588,588,712,181,181,287,447,447,288,288,724,288,231,231,734,588,588,288,531,531,545,181,597,181,447,447,438,362,362,444,181,588,181,735,737,736,362,362,447,363,363,738,447,531,447,447,588,447,362,588,362,619,619,620]),
  ([992,31744,2164802,4329604,8659208,9412872,17318416,32505856],[281,244,641,244,181,244,676,244,244,362,244,531,369,281,181,438,281,707,281,369,281,362,588,181,288,447,288,231,588,531,438,181,447,362,181,739,363,531,588,362,363,447,447,362,619]),
  ([992,31744,1015808,2164802,4329604,9412872,17318416,32505856],[281,244,244,642,244,181,244,244,362,244,531,369,369,281,181,686,281,369,281,362,588,288,726,181,444,362,740,619,181,288,288,231,588,531,181,597,362,181,741,362,363,531,588,362,619]),
  ([992,31744,2164802,4329604,8659208,17809936,32505856],[281,281,187,244,288,244,241,660,241,244,444,244,181,181,177,244,597,244,243,680,243,362,362,177,244,231,244,531,531,197,369,545,369,281,288,281,181,181,281,687,701,697,281,597,281,368,710,368,281,447,281,362,362,369,588,588,713,181,181,287,288,742,288,362,362,288,231,231,743,588,588,288,531,531,545,597,597,183,181,362,181,362,362,444,181,588,181,744,746,745,362,362,597,363,363,747,531,531,748,588,588,597,362,588,362,447,619,447]),
  ([992,31744,2164802,4329604,8659208,17318416,17809936,32505856],[281,244,643,244,181,244,669,177,244,447,244,531,369,281,181,688,281,704,281,369,281,369,588,181,288,749,447,717,588,531,597,444,181,447,181,750,751,447,738,531,588,588,619,447,447]),
  ([992,31744,1015808,2164802,4329604,8659208,17809936,32505856],[281,244,244,241,244,181,244,243,362,244,531,369,369,281,181,689,281,368,281,362,588,288,727,181,444,597,740,619,181,288,362,231,588,531,597,181,362,181,752,362,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p2_check : checks 6 bank2 m1p2 = true := by decide +kernel

def m1p3 : List Tagged := [
  ([992,31744,1015808,2164802,4329604,10824010,17318416,32505856],[281,244,244,654,244,181,244,655,362,244,531,369,369,281,181,690,369,281,281,362,588,447,723,181,447,447,724,362,742,447,181,231,588,531,181,362,181,753,231,619,588,362,619]),
  ([992,31744,1015808,4329604,8659208,17318416,19483218,32505856],[281,244,244,181,244,670,177,244,288,244,531,369,181,691,281,705,281,369,545,281,588,181,447,447,734,447,749,447,717,447,597,444,181,181,754,755,288,531,588,588,619,588,531]),
  ([992,31744,1015808,2164802,8659208,17318416,32641156],[281,281,187,244,632,244,244,288,244,645,661,656,244,597,244,671,681,677,362,362,177,244,231,244,244,588,244,181,181,177,369,437,369,369,545,369,281,288,281,281,597,281,587,587,708,281,231,281,362,362,369,181,181,281,588,588,756,447,288,447,718,728,725,447,597,447,735,741,739,362,362,447,744,752,750,181,181,733,447,619,447,288,753,288,231,231,754,181,181,288,181,181,545,363,363,757,181,181,758,588,588,597,181,181,362,362,619,362]),
  ([992,31744,1015808,2164802,8659208,17318416,32505856,32641156],[281,244,244,646,244,672,362,244,197,244,181,369,369,281,281,706,281,362,714,181,692,447,719,447,736,362,745,447,181,447,288,231,288,545,181,181,363,758,597,181,597,362,620,181,362]),
  ([992,31744,1015808,2164802,4329604,8659208,17318416,32641156],[281,244,244,647,244,177,244,673,362,244,244,531,369,369,281,281,698,281,587,281,362,281,588,447,720,733,447,447,737,362,746,588,447,287,288,231,588,531,597,362,363,531,588,362,362]),
  ([992,31744,1015808,2164802,4329604,17318416,25977624,32505856],[281,244,244,648,244,181,363,244,597,244,531,369,369,281,181,693,281,369,281,369,588,447,721,181,447,447,751,447,738,447,181,755,288,588,531,444,597,181,757,588,619,531,588]),
  ([992,31744,1015808,2164802,4329604,8388608,17318416,32505856],[281,244,244,649,244,181,759,362,244,531,369,369,281,181,694,760,281,362,715,447,722,181,447,761,362,748,447,181,762,231,288,531,597,362,181,758,763,362,619]),
  ([31,31744,1015808,2165730,4329604,8659208,17318416,32505856],[276,427,244,177,181,176,597,764,362,226,526,369,244,281,181,765,281,283,281,362,588,244,244,181,447,447,766,362,241,447,244,181,244,288,362,244,244,531,597,362,181,767,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p3_check : checks 6 bank2 m1p3 = true := by decide +kernel

def m1p4 : List Tagged := [
  ([31,31744,1015808,2164802,4329604,8659944,17318416,32505856],[276,427,288,768,181,178,244,177,362,228,526,369,369,281,181,188,244,281,281,362,588,447,769,181,447,244,244,362,243,447,181,244,288,231,588,531,244,181,362,181,770,362,244,244,588,362,619]),
  ([31,992,1015808,2164802,4357252,8659208,17318416,32505856],[177,427,288,277,181,276,597,771,362,352,526,244,244,765,244,181,244,188,362,244,531,447,772,181,447,447,438,362,773,447,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([31,992,1015808,2164802,4329604,8682760,17318416,32505856],[177,427,288,278,181,774,281,276,362,353,526,244,244,283,244,181,244,281,362,244,531,447,293,181,447,281,369,362,368,447,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619]),
  ([31,992,31744,3115074,4329604,8659208,17318416,32505856],[177,276,447,427,181,426,597,775,362,776,526,281,244,244,244,181,244,769,362,244,531,447,281,181,772,281,293,281,362,588,181,181,447,288,362,231,447,447,597,362,181,777,363,531,588,362,619]),
  ([31,992,31744,2164802,4329604,9412872,17318416,32505856],[177,276,288,778,181,428,447,427,362,779,526,281,244,766,244,181,244,244,362,244,531,369,281,181,438,281,369,281,362,588,181,447,288,231,588,531,181,447,362,181,780,362,363,447,447,362,619]),
  ([31,992,31744,2164802,4329604,8659208,17809936,32505856],[177,276,288,781,181,429,597,782,362,427,526,281,244,241,244,181,244,243,362,244,531,369,281,181,773,281,368,281,362,588,181,288,362,231,588,531,597,181,362,181,783,362,363,531,588,362,447]),
  ([992,31744,1015808,2164831,4329604,8659208,17318416,32505856],[281,244,244,177,244,181,244,768,362,244,531,369,369,281,181,277,281,278,281,362,588,447,427,181,447,447,778,362,781,447,181,181,288,288,362,231,588,531,597,362,181,527,363,531,588,362,619]),
  ([31,992,31744,1015808,2164802,8659208,17318416,32641156],[177,276,427,288,527,597,577,362,602,181,526,281,244,244,767,244,770,362,244,244,181,369,369,281,281,587,281,362,181,588,447,777,447,780,362,783,181,447,288,231,181,181,363,181,588,181,362])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p4_check : checks 6 bank2 m1p4 = true := by decide +kernel

def m1p5 : List Tagged := [
  ([992,31744,1015808,2164802,4329631,8659208,17318416,32505856],[281,244,244,176,244,181,244,178,362,244,531,369,369,281,181,276,281,774,281,362,588,447,426,181,447,447,428,362,429,447,181,181,288,231,588,531,181,597,181,362,181,526,363,531,588,362,619]),
  ([992,31744,1015808,2164802,4329604,8659231,17318416,32505856],[281,244,244,764,244,181,244,177,362,244,531,369,369,281,181,771,281,276,281,362,588,447,775,181,447,447,427,362,782,447,181,288,288,231,588,531,181,597,362,181,577,362,363,531,588,362,619]),
  ([992,31744,1015808,2164802,4329604,8659208,17318431,32505856],[281,244,244,226,244,181,244,228,362,244,531,369,369,281,181,352,281,353,281,362,588,447,776,181,447,447,779,362,427,447,181,288,362,231,588,531,597,181,362,181,602,362,363,531,588,362,619]),
  ([31744,1015808,1082401,2165730,4329604,8659208,17318416,32505856],[369,281,280,244,281,181,784,281,283,281,362,588,447,785,244,244,181,447,447,786,362,241,447,244,545,180,595,620,588,530,244,181,244,288,362,244,244,531,597,362,181,787,363,531,588,362,619]),
  ([31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[369,281,788,369,281,181,188,244,281,281,362,588,447,789,447,790,181,447,244,244,362,243,447,545,180,244,595,620,588,580,181,244,288,231,588,531,244,181,362,181,791,362,244,244,588,362,619]),
  ([31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856],[369,244,281,369,281,181,185,281,792,281,362,588,244,244,447,793,181,447,447,794,362,240,447,244,545,244,181,244,595,362,244,244,531,181,288,231,588,531,597,362,181,195,363,531,588,362,619]),
  ([992,1015808,1082401,2164802,4357252,8659208,17318416,32505856],[244,244,185,244,784,244,181,244,188,362,244,531,447,435,447,795,181,447,447,438,362,796,447,545,181,180,595,620,588,797,181,181,288,231,588,531,181,597,181,362,181,588,363,531,588,362,619]),
  ([992,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[244,244,792,244,283,244,181,244,281,362,244,531,447,798,447,293,181,447,281,369,362,368,447,545,180,281,595,620,588,585,181,369,281,231,588,531,181,597,362,181,587,281,362,281,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p5_check : checks 6 bank2 m1p5 = true := by decide +kernel

def m1p6 : List Tagged := [
  ([992,1015808,1113121,2164802,4329604,8659208,17318416,32505856],[244,244,281,244,280,244,181,244,788,362,244,531,281,369,447,290,181,447,447,799,362,365,447,369,281,181,180,281,595,281,362,281,588,181,288,231,588,531,597,362,181,800,363,531,588,362,619]),
  ([992,31744,1082401,3115074,4329604,8659208,17318416,32505856],[281,244,793,244,244,244,181,244,790,362,244,531,281,290,447,281,181,795,281,293,281,362,588,447,545,180,595,620,588,540,181,181,447,288,362,231,447,447,597,362,181,801,363,531,588,362,619]),
  ([992,31744,1082401,2164802,4329604,9412872,17318416,32505856],[281,244,794,244,786,244,181,244,244,362,244,531,281,799,369,281,181,438,281,369,281,362,588,545,180,447,595,620,588,590,181,447,288,231,588,531,181,447,362,181,802,362,363,447,447,362,619]),
  ([992,31744,1082401,2164802,4329604,8659208,17809936,32505856],[281,244,240,244,241,244,181,244,243,362,244,531,281,365,369,281,181,796,281,368,281,362,588,545,180,595,362,620,588,615,181,288,362,231,588,531,597,181,362,181,803,362,363,531,588,362,447]),
  ([992,31744,2065441,2164802,4329604,8659208,17318416,32505856],[281,244,244,244,785,244,181,244,789,362,244,531,281,369,369,281,181,435,281,798,281,362,588,447,545,181,447,447,595,362,620,447,447,181,288,231,588,531,597,362,181,445,363,531,588,362,619]),
  ([992,31744,1015808,1082401,2164802,8659208,17318416,32641156],[281,244,244,195,244,787,244,791,362,244,244,181,369,281,800,369,281,281,587,281,362,181,588,447,445,447,801,447,802,362,803,181,447,545,595,620,181,180,288,231,181,181,363,181,588,181,362]),
  ([992,31744,1015808,2164802,4329604,8659208,17318416,32539681],[281,244,244,530,244,181,244,580,362,244,244,531,369,369,281,181,797,281,585,281,362,281,588,447,540,181,447,447,590,362,615,447,447,181,288,231,588,531,597,362,181,180,363,531,588,362,619])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p6_check : checks 6 bank2 m1p6 = true := by decide +kernel

def bank1 : Array (List Wire) := (m1p0.map Prod.fst ++ m1p1.map Prod.fst ++ m1p2.map Prod.fst ++ m1p3.map Prod.fst ++ m1p4.map Prod.fst ++ m1p5.map Prod.fst ++ m1p6.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank1_ok : Excludes 7 bank1.toList := by

  unfold bank1

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m1p0_check bank2_ok) (page_excludes m1p1_check bank2_ok)) (page_excludes m1p2_check bank2_ok)) (page_excludes m1p3_check bank2_ok)) (page_excludes m1p4_check bank2_ok)) (page_excludes m1p5_check bank2_ok)) (page_excludes m1p6_check bank2_ok))

def m0p0 : List Tagged := [
  ([992,31744,1015808,2164802,4329604,8659208,17318416,32505856],[281,281,187,244,625,244,244,288,244,626,628,627,244,444,244,181,181,177,244,597,244,629,631,630,362,362,177,244,231,244,531,531,197,369,437,369,369,545,369,281,288,281,181,181,281,632,634,633,281,597,281,635,637,636,281,231,281,362,362,369,588,588,638,447,288,447,639,641,640,181,181,642,447,444,447,447,597,447,643,645,644,362,362,447,646,648,647,447,619,447,181,181,287,288,649,288,231,231,650,588,588,288,531,531,545,597,597,183,362,362,444,181,588,181,651,653,652,363,363,654,531,531,655,588,588,597,362,588,362,619,619,620]),
  ([992,31744,1015808,2164802,4329604,8659208,17318416,32505856,31],[281,244,244,656,244,181,244,657,362,244,531,369,369,281,181,658,281,659,281,362,588,447,660,181,447,447,661,362,662,447,181,288,231,588,531,597,362,181,664,363,531,588,362,619,177,276,427,288,663,181,665,597,666,362,667,526]),
  ([992,31744,1015808,2164802,4329604,8659208,17318416,32505856,1082401],[281,244,244,668,244,181,244,669,362,244,531,244,670,369,369,281,181,671,281,672,281,362,588,281,673,447,674,181,447,447,675,362,676,447,447,677,181,288,231,588,531,597,362,181,678,363,531,588,362,619,545,180,595,620,588,679])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m0p0_check : checks 7 bank1 m0p0 = true := by decide +kernel

def bank0 : Array (List Wire) := (m0p0.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank0_ok : Excludes 8 bank0.toList := by

  unfold bank0

  exact (page_excludes m0p0_check bank1_ok)

theorem roots_checked : Excludes 8 roots := by
  have exact_roots : bank0.toList = roots := by decide +kernel
  rw [← exact_roots]
  exact bank0_ok

theorem excluded : ¬ BuildSymmetry.build ops goal 8 initial := excludes_of_roots roots_checked

end Mono124210

end PEqualNP.Outside.V_meta_124210__k11

open PEqualNP.Outside.V_meta_124210__k11

theorem PEqualNP.Outside.V_meta_124210__k11 :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact complete Mono124210.roots_checked
