import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124375__k13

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

namespace MonoKeeps124375
open FrontierChecker
abbrev Wire := BitVec 20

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

end MonoKeeps124375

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

end Projection124210

namespace Projection124375

open BuildSymmetry CircuitSupport
open PhysicalMono124210 (input initial)

def selected : List (Fin 36) := [0, 1, 2, 4, 6, 7, 8, 10, 12, 13, 14, 16, 24, 25, 26, 28, 30, 31, 32, 34]
def index (i : Fin 20) : Fin 36 := selected.getD i.val 0
def project (x : BitVec 36) : BitVec 20 := PackedPairCover.packBy index x

theorem project_and (a b : BitVec 36) :
    project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 20 := ⟨i,hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, PackedPairCover.packBy_get, BitVec.getLsbD_and]

theorem project_or (a b : BitVec 36) :
    project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 20 := ⟨i,hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, PackedPairCover.packBy_get, BitVec.getLsbD_or]

def goal : BitVec 36 := 11358130165
def projectedGoal : BitVec 20 := 150781
def projectedRaw : List (BitVec 20) := [15,240,3840,61440,983040,69905,139810,279620,559240]
def projectedInitial : Finset (BitVec 20) := projectedRaw.toFinset

theorem goal_projected : project goal = projectedGoal := by decide +kernel

private theorem included_initial (s : Finset (BitVec 36)) (sub : s ⊆ initial) :
    ((s.image project).filter (fun w => w ≠ 0 ∧ w ≠ BitVec.allOnes 20)) ⊆ projectedInitial := by
  have listed : ∀ k : Fin 12, project (input k) = 0 ∨ project (input k) ∈ projectedInitial := by
    intro k
    fin_cases k <;> decide +kernel
  have zeroP : project 0 = 0 := by decide +kernel
  intro w mem
  obtain ⟨him, hw⟩ := Finset.mem_filter.mp mem
  obtain ⟨orig, ori, rfl⟩ := Finset.mem_image.mp him
  rcases Finset.mem_insert.mp (sub ori) with rfl | raw
  · exact False.elim (hw.1 zeroP)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact (listed k).resolve_left hw.1

theorem input_forced {p q : Nat} {x : BitVec 36} {s : Finset (BitVec 36)} {n : Nat}
    (b : build PhysicalMono124210.ops goal n s) (sub : s ⊆ initial)
    (ptrue : goal.getLsbD p = true) (qfalse : goal.getLsbD q = false)
    (only : ∀ k : Fin 12, input k ≠ x → (input k).getLsbD p ≤ (input k).getLsbD q) :
    x ∈ s := by
  by_contra absent
  have ordered : ∀ w ∈ s, w.getLsbD p ≤ w.getLsbD q := by
    intro w mem
    rcases Finset.mem_insert.mp (sub mem) with rfl | raw
    · simp [BitVec.getLsbD_zero]
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
      exact only k (fun eq => absent (eq ▸ mem))
  have contra := Projection124210.build_order b ordered
  rw [ptrue,qfalse] at contra
  exact (by decide : ¬ true ≤ false) contra

theorem need3 {s : Finset (BitVec 36)} {n : Nat} (b : build PhysicalMono124210.ops goal n s)
    (sub : s ⊆ initial) : input 3 ∈ s := by
  apply input_forced (p := 18) (q := 12) b sub (by decide) (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem need9 {s : Finset (BitVec 36)} {n : Nat} (b : build PhysicalMono124210.ops goal n s)
    (sub : s ⊆ initial) : input 9 ∈ s := by
  apply input_forced (p := 33) (q := 30) b sub (by decide) (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem need11 {s : Finset (BitVec 36)} {n : Nat} (b : build PhysicalMono124210.ops goal n s)
    (sub : s ⊆ initial) : input 11 ∈ s := by
  apply input_forced (p := 5) (q := 1) b sub (by decide) (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem projected_build {n : Nat} (bound : n ≤ 12)
    (b : build PhysicalMono124210.ops goal n initial) :
    build PhysicalMono124210.ops projectedGoal 9 projectedInitial := by
  obtain ⟨k, k_bound, s, sub, use⟩ := extract_used _ _ _ _ b
  have good : project goal ≠ 0 ∧ project goal ≠ BitVec.allOnes 20 := by
    rw [goal_projected]
    decide
  obtain ⟨m, m_bound, out⟩ := Projection124210.project_used project project_and project_or good use
  change m + (s.filter (fun w => project w = 0)).card ≤ k at m_bound
  change build PhysicalMono124210.ops (project goal) m
    ((s.image project).filter (fun w => w ≠ 0 ∧ w ≠ BitVec.allOnes 20)) at out
  have old := use.to_build
  have gone3 : input 3 ∈ s.filter (fun w => project w = 0) := Finset.mem_filter.mpr ⟨need3 old sub, by decide +kernel⟩
  have gone9 : input 9 ∈ s.filter (fun w => project w = 0) := Finset.mem_filter.mpr ⟨need9 old sub, by decide +kernel⟩
  have gone11 : input 11 ∈ s.filter (fun w => project w = 0) := Finset.mem_filter.mpr ⟨need11 old sub, by decide +kernel⟩
  have below : ({input 3,input 9,input 11} : Finset (BitVec 36)) ⊆ s.filter (fun w => project w = 0) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact gone3
    · exact gone9
    · exact gone11
  have loss : 3 ≤ (s.filter (fun w => project w = 0)).card := by
    have card : ({input 3,input 9,input 11} : Finset (BitVec 36)).card = 3 := by decide
    rw [← card]
    exact Finset.card_le_card below
  rw [goal_projected] at out
  exact NormalizeCircuits.build_more_fuel _ _ _ (by omega)
    (build_more_inputs _ _ _ (included_initial s sub) out)

open PEqualNP.CircuitLowerBounds PEqualNP.Represents PEqualNP.MetaComplexity

theorem physical_reduction (C : Circuit) (basis : Monotone2 C) (bound : C.size ≤ 12)
    (fits : Represents (fun (i j : Fin 6) => (11358130165 : Nat).testBit (6 * i.val + j.val)) C) :
    build PhysicalMono124210.ops projectedGoal 9 projectedInitial := by
  apply projected_build bound
  apply PhysicalMono124210.build_of_representation _ (by decide) C basis
  intro i j
  rw [fits]
  have bounded : 6 * i.val + j.val < 36 := by omega
  simp only [PhysicalMono124210.table, show goal = BitVec.ofNat 36 11358130165 from rfl,
    BitVec.getLsbD_ofNat, bounded, decide_true, Bool.true_and]

end Projection124375

namespace Mono124375

open BuildSymmetry CircuitSupport FrontierChecker

abbrev Wire := BitVec 20

def goal : Wire := 150781

def raw : List Wire := [15,240,3840,61440,983040,69905,139810,279620,559240]

def initial : Finset Wire := raw.toFinset

def ops (a b : Wire) : Finset Wire :=
  ({a &&& b, a ||| b} : Finset Wire).filter (fun z => z ≠ 0 ∧ z ≠ 1048575)

theorem legal {a b z : Wire} (h : z ∈ ops a b) :
    (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ 1048575 := by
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
        if z != 0 && z != 1048575 && !xs.contains z then
          MonoKeeps124375.keeps.filterMap fun (ka,kb) =>
            let ys := z :: MonoKeeps124375.retainList xs a b ka kb
            if ys.length ≤ n + 1 then some ys else none
        else []
    else []

theorem candidate (xs : List Wire) (n : Nat) {a b z : Wire} {ka kb : Bool}
    (ha : a ∈ xs) (hb : b ∈ xs) (order : a.toNat < b.toNat)
    (choice : z ∈ [a &&& b, a ||| b]) (nz : z ≠ 0) (nf : z ≠ 1048575)
    (fresh : z ∉ xs) (fits : (z :: MonoKeeps124375.retainList xs a b ka kb).length ≤ n + 1) :
    z :: MonoKeeps124375.retainList xs a b ka kb ∈ children n xs := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  have ok : (z != 0 && z != 1048575 && !xs.contains z) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨nz,nf⟩,fresh⟩
  simp only [order, ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨z, choice, ?_⟩
  simp only [ok, ite_true]
  exact List.mem_filterMap.mpr ⟨(ka,kb),MonoKeeps124375.pair_keeps ka kb, ite_eq_left fits⟩

theorem has_child (xs : List Wire) (nd : xs.Nodup) (n m : Nat) (nm : n ≤ m)
    (h : Used ops goal (n + 1) xs.toFinset) :
    ∃ ys ∈ children m xs, Used ops goal n ys.toFinset := by
  generalize hs : xs.toFinset = s at h
  obtain ⟨after,a,b,z,ab,za,zb,permitted,live,rest,rfl⟩ := h
  let ka := decide (a ∈ after)
  let kb := decide (b ∈ after)
  let ys := z :: MonoKeeps124375.retainList xs a b ka kb
  have memA : a ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have memB : b ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have fresh : z ∉ xs := fun h =>
    predecessor_excludes_new after a b z za zb (hs ▸ List.mem_toFinset.mpr h)
  have newND : ys.Nodup :=
    List.nodup_cons.mpr ⟨fun h => fresh (List.mem_of_mem_filter h), nd.filter _⟩
  have eq : ys.toFinset = after := by
    dsimp only [ys]
    rw [List.toFinset_cons, MonoKeeps124375.retainList_set, hs]
    exact retained_from_predecessor after a b z ab za zb live
  have fits : ys.length ≤ m + 1 := by
    rw [← List.toFinset_card_of_nodup newND, eq]
    exact rest.card_le.trans (Nat.succ_le_succ nm)
  obtain ⟨choice,nz,nf⟩ := legal permitted
  have allowed : z ∈ [a &&& b,a ||| b] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using choice
  refine ⟨ys,?_,eq.symm ▸ rest⟩
  rcases lt_or_gt_of_ne (fun h => ab (BitVec.toNat_inj.mp h)) with toward | away
  · exact candidate xs m memA memB toward allowed nz nf fresh fits
  · have swapped := MonoKeeps124375.retainList_swap xs a b ka kb
    change (z :: MonoKeeps124375.retainList xs a b ka kb).length ≤ m + 1 at fits
    change z :: MonoKeeps124375.retainList xs a b ka kb ∈ children m xs
    rw [swapped] at fits ⊢
    have allowedSwap : z ∈ [b &&& a,b ||| a] := by
      simpa only [BitVec.and_comm b a,BitVec.or_comm b a] using allowed
    exact candidate xs m memB memA away allowedSwap nz nf fresh fits

def checkedTag (next : Array (List Wire)) (state : List Wire) (reason : Nat) : Bool :=
  if reason < 400 then
    let p := reason / 20
    let q := reason % 20
    goal.getLsbD p && !goal.getLsbD q && state.all (fun w => !rise p q w)
  else
    match next[reason - 400]? with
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
    by_cases cut : tag < 400
    · simp only [checkedTag, cut, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact no_used_of_cut child _ _ k h.1.1 h.1.2 h.2 tail
    · simp only [checkedTag, cut, ite_false] at h
      cases index : next[tag-400]? with
      | none => simp [index] at h
      | some state =>
        rw [index] at h
        have same : state.toFinset = child.toFinset :=
          (congrArg List.toFinset (beq_iff_eq.mp h)).trans (FrontierCert.sorted_toFinset child)
        obtain ⟨inside,found⟩ := Array.getElem?_eq_some_iff.mp index
        have present : state ∈ next.toList := found ▸ Array.getElem_mem_toList inside
        exact exclusions state present k kf (same.symm ▸ tail)

end Mono124375

namespace Mono124375
open BuildSymmetry CircuitSupport

def requirements : List (Wire × Fin 20 × Fin 20) := [(15,0,8), (240,4,8), (3840,10,18), (61440,14,18), (983040,17,1), (69905,0,1), (139810,17,16), (279620,2,1), (559240,3,1)]
def core : List Wire := requirements.map Prod.fst
def roots : List (List Wire) := [core]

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

theorem initial_core : initial = core.toFinset := by decide +kernel

theorem excludes_of_roots (verified : Excludes 9 roots) :
    ¬ build ops goal 9 initial := by
  intro built
  obtain ⟨k, kbound, support, hsubset, used⟩ := extract_used ops goal 9 initial built
  have ident : core.toFinset = support := Finset.Subset.antisymm (has_core hsubset used)
    (initial_core ▸ hsubset)
  exact verified core (by simp [roots]) k kbound (ident.symm ▸ used)
end Mono124375

namespace Mono124375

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

end Mono124375

namespace ValueUpper124375

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (i j : Fin 6) : Bool := Nat.testBit 11358130165 (6 * i.val + j.val)

def witnessCircuit : Circuit :=
  ⟨[⟨.or, [1,3]⟩, ⟨.or, [7,9]⟩, ⟨.or, [8,11]⟩, ⟨.or, [0,2]⟩,
    ⟨.and, [0,6]⟩, ⟨.or, [16,12]⟩, ⟨.or, [15,4]⟩, ⟨.or, [15,13]⟩,
    ⟨.and, [18,14]⟩, ⟨.or, [17,20]⟩, ⟨.or, [10,5]⟩, ⟨.and, [19,22]⟩,
    ⟨.or, [21,23]⟩], 24⟩

theorem upper :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 13 ∧
      PEqualNP.Represents.Represents target C := by
  refine ⟨witnessCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witnessCircuit, Monotone2]
  · unfold NestedCover.ReadsBack
    decide +kernel

end ValueUpper124375

theorem complete (verified : Mono124375.Excludes 9 Mono124375.roots) :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨ValueUpper124375.upper, ?_⟩
  intro C basis _ represents
  by_contra tooSmall
  have bound : C.size ≤ 12 := by omega
  have built := Projection124375.physical_reduction C basis bound represents
  exact Mono124375.excludes_of_roots verified built

namespace Mono124375

def bank7 : Array (List Wire) := #[]

theorem bank7_ok : Excludes 2 bank7.toList := empty _

def m6p0 : List Tagged := [
  ([3855,131313,279620,587912],[218,1,295,218,218,228,295,138,228,155,228,295]),
  ([3855,131312,279620,587913],[88,295,218,218,228,295,138,228,155,228,295]),
  ([3855,131312,279621,587912],[88,295,218,218,228,295,138,228,155,228,295]),
  ([15,73489,147696,838860],[218,1,101,228,75,295,88,1,228,228,295]),
  ([16399,73489,131312,838860],[295,1,101,228,295,218,88,1,228,228,155]),
  ([15,89873,131312,838860],[295,1,101,228,75,295,88,1,228,228,155])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m6p0_check : checks 2 bank7 m6p0 = true := by decide +kernel

def bank6 : Array (List Wire) := (m6p0.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank6_ok : Excludes 3 bank6.toList := by

  unfold bank6

  exact (page_excludes m6p0_check bank7_ok)

def m5p0 : List Tagged := [
  ([255,127473,143138,279620,1017992],[75,75,218,88,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([255,127249,143138,279796,1017992],[75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([255,127249,143138,279620,1018104],[75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([241,61440,143151,559240,1000516],[155,218,1,228,155,295,138,218,75,228,299,41,295,218,228,295,218,228,295]),
  ([241,61440,143151,279620,1017992],[155,218,1,295,138,228,155,218,75,41,295,228,298,295,218,218,228,228,295]),
  ([241,3855,193058,559240,1000516],[218,1,1,1,228,155,295,138,218,75,218,228,295,218,228,359,41,295,228,295]),
  ([241,3855,131072,279620,587912],[218,1,400,295,138,228,155,341,295,218,218,228,358,359,228,295]),
  ([3855,61440,131313,279620,559240],[75,218,1,295,218,218,228,155,41,295,228,400,295,138,228,155,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p0_check : checks 3 bank6 m5p0 = true := by decide +kernel

def m5p1 : List Tagged := [
  ([240,3855,131072,279620,587913],[88,401,295,138,228,155,341,295,218,218,228,358,359,228,295]),
  ([3855,61441,131312,279620,559240],[218,75,88,295,218,218,228,155,1,295,228,401,295,138,228,155,295]),
  ([240,61440,143151,559240,1000517],[155,218,88,228,155,295,138,218,75,228,299,1,295,218,228,295,218,228,295]),
  ([240,61440,143151,279621,1017992],[155,218,88,295,138,228,155,218,75,1,295,228,298,295,218,218,228,228,295]),
  ([240,3855,193058,559240,1000517],[88,88,155,228,155,295,138,218,75,218,228,295,218,228,359,1,295,228,295]),
  ([240,3855,131072,279621,587912],[88,402,295,138,228,155,341,295,218,218,228,358,359,228,295]),
  ([3855,61440,131312,279621,559240],[75,88,295,218,218,228,155,1,295,228,402,295,138,228,155,295]),
  ([240,61440,143151,559241,1000516],[155,218,88,228,155,295,138,218,75,228,299,41,295,218,228,295,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p1_check : checks 3 bank6 m5p1 = true := by decide +kernel

def m5p2 : List Tagged := [
  ([240,61440,143151,279620,1017993],[155,218,88,295,138,228,155,218,75,41,295,228,298,295,218,218,228,228,295]),
  ([240,3855,193058,559241,1000516],[88,88,155,228,155,295,138,218,75,218,228,295,218,228,1,41,295,228,295]),
  ([3855,61440,131312,279620,559241],[75,88,295,218,218,228,155,41,295,228,401,295,138,228,155,295]),
  ([240,3855,131073,279620,587912],[88,400,295,138,228,155,218,1,295,218,218,228,358,359,228,295]),
  ([1,3855,131312,279620,587912],[400,402,401,88,295,218,218,228,295,138,228,155,228,295]),
  ([15,3840,131313,279620,587912],[400,75,1,295,41,228,75,88,295,218,218,228,295,138,228,155,228,295]),
  ([15,3841,131312,279620,587912],[218,1,101,295,41,228,75,88,295,218,218,228,295,138,228,155,228,295]),
  ([15,3840,131312,279620,587913],[401,101,295,41,228,75,88,295,218,218,228,295,138,228,155,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p2_check : checks 3 bank6 m5p2 = true := by decide +kernel

def m5p3 : List Tagged := [
  ([15,3840,131312,279621,587912],[402,101,295,1,228,75,88,295,218,218,228,295,138,228,155,228,295]),
  ([61440,131313,143151,279620,559240],[155,218,75,41,295,228,73,218,1,295,138,228,155,295,218,218,228,295]),
  ([240,61440,143151,410693,559240],[155,218,88,295,138,228,155,218,75,1,295,228,73,295,218,218,228,295]),
  ([240,61440,143151,279620,690313],[155,218,88,295,138,228,155,218,75,41,295,228,13,295,218,218,228,295]),
  ([3840,16624,139823,838860,987409],[88,218,8,41,228,218,218,295,101,228,295,295,88,228,75,75,1,228,228]),
  ([3840,16624,69905,139823,1035468],[88,218,9,218,8,41,228,295,88,295,101,228,295,75,1,228,228,228,75]),
  ([240,20224,139823,838860,987409],[88,75,101,228,155,1,88,295,8,41,228,295,218,228,75,75,1,228,228]),
  ([240,20224,69905,139823,1035468],[88,1,88,75,101,228,155,295,9,295,8,41,228,75,1,228,228,228,75])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p3_check : checks 3 bank6 m5p3 = true := by decide +kernel

def m5p4 : List Tagged := [
  ([240,3840,156207,838860,987409],[88,295,101,228,155,1,88,295,8,41,228,218,218,228,295,295,1,228,228]),
  ([240,3840,69905,156207,1035468],[88,1,88,295,101,228,155,218,9,295,8,41,228,295,1,228,228,228,295]),
  ([15,127249,143346,279796,1017992],[75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,127249,143346,279620,1018104],[75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,127473,143138,279796,1017992],[75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,240,73489,147456,838860],[101,218,1,341,228,75,218,88,403,228,155,348,1,228,228,295]),
  ([15,73489,147696,279620,559240],[218,1,101,75,41,228,75,218,88,1,218,218,228,41,138,228,155,403]),
  ([16399,73489,131312,279620,559240],[218,1,101,75,41,228,75,218,88,1,218,218,228,41,138,228,155,404])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p4_check : checks 3 bank6 m5p4 = true := by decide +kernel

def m5p5 : List Tagged := [
  ([240,16399,73489,131072,838860],[101,218,88,404,228,155,295,1,341,228,295,348,1,228,359]),
  ([15,16624,73489,131072,838860],[101,218,1,341,228,75,295,88,403,228,295,348,1,228,359]),
  ([15,89873,131312,279620,559240],[218,1,101,75,41,228,75,218,88,1,218,218,228,41,138,228,155,405]),
  ([15,240,89873,131072,838860],[101,295,1,341,228,75,295,88,405,228,155,348,1,228,359]),
  ([15,73489,131312,279620,575624],[218,1,101,295,41,228,75,218,88,295,218,218,228,295,138,228,155,228,295]),
  ([15,16384,73489,131312,838860],[404,218,1,101,228,75,405,403,218,88,1,228,228,155]),
  ([73489,131327,192752,279620,559240],[218,1,218,235,295,218,218,228,75,75,295,41,228,75,41,295,228,232,295]),
  ([61440,131327,204785,279620,559240],[75,218,235,41,295,228,232,218,1,295,41,228,75,295,218,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p5_check : checks 3 bank6 m5p5 = true := by decide +kernel

def m5p6 : List Tagged := [
  ([61440,73489,131327,410868,559240],[218,235,75,41,295,228,232,218,1,295,218,218,228,295,41,228,75,228,295]),
  ([61440,73489,131327,279620,690424],[218,235,75,41,295,228,232,218,1,295,218,218,228,295,41,228,75,228,295]),
  ([15,73489,192752,410868,559240],[218,1,75,295,41,228,75,218,235,295,218,218,228,41,295,228,232,228,295]),
  ([15,61440,204785,410868,559240],[75,218,1,295,41,228,75,218,235,41,295,228,232,295,218,218,228,228,295]),
  ([15,61440,204785,279620,690424],[75,218,1,295,41,228,75,218,155,41,295,228,232,295,218,218,228,228,295]),
  ([15,61440,73489,410868,690424],[75,218,1,295,41,228,75,218,235,41,295,228,232,295,218,218,228,228,295]),
  ([240,16399,69905,143138,1035468],[101,1,88,218,88,228,155,295,1,295,8,228,295,218,1,228,228,41,228]),
  ([15,16624,69905,143138,1035468],[101,75,1,218,8,228,75,295,88,295,88,228,295,218,1,228,228,41,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p6_check : checks 3 bank6 m5p6 = true := by decide +kernel

def m5p7 : List Tagged := [
  ([15,240,69905,159522,1035468],[101,75,1,295,8,228,75,1,88,295,88,228,155,295,1,228,228,41,228]),
  ([127249,131327,135152,279620,559240],[75,75,218,235,1,295,228,228,218,88,295,41,228,75,295,218,218,228,295]),
  ([3840,131327,258545,279620,559240],[88,218,235,295,218,218,228,75,75,295,41,228,75,1,295,228,228,295]),
  ([3840,127249,131327,410868,559240],[218,235,8,295,218,218,228,75,75,1,295,228,228,295,41,228,75,228,295]),
  ([3840,127249,131327,279620,690424],[218,235,8,295,218,218,228,75,75,1,295,228,228,295,41,228,75,228,295]),
  ([15,127249,135152,410868,559240],[75,75,8,295,41,228,75,218,235,1,295,228,228,295,218,218,228,228,295]),
  ([15,127249,135152,279620,690424],[75,75,8,295,41,228,75,218,155,1,295,228,228,295,218,218,228,228,295]),
  ([15,3840,258545,410868,559240],[8,75,75,295,41,228,75,218,235,295,218,218,228,1,295,228,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p7_check : checks 3 bank6 m5p7 = true := by decide +kernel

def m5p8 : List Tagged := [
  ([15,3840,127249,410868,690424],[8,75,75,295,41,228,75,218,235,295,218,218,228,1,295,228,228,228,295]),
  ([15,3840,69905,147696,838860],[8,75,1,101,228,75,218,403,88,41,228,295,88,228,228,295]),
  ([240,3840,69905,147471,1035468],[88,1,88,101,228,155,218,216,8,41,228,295,1,228,228,228,295]),
  ([15,3840,69905,147696,1035468],[8,75,1,101,228,75,218,216,88,41,228,295,88,228,228,228,295]),
  ([15,240,69905,151296,1035468],[101,75,1,8,228,75,1,88,88,228,155,295,216,228,228,41,228]),
  ([3840,16399,69905,131312,838860],[8,218,404,88,41,228,295,1,101,228,295,1,88,228,228,155]),
  ([15,20224,69905,131312,838860],[8,75,1,101,228,75,295,405,88,41,228,1,88,228,228,155]),
  ([15,3840,86289,131312,838860],[8,295,1,101,228,75,295,405,88,41,228,295,88,228,228,228,155])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p8_check : checks 3 bank6 m5p8 = true := by decide +kernel

def m5p9 : List Tagged := [
  ([69905,131327,135152,279620,587912],[75,1,218,232,208,228,228,218,88,295,41,228,75,295,218,218,228,228,295]),
  ([3840,131327,201201,279620,587912],[88,218,232,295,218,218,228,75,1,295,41,228,75,295,208,228,228,228,295]),
  ([3840,69905,131327,410868,587912],[218,232,8,295,218,218,228,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([3840,69905,131327,279620,719096],[218,232,8,295,218,218,228,75,1,208,228,228,295,41,228,75,228,295]),
  ([15,69905,135152,410868,587912],[75,1,8,295,41,228,75,218,232,295,88,228,228,295,218,218,228,228,295]),
  ([15,69905,135152,279620,719096],[75,1,8,295,41,228,75,218,232,208,228,228,295,218,218,228,228,295]),
  ([15,3840,201201,410868,587912],[8,75,1,295,41,228,75,218,232,295,218,218,228,295,88,228,228,228,295]),
  ([15,3840,69905,410868,719096],[8,75,1,295,41,228,75,218,232,295,218,218,228,295,208,228,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m5p9_check : checks 3 bank6 m5p9 = true := by decide +kernel

def bank5 : Array (List Wire) := (m5p0.map Prod.fst ++ m5p1.map Prod.fst ++ m5p2.map Prod.fst ++ m5p3.map Prod.fst ++ m5p4.map Prod.fst ++ m5p5.map Prod.fst ++ m5p6.map Prod.fst ++ m5p7.map Prod.fst ++ m5p8.map Prod.fst ++ m5p9.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank5_ok : Excludes 4 bank5.toList := by

  unfold bank5

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m5p0_check bank6_ok) (page_excludes m5p1_check bank6_ok)) (page_excludes m5p2_check bank6_ok)) (page_excludes m5p3_check bank6_ok)) (page_excludes m5p4_check bank6_ok)) (page_excludes m5p5_check bank6_ok)) (page_excludes m5p6_check bank6_ok)) (page_excludes m5p7_check bank6_ok)) (page_excludes m5p8_check bank6_ok)) (page_excludes m5p9_check bank6_ok))

def m4p0 : List Tagged := [
  ([255,73713,193058,279620,559240,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355]),
  ([255,61440,73713,131072,279620,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([255,4080,127249,131072,279620,559240],[218,88,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([255,4080,127249,139810,279620,1017992],[218,88,75,75,75,13,295,41,228,75,218,235,218,101,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([255,4080,69905,193058,559240,1000516],[218,88,75,1,75,75,228,75,295,41,218,216,218,101,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([255,4080,139810,279620,587912,987409],[218,88,75,73,295,41,228,75,75,1,218,101,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([255,4080,69905,131072,279620,587912],[218,88,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([255,61680,73489,131072,279620,559240],[75,75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p0_check : checks 4 bank5 m4p0 = true := by decide +kernel

def m4p1 : List Tagged := [
  ([255,127473,143138,279620,559240,983040],[75,75,218,88,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,400]),
  ([255,61680,69905,143138,559240,1000516],[75,75,75,1,218,8,228,75,295,41,1,296,218,101,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([255,61680,69905,143138,279620,1017992],[75,75,75,1,218,8,295,41,228,75,1,400,218,101,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([255,3840,127473,131072,279620,559240],[88,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([255,3840,127473,139810,279620,1017992],[88,75,75,75,13,295,41,228,75,218,235,218,400,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([255,3840,139810,279620,588024,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([255,3840,69905,131072,279620,588024],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([3840,61440,140031,279620,559240,987633],[235,218,88,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p1_check : checks 4 bank5 m4p1 = true := by decide +kernel

def m4p2 : List Tagged := [
  ([3840,61440,70129,140031,559240,1000516],[235,218,9,218,88,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([3840,61440,70129,140031,279620,1017992],[235,218,9,218,88,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([255,61440,70129,143138,559240,1000516],[75,75,1,218,88,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([255,61440,70129,143138,279620,1017992],[75,75,1,218,88,295,41,228,75,1,400,218,235,41,295,228,298,218,1,295,208,228,228,295,218,218,228,228,295]),
  ([255,3840,70129,193058,559240,1000516],[88,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([255,3840,139810,279620,587912,987633],[88,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([255,3840,70129,131072,279620,587912],[88,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,295,208,228,228,358,359,228,295]),
  ([3840,61440,140031,279796,559240,987409],[235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p2_check : checks 4 bank5 m4p2 = true := by decide +kernel

def m4p3 : List Tagged := [
  ([3840,61440,69905,140031,559240,1000692],[235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([3840,61440,69905,140031,279796,1017992],[235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([255,73489,193058,279796,559240,983040],[218,1,75,75,295,41,228,75,138,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355]),
  ([255,61440,73489,131072,279796,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([255,127249,143138,279796,559240,983040],[75,75,218,8,295,41,228,75,138,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,401]),
  ([255,61440,69905,143138,559240,1000692],[75,75,1,218,8,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([255,61440,69905,143138,279796,1017992],[75,75,1,218,8,295,41,228,75,1,401,218,235,41,295,228,298,218,1,295,208,228,228,295,218,218,228,228,295]),
  ([255,3840,127249,131072,279796,559240],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p3_check : checks 4 bank5 m4p3 = true := by decide +kernel

def m4p4 : List Tagged := [
  ([255,3840,127249,139810,279796,1017992],[8,75,75,75,13,295,41,228,75,218,235,218,401,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([255,3840,69905,193058,559240,1000692],[8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([255,3840,139810,279796,587912,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([255,3840,69905,131072,279796,587912],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,295,208,228,228,358,359,228,295]),
  ([3840,61440,140031,279620,559352,987409],[235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([3840,61440,69905,140031,559352,1000516],[235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([3840,61440,69905,140031,279620,1018104],[235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([255,73489,193058,279620,559352,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p4_check : checks 4 bank5 m4p4 = true := by decide +kernel

def m4p5 : List Tagged := [
  ([255,61440,73489,131072,279620,559352],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([255,127249,143138,279620,559352,983040],[75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,402]),
  ([255,61440,69905,143138,559352,1000516],[75,75,1,218,8,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([255,61440,69905,143138,279620,1018104],[75,75,1,218,8,295,41,228,75,1,402,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([255,3840,127249,131072,279620,559352],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([255,3840,127249,139810,279620,1018104],[8,75,75,75,13,295,41,228,75,218,235,218,402,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([255,3840,69905,193058,559352,1000516],[8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([255,73489,193058,279620,559240,983280],[218,1,75,75,295,41,228,75,75,138,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p5_check : checks 4 bank5 m4p5 = true := by decide +kernel

def m4p6 : List Tagged := [
  ([255,61440,73489,131104,279620,559240],[75,218,1,75,101,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([255,127249,143138,279620,559240,983280],[75,75,218,8,295,41,228,75,75,138,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,402]),
  ([255,3840,127249,131104,279620,559240],[88,75,75,75,101,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([255,3840,69905,131104,279620,587912],[88,75,1,75,101,295,41,228,75,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([255,61440,73489,131312,279620,559240],[75,218,1,75,101,295,41,228,75,218,235,355,41,295,228,232,218,348,295,218,218,228,295,358,228,359,295]),
  ([240,255,127249,143138,279620,1017992],[1,400,218,101,295,401,228,402,75,75,218,8,295,41,228,75,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([255,3840,127249,131312,279620,559240],[8,75,75,75,101,295,41,228,75,218,235,348,295,218,218,228,1,348,1,295,228,228,295,358,228,359,295]),
  ([255,3840,69905,131312,279620,587912],[8,75,1,75,101,295,41,228,75,218,232,348,295,218,218,228,1,348,208,228,228,295,358,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p6_check : checks 4 bank5 m4p6 = true := by decide +kernel

def m4p7 : List Tagged := [
  ([240,61455,69905,143151,559240,1000516],[155,1,88,218,88,228,155,295,138,298,1,218,75,228,61,8,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([240,61455,69905,143151,279620,1017992],[155,1,88,218,88,295,138,228,155,298,1,218,75,8,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([240,3855,69905,193071,559240,1000516],[88,1,88,88,155,228,155,295,138,218,1,218,75,218,228,295,218,359,1,228,295,208,228,359,8,295,228,295]),
  ([3855,61455,69905,131312,279620,559240],[218,75,218,1,88,295,218,218,228,298,1,155,8,295,228,61,1,88,208,228,295,138,228,155,295]),
  ([241,61440,143151,279620,559240,983040],[155,218,1,295,138,228,155,138,218,75,41,295,228,73,298,295,218,218,228,218,218,295,295,403,228,404]),
  ([241,3855,193058,279620,559240,983040],[218,1,1,1,295,138,228,155,138,218,75,295,218,218,228,218,41,295,228,359,298,359,295,295,405,228,355]),
  ([241,3855,139810,279620,587912,983040],[218,1,1,1,295,138,228,155,138,218,73,295,218,218,228,218,41,228,359,406,359,228,295,295,299,228,298]),
  ([241,3855,61440,131072,279620,559240],[218,1,155,407,295,138,228,155,75,341,295,218,218,228,355,41,295,228,406,358,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p7_check : checks 4 bank5 m4p7 = true := by decide +kernel

def m4p8 : List Tagged := [
  ([241,3855,61440,139810,559240,1000516],[218,1,155,1,1,228,155,295,138,75,218,403,218,228,295,218,359,405,228,299,41,295,359,295,41,228,295]),
  ([241,3855,61440,139810,279620,1017992],[218,1,155,1,1,295,138,228,155,75,218,404,295,218,218,228,359,355,41,295,228,298,41,228,359,228,295]),
  ([240,3855,139810,279620,587913,983040],[88,88,101,295,138,228,155,138,218,13,295,218,218,228,218,41,228,1,408,359,228,295,295,299,228,298]),
  ([240,3855,61441,131072,279620,559240],[88,155,409,295,138,228,155,218,75,341,295,218,218,228,355,1,295,228,408,358,359,295]),
  ([240,3855,61441,139810,559240,1000516],[88,155,88,101,228,155,295,138,218,75,218,13,218,228,295,218,1,1,228,299,1,295,359,295,41,228,295]),
  ([240,3855,61441,139810,279620,1017992],[88,155,88,101,295,138,228,155,218,75,218,13,295,218,218,228,1,1,1,295,228,298,41,228,359,228,295]),
  ([240,61440,143151,279621,559240,983040],[155,218,88,295,138,228,155,138,218,75,1,295,228,73,298,295,218,218,228,218,218,295,295,410,228,411]),
  ([240,3855,193058,279621,559240,983040],[88,88,155,295,138,228,155,138,218,75,295,218,218,228,218,1,295,228,359,298,359,295,295,412,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p8_check : checks 4 bank5 m4p8 = true := by decide +kernel

def m4p9 : List Tagged := [
  ([240,3855,139810,279621,587912,983040],[88,88,101,295,138,228,155,138,218,73,295,218,218,228,218,1,228,359,413,359,228,295,295,299,228,298]),
  ([240,3855,61440,131072,279621,559240],[88,155,414,295,138,228,155,75,341,295,218,218,228,355,1,295,228,413,358,359,295]),
  ([240,3855,61440,139810,559240,1000517],[88,155,88,101,228,155,295,138,75,218,410,218,228,295,218,359,412,228,299,1,295,359,295,1,228,295]),
  ([240,3855,61440,139810,279621,1017992],[88,155,88,101,295,138,228,155,75,218,411,295,218,218,228,359,355,1,295,228,298,1,228,359,228,295]),
  ([240,61440,143151,279620,559241,983040],[155,218,88,295,138,228,155,138,218,75,41,295,228,13,298,295,218,218,228,218,218,295,295,415,228,416]),
  ([240,3855,193058,279620,559241,983040],[88,88,155,295,138,228,155,138,218,75,295,218,218,228,218,41,295,228,1,298,359,295,295,417,228,355]),
  ([240,3855,61440,131072,279620,559241],[88,155,418,295,138,228,155,75,341,295,218,218,228,355,41,295,228,408,358,359,295]),
  ([240,3855,61440,139810,559241,1000516],[88,155,88,101,228,155,295,138,75,218,415,218,228,295,218,359,417,228,299,41,295,1,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p9_check : checks 4 bank5 m4p9 = true := by decide +kernel

def m4p10 : List Tagged := [
  ([240,3855,61440,139810,279620,1017993],[88,155,88,101,295,138,228,155,75,218,416,295,218,218,228,359,355,41,295,228,298,41,228,1,228,295]),
  ([240,61440,143151,279620,559240,983041],[155,218,88,295,138,228,155,138,218,75,41,295,228,73,298,295,218,218,228,218,218,295,295,410,228,416]),
  ([240,3855,193058,279620,559240,983041],[88,88,155,295,138,228,155,138,218,75,295,218,218,228,218,218,41,295,228,359,1,1,295,295,412,228,355]),
  ([240,3855,139810,279620,587912,983041],[88,88,101,295,138,228,155,138,218,73,295,218,218,228,218,218,41,228,359,1,1,228,295,295,299,228,298]),
  ([1,240,61440,143151,559240,1000516],[403,13,415,410,155,218,88,228,155,295,138,218,75,228,299,41,295,218,228,295,218,228,295]),
  ([1,240,61440,143151,279620,1017992],[404,13,411,416,155,218,88,295,138,228,155,218,75,41,295,228,298,295,218,218,228,228,295]),
  ([1,240,3855,193058,559240,1000516],[405,1,417,412,88,88,155,228,155,295,138,218,75,218,228,295,218,228,359,41,295,228,295]),
  ([1,240,3855,131072,279620,587912],[406,419,413,408,88,420,295,138,228,155,341,295,218,218,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p10_check : checks 4 bank5 m4p10 = true := by decide +kernel

def m4p11 : List Tagged := [
  ([240,3855,61440,131073,279620,559240],[88,155,407,295,138,228,155,75,218,1,295,218,218,228,355,41,295,228,419,358,359,295]),
  ([1,3855,61440,131312,279620,559240],[409,407,414,418,75,88,295,218,218,228,155,41,295,228,420,295,138,228,155,295]),
  ([240,3855,127249,139823,279620,1017992],[88,1,88,88,101,295,138,228,155,218,1,218,8,295,218,218,228,359,1,1,295,228,228,295,41,228,359,228,295]),
  ([240,3855,139823,279620,587912,987409],[88,88,101,295,138,228,155,1,88,218,8,295,218,218,228,218,218,295,41,228,359,419,1,228,295,295,208,228,228]),
  ([15,240,127249,143151,279620,1017992],[101,298,1,295,41,228,341,1,88,218,88,295,138,228,155,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,3855,127249,131312,279620,559240],[298,1,101,295,41,228,61,218,1,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,295]),
  ([15,3855,69905,131312,279620,587912],[420,1,101,295,41,228,61,218,1,88,295,218,218,228,1,88,208,228,228,295,138,228,155,228,295]),
  ([15,61455,73489,131312,279620,559240],[218,1,101,295,41,228,75,218,1,155,208,295,228,61,218,88,295,218,218,228,295,138,228,155,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p11_check : checks 4 bank5 m4p11 = true := by decide +kernel

def m4p12 : List Tagged := [
  ([241,3840,61440,139823,559240,1000516],[88,155,75,1,228,155,295,138,235,218,403,218,228,295,218,75,75,228,299,41,295,228,75,295,41,228,295]),
  ([241,3840,61440,139823,279620,1017992],[88,155,75,1,295,138,228,155,235,218,404,295,218,218,228,75,75,41,295,228,298,295,41,228,75,228,295]),
  ([15,241,61440,143138,559240,1000516],[75,1,75,218,403,228,75,295,41,155,218,1,228,155,295,138,218,235,228,299,41,295,218,228,295,218,228,295]),
  ([15,241,61440,143138,279620,1017992],[75,1,75,218,404,295,41,228,75,155,218,1,295,138,228,155,218,235,41,295,228,298,295,218,218,228,228,295]),
  ([15,241,3840,193058,559240,1000516],[75,1,405,75,75,228,75,295,41,88,1,1,228,155,295,138,218,235,218,228,295,218,228,359,41,295,228,295]),
  ([15,241,3840,131072,279620,587912],[75,1,406,341,295,41,228,75,88,421,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([15,3840,61440,131313,279620,559240],[407,75,75,1,295,41,228,75,235,88,295,218,218,228,155,41,295,228,421,295,138,228,155,295]),
  ([15,240,3841,193058,559240,1000516],[101,218,1,75,75,228,75,295,41,88,88,155,228,155,295,138,218,1,218,228,295,218,228,359,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p12_check : checks 4 bank5 m4p12 = true := by decide +kernel

def m4p13 : List Tagged := [
  ([15,240,3841,131072,279620,587912],[101,218,1,341,295,41,228,75,88,422,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([15,3841,61440,131312,279620,559240],[218,1,75,101,295,41,228,75,235,88,295,218,218,228,155,41,295,228,422,295,138,228,155,295]),
  ([15,240,61441,143138,559240,1000516],[101,75,75,218,13,228,75,295,41,155,218,88,228,155,295,138,218,1,228,299,1,295,218,228,295,218,228,295]),
  ([15,240,61441,143138,279620,1017992],[101,75,75,218,13,295,41,228,75,155,218,88,295,138,228,155,218,1,1,295,228,298,295,218,218,228,228,295]),
  ([15,240,3840,131072,279620,587913],[101,408,341,295,41,228,75,88,423,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([15,3840,61441,131312,279620,559240],[409,75,75,101,295,41,228,75,235,88,295,218,218,228,155,1,295,228,423,295,138,228,155,295]),
  ([240,3840,61440,139823,559240,1000517],[88,155,75,101,228,155,295,138,235,218,410,218,228,295,218,75,75,228,299,1,295,228,75,295,1,228,295]),
  ([240,3840,61440,139823,279621,1017992],[88,155,75,101,295,138,228,155,235,218,411,295,218,218,228,75,75,1,295,228,298,295,1,228,75,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p13_check : checks 4 bank5 m4p13 = true := by decide +kernel

def m4p14 : List Tagged := [
  ([15,240,61440,143138,559240,1000517],[101,75,218,410,228,75,295,1,155,218,88,228,155,295,138,218,235,228,299,1,295,218,228,295,218,228,295]),
  ([15,240,61440,143138,279621,1017992],[101,75,218,411,295,1,228,75,155,218,88,295,138,228,155,218,235,1,295,228,298,295,218,218,228,228,295]),
  ([15,240,3840,193058,559240,1000517],[101,412,75,75,228,75,295,1,88,88,155,228,155,295,138,218,235,218,228,295,218,228,359,1,295,228,295]),
  ([15,240,3840,131072,279621,587912],[101,413,341,295,1,228,75,88,424,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([15,3840,61440,131312,279621,559240],[414,75,101,295,1,228,75,235,88,295,218,218,228,155,1,295,228,424,295,138,228,155,295]),
  ([240,3840,61440,139823,559241,1000516],[88,155,75,101,228,155,295,138,235,218,415,218,228,295,218,75,75,228,299,41,295,228,75,295,41,228,295]),
  ([240,3840,61440,139823,279620,1017993],[88,155,75,101,295,138,228,155,235,218,416,295,218,218,228,75,75,41,295,228,298,295,41,228,75,228,295]),
  ([15,240,61440,143138,559241,1000516],[101,75,218,415,228,75,295,41,155,218,88,228,155,295,138,218,235,228,299,41,295,218,228,295,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p14_check : checks 4 bank5 m4p14 = true := by decide +kernel

def m4p15 : List Tagged := [
  ([15,240,61440,143138,279620,1017993],[101,75,218,416,295,41,228,75,155,218,88,295,138,228,155,218,235,41,295,228,298,295,218,218,228,228,295]),
  ([15,240,3840,193058,559241,1000516],[101,417,75,75,228,75,295,41,88,88,155,228,155,295,138,218,235,218,228,295,218,228,1,41,295,228,295]),
  ([15,3840,61440,131312,279620,559241],[418,75,101,295,41,228,75,235,88,295,218,218,228,155,41,295,228,423,295,138,228,155,295]),
  ([15,240,3840,131073,279620,587912],[101,419,75,1,295,41,228,75,88,421,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([1,15,3840,131312,279620,587912],[422,421,424,423,420,101,295,41,228,75,88,295,218,218,228,295,138,228,155,228,295]),
  ([4080,61680,139823,279620,559240,987409],[218,88,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,88,295,41,228,75,75,1,295,295,208,228,228]),
  ([4080,61680,69905,139823,559240,1000516],[218,88,218,9,218,8,218,228,295,218,1,88,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([4080,61680,69905,139823,279620,1017992],[218,88,218,9,218,8,295,218,218,228,1,88,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p15_check : checks 4 bank5 m4p15 = true := by decide +kernel

def m4p16 : List Tagged := [
  ([4080,61440,139823,279796,559240,987409],[235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,88,228,228]),
  ([4080,61440,69905,139823,559240,1000692],[235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,88,228,75,295,41,228,295]),
  ([4080,61440,69905,139823,279796,1017992],[235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,88,228,228,295,41,228,75,228,295]),
  ([4080,61440,139823,279620,559352,987409],[155,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([4080,61440,69905,139823,559352,1000516],[155,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([4080,61440,69905,139823,279620,1018104],[155,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([3840,61680,139823,279796,559240,987409],[235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,138,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([3840,61680,69905,139823,559240,1000692],[235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p16_check : checks 4 bank5 m4p16 = true := by decide +kernel

def m4p17 : List Tagged := [
  ([3840,61680,69905,139823,279796,1017992],[235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,138,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([3840,61440,70129,139823,279796,1017992],[235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,88,228,228,295,41,228,75,228,295]),
  ([3840,61440,70129,139823,559352,1000516],[235,218,9,218,8,218,228,295,218,1,155,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([3840,61440,139823,279796,559352,987409],[235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([240,143151,193071,279620,559240,987409],[218,88,88,155,295,138,228,155,1,88,218,75,295,218,218,228,218,218,8,295,228,61,298,1,295,295,208,228,228]),
  ([240,69905,143151,193071,559240,1000516],[1,88,218,88,88,155,228,155,295,138,218,1,298,1,228,295,208,218,75,218,228,295,218,228,61,8,295,228,295]),
  ([240,69905,143151,193071,279620,1017992],[1,88,218,88,88,155,295,138,228,155,218,1,298,1,208,228,228,218,75,295,218,218,228,8,295,228,298,228,295]),
  ([240,61440,131073,143151,279620,559240],[155,425,218,88,295,138,228,155,13,218,75,41,295,228,73,426,427,295,218,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p17_check : checks 4 bank5 m4p17 = true := by decide +kernel

def m4p18 : List Tagged := [
  ([3840,16624,139823,279620,559240,987409],[88,218,8,41,218,218,228,218,218,75,101,41,138,228,155,1,88,75,41,228,75,75,1,428,1,208,228,228]),
  ([3840,16624,69905,139823,838860,983040],[88,218,9,218,8,41,228,218,295,88,295,101,228,295,138,75,1,228,1,428,228,75,75,359,228,429]),
  ([3840,16624,69905,139823,559240,1000516],[88,218,9,218,8,218,228,41,218,1,88,75,101,228,155,41,138,75,1,228,1,208,228,75,75,41,228,429]),
  ([3840,16624,69905,139823,279620,1017992],[88,218,9,218,8,41,218,218,228,1,88,75,101,41,138,228,155,75,1,208,228,228,75,41,228,75,228,429]),
  ([240,20224,139823,279620,559240,987409],[88,75,101,41,138,228,155,1,88,218,8,41,218,218,228,218,218,75,41,228,75,75,1,430,1,208,228,228]),
  ([240,20224,69905,139823,838860,983040],[88,1,88,75,101,228,155,138,295,9,295,8,41,228,218,75,1,228,1,430,228,75,75,359,228,431]),
  ([240,20224,69905,139823,559240,1000516],[88,1,88,75,101,228,155,41,138,218,9,218,8,218,228,41,218,75,1,228,1,208,228,75,75,41,228,431]),
  ([240,20224,69905,139823,279620,1017992],[88,1,88,75,101,41,138,228,155,218,9,218,8,41,218,218,228,75,1,208,228,228,75,41,228,75,228,431])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p18_check : checks 4 bank5 m4p18 = true := by decide +kernel

def m4p19 : List Tagged := [
  ([240,3840,86289,139823,838860,983040],[88,295,88,75,101,228,155,138,295,9,218,8,41,228,218,295,1,228,228,295,298,228,75,75,359,228,296]),
  ([240,3840,86289,139823,279620,1017992],[88,1,88,75,101,41,138,228,155,218,9,218,8,41,218,218,228,75,1,1,298,228,228,75,41,228,75,228,296]),
  ([240,3840,156207,279620,559240,987409],[88,75,101,41,138,228,155,1,88,218,8,41,218,218,228,218,218,75,41,228,75,75,1,432,1,208,228,228]),
  ([240,3840,69905,156207,838860,983040],[88,1,88,295,101,228,155,138,218,9,295,8,41,228,218,295,1,228,1,432,228,295,295,359,228,433]),
  ([240,3840,69905,156207,559240,1000516],[88,1,88,75,101,228,155,41,138,218,9,218,8,218,228,41,218,75,1,228,1,208,228,75,75,41,228,433]),
  ([240,3840,69905,156207,279620,1017992],[88,1,88,75,101,41,138,228,155,218,9,218,8,41,218,218,228,75,1,208,228,228,75,41,228,75,228,433]),
  ([240,3840,139823,279620,575624,987409],[88,75,101,295,138,228,155,1,88,218,8,295,218,218,228,218,218,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([240,3840,16384,139823,838860,987409],[88,428,75,101,228,155,1,88,430,218,8,41,228,218,218,432,298,228,75,75,1,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p19_check : checks 4 bank5 m4p19 = true := by decide +kernel

def m4p20 : List Tagged := [
  ([240,3840,16384,69905,139823,1035468],[88,429,1,88,75,101,228,155,431,218,9,218,8,41,228,296,433,75,1,228,228,228,75]),
  ([240,3840,139823,279620,587912,1022361],[88,75,101,295,138,228,155,1,88,218,8,295,218,218,228,218,218,295,41,228,75,58,75,228,295,295,295,1,228]),
  ([240,3840,61440,139823,838860,1004885],[88,155,75,101,228,155,295,88,235,218,8,61,228,295,218,75,75,228,298,1,295,228,75,295,1,228,228]),
  ([240,3840,61440,139823,349525,1035468],[88,155,75,101,295,88,228,155,235,218,8,295,218,341,228,75,75,1,295,228,298,295,1,228,75,228,228]),
  ([3840,61440,131313,139823,279620,559240],[235,88,218,425,295,218,218,228,155,75,75,41,295,228,73,75,1,295,138,228,155,295,41,228,75,295]),
  ([240,3840,61440,139823,410693,559240],[88,155,75,101,295,138,228,155,235,218,426,295,218,218,228,75,75,1,295,228,73,295,1,228,75,295]),
  ([240,3840,61440,139823,279620,690313],[88,155,75,101,295,138,228,155,235,218,427,295,218,218,228,75,75,41,295,228,13,295,41,228,75,295]),
  ([240,3840,61440,139823,1004885,1035468],[88,155,75,101,295,88,228,155,235,218,8,295,218,61,228,75,75,1,295,228,298,295,1,228,75,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p20_check : checks 4 bank5 m4p20 = true := by decide +kernel

def m4p21 : List Tagged := [
  ([15,61440,73489,131312,279620,559240],[75,218,1,101,295,41,228,75,218,235,155,41,295,228,232,218,88,295,218,218,228,295,138,228,155,295]),
  ([15,3840,127249,131312,279620,559240],[8,75,75,101,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,295]),
  ([15,3840,69905,131312,279620,587912],[8,75,1,101,295,41,228,75,218,232,88,295,218,218,228,1,88,208,228,228,295,138,228,155,228,295]),
  ([15,4080,139810,279620,588024,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,4080,69905,131072,279620,588024],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,73713,193058,279796,559240,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355]),
  ([15,61440,73713,131072,279796,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,127249,143346,279796,559240,983040],[75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,434])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p21_check : checks 4 bank5 m4p21 = true := by decide +kernel

def m4p22 : List Tagged := [
  ([15,61440,69905,143346,559240,1000692],[75,75,1,218,8,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,295,88,218,228,295,218,228,295]),
  ([15,61440,69905,143346,279796,1017992],[75,75,1,218,8,295,41,228,75,1,434,218,235,41,295,228,298,218,1,295,88,228,228,295,218,218,228,228,295]),
  ([15,4080,127249,131072,279796,559240],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,4080,127249,139810,279796,1017992],[8,75,75,75,13,295,41,228,75,218,235,218,434,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,4080,69905,193058,559240,1000692],[8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,295,88,228,359,41,295,228,295]),
  ([15,4080,139810,279796,587912,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,88,228,228]),
  ([15,4080,69905,131072,279796,587912],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,295,88,228,228,358,359,228,295]),
  ([15,73713,193058,279620,559352,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p22_check : checks 4 bank5 m4p22 = true := by decide +kernel

def m4p23 : List Tagged := [
  ([15,61440,73713,131072,279620,559352],[75,218,1,341,295,41,228,75,218,155,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,127249,143346,279620,559352,983040],[75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,435]),
  ([15,61440,69905,143346,559352,1000516],[75,75,1,218,8,228,75,295,41,1,296,218,155,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([15,61440,69905,143346,279620,1018104],[75,75,1,218,8,295,41,228,75,1,435,218,155,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,4080,127249,131072,279620,559352],[8,75,75,341,295,41,228,75,218,155,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,4080,127249,139810,279620,1018104],[8,75,75,75,13,295,41,228,75,218,155,218,435,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,4080,69905,193058,559352,1000516],[8,75,1,75,75,228,75,295,41,218,216,218,155,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([15,127249,143346,279620,559240,983280],[75,75,218,8,295,41,228,75,101,218,1,1,295,228,228,1,88,295,218,218,228,218,218,295,295,296,228,435])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p23_check : checks 4 bank5 m4p23 = true := by decide +kernel

def m4p24 : List Tagged := [
  ([15,61440,73713,131312,279620,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,218,88,295,218,218,228,295,358,228,359,295]),
  ([15,240,127249,143346,279620,1017992],[101,75,75,218,8,295,41,228,75,1,88,295,434,228,435,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,4080,127249,131312,279620,559240],[8,75,75,341,295,41,228,75,218,235,218,88,295,218,218,228,1,88,1,295,228,228,295,358,228,359,295]),
  ([15,4080,69905,131312,279620,587912],[8,75,1,341,295,41,228,75,218,232,218,88,295,218,218,228,1,88,208,228,228,295,358,228,359,228,295]),
  ([15,73489,193266,279796,559240,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,138,359,228,295,295,216,228,355]),
  ([15,61680,73489,131072,279796,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,127473,143138,279796,559240,983040],[75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,138,295,218,218,228,218,218,228,295,295,296,228,436]),
  ([15,61680,69905,143138,559240,1000692],[75,75,1,218,8,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p24_check : checks 4 bank5 m4p24 = true := by decide +kernel

def m4p25 : List Tagged := [
  ([15,61680,69905,143138,279796,1017992],[75,75,1,218,8,295,41,228,75,1,436,218,235,41,295,228,138,218,1,295,208,228,228,295,218,218,228,228,295]),
  ([15,3840,127473,131072,279796,559240],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,3840,127473,139810,279796,1017992],[8,75,75,75,13,295,41,228,75,218,235,218,436,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,3840,69905,193266,559240,1000692],[8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([15,3840,139810,279796,588024,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,3840,69905,131072,279796,588024],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,295,208,228,228,358,359,228,295]),
  ([15,73489,193266,279620,559240,983280],[218,1,75,75,295,41,228,75,101,218,1,295,218,218,228,218,218,41,295,228,359,298,155,295,295,216,228,155]),
  ([15,61680,73489,131312,279620,559240],[75,218,1,341,295,41,228,75,218,235,359,155,41,295,228,232,218,348,295,218,218,228,295,358,228,155,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p25_check : checks 4 bank5 m4p25 = true := by decide +kernel

def m4p26 : List Tagged := [
  ([15,240,127473,143138,279620,1017992],[400,75,75,218,8,295,41,228,75,218,88,295,436,228,155,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,3840,127473,131312,279620,559240],[8,75,75,341,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,358,228,155,295]),
  ([15,3840,69905,131312,279620,588024],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,1,348,208,228,228,295,358,228,155,228,295]),
  ([15,3840,127249,140018,279620,1018104],[8,75,75,75,13,295,41,228,75,218,235,218,435,295,218,218,228,1,1,1,295,228,228,295,41,228,155,228,295]),
  ([15,3840,140018,279620,587912,987633],[8,75,73,295,41,228,75,75,1,218,88,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,127249,143138,279620,1018104],[402,75,75,218,8,295,41,228,75,1,155,218,435,295,138,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,61440,70129,143138,279796,1017992],[75,75,1,218,8,295,41,228,75,1,436,218,235,41,295,228,298,218,1,295,88,228,228,295,218,218,228,228,295]),
  ([15,3840,70129,131072,279796,587912],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,295,88,228,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p26_check : checks 4 bank5 m4p26 = true := by decide +kernel

def m4p27 : List Tagged := [
  ([15,61440,70129,143138,559352,1000516],[75,75,1,218,8,228,75,295,41,1,155,218,235,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([15,3840,70129,193058,559352,1000516],[8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([15,3840,70129,131312,279620,587912],[8,75,1,341,295,41,228,75,218,232,88,295,218,218,228,1,88,295,208,228,228,295,358,228,359,228,295]),
  ([15,3840,127249,140018,279796,1017992],[8,75,75,75,13,295,41,228,75,218,235,218,434,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,3840,140018,279796,587912,987409],[8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,73489,193058,279796,559352,983040],[218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,138]),
  ([15,61440,73489,131072,279796,559352],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,127249,143138,279796,559352,983040],[75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,138])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p27_check : checks 4 bank5 m4p27 = true := by decide +kernel

def m4p28 : List Tagged := [
  ([15,3840,127249,131072,279796,559352],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,61440,73489,131312,279796,559240],[75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,218,348,295,218,218,228,295,138,228,359,228,295]),
  ([15,240,127249,143138,279796,1017992],[401,75,75,218,8,295,41,228,75,1,436,218,434,228,138,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,3840,127249,131312,279796,559240],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,1,348,1,295,228,228,295,138,228,359,228,295]),
  ([15,3840,69905,131312,279796,587912],[8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,1,348,295,208,228,228,295,138,228,359,228,295]),
  ([15,61440,73489,131312,279620,559352],[75,218,1,341,295,41,228,75,218,235,155,41,295,228,232,218,348,295,218,218,228,295,358,228,155,228,295]),
  ([15,3840,127249,131312,279620,559352],[8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,1,155,1,295,228,228,295,358,228,155,228,295]),
  ([15,240,73489,196386,559240,1000516],[101,75,1,75,75,228,75,295,41,1,88,88,88,228,155,295,138,1,1,1,228,295,208,359,228,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p28_check : checks 4 bank5 m4p28 = true := by decide +kernel

def m4p29 : List Tagged := [
  ([15,65280,73489,131312,279620,559240],[75,75,1,101,295,41,228,75,1,235,88,41,295,298,228,1,88,295,208,1,228,295,138,228,155,295]),
  ([15,240,130833,143138,279620,1017992],[101,75,75,75,8,295,41,228,75,1,88,88,88,295,138,228,155,1,1,1,295,1,228,295,41,61,228,228,295]),
  ([15,3840,130833,131312,279620,559240],[8,75,75,101,295,41,228,75,88,295,208,61,228,1,88,1,295,1,228,295,138,228,155,295]),
  ([15,73489,130833,131312,279620,559240],[75,8,75,75,101,295,41,228,75,155,88,295,208,61,228,155,88,41,295,298,228,295,138,228,155,295]),
  ([15,73489,131312,193058,279620,559240],[218,1,101,75,75,295,41,228,75,218,88,218,1,295,218,218,228,88,155,295,138,228,155,41,295,228,61,295]),
  ([15,240,73489,193058,410692,559240],[101,218,1,75,75,295,41,228,75,218,88,88,155,295,138,228,155,218,1,295,218,218,228,41,295,228,61,295]),
  ([15,240,73489,193058,838860,1000516],[101,218,1,75,75,228,75,295,341,218,88,88,155,228,155,295,138,218,1,1,228,295,218,228,359,437,295,228,295]),
  ([15,240,73489,147456,279620,559240],[101,218,1,341,75,41,228,75,218,88,438,41,138,228,155,348,1,218,218,228,41,298,359,437])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p29_check : checks 4 bank5 m4p29 = true := by decide +kernel

def m4p30 : List Tagged := [
  ([240,16399,73489,131072,279620,559240],[101,218,88,439,41,138,228,155,218,1,341,75,41,228,75,348,1,218,218,228,358,359,440]),
  ([240,16399,73489,139810,838860,983040],[101,218,88,88,101,228,155,138,295,1,295,9,228,295,298,218,1,1,228,218,218,41,440,359,228,216]),
  ([15,16624,73489,131072,279620,559240],[101,218,1,341,75,41,228,75,218,88,438,41,138,228,155,348,1,218,218,228,358,359,441]),
  ([15,16624,73489,139810,838860,983040],[101,218,1,75,9,228,75,341,295,88,295,101,228,295,138,218,1,1,228,218,218,41,441,359,228,216]),
  ([15,240,89873,131072,279620,559240],[101,218,1,341,75,41,228,75,218,88,442,41,138,228,155,348,1,218,218,228,358,359,443]),
  ([15,240,89873,139810,838860,983040],[101,295,1,75,9,228,75,341,295,88,88,101,228,155,138,295,1,1,228,295,218,41,443,359,228,216]),
  ([15,240,73489,156194,838860,983040],[101,218,1,295,9,228,75,341,218,88,295,101,228,155,138,295,1,1,228,218,218,228,295,295,359,228,216]),
  ([15,240,73489,131072,279620,575624],[101,218,1,341,295,41,228,75,218,88,444,295,138,228,155,348,295,218,218,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p30_check : checks 4 bank5 m4p30 = true := by decide +kernel

def m4p31 : List Tagged := [
  ([15,16384,73489,131312,279620,559240],[439,218,1,101,75,41,228,75,442,438,444,218,88,1,218,218,228,41,138,228,155,445]),
  ([15,240,16384,73489,131072,838860],[101,440,218,1,341,228,75,441,218,88,445,228,155,443,437,348,1,228,359]),
  ([15,73489,131312,279620,559240,587912],[218,1,101,295,41,8,75,8,75,218,88,295,218,218,235,218,235,295,138,88,155,88,155,295,41,295]),
  ([61440,73489,131087,131312,279620,559240],[218,235,75,155,41,295,228,232,218,1,218,88,295,218,218,228,75,101,295,41,228,75,295,138,228,155,295]),
  ([240,73489,131087,192512,279620,559240],[218,88,101,155,295,138,228,155,218,1,218,235,295,218,218,228,75,75,295,41,228,75,41,295,228,232,295]),
  ([240,61440,131087,204561,279620,559240],[155,101,218,88,295,138,228,155,75,218,235,41,295,228,232,218,1,295,41,228,75,295,218,218,228,295]),
  ([240,61440,73489,131087,410692,559240],[155,218,88,101,295,138,228,155,218,235,75,41,295,228,232,218,1,295,218,218,228,295,41,228,75,295]),
  ([240,61440,73489,131087,279620,690312],[155,218,88,101,295,138,228,155,218,235,75,41,295,228,232,218,1,295,218,218,228,295,41,228,75,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p31_check : checks 4 bank5 m4p31 = true := by decide +kernel

def m4p32 : List Tagged := [
  ([61440,73489,131312,131327,279620,559240],[218,235,446,75,41,295,228,232,218,447,218,1,295,218,218,228,295,448,228,449,295,41,228,75,295]),
  ([15,73489,131312,192752,279620,559240],[218,1,446,75,295,41,228,75,218,352,218,235,295,218,218,228,295,450,228,155,41,295,228,232,295]),
  ([15,61440,131312,204785,279620,559240],[75,447,218,1,295,41,228,75,352,218,235,41,295,228,232,295,451,228,452,295,218,218,228,295]),
  ([15,61440,73489,131312,410868,559240],[75,218,1,448,295,41,228,75,218,235,450,41,295,228,232,218,451,295,218,218,228,228,453,228,295]),
  ([15,61440,73489,131312,279620,690424],[75,218,1,449,295,41,228,75,218,235,155,41,295,228,232,218,452,295,218,218,228,295,453,228,295]),
  ([15,61440,73489,131312,279620,838860],[75,218,1,101,295,58,228,75,218,235,155,445,295,228,298,218,88,295,218,1,228,295,138,228,155]),
  ([15,73489,131312,192512,279620,559240],[218,1,101,75,295,41,228,75,218,88,218,235,295,218,218,228,88,155,295,138,228,155,41,295,228,232,295]),
  ([15,61440,131312,204561,279620,559240],[75,101,218,1,295,41,228,75,155,218,235,41,295,228,232,218,88,295,138,228,155,295,218,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p32_check : checks 4 bank5 m4p32 = true := by decide +kernel

def m4p33 : List Tagged := [
  ([15,61440,73489,131312,410692,559240],[75,218,1,101,295,41,228,75,218,235,155,41,295,228,232,218,88,295,218,218,228,295,138,228,155,295]),
  ([15,61440,73489,131312,279620,690312],[75,218,1,101,295,41,228,75,218,235,155,41,295,228,232,218,88,295,218,218,228,295,138,228,155,295]),
  ([15,240,73489,192512,410692,559240],[101,218,1,75,295,41,228,75,218,88,155,295,138,228,155,218,235,295,218,218,228,41,295,228,232,295]),
  ([15,240,61440,204561,410692,559240],[101,75,218,1,295,41,228,75,155,218,88,295,138,228,155,218,235,41,295,228,232,295,218,218,228,295]),
  ([15,240,61440,204561,279620,690312],[101,75,218,1,295,41,228,75,155,218,88,295,138,228,155,218,235,41,295,228,232,295,218,218,228,295]),
  ([15,240,61440,73489,410692,690312],[101,75,218,1,295,41,228,75,155,218,88,295,138,228,155,218,235,41,295,228,232,295,218,218,228,228,295]),
  ([15,73489,127249,131312,279620,559240],[218,8,75,75,101,295,41,228,75,218,235,218,88,295,218,218,228,155,88,41,295,228,228,295,138,228,155,295]),
  ([15,3840,73489,131312,279620,587912],[8,75,1,101,295,41,228,75,88,295,208,298,228,1,88,295,208,1,228,295,138,228,155,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p33_check : checks 4 bank5 m4p33 = true := by decide +kernel

def m4p34 : List Tagged := [
  ([15,240,143138,279620,653721,1017992],[101,218,8,295,41,298,75,228,75,218,88,295,138,1,88,228,155,295,218,218,1,218,228,1,295,228,295,1,228]),
  ([15,127249,131312,143138,279620,559240],[75,75,101,218,8,295,41,228,75,1,88,218,1,1,295,228,228,218,88,295,138,228,155,295,218,218,228,295]),
  ([15,240,127249,143138,410692,559240],[101,75,75,218,8,295,41,228,75,1,88,218,88,295,138,228,155,218,1,1,295,228,228,295,218,218,228,295]),
  ([15,240,127249,143138,279620,690312],[101,75,75,218,8,295,41,228,75,1,88,218,88,295,138,228,155,218,1,1,295,228,228,295,218,218,228,295]),
  ([15,240,127249,143138,838860,1000516],[101,75,75,218,8,228,75,295,341,1,88,218,88,228,155,295,138,218,1,228,228,1,295,359,228,295,218,228,295]),
  ([15,240,127249,143138,279620,1035468],[101,75,75,218,8,295,58,228,75,1,88,218,88,295,138,228,155,218,1,1,295,228,228,295,218,61,228]),
  ([240,16399,69905,143138,838860,983040],[101,1,88,218,88,228,155,138,295,1,295,8,228,295,298,218,1,228,1,348,41,228,218,218,228,454]),
  ([240,16399,69905,143138,559240,1000516],[101,1,88,218,88,228,155,41,138,75,1,218,8,228,75,75,41,218,1,228,1,208,218,228,41,218,228,454])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p34_check : checks 4 bank5 m4p34 = true := by decide +kernel

def m4p35 : List Tagged := [
  ([240,16399,69905,143138,279620,1017992],[101,1,88,218,88,41,138,228,155,75,1,218,8,75,41,228,75,218,1,208,228,228,41,218,218,228,228,454]),
  ([15,16624,69905,143138,838860,983040],[101,75,1,218,8,228,75,341,295,88,295,88,228,295,138,218,1,228,1,348,41,228,218,218,228,455]),
  ([15,16624,69905,143138,559240,1000516],[101,75,1,218,8,228,75,75,41,1,88,218,88,228,155,41,138,218,1,228,1,208,218,228,41,218,228,455]),
  ([15,16624,69905,143138,279620,1017992],[101,75,1,218,8,75,41,228,75,1,88,218,88,41,138,228,155,218,1,208,228,228,41,218,218,228,228,455]),
  ([15,240,86289,143138,838860,983040],[101,295,1,218,8,228,75,341,295,88,218,88,228,155,138,295,1,228,228,295,298,41,228,218,218,228,296]),
  ([15,240,86289,143138,279620,1017992],[101,75,1,218,8,75,41,228,75,1,88,218,88,41,138,228,155,218,1,1,298,228,228,41,218,218,228,228,296]),
  ([15,240,69905,159522,838860,983040],[101,75,1,295,8,228,75,341,1,88,295,88,228,155,138,295,1,228,1,348,41,228,295,218,228,456]),
  ([15,240,69905,159522,559240,1000516],[101,75,1,218,8,228,75,75,41,1,88,218,88,228,155,41,138,218,1,228,1,208,218,228,41,218,228,456])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p35_check : checks 4 bank5 m4p35 = true := by decide +kernel

def m4p36 : List Tagged := [
  ([15,240,69905,159522,279620,1017992],[101,75,1,218,8,75,41,228,75,1,88,218,88,41,138,228,155,218,1,208,228,228,41,218,218,228,228,456]),
  ([15,240,16384,69905,143138,1035468],[101,454,75,1,218,8,228,75,455,1,88,218,88,228,155,296,456,218,1,228,228,41,228]),
  ([15,240,61440,143138,349525,1035468],[101,75,218,8,295,1,228,75,155,218,88,295,88,228,155,218,235,1,295,228,298,295,218,61,228,228,228]),
  ([15,240,61440,143138,1004885,1035468],[101,75,218,8,295,1,228,75,155,218,88,295,88,228,155,218,235,1,295,228,298,295,218,61,228,228,228]),
  ([15,3840,131312,279620,559240,653721],[8,101,295,41,228,75,298,75,88,295,218,218,228,218,235,295,138,228,155,1,88,295,1,295]),
  ([3840,127249,131087,131312,279620,559240],[218,235,8,88,295,218,218,228,75,75,1,88,1,295,228,228,75,101,295,41,228,75,295,138,228,155,295]),
  ([240,127249,131087,134912,279620,559240],[1,88,101,88,295,138,228,155,75,75,218,235,1,295,228,228,218,8,295,41,228,75,295,218,218,228,295]),
  ([240,3840,131087,258321,279620,559240],[88,101,1,88,295,138,228,155,8,218,235,295,218,218,228,75,75,295,41,228,75,1,295,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p36_check : checks 4 bank5 m4p36 = true := by decide +kernel

def m4p37 : List Tagged := [
  ([240,3840,127249,131087,410692,559240],[88,1,88,101,295,138,228,155,218,235,8,295,218,218,228,75,75,1,295,228,228,295,41,228,75,295]),
  ([240,3840,127249,131087,279620,690312],[88,1,88,101,295,138,228,155,218,235,8,295,218,218,228,75,75,1,295,228,228,295,41,228,75,295]),
  ([3840,127249,131312,131327,279620,559240],[218,235,457,8,295,218,218,228,1,458,75,75,1,295,228,228,295,459,228,460,295,41,228,75,295]),
  ([15,127249,131312,135152,279620,559240],[75,75,457,8,295,41,228,75,1,88,218,235,1,295,228,228,295,461,228,462,295,218,218,228,295]),
  ([15,3840,131312,258545,279620,559240],[8,458,75,75,295,41,228,75,88,218,235,295,218,218,228,295,463,228,155,1,295,228,228,295]),
  ([15,3840,127249,131312,410868,559240],[8,75,75,459,295,41,228,75,218,235,461,295,218,218,228,1,463,1,295,228,228,228,464,228,295]),
  ([15,3840,127249,131312,279620,690424],[8,75,75,460,295,41,228,75,218,235,462,295,218,218,228,1,155,1,295,228,228,295,464,228,295]),
  ([15,3840,127249,131312,279620,838860],[8,75,75,101,295,58,228,75,218,235,88,295,218,61,228,1,88,1,295,228,228,295,138,228,155])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p37_check : checks 4 bank5 m4p37 = true := by decide +kernel

def m4p38 : List Tagged := [
  ([15,127249,131312,134912,279620,559240],[75,75,101,8,295,41,228,75,1,88,218,235,1,295,228,228,218,88,295,138,228,155,295,218,218,228,295]),
  ([15,3840,131312,258321,279620,559240],[8,101,75,75,295,41,228,75,88,218,235,295,218,218,228,1,88,295,138,228,155,1,295,228,228,295]),
  ([15,3840,127249,131312,410692,559240],[8,75,75,101,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,295]),
  ([15,3840,127249,131312,279620,690312],[8,75,75,101,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,295]),
  ([15,240,127249,134912,410692,559240],[101,75,75,8,295,41,228,75,1,88,88,295,138,228,155,218,235,1,295,228,228,295,218,218,228,295]),
  ([15,240,127249,134912,279620,690312],[101,75,75,8,295,41,228,75,1,88,88,295,138,228,155,218,235,1,295,228,228,295,218,218,228,295]),
  ([15,240,3840,258321,410692,559240],[101,8,75,75,295,41,228,75,88,1,88,295,138,228,155,218,235,295,218,218,228,1,295,228,228,295]),
  ([15,240,3840,127249,410692,690312],[101,8,75,75,295,41,228,75,88,1,88,295,138,228,155,218,235,295,218,218,228,1,295,228,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p38_check : checks 4 bank5 m4p38 = true := by decide +kernel

def m4p39 : List Tagged := [
  ([240,3840,127249,131087,279620,1017992],[88,1,88,101,295,138,228,155,218,235,8,295,218,218,228,75,75,1,295,228,228,295,41,228,75,228,295]),
  ([15,3840,127249,131312,279620,1017992],[8,75,75,101,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,228,295]),
  ([15,240,127249,134912,279620,1017992],[101,75,75,8,295,41,228,75,1,88,88,295,138,228,155,218,235,1,295,228,228,295,218,218,228,228,295]),
  ([15,3840,127249,131312,279620,587912],[8,75,75,101,295,41,228,75,218,235,88,295,218,218,228,1,88,1,295,228,228,295,138,228,155,228,295]),
  ([15,240,3840,69905,147456,838860],[101,8,75,1,341,228,75,88,1,88,465,228,155,218,437,348,41,228,348,228,228,295]),
  ([15,240,3840,193058,1004885,1035468],[101,8,75,75,295,1,228,75,88,88,155,295,88,228,155,218,235,295,218,61,228,1,295,228,359,228,228]),
  ([240,3840,69905,147471,559240,1000516],[88,1,88,101,228,155,41,138,218,216,8,218,228,41,218,75,1,228,1,208,228,75,75,41,228,466]),
  ([15,3840,69905,147696,559240,1000516],[8,75,1,101,228,75,75,41,218,216,88,218,228,41,218,1,88,228,1,208,228,155,41,359,228,467])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p39_check : checks 4 bank5 m4p39 = true := by decide +kernel

def m4p40 : List Tagged := [
  ([15,240,69905,151296,559240,1000516],[101,75,1,8,228,75,75,41,1,88,88,228,155,41,138,218,216,228,1,208,218,228,41,218,228,468]),
  ([15,240,3840,69905,147456,1035468],[101,8,75,1,466,228,75,88,1,88,467,228,155,218,216,468,41,228,296,228,228]),
  ([15,3840,69905,147696,279620,559240],[8,75,1,101,75,41,228,75,218,438,88,41,218,218,228,1,88,208,228,41,138,228,155,465]),
  ([240,3840,16399,139810,838860,987409],[88,101,88,101,228,155,1,88,8,218,348,41,228,218,218,295,432,228,295,295,1,41,1,1,228,228]),
  ([3840,16399,69905,131312,279620,559240],[8,218,439,88,41,218,218,228,75,1,101,75,41,228,75,1,88,208,228,41,138,228,155,469]),
  ([240,3840,16399,69905,131072,838860],[88,101,1,88,469,228,155,8,218,440,348,41,228,295,1,341,228,295,348,228,359]),
  ([240,3840,16399,69905,139810,1035468],[88,101,1,88,88,101,228,155,8,218,216,218,454,41,228,295,1,295,433,228,295,1,228,228,228,41]),
  ([15,3840,16624,139810,838860,987409],[8,101,75,428,228,75,75,1,88,218,348,41,228,218,218,295,101,228,295,295,88,41,1,1,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p40_check : checks 4 bank5 m4p40 = true := by decide +kernel

def m4p41 : List Tagged := [
  ([15,3840,16624,69905,131072,838860],[8,101,75,1,341,228,75,88,218,441,348,41,228,295,88,465,228,295,348,228,359]),
  ([15,3840,16624,69905,139810,1035468],[8,101,75,1,75,429,228,75,88,218,216,218,455,41,228,295,88,295,101,228,295,1,228,228,228,41]),
  ([15,240,20224,139810,838860,987409],[101,8,75,430,228,75,75,1,88,88,101,228,155,1,88,295,348,41,228,295,218,41,1,1,228,228]),
  ([15,20224,69905,131312,279620,559240],[8,75,1,101,75,41,228,75,218,442,88,41,218,218,228,1,88,208,228,41,138,228,155,470]),
  ([15,240,20224,69905,131072,838860],[101,8,75,1,341,228,75,88,1,88,470,228,155,295,443,348,41,228,348,228,359]),
  ([15,240,20224,69905,139810,1035468],[101,8,75,1,75,431,228,75,88,1,88,88,101,228,155,295,216,295,456,41,228,1,228,228,228,41]),
  ([15,3840,86289,131312,279620,559240],[8,75,1,101,75,41,228,75,218,442,88,41,218,218,228,1,88,1,298,228,41,138,228,155,471]),
  ([15,240,3840,86289,131072,838860],[101,8,295,1,341,228,75,88,295,88,471,228,155,295,443,348,41,228,348,228,228,359])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p41_check : checks 4 bank5 m4p41 = true := by decide +kernel

def m4p42 : List Tagged := [
  ([15,240,3840,156194,838860,987409],[101,8,295,432,228,75,75,1,88,295,101,228,155,1,88,295,348,41,228,218,218,228,295,295,1,228,228]),
  ([15,240,3840,69905,156194,1035468],[101,8,75,1,295,433,228,75,88,1,88,295,101,228,155,218,216,295,456,41,228,1,228,228,228,295]),
  ([15,3840,69905,131312,279620,575624],[8,75,1,101,295,41,228,75,218,444,88,295,218,218,228,1,88,208,228,295,138,228,155,228,295]),
  ([15,3840,16384,69905,131312,838860],[8,469,75,1,101,228,75,470,218,445,88,41,228,471,465,1,88,228,228,155]),
  ([15,3840,131312,279620,349525,587912],[8,101,75,58,75,1,228,75,88,235,218,1,218,218,228,88,138,1,88,228,155,228,298,228,228]),
  ([15,3840,131312,279620,587912,653721],[8,101,295,41,228,75,58,75,88,295,218,218,228,218,235,295,138,228,155,1,88,228,295,1,295]),
  ([240,3840,131087,279620,587912,987409],[88,101,295,138,228,155,1,88,8,295,218,218,228,218,218,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([15,3840,131312,279620,587912,987409],[8,101,295,41,228,75,75,1,88,295,218,218,228,218,218,295,138,228,155,1,88,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p42_check : checks 4 bank5 m4p42 = true := by decide +kernel

def m4p43 : List Tagged := [
  ([3840,69905,131087,131312,279620,587912],[218,232,8,88,295,218,218,228,75,1,1,88,208,228,228,75,101,295,41,228,75,295,138,228,155,228,295]),
  ([240,69905,131087,134912,279620,587912],[1,88,101,88,295,138,228,155,75,1,218,232,208,228,228,218,8,295,41,228,75,295,218,218,228,228,295]),
  ([240,3840,131087,200977,279620,587912],[88,101,1,88,295,138,228,155,8,218,232,295,218,218,228,75,1,295,41,228,75,208,228,228,228,295]),
  ([240,3840,69905,131087,410692,587912],[88,1,88,101,295,138,228,155,218,232,8,295,218,218,228,75,1,208,228,228,295,41,228,75,228,295]),
  ([240,3840,69905,131087,279620,718984],[88,1,88,101,295,138,228,155,218,232,8,295,218,218,228,75,1,208,228,228,295,41,228,75,228,295]),
  ([3840,69905,131312,131327,279620,587912],[218,232,472,8,295,218,218,228,1,473,75,1,208,228,228,295,474,228,475,295,41,228,75,228,295]),
  ([15,69905,131312,135152,279620,587912],[75,1,472,8,295,41,228,75,1,88,218,232,208,228,228,295,476,228,477,295,218,218,228,228,295]),
  ([15,3840,131312,201201,279620,587912],[8,473,75,1,295,41,228,75,88,218,232,295,218,218,228,295,478,228,352,295,208,228,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p43_check : checks 4 bank5 m4p43 = true := by decide +kernel

def m4p44 : List Tagged := [
  ([15,3840,69905,131312,410868,587912],[8,75,1,474,295,41,228,75,218,232,476,295,218,218,228,1,478,295,208,228,228,228,479,228,295]),
  ([15,3840,69905,131312,279620,719096],[8,75,1,475,295,41,228,75,218,232,477,295,218,218,228,1,352,208,228,228,295,479,228,295]),
  ([15,69905,131312,134912,279620,587912],[75,1,101,8,295,41,228,75,1,88,218,232,208,228,228,218,88,295,138,228,155,295,218,218,228,228,295]),
  ([15,3840,131312,200977,279620,587912],[8,101,75,1,295,41,228,75,88,218,232,295,218,218,228,1,88,295,138,228,155,208,228,228,228,295]),
  ([15,3840,69905,131312,410692,587912],[8,75,1,101,295,41,228,75,218,232,88,295,218,218,228,1,88,208,228,228,295,138,228,155,228,295]),
  ([15,3840,69905,131312,279620,718984],[8,75,1,101,295,41,228,75,218,232,88,295,218,218,228,1,88,208,228,228,295,138,228,155,228,295]),
  ([15,240,69905,134912,410692,587912],[101,75,1,8,295,41,228,75,1,88,88,295,138,228,155,218,232,208,228,228,295,218,218,228,228,295]),
  ([15,240,69905,134912,279620,718984],[101,75,1,8,295,41,228,75,1,88,88,295,138,228,155,218,232,208,228,228,295,218,218,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p44_check : checks 4 bank5 m4p44 = true := by decide +kernel

def m4p45 : List Tagged := [
  ([15,240,3840,200977,410692,587912],[101,8,75,1,295,41,228,75,88,1,88,295,138,228,155,218,232,295,218,218,228,295,208,228,228,228,295]),
  ([15,240,3840,69905,410692,718984],[101,8,75,1,295,41,228,75,88,1,88,295,138,228,155,218,232,295,218,218,228,208,228,228,228,295]),
  ([15,3840,131312,279620,587912,629145],[8,101,295,41,228,75,58,75,88,295,218,218,228,218,235,295,138,228,155,1,88,228,295,295,1,228]),
  ([61440,69905,131327,135152,279620,559240],[1,457,75,235,41,295,228,472,75,1,218,447,208,228,218,88,295,41,228,75,295,218,218,228,295]),
  ([3840,69905,131327,192752,279620,559240],[218,446,8,235,295,218,218,228,75,1,1,458,208,228,75,75,295,41,228,75,41,295,228,475,295]),
  ([3840,61440,131327,201201,279620,559240],[235,88,218,447,295,218,218,228,75,1,458,41,295,228,473,75,1,295,41,228,75,295,208,228,228,295]),
  ([3840,61440,69905,131327,410868,559240],[235,218,448,8,295,218,218,228,1,459,75,41,295,228,474,75,1,295,208,228,295,41,228,75,228,295]),
  ([3840,61440,69905,131327,279620,690424],[235,218,449,8,295,218,218,228,1,460,75,41,295,228,475,75,1,208,228,228,295,41,228,75,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p45_check : checks 4 bank5 m4p45 = true := by decide +kernel

def m4p46 : List Tagged := [
  ([15,69905,135152,192752,279620,559240],[75,1,8,75,295,41,228,75,218,352,1,88,208,228,218,88,295,218,218,228,41,295,228,477,295]),
  ([15,61440,69905,135152,410868,559240],[75,75,1,8,295,41,228,75,1,461,235,41,295,228,476,218,451,295,88,228,295,218,218,228,228,295]),
  ([15,61440,69905,135152,279620,690424],[75,75,1,8,295,41,228,75,1,462,155,41,295,228,477,218,452,208,228,228,295,218,218,228,228,295]),
  ([15,3840,69905,192752,410868,559240],[8,75,1,75,295,41,228,75,218,450,235,295,218,218,228,1,463,295,208,228,41,295,228,479,228,295]),
  ([15,3840,61440,201201,410868,559240],[8,75,75,1,295,41,228,75,235,218,451,295,218,218,228,1,463,41,295,228,478,295,88,228,228,228,295]),
  ([15,3840,61440,201201,279620,690424],[8,75,75,1,295,41,228,75,235,218,452,295,218,218,228,1,155,41,295,228,352,295,208,228,228,228,295]),
  ([15,3840,61440,131312,349525,838860],[8,75,101,295,1,228,75,235,88,295,218,61,228,155,1,295,228,298,295,88,228,155,228,228]),
  ([15,3840,61440,69905,410868,690424],[8,75,75,1,295,41,228,75,235,218,453,295,218,218,228,1,464,41,295,228,479,295,208,228,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m4p46_check : checks 4 bank5 m4p46 = true := by decide +kernel

def bank4 : Array (List Wire) := (m4p0.map Prod.fst ++ m4p1.map Prod.fst ++ m4p2.map Prod.fst ++ m4p3.map Prod.fst ++ m4p4.map Prod.fst ++ m4p5.map Prod.fst ++ m4p6.map Prod.fst ++ m4p7.map Prod.fst ++ m4p8.map Prod.fst ++ m4p9.map Prod.fst ++ m4p10.map Prod.fst ++ m4p11.map Prod.fst ++ m4p12.map Prod.fst ++ m4p13.map Prod.fst ++ m4p14.map Prod.fst ++ m4p15.map Prod.fst ++ m4p16.map Prod.fst ++ m4p17.map Prod.fst ++ m4p18.map Prod.fst ++ m4p19.map Prod.fst ++ m4p20.map Prod.fst ++ m4p21.map Prod.fst ++ m4p22.map Prod.fst ++ m4p23.map Prod.fst ++ m4p24.map Prod.fst ++ m4p25.map Prod.fst ++ m4p26.map Prod.fst ++ m4p27.map Prod.fst ++ m4p28.map Prod.fst ++ m4p29.map Prod.fst ++ m4p30.map Prod.fst ++ m4p31.map Prod.fst ++ m4p32.map Prod.fst ++ m4p33.map Prod.fst ++ m4p34.map Prod.fst ++ m4p35.map Prod.fst ++ m4p36.map Prod.fst ++ m4p37.map Prod.fst ++ m4p38.map Prod.fst ++ m4p39.map Prod.fst ++ m4p40.map Prod.fst ++ m4p41.map Prod.fst ++ m4p42.map Prod.fst ++ m4p43.map Prod.fst ++ m4p44.map Prod.fst ++ m4p45.map Prod.fst ++ m4p46.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank4_ok : Excludes 5 bank4.toList := by

  unfold bank4

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m4p0_check bank5_ok) (page_excludes m4p1_check bank5_ok)) (page_excludes m4p2_check bank5_ok)) (page_excludes m4p3_check bank5_ok)) (page_excludes m4p4_check bank5_ok)) (page_excludes m4p5_check bank5_ok)) (page_excludes m4p6_check bank5_ok)) (page_excludes m4p7_check bank5_ok)) (page_excludes m4p8_check bank5_ok)) (page_excludes m4p9_check bank5_ok)) (page_excludes m4p10_check bank5_ok)) (page_excludes m4p11_check bank5_ok)) (page_excludes m4p12_check bank5_ok)) (page_excludes m4p13_check bank5_ok)) (page_excludes m4p14_check bank5_ok)) (page_excludes m4p15_check bank5_ok)) (page_excludes m4p16_check bank5_ok)) (page_excludes m4p17_check bank5_ok)) (page_excludes m4p18_check bank5_ok)) (page_excludes m4p19_check bank5_ok)) (page_excludes m4p20_check bank5_ok)) (page_excludes m4p21_check bank5_ok)) (page_excludes m4p22_check bank5_ok)) (page_excludes m4p23_check bank5_ok)) (page_excludes m4p24_check bank5_ok)) (page_excludes m4p25_check bank5_ok)) (page_excludes m4p26_check bank5_ok)) (page_excludes m4p27_check bank5_ok)) (page_excludes m4p28_check bank5_ok)) (page_excludes m4p29_check bank5_ok)) (page_excludes m4p30_check bank5_ok)) (page_excludes m4p31_check bank5_ok)) (page_excludes m4p32_check bank5_ok)) (page_excludes m4p33_check bank5_ok)) (page_excludes m4p34_check bank5_ok)) (page_excludes m4p35_check bank5_ok)) (page_excludes m4p36_check bank5_ok)) (page_excludes m4p37_check bank5_ok)) (page_excludes m4p38_check bank5_ok)) (page_excludes m4p39_check bank5_ok)) (page_excludes m4p40_check bank5_ok)) (page_excludes m4p41_check bank5_ok)) (page_excludes m4p42_check bank5_ok)) (page_excludes m4p43_check bank5_ok)) (page_excludes m4p44_check bank5_ok)) (page_excludes m4p45_check bank5_ok)) (page_excludes m4p46_check bank5_ok))

def m3p0 : List Tagged := [
  ([255,61440,73713,139810,279620,559240,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,400,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,401,359,295,295,216,228,236]),
  ([255,4080,127249,139810,279620,559240,983040],[218,88,75,75,75,13,295,41,228,75,341,218,235,218,101,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,402,359,295,295,296,228,403]),
  ([255,4080,69905,193058,279620,559240,983040],[218,88,75,1,75,75,295,41,228,75,341,218,400,218,101,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,404,228,355]),
  ([255,4080,69905,139810,279620,587912,983040],[218,88,75,1,75,73,295,41,228,75,341,218,232,218,101,295,218,218,228,218,1,208,228,228,1,405,41,228,359,406,359,228,295,295,299,228,298]),
  ([255,4080,61440,139810,279620,559240,987409],[218,88,75,75,109,295,41,228,75,75,1,235,218,101,295,218,218,228,218,218,359,352,41,295,228,405,1,298,41,359,1,1,295,295,208,228,228]),
  ([255,4080,61440,69905,131072,279620,559240],[218,88,75,75,1,341,295,41,228,75,235,218,401,348,295,218,218,228,1,402,355,41,295,228,406,348,208,228,358,359,295]),
  ([255,4080,61440,69905,139810,559240,1000516],[218,88,75,75,1,75,109,228,75,295,41,235,218,216,218,101,218,228,295,218,1,296,359,404,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([255,4080,61440,69905,139810,279620,1017992],[218,88,75,75,1,75,109,295,41,228,75,235,218,236,218,101,295,218,218,228,1,403,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p0_check : checks 5 bank4 m3p0 = true := by decide +kernel

def m3p1 : List Tagged := [
  ([255,61680,73489,139810,279620,559240,983040],[75,75,218,1,75,9,295,41,228,75,341,218,235,359,101,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,407,359,295,295,216,228,236]),
  ([255,61680,69905,143138,279620,559240,983040],[75,75,75,1,218,8,295,41,228,75,341,1,408,218,101,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,409,228,410]),
  ([255,3840,127473,139810,279620,559240,983040],[88,75,75,75,13,295,41,228,75,341,218,235,218,408,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,411,359,295,295,296,228,412]),
  ([255,3840,69905,139810,279620,588024,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,208,228,228,1,413,41,228,359,414,359,228,295,295,299,228,298]),
  ([255,3840,61680,139810,279620,559240,987409],[8,75,75,75,113,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,101,41,295,228,413,1,298,41,359,1,1,295,295,208,228,228]),
  ([255,3840,61680,69905,131072,279620,559240],[8,75,75,75,1,341,295,41,228,75,235,218,407,348,295,218,218,228,1,411,355,41,295,228,414,348,208,228,358,359,295]),
  ([255,3840,61680,69905,139810,559240,1000516],[8,75,75,75,1,75,113,228,75,295,41,235,218,216,218,409,218,228,295,218,1,296,359,101,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([255,3840,61680,69905,139810,279620,1017992],[8,75,75,75,1,75,113,295,41,228,75,235,218,236,218,410,295,218,218,228,1,412,359,101,41,295,228,298,1,208,228,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p1_check : checks 5 bank4 m3p1 = true := by decide +kernel

def m3p2 : List Tagged := [
  ([3840,61440,70129,140031,279620,559240,983040],[235,218,9,218,88,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,208,228,228,1,415,295,41,228,75,75,359,295,295,416,228,417]),
  ([255,61440,70129,143138,279620,559240,983040],[75,75,1,218,88,295,41,228,75,341,1,408,218,235,41,295,228,233,298,218,1,295,208,228,228,1,348,295,218,218,228,218,218,295,295,418,228,419]),
  ([255,3840,70129,193058,279620,559240,983040],[88,75,1,75,75,295,41,228,75,341,218,400,218,235,295,218,218,228,218,1,1,295,208,228,228,1,352,41,295,228,359,298,359,295,295,420,228,355]),
  ([255,3840,70129,139810,279620,587912,983040],[88,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,1,295,208,228,228,1,421,41,228,359,422,359,228,295,295,299,228,298]),
  ([255,3840,61440,139810,279620,559240,987633],[88,75,75,415,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,421,1,298,41,359,1,1,295,295,208,228,228]),
  ([255,3840,61440,70129,131072,279620,559240],[88,75,75,1,341,295,41,228,75,235,218,401,348,295,218,218,228,1,411,355,41,295,228,422,348,295,208,228,228,358,359,295]),
  ([255,3840,61440,70129,139810,559240,1000516],[88,75,75,1,75,416,228,75,295,41,235,218,216,218,418,218,228,295,218,1,296,359,420,228,299,41,295,1,1,228,228,295,208,359,295,41,228,295]),
  ([255,3840,61440,70129,139810,279620,1017992],[88,75,75,1,75,417,295,41,228,75,235,218,236,218,419,295,218,218,228,1,412,359,355,41,295,228,298,1,1,295,208,228,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p2_check : checks 5 bank4 m3p2 = true := by decide +kernel

def m3p3 : List Tagged := [
  ([3840,61440,69905,140031,279796,559240,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,208,228,1,423,295,41,228,75,75,359,228,295,295,424,228,425]),
  ([255,61440,73489,139810,279796,559240,983040],[75,218,1,75,9,295,41,228,75,138,218,235,359,426,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,359,427,359,228,295,295,216,228,236]),
  ([255,61440,69905,143138,279796,559240,983040],[75,75,1,218,8,295,41,228,75,138,1,428,218,235,41,295,228,233,298,218,1,295,208,228,1,348,295,218,218,228,218,218,228,295,295,429,228,430]),
  ([255,3840,127249,139810,279796,559240,983040],[8,75,75,75,13,295,41,228,75,138,218,235,218,428,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,359,431,359,228,295,295,296,228,432]),
  ([255,3840,69905,193058,279796,559240,983040],[8,75,1,75,75,295,41,228,75,138,218,426,218,235,295,218,218,228,218,1,1,295,208,228,1,352,41,295,228,359,298,359,228,295,295,433,228,355]),
  ([255,3840,69905,139810,279796,587912,983040],[8,75,1,75,73,295,41,228,75,138,218,232,218,233,295,218,218,228,218,1,295,208,228,228,1,434,295,41,228,359,435,359,228,295,295,299,228,298]),
  ([255,3840,61440,139810,279796,559240,987409],[8,75,75,423,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,434,1,298,295,41,359,1,1,228,295,295,208,228,228]),
  ([255,3840,61440,69905,131072,279796,559240],[8,75,75,1,341,295,41,228,75,235,218,427,348,295,218,218,228,1,431,355,41,295,228,435,348,295,208,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p3_check : checks 5 bank4 m3p3 = true := by decide +kernel

def m3p4 : List Tagged := [
  ([255,3840,61440,69905,139810,559240,1000692],[8,75,75,1,75,424,228,75,295,41,235,218,216,218,429,218,228,295,218,1,296,359,433,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([255,3840,61440,69905,139810,279796,1017992],[8,75,75,1,75,425,295,41,228,75,235,218,236,218,430,295,218,218,228,1,432,359,355,41,295,228,298,1,295,208,228,228,295,41,228,359,228,295]),
  ([3840,61440,69905,140031,279620,559352,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,228,1,436,295,41,228,75,75,359,228,295,295,437,228,438]),
  ([255,61440,73489,139810,279620,559352,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,439,41,295,228,232,298,218,1,295,218,218,228,218,218,41,228,359,440,359,228,295,295,216,228,236]),
  ([255,61440,69905,143138,279620,559352,983040],[75,75,1,218,8,295,41,228,75,341,1,441,218,235,41,295,228,233,298,218,1,208,228,228,1,348,295,218,218,228,218,218,228,295,295,442,228,443]),
  ([255,3840,127249,139810,279620,559352,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,441,295,218,218,228,218,1,1,1,295,228,228,1,298,41,228,359,444,359,228,295,295,296,228,445]),
  ([255,3840,69905,193058,279620,559352,983040],[8,75,1,75,75,295,41,228,75,341,218,439,218,235,295,218,218,228,218,1,1,208,228,228,1,352,41,295,228,359,298,359,228,295,295,446,228,355]),
  ([255,3840,61440,139810,279620,559352,987409],[8,75,75,436,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,413,1,298,41,228,359,1,1,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p4_check : checks 5 bank4 m3p4 = true := by decide +kernel

def m3p5 : List Tagged := [
  ([255,3840,61440,69905,131072,279620,559352],[8,75,75,1,341,295,41,228,75,235,218,440,348,295,218,218,228,1,444,355,41,295,228,414,348,208,228,228,358,359,228,295]),
  ([255,3840,61440,69905,139810,559352,1000516],[8,75,75,1,75,437,228,75,295,41,235,218,216,218,442,218,228,295,218,1,296,359,446,228,299,41,295,1,228,228,295,208,228,359,295,41,228,295]),
  ([255,3840,61440,69905,139810,279620,1018104],[8,75,75,1,75,438,295,41,228,75,235,218,236,218,443,295,218,218,228,1,445,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([3840,61440,69905,140031,279620,559240,983280],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,415,295,41,228,75,75,359,295,295,424,228,438]),
  ([255,61440,73489,139810,279620,559240,983280],[75,218,1,75,9,295,41,228,75,75,138,218,235,359,447,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,448,359,295,295,216,228,236]),
  ([255,61440,69905,143138,279620,559240,983280],[75,75,1,218,8,295,41,228,75,75,138,1,449,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,429,228,443]),
  ([255,3840,127249,139810,279620,559240,983280],[8,75,75,75,13,295,41,228,75,75,138,218,235,218,449,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,450,359,295,295,296,228,445]),
  ([255,3840,69905,193058,279620,559240,983280],[8,75,1,75,75,295,41,228,75,75,138,218,447,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,433,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p5_check : checks 5 bank4 m3p5 = true := by decide +kernel

def m3p6 : List Tagged := [
  ([255,3840,69905,139810,279620,587912,983280],[8,75,1,75,73,295,41,228,75,75,138,218,232,218,233,295,218,218,228,218,1,208,228,228,1,421,41,228,359,451,359,228,295,295,299,228,298]),
  ([255,3840,61440,69905,131104,279620,559240],[88,75,75,1,75,101,295,41,228,75,235,218,448,348,295,218,218,228,1,450,355,41,295,228,451,348,208,228,358,359,295]),
  ([240,3840,61440,140031,279620,559240,987409],[109,113,295,423,228,436,1,415,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,61440,69905,140031,559240,1000516],[109,113,1,416,228,437,295,424,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61440,69905,140031,279620,1017992],[109,113,1,417,295,425,228,438,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([240,255,73489,193058,279620,559240,983040],[218,400,359,101,295,426,228,439,447,218,1,75,75,295,41,228,75,341,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355]),
  ([240,255,61440,73489,131072,279620,559240],[407,218,401,452,295,427,228,440,75,218,1,341,295,41,228,75,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([240,255,127249,143138,279620,559240,983040],[1,408,218,101,295,428,228,441,449,75,75,218,8,295,41,228,75,341,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,453])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p6_check : checks 5 bank4 m3p6 = true := by decide +kernel

def m3p7 : List Tagged := [
  ([240,255,61440,69905,143138,559240,1000516],[409,1,418,218,101,228,442,295,429,75,75,1,218,8,228,75,295,41,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([240,255,61440,69905,143138,279620,1017992],[410,1,419,218,101,295,430,228,443,75,75,1,218,8,295,41,228,75,1,453,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([240,255,3840,127249,131072,279620,559240],[402,1,411,454,295,431,228,444,8,75,75,341,295,41,228,75,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([240,255,3840,127249,139810,279620,1017992],[403,1,412,359,101,295,432,228,445,8,75,75,75,13,295,41,228,75,218,235,218,453,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([240,255,3840,69905,193058,559240,1000516],[404,1,420,359,101,228,446,295,433,8,75,1,75,75,228,75,295,41,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([240,255,3840,139810,279620,587912,987409],[405,359,101,295,434,228,413,1,421,8,75,73,295,41,228,75,75,1,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([240,255,3840,69905,131072,279620,587912],[406,1,422,455,295,435,228,414,8,75,1,341,295,41,228,75,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([255,3840,61440,69905,131312,279620,559240],[8,75,75,1,75,101,295,41,228,75,235,218,452,348,295,218,218,228,1,454,355,41,295,228,455,1,348,208,228,295,358,228,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p7_check : checks 5 bank4 m3p7 = true := by decide +kernel

def m3p8 : List Tagged := [
  ([240,61455,69905,143151,279620,559240,983040],[155,1,88,218,88,295,138,228,155,138,298,1,218,75,8,295,228,61,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,456,228,457]),
  ([240,3855,69905,193071,279620,559240,983040],[88,1,88,88,155,295,138,228,155,138,218,1,218,75,295,218,218,228,218,359,1,208,228,1,352,359,295,228,359,8,359,295,295,458,228,355]),
  ([240,3855,61455,139810,279620,559240,987409],[88,155,88,101,295,138,228,155,1,88,218,75,218,348,295,218,218,228,218,218,359,352,8,295,228,61,298,1,41,359,1,1,295,295,208,228,228]),
  ([240,3855,61455,69905,131072,279620,559240],[88,155,1,88,459,295,138,228,155,218,75,218,1,341,295,218,218,228,298,1,341,8,295,228,61,348,208,228,358,359,295]),
  ([240,3855,61455,69905,139810,559240,1000516],[88,155,1,88,88,101,228,155,295,138,218,75,218,1,218,456,218,228,295,218,298,1,359,458,228,61,8,295,1,228,295,208,359,295,41,228,295]),
  ([240,3855,61455,69905,139810,279620,1017992],[88,155,1,88,88,101,295,138,228,155,218,75,218,1,218,457,295,218,218,228,298,1,359,355,8,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([241,3855,61440,139810,279620,559240,983040],[218,1,155,1,1,295,138,228,155,138,75,218,460,295,218,218,228,218,359,461,41,295,228,462,298,41,359,463,359,295,295,464,228,465]),
  ([240,3855,61441,139810,279620,559240,983040],[88,155,88,101,295,138,228,155,138,218,75,218,13,295,218,218,228,218,1,1,1,295,228,466,298,41,359,467,359,295,295,468,228,469])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p8_check : checks 5 bank4 m3p8 = true := by decide +kernel

def m3p9 : List Tagged := [
  ([240,3855,61440,139810,279621,559240,983040],[88,155,88,101,295,138,228,155,138,75,218,470,295,218,218,228,218,359,471,1,295,228,472,298,1,359,473,359,295,295,474,228,475]),
  ([240,3855,61440,139810,279620,559241,983040],[88,155,88,101,295,138,228,155,138,75,218,476,295,218,218,228,218,359,477,41,295,228,466,298,41,1,478,359,295,295,479,228,480]),
  ([240,3855,61440,139810,279620,559240,983041],[88,155,88,101,295,138,228,155,138,75,218,481,295,218,218,228,218,218,359,482,41,295,228,483,298,41,359,1,1,295,295,474,228,480]),
  ([1,240,61440,143151,279620,559240,983040],[460,13,470,476,481,155,218,88,295,138,228,155,138,218,75,41,295,228,73,298,295,218,218,228,218,218,295,295,484,228,485]),
  ([1,240,3855,193058,279620,559240,983040],[461,1,471,477,482,88,88,155,295,138,228,155,138,218,75,295,218,218,228,218,41,295,228,359,298,359,295,295,486,228,355]),
  ([1,240,3855,139810,279620,587912,983040],[462,1,472,466,483,88,88,101,295,138,228,155,138,218,73,295,218,218,228,218,41,228,359,487,359,228,295,295,299,228,298]),
  ([1,240,3855,61440,131072,279620,559240],[463,467,488,473,478,88,155,489,295,138,228,155,75,341,295,218,218,228,355,41,295,228,487,358,359,295]),
  ([1,240,3855,61440,139810,559240,1000516],[464,468,1,479,474,88,155,88,101,228,155,295,138,75,218,484,218,228,295,218,359,486,228,299,41,295,359,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p9_check : checks 5 bank4 m3p9 = true := by decide +kernel

def m3p10 : List Tagged := [
  ([1,240,3855,61440,139810,279620,1017992],[465,469,1,475,480,88,155,88,101,295,138,228,155,75,218,485,295,218,218,228,359,355,41,295,228,298,41,228,359,228,295]),
  ([240,3855,127249,139823,279620,559240,983040],[88,1,88,88,101,295,138,228,155,138,218,1,218,8,295,218,218,228,218,359,1,1,295,228,228,1,298,295,41,228,359,8,359,295,295,296,228,490]),
  ([240,3855,69905,139823,279620,587912,983040],[88,1,88,88,101,295,138,228,155,138,218,1,218,8,295,218,218,228,218,359,1,208,228,228,1,491,295,41,228,359,8,359,228,295,295,299,228,298]),
  ([240,3855,61440,139823,279620,559240,987409],[88,155,88,101,295,138,228,155,1,88,235,218,8,295,218,218,228,218,218,359,352,41,295,228,491,1,298,295,41,228,359,488,1,295,295,208,228,228]),
  ([240,3855,61440,69905,139823,559240,1000516],[88,155,1,88,88,101,228,155,295,138,235,218,1,218,8,218,228,295,218,1,296,359,458,228,299,41,295,359,1,228,295,208,228,359,295,41,228,295]),
  ([240,3855,61440,69905,139823,279620,1017992],[88,155,1,88,88,101,295,138,228,155,235,218,1,218,8,295,218,218,228,1,490,359,355,41,295,228,298,359,1,208,228,228,295,41,228,359,228,295]),
  ([15,240,127249,143151,279620,559240,983040],[101,298,1,295,41,228,61,341,1,88,218,88,295,138,228,155,138,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,492]),
  ([15,240,61440,69905,143151,559240,1000516],[101,456,484,1,228,61,295,41,155,1,88,218,88,228,155,295,138,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p10_check : checks 5 bank4 m3p10 = true := by decide +kernel

def m3p11 : List Tagged := [
  ([15,240,61440,69905,143151,279620,1017992],[101,457,485,1,295,41,228,341,155,1,88,218,88,295,138,228,155,1,492,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,240,3855,127249,131072,279620,559240],[101,298,1,341,295,41,228,61,88,1,88,493,295,138,228,155,218,1,341,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([15,240,3855,127249,139810,279620,1017992],[101,298,1,359,490,295,41,228,341,88,1,88,88,101,295,138,228,155,218,1,218,492,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,240,3855,69905,193058,559240,1000516],[101,486,1,359,458,228,61,295,41,88,1,88,88,155,228,155,295,138,218,1,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([15,240,3855,139810,279620,587912,987409],[101,359,491,295,41,228,61,341,1,88,88,101,295,138,228,155,1,88,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,3855,69905,131072,279620,587912],[101,487,1,341,295,41,228,61,88,1,88,494,295,138,228,155,218,1,341,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,3855,61440,69905,131312,279620,559240],[459,489,1,101,295,41,228,61,235,218,1,88,295,218,218,228,1,493,155,41,295,228,494,1,88,208,228,295,138,228,155,295]),
  ([240,61455,73489,139823,279620,559240,983040],[155,218,88,75,101,295,138,228,155,138,218,1,359,75,208,295,228,61,298,218,1,295,218,218,228,218,218,295,41,228,75,75,359,295,295,216,228,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p11_check : checks 5 bank4 m3p11 = true := by decide +kernel

def m3p12 : List Tagged := [
  ([240,3840,61455,139823,279620,559240,987409],[88,155,75,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,75,208,295,228,61,298,1,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,61455,69905,139823,559240,1000516],[88,155,1,88,75,101,228,155,295,138,235,218,216,218,456,218,228,295,218,298,1,359,75,228,61,208,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61455,69905,139823,279620,1017992],[88,155,1,88,75,101,295,138,228,155,235,218,236,218,457,295,218,218,228,298,1,359,75,208,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([15,240,73489,193071,279620,559240,983040],[101,218,1,295,41,228,75,341,218,88,88,155,295,138,228,155,138,218,1,295,218,218,228,218,218,359,295,228,359,298,359,295,295,216,228,355]),
  ([15,240,61455,73489,131072,279620,559240],[101,218,1,341,295,41,228,75,155,218,88,495,295,138,228,155,218,1,341,208,295,228,61,348,295,218,218,228,358,359,295]),
  ([15,240,61455,69905,143138,559240,1000516],[101,75,1,218,456,228,75,295,41,155,1,88,218,88,228,155,295,138,298,1,218,235,228,61,208,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([15,240,61455,69905,143138,279620,1017992],[101,75,1,218,457,295,41,228,75,155,1,88,218,88,295,138,228,155,298,1,218,235,208,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,240,3840,69905,193071,559240,1000516],[101,458,75,1,228,75,295,41,88,1,88,88,155,228,155,295,138,218,216,218,235,218,228,295,218,359,1,228,295,208,228,359,208,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p12_check : checks 5 bank4 m3p12 = true := by decide +kernel

def m3p13 : List Tagged := [
  ([15,3840,61455,69905,131312,279620,559240],[459,75,1,101,295,41,228,75,235,218,495,88,295,218,218,228,298,1,155,208,295,228,61,1,88,208,228,295,138,228,155,295]),
  ([241,3840,61440,139823,279620,559240,983040],[88,155,75,1,295,138,228,155,138,235,218,460,295,218,218,228,218,75,75,41,295,228,73,298,295,41,228,75,75,359,295,295,496,228,497]),
  ([15,241,61440,143138,279620,559240,983040],[75,1,75,218,460,295,41,228,75,341,155,218,1,295,138,228,155,138,218,235,41,295,228,233,298,295,218,218,228,218,218,295,295,498,228,499]),
  ([15,241,3840,193058,279620,559240,983040],[75,1,461,75,75,295,41,228,75,341,88,1,1,295,138,228,155,138,218,235,295,218,218,228,218,41,295,228,359,298,359,295,295,500,228,355]),
  ([15,241,3840,139810,279620,587912,983040],[75,1,462,75,73,295,41,228,75,341,88,1,1,295,138,228,155,138,218,233,295,218,218,228,218,41,228,359,501,359,228,295,295,299,228,298]),
  ([15,241,3840,61440,131072,279620,559240],[75,1,463,75,341,295,41,228,75,88,155,502,295,138,228,155,235,348,295,218,218,228,355,41,295,228,501,358,359,295]),
  ([15,241,3840,61440,139810,559240,1000516],[75,1,464,75,75,496,228,75,295,41,88,155,1,1,228,155,295,138,235,218,498,218,228,295,218,359,500,228,299,41,295,359,295,41,228,295]),
  ([15,241,3840,61440,139810,279620,1017992],[75,1,465,75,75,497,295,41,228,75,88,155,1,1,295,138,228,155,235,218,499,295,218,218,228,359,355,41,295,228,298,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p13_check : checks 5 bank4 m3p13 = true := by decide +kernel

def m3p14 : List Tagged := [
  ([15,240,3841,193058,279620,559240,983040],[101,218,1,75,75,295,41,228,75,341,88,88,155,295,138,228,155,138,218,1,295,218,218,228,218,41,295,228,359,298,359,295,295,503,228,355]),
  ([15,240,3841,139810,279620,587912,983040],[101,218,1,75,9,295,41,228,75,341,88,88,101,295,138,228,155,138,218,1,295,218,218,228,218,41,228,359,504,359,228,295,295,299,228,298]),
  ([15,240,3841,61440,131072,279620,559240],[101,218,1,75,341,295,41,228,75,88,155,505,295,138,228,155,235,348,295,218,218,228,355,41,295,228,504,358,359,295]),
  ([15,240,3841,61440,139810,559240,1000516],[101,218,1,75,75,9,228,75,295,41,88,155,88,101,228,155,295,138,235,218,1,218,228,295,218,359,503,228,299,41,295,359,295,41,228,295]),
  ([15,240,3841,61440,139810,279620,1017992],[101,218,1,75,75,9,295,41,228,75,88,155,88,101,295,138,228,155,235,218,1,295,218,218,228,359,355,41,295,228,298,41,228,359,228,295]),
  ([15,240,61441,143138,279620,559240,983040],[101,75,75,218,13,295,41,228,75,341,155,218,88,295,138,228,155,138,218,1,1,295,228,233,298,295,218,218,228,218,218,295,295,506,228,507]),
  ([15,240,3840,139810,279620,587913,983040],[101,466,75,13,295,41,228,75,341,88,88,101,295,138,228,155,138,218,233,295,218,218,228,218,41,228,1,508,359,228,295,295,299,228,298]),
  ([15,240,3840,61441,131072,279620,559240],[101,467,75,75,341,295,41,228,75,88,155,509,295,138,228,155,235,348,295,218,218,228,355,1,295,228,508,358,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p14_check : checks 5 bank4 m3p14 = true := by decide +kernel

def m3p15 : List Tagged := [
  ([15,240,3840,61441,139810,559240,1000516],[101,468,75,75,75,13,228,75,295,41,88,155,88,101,228,155,295,138,235,218,506,218,228,295,218,1,1,228,299,1,295,359,295,41,228,295]),
  ([15,240,3840,61441,139810,279620,1017992],[101,469,75,75,75,13,295,41,228,75,88,155,88,101,295,138,228,155,235,218,507,295,218,218,228,1,1,1,295,228,298,41,228,359,228,295]),
  ([240,3840,61440,139823,279621,559240,983040],[88,155,75,101,295,138,228,155,138,235,218,470,295,218,218,228,218,75,75,1,295,228,73,298,295,1,228,75,75,359,295,295,510,228,511]),
  ([15,240,61440,143138,279621,559240,983040],[101,75,218,470,295,1,228,75,341,155,218,88,295,138,228,155,138,218,235,1,295,228,233,298,295,218,218,228,218,218,295,295,512,228,513]),
  ([15,240,3840,193058,279621,559240,983040],[101,471,75,75,295,1,228,75,341,88,88,155,295,138,228,155,138,218,235,295,218,218,228,218,1,295,228,359,298,359,295,295,514,228,355]),
  ([15,240,3840,139810,279621,587912,983040],[101,472,75,73,295,1,228,75,341,88,88,101,295,138,228,155,138,218,233,295,218,218,228,218,1,228,359,515,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,131072,279621,559240],[101,473,75,341,295,1,228,75,88,155,516,295,138,228,155,235,348,295,218,218,228,355,1,295,228,515,358,359,295]),
  ([15,240,3840,61440,139810,559240,1000517],[101,474,75,75,510,228,75,295,1,88,155,88,101,228,155,295,138,235,218,512,218,228,295,218,359,514,228,299,1,295,359,295,1,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p15_check : checks 5 bank4 m3p15 = true := by decide +kernel

def m3p16 : List Tagged := [
  ([15,240,3840,61440,139810,279621,1017992],[101,475,75,75,511,295,1,228,75,88,155,88,101,295,138,228,155,235,218,513,295,218,218,228,359,355,1,295,228,298,1,228,359,228,295]),
  ([240,3840,61440,139823,279620,559241,983040],[88,155,75,101,295,138,228,155,138,235,218,476,295,218,218,228,218,75,75,41,295,228,13,298,295,41,228,75,75,359,295,295,517,228,518]),
  ([15,240,61440,143138,279620,559241,983040],[101,75,218,476,295,41,228,75,341,155,218,88,295,138,228,155,138,218,235,41,295,228,233,298,295,218,218,228,218,218,295,295,519,228,520]),
  ([15,240,3840,193058,279620,559241,983040],[101,477,75,75,295,41,228,75,341,88,88,155,295,138,228,155,138,218,235,295,218,218,228,218,41,295,228,1,298,359,295,295,521,228,355]),
  ([15,240,3840,61440,131072,279620,559241],[101,478,75,341,295,41,228,75,88,155,522,295,138,228,155,235,348,295,218,218,228,355,41,295,228,508,358,359,295]),
  ([15,240,3840,61440,139810,559241,1000516],[101,479,75,75,517,228,75,295,41,88,155,88,101,228,155,295,138,235,218,519,218,228,295,218,359,521,228,299,41,295,1,295,41,228,295]),
  ([15,240,3840,61440,139810,279620,1017993],[101,480,75,75,518,295,41,228,75,88,155,88,101,295,138,228,155,235,218,520,295,218,218,228,359,355,41,295,228,298,41,228,1,228,295]),
  ([240,3840,61440,139823,279620,559240,983041],[88,155,75,101,295,138,228,155,138,235,218,481,295,218,218,228,218,75,75,41,295,228,73,298,295,41,228,75,75,1,295,295,510,228,518])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p16_check : checks 5 bank4 m3p16 = true := by decide +kernel

def m3p17 : List Tagged := [
  ([15,240,61440,143138,279620,559240,983041],[101,75,218,481,295,41,228,75,75,1,155,218,88,295,138,228,155,138,218,235,41,295,228,233,298,295,218,218,228,218,218,295,295,512,228,520]),
  ([15,240,3840,193058,279620,559240,983041],[101,482,75,75,295,41,228,75,75,1,88,88,155,295,138,228,155,138,218,235,295,218,218,228,218,41,295,228,359,1,1,295,295,514,228,355]),
  ([15,240,3840,139810,279620,587912,983041],[101,483,75,73,295,41,228,75,75,1,88,88,101,295,138,228,155,138,218,233,295,218,218,228,218,41,228,359,1,1,228,295,295,299,228,298]),
  ([1,240,3840,61440,139823,559240,1000516],[496,9,13,517,510,88,155,75,101,228,155,295,138,235,218,484,218,228,295,218,75,75,228,299,41,295,228,75,295,41,228,295]),
  ([1,240,3840,61440,139823,279620,1017992],[497,9,13,511,518,88,155,75,101,295,138,228,155,235,218,485,295,218,218,228,75,75,41,295,228,298,295,41,228,75,228,295]),
  ([1,15,240,61440,143138,559240,1000516],[498,506,1,519,512,101,75,218,484,228,75,295,41,155,218,88,228,155,295,138,218,235,228,299,41,295,218,228,295,218,228,295]),
  ([1,15,240,61440,143138,279620,1017992],[499,507,1,513,520,101,75,218,485,295,41,228,75,155,218,88,295,138,228,155,218,235,41,295,228,298,295,218,218,228,228,295]),
  ([1,15,240,3840,193058,559240,1000516],[500,503,1,521,514,101,486,75,75,228,75,295,41,88,88,155,228,155,295,138,218,235,218,228,295,218,228,359,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p17_check : checks 5 bank4 m3p17 = true := by decide +kernel

def m3p18 : List Tagged := [
  ([1,15,240,3840,131072,279620,587912],[501,504,523,515,508,101,487,341,295,41,228,75,88,524,295,138,228,155,348,295,218,218,228,358,359,228,295]),
  ([15,240,3840,61440,131073,279620,559240],[101,488,75,75,1,295,41,228,75,88,155,502,295,138,228,155,235,348,295,218,218,228,355,41,295,228,523,358,359,295]),
  ([1,15,3840,61440,131312,279620,559240],[505,509,502,516,522,489,75,101,295,41,228,75,235,88,295,218,218,228,155,41,295,228,524,295,138,228,155,295]),
  ([4080,61680,69905,139823,279620,559240,983040],[218,88,218,9,218,8,295,218,218,228,218,1,88,75,75,41,295,228,73,298,75,1,208,228,1,525,295,41,228,75,75,359,295,295,526,228,527]),
  ([4080,61440,69905,139823,279796,559240,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,88,228,1,528,295,41,228,75,75,359,228,295,295,529,228,530]),
  ([4080,61440,69905,139823,279620,559352,983040],[155,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,228,1,531,295,41,228,75,75,359,228,295,295,532,228,533]),
  ([4080,61440,69905,139823,279620,559240,983280],[235,218,9,218,8,295,218,218,228,218,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,88,295,41,228,75,75,359,295,295,529,228,533]),
  ([240,4080,61440,139823,279620,559240,987409],[525,75,109,295,528,228,531,1,88,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p18_check : checks 5 bank4 m3p18 = true := by decide +kernel

def m3p19 : List Tagged := [
  ([240,4080,61440,69905,139823,559240,1000516],[526,1,88,75,109,228,532,295,529,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,4080,61440,69905,139823,279620,1017992],[527,1,88,75,109,295,530,228,533,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([3840,61680,69905,139823,279796,559240,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,138,75,1,295,208,228,1,534,295,41,228,75,75,359,228,295,295,535,228,536]),
  ([3840,61680,69905,139823,279620,559240,983280],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,155,75,1,208,228,1,92,295,41,228,75,75,359,295,295,535,228,155]),
  ([240,3840,61680,139823,279620,559240,987409],[525,75,113,295,534,228,155,1,92,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,61680,69905,139823,559240,1000516],[526,1,92,75,113,228,155,295,535,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61680,69905,139823,279620,1017992],[527,1,92,75,113,295,536,228,155,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([3840,61440,70129,139823,279796,559240,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,88,228,228,1,138,295,41,228,75,75,359,228,295,295,96,228,537])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p19_check : checks 5 bank4 m3p19 = true := by decide +kernel

def m3p20 : List Tagged := [
  ([3840,61440,70129,139823,279620,559352,983040],[235,218,9,218,8,295,218,218,228,218,1,155,75,75,41,295,228,73,298,75,1,295,208,228,228,1,159,295,41,228,75,75,359,228,295,295,538,228,96]),
  ([240,3840,61440,139823,279620,559240,987633],[88,92,75,415,295,138,228,159,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,61440,70129,139823,559240,1000516],[88,92,75,416,228,538,295,96,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61440,70129,139823,279620,1017992],[88,92,75,417,295,537,228,96,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([3840,61440,69905,139823,279796,559352,983040],[235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,208,228,228,1,539,295,41,228,75,75,359,228,295,295,159,228,138]),
  ([240,3840,61440,139823,279796,559240,987409],[528,534,75,423,228,539,1,138,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([240,3840,61440,69905,139823,559240,1000692],[529,535,1,96,75,424,228,159,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61440,69905,139823,279796,1017992],[530,536,1,537,75,425,228,138,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,208,228,228,295,41,228,75,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p20_check : checks 5 bank4 m3p20 = true := by decide +kernel

def m3p21 : List Tagged := [
  ([240,3840,61440,139823,279620,559352,987409],[531,155,75,436,295,539,1,159,235,218,8,295,218,218,228,218,218,75,75,41,295,228,73,1,298,295,41,228,75,75,1,228,295,295,208,228,228]),
  ([240,3840,61440,69905,139823,559352,1000516],[532,155,1,538,75,437,295,159,235,218,9,218,8,218,228,295,218,1,13,75,75,228,299,41,295,75,1,228,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61440,69905,139823,279620,1018104],[533,155,1,96,75,438,295,138,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([240,3840,65280,139823,279620,559240,987409],[88,88,75,101,295,138,228,155,1,88,75,8,295,208,61,228,1,9,75,75,41,295,298,228,1,298,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,65280,69905,139823,559240,1000516],[88,88,1,88,75,101,228,155,295,138,1,9,75,8,61,228,295,208,1,9,75,75,298,228,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,65280,69905,139823,279620,1017992],[88,88,1,88,75,101,295,138,228,155,1,9,75,8,295,208,341,228,1,9,75,75,41,295,298,228,75,1,208,228,228,295,41,228,75,228,295]),
  ([240,73489,127249,139823,279620,559240,983040],[218,88,155,88,75,101,295,138,228,155,138,218,235,218,8,295,218,218,228,218,218,75,75,41,295,228,228,298,298,295,41,228,75,75,359,295,295,216,228,236]),
  ([240,61440,73489,139823,279620,559240,987409],[155,218,88,75,101,295,138,228,155,155,88,218,235,75,75,41,295,228,232,298,298,218,8,295,218,218,228,218,218,295,41,228,75,75,359,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p21_check : checks 5 bank4 m3p21 = true := by decide +kernel

def m3p22 : List Tagged := [
  ([240,69905,143151,193071,279620,559240,983040],[1,88,218,88,88,155,295,138,228,155,138,218,1,298,1,208,228,1,540,218,75,295,218,218,228,218,218,8,295,228,61,8,298,295,295,541,228,542]),
  ([240,61440,139823,143151,279620,559240,987409],[155,88,101,218,88,295,138,228,155,1,88,8,540,218,235,41,295,228,73,1,298,295,41,228,61,543,1,295,218,218,228,218,218,295,295,208,228,228]),
  ([240,61440,69905,139823,143151,559240,1000516],[155,1,88,88,101,218,88,228,155,295,138,1,13,8,541,218,235,228,299,41,295,484,1,218,1,228,295,208,228,61,295,41,218,228,295,218,228,295]),
  ([240,61440,69905,139823,143151,279620,1017992],[155,1,88,88,101,218,88,295,138,228,155,1,13,8,542,218,235,41,295,228,298,485,1,218,1,208,228,228,295,41,228,341,295,218,218,228,228,295]),
  ([240,3840,127249,139823,279620,559240,987409],[88,155,88,75,101,295,138,228,155,155,88,218,235,218,8,295,218,218,228,218,218,75,75,41,295,228,228,298,298,295,41,228,75,75,359,295,295,208,228,228]),
  ([240,3840,69905,127249,139823,279620,1017992],[88,155,88,155,88,75,101,295,138,228,155,218,236,218,235,218,8,295,218,218,228,75,8,208,228,228,75,75,41,295,228,228,295,41,228,75,228,295]),
  ([240,3840,139823,193071,279620,559240,987409],[88,75,101,88,155,295,138,228,155,1,88,218,540,218,235,295,218,218,228,218,218,295,41,228,75,75,1,208,295,228,61,298,1,295,295,208,228,228]),
  ([240,3840,69905,139823,193071,559240,1000516],[88,1,88,75,101,88,155,228,155,295,138,218,9,218,541,218,235,218,228,295,218,75,1,298,1,228,295,208,228,75,295,41,228,61,208,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p22_check : checks 5 bank4 m3p22 = true := by decide +kernel

def m3p23 : List Tagged := [
  ([240,3840,69905,139823,193071,279620,1017992],[88,1,88,75,101,88,155,295,138,228,155,218,9,218,542,218,235,295,218,218,228,75,1,298,1,208,228,228,295,41,228,75,208,295,228,298,228,295]),
  ([3840,16624,69905,139823,279620,559240,983040],[88,218,9,218,8,41,218,218,228,218,1,88,75,101,41,138,228,155,138,75,1,208,228,1,544,75,41,228,75,75,359,545,41,546,228,547]),
  ([240,20224,69905,139823,279620,559240,983040],[88,1,88,75,101,41,138,228,155,138,218,9,218,8,41,218,218,228,218,75,1,208,228,1,548,75,41,228,75,75,359,549,41,550,228,551]),
  ([240,3840,86289,139823,279620,559240,983040],[88,1,88,75,101,41,138,228,155,138,218,9,218,8,41,218,218,228,218,75,1,1,298,228,1,298,75,41,228,75,75,359,552,41,296,228,553]),
  ([240,3840,69905,156207,279620,559240,983040],[88,1,88,75,101,41,138,228,155,138,218,9,218,8,41,218,218,228,218,75,1,208,228,1,554,75,41,228,75,75,359,555,41,556,228,557]),
  ([240,3840,69905,139823,279620,575624,983040],[88,1,88,75,101,295,138,228,155,138,218,9,218,8,295,218,218,228,218,75,1,208,228,1,558,295,41,228,75,75,359,228,295,295,299,228,298]),
  ([240,3840,16384,139823,279620,559240,987409],[88,544,75,101,41,138,228,155,1,88,548,218,8,41,218,218,228,218,218,554,558,298,75,41,228,75,75,1,559,1,208,228,228]),
  ([240,3840,16384,69905,139823,838860,983040],[88,545,1,88,75,101,228,155,138,549,218,9,218,8,41,228,218,552,555,298,75,1,228,1,559,228,75,75,359,228,560])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p23_check : checks 5 bank4 m3p23 = true := by decide +kernel

def m3p24 : List Tagged := [
  ([240,3840,16384,69905,139823,559240,1000516],[88,546,1,88,75,101,228,155,41,138,550,218,9,218,8,218,228,41,218,296,556,299,75,1,228,1,208,228,75,75,41,228,560]),
  ([240,3840,16384,69905,139823,279620,1017992],[88,547,1,88,75,101,41,138,228,155,551,218,9,218,8,41,218,218,228,553,557,298,75,1,208,228,228,75,41,228,75,228,560]),
  ([240,3840,139823,279620,587912,629145,983040],[88,75,101,295,138,228,155,1,88,138,218,8,295,218,218,228,218,235,218,295,41,228,75,359,75,75,359,228,295,295,295,299,1,228,228,298,1,561]),
  ([240,3840,139823,279620,559240,587912,987409],[88,75,101,295,138,88,155,88,155,1,88,218,8,295,218,218,235,218,235,218,218,295,41,359,75,359,75,75,1,295,41,295,295,208,1,561,1,298]),
  ([240,3840,69905,139823,279620,587912,1017992],[88,1,88,75,101,295,138,88,155,88,155,218,9,218,8,295,218,218,235,218,218,75,1,208,1,13,1,561,295,41,359,75,8,75,41,295,295,295,298,298]),
  ([240,3840,61440,139823,349525,838860,983040],[88,155,75,101,295,88,228,155,138,235,218,8,295,218,61,228,218,75,75,1,295,228,298,298,295,1,228,75,75,359,228,228,295,562,228,563]),
  ([240,3840,61440,139823,349525,559240,1000516],[88,155,75,101,1,88,228,155,88,138,235,218,8,1,218,218,228,235,218,75,75,1,298,228,73,208,298,75,1,228,75,75,359,228,1,208,228,563]),
  ([240,3840,61440,139823,279620,559240,1004885],[88,155,75,101,88,138,228,155,1,88,235,218,8,235,218,218,228,1,218,75,75,208,298,228,73,1,298,75,358,228,75,75,1,562,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p24_check : checks 5 bank4 m3p24 = true := by decide +kernel

def m3p25 : List Tagged := [
  ([240,3840,61440,139823,279620,349525,1017992],[88,155,75,101,88,138,1,88,228,155,235,218,8,235,218,1,218,218,228,75,75,208,298,1,298,228,298,75,358,75,1,228,75,228,563,228,228]),
  ([240,3840,61440,139823,559240,629145,1000516],[88,155,75,101,228,155,1,88,295,138,235,218,8,218,228,218,235,295,218,75,75,228,299,1,299,41,295,228,75,359,75,295,41,228,295,295,295]),
  ([240,3840,61440,139823,279620,629145,1017992],[88,155,75,101,295,138,1,88,228,155,235,218,8,295,218,218,235,218,228,75,75,41,295,1,13,228,298,295,41,359,75,228,75,295,228,295,1,228]),
  ([240,3840,61440,139823,279620,559240,1022361],[88,155,75,101,295,138,228,155,1,88,235,218,8,295,218,218,228,218,218,75,75,41,295,228,561,1,298,295,41,228,75,58,75,295,295,295]),
  ([240,3840,61440,131073,139823,279620,559240],[88,155,564,75,101,295,138,228,155,235,9,218,543,295,218,218,228,13,75,75,41,295,228,73,565,566,295,41,228,75,295]),
  ([240,3840,61440,139823,279620,838860,987409],[88,155,75,101,295,138,228,155,1,88,235,218,8,295,218,61,228,218,218,75,75,559,295,228,298,1,298,295,358,228,75,75,1,295,562,228,228]),
  ([240,3840,61440,139823,559240,987409,1000516],[88,155,75,101,228,155,1,88,295,138,235,218,8,218,228,218,218,295,218,75,75,228,299,1,298,41,295,228,75,75,1,295,41,228,228,228,295,295,208]),
  ([240,3840,61440,139823,279620,987409,1017992],[88,155,75,101,295,138,1,88,228,155,235,218,8,295,218,218,218,218,228,75,75,41,295,1,298,228,298,295,41,75,1,228,75,295,208,228,295,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p25_check : checks 5 bank4 m3p25 = true := by decide +kernel

def m3p26 : List Tagged := [
  ([3840,61440,69905,131312,139823,279620,559240],[235,218,9,88,218,8,295,218,218,228,1,13,155,75,75,41,295,228,73,1,88,75,1,208,228,75,101,295,138,228,155,295,41,228,75,295]),
  ([240,3840,61440,139823,200977,279620,559240],[88,155,75,101,1,88,295,138,228,155,235,218,8,218,9,295,218,218,228,75,75,1,13,41,295,228,73,75,1,295,41,228,75,208,228,295]),
  ([240,3840,61440,69905,139823,410692,559240],[88,155,1,88,75,101,295,138,228,155,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,73,75,1,208,228,295,41,228,75,295]),
  ([240,3840,61440,69905,139823,279620,690312],[88,155,1,88,75,101,295,138,228,155,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,73,75,1,208,228,295,41,228,75,295]),
  ([240,3840,61440,69905,139823,838860,1000516],[88,155,1,88,75,101,228,155,295,138,235,218,9,218,8,61,228,295,218,1,13,75,75,228,298,341,295,75,1,228,295,562,228,75,295,359,228,295]),
  ([240,3840,61440,69905,139823,279620,1035468],[88,155,1,88,75,101,295,138,228,155,235,218,9,218,8,295,218,341,228,1,13,75,75,560,295,228,298,75,1,563,228,228,295,358,228,75]),
  ([240,3840,61440,139823,559240,1000516,1004885],[88,155,75,101,228,155,88,138,1,88,235,218,8,218,228,235,218,1,218,75,75,228,299,208,298,1,298,228,75,75,359,75,1,228,567,228,228]),
  ([240,3840,61440,69905,139823,1000516,1035468],[88,155,1,88,75,101,295,138,228,155,235,218,9,218,8,295,218,61,228,1,13,75,75,560,295,228,298,75,1,295,567,228,228,295,359,228,75])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p26_check : checks 5 bank4 m3p26 = true := by decide +kernel

def m3p27 : List Tagged := [
  ([240,3840,61440,69905,139823,1000516,1017992],[88,155,1,88,75,101,295,138,228,155,235,218,9,218,8,295,218,218,228,1,13,75,75,41,295,228,298,75,1,295,208,228,228,295,41,228,75,228,295]),
  ([240,3840,61440,139823,279620,1017992,1022361],[88,155,75,101,295,138,228,155,1,88,235,218,8,295,218,218,228,218,218,75,75,41,295,228,298,1,298,295,41,228,75,58,75,228,295,295,295]),
  ([240,61440,139823,143138,279620,559240,987409],[155,75,101,218,88,295,138,228,155,1,88,75,75,218,235,41,295,228,73,1,298,218,8,295,41,228,75,75,1,295,218,218,228,218,218,295,295,208,228,228]),
  ([240,61440,69905,139823,143138,559240,1000516],[155,1,88,75,101,218,88,228,155,295,138,1,13,75,75,218,235,228,299,41,295,75,1,218,1,228,295,208,218,8,228,75,295,41,218,228,295,218,228,295]),
  ([240,61440,69905,139823,143138,279620,1017992],[155,1,88,75,101,218,88,295,138,228,155,1,13,75,75,218,235,41,295,228,298,75,1,218,1,208,228,228,218,8,295,41,228,75,295,218,218,228,228,295]),
  ([240,3840,139823,193058,279620,559240,987409],[88,75,101,88,155,295,138,228,155,1,88,218,8,218,235,295,218,218,228,218,218,75,75,295,41,228,75,75,1,41,295,228,61,1,1,295,295,208,228,228]),
  ([240,3840,69905,139823,193058,559240,1000516],[88,1,88,75,101,88,155,228,155,295,138,218,9,218,8,218,235,218,228,295,218,75,1,1,1,228,295,208,75,75,228,75,295,41,228,61,41,295,228,295]),
  ([240,3840,69905,139823,193058,279620,1017992],[88,1,88,75,101,88,155,295,138,228,155,218,9,218,8,218,235,295,218,218,228,75,1,1,1,208,228,228,75,75,295,41,228,75,41,295,228,298,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p27_check : checks 5 bank4 m3p27 = true := by decide +kernel

def m3p28 : List Tagged := [
  ([15,240,61440,73489,131072,279620,559240],[101,75,218,1,341,295,41,228,75,155,218,88,568,295,138,228,155,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([15,240,3840,127249,131072,279620,559240],[101,8,75,75,341,295,41,228,75,88,1,88,569,295,138,228,155,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([15,240,3840,127249,139823,279620,1017992],[101,490,298,1,295,41,228,341,88,1,88,88,101,295,138,228,155,218,235,218,492,295,218,218,228,359,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,240,3840,139823,279620,587912,987409],[101,491,295,41,228,61,341,1,88,88,101,295,138,228,155,1,88,218,348,295,218,218,228,218,218,295,41,228,359,523,1,228,295,295,208,228,228]),
  ([15,240,3840,69905,131072,279620,587912],[101,8,75,1,341,295,41,228,75,88,1,88,570,295,138,228,155,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,3840,61440,69905,131312,279620,559240],[8,75,75,1,101,295,41,228,75,235,218,568,88,295,218,218,228,1,569,155,41,295,228,570,1,88,208,228,295,138,228,155,295]),
  ([15,4080,69905,139810,279620,588024,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,208,228,228,1,571,41,228,359,572,359,228,295,295,299,228,298]),
  ([15,4080,61680,139810,279620,559240,987409],[8,75,75,525,295,41,228,75,75,1,218,88,218,348,295,218,218,228,218,218,88,352,41,295,228,571,1,88,41,359,1,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p28_check : checks 5 bank4 m3p28 = true := by decide +kernel

def m3p29 : List Tagged := [
  ([15,4080,61680,69905,131072,279620,559240],[8,75,75,1,341,295,41,228,75,218,88,218,92,348,295,218,218,228,1,88,355,41,295,228,572,348,208,228,358,359,295]),
  ([15,4080,61680,69905,139810,559240,1000516],[8,75,75,1,75,526,228,75,295,41,218,88,218,216,218,113,218,228,295,218,1,88,88,109,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,4080,61680,69905,139810,279620,1017992],[8,75,75,1,75,527,295,41,228,75,218,88,218,236,218,113,295,218,218,228,1,88,88,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([15,61440,73713,139810,279796,559240,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,573,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,359,574,359,228,295,295,216,228,236]),
  ([15,61440,69905,143346,279796,559240,983040],[75,75,1,218,8,295,41,228,75,341,1,575,218,235,41,295,228,233,298,218,1,295,88,228,1,348,295,218,218,228,218,218,228,295,295,576,228,577]),
  ([15,4080,127249,139810,279796,559240,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,575,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,359,578,359,228,295,295,296,228,579]),
  ([15,4080,69905,193058,279796,559240,983040],[8,75,1,75,75,295,41,228,75,341,218,573,218,235,295,218,218,228,218,1,1,295,88,228,1,352,41,295,228,359,298,359,228,295,295,580,228,355]),
  ([15,4080,69905,139810,279796,587912,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,295,88,228,228,1,581,295,41,228,359,582,359,228,295,295,299,228,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p29_check : checks 5 bank4 m3p29 = true := by decide +kernel

def m3p30 : List Tagged := [
  ([15,4080,61440,139810,279796,559240,987409],[8,75,75,528,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,581,1,298,295,41,359,1,1,228,295,295,88,228,228]),
  ([15,4080,61440,69905,131072,279796,559240],[8,75,75,1,341,295,41,228,75,235,218,574,348,295,218,218,228,1,578,355,41,295,228,582,348,295,88,228,358,359,228,295]),
  ([15,4080,61440,69905,139810,559240,1000692],[8,75,75,1,75,529,228,75,295,41,235,218,216,218,576,218,228,295,218,1,296,359,580,228,299,41,295,1,228,295,88,359,295,41,228,295]),
  ([15,4080,61440,69905,139810,279796,1017992],[8,75,75,1,75,530,295,41,228,75,235,218,236,218,577,295,218,218,228,1,579,359,355,41,295,228,298,1,295,88,228,228,295,41,228,359,228,295]),
  ([15,61440,73713,139810,279620,559352,983040],[75,218,1,75,9,295,41,228,75,341,218,155,359,583,41,295,228,232,298,218,1,295,218,218,228,218,218,41,228,359,584,359,228,295,295,216,228,236]),
  ([15,61440,69905,143346,279620,559352,983040],[75,75,1,218,8,295,41,228,75,341,1,585,218,155,41,295,228,233,298,218,1,208,228,228,1,348,295,218,218,228,218,218,228,295,295,586,228,587]),
  ([15,4080,127249,139810,279620,559352,983040],[8,75,75,75,13,295,41,228,75,341,218,155,218,585,295,218,218,228,218,1,1,1,295,228,228,1,298,41,228,359,588,359,228,295,295,296,228,589]),
  ([15,4080,69905,193058,279620,559352,983040],[8,75,1,75,75,295,41,228,75,341,218,583,218,155,295,218,218,228,218,1,1,208,228,228,1,352,41,295,228,359,298,359,228,295,295,590,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p30_check : checks 5 bank4 m3p30 = true := by decide +kernel

def m3p31 : List Tagged := [
  ([15,4080,61440,139810,279620,559352,987409],[8,75,75,531,295,41,228,75,75,1,155,218,348,295,218,218,228,218,218,359,352,41,295,228,571,1,298,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,4080,61440,69905,131072,279620,559352],[8,75,75,1,341,295,41,228,75,155,218,584,348,295,218,218,228,1,588,355,41,295,228,572,348,208,228,228,358,359,228,295]),
  ([15,4080,61440,69905,139810,559352,1000516],[8,75,75,1,75,532,228,75,295,41,155,218,216,218,586,218,228,295,218,1,296,359,590,228,299,41,295,1,228,228,295,208,228,359,295,41,228,295]),
  ([15,4080,61440,69905,139810,279620,1018104],[8,75,75,1,75,533,295,41,228,75,155,218,236,218,587,295,218,218,228,1,589,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([15,61440,69905,143346,279620,559240,983280],[75,75,1,218,8,295,41,228,75,101,1,591,218,235,41,295,228,233,298,218,1,208,228,1,88,295,218,218,228,218,218,295,295,576,228,587]),
  ([15,4080,127249,139810,279620,559240,983280],[8,75,75,75,13,295,41,228,75,341,218,235,218,591,295,218,218,228,218,218,1,1,1,295,228,228,1,88,41,359,88,359,295,295,296,228,589]),
  ([15,4080,69905,193058,279620,559240,983280],[8,75,1,75,75,295,41,228,75,341,218,96,218,235,295,218,218,228,218,218,1,1,208,228,1,88,41,295,228,359,88,359,295,295,580,228,355]),
  ([15,4080,69905,139810,279620,587912,983280],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,218,1,208,228,228,1,88,41,228,359,88,359,228,295,295,299,228,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p31_check : checks 5 bank4 m3p31 = true := by decide +kernel

def m3p32 : List Tagged := [
  ([15,240,73713,193058,279620,559240,983040],[400,218,1,75,75,295,41,228,75,341,88,92,295,573,228,583,96,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355]),
  ([15,240,61440,73713,131072,279620,559240],[401,75,218,1,341,295,41,228,75,92,592,295,574,228,584,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([15,240,127249,143346,279620,559240,983040],[101,75,75,218,8,295,41,228,75,341,1,88,295,575,228,585,591,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,593]),
  ([15,240,61440,69905,143346,559240,1000516],[101,75,75,1,218,8,228,75,295,41,113,1,88,228,586,295,576,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([15,240,61440,69905,143346,279620,1017992],[101,75,75,1,218,8,295,41,228,75,113,1,88,295,577,228,587,1,593,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,240,4080,127249,131072,279620,559240],[402,8,75,75,341,295,41,228,75,1,88,594,295,578,228,588,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([15,240,4080,127249,139810,279620,1017992],[403,8,75,75,75,13,295,41,228,75,1,88,88,109,295,579,228,589,218,235,218,593,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,240,4080,69905,193058,559240,1000516],[404,8,75,1,75,75,228,75,295,41,1,88,88,109,228,590,295,580,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p32_check : checks 5 bank4 m3p32 = true := by decide +kernel

def m3p33 : List Tagged := [
  ([15,240,4080,139810,279620,587912,987409],[405,8,75,73,295,41,228,75,75,1,88,109,295,581,228,571,1,88,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,4080,69905,131072,279620,587912],[406,8,75,1,341,295,41,228,75,1,88,595,295,582,228,572,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,4080,61440,69905,131312,279620,559240],[8,75,75,1,341,295,41,228,75,235,218,592,218,88,295,218,218,228,1,594,355,41,295,228,595,1,88,208,228,295,358,228,359,295]),
  ([15,61680,73489,139810,279796,559240,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,596,41,295,228,232,138,218,1,295,218,218,228,218,218,295,41,359,597,359,228,295,295,216,228,236]),
  ([15,61680,69905,143138,279796,559240,983040],[75,75,1,218,8,295,41,228,75,341,1,598,218,235,41,295,228,233,138,218,1,295,208,228,1,348,295,218,218,228,218,218,228,295,295,599,228,600]),
  ([15,3840,127473,139810,279796,559240,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,598,295,218,218,228,218,1,1,1,295,228,228,1,138,295,41,359,601,359,228,295,295,296,228,602]),
  ([15,3840,69905,193266,279796,559240,983040],[8,75,1,75,75,295,41,228,75,341,218,596,218,235,295,218,218,228,218,1,1,295,208,228,1,352,41,295,228,359,138,359,228,295,295,603,228,355]),
  ([15,3840,69905,139810,279796,588024,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,295,208,228,228,1,604,295,41,228,359,605,359,228,295,295,299,228,138])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p33_check : checks 5 bank4 m3p33 = true := by decide +kernel

def m3p34 : List Tagged := [
  ([15,3840,61680,139810,279796,559240,987409],[8,75,75,534,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,604,1,138,295,41,359,1,1,228,295,295,208,228,228]),
  ([15,3840,61680,69905,131072,279796,559240],[8,75,75,1,341,295,41,228,75,235,218,597,348,295,218,218,228,1,601,355,41,295,228,605,348,295,208,228,358,359,228,295]),
  ([15,3840,61680,69905,139810,559240,1000692],[8,75,75,1,75,535,228,75,295,41,235,218,216,218,599,218,228,295,218,1,296,359,603,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,3840,61680,69905,139810,279796,1017992],[8,75,75,1,75,536,295,41,228,75,235,218,236,218,600,295,218,218,228,1,602,359,355,41,295,228,138,1,295,208,228,228,295,41,228,359,228,295]),
  ([15,61680,73489,139810,279620,559240,983280],[75,218,1,75,9,295,41,228,75,341,218,235,359,606,41,295,228,232,298,155,218,1,295,218,218,228,218,218,41,359,155,359,295,295,216,228,155]),
  ([15,61680,69905,143138,279620,559240,983280],[75,75,1,218,8,295,41,228,75,341,1,96,218,235,41,295,228,233,298,155,218,1,208,228,1,348,295,218,218,228,218,218,295,295,599,228,155]),
  ([15,3840,69905,193266,279620,559240,983280],[8,75,1,75,75,295,41,228,75,101,218,606,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,155,295,295,603,228,155]),
  ([15,240,73489,193266,279620,559240,983040],[101,218,1,75,75,295,41,228,75,341,218,92,295,596,228,155,606,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p34_check : checks 5 bank4 m3p34 = true := by decide +kernel

def m3p35 : List Tagged := [
  ([15,240,61680,73489,131072,279620,559240],[407,75,218,1,341,295,41,228,75,218,92,607,295,597,228,155,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([15,240,127473,143138,279620,559240,983040],[408,75,75,218,8,295,41,228,75,341,218,88,295,598,228,155,96,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,608]),
  ([15,240,61680,69905,143138,559240,1000516],[409,75,75,1,218,8,228,75,295,41,1,92,218,113,228,155,295,599,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([15,240,61680,69905,143138,279620,1017992],[410,75,75,1,218,8,295,41,228,75,1,92,218,113,295,600,228,155,1,608,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,240,3840,127473,131072,279620,559240],[411,8,75,75,341,295,41,228,75,88,609,295,601,228,155,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([15,240,3840,127473,139810,279620,1017992],[412,8,75,75,75,13,295,41,228,75,88,88,113,295,602,228,155,218,235,218,608,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,240,3840,69905,193266,559240,1000516],[101,8,75,1,75,75,228,75,295,41,109,1,92,228,155,295,603,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295]),
  ([15,240,3840,139810,279620,588024,987409],[413,8,75,73,295,41,228,75,75,1,571,155,113,295,604,1,92,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p35_check : checks 5 bank4 m3p35 = true := by decide +kernel

def m3p36 : List Tagged := [
  ([15,240,3840,69905,131072,279620,588024],[414,8,75,1,341,295,41,228,75,572,1,92,610,295,605,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,3840,61680,69905,131312,279620,559240],[8,75,75,1,341,295,41,228,75,235,218,607,348,295,218,218,228,1,609,359,155,41,295,228,610,1,348,208,228,295,358,228,155,295]),
  ([15,61440,73489,140018,279620,559240,983280],[75,218,1,75,9,295,41,228,75,101,218,235,359,606,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,359,568,359,295,295,216,228,236]),
  ([15,3840,127249,140018,279620,559240,983280],[8,75,75,75,13,295,41,228,75,101,218,235,218,591,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,228,359,569,359,295,295,296,228,611]),
  ([15,3840,69905,140018,279620,587912,983280],[8,75,1,75,73,295,41,228,75,101,218,232,218,233,295,218,218,228,218,1,1,208,228,228,1,612,295,41,228,359,570,359,228,295,295,299,228,298]),
  ([15,3840,61440,140018,279620,559240,987633],[8,75,75,415,295,41,228,75,75,1,235,218,88,295,218,218,228,218,218,88,352,41,295,228,612,1,298,295,41,228,359,1,1,295,295,208,228,228]),
  ([15,3840,61440,69905,140018,559240,1000692],[8,75,75,1,75,424,228,75,295,41,235,218,216,218,576,218,228,295,218,1,296,359,603,228,299,41,295,1,1,228,295,208,228,359,295,41,228,295]),
  ([15,3840,61440,69905,140018,279620,1018104],[8,75,75,1,75,438,295,41,228,75,235,218,236,218,587,295,218,218,228,1,611,155,155,41,295,228,298,1,1,208,228,228,295,41,228,155,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p36_check : checks 5 bank4 m3p36 = true := by decide +kernel

def m3p37 : List Tagged := [
  ([15,240,73489,193058,279620,559240,983280],[447,218,1,75,75,295,41,228,75,341,218,96,359,606,295,138,228,159,218,1,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355]),
  ([15,240,61440,73489,131104,279620,559240],[448,75,218,1,341,295,41,228,75,155,218,88,88,568,295,138,228,155,218,235,355,41,295,228,232,348,295,218,218,228,358,359,295]),
  ([15,240,127249,143138,279620,559240,983280],[449,75,75,218,8,295,41,228,75,341,1,96,218,591,295,138,228,159,218,1,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,613]),
  ([15,240,61440,69905,143138,559240,1000692],[429,75,75,1,218,8,228,75,295,41,599,1,96,218,576,228,159,1,296,218,235,228,299,41,295,218,1,228,295,208,218,228,295,218,228,295]),
  ([15,240,61440,69905,143138,279620,1018104],[443,75,75,1,218,8,295,41,228,75,155,1,96,218,587,295,138,1,613,218,235,41,295,228,298,218,1,208,228,228,295,218,218,228,228,295]),
  ([15,240,3840,127249,131104,279620,559240],[450,8,75,75,341,295,41,228,75,88,1,88,88,569,295,138,228,155,218,235,348,295,218,218,228,348,1,295,228,228,358,359,295]),
  ([15,240,3840,127249,139810,279620,1018104],[445,8,75,75,75,13,295,41,228,75,589,1,155,155,611,295,138,218,235,218,613,295,218,218,228,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,240,3840,69905,193058,559240,1000692],[433,8,75,1,75,75,228,75,295,41,580,1,96,359,603,228,159,218,216,218,235,218,228,295,218,1,1,228,295,208,228,359,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p37_check : checks 5 bank4 m3p37 = true := by decide +kernel

def m3p38 : List Tagged := [
  ([15,240,3840,139810,279620,587912,987633],[421,8,75,73,295,41,228,75,75,1,88,88,612,295,138,228,92,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,3840,69905,131104,279620,587912],[451,8,75,1,341,295,41,228,75,88,1,88,88,570,295,138,228,155,218,232,348,295,218,218,228,348,208,228,228,358,359,228,295]),
  ([15,3840,70129,140018,279620,587912,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,88,295,218,218,228,218,1,1,295,208,228,228,1,612,295,41,228,359,88,359,228,295,295,299,228,298]),
  ([15,3840,61440,70129,140018,559240,1000516],[8,75,75,1,75,416,228,75,295,41,235,218,216,218,88,218,228,295,218,1,296,88,92,228,299,41,295,1,1,228,228,295,208,228,359,295,41,228,295]),
  ([15,3840,61440,70129,140018,279620,1017992],[8,75,75,1,75,417,295,41,228,75,235,218,236,218,88,295,218,218,228,1,113,88,355,41,295,228,298,1,1,295,208,228,228,295,41,228,359,228,295]),
  ([15,61440,70129,143138,279796,559240,983040],[75,75,1,218,8,295,41,228,75,341,1,598,218,235,41,295,228,233,298,218,1,295,88,228,228,1,138,295,218,218,228,218,218,228,295,295,96,228,614]),
  ([15,3840,70129,193058,279796,559240,983040],[8,75,1,75,75,295,41,228,75,341,218,573,218,235,295,218,218,228,218,1,1,295,88,228,228,1,138,41,295,228,359,298,359,228,295,295,96,228,355]),
  ([15,3840,70129,139810,279796,587912,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,1,295,88,228,228,1,138,295,41,228,359,615,359,228,295,295,299,228,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p38_check : checks 5 bank4 m3p38 = true := by decide +kernel

def m3p39 : List Tagged := [
  ([15,3840,61440,70129,131072,279796,559240],[8,75,75,1,341,295,41,228,75,235,218,574,348,295,218,218,228,1,601,355,41,295,228,615,348,295,88,228,228,358,359,228,295]),
  ([15,3840,61440,70129,139810,279796,1017992],[8,75,75,1,75,537,295,41,228,75,235,218,236,218,614,295,218,218,228,1,602,359,355,41,295,228,298,1,1,295,88,228,228,295,41,228,359,228,295]),
  ([15,61440,70129,143138,279620,559352,983040],[75,75,1,218,8,295,41,228,75,341,1,155,218,235,41,295,228,233,298,218,1,295,208,228,228,1,348,295,218,218,228,218,218,228,295,295,616,228,96]),
  ([15,3840,70129,193058,279620,559352,983040],[8,75,1,75,75,295,41,228,75,341,218,583,218,235,295,218,218,228,218,1,1,295,208,228,228,1,352,41,295,228,359,298,359,228,295,295,617,228,355]),
  ([15,3840,61440,70129,131072,279620,559352],[8,75,75,1,341,295,41,228,75,235,218,584,348,295,218,218,228,1,155,355,41,295,228,92,348,295,208,228,228,358,359,228,295]),
  ([15,3840,61440,70129,139810,559352,1000516],[8,75,75,1,75,538,228,75,295,41,235,218,216,218,616,218,228,295,218,1,155,359,617,228,299,41,295,1,1,228,228,295,208,228,359,295,41,228,295]),
  ([15,240,61440,70129,143138,559240,1000516],[418,75,75,1,218,8,228,75,295,41,92,218,88,228,616,295,96,1,296,218,235,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([15,240,61440,70129,143138,279620,1017992],[419,75,75,1,218,8,295,41,228,75,92,218,88,295,614,228,96,1,608,218,235,41,295,228,298,218,1,295,208,228,228,295,218,218,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p39_check : checks 5 bank4 m3p39 = true := by decide +kernel

def m3p40 : List Tagged := [
  ([15,240,3840,70129,193058,559240,1000516],[420,8,75,1,75,75,228,75,295,41,88,88,92,228,617,295,96,218,216,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([15,240,3840,70129,131072,279620,587912],[422,8,75,1,341,295,41,228,75,88,618,295,615,228,92,218,232,348,295,218,218,228,348,295,208,228,228,358,359,228,295]),
  ([15,3840,61440,70129,131312,279620,559240],[8,75,75,1,341,295,41,228,75,235,218,592,88,295,218,218,228,1,609,355,41,295,228,618,1,88,295,208,228,228,295,358,228,359,295]),
  ([15,61440,73489,140018,279796,559240,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,596,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,359,138,359,228,295,295,216,228,236]),
  ([15,3840,127249,140018,279796,559240,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,575,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,228,359,138,359,228,295,295,296,228,619]),
  ([15,3840,69905,140018,279796,587912,983040],[8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,1,295,208,228,228,1,620,295,41,228,359,138,359,228,295,295,299,228,298]),
  ([15,3840,61440,140018,279796,559240,987409],[8,75,75,423,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,620,1,298,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,3840,61440,69905,140018,279796,1017992],[8,75,75,1,75,425,295,41,228,75,235,218,236,218,577,295,218,218,228,1,619,359,355,41,295,228,298,1,1,295,208,228,228,295,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p40_check : checks 5 bank4 m3p40 = true := by decide +kernel

def m3p41 : List Tagged := [
  ([15,61440,73489,140018,279620,559352,983040],[75,218,1,75,9,295,41,228,75,341,218,235,155,155,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,155,155,359,228,295,295,216,228,236]),
  ([15,3840,127249,140018,279620,559352,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,585,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,228,155,155,359,228,295,295,296,228,611]),
  ([15,3840,61440,140018,279620,559352,987409],[8,75,75,436,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,155,155,41,295,228,113,1,298,295,41,228,155,1,1,228,295,295,208,228,228]),
  ([15,3840,61440,69905,140018,559352,1000516],[8,75,75,1,75,437,228,75,295,41,235,218,216,218,586,218,228,295,218,1,296,155,155,228,299,41,295,1,1,228,228,295,208,228,155,295,41,228,295]),
  ([15,240,3840,127249,140018,279620,1017992],[101,8,75,75,75,13,295,41,228,75,109,1,113,295,619,228,611,218,235,218,593,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,240,3840,140018,279620,587912,987409],[101,8,75,73,295,41,228,75,75,1,109,295,620,228,113,1,612,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,61440,73489,139810,279796,559352,983040],[75,218,1,75,9,295,41,228,75,341,218,235,359,621,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,359,622,359,228,295,295,216,228,138]),
  ([15,61440,69905,143138,279796,559352,983040],[75,75,1,218,8,295,41,228,75,341,1,623,218,235,41,295,228,233,298,218,1,295,208,228,228,1,348,295,218,218,228,218,218,228,295,295,159,228,138])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p41_check : checks 5 bank4 m3p41 = true := by decide +kernel

def m3p42 : List Tagged := [
  ([15,3840,127249,139810,279796,559352,983040],[8,75,75,75,13,295,41,228,75,341,218,235,218,623,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,228,359,624,359,228,295,295,296,228,138]),
  ([15,3840,69905,193058,279796,559352,983040],[8,75,1,75,75,295,41,228,75,341,218,621,218,235,295,218,218,228,218,1,1,295,208,228,228,1,352,41,295,228,359,298,359,228,295,295,159,228,138]),
  ([15,3840,61440,139810,279796,559352,987409],[8,75,75,539,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,604,1,298,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,3840,61440,69905,131072,279796,559352],[8,75,75,1,341,295,41,228,75,235,218,622,348,295,218,218,228,1,624,355,41,295,228,605,348,295,208,228,228,358,359,228,295]),
  ([15,240,73489,193058,279796,559240,983040],[426,218,1,75,75,295,41,228,75,341,218,573,359,596,228,621,138,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355]),
  ([15,240,61440,73489,131072,279796,559240],[427,75,218,1,341,295,41,228,75,597,218,574,625,228,622,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,240,127249,143138,279796,559240,983040],[428,75,75,218,8,295,41,228,75,341,1,598,218,575,228,623,138,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,626]),
  ([15,240,61440,69905,143138,279796,1017992],[430,75,75,1,218,8,295,41,228,75,600,1,614,218,577,228,138,1,626,218,235,41,295,228,298,218,1,295,208,228,228,295,218,218,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p42_check : checks 5 bank4 m3p42 = true := by decide +kernel

def m3p43 : List Tagged := [
  ([15,240,3840,127249,131072,279796,559240],[431,8,75,75,341,295,41,228,75,578,1,601,627,228,624,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,240,3840,127249,139810,279796,1017992],[432,8,75,75,75,13,295,41,228,75,579,1,602,359,619,228,138,218,235,218,626,295,218,218,228,1,1,1,295,228,228,295,41,228,359,228,295]),
  ([15,240,3840,139810,279796,587912,987409],[434,8,75,73,295,41,228,75,75,1,581,359,620,228,604,1,138,218,348,295,218,218,228,218,218,295,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,3840,69905,131072,279796,587912],[435,8,75,1,341,295,41,228,75,582,1,615,628,228,605,218,232,348,295,218,218,228,348,295,208,228,228,358,359,228,295]),
  ([15,3840,61440,69905,131312,279796,559240],[8,75,75,1,341,295,41,228,75,235,218,625,348,295,218,218,228,1,627,355,41,295,228,628,1,348,295,208,228,295,138,228,359,228,295]),
  ([15,240,73489,193058,279620,559352,983040],[439,218,1,75,75,295,41,228,75,341,218,583,155,155,295,621,159,218,1,295,218,218,228,218,218,41,295,228,359,298,359,228,295,295,216,228,355]),
  ([15,240,61440,73489,131072,279620,559352],[440,75,218,1,341,295,41,228,75,155,218,584,629,295,622,218,235,355,41,295,228,232,348,295,218,218,228,358,359,228,295]),
  ([15,240,127249,143138,279620,559352,983040],[441,75,75,218,8,295,41,228,75,341,1,155,218,585,295,623,159,218,1,1,295,228,228,1,298,295,218,218,228,218,218,228,295,295,296,228,613])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p43_check : checks 5 bank4 m3p43 = true := by decide +kernel

def m3p44 : List Tagged := [
  ([15,240,61440,69905,143138,559352,1000516],[442,75,75,1,218,8,228,75,295,41,155,1,616,218,586,295,159,1,296,218,235,228,299,41,295,218,1,228,228,295,208,218,228,295,218,228,295]),
  ([15,240,3840,127249,131072,279620,559352],[444,8,75,75,341,295,41,228,75,588,1,155,630,295,624,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,240,3840,69905,193058,559352,1000516],[446,8,75,1,75,75,228,75,295,41,590,1,617,155,155,295,159,218,216,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([15,3840,61440,69905,131312,279620,559352],[8,75,75,1,341,295,41,228,75,235,218,629,348,295,218,218,228,1,630,155,41,295,228,610,1,348,208,228,228,295,358,228,155,228,295]),
  ([15,240,73489,196386,279620,559240,983040],[101,75,1,75,75,295,41,228,75,341,1,88,88,88,295,138,228,155,138,1,1,295,208,1,228,1,348,41,295,359,228,298,359,295,295,631,228,355]),
  ([15,240,65280,73489,131072,279620,559240],[101,75,75,1,341,295,41,228,75,88,1,88,632,295,138,228,155,1,235,348,41,295,298,228,348,295,208,1,228,358,359,295]),
  ([15,240,65280,73489,139810,559240,1000516],[101,75,75,1,75,9,228,75,295,41,88,1,88,88,101,228,155,295,138,1,235,359,631,298,228,41,295,1,1,1,228,295,208,359,295,41,228,295]),
  ([15,240,65280,73489,139810,279620,1017992],[101,75,75,1,75,9,295,41,228,75,88,1,88,88,101,295,138,228,155,1,235,359,355,41,295,298,228,1,1,295,208,1,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p44_check : checks 5 bank4 m3p44 = true := by decide +kernel

def m3p45 : List Tagged := [
  ([15,240,130833,143138,279620,559240,983040],[101,75,75,75,8,295,41,228,75,341,1,88,88,88,295,138,228,155,138,1,1,1,295,1,228,1,298,295,41,359,228,235,359,295,295,296,228,633]),
  ([15,240,65280,69905,143138,559240,1000516],[101,75,75,1,75,8,228,75,295,41,88,1,88,88,88,228,155,295,138,1,296,359,235,298,228,41,295,1,1,228,295,208,359,228,295,41,228,295]),
  ([15,240,65280,69905,143138,279620,1017992],[101,75,75,1,75,8,295,41,228,75,88,1,88,88,88,295,138,228,155,1,633,359,235,41,295,298,228,1,1,208,228,228,295,41,61,228,228,295]),
  ([15,240,3840,130833,131072,279620,559240],[101,8,75,75,341,295,41,228,75,88,1,88,634,295,138,228,155,348,295,208,61,228,348,1,295,1,228,358,359,295]),
  ([15,240,3840,130833,139810,279620,1017992],[101,8,75,75,75,9,295,41,228,75,88,1,88,88,101,295,138,228,155,359,633,295,208,341,228,1,1,1,295,1,228,41,228,359,228,295]),
  ([15,240,3840,69905,196386,559240,1000516],[101,8,75,1,75,75,228,75,295,41,88,1,88,88,88,228,155,295,138,1,631,61,228,295,208,1,1,228,295,208,359,228,41,295,228,295]),
  ([15,3840,65280,69905,131312,279620,559240],[8,75,75,1,101,295,41,228,75,1,632,88,295,208,61,228,1,634,88,41,295,298,228,1,88,208,228,295,138,228,155,295]),
  ([15,240,73489,130833,131072,279620,559240],[101,75,8,75,75,341,295,41,228,75,155,88,155,88,635,295,138,228,155,348,295,208,61,228,348,41,295,298,228,358,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p45_check : checks 5 bank4 m3p45 = true := by decide +kernel

def m3p46 : List Tagged := [
  ([15,240,73489,131072,193058,279620,559240],[101,218,1,341,75,75,295,41,228,75,218,88,636,88,155,295,138,228,155,352,218,1,295,218,218,228,637,355,41,295,228,61,295]),
  ([15,240,73489,193058,279620,838860,983040],[101,218,1,75,75,295,58,228,75,341,218,88,88,155,295,138,228,155,138,218,1,295,218,1,228,218,218,359,295,228,359,298,359,295,638,228,355]),
  ([15,240,73489,193058,279620,559240,1000516],[101,218,1,75,75,75,58,228,75,75,341,218,88,88,155,88,138,228,155,88,138,218,1,1,218,218,228,1,218,359,298,228,359,639,359,638,228,355]),
  ([240,16399,73489,139810,279620,559240,983040],[101,218,88,88,101,41,138,228,155,138,218,1,75,9,75,41,228,75,298,218,1,1,218,218,228,218,218,41,359,640,359,641,41,216,228,236]),
  ([15,16624,73489,139810,279620,559240,983040],[101,218,1,75,9,75,41,228,75,341,218,88,88,101,41,138,228,155,138,218,1,1,218,218,228,218,218,41,359,642,359,643,41,216,228,236]),
  ([15,240,89873,139810,279620,559240,983040],[101,218,1,75,9,75,41,228,75,341,218,88,88,101,41,138,228,155,138,218,1,1,218,218,228,218,218,41,359,644,359,645,41,216,228,236]),
  ([15,240,73489,156194,279620,559240,983040],[101,218,1,75,9,75,41,228,75,341,218,88,88,101,41,138,228,155,138,218,1,1,218,218,228,218,218,41,41,359,298,359,646,41,216,228,236]),
  ([15,240,73489,139810,279620,575624,983040],[101,218,1,75,9,295,41,228,75,341,218,88,88,101,295,138,228,155,138,218,1,295,218,218,228,218,218,41,359,647,359,228,295,295,299,228,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p46_check : checks 5 bank4 m3p46 = true := by decide +kernel

def m3p47 : List Tagged := [
  ([15,240,16384,73489,131072,279620,559240],[101,640,218,1,341,75,41,228,75,642,218,88,648,41,138,228,155,644,639,647,348,1,218,218,228,358,359,649]),
  ([15,240,16384,73489,139810,838860,983040],[101,641,218,1,75,9,228,75,341,643,218,88,88,101,228,155,138,645,646,298,218,1,1,228,218,218,41,649,359,228,216]),
  ([15,240,73489,131072,279620,559240,587912],[101,218,1,341,295,41,8,75,8,75,218,88,650,295,138,88,155,88,155,348,295,218,218,235,218,235,358,359,359,295,41,295]),
  ([15,240,73489,139810,279620,587912,1017992],[101,218,1,75,9,295,41,8,75,8,75,218,88,88,101,295,138,88,155,88,155,218,1,295,218,218,235,218,218,41,359,359,232,359,41,295,295,295,298,298]),
  ([240,61440,73489,131072,131087,279620,559240],[155,218,88,651,101,295,138,228,155,218,235,652,75,41,295,228,232,653,218,1,295,218,218,228,654,655,295,41,228,75,295]),
  ([15,61440,73489,131312,279620,559240],[75,495,75,218,218,75,1,1,8,101,101,656,295,295,75,41,41,58,228,228,8,75,61,75,218,218,298,235,235,635,155,155,657,41,41,648,295,295,298,228,228,298,232,232,650,218,155,218,88,88,658,295,295,1,218,208,218,218,61,218,228,228,235,295,295,88,138,659,138,228,228,88,155,660,155,295,661,295]),
  ([15,61440,73489,131072,131312,279620,559240],[75,218,1,651,101,295,41,228,75,218,235,662,155,41,295,228,232,663,218,88,295,218,218,228,664,665,295,138,228,155,295]),
  ([15,240,61440,73489,131312,279620,559240],[452,75,218,1,341,295,41,228,75,607,218,592,295,625,228,629,218,235,355,41,295,228,232,218,348,295,218,218,228,295,358,228,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p47_check : checks 5 bank4 m3p47 = true := by decide +kernel

def m3p48 : List Tagged := [
  ([15,240,73489,131072,192512,279620,559240],[101,218,1,652,75,295,41,228,75,218,88,662,155,295,138,228,155,352,218,235,295,218,218,228,666,355,41,295,228,232,295]),
  ([15,240,61440,131072,204561,279620,559240],[101,75,653,218,1,295,41,228,75,155,663,218,88,295,138,228,155,352,218,235,41,295,228,232,667,668,295,218,218,228,295]),
  ([15,240,61440,73489,131072,410692,559240],[101,75,218,1,654,295,41,228,75,155,218,88,664,295,138,228,155,218,235,666,41,295,228,232,667,295,218,218,228,669,295]),
  ([15,240,61440,73489,131072,279620,690312],[101,75,218,1,655,295,41,228,75,155,218,88,665,295,138,228,155,218,235,355,41,295,228,232,668,295,218,218,228,669,295]),
  ([15,240,61440,73489,131072,279620,838860],[101,75,218,1,341,295,58,228,75,155,218,88,661,295,138,228,155,218,235,355,649,295,228,298,348,295,218,1,228,358,359]),
  ([240,61440,73489,131087,279620,559240,983040],[155,218,88,101,295,138,228,155,138,218,235,75,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,75,75,359,295,295,216,228,236]),
  ([15,61440,73489,131312,279620,559240,983040],[75,218,1,101,295,41,228,75,58,218,235,155,41,295,228,232,298,218,88,295,218,218,228,218,218,295,138,228,155,88,359,295,295,216,228,236]),
  ([15,240,73489,192512,279620,559240,983040],[101,218,1,75,295,41,228,75,58,218,88,155,295,138,228,155,138,218,235,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p48_check : checks 5 bank4 m3p48 = true := by decide +kernel

def m3p49 : List Tagged := [
  ([15,61440,73489,131312,139810,279620,559240],[75,218,1,101,75,9,295,41,228,75,218,235,155,298,636,41,295,228,232,218,88,218,1,295,218,218,228,88,101,295,138,228,155,41,61,295]),
  ([15,240,61440,73489,139810,410692,559240],[101,75,218,1,75,9,295,41,228,75,155,218,88,88,101,295,138,228,155,218,235,298,637,41,295,228,232,218,1,295,218,218,228,295,41,61,295]),
  ([15,240,61440,73489,139810,279620,690312],[101,75,218,1,75,9,295,41,228,75,155,218,88,88,101,295,138,228,155,218,235,359,355,41,295,228,232,218,1,295,218,218,228,41,228,359,295]),
  ([15,240,61440,73489,139810,838860,1000516],[101,75,218,1,75,9,228,75,295,341,155,218,88,88,101,228,155,295,138,218,235,359,638,228,298,341,295,218,1,1,228,295,218,359,295,359,228,295]),
  ([15,240,73489,127249,131072,279620,559240],[101,218,8,75,75,341,295,41,228,75,218,88,155,88,670,295,138,228,155,218,235,348,295,218,218,228,348,41,295,228,228,358,359,295]),
  ([15,61440,69905,73489,131312,279620,559240],[75,75,8,218,8,101,295,41,228,75,298,670,218,235,155,41,295,228,232,155,88,208,228,218,88,295,218,218,228,295,138,228,155,295]),
  ([15,240,73489,143138,279620,587912,983040],[101,75,1,75,8,295,41,228,75,341,1,88,88,88,295,138,228,155,138,1,1,295,208,1,228,1,348,295,41,359,228,232,359,228,295,295,299,228,298]),
  ([15,240,61440,73489,143138,559240,1000516],[101,75,75,1,75,8,228,75,295,41,155,1,88,88,88,228,155,295,138,1,296,359,631,228,299,41,295,1,1,1,228,295,208,359,228,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p49_check : checks 5 bank4 m3p49 = true := by decide +kernel

def m3p50 : List Tagged := [
  ([15,240,61440,73489,143138,279620,1017992],[101,75,75,1,75,8,295,41,228,75,155,1,88,88,88,295,138,228,155,1,633,359,355,41,295,228,298,1,1,295,208,1,228,295,41,61,228,228,295]),
  ([15,240,3840,73489,193058,559240,1000516],[101,8,75,1,75,75,228,75,295,41,88,1,88,88,155,228,155,295,138,359,631,61,228,295,208,1,1,1,228,295,208,228,359,41,295,228,295]),
  ([15,240,3840,73489,131072,279620,587912],[101,8,75,1,341,295,41,228,75,88,1,88,671,295,138,228,155,348,295,208,298,228,348,295,208,1,228,358,359,228,295]),
  ([15,3840,61440,73489,131312,279620,559240],[8,75,75,1,101,295,41,228,75,632,88,295,208,61,228,1,634,155,41,295,228,671,1,88,295,208,1,228,295,138,228,155,295]),
  ([15,240,143138,279620,559240,653721,983040],[101,218,8,295,41,228,75,298,75,341,218,88,295,138,228,155,1,88,138,295,218,218,228,218,1,218,218,295,1,295,295,299,228,672,1,298]),
  ([15,240,127249,131072,143138,279620,559240],[101,75,75,341,218,8,295,41,228,75,1,88,673,218,88,295,138,228,155,348,218,1,1,295,228,228,674,675,295,218,218,228,295]),
  ([15,240,127249,143138,279620,838860,983040],[101,75,75,218,8,295,58,228,75,341,1,88,218,88,295,138,228,155,138,218,1,1,295,228,228,1,298,295,218,359,228,218,218,295,676,228,677]),
  ([15,240,127249,143138,279620,559240,1000516],[101,75,75,218,8,75,58,228,75,75,341,1,88,218,88,88,138,228,155,88,138,218,1,1,298,228,228,1,298,359,218,218,228,235,218,676,228,677])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p50_check : checks 5 bank4 m3p50 = true := by decide +kernel

def m3p51 : List Tagged := [
  ([15,240,127249,143138,279620,1017992],[101,101,453,75,298,75,75,1,75,218,218,75,8,492,8,295,295,75,41,41,58,228,228,8,75,341,75,1,1,155,88,608,88,218,218,88,88,593,88,295,295,88,138,626,138,228,228,88,155,613,155,218,218,1,1,235,1,1,41,1,295,295,298,228,228,1,228,228,298,295,295,359,218,41,218,218,61,218,228,228,218,228,228,295,295,677,295]),
  ([15,240,127249,143138,279620,983040,1017992],[101,75,75,218,8,295,41,58,228,75,1,88,218,88,295,138,138,228,155,218,1,1,295,1,298,228,228,295,218,218,218,218,228,295,296,228,295]),
  ([15,240,127249,143138,279620,559240,1017992],[101,75,75,218,8,295,41,8,75,8,75,1,88,218,88,295,138,88,155,88,155,218,1,1,295,1,672,1,298,295,218,218,359,218,218,295,295,295]),
  ([15,240,69905,127249,143138,279620,1017992],[101,75,8,75,75,218,8,295,41,228,75,155,88,155,88,218,88,295,138,228,155,218,236,208,228,228,218,235,41,295,228,228,295,218,218,228,228,295]),
  ([15,240,61440,127249,143138,559240,1000516],[101,75,75,75,218,8,228,75,295,41,155,1,88,218,88,228,155,295,138,218,235,228,233,41,295,218,1,228,228,1,295,218,228,295,218,228,295]),
  ([15,240,61440,127249,143138,279620,1017992],[101,75,75,75,218,8,295,41,228,75,155,1,88,218,88,295,138,228,155,218,235,41,295,228,233,218,1,1,295,228,228,295,218,218,228,228,295]),
  ([15,240,69905,143138,196386,559240,1000516],[101,75,1,75,8,75,75,228,75,295,41,1,88,88,88,88,88,228,155,295,138,1,1,1,1,228,295,208,61,228,295,41,298,228,41,295,228,295]),
  ([15,240,69905,143138,196386,279620,1017992],[101,75,1,75,8,75,75,295,41,228,75,1,88,88,88,88,88,295,138,228,155,1,1,1,1,208,228,228,295,41,61,228,41,295,298,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p51_check : checks 5 bank4 m3p51 = true := by decide +kernel

def m3p52 : List Tagged := [
  ([240,16399,69905,143138,279620,559240,983040],[101,1,88,218,88,41,138,228,155,138,75,1,218,8,75,41,228,75,298,218,1,208,228,1,348,41,218,218,228,218,218,678,41,679,228,680]),
  ([15,16624,69905,143138,279620,559240,983040],[101,75,1,218,8,75,41,228,75,341,1,88,218,88,41,138,228,155,138,218,1,208,228,1,348,41,218,218,228,218,218,681,41,682,228,683]),
  ([15,240,86289,143138,279620,559240,983040],[101,75,1,218,8,75,41,228,75,341,1,88,218,88,41,138,228,155,138,218,1,1,298,228,1,298,41,218,218,228,218,218,684,41,296,228,685]),
  ([15,240,69905,159522,279620,559240,983040],[101,75,1,218,8,75,41,228,75,341,1,88,218,88,41,138,228,155,138,218,1,208,228,1,348,41,218,218,228,218,218,686,41,687,228,688]),
  ([15,240,69905,143138,279620,575624,983040],[101,75,1,218,8,295,41,228,75,341,1,88,218,88,295,138,228,155,138,218,1,208,228,1,348,295,218,218,228,218,218,228,295,295,299,228,298]),
  ([15,240,16384,69905,143138,838860,983040],[101,678,75,1,218,8,228,75,341,681,1,88,218,88,228,155,138,684,686,298,218,1,228,1,348,41,228,218,218,228,689]),
  ([15,240,16384,69905,143138,559240,1000516],[101,679,75,1,218,8,228,75,75,41,682,1,88,218,88,228,155,41,138,296,687,299,218,1,228,1,208,218,228,41,218,228,689]),
  ([15,240,16384,69905,143138,279620,1017992],[101,680,75,1,218,8,75,41,228,75,683,1,88,218,88,41,138,228,155,685,688,298,218,1,208,228,228,41,218,218,228,228,689])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p52_check : checks 5 bank4 m3p52 = true := by decide +kernel

def m3p53 : List Tagged := [
  ([15,240,143138,279620,587912,629145,983040],[101,218,8,295,41,228,75,58,75,341,218,88,295,138,228,155,1,88,138,295,218,218,228,218,1,218,218,228,295,295,295,299,1,228,228,298,1,348]),
  ([15,240,69905,143138,279620,587912,1017992],[101,75,1,218,8,295,41,8,75,8,75,1,88,218,88,295,138,88,155,88,155,218,1,208,1,672,1,348,295,218,218,359,218,218,41,295,295,295,298,298]),
  ([15,240,61440,143138,349525,838860,983040],[101,75,218,8,295,1,228,75,341,155,218,88,295,88,228,155,138,218,235,1,295,228,298,298,295,218,359,228,218,218,228,228,295,348,228,690]),
  ([15,240,61440,143138,349525,559240,1000516],[101,75,218,8,75,1,228,75,75,341,155,218,88,1,88,228,155,88,138,218,235,1,298,228,233,208,298,1,218,218,228,235,218,228,1,208,228,690]),
  ([15,240,61440,143138,279620,349525,1017992],[101,75,218,8,75,58,75,1,228,75,155,218,88,88,138,1,88,228,155,218,235,208,298,1,298,228,298,359,218,1,218,218,228,228,690,228,228]),
  ([15,240,61440,143138,559240,629145,1000516],[101,75,218,8,228,75,58,75,295,41,155,218,88,228,155,1,88,295,138,218,235,228,299,1,299,41,295,218,228,218,1,295,218,228,295,295,295]),
  ([15,240,61440,143138,279620,629145,1017992],[101,75,218,8,295,41,58,75,228,75,155,218,88,295,138,1,88,228,155,218,235,41,295,1,672,228,298,295,218,218,1,218,228,295,228,295,1,228]),
  ([15,240,61440,143138,559240,987409,1000516],[101,75,218,8,228,75,75,1,295,41,155,218,88,228,155,1,88,295,138,218,235,228,299,1,298,41,295,218,228,218,218,295,218,228,228,228,295,295,208])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p53_check : checks 5 bank4 m3p53 = true := by decide +kernel

def m3p54 : List Tagged := [
  ([15,240,61440,143138,279620,987409,1017992],[101,75,218,8,295,41,75,1,228,75,155,218,88,295,138,1,88,228,155,218,235,41,295,1,298,228,298,295,218,218,218,218,228,295,208,228,295,228,228]),
  ([15,61440,69905,131312,143138,279620,559240],[75,75,1,101,218,8,295,41,228,75,1,673,155,218,235,41,295,228,233,1,88,218,1,208,228,218,88,295,138,228,155,295,218,218,228,295]),
  ([15,240,61440,69905,143138,410692,559240],[101,75,75,1,218,8,295,41,228,75,155,1,88,218,88,295,138,228,155,1,674,218,235,41,295,228,233,218,1,208,228,295,218,218,228,295]),
  ([15,240,61440,69905,143138,279620,690312],[101,75,75,1,218,8,295,41,228,75,155,1,88,218,88,295,138,228,155,1,675,218,235,41,295,228,233,218,1,208,228,295,218,218,228,295]),
  ([15,240,61440,69905,143138,838860,1000516],[101,75,75,1,218,8,228,75,295,341,155,1,88,218,88,228,155,295,138,1,676,218,235,228,298,341,295,218,1,228,295,348,359,228,295,218,228,295]),
  ([15,240,61440,69905,143138,279620,1035468],[101,75,75,1,218,8,295,58,228,75,155,1,88,218,88,295,138,228,155,1,677,218,235,689,295,228,298,218,1,690,228,228,295,218,61,228]),
  ([15,240,61440,143138,559240,1000516,1004885],[101,75,218,8,228,75,75,58,75,1,155,218,88,228,155,88,138,1,88,218,235,228,299,208,298,1,298,218,228,235,218,1,218,228,691,228,228]),
  ([15,240,61440,69905,143138,1000516,1035468],[101,75,75,1,218,8,295,58,228,75,155,1,88,218,88,295,138,228,155,1,296,218,235,689,295,228,298,218,1,295,691,228,228,295,218,61,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p54_check : checks 5 bank4 m3p54 = true := by decide +kernel

def m3p55 : List Tagged := [
  ([15,240,61440,69905,143138,1000516,1017992],[101,75,75,1,218,8,295,41,228,75,155,1,88,218,88,295,138,228,155,1,296,218,235,41,295,228,298,218,1,295,208,228,228,295,218,218,228,228,295]),
  ([15,240,61440,143138,279620,1017992,1022361],[101,75,218,8,295,41,228,75,58,75,155,218,88,295,138,228,155,1,88,218,235,41,295,228,298,1,298,295,218,218,228,218,218,228,295,295,295]),
  ([15,240,127249,139810,143138,279620,1017992],[101,75,75,75,13,218,8,295,41,228,75,1,88,88,101,218,88,295,138,228,155,1,1,218,1,1,295,228,228,41,228,341,295,218,218,228,228,295]),
  ([15,240,143138,193058,279620,559240,987409],[101,218,8,75,75,295,41,228,75,75,1,218,88,88,155,295,138,228,155,1,88,218,235,295,218,218,228,218,218,41,295,228,61,1,1,295,295,208,228,228]),
  ([15,240,69905,143138,193058,559240,1000516],[101,75,1,218,8,75,75,228,75,295,41,1,88,218,88,88,155,228,155,295,138,218,1,1,1,228,295,208,218,235,218,228,295,218,228,61,41,295,228,295]),
  ([15,240,69905,143138,193058,279620,1017992],[101,75,1,218,8,75,75,295,41,228,75,1,88,218,88,88,155,295,138,228,155,218,1,1,1,208,228,228,218,235,295,218,218,228,41,295,228,298,228,295]),
  ([15,240,3840,127249,143138,279620,1017992],[101,8,75,75,75,8,295,41,228,75,88,1,88,88,88,295,138,228,155,1,633,295,208,341,228,1,1,1,295,228,228,295,41,61,228,228,295]),
  ([15,240,3840,131072,279620,559240,653721],[101,8,341,295,41,228,75,298,75,88,692,295,138,228,155,1,88,348,295,218,218,228,218,235,358,359,359,295,1,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p55_check : checks 5 bank4 m3p55 = true := by decide +kernel

def m3p56 : List Tagged := [
  ([15,240,3840,139810,279620,653721,1017992],[101,8,75,13,295,41,298,75,228,75,88,88,101,295,138,1,88,228,155,218,672,295,218,218,235,218,228,41,1,1,228,359,1,295,228,295,1,228]),
  ([240,3840,127249,131072,131087,279620,559240],[88,1,88,693,101,295,138,228,155,218,235,694,8,295,218,218,228,695,75,75,1,295,228,228,696,697,295,41,228,75,295]),
  ([15,3840,127249,131312,279620,559240],[8,493,8,75,298,75,75,1,75,101,101,698,295,295,75,41,41,58,228,228,8,75,61,75,218,1,218,235,634,235,88,88,699,295,295,235,218,208,218,218,61,218,228,228,235,1,155,1,88,88,700,1,41,1,295,295,298,228,228,1,228,228,692,295,295,88,138,701,138,228,228,88,155,702,155,295,703,295]),
  ([15,3840,127249,131072,131312,279620,559240],[8,75,75,693,101,295,41,228,75,218,235,704,88,295,218,218,228,705,1,88,1,295,228,228,706,707,295,138,228,155,295]),
  ([15,240,3840,127249,131312,279620,559240],[454,8,75,75,341,295,41,228,75,594,1,609,295,627,228,630,218,235,348,295,218,218,228,1,348,1,295,228,228,295,358,228,359,295]),
  ([15,240,127249,131072,134912,279620,559240],[101,75,75,694,8,295,41,228,75,1,88,704,88,295,138,228,155,348,218,235,1,295,228,228,708,709,295,218,218,228,295]),
  ([15,240,3840,131072,258321,279620,559240],[101,8,695,75,75,295,41,228,75,88,705,1,88,295,138,228,155,348,218,235,295,218,218,228,710,355,1,295,228,228,295]),
  ([15,240,3840,127249,131072,410692,559240],[101,8,75,75,696,295,41,228,75,88,1,88,706,295,138,228,155,218,235,708,295,218,218,228,710,1,295,228,228,711,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p56_check : checks 5 bank4 m3p56 = true := by decide +kernel

def m3p57 : List Tagged := [
  ([15,240,3840,127249,131072,279620,690312],[101,8,75,75,697,295,41,228,75,88,1,88,707,295,138,228,155,218,235,709,295,218,218,228,355,1,295,228,228,711,295]),
  ([15,240,3840,127249,131072,279620,838860],[101,8,75,75,341,295,58,228,75,88,1,88,703,295,138,228,155,218,235,348,295,218,61,228,348,1,295,228,228,358,359]),
  ([240,3840,127249,131087,279620,559240,983040],[88,1,88,101,295,138,228,155,138,218,235,8,295,218,218,228,218,75,75,1,295,228,228,1,298,295,41,228,75,75,359,295,295,296,228,712]),
  ([15,3840,127249,131312,279620,559240,983040],[8,75,75,101,295,41,228,75,58,218,235,88,295,218,218,228,218,1,88,1,295,228,228,1,298,295,138,228,155,88,359,295,295,296,228,713]),
  ([15,240,127249,134912,279620,559240,983040],[101,75,75,8,295,41,228,75,58,1,88,88,295,138,228,155,138,218,235,1,295,228,228,1,298,295,218,218,228,218,218,295,295,296,228,714]),
  ([15,240,3840,127249,131072,279620,1017992],[101,8,75,75,712,295,41,228,75,88,1,88,713,295,138,228,155,218,235,714,295,218,218,228,355,1,295,228,228,358,228,295]),
  ([15,3840,127249,131312,139810,279620,559240],[8,75,75,101,75,13,295,41,228,75,218,235,88,218,673,295,218,218,228,1,88,1,1,1,295,228,228,88,101,295,138,228,155,41,61,295]),
  ([15,240,3840,127249,139810,410692,559240],[101,8,75,75,75,13,295,41,228,75,88,1,88,88,101,295,138,228,155,218,235,218,674,295,218,218,228,1,1,1,295,228,228,295,41,61,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p57_check : checks 5 bank4 m3p57 = true := by decide +kernel

def m3p58 : List Tagged := [
  ([15,240,3840,127249,139810,279620,690312],[101,8,75,75,75,13,295,41,228,75,88,1,88,88,101,295,138,228,155,218,235,218,675,295,218,218,228,1,1,1,295,228,228,41,228,359,295]),
  ([15,240,3840,127249,139810,838860,1000516],[101,8,75,75,75,13,228,75,295,341,88,1,88,88,101,228,155,295,138,218,235,218,676,61,228,295,218,1,1,228,228,1,295,359,295,359,228,295]),
  ([15,240,3840,127249,139810,279620,1035468],[101,8,75,75,75,13,295,58,228,75,88,1,88,88,101,295,138,228,155,218,235,218,677,295,218,341,228,1,1,1,295,228,228,358,228,359]),
  ([15,3840,69905,127249,131312,279620,559240],[8,75,8,75,75,101,295,41,228,75,218,670,218,235,88,295,218,218,228,155,88,208,228,155,88,41,295,228,228,295,138,228,155,295]),
  ([15,240,3840,127249,193058,559240,1000516],[101,8,75,75,75,75,228,75,295,41,88,1,88,88,155,228,155,295,138,218,235,218,235,218,228,295,218,1,1,228,228,1,295,228,359,41,295,228,295]),
  ([15,240,3840,127249,131072,279620,587912],[101,8,75,75,341,295,41,228,75,88,1,88,715,295,138,228,155,218,235,348,295,218,218,228,348,1,295,228,228,358,359,228,295]),
  ([15,240,3840,127249,139810,587912,1000516],[101,8,75,75,75,13,228,75,295,41,88,1,88,88,101,228,155,295,138,218,235,218,233,218,228,295,218,1,1,228,228,1,295,228,359,295,41,228,295]),
  ([15,3840,61440,127249,131312,279620,559240],[8,75,75,75,101,295,41,228,75,235,218,235,88,295,218,218,228,155,41,295,228,715,1,88,1,295,228,228,295,138,228,155,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p58_check : checks 5 bank4 m3p58 = true := by decide +kernel

def m3p59 : List Tagged := [
  ([15,240,3840,193058,349525,838860,983040],[101,8,75,75,295,1,228,75,341,88,88,155,295,88,228,155,138,218,235,295,218,61,228,218,1,295,228,359,298,359,228,228,295,352,228,355]),
  ([15,240,3840,193058,349525,559240,1000516],[101,8,75,75,75,1,228,75,75,341,88,88,155,1,88,228,155,88,138,218,235,1,218,218,228,235,218,1,1,228,359,208,359,228,1,208,228,355]),
  ([15,240,3840,193058,559240,629145,1000516],[101,8,75,75,228,75,58,75,295,41,88,88,155,228,155,1,88,295,138,218,235,218,228,218,235,295,218,228,359,1,1,41,295,228,295,295,295]),
  ([15,240,3840,193058,559240,987409,1000516],[101,8,75,75,228,75,75,1,295,41,88,88,155,228,155,1,88,295,138,218,235,218,228,218,218,295,218,228,359,1,1,41,295,228,228,228,295,295,208]),
  ([15,240,3840,193058,279620,987409,1017992],[101,8,75,75,295,41,75,1,228,75,88,88,155,295,138,1,88,228,155,218,235,295,218,218,218,218,228,41,295,1,1,228,359,295,208,228,295,228,228]),
  ([15,3840,69905,131312,193058,279620,559240],[8,75,1,101,75,75,295,41,228,75,218,636,88,218,235,295,218,218,228,1,88,1,1,208,228,88,155,295,138,228,155,41,295,228,61,295]),
  ([15,240,3840,69905,193058,410692,559240],[101,8,75,1,75,75,295,41,228,75,88,1,88,88,155,295,138,228,155,218,637,218,235,295,218,218,228,1,1,208,228,41,295,228,61,295]),
  ([15,240,3840,69905,193058,838860,1000516],[101,8,75,1,75,75,228,75,295,341,88,1,88,88,155,228,155,295,138,218,638,218,235,61,228,295,218,1,1,228,295,352,228,359,716,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p59_check : checks 5 bank4 m3p59 = true := by decide +kernel

def m3p60 : List Tagged := [
  ([15,240,3840,193058,559240,1000516,1004885],[101,8,75,75,228,75,75,58,75,1,88,88,155,228,155,88,138,1,88,218,235,218,228,235,218,1,218,228,359,208,359,1,1,228,717,228,228]),
  ([15,240,3840,69905,147456,559240,1000516],[101,8,75,1,718,228,75,75,41,88,1,88,719,228,155,41,138,218,216,720,218,228,41,218,296,228,1,208,359,228,721]),
  ([15,240,3840,69905,193058,1000516,1035468],[101,8,75,1,75,75,295,58,228,75,88,1,88,88,155,295,138,228,155,218,216,218,235,295,218,61,228,1,1,295,717,228,228,721,295,228,359]),
  ([15,240,3840,69905,193058,1000516,1017992],[101,8,75,1,75,75,295,41,228,75,88,1,88,88,155,295,138,228,155,218,216,218,235,295,218,218,228,1,1,295,208,228,228,41,295,228,359,228,295]),
  ([15,240,3840,69905,147456,279620,559240],[101,8,75,1,341,75,41,228,75,88,1,88,722,41,138,228,155,218,639,348,41,218,218,228,348,208,228,41,298,359,716]),
  ([15,240,3840,69905,193058,587912,1000516],[101,8,75,1,75,75,228,75,295,41,88,1,88,88,155,228,155,295,138,218,232,218,235,218,228,295,218,1,1,228,228,295,208,228,359,41,295,228,295]),
  ([240,3840,16399,139810,279620,559240,987409],[88,101,88,101,41,138,228,155,1,88,8,218,348,41,218,218,228,218,218,75,554,75,41,228,75,75,1,41,359,1,1,723,1,208,228,228]),
  ([240,3840,16399,69905,131072,279620,559240],[88,101,1,88,724,41,138,228,155,8,218,640,348,41,218,218,228,75,1,341,75,41,228,75,348,208,228,358,359,725])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p60_check : checks 5 bank4 m3p60 = true := by decide +kernel

def m3p61 : List Tagged := [
  ([240,3840,16399,69905,139810,838860,983040],[88,101,1,88,88,101,228,155,138,8,218,641,218,678,41,228,218,295,1,295,555,228,295,298,1,228,1,723,41,725,359,228,726]),
  ([240,3840,16399,69905,139810,559240,1000516],[88,101,1,88,88,101,228,155,41,138,8,218,216,218,679,218,228,41,218,75,1,75,556,228,75,75,41,1,228,1,208,359,41,41,228,726]),
  ([240,3840,16399,69905,139810,279620,1017992],[88,101,1,88,88,101,41,138,228,155,8,218,236,218,680,41,218,218,228,75,1,75,557,75,41,228,75,1,208,228,228,41,228,359,228,726]),
  ([15,3840,16624,139810,279620,559240,987409],[8,101,75,544,75,41,228,75,75,1,88,218,348,41,218,218,228,218,218,88,101,41,138,228,155,1,88,41,359,1,1,727,1,208,228,228]),
  ([15,3840,16624,69905,131072,279620,559240],[8,101,75,1,341,75,41,228,75,88,218,642,348,41,218,218,228,1,88,722,41,138,228,155,348,208,228,358,359,728]),
  ([15,3840,16624,69905,139810,838860,983040],[8,101,75,1,75,545,228,75,341,88,218,643,218,681,41,228,218,295,88,295,101,228,295,138,1,228,1,727,41,728,359,228,729]),
  ([15,3840,16624,69905,139810,559240,1000516],[8,101,75,1,75,546,228,75,75,41,88,218,216,218,682,218,228,41,218,1,88,88,101,228,155,41,138,1,228,1,208,359,41,41,228,729]),
  ([15,3840,16624,69905,139810,279620,1017992],[8,101,75,1,75,547,75,41,228,75,88,218,236,218,683,41,218,218,228,1,88,88,101,41,138,228,155,1,208,228,228,41,228,359,228,729])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p61_check : checks 5 bank4 m3p61 = true := by decide +kernel

def m3p62 : List Tagged := [
  ([15,240,20224,139810,279620,559240,987409],[101,8,75,548,75,41,228,75,75,1,88,88,101,41,138,228,155,1,88,218,348,41,218,218,228,218,218,41,359,1,1,730,1,208,228,228]),
  ([15,240,20224,69905,131072,279620,559240],[101,8,75,1,341,75,41,228,75,88,1,88,731,41,138,228,155,218,644,348,41,218,218,228,348,208,228,358,359,732]),
  ([15,240,20224,69905,139810,838860,983040],[101,8,75,1,75,549,228,75,341,88,1,88,88,101,228,155,138,295,645,295,686,41,228,218,1,228,1,730,41,732,359,228,733]),
  ([15,240,20224,69905,139810,559240,1000516],[101,8,75,1,75,550,228,75,75,41,88,1,88,88,101,228,155,41,138,218,216,218,687,218,228,41,218,1,228,1,208,359,41,41,228,733]),
  ([15,240,20224,69905,139810,279620,1017992],[101,8,75,1,75,551,75,41,228,75,88,1,88,88,101,41,138,228,155,218,236,218,688,41,218,218,228,1,208,228,228,41,228,359,228,733]),
  ([15,240,3840,86289,131072,279620,559240],[101,8,75,1,341,75,41,228,75,88,1,88,734,41,138,228,155,218,644,348,41,218,218,228,348,1,298,228,358,359,735]),
  ([15,240,3840,86289,139810,838860,983040],[101,8,295,1,75,552,228,75,341,88,295,88,88,101,228,155,138,295,645,218,684,41,228,218,1,228,228,295,298,41,735,359,228,296]),
  ([15,240,3840,86289,139810,279620,1017992],[101,8,75,1,75,553,75,41,228,75,88,1,88,88,101,41,138,228,155,218,236,218,685,41,218,218,228,1,1,298,228,228,41,228,359,228,296])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p62_check : checks 5 bank4 m3p62 = true := by decide +kernel

def m3p63 : List Tagged := [
  ([15,240,3840,156194,279620,559240,987409],[101,8,75,554,75,41,228,75,75,1,88,88,101,41,138,228,155,1,88,218,348,41,218,218,228,218,218,41,41,359,1,1,736,1,208,228,228]),
  ([15,240,3840,69905,156194,838860,983040],[101,8,75,1,295,555,228,75,341,88,1,88,295,101,228,155,138,218,646,295,686,41,228,218,1,228,1,736,228,295,295,359,228,737]),
  ([15,240,3840,69905,156194,559240,1000516],[101,8,75,1,75,556,228,75,75,41,88,1,88,88,101,228,155,41,138,218,216,218,687,218,228,41,218,1,228,1,208,359,41,41,228,737]),
  ([15,240,3840,69905,156194,279620,1017992],[101,8,75,1,75,557,75,41,228,75,88,1,88,88,101,41,138,228,155,218,236,218,688,41,218,218,228,1,208,228,228,41,41,228,359,228,737]),
  ([15,240,3840,139810,279620,575624,987409],[101,8,75,558,295,41,228,75,75,1,88,88,101,295,138,228,155,1,88,218,348,295,218,218,228,218,218,41,359,1,1,228,295,295,208,228,228]),
  ([15,240,3840,69905,131072,279620,575624],[101,8,75,1,341,295,41,228,75,88,1,88,738,295,138,228,155,218,647,348,295,218,218,228,348,208,228,358,359,228,295]),
  ([15,240,3840,16384,139810,838860,987409],[101,8,723,75,559,228,75,75,1,88,727,88,101,228,155,1,88,730,218,348,41,228,218,218,736,298,41,1,1,228,228]),
  ([15,3840,16384,69905,131312,279620,559240],[8,724,75,1,101,75,41,228,75,731,218,648,88,41,218,218,228,734,722,738,1,88,208,228,41,138,228,155,739])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p63_check : checks 5 bank4 m3p63 = true := by decide +kernel

def m3p64 : List Tagged := [
  ([15,240,3840,16384,69905,131072,838860],[101,8,725,75,1,341,228,75,88,728,1,88,739,228,155,732,218,649,348,41,228,735,716,348,228,359]),
  ([15,240,3840,16384,69905,139810,1035468],[101,8,726,75,1,75,560,228,75,88,729,1,88,88,101,228,155,733,218,216,218,689,41,228,296,737,1,228,228,228,41]),
  ([15,240,3840,131072,279620,349525,587912],[101,8,341,75,58,75,1,228,75,88,740,88,138,1,88,228,155,348,235,218,1,218,218,228,358,348,359,228,298,228,228]),
  ([15,240,3840,139810,349525,587912,1000516],[101,8,75,73,75,1,228,75,75,341,88,88,101,1,88,228,155,88,138,218,233,1,218,218,228,235,218,1,228,359,208,359,228,228,1,208,228,298]),
  ([15,240,3840,139810,279620,587912,1004885],[101,8,75,73,75,58,228,75,75,1,88,88,101,88,138,228,155,1,88,218,348,235,218,218,228,1,218,358,228,359,1,1,228,298,228,228]),
  ([15,240,3840,131072,279620,587912,653721],[101,8,341,295,41,228,75,58,75,88,741,295,138,228,155,1,88,348,295,218,218,228,218,235,358,359,359,228,295,1,295]),
  ([15,240,3840,131072,279620,587912,987409],[101,8,742,295,41,228,75,75,1,88,743,295,138,228,155,1,88,348,295,218,218,228,218,218,358,359,228,295,295,208,228,228]),
  ([240,3840,69905,131072,131087,279620,587912],[88,1,88,744,101,295,138,228,155,218,232,745,8,295,218,218,228,746,75,1,208,228,228,747,748,295,41,228,75,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p64_check : checks 5 bank4 m3p64 = true := by decide +kernel

def m3p65 : List Tagged := [
  ([15,3840,69905,131312,279620,587912],[8,494,8,75,524,75,1,1,8,101,101,749,295,295,75,41,41,58,228,228,8,75,61,75,218,1,218,232,671,232,88,88,750,295,295,235,218,208,218,218,298,218,228,228,235,1,155,1,88,88,751,208,208,740,228,228,1,228,228,741,295,295,88,138,752,138,228,228,88,155,753,155,228,228,41,295,298,295]),
  ([15,3840,69905,131072,131312,279620,587912],[8,75,1,744,101,295,41,228,75,218,232,754,88,295,218,218,228,755,1,88,208,228,228,756,757,295,138,228,155,228,295]),
  ([15,240,3840,69905,131312,279620,587912],[455,8,75,1,341,295,41,228,75,595,1,618,295,628,228,610,218,232,348,295,218,218,228,1,348,208,228,228,295,358,228,359,228,295]),
  ([15,240,69905,131072,134912,279620,587912],[101,75,1,745,8,295,41,228,75,1,88,754,88,295,138,228,155,348,218,232,208,228,228,758,759,295,218,218,228,228,295]),
  ([15,240,3840,131072,200977,279620,587912],[101,8,746,75,1,295,41,228,75,88,755,1,88,295,138,228,155,348,218,232,295,218,218,228,760,352,208,228,228,228,295]),
  ([15,240,3840,69905,131072,410692,587912],[101,8,75,1,747,295,41,228,75,88,1,88,756,295,138,228,155,218,232,758,295,218,218,228,760,208,228,228,761,228,295]),
  ([15,240,3840,69905,131072,279620,718984],[101,8,75,1,748,295,41,228,75,88,1,88,757,295,138,228,155,218,232,759,295,218,218,228,352,208,228,228,761,228,295]),
  ([240,3840,69905,131087,279620,587912,983040],[88,1,88,101,295,138,228,155,138,218,232,8,295,218,218,228,218,75,1,208,228,228,1,742,295,41,228,75,75,359,228,295,295,299,228,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p65_check : checks 5 bank4 m3p65 = true := by decide +kernel

def m3p66 : List Tagged := [
  ([15,3840,69905,131312,279620,587912,983040],[8,75,1,101,295,41,228,75,58,218,232,88,295,218,218,228,218,1,88,208,228,228,1,743,295,138,228,155,88,359,228,295,295,299,228,298]),
  ([15,240,69905,134912,279620,587912,983040],[101,75,1,8,295,41,228,75,58,1,88,88,295,138,228,155,138,218,232,208,228,228,1,348,295,218,218,228,218,218,228,295,295,299,228,298]),
  ([15,3840,69905,131312,139810,279620,587912],[8,75,1,101,75,73,295,41,228,75,218,232,88,218,233,295,218,218,228,1,88,1,208,228,228,88,101,295,138,228,155,41,228,61,228,295]),
  ([15,240,3840,139810,200977,279620,587912],[101,8,75,73,75,1,295,41,228,75,88,88,101,1,88,295,138,228,155,218,348,218,232,295,218,218,228,1,1,41,228,61,208,228,228,228,295]),
  ([15,240,3840,69905,139810,410692,587912],[101,8,75,1,75,73,295,41,228,75,88,1,88,88,101,295,138,228,155,218,232,218,233,295,218,218,228,1,208,228,228,295,41,228,61,228,295]),
  ([15,240,3840,131072,279620,587912,629145],[101,8,341,295,41,228,75,58,75,88,762,295,138,228,155,1,88,348,295,218,218,228,218,235,358,359,359,228,295,295,1,228]),
  ([15,240,3840,139810,279620,587912,1022361],[101,8,75,561,295,41,228,75,341,75,88,88,101,295,138,228,155,1,88,218,348,295,218,218,228,218,218,41,228,359,1,1,228,295,295,295,1,228]),
  ([15,3840,69905,131312,279620,559240,587912],[8,75,1,101,295,41,8,75,8,75,218,650,88,295,218,218,235,218,235,1,88,208,762,1,692,295,138,88,155,88,155,295,41,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p66_check : checks 5 bank4 m3p66 = true := by decide +kernel

def m3p67 : List Tagged := [
  ([15,3840,61440,69905,131312,279620,587912],[8,75,75,1,101,295,41,228,75,235,218,232,88,295,218,218,228,1,715,155,41,295,1,88,208,228,228,295,138,228,155,228,295]),
  ([240,3840,61440,131087,279620,559240,987409],[88,155,101,295,138,228,155,1,88,235,8,295,218,218,228,218,218,75,41,295,228,742,1,298,295,41,228,75,75,1,295,295,208,228,228]),
  ([15,3840,61440,131312,279620,559240,987409],[8,75,101,295,41,228,75,75,1,235,88,295,218,218,228,218,218,155,41,295,228,743,1,298,295,138,228,155,1,88,295,295,208,228,228]),
  ([15,240,3840,61440,139810,838860,1004885],[101,8,75,75,562,228,75,295,1,88,155,88,101,228,155,295,88,235,218,348,61,228,295,218,359,352,228,298,1,295,359,295,1,228,228]),
  ([3840,61440,69905,131087,131312,279620,559240],[235,218,651,8,88,295,218,218,228,1,693,75,155,41,295,228,744,75,1,1,88,208,228,75,101,295,41,228,75,295,138,228,155,295]),
  ([240,61440,69905,131087,134912,279620,559240],[155,1,88,101,88,295,138,228,155,1,694,75,235,41,295,228,745,75,1,218,653,208,228,218,8,295,41,228,75,295,218,218,228,295]),
  ([240,3840,69905,131087,192512,279620,559240],[88,1,88,101,155,295,138,228,155,218,652,8,235,295,218,218,228,75,1,1,695,208,228,75,75,295,41,228,75,41,295,228,748,295]),
  ([240,3840,61440,131087,200977,279620,559240],[88,155,101,1,88,295,138,228,155,235,8,218,653,295,218,218,228,75,1,695,41,295,228,746,75,1,295,41,228,75,208,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p67_check : checks 5 bank4 m3p67 = true := by decide +kernel

def m3p68 : List Tagged := [
  ([240,3840,61440,69905,131087,410692,559240],[88,155,1,88,101,295,138,228,155,235,218,654,8,295,218,218,228,1,696,75,41,295,228,747,75,1,208,228,295,41,228,75,295]),
  ([240,3840,61440,69905,131087,279620,690312],[88,155,1,88,101,295,138,228,155,235,218,655,8,295,218,218,228,1,697,75,41,295,228,748,75,1,208,228,295,41,228,75,295]),
  ([3840,61440,69905,131312,131327,279620,559240],[235,218,656,763,8,295,218,218,228,1,698,764,75,41,295,228,749,1,765,75,1,208,228,295,766,228,767,295,41,228,75,295]),
  ([15,61440,69905,131312,135152,279620,559240],[75,75,1,763,8,295,41,228,75,1,699,768,235,41,295,228,750,1,88,218,658,208,228,295,769,228,770,295,218,218,228,295]),
  ([15,3840,69905,131312,192752,279620,559240],[8,75,1,764,75,295,41,228,75,218,657,768,235,295,218,218,228,1,352,1,700,208,228,295,771,228,155,41,295,228,753,295]),
  ([15,3840,61440,131312,201201,279620,559240],[8,75,765,75,1,295,41,228,75,235,88,218,658,295,218,218,228,352,1,700,41,295,228,751,295,772,228,773,295,208,228,228,295]),
  ([15,3840,61440,131312,279620,349525,559240],[8,75,101,75,58,75,1,228,75,235,88,235,218,1,218,218,228,155,208,298,1,298,228,740,88,138,1,88,228,155,774,228]),
  ([15,3840,61440,131312,279620,559240,629145],[8,75,101,295,41,228,75,58,75,235,88,295,218,218,228,218,235,155,41,295,228,762,1,692,295,138,228,155,1,88,295,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p68_check : checks 5 bank4 m3p68 = true := by decide +kernel

def m3p69 : List Tagged := [
  ([15,3840,61440,69905,131312,410868,559240],[8,75,75,1,766,295,41,228,75,235,218,659,769,295,218,218,228,1,701,771,41,295,228,752,1,772,295,208,228,228,775,228,295]),
  ([15,3840,61440,69905,131312,279620,690424],[8,75,75,1,767,295,41,228,75,235,218,660,770,295,218,218,228,1,702,155,41,295,228,753,1,773,208,228,228,295,775,228,295]),
  ([15,3840,61440,69905,131312,279620,838860],[8,75,75,1,101,295,58,228,75,235,218,661,88,295,218,61,228,1,703,155,739,295,228,298,1,88,774,228,295,138,228,155]),
  ([15,61440,69905,131312,134912,279620,559240],[75,75,1,101,8,295,41,228,75,1,704,155,235,41,295,228,754,1,88,218,663,208,228,218,88,295,138,228,155,295,218,218,228,295]),
  ([15,3840,69905,131312,192512,279620,559240],[8,75,1,101,75,295,41,228,75,218,662,88,235,295,218,218,228,1,88,1,705,208,228,88,155,295,138,228,155,41,295,228,757,295]),
  ([15,3840,61440,131312,200977,279620,559240],[8,75,101,75,1,295,41,228,75,235,88,218,663,295,218,218,228,155,1,705,41,295,228,755,1,88,295,138,228,155,208,228,295]),
  ([15,3840,61440,69905,131312,410692,559240],[8,75,75,1,101,295,41,228,75,235,218,664,88,295,218,218,228,1,706,155,41,295,228,756,1,88,208,228,295,138,228,155,295]),
  ([15,3840,61440,69905,131312,279620,690312],[8,75,75,1,101,295,41,228,75,235,218,665,88,295,218,218,228,1,707,155,41,295,228,757,1,88,208,228,295,138,228,155,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p69_check : checks 5 bank4 m3p69 = true := by decide +kernel

def m3p70 : List Tagged := [
  ([15,240,69905,134912,192512,279620,559240],[101,75,1,8,75,295,41,228,75,1,88,88,155,295,138,228,155,218,352,1,348,208,228,218,235,295,218,218,228,41,295,228,759,295]),
  ([15,240,61440,69905,134912,410692,559240],[101,75,75,1,8,295,41,228,75,155,1,88,88,295,138,228,155,1,708,235,41,295,228,758,218,667,208,228,295,218,218,228,295]),
  ([15,240,61440,69905,134912,279620,690312],[101,75,75,1,8,295,41,228,75,155,1,88,88,295,138,228,155,1,709,235,41,295,228,759,218,668,208,228,295,218,218,228,295]),
  ([15,240,3840,69905,192512,410692,559240],[101,8,75,1,75,295,41,228,75,88,1,88,155,295,138,228,155,218,666,235,295,218,218,228,1,710,208,228,41,295,228,761,295]),
  ([15,240,3840,61440,200977,410692,559240],[101,8,75,75,1,295,41,228,75,88,155,1,88,295,138,228,155,235,218,667,295,218,218,228,1,710,41,295,228,760,295,208,228,295]),
  ([15,240,3840,61440,200977,279620,690312],[101,8,75,75,1,295,41,228,75,88,155,1,88,295,138,228,155,235,218,668,295,218,218,228,1,355,41,295,228,352,208,228,228,295]),
  ([15,240,3840,61440,131072,349525,838860],[101,8,75,341,295,1,228,75,88,155,774,295,88,228,155,235,348,295,218,61,228,355,1,295,228,298,348,359,228,228]),
  ([15,240,3840,61440,69905,410692,690312],[101,8,75,75,1,295,41,228,75,88,155,1,88,295,138,228,155,235,218,669,295,218,218,228,1,711,41,295,228,761,208,228,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p70_check : checks 5 bank4 m3p70 = true := by decide +kernel

def m3p71 : List Tagged := [
  ([240,3840,61440,69905,131087,559240,1000516],[88,155,1,88,101,228,155,295,138,235,218,216,8,218,228,295,218,1,296,75,228,299,41,295,75,1,228,295,208,228,75,295,41,228,295]),
  ([240,3840,61440,69905,131087,279620,1017992],[88,155,1,88,101,295,138,228,155,235,218,236,8,295,218,218,228,1,712,75,41,295,228,298,75,1,208,228,228,295,41,228,75,228,295]),
  ([15,3840,61440,69905,131312,559240,1000516],[8,75,75,1,101,228,75,295,41,235,218,216,88,218,228,295,218,1,296,155,228,299,41,295,1,88,228,295,208,228,155,295,359,228,295]),
  ([15,3840,61440,69905,131312,279620,1017992],[8,75,75,1,101,295,41,228,75,235,218,236,88,295,218,218,228,1,713,155,41,295,228,298,1,88,208,228,228,295,138,228,155,228,295]),
  ([15,240,61440,69905,134912,559240,1000516],[101,75,75,1,8,228,75,295,41,155,1,88,88,228,155,295,138,1,296,235,228,299,41,295,218,216,228,295,208,218,228,295,218,228,295]),
  ([15,240,61440,69905,134912,279620,1017992],[101,75,75,1,8,295,41,228,75,155,1,88,88,295,138,228,155,1,714,235,41,295,228,298,218,236,208,228,228,295,218,218,228,228,295]),
  ([15,240,3840,69905,192512,559240,1000516],[101,8,75,1,75,228,75,295,41,88,1,88,155,228,155,295,138,218,216,235,218,228,295,218,1,296,228,295,208,228,359,41,295,228,295]),
  ([15,240,3840,61440,139810,1004885,1035468],[101,8,75,75,567,295,1,228,75,88,155,88,101,295,88,228,155,235,218,691,295,218,61,228,359,717,1,295,228,298,295,1,228,359,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p71_check : checks 5 bank4 m3p71 = true := by decide +kernel

def m3p72 : List Tagged := [
  ([15,240,3840,61440,139810,349525,1035468],[101,8,75,75,563,295,1,228,75,88,155,88,101,295,88,228,155,235,218,690,295,218,341,228,359,355,1,295,228,298,1,228,359,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m3p72_check : checks 5 bank4 m3p72 = true := by decide +kernel

def bank3 : Array (List Wire) := (m3p0.map Prod.fst ++ m3p1.map Prod.fst ++ m3p2.map Prod.fst ++ m3p3.map Prod.fst ++ m3p4.map Prod.fst ++ m3p5.map Prod.fst ++ m3p6.map Prod.fst ++ m3p7.map Prod.fst ++ m3p8.map Prod.fst ++ m3p9.map Prod.fst ++ m3p10.map Prod.fst ++ m3p11.map Prod.fst ++ m3p12.map Prod.fst ++ m3p13.map Prod.fst ++ m3p14.map Prod.fst ++ m3p15.map Prod.fst ++ m3p16.map Prod.fst ++ m3p17.map Prod.fst ++ m3p18.map Prod.fst ++ m3p19.map Prod.fst ++ m3p20.map Prod.fst ++ m3p21.map Prod.fst ++ m3p22.map Prod.fst ++ m3p23.map Prod.fst ++ m3p24.map Prod.fst ++ m3p25.map Prod.fst ++ m3p26.map Prod.fst ++ m3p27.map Prod.fst ++ m3p28.map Prod.fst ++ m3p29.map Prod.fst ++ m3p30.map Prod.fst ++ m3p31.map Prod.fst ++ m3p32.map Prod.fst ++ m3p33.map Prod.fst ++ m3p34.map Prod.fst ++ m3p35.map Prod.fst ++ m3p36.map Prod.fst ++ m3p37.map Prod.fst ++ m3p38.map Prod.fst ++ m3p39.map Prod.fst ++ m3p40.map Prod.fst ++ m3p41.map Prod.fst ++ m3p42.map Prod.fst ++ m3p43.map Prod.fst ++ m3p44.map Prod.fst ++ m3p45.map Prod.fst ++ m3p46.map Prod.fst ++ m3p47.map Prod.fst ++ m3p48.map Prod.fst ++ m3p49.map Prod.fst ++ m3p50.map Prod.fst ++ m3p51.map Prod.fst ++ m3p52.map Prod.fst ++ m3p53.map Prod.fst ++ m3p54.map Prod.fst ++ m3p55.map Prod.fst ++ m3p56.map Prod.fst ++ m3p57.map Prod.fst ++ m3p58.map Prod.fst ++ m3p59.map Prod.fst ++ m3p60.map Prod.fst ++ m3p61.map Prod.fst ++ m3p62.map Prod.fst ++ m3p63.map Prod.fst ++ m3p64.map Prod.fst ++ m3p65.map Prod.fst ++ m3p66.map Prod.fst ++ m3p67.map Prod.fst ++ m3p68.map Prod.fst ++ m3p69.map Prod.fst ++ m3p70.map Prod.fst ++ m3p71.map Prod.fst ++ m3p72.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank3_ok : Excludes 6 bank3.toList := by

  unfold bank3

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m3p0_check bank4_ok) (page_excludes m3p1_check bank4_ok)) (page_excludes m3p2_check bank4_ok)) (page_excludes m3p3_check bank4_ok)) (page_excludes m3p4_check bank4_ok)) (page_excludes m3p5_check bank4_ok)) (page_excludes m3p6_check bank4_ok)) (page_excludes m3p7_check bank4_ok)) (page_excludes m3p8_check bank4_ok)) (page_excludes m3p9_check bank4_ok)) (page_excludes m3p10_check bank4_ok)) (page_excludes m3p11_check bank4_ok)) (page_excludes m3p12_check bank4_ok)) (page_excludes m3p13_check bank4_ok)) (page_excludes m3p14_check bank4_ok)) (page_excludes m3p15_check bank4_ok)) (page_excludes m3p16_check bank4_ok)) (page_excludes m3p17_check bank4_ok)) (page_excludes m3p18_check bank4_ok)) (page_excludes m3p19_check bank4_ok)) (page_excludes m3p20_check bank4_ok)) (page_excludes m3p21_check bank4_ok)) (page_excludes m3p22_check bank4_ok)) (page_excludes m3p23_check bank4_ok)) (page_excludes m3p24_check bank4_ok)) (page_excludes m3p25_check bank4_ok)) (page_excludes m3p26_check bank4_ok)) (page_excludes m3p27_check bank4_ok)) (page_excludes m3p28_check bank4_ok)) (page_excludes m3p29_check bank4_ok)) (page_excludes m3p30_check bank4_ok)) (page_excludes m3p31_check bank4_ok)) (page_excludes m3p32_check bank4_ok)) (page_excludes m3p33_check bank4_ok)) (page_excludes m3p34_check bank4_ok)) (page_excludes m3p35_check bank4_ok)) (page_excludes m3p36_check bank4_ok)) (page_excludes m3p37_check bank4_ok)) (page_excludes m3p38_check bank4_ok)) (page_excludes m3p39_check bank4_ok)) (page_excludes m3p40_check bank4_ok)) (page_excludes m3p41_check bank4_ok)) (page_excludes m3p42_check bank4_ok)) (page_excludes m3p43_check bank4_ok)) (page_excludes m3p44_check bank4_ok)) (page_excludes m3p45_check bank4_ok)) (page_excludes m3p46_check bank4_ok)) (page_excludes m3p47_check bank4_ok)) (page_excludes m3p48_check bank4_ok)) (page_excludes m3p49_check bank4_ok)) (page_excludes m3p50_check bank4_ok)) (page_excludes m3p51_check bank4_ok)) (page_excludes m3p52_check bank4_ok)) (page_excludes m3p53_check bank4_ok)) (page_excludes m3p54_check bank4_ok)) (page_excludes m3p55_check bank4_ok)) (page_excludes m3p56_check bank4_ok)) (page_excludes m3p57_check bank4_ok)) (page_excludes m3p58_check bank4_ok)) (page_excludes m3p59_check bank4_ok)) (page_excludes m3p60_check bank4_ok)) (page_excludes m3p61_check bank4_ok)) (page_excludes m3p62_check bank4_ok)) (page_excludes m3p63_check bank4_ok)) (page_excludes m3p64_check bank4_ok)) (page_excludes m3p65_check bank4_ok)) (page_excludes m3p66_check bank4_ok)) (page_excludes m3p67_check bank4_ok)) (page_excludes m3p68_check bank4_ok)) (page_excludes m3p69_check bank4_ok)) (page_excludes m3p70_check bank4_ok)) (page_excludes m3p71_check bank4_ok)) (page_excludes m3p72_check bank4_ok))

def m2p0 : List Tagged := [
  ([255,4080,61440,69905,139810,279620,559240,983040],[218,88,75,75,1,75,109,295,41,228,75,341,235,218,400,218,101,295,218,218,228,218,1,401,359,402,41,295,228,403,298,1,208,228,1,404,41,359,405,359,295,295,406,228,407]),
  ([255,3840,61680,69905,139810,279620,559240,983040],[8,75,75,75,1,75,113,295,41,228,75,341,235,218,408,218,409,295,218,218,228,218,1,410,359,101,41,295,228,411,298,1,208,228,1,412,41,359,413,359,295,295,414,228,415]),
  ([255,3840,61440,70129,139810,279620,559240,983040],[88,75,75,1,75,416,295,41,228,75,341,235,218,400,218,417,295,218,218,228,218,1,410,359,418,41,295,228,419,298,1,1,295,208,228,228,1,420,41,359,421,359,295,295,422,228,423]),
  ([255,3840,61440,69905,139810,279796,559240,983040],[8,75,75,1,75,424,295,41,228,75,138,235,218,425,218,426,295,218,218,228,218,1,427,359,428,41,295,228,429,298,1,295,208,228,1,430,295,41,359,431,359,228,295,295,432,228,433]),
  ([255,3840,61440,69905,139810,279620,559352,983040],[8,75,75,1,75,434,295,41,228,75,341,235,218,435,218,436,295,218,218,228,218,1,437,359,438,41,295,228,411,298,1,208,228,228,1,439,41,228,359,440,359,228,295,295,441,228,442]),
  ([255,3840,61440,69905,139810,279620,559240,983280],[8,75,75,1,75,443,295,41,228,75,75,138,235,218,444,218,445,295,218,218,228,218,1,446,359,447,41,295,228,448,298,1,208,228,1,420,41,359,449,359,295,295,432,228,442]),
  ([240,3840,61440,69905,140031,279620,559240,983040],[109,113,1,416,295,424,228,434,443,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,450,295,41,228,75,75,359,295,295,451,228,452]),
  ([240,255,61440,73489,139810,279620,559240,983040],[408,218,400,359,101,295,425,228,435,444,75,218,1,75,9,295,41,228,75,341,218,235,359,453,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,454,359,295,295,216,228,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p0_check : checks 6 bank3 m2p0 = true := by decide +kernel

def m2p1 : List Tagged := [
  ([240,255,61440,69905,143138,279620,559240,983040],[409,1,417,218,101,295,426,228,436,445,75,75,1,218,8,295,41,228,75,341,1,455,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,456,228,457]),
  ([240,255,3840,127249,139810,279620,559240,983040],[401,1,410,359,101,295,427,228,437,446,8,75,75,75,13,295,41,228,75,341,218,235,218,455,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,458,359,295,295,296,228,459]),
  ([240,255,3840,69905,193058,279620,559240,983040],[402,1,418,359,101,295,428,228,438,447,8,75,1,75,75,295,41,228,75,341,218,453,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,460,228,355]),
  ([240,255,3840,69905,139810,279620,587912,983040],[403,1,419,359,101,295,429,228,411,448,8,75,1,75,73,295,41,228,75,341,218,232,218,233,295,218,218,228,218,1,208,228,228,1,461,41,228,359,462,359,228,295,295,299,228,298]),
  ([240,255,3840,61440,139810,279620,559240,987409],[404,412,359,101,295,430,228,439,1,420,8,75,75,450,295,41,228,75,75,1,235,218,348,295,218,218,228,218,218,359,352,41,295,228,461,1,298,41,359,1,1,295,295,208,228,228]),
  ([240,255,3840,61440,69905,131072,279620,559240],[405,413,1,421,463,295,431,228,440,8,75,75,1,341,295,41,228,75,235,218,454,348,295,218,218,228,1,458,355,41,295,228,462,348,208,228,358,359,295]),
  ([240,255,3840,61440,69905,139810,559240,1000516],[406,414,1,422,359,101,228,441,295,432,8,75,75,1,75,451,228,75,295,41,235,218,216,218,456,218,228,295,218,1,296,359,460,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([240,255,3840,61440,69905,139810,279620,1017992],[407,415,1,423,359,101,295,433,228,442,8,75,75,1,75,452,295,41,228,75,235,218,236,218,457,295,218,218,228,1,459,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p1_check : checks 6 bank3 m2p1 = true := by decide +kernel

def m2p2 : List Tagged := [
  ([240,3855,61455,69905,139810,279620,559240,983040],[88,155,1,88,88,101,295,138,228,155,138,218,75,218,1,218,464,295,218,218,228,218,298,1,359,465,8,295,228,61,298,1,208,228,1,466,41,359,467,359,295,295,468,228,469]),
  ([1,240,3855,61440,139810,279620,559240,983040],[470,471,1,472,473,474,88,155,88,101,295,138,228,155,138,75,218,475,295,218,218,228,218,359,476,41,295,228,477,298,41,359,478,359,295,295,479,228,480]),
  ([240,3855,61440,69905,139823,279620,559240,983040],[88,155,1,88,88,101,295,138,228,155,138,235,218,1,218,8,295,218,218,228,218,1,481,359,465,41,295,228,482,298,359,1,208,228,1,483,295,41,228,359,8,359,295,295,484,228,485]),
  ([15,240,61440,69905,143151,279620,559240,983040],[101,464,475,1,295,41,228,61,341,155,1,88,218,88,295,138,228,155,138,1,486,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,487,228,488]),
  ([15,240,3855,127249,139810,279620,559240,983040],[101,298,1,359,481,295,41,228,61,341,88,1,88,88,101,295,138,228,155,138,218,1,218,486,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,489,359,295,295,296,228,490]),
  ([15,240,3855,69905,193058,279620,559240,983040],[101,476,1,359,465,295,41,228,61,341,88,1,88,88,155,295,138,228,155,138,218,1,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,491,228,355]),
  ([15,240,3855,69905,139810,279620,587912,983040],[101,477,1,359,482,295,41,228,61,341,88,1,88,88,101,295,138,228,155,138,218,1,218,233,295,218,218,228,218,1,208,228,228,1,492,41,228,359,493,359,228,295,295,299,228,298]),
  ([15,240,3855,61440,139810,279620,559240,987409],[101,466,359,483,295,41,228,61,341,1,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,352,41,295,228,492,1,298,41,359,1,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p2_check : checks 6 bank3 m2p2 = true := by decide +kernel

def m2p3 : List Tagged := [
  ([15,240,3855,61440,69905,131072,279620,559240],[101,467,478,1,341,295,41,228,61,88,155,1,88,494,295,138,228,155,235,218,1,341,295,218,218,228,1,489,355,41,295,228,493,348,208,228,358,359,295]),
  ([15,240,3855,61440,69905,139810,559240,1000516],[101,468,479,1,359,484,228,61,295,41,88,155,1,88,88,101,228,155,295,138,235,218,1,218,487,218,228,295,218,1,296,359,491,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,240,3855,61440,69905,139810,279620,1017992],[101,469,480,1,359,485,295,41,228,341,88,155,1,88,88,101,295,138,228,155,235,218,1,218,488,295,218,218,228,1,490,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([240,3840,61455,69905,139823,279620,559240,983040],[88,155,1,88,75,101,295,138,228,155,138,235,218,495,218,464,295,218,218,228,218,298,1,359,75,208,295,228,61,298,75,1,208,228,1,496,295,41,228,75,75,359,295,295,497,228,498]),
  ([15,240,61455,73489,139810,279620,559240,983040],[101,218,1,75,495,295,41,228,75,341,155,218,88,88,101,295,138,228,155,138,218,1,359,499,208,295,228,61,298,218,1,295,218,218,228,218,218,41,359,500,359,295,295,216,228,236]),
  ([15,240,61455,69905,143138,279620,559240,983040],[101,75,1,218,464,295,41,228,75,341,155,1,88,218,88,295,138,228,155,138,298,1,218,235,208,295,228,61,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,501,228,502]),
  ([15,240,3840,69905,193071,279620,559240,983040],[101,465,75,1,295,41,228,75,341,88,1,88,88,155,295,138,228,155,138,218,499,218,235,295,218,218,228,218,359,1,208,228,1,352,359,295,228,359,298,359,295,295,503,228,355]),
  ([15,240,3840,61455,139810,279620,559240,987409],[101,466,75,496,295,41,228,75,75,1,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,352,208,295,228,61,298,1,41,359,1,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p3_check : checks 6 bank3 m2p3 = true := by decide +kernel

def m2p4 : List Tagged := [
  ([15,240,3840,61455,69905,131072,279620,559240],[101,467,75,1,341,295,41,228,75,88,155,1,88,504,295,138,228,155,235,218,500,348,295,218,218,228,298,1,341,208,295,228,61,348,208,228,358,359,295]),
  ([15,240,3840,61455,69905,139810,559240,1000516],[101,468,75,1,75,497,228,75,295,41,88,155,1,88,88,101,228,155,295,138,235,218,216,218,501,218,228,295,218,298,1,359,503,228,61,208,295,1,228,295,208,359,295,41,228,295]),
  ([15,240,3840,61455,69905,139810,279620,1017992],[101,469,75,1,75,498,295,41,228,75,88,155,1,88,88,101,295,138,228,155,235,218,236,218,502,295,218,218,228,298,1,359,355,208,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([15,241,3840,61440,139810,279620,559240,983040],[75,1,470,75,75,505,295,41,228,75,341,88,155,1,1,295,138,228,155,138,235,218,506,295,218,218,228,218,359,507,41,295,228,508,298,41,359,509,359,295,295,510,228,511]),
  ([15,240,3841,61440,139810,279620,559240,983040],[101,218,1,75,75,9,295,41,228,75,341,88,155,88,101,295,138,228,155,138,235,218,1,295,218,218,228,218,359,512,41,295,228,513,298,41,359,514,359,295,295,515,228,516]),
  ([15,240,3840,61441,139810,279620,559240,983040],[101,471,75,75,75,13,295,41,228,75,341,88,155,88,101,295,138,228,155,138,235,218,517,295,218,218,228,218,1,1,1,295,228,518,298,41,359,519,359,295,295,520,228,521]),
  ([15,240,3840,61440,139810,279621,559240,983040],[101,472,75,75,522,295,1,228,75,341,88,155,88,101,295,138,228,155,138,235,218,523,295,218,218,228,218,359,524,1,295,228,525,298,1,359,526,359,295,295,527,228,528]),
  ([15,240,3840,61440,139810,279620,559241,983040],[101,473,75,75,529,295,41,228,75,341,88,155,88,101,295,138,228,155,138,235,218,530,295,218,218,228,218,359,531,41,295,228,518,298,41,1,532,359,295,295,533,228,534])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p4_check : checks 6 bank3 m2p4 = true := by decide +kernel

def m2p5 : List Tagged := [
  ([15,240,3840,61440,139810,279620,559240,983041],[101,474,75,75,535,295,41,228,75,75,1,88,155,88,101,295,138,228,155,138,235,218,536,295,218,218,228,218,359,537,41,295,228,538,298,41,359,1,1,295,295,527,228,534]),
  ([1,240,3840,61440,139823,279620,559240,983040],[505,9,13,522,529,535,88,155,75,101,295,138,228,155,138,235,218,475,295,218,218,228,218,75,75,41,295,228,73,298,295,41,228,75,75,359,295,295,539,228,540]),
  ([1,15,240,61440,143138,279620,559240,983040],[506,517,1,523,530,536,101,75,218,475,295,41,228,75,341,155,218,88,295,138,228,155,138,218,235,41,295,228,233,298,295,218,218,228,218,218,295,295,541,228,542]),
  ([1,15,240,3840,193058,279620,559240,983040],[507,512,1,524,531,537,101,476,75,75,295,41,228,75,341,88,88,155,295,138,228,155,138,218,235,295,218,218,228,218,41,295,228,359,298,359,295,295,543,228,355]),
  ([1,15,240,3840,139810,279620,587912,983040],[508,513,1,525,518,538,101,477,75,73,295,41,228,75,341,88,88,101,295,138,228,155,138,218,233,295,218,218,228,218,41,228,359,544,359,228,295,295,299,228,298]),
  ([1,15,240,3840,61440,131072,279620,559240],[509,514,519,545,526,532,101,478,75,341,295,41,228,75,88,155,546,295,138,228,155,235,348,295,218,218,228,355,41,295,228,544,358,359,295]),
  ([1,15,240,3840,61440,139810,559240,1000516],[510,515,520,1,533,527,101,479,75,75,539,228,75,295,41,88,155,88,101,228,155,295,138,235,218,541,218,228,295,218,359,543,228,299,41,295,359,295,41,228,295]),
  ([1,15,240,3840,61440,139810,279620,1017992],[511,516,521,1,528,534,101,480,75,75,540,295,41,228,75,88,155,88,101,295,138,228,155,235,218,542,295,218,218,228,359,355,41,295,228,298,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p5_check : checks 6 bank3 m2p5 = true := by decide +kernel

def m2p6 : List Tagged := [
  ([240,4080,61440,69905,139823,279620,559240,983040],[547,1,88,75,109,295,548,228,549,550,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,551,295,41,228,75,75,359,295,295,552,228,553]),
  ([240,3840,61680,69905,139823,279620,559240,983040],[547,1,92,75,113,295,554,228,155,555,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,556,295,41,228,75,75,359,295,295,557,228,558]),
  ([240,3840,61440,70129,139823,279620,559240,983040],[88,92,75,416,295,559,228,560,96,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,208,228,228,1,561,295,41,228,75,75,359,295,295,562,228,563]),
  ([240,3840,61440,69905,139823,279796,559240,983040],[548,554,1,559,75,424,228,564,138,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,295,208,228,1,565,295,41,228,75,75,359,228,295,295,566,228,567]),
  ([240,3840,61440,69905,139823,279620,559352,983040],[549,155,1,560,75,434,295,564,159,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,228,1,568,295,41,228,75,75,359,228,295,295,569,228,570]),
  ([240,3840,61440,69905,139823,279620,559240,983280],[550,555,1,96,75,443,295,138,228,159,235,218,9,218,8,295,218,218,228,218,1,13,75,75,41,295,228,73,298,75,1,208,228,1,561,295,41,228,75,75,359,295,295,566,228,570]),
  ([240,3840,65280,69905,139823,279620,559240,983040],[88,88,1,88,75,101,295,138,228,155,138,1,9,75,8,295,208,61,228,349,1,9,75,75,41,295,298,228,298,75,1,208,228,1,571,295,41,228,75,75,359,295,295,572,228,573]),
  ([240,61440,69905,73489,139823,279620,559240,983040],[155,155,88,218,88,75,101,295,138,228,155,138,298,574,218,235,75,75,41,295,228,232,298,75,8,208,228,341,575,218,8,295,218,218,228,218,218,295,41,228,75,75,359,295,295,216,228,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p6_check : checks 6 bank3 m2p6 = true := by decide +kernel

def m2p7 : List Tagged := [
  ([240,61440,69905,139823,143151,279620,559240,983040],[155,1,88,88,101,218,88,295,138,228,155,138,1,13,8,576,218,235,41,295,228,73,298,475,1,218,1,208,228,1,577,295,41,228,61,8,341,295,218,218,228,218,218,295,295,578,228,579]),
  ([240,3840,69905,127249,139823,279620,559240,983040],[88,155,88,155,88,75,101,295,138,228,155,138,218,574,218,235,218,8,295,218,218,228,218,75,8,208,228,341,580,75,75,41,295,228,228,298,298,295,41,228,75,75,359,295,295,296,228,581]),
  ([240,3840,69905,139823,193071,279620,559240,983040],[88,1,88,75,101,88,155,295,138,228,155,138,218,9,218,576,218,235,295,218,218,228,218,75,1,298,1,208,228,1,582,295,41,228,75,75,341,208,295,228,61,298,298,295,295,583,228,584]),
  ([240,3840,16384,69905,139823,279620,559240,983040],[88,585,1,88,75,101,41,138,228,155,138,586,218,9,218,8,41,218,218,228,218,587,588,589,298,75,1,208,228,1,590,75,41,228,75,75,359,591,41,592,228,593]),
  ([240,3840,69905,139823,279620,559240,587912,983040],[88,1,88,75,101,295,138,88,155,88,155,138,218,9,218,8,295,218,218,235,218,235,218,75,1,208,594,1,13,1,595,295,41,359,75,359,75,75,359,295,41,295,295,299,341,596,298,298]),
  ([240,3840,61440,139823,279620,349525,559240,983040],[88,155,75,101,88,138,1,88,228,155,138,235,218,8,235,218,1,218,218,228,218,75,75,208,298,1,298,228,73,298,75,358,75,1,228,75,75,359,597,208,598,228,1,599,228,600]),
  ([240,3840,61440,139823,279620,559240,629145,983040],[88,155,75,101,295,138,228,155,1,88,138,235,218,8,295,218,218,228,218,235,218,75,75,41,295,228,594,1,13,298,295,41,228,75,359,75,75,359,295,295,295,601,228,602,1,603]),
  ([240,3840,61440,139823,279620,559240,987409],[88,551,88,155,556,155,75,75,88,101,450,101,295,295,88,138,565,138,228,228,88,155,568,155,1,1,155,88,561,88,235,571,235,218,75,218,8,8,577,295,295,235,218,208,218,218,61,218,228,228,235,218,1,218,218,9,218,75,75,298,75,75,582,41,41,590,295,295,298,228,228,298,73,73,595,1,1,298,298,13,298,295,295,75,41,41,358,228,228,359,75,61,75,75,604,75,1,1,359,295,605,295,295,1,295,208,599,208,228,1,228,228,603,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p7_check : checks 6 bank3 m2p7 = true := by decide +kernel

def m2p8 : List Tagged := [
  ([240,3840,61440,139823,279620,559240,983040,987409],[88,155,75,101,295,138,228,155,138,1,88,235,218,8,295,218,218,228,218,218,218,75,75,41,295,228,73,298,1,298,295,41,228,75,75,359,75,1,295,295,606,295,208,228,607,228,228]),
  ([240,3840,61440,69905,139823,279620,559240,987409],[88,155,155,88,75,101,295,138,228,155,155,88,235,218,575,218,8,295,218,218,228,218,218,298,580,75,75,41,295,228,73,298,298,75,8,208,228,295,41,228,75,75,359,295,295,208,228,228]),
  ([240,3840,61440,69905,131072,139823,279620,559240],[88,155,1,88,608,75,101,295,138,228,155,235,218,9,349,218,8,295,218,218,228,1,13,353,75,75,41,295,228,73,609,75,1,208,228,610,611,295,41,228,75,295]),
  ([240,3840,61440,69905,139823,279620,838860,983040],[88,155,1,88,75,101,295,138,228,155,138,235,218,9,218,8,295,218,61,228,218,1,13,75,75,591,295,228,298,298,75,1,597,228,1,605,295,358,228,75,75,359,295,612,228,613]),
  ([240,3840,61440,69905,139823,559240,1000516],[88,552,88,155,557,155,1,1,155,88,562,88,75,75,88,101,451,101,228,228,88,155,569,155,295,295,88,138,566,138,235,572,235,218,1,218,9,9,216,218,75,218,8,8,578,218,61,218,228,228,235,295,295,235,218,208,218,1,1,298,13,13,296,75,75,298,75,75,583,228,228,298,299,73,299,41,41,592,295,295,298,75,75,539,1,8,1,228,228,601,295,295,1,208,208,614,228,228,359,75,61,75,295,295,75,41,41,359,228,295,228,295,295,615]),
  ([240,3840,61440,69905,139823,559240,983040,1000516],[88,155,1,88,75,101,228,155,138,295,138,235,218,9,218,8,218,228,218,295,218,1,13,75,75,228,299,298,41,295,75,1,228,1,606,295,208,228,75,75,359,295,41,228,616,228,295]),
  ([240,3840,61440,69905,139823,279620,559240,1000516],[88,155,1,88,75,101,88,138,228,155,88,138,235,218,9,218,8,235,218,218,228,235,218,1,13,75,75,592,298,228,73,341,298,75,1,598,228,1,599,75,358,228,75,75,359,612,228,613]),
  ([240,3840,61440,69905,139823,279620,1017992],[88,553,88,155,558,155,1,1,155,88,563,88,75,75,88,101,452,101,295,295,88,138,567,138,228,228,88,155,570,155,235,573,235,218,1,218,9,9,236,218,75,218,8,8,579,295,295,235,218,208,218,218,341,218,228,228,218,1,1,298,13,13,581,75,75,298,75,75,584,41,41,593,295,295,298,228,228,298,298,73,298,75,75,540,1,8,1,208,208,600,228,228,1,228,228,617,295,295,75,41,41,358,228,228,8,75,341,75,228,228,295,295,613,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p8_check : checks 6 bank3 m2p8 = true := by decide +kernel

def m2p9 : List Tagged := [
  ([240,3840,61440,69905,139823,279620,983040,1017992],[88,155,1,88,75,101,295,138,138,228,155,235,218,9,218,8,295,218,218,218,228,1,13,75,75,41,295,298,228,298,75,1,208,1,607,228,228,295,41,75,359,228,75,295,616,228,295]),
  ([240,3840,61440,69905,139823,279620,559240,1017992],[88,155,1,88,75,101,295,138,88,155,88,155,235,218,9,218,8,295,218,218,235,218,218,1,13,75,75,41,295,298,596,298,298,75,1,208,602,1,603,295,41,359,75,8,75,295,295,295]),
  ([240,61440,69905,139823,143138,279620,559240,983040],[155,1,88,75,101,218,88,295,138,228,155,138,1,13,75,75,218,235,41,295,228,73,298,75,1,218,1,208,228,1,618,218,8,295,41,228,75,75,341,295,218,218,228,218,218,295,295,619,228,620]),
  ([240,3840,69905,139823,193058,279620,559240,983040],[88,1,88,75,101,88,155,295,138,228,155,138,218,9,218,8,218,235,295,218,218,228,218,75,1,1,1,208,228,1,621,75,75,295,41,228,75,75,341,41,295,228,61,298,298,295,295,622,228,623]),
  ([240,3840,61440,139810,139823,279620,559240,987409],[88,155,88,101,75,101,295,138,228,155,1,88,235,218,618,218,8,295,218,218,228,218,218,298,621,75,75,41,295,228,73,1,298,41,61,1,1,295,41,228,75,75,1,295,295,208,228,228]),
  ([240,3840,61440,69905,139810,139823,559240,1000516],[88,155,1,88,88,101,75,101,228,155,295,138,235,218,9,218,619,218,8,218,228,295,218,1,13,298,622,75,75,228,299,41,295,1,75,1,228,295,208,61,295,41,228,75,295,41,228,295]),
  ([240,3840,61440,69905,139810,139823,279620,1017992],[88,155,1,88,88,101,75,101,295,138,228,155,235,218,9,218,620,218,8,295,218,218,228,1,13,298,623,75,75,41,295,228,298,1,75,1,208,228,228,41,228,341,295,41,228,75,228,295]),
  ([15,240,61440,73489,139823,279620,559240,983040],[101,495,218,1,295,41,228,61,341,155,218,88,88,101,295,138,228,155,138,218,235,359,499,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,359,624,359,295,295,216,228,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p9_check : checks 6 bank3 m2p9 = true := by decide +kernel

def m2p10 : List Tagged := [
  ([15,240,3840,127249,139823,279620,559240,983040],[101,481,298,1,295,41,228,61,341,88,1,88,88,101,295,138,228,155,138,218,235,218,486,295,218,218,228,218,359,1,1,295,228,228,1,298,295,41,228,359,625,359,295,295,296,228,626]),
  ([15,240,3840,69905,139823,279620,587912,983040],[101,482,73,1,295,41,228,61,341,88,1,88,88,101,295,138,228,155,138,218,232,218,233,295,218,218,228,218,359,1,208,228,228,1,627,295,41,228,359,628,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,139823,279620,559240,987409],[101,483,496,295,41,228,61,341,1,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,352,41,295,228,627,1,298,295,41,228,359,545,1,295,295,208,228,228]),
  ([15,240,3840,61440,69905,131072,279620,559240],[101,8,75,75,1,341,295,41,228,75,88,155,1,88,629,295,138,228,155,235,218,624,348,295,218,218,228,1,625,355,41,295,228,628,348,208,228,358,359,295]),
  ([15,240,3840,61440,69905,139823,559240,1000516],[101,484,497,539,1,228,61,295,41,88,155,1,88,88,101,228,155,295,138,235,218,216,218,487,218,228,295,218,1,296,359,503,228,299,41,295,359,1,228,295,208,228,359,295,41,228,295]),
  ([15,240,3840,61440,69905,139823,279620,1017992],[101,485,498,540,1,295,41,228,341,88,155,1,88,88,101,295,138,228,155,235,218,236,218,488,295,218,218,228,1,626,359,355,41,295,228,298,359,1,208,228,228,295,41,228,359,228,295]),
  ([15,4080,61680,69905,139810,279620,559240,983040],[8,75,75,1,75,547,295,41,228,75,341,218,88,218,92,218,113,295,218,218,228,218,1,88,88,109,41,295,228,630,298,1,208,228,1,631,41,359,632,359,295,295,633,228,634]),
  ([15,4080,61440,69905,139810,279796,559240,983040],[8,75,75,1,75,548,295,41,228,75,341,235,218,635,218,636,295,218,218,228,218,1,637,359,638,41,295,228,639,298,1,295,88,228,1,640,295,41,359,641,359,228,295,295,642,228,643])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p10_check : checks 6 bank3 m2p10 = true := by decide +kernel

def m2p11 : List Tagged := [
  ([15,4080,61440,69905,139810,279620,559352,983040],[8,75,75,1,75,549,295,41,228,75,341,155,218,644,218,645,295,218,218,228,218,1,646,359,647,41,295,228,630,298,1,208,228,228,1,648,41,228,359,649,359,228,295,295,650,228,651]),
  ([15,4080,61440,69905,139810,279620,559240,983280],[8,75,75,1,75,550,295,41,228,75,341,235,218,96,218,652,295,218,218,228,218,218,1,653,359,654,41,295,228,655,298,1,208,228,1,88,41,359,88,359,295,295,642,228,651]),
  ([15,240,61440,73713,139810,279620,559240,983040],[400,75,218,1,75,9,295,41,228,75,341,92,88,109,295,635,228,644,96,218,235,359,656,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,657,359,295,295,216,228,236]),
  ([15,240,61440,69905,143346,279620,559240,983040],[101,75,75,1,218,8,295,41,228,75,341,113,1,88,295,636,228,645,652,1,658,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,659,228,660]),
  ([15,240,4080,127249,139810,279620,559240,983040],[401,8,75,75,75,13,295,41,228,75,341,1,88,88,109,295,637,228,646,653,218,235,218,658,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,661,359,295,295,296,228,662]),
  ([15,240,4080,69905,193058,279620,559240,983040],[402,8,75,1,75,75,295,41,228,75,341,1,88,88,109,295,638,228,647,654,218,656,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,663,228,355]),
  ([15,240,4080,69905,139810,279620,587912,983040],[403,8,75,1,75,73,295,41,228,75,341,1,88,88,109,295,639,228,630,655,218,232,218,233,295,218,218,228,218,1,208,228,228,1,664,41,228,359,665,359,228,295,295,299,228,298]),
  ([15,240,4080,61440,139810,279620,559240,987409],[404,8,75,75,551,295,41,228,75,75,1,631,88,109,295,640,228,648,1,88,235,218,348,295,218,218,228,218,218,359,352,41,295,228,664,1,298,41,359,1,1,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p11_check : checks 6 bank3 m2p11 = true := by decide +kernel

def m2p12 : List Tagged := [
  ([15,240,4080,61440,69905,131072,279620,559240],[405,8,75,75,1,341,295,41,228,75,632,1,88,666,295,641,228,649,235,218,657,348,295,218,218,228,1,661,355,41,295,228,665,348,208,228,358,359,295]),
  ([15,240,4080,61440,69905,139810,559240,1000516],[406,8,75,75,1,75,552,228,75,295,41,633,1,88,88,109,228,650,295,642,235,218,216,218,659,218,228,295,218,1,296,359,663,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,240,4080,61440,69905,139810,279620,1017992],[407,8,75,75,1,75,553,295,41,228,75,634,1,88,88,109,295,643,228,651,235,218,236,218,660,295,218,218,228,1,662,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([15,3840,61680,69905,139810,279796,559240,983040],[8,75,75,1,75,554,295,41,228,75,341,235,218,667,218,668,295,218,218,228,218,1,669,359,670,41,295,228,671,138,1,295,208,228,1,672,295,41,359,673,359,228,295,295,674,228,675]),
  ([15,3840,61680,69905,139810,279620,559240,983280],[8,75,75,1,75,555,295,41,228,75,341,235,218,676,218,677,295,218,218,228,218,1,96,359,678,41,295,228,159,298,155,1,208,228,1,92,41,359,155,359,295,295,674,228,155]),
  ([15,240,61680,73489,139810,279620,559240,983040],[408,75,218,1,75,9,295,41,228,75,341,218,92,155,113,295,667,228,155,676,218,235,359,679,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,680,359,295,295,216,228,236]),
  ([15,240,61680,69905,143138,279620,559240,983040],[409,75,75,1,218,8,295,41,228,75,341,1,92,218,113,295,668,228,155,677,1,681,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,682,228,683]),
  ([15,240,3840,127473,139810,279620,559240,983040],[410,8,75,75,75,13,295,41,228,75,341,88,88,113,295,669,228,155,96,218,235,218,681,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,684,359,295,295,296,228,685])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p12_check : checks 6 bank3 m2p12 = true := by decide +kernel

def m2p13 : List Tagged := [
  ([15,240,3840,69905,193266,279620,559240,983040],[101,8,75,1,75,75,295,41,228,75,341,109,1,92,295,670,228,155,678,218,679,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,686,228,355]),
  ([15,240,3840,69905,139810,279620,588024,983040],[411,8,75,1,75,73,295,41,228,75,341,630,1,92,155,113,295,671,159,218,232,218,233,295,218,218,228,218,1,208,228,228,1,687,41,228,359,688,359,228,295,295,299,228,298]),
  ([15,240,3840,61680,139810,279620,559240,987409],[412,8,75,75,556,295,41,228,75,75,1,631,155,113,295,672,228,155,1,92,235,218,348,295,218,218,228,218,218,359,352,41,295,228,687,1,298,41,359,1,1,295,295,208,228,228]),
  ([15,240,3840,61680,69905,131072,279620,559240],[413,8,75,75,1,341,295,41,228,75,632,1,92,689,295,673,228,155,235,218,680,348,295,218,218,228,1,684,355,41,295,228,688,348,208,228,358,359,295]),
  ([15,240,3840,61680,69905,139810,559240,1000516],[414,8,75,75,1,75,557,228,75,295,41,633,1,92,155,113,228,155,295,674,235,218,216,218,682,218,228,295,218,1,296,359,686,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,240,3840,61680,69905,139810,279620,1017992],[415,8,75,75,1,75,558,295,41,228,75,634,1,92,155,113,295,675,228,155,235,218,236,218,683,295,218,218,228,1,685,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295]),
  ([15,3840,61440,69905,140018,279620,559240,983280],[8,75,75,1,75,443,295,41,228,75,101,235,218,690,218,652,295,218,218,228,218,1,691,359,678,41,295,228,692,298,1,1,208,228,1,693,295,41,228,359,629,359,295,295,694,228,695]),
  ([15,240,61440,73489,139810,279620,559240,983280],[444,75,218,1,75,9,295,41,228,75,341,676,218,96,359,690,295,138,228,159,218,235,359,696,41,295,228,232,298,218,1,295,218,218,228,218,218,41,359,697,359,295,295,216,228,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p13_check : checks 6 bank3 m2p13 = true := by decide +kernel

def m2p14 : List Tagged := [
  ([15,240,61440,69905,143138,279620,559240,983280],[445,75,75,1,218,8,295,41,228,75,341,677,1,96,218,652,295,138,228,159,1,698,218,235,41,295,228,233,298,218,1,208,228,1,348,295,218,218,228,218,218,295,295,699,228,700]),
  ([15,240,3840,127249,139810,279620,559240,983280],[446,8,75,75,75,13,295,41,228,75,341,653,1,96,359,691,295,138,228,159,218,235,218,698,295,218,218,228,218,1,1,1,295,228,228,1,298,41,359,701,359,295,295,296,228,702]),
  ([15,240,3840,69905,193058,279620,559240,983280],[447,8,75,1,75,75,295,41,228,75,341,654,1,96,359,678,295,138,228,159,218,696,218,235,295,218,218,228,218,1,1,208,228,1,352,41,295,228,359,298,359,295,295,703,228,355]),
  ([15,240,3840,69905,139810,279620,587912,983280],[448,8,75,1,75,73,295,41,228,75,341,655,1,96,359,692,295,138,228,159,218,232,218,233,295,218,218,228,218,1,208,228,228,1,704,41,228,359,705,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,139810,279620,559240,987633],[420,8,75,75,561,295,41,228,75,75,1,88,92,88,693,295,138,228,159,235,218,348,295,218,218,228,218,218,359,352,41,295,228,704,1,298,41,359,1,1,295,295,208,228,228]),
  ([15,240,3840,61440,69905,131104,279620,559240],[449,8,75,75,1,341,295,41,228,75,88,155,1,88,88,629,295,138,228,155,235,218,697,348,295,218,218,228,1,701,355,41,295,228,705,348,208,228,358,359,295]),
  ([15,240,3840,61440,69905,139810,559240,1000692],[432,8,75,75,1,75,566,228,75,295,41,642,674,1,96,359,694,228,159,235,218,216,218,699,218,228,295,218,1,296,359,703,228,299,41,295,1,228,295,208,359,295,41,228,295]),
  ([15,240,3840,61440,69905,139810,279620,1018104],[442,8,75,75,1,75,570,295,41,228,75,651,155,1,96,155,695,295,138,235,218,236,218,700,295,218,218,228,1,702,359,355,41,295,228,298,1,208,228,228,41,228,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p14_check : checks 6 bank3 m2p14 = true := by decide +kernel

def m2p15 : List Tagged := [
  ([15,3840,61440,70129,140018,279620,559240,983040],[8,75,75,1,75,416,295,41,228,75,341,235,218,109,218,88,295,218,218,228,218,1,113,88,92,41,295,228,706,298,1,1,295,208,228,228,1,693,295,41,228,359,88,359,295,295,707,228,708]),
  ([15,3840,61440,70129,139810,279796,559240,983040],[8,75,75,1,75,559,295,41,228,75,341,235,218,635,218,709,295,218,218,228,218,1,669,359,710,41,295,228,711,298,1,1,295,88,228,228,1,138,295,41,359,712,359,228,295,295,96,228,713]),
  ([15,3840,61440,70129,139810,279620,559352,983040],[8,75,75,1,75,560,295,41,228,75,341,235,218,644,218,714,295,218,218,228,218,1,155,359,715,41,295,228,92,298,1,1,295,208,228,228,1,159,41,228,359,716,359,228,295,295,717,228,96]),
  ([15,240,61440,70129,143138,279620,559240,983040],[417,75,75,1,218,8,295,41,228,75,341,92,218,88,295,709,228,714,96,1,681,218,235,41,295,228,233,298,218,1,295,208,228,228,1,348,295,218,218,228,218,218,295,295,718,228,719]),
  ([15,240,3840,70129,193058,279620,559240,983040],[418,8,75,1,75,75,295,41,228,75,341,88,88,92,295,710,228,715,96,218,656,218,235,295,218,218,228,218,1,1,295,208,228,228,1,352,41,295,228,359,298,359,295,295,720,228,355]),
  ([15,240,3840,70129,139810,279620,587912,983040],[419,8,75,1,75,73,295,41,228,75,341,88,88,706,295,711,228,92,96,218,232,218,233,295,218,218,228,218,1,1,295,208,228,228,1,704,41,228,359,721,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,70129,131072,279620,559240],[421,8,75,75,1,341,295,41,228,75,88,92,722,295,712,228,716,235,218,657,348,295,218,218,228,1,684,355,41,295,228,721,348,295,208,228,228,358,359,295]),
  ([15,240,3840,61440,70129,139810,559240,1000516],[422,8,75,75,1,75,562,228,75,295,41,88,92,88,707,228,717,295,96,235,218,216,218,718,218,228,295,218,1,296,359,720,228,299,41,295,1,1,228,228,295,208,359,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p15_check : checks 6 bank3 m2p15 = true := by decide +kernel

def m2p16 : List Tagged := [
  ([15,240,3840,61440,70129,139810,279620,1017992],[423,8,75,75,1,75,563,295,41,228,75,88,92,88,708,295,713,228,96,235,218,236,218,719,295,218,218,228,1,685,359,355,41,295,228,298,1,1,295,208,228,228,41,228,359,228,295]),
  ([15,3840,61440,69905,140018,279796,559240,983040],[8,75,75,1,75,424,295,41,228,75,341,235,218,723,218,636,295,218,218,228,218,1,724,359,670,41,295,228,725,298,1,1,295,208,228,1,726,295,41,228,359,138,359,228,295,295,694,228,727]),
  ([15,3840,61440,69905,140018,279620,559352,983040],[8,75,75,1,75,434,295,41,228,75,341,235,218,728,218,645,295,218,218,228,218,1,729,155,155,41,295,228,113,298,1,1,208,228,228,1,730,295,41,228,155,155,359,228,295,295,731,228,695]),
  ([15,240,61440,73489,140018,279620,559240,983040],[101,75,218,1,75,9,295,41,228,75,341,113,218,109,295,723,228,728,690,218,235,359,679,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,228,359,624,359,295,295,216,228,236]),
  ([15,240,3840,127249,140018,279620,559240,983040],[101,8,75,75,75,13,295,41,228,75,341,109,1,113,295,724,228,729,691,218,235,218,658,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,228,359,625,359,295,295,296,228,732]),
  ([15,240,3840,69905,140018,279620,587912,983040],[101,8,75,1,75,73,295,41,228,75,341,109,1,706,295,725,228,113,692,218,232,218,233,295,218,218,228,218,1,1,208,228,228,1,733,295,41,228,359,628,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,140018,279620,559240,987409],[101,8,75,75,450,295,41,228,75,75,1,109,113,295,726,228,730,1,693,235,218,348,295,218,218,228,218,218,359,352,41,295,228,733,1,298,295,41,228,359,1,1,295,295,208,228,228]),
  ([15,240,3840,61440,69905,140018,559240,1000516],[101,8,75,75,1,75,451,228,75,295,41,109,113,1,707,228,731,295,694,235,218,216,218,659,218,228,295,218,1,296,359,686,228,299,41,295,1,1,228,295,208,228,359,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p16_check : checks 6 bank3 m2p16 = true := by decide +kernel

def m2p17 : List Tagged := [
  ([15,240,3840,61440,69905,140018,279620,1017992],[101,8,75,75,1,75,452,295,41,228,75,109,113,1,708,295,727,228,695,235,218,236,218,660,295,218,218,228,1,732,359,355,41,295,228,298,1,1,208,228,228,295,41,228,359,228,295]),
  ([15,3840,61440,69905,139810,279796,559352,983040],[8,75,75,1,75,564,295,41,228,75,341,235,218,734,218,735,295,218,218,228,218,1,736,359,737,41,295,228,671,298,1,295,208,228,228,1,738,295,41,228,359,739,359,228,295,295,159,228,138]),
  ([15,240,61440,73489,139810,279796,559240,983040],[425,75,218,1,75,9,295,41,228,75,341,667,218,635,359,723,228,734,138,218,235,359,740,41,295,228,232,298,218,1,295,218,218,228,218,218,295,41,359,741,359,228,295,295,216,228,236]),
  ([15,240,61440,69905,143138,279796,559240,983040],[426,75,75,1,218,8,295,41,228,75,341,668,1,709,218,636,228,735,138,1,742,218,235,41,295,228,233,298,218,1,295,208,228,1,348,295,218,218,228,218,218,228,295,295,699,228,743]),
  ([15,240,3840,127249,139810,279796,559240,983040],[427,8,75,75,75,13,295,41,228,75,341,637,1,669,359,724,228,736,138,218,235,218,742,295,218,218,228,218,1,1,1,295,228,228,1,298,295,41,359,744,359,228,295,295,296,228,745]),
  ([15,240,3840,69905,193058,279796,559240,983040],[428,8,75,1,75,75,295,41,228,75,341,638,1,710,359,670,228,737,138,218,740,218,235,295,218,218,228,218,1,1,295,208,228,1,352,41,295,228,359,298,359,228,295,295,703,228,355]),
  ([15,240,3840,69905,139810,279796,587912,983040],[429,8,75,1,75,73,295,41,228,75,341,639,1,711,359,725,228,671,138,218,232,218,233,295,218,218,228,218,1,295,208,228,228,1,746,295,41,228,359,747,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,139810,279796,559240,987409],[430,8,75,75,565,295,41,228,75,75,1,640,672,359,726,228,738,1,138,235,218,348,295,218,218,228,218,218,359,352,41,295,228,746,1,298,295,41,359,1,1,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p17_check : checks 6 bank3 m2p17 = true := by decide +kernel

def m2p18 : List Tagged := [
  ([15,240,3840,61440,69905,131072,279796,559240],[431,8,75,75,1,341,295,41,228,75,641,673,1,712,748,228,739,235,218,741,348,295,218,218,228,1,744,355,41,295,228,747,348,295,208,228,358,359,228,295]),
  ([15,240,3840,61440,69905,139810,279796,1017992],[433,8,75,75,1,75,567,295,41,228,75,643,675,1,713,359,727,228,138,235,218,236,218,743,295,218,218,228,1,745,359,355,41,295,228,298,1,295,208,228,228,295,41,228,359,228,295]),
  ([15,240,61440,73489,139810,279620,559352,983040],[435,75,218,1,75,9,295,41,228,75,341,155,218,644,155,728,295,734,159,218,235,359,749,41,295,228,232,298,218,1,295,218,218,228,218,218,41,228,359,750,359,228,295,295,216,228,236]),
  ([15,240,61440,69905,143138,279620,559352,983040],[436,75,75,1,218,8,295,41,228,75,341,155,1,714,218,645,295,735,159,1,751,218,235,41,295,228,233,298,218,1,208,228,228,1,348,295,218,218,228,218,218,228,295,295,752,228,700]),
  ([15,240,3840,127249,139810,279620,559352,983040],[437,8,75,75,75,13,295,41,228,75,341,646,1,155,155,729,295,736,159,218,235,218,751,295,218,218,228,218,1,1,1,295,228,228,1,298,41,228,359,753,359,228,295,295,296,228,702]),
  ([15,240,3840,69905,193058,279620,559352,983040],[438,8,75,1,75,75,295,41,228,75,341,647,1,715,155,155,295,737,159,218,749,218,235,295,218,218,228,218,1,1,208,228,228,1,352,41,295,228,359,298,359,228,295,295,754,228,355]),
  ([15,240,3840,61440,139810,279620,559352,987409],[439,8,75,75,568,295,41,228,75,75,1,648,155,155,730,295,738,1,159,235,218,348,295,218,218,228,218,218,359,352,41,295,228,687,1,298,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,3840,61440,69905,131072,279620,559352],[440,8,75,75,1,341,295,41,228,75,649,155,1,716,755,295,739,235,218,750,348,295,218,218,228,1,753,355,41,295,228,688,348,208,228,228,358,359,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p18_check : checks 6 bank3 m2p18 = true := by decide +kernel

def m2p19 : List Tagged := [
  ([15,240,3840,61440,69905,139810,559352,1000516],[441,8,75,75,1,75,569,228,75,295,41,650,155,1,717,155,731,295,159,235,218,216,218,752,218,228,295,218,1,296,359,754,228,299,41,295,1,228,228,295,208,228,359,295,41,228,295]),
  ([15,240,65280,73489,139810,279620,559240,983040],[101,75,75,1,75,9,295,41,228,75,341,88,1,88,88,101,295,138,228,155,138,1,235,359,756,41,295,298,228,298,1,1,295,208,1,228,1,349,41,359,757,359,295,295,758,228,759]),
  ([15,240,65280,69905,143138,279620,559240,983040],[101,75,75,1,75,8,295,41,228,75,341,88,1,88,88,88,295,138,228,155,138,1,760,359,235,41,295,298,228,298,1,1,208,228,1,348,295,41,359,228,235,359,295,295,761,228,762]),
  ([15,240,3840,130833,139810,279620,559240,983040],[101,8,75,75,75,9,295,41,228,75,341,88,1,88,88,101,295,138,228,155,138,359,760,295,208,61,228,349,1,1,1,295,1,228,1,298,41,359,763,359,295,295,296,228,764]),
  ([15,240,3840,69905,196386,279620,559240,983040],[101,8,75,1,75,75,295,41,228,75,341,88,1,88,88,88,295,138,228,155,138,1,756,295,208,61,228,348,1,1,208,228,1,348,41,295,359,228,298,359,295,295,765,228,355]),
  ([15,240,3840,65280,139810,279620,559240,987409],[101,8,75,75,571,295,41,228,75,75,1,88,88,88,101,295,138,228,155,1,88,359,348,295,208,61,228,1,349,359,348,41,295,298,228,1,298,41,359,1,1,295,295,208,228,228]),
  ([15,240,3840,65280,69905,131072,279620,559240],[101,8,75,75,1,341,295,41,228,75,88,88,1,88,766,295,138,228,155,1,757,348,295,208,61,228,1,763,348,41,295,298,228,348,208,228,358,359,295]),
  ([15,240,3840,65280,69905,139810,559240,1000516],[101,8,75,75,1,75,572,228,75,295,41,88,88,1,88,88,101,228,155,295,138,1,758,359,761,61,228,295,208,1,296,359,765,298,228,41,295,1,228,295,208,359,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p19_check : checks 6 bank3 m2p19 = true := by decide +kernel

def m2p20 : List Tagged := [
  ([15,240,3840,65280,69905,139810,279620,1017992],[101,8,75,75,1,75,573,295,41,228,75,88,88,1,88,88,101,295,138,228,155,1,759,359,762,295,208,341,228,1,764,359,355,41,295,298,228,1,208,228,228,41,228,359,228,295]),
  ([15,240,73489,130833,139810,279620,559240,983040],[101,75,8,75,75,75,9,295,41,228,75,341,155,88,155,88,88,101,295,138,228,155,138,359,356,295,208,61,228,235,349,359,356,41,295,298,228,298,298,41,359,767,359,295,295,216,228,236]),
  ([15,240,73489,193058,279620,559240,983040],[101,101,453,218,218,75,1,1,8,75,359,75,75,499,75,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,218,218,155,88,656,88,88,359,88,155,679,155,295,295,88,138,740,138,228,228,88,155,749,155,138,696,138,218,359,218,1,356,1,295,295,1,218,208,218,218,61,218,228,228,235,218,341,218,218,352,218,41,41,359,295,295,298,228,228,359,359,61,359,298,768,298,359,341,359,295,769,295,295,341,295,216,770,216,228,341,228,355,355,236]),
  ([15,240,73489,139810,193058,279620,559240,983040],[101,218,1,75,9,75,75,295,41,228,75,341,218,88,88,101,88,155,295,138,228,155,138,218,1,218,1,295,218,218,228,218,218,41,61,768,341,41,295,228,61,298,298,295,295,216,228,236]),
  ([15,240,61440,73489,193058,279620,559240,983040],[101,75,218,1,75,75,295,41,228,75,341,155,218,88,88,155,295,138,228,155,138,218,235,41,295,228,232,355,218,1,295,218,218,228,218,218,41,295,228,359,624,359,295,295,216,228,355]),
  ([15,240,16384,73489,139810,279620,559240,983040],[101,771,218,1,75,9,75,41,228,75,341,772,218,88,88,101,41,138,228,155,138,773,774,775,298,218,1,1,218,218,228,218,218,41,359,776,359,777,41,216,228,236]),
  ([15,240,73489,139810,279620,559240,587912,983040],[101,218,1,75,9,295,41,8,75,8,75,341,218,88,88,101,295,138,88,155,88,155,138,218,1,295,218,218,235,218,235,218,218,41,359,359,359,778,359,295,41,295,295,299,341,779,298,298]),
  ([15,240,61440,73489,131072,279620,559240],[101,101,454,75,500,75,218,218,75,1,1,8,341,341,780,295,295,75,41,41,58,228,228,8,75,61,75,155,680,155,218,218,155,88,657,88,781,783,782,295,295,88,138,741,138,228,228,88,155,750,155,218,218,298,235,235,767,355,355,784,41,41,776,295,295,298,228,228,298,232,232,778,348,348,785,295,295,1,218,208,218,218,61,218,228,228,235,358,786,358,359,787,359,295,788,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p20_check : checks 6 bank3 m2p20 = true := by decide +kernel

def m2p21 : List Tagged := [
  ([15,240,61440,73489,131072,279620,559240,983040],[101,75,218,1,789,295,41,228,75,58,155,218,88,790,295,138,228,155,138,218,235,791,41,295,228,232,298,356,295,218,218,228,218,218,358,359,295,295,216,228,236]),
  ([15,240,61440,73489,131072,139810,279620,559240],[101,75,218,1,341,75,9,295,41,228,75,155,218,88,792,88,101,295,138,228,155,218,235,353,298,768,41,295,228,232,349,218,1,295,218,218,228,793,794,41,61,295]),
  ([15,240,61440,73489,139810,279620,838860,983040],[101,75,218,1,75,9,295,58,228,75,341,155,218,88,88,101,295,138,228,155,138,218,235,359,769,777,295,228,298,298,218,1,295,218,1,228,218,218,358,359,788,359,295,795,228,236]),
  ([15,240,61440,73489,139810,279620,559240,1000516],[101,75,218,1,75,9,75,58,228,75,75,341,155,218,88,88,101,88,138,228,155,88,138,218,235,359,770,216,298,228,232,341,298,218,1,1,218,218,228,1,218,358,359,624,359,795,228,236]),
  ([15,240,61440,73489,139810,279620,559240,1017992],[101,75,218,1,75,9,295,41,8,75,8,75,155,218,88,88,101,295,138,88,155,88,155,218,235,359,355,41,295,298,779,298,298,218,1,295,218,218,235,218,218,41,359,624,359,295,295,295]),
  ([15,240,73489,127249,139810,279620,559240,983040],[101,218,8,75,75,75,574,295,41,228,75,341,218,88,155,88,88,101,295,138,228,155,138,218,235,218,356,295,218,218,228,218,218,359,356,41,295,228,228,298,298,41,359,796,359,295,295,216,228,236]),
  ([15,240,69905,73489,193058,279620,559240,983040],[101,75,8,218,8,75,75,295,41,228,75,341,155,88,218,88,88,155,295,138,228,155,138,359,356,208,228,341,352,218,235,295,218,218,228,218,218,41,295,228,359,298,359,295,295,216,228,355]),
  ([15,240,61440,73489,139810,279620,559240,987409],[101,75,218,8,75,575,295,41,228,75,75,8,155,218,88,88,101,295,138,228,155,155,88,218,235,359,352,41,295,228,232,298,298,218,348,295,218,218,228,218,218,41,359,624,359,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p21_check : checks 6 bank3 m2p21 = true := by decide +kernel

def m2p22 : List Tagged := [
  ([15,240,61440,69905,73489,131072,279620,559240],[101,75,75,8,218,8,341,295,41,228,75,155,155,88,218,88,797,295,138,228,155,298,796,218,235,355,41,295,228,232,348,208,228,348,295,218,218,228,358,359,295]),
  ([15,240,61440,73489,143138,279620,559240,983040],[101,75,75,1,75,8,295,41,228,75,341,155,1,88,88,88,295,138,228,155,138,1,760,359,756,41,295,228,798,298,1,1,295,208,1,228,1,348,295,41,359,228,624,359,295,295,799,228,800]),
  ([15,240,3840,73489,193058,279620,559240,983040],[101,8,75,1,75,75,295,41,228,75,341,88,1,88,88,155,295,138,228,155,138,359,756,295,208,61,228,349,1,1,295,208,1,228,1,352,41,295,228,359,298,359,295,295,801,228,355]),
  ([15,240,3840,73489,139810,279620,587912,983040],[101,8,75,1,75,9,295,41,228,75,341,88,1,88,88,101,295,138,228,155,138,359,798,295,208,298,228,349,1,1,295,208,1,228,1,349,41,228,359,802,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,73489,131072,279620,559240],[101,8,75,75,1,341,295,41,228,75,88,155,1,88,803,295,138,228,155,757,348,295,208,61,228,1,763,355,41,295,228,802,348,295,208,1,228,358,359,295]),
  ([15,240,3840,61440,73489,139810,559240,1000516],[101,8,75,75,1,75,9,228,75,295,41,88,155,1,88,88,101,228,155,295,138,758,359,799,61,228,295,208,1,296,359,801,228,299,41,295,1,1,1,228,295,208,359,295,41,228,295]),
  ([15,240,3840,61440,73489,139810,279620,1017992],[101,8,75,75,1,75,9,295,41,228,75,88,155,1,88,88,101,295,138,228,155,759,359,800,295,208,341,228,1,764,359,355,41,295,228,298,1,1,295,208,1,228,41,228,359,228,295]),
  ([15,240,127249,143138,279620,559240,983040],[101,101,455,75,298,75,75,1,75,218,218,75,8,486,8,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,1,1,155,88,681,88,218,218,88,88,658,88,295,295,88,138,742,138,228,228,88,155,751,155,138,698,138,218,218,1,1,235,1,1,41,1,295,295,298,228,228,1,228,228,804,1,341,1,298,348,298,295,295,359,218,41,218,218,61,218,228,228,359,218,805,218,218,341,218,295,806,295,295,341,295,296,807,296,228,341,228,808,810,809])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p22_check : checks 6 bank3 m2p22 = true := by decide +kernel

def m2p23 : List Tagged := [
  ([15,240,69905,127249,143138,279620,559240,983040],[101,75,8,75,75,218,8,295,41,228,75,341,155,88,155,88,218,88,295,138,228,155,138,218,356,208,228,341,348,218,235,41,295,228,228,298,298,295,218,218,228,218,218,295,295,296,228,811]),
  ([15,240,61440,127249,143138,279620,559240,983040],[101,75,75,75,218,8,295,41,228,75,341,155,1,88,218,88,295,138,228,155,138,218,235,41,295,228,233,353,218,1,1,295,228,228,1,348,295,218,218,228,218,218,295,295,812,228,813]),
  ([15,240,69905,143138,196386,279620,559240,983040],[101,75,1,75,8,75,75,295,41,228,75,341,1,88,88,88,88,88,295,138,228,155,138,1,1,1,1,208,228,1,348,295,41,61,228,235,341,41,295,298,228,298,298,295,295,814,228,815]),
  ([15,240,16384,69905,143138,279620,559240,983040],[101,816,75,1,218,8,75,41,228,75,341,817,1,88,218,88,41,138,228,155,138,818,819,820,298,218,1,208,228,1,348,41,218,218,228,218,218,821,41,822,228,823]),
  ([15,240,69905,143138,279620,559240,587912,983040],[101,75,1,218,8,295,41,8,75,8,75,341,1,88,218,88,295,138,88,155,88,155,138,218,1,208,824,1,804,1,348,295,218,218,359,218,359,218,218,295,41,295,295,299,341,825,298,298]),
  ([15,240,61440,143138,279620,349525,559240,983040],[101,75,218,8,75,58,75,1,228,75,341,155,218,88,88,138,1,88,228,155,138,218,235,208,298,1,298,228,233,298,359,218,1,218,218,228,218,218,826,208,827,228,1,348,228,828]),
  ([15,240,61440,143138,279620,559240,629145,983040],[101,75,218,8,295,41,228,75,58,75,341,155,218,88,295,138,228,155,1,88,138,218,235,41,295,228,824,1,804,298,295,218,218,228,218,1,218,218,295,295,295,829,228,830,1,348]),
  ([15,240,61440,143138,279620,559240,983040,987409],[101,75,218,8,295,41,228,75,58,75,1,155,218,88,295,138,228,155,138,1,88,218,235,41,295,228,233,298,1,298,295,218,218,228,218,218,218,218,295,295,831,295,208,228,832,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p23_check : checks 6 bank3 m2p23 = true := by decide +kernel

def m2p24 : List Tagged := [
  ([15,240,61440,69905,131072,143138,279620,559240],[101,75,75,1,341,218,8,295,41,228,75,155,1,88,833,218,88,295,138,228,155,1,805,353,218,235,41,295,228,233,348,218,1,208,228,834,835,295,218,218,228,295]),
  ([15,240,61440,69905,143138,279620,838860,983040],[101,75,75,1,218,8,295,58,228,75,341,155,1,88,218,88,295,138,228,155,138,1,806,218,235,821,295,228,298,298,218,1,826,228,1,348,295,218,359,228,218,218,295,836,228,837]),
  ([15,240,61440,69905,143138,559240,1000516],[101,101,456,75,501,75,75,541,75,1,1,8,218,218,75,8,487,8,228,228,8,75,61,75,295,295,75,41,41,58,155,682,155,1,1,155,88,718,88,218,218,88,88,659,88,228,228,88,155,752,155,295,295,88,138,699,138,1,1,298,296,812,296,218,218,298,235,235,814,228,228,298,299,233,299,41,41,822,295,295,298,218,218,1,1,216,1,228,228,829,295,295,1,208,208,838,218,61,218,228,228,359,295,295,235,218,41,218,228,295,228,295,295,839]),
  ([15,240,61440,69905,143138,559240,983040,1000516],[101,75,75,1,218,8,228,75,58,295,41,155,1,88,218,88,228,155,138,295,138,1,296,218,235,228,299,298,41,295,218,1,228,1,831,295,208,218,228,218,218,295,218,228,840,228,295]),
  ([15,240,61440,69905,143138,279620,559240,1000516],[101,75,75,1,218,8,75,58,228,75,75,341,155,1,88,218,88,88,138,228,155,88,138,1,807,218,235,822,298,228,233,341,298,218,1,827,228,1,348,359,218,218,228,235,218,836,228,837]),
  ([15,240,61440,69905,143138,279620,1017992],[101,101,457,75,502,75,75,542,75,1,1,8,218,218,75,8,488,8,295,295,75,41,41,58,228,228,8,75,341,75,155,683,155,1,1,155,88,719,88,218,218,88,88,660,88,295,295,88,138,743,138,228,228,88,155,700,155,1,1,298,808,813,811,218,218,298,235,235,815,41,41,823,295,295,298,228,228,298,298,233,298,218,218,1,1,236,1,208,208,828,228,228,1,228,228,841,295,295,359,218,41,218,218,61,218,228,228,218,228,228,295,295,837,295]),
  ([15,240,61440,69905,143138,279620,983040,1017992],[101,75,75,1,218,8,295,41,58,228,75,155,1,88,218,88,295,138,138,228,155,1,809,218,235,41,295,298,228,298,218,1,208,1,832,228,228,295,218,218,218,218,228,295,840,228,295]),
  ([15,240,61440,69905,143138,279620,559240,1017992],[101,75,75,1,218,8,295,41,8,75,8,75,155,1,88,218,88,295,138,88,155,88,155,1,810,218,235,41,295,298,825,298,298,218,1,208,830,1,348,295,218,218,359,218,218,295,295,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p24_check : checks 6 bank3 m2p24 = true := by decide +kernel

def m2p25 : List Tagged := [
  ([15,240,127249,139810,143138,279620,559240,983040],[101,75,75,75,13,218,8,295,41,228,75,341,1,88,88,101,218,88,295,138,228,155,138,1,1,218,1,1,295,228,228,1,298,41,61,805,341,295,218,218,228,218,218,295,295,296,228,842]),
  ([15,240,69905,143138,193058,279620,559240,983040],[101,75,1,218,8,75,75,295,41,228,75,341,1,88,218,88,88,155,295,138,228,155,138,218,1,1,1,208,228,1,843,218,235,295,218,218,228,218,218,41,295,228,61,298,298,295,295,844,228,845]),
  ([15,240,61440,139810,143138,279620,559240,987409],[101,75,75,618,218,8,295,41,228,75,75,1,155,88,101,218,88,295,138,228,155,1,88,298,843,218,235,41,295,228,233,1,298,41,61,1,1,295,218,218,228,218,218,295,295,208,228,228]),
  ([15,240,61440,69905,139810,143138,559240,1000516],[101,75,75,1,75,619,218,8,228,75,295,41,155,1,88,88,101,218,88,228,155,295,138,1,296,298,844,218,235,228,299,41,295,1,218,1,228,295,208,61,295,41,218,228,295,218,228,295]),
  ([15,240,61440,69905,139810,143138,279620,1017992],[101,75,75,1,75,620,218,8,295,41,228,75,155,1,88,88,101,218,88,295,138,228,155,1,842,298,845,218,235,41,295,228,298,1,218,1,208,228,228,41,228,341,295,218,218,228,228,295]),
  ([15,240,3840,127249,143138,279620,559240,983040],[101,8,75,75,75,8,295,41,228,75,341,88,1,88,88,88,295,138,228,155,138,1,760,295,208,61,228,348,1,1,1,295,228,228,1,298,295,41,359,228,625,359,295,295,296,228,846]),
  ([15,240,3840,69905,143138,279620,587912,983040],[101,8,75,1,75,8,295,41,228,75,341,88,1,88,88,88,295,138,228,155,138,1,798,295,208,298,228,348,1,1,208,228,228,1,348,295,41,359,228,628,359,228,295,295,299,228,298]),
  ([15,240,3840,61440,69905,143138,559240,1000516],[101,8,75,75,1,75,8,228,75,295,41,88,155,1,88,88,88,228,155,295,138,761,1,799,61,228,295,208,1,296,359,765,228,299,41,295,1,1,228,295,208,359,228,295,41,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p25_check : checks 6 bank3 m2p25 = true := by decide +kernel

def m2p26 : List Tagged := [
  ([15,240,3840,61440,69905,143138,279620,1017992],[101,8,75,75,1,75,8,295,41,228,75,88,155,1,88,88,88,295,138,228,155,762,1,800,295,208,341,228,1,846,359,355,41,295,228,298,1,1,208,228,228,295,41,61,228,228,295]),
  ([15,240,3840,139810,279620,559240,653721,983040],[101,8,75,13,295,41,228,75,298,75,341,88,88,101,295,138,228,155,1,88,138,218,804,295,218,218,228,218,235,218,41,359,1,1,847,359,295,1,295,295,299,228,848,1,298]),
  ([15,240,3840,127249,131072,279620,559240],[101,101,458,8,489,8,75,298,75,75,1,75,341,341,849,295,295,75,41,41,58,228,228,8,75,61,75,88,661,88,1,1,155,88,684,88,850,852,851,295,295,88,138,744,138,228,228,88,155,753,155,218,1,218,235,763,235,348,348,853,295,295,235,218,208,218,218,61,218,228,228,235,348,348,854,1,41,1,295,295,298,228,228,1,228,228,847,358,855,358,359,856,359,295,857,295]),
  ([15,240,3840,127249,131072,279620,559240,983040],[101,8,75,75,858,295,41,228,75,58,88,1,88,859,295,138,228,155,138,218,235,860,295,218,218,228,218,356,1,295,228,228,1,298,358,359,295,295,296,228,861]),
  ([15,240,3840,127249,131072,139810,279620,559240],[101,8,75,75,341,75,13,295,41,228,75,88,1,88,862,88,101,295,138,228,155,218,235,349,218,805,295,218,218,228,353,1,1,1,295,228,228,863,864,41,61,295]),
  ([15,240,3840,127249,139810,279620,838860,983040],[101,8,75,75,75,13,295,58,228,75,341,88,1,88,88,101,295,138,228,155,138,218,235,218,806,295,218,61,228,218,1,1,1,295,228,228,1,298,358,359,857,359,295,865,228,866]),
  ([15,240,3840,127249,139810,279620,559240,1000516],[101,8,75,75,75,13,75,58,228,75,75,341,88,1,88,88,101,88,138,228,155,88,138,218,235,218,807,235,218,218,228,235,218,1,1,1,298,228,228,1,298,358,359,625,359,865,228,866]),
  ([15,240,3840,127249,139810,279620,1017992],[101,101,459,8,490,8,75,298,75,75,1,75,75,359,75,13,626,13,295,295,75,41,41,58,228,228,8,75,341,75,88,662,88,1,1,155,88,685,88,88,359,88,101,732,101,295,295,88,138,745,138,228,228,88,155,702,155,218,1,218,235,764,235,218,359,218,808,846,842,295,295,235,218,208,218,218,341,218,228,228,218,1,359,1,1,355,1,1,41,1,295,295,298,228,228,1,228,228,298,41,41,358,228,228,861,359,341,359,228,228,295,295,866,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p26_check : checks 6 bank3 m2p26 = true := by decide +kernel

def m2p27 : List Tagged := [
  ([15,240,3840,127249,139810,279620,983040,1017992],[101,8,75,75,75,13,295,41,58,228,75,88,1,88,88,101,295,138,138,228,155,218,235,218,809,295,218,218,218,228,1,1,1,295,1,298,228,228,41,861,359,228,359,295,296,228,295]),
  ([15,240,3840,127249,139810,279620,559240,1017992],[101,8,75,75,75,13,295,41,8,75,8,75,88,1,88,88,101,295,138,88,155,88,155,218,235,218,810,295,218,218,235,218,218,1,1,1,295,1,848,1,298,41,359,625,359,295,295,295]),
  ([15,240,3840,127249,139810,279620,559240,987409],[101,8,75,75,75,580,295,41,228,75,75,8,88,155,88,88,101,295,138,228,155,155,88,218,235,218,348,295,218,218,228,218,218,359,348,41,295,228,228,298,298,41,359,625,359,295,295,208,228,228]),
  ([15,240,3840,69905,127249,131072,279620,559240],[101,8,75,8,75,75,341,295,41,228,75,88,155,88,155,88,867,295,138,228,155,218,796,218,235,348,295,218,218,228,348,208,228,348,41,295,228,228,358,359,295]),
  ([15,240,3840,69905,127249,139810,279620,1017992],[101,8,75,8,75,75,75,581,295,41,228,75,88,155,88,155,88,88,101,295,138,228,155,218,236,218,235,218,811,295,218,218,228,356,208,228,228,359,355,41,295,228,228,41,228,359,228,295]),
  ([15,240,3840,127249,193058,279620,559240,983040],[101,8,75,75,75,75,295,41,228,75,341,88,1,88,88,155,295,138,228,155,138,218,235,218,235,295,218,218,228,218,1,1,1,295,228,228,1,355,41,295,228,359,625,359,295,295,868,228,355]),
  ([15,240,3840,127249,139810,279620,587912,983040],[101,8,75,75,75,13,295,41,228,75,341,88,1,88,88,101,295,138,228,155,138,218,235,218,233,295,218,218,228,218,1,1,1,295,228,228,1,353,41,228,359,869,359,228,295,295,870,228,353]),
  ([15,240,3840,61440,127249,131072,279620,559240],[101,8,75,75,75,341,295,41,228,75,88,155,1,88,871,295,138,228,155,235,218,235,348,295,218,218,228,355,41,295,228,869,348,1,295,228,228,358,359,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p27_check : checks 6 bank3 m2p27 = true := by decide +kernel

def m2p28 : List Tagged := [
  ([15,240,3840,61440,127249,139810,559240,1000516],[101,8,75,75,75,75,13,228,75,295,41,88,155,1,88,88,101,228,155,295,138,235,218,235,218,812,218,228,295,218,359,868,228,870,41,295,1,1,228,228,1,295,359,295,41,228,295]),
  ([15,240,3840,61440,127249,139810,279620,1017992],[101,8,75,75,75,75,13,295,41,228,75,88,155,1,88,88,101,295,138,228,155,235,218,235,218,813,295,218,218,228,359,355,41,295,228,353,1,1,1,295,228,228,41,228,359,228,295]),
  ([15,240,3840,193058,279620,349525,559240,983040],[101,8,75,75,75,58,75,1,228,75,341,88,88,155,88,138,1,88,228,155,138,218,235,235,218,1,218,218,228,218,359,298,1,1,228,359,298,359,872,208,873,228,1,352,228,355]),
  ([15,240,3840,193058,279620,559240,629145,983040],[101,8,75,75,295,41,228,75,58,75,341,88,88,155,295,138,228,155,1,88,138,218,235,295,218,218,228,218,235,218,41,295,228,359,1,1,298,359,295,295,295,874,228,355,1,355]),
  ([15,240,3840,193058,279620,559240,983040,987409],[101,8,75,75,295,41,228,75,58,75,1,88,88,155,295,138,228,155,138,1,88,218,235,295,218,218,228,218,218,218,41,295,228,359,298,359,1,1,295,295,875,295,208,228,876,228,228]),
  ([15,240,3840,69905,131072,193058,279620,559240],[101,8,75,1,341,75,75,295,41,228,75,88,1,88,877,88,155,295,138,228,155,218,768,349,218,235,295,218,218,228,352,1,1,208,228,878,355,41,295,228,61,295]),
  ([15,240,3840,69905,193058,279620,838860,983040],[101,8,75,1,75,75,295,58,228,75,341,88,1,88,88,155,295,138,228,155,138,218,769,218,235,295,218,61,228,218,1,1,872,228,1,352,359,295,228,359,298,359,295,879,228,355]),
  ([15,240,3840,69905,193058,559240,1000516],[101,101,460,8,491,8,75,543,75,1,1,8,75,359,75,75,503,75,228,228,8,75,61,75,295,295,75,41,41,58,88,663,88,1,1,155,88,720,88,88,359,88,155,686,155,228,228,88,155,754,155,295,295,88,138,703,138,218,1,218,216,801,216,218,359,218,235,765,235,218,61,218,228,228,235,295,295,235,218,208,218,1,359,1,1,296,1,228,228,874,295,295,1,208,208,880,228,228,359,359,61,359,41,41,881,295,295,359,228,295,228,295,295,882])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p28_check : checks 6 bank3 m2p28 = true := by decide +kernel

def m2p29 : List Tagged := [
  ([15,240,3840,69905,193058,559240,983040,1000516],[101,8,75,1,75,75,228,75,58,295,41,88,1,88,88,155,228,155,138,295,138,218,216,218,235,218,228,218,295,218,1,1,228,1,875,295,208,228,359,298,359,41,295,228,883,228,295]),
  ([15,240,3840,69905,193058,279620,559240,1000516],[101,8,75,1,75,75,75,58,228,75,75,341,88,1,88,88,155,88,138,228,155,88,138,218,770,218,235,235,218,218,228,235,218,1,1,873,228,1,352,359,298,228,359,884,359,879,228,355]),
  ([15,240,3840,69905,193058,279620,983040,1017992],[101,8,75,1,75,75,295,41,58,228,75,88,1,88,88,155,295,138,138,228,155,218,236,218,235,295,218,218,218,228,1,1,208,1,876,228,228,41,295,298,359,228,359,295,883,228,295]),
  ([15,240,3840,139810,193058,279620,559240,987409],[101,8,75,621,75,75,295,41,228,75,75,1,88,88,101,88,155,295,138,228,155,1,88,218,843,218,235,295,218,218,228,218,218,41,61,1,1,41,295,228,61,1,1,295,295,208,228,228]),
  ([15,240,3840,69905,139810,193058,559240,1000516],[101,8,75,1,75,622,75,75,228,75,295,41,88,1,88,88,101,88,155,228,155,295,138,218,216,218,844,218,235,218,228,295,218,1,1,1,228,295,208,61,295,41,228,61,41,295,228,295]),
  ([15,240,3840,69905,139810,193058,279620,1017992],[101,8,75,1,75,623,75,75,295,41,228,75,88,1,88,88,101,88,155,295,138,228,155,218,236,218,845,218,235,295,218,218,228,1,1,1,208,228,228,41,228,341,41,295,228,298,228,295]),
  ([15,240,3840,69905,193058,279620,587912,983040],[101,8,75,1,75,75,295,41,228,75,341,88,1,88,88,155,295,138,228,155,138,218,232,218,235,295,218,218,228,218,1,1,208,228,228,1,352,41,295,228,359,628,359,228,295,295,885,228,355]),
  ([15,240,3840,61440,69905,193058,559240,1000516],[101,8,75,75,1,75,75,228,75,295,41,88,155,1,88,88,155,228,155,295,138,235,218,216,218,235,218,228,295,218,1,868,228,885,41,295,1,1,228,295,208,228,359,41,295,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p29_check : checks 6 bank3 m2p29 = true := by decide +kernel

def m2p30 : List Tagged := [
  ([240,3840,16399,69905,139810,279620,559240,983040],[88,101,1,88,88,101,41,138,228,155,138,8,218,771,218,816,41,218,218,228,218,75,1,75,588,75,41,228,75,298,1,208,228,1,886,41,359,887,359,888,41,889,228,890]),
  ([15,3840,16624,69905,139810,279620,559240,983040],[8,101,75,1,75,585,75,41,228,75,341,88,218,772,218,817,41,218,218,228,218,1,88,88,101,41,138,228,155,138,1,208,228,1,891,41,359,892,359,893,41,894,228,895]),
  ([15,240,20224,69905,139810,279620,559240,983040],[101,8,75,1,75,586,75,41,228,75,341,88,1,88,88,101,41,138,228,155,138,218,773,218,819,41,218,218,228,218,1,208,228,1,896,41,359,897,359,898,41,899,228,900]),
  ([15,240,3840,86289,139810,279620,559240,983040],[101,8,75,1,75,587,75,41,228,75,341,88,1,88,88,101,41,138,228,155,138,218,773,218,818,41,218,218,228,218,1,1,298,228,1,298,41,359,901,359,902,41,296,228,903]),
  ([15,240,3840,69905,156194,279620,559240,983040],[101,8,75,1,75,588,75,41,228,75,341,88,1,88,88,101,41,138,228,155,138,218,774,218,819,41,218,218,228,218,1,208,228,1,904,41,41,359,298,359,905,41,906,228,907]),
  ([15,240,3840,69905,139810,279620,575624,983040],[101,8,75,1,75,589,295,41,228,75,341,88,1,88,88,101,295,138,228,155,138,218,775,218,820,295,218,218,228,218,1,208,228,1,908,41,359,909,359,228,295,295,299,228,298]),
  ([15,240,3840,16384,139810,279620,559240,987409],[101,8,886,75,590,75,41,228,75,75,1,88,891,88,101,41,138,228,155,1,88,896,218,348,41,218,218,228,218,218,904,908,298,41,359,1,1,910,1,208,228,228]),
  ([15,240,3840,16384,69905,131072,279620,559240],[101,8,887,75,1,341,75,41,228,75,88,892,1,88,911,41,138,228,155,897,218,776,348,41,218,218,228,901,884,909,348,208,228,358,359,912])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p30_check : checks 6 bank3 m2p30 = true := by decide +kernel

def m2p31 : List Tagged := [
  ([15,240,3840,16384,69905,139810,838860,983040],[101,8,888,75,1,75,591,228,75,341,88,893,1,88,88,101,228,155,138,898,218,777,218,821,41,228,218,902,905,298,1,228,1,910,41,912,359,228,913]),
  ([15,240,3840,16384,69905,139810,559240,1000516],[101,8,889,75,1,75,592,228,75,75,41,88,894,1,88,88,101,228,155,41,138,899,218,216,218,822,218,228,41,218,296,906,299,1,228,1,208,359,41,41,228,913]),
  ([15,240,3840,16384,69905,139810,279620,1017992],[101,8,890,75,1,75,593,75,41,228,75,88,895,1,88,88,101,41,138,228,155,900,218,236,218,823,41,218,218,228,903,907,298,1,208,228,228,41,228,359,228,913]),
  ([15,240,3840,139810,279620,349525,587912,983040],[101,8,75,73,75,58,75,1,228,75,341,88,88,101,88,138,1,88,228,155,138,218,233,235,218,1,218,218,228,218,358,1,228,359,914,359,228,298,208,915,228,228,1,916,228,298]),
  ([15,240,3840,139810,279620,587912,653721,983040],[101,8,75,13,295,41,228,75,58,75,341,88,88,101,295,138,228,155,1,88,138,218,233,295,218,218,228,218,235,218,41,228,359,1,1,917,359,228,295,1,295,295,299,228,353,1,353]),
  ([15,240,3840,139810,279620,587912,987409],[101,101,461,8,492,8,75,359,75,73,627,73,295,295,75,41,41,58,228,228,8,75,61,75,75,341,75,1,1,8,88,664,88,88,359,88,101,733,101,295,295,88,138,746,138,228,228,88,155,687,155,1,1,155,88,704,88,218,359,218,348,348,233,295,295,235,218,208,218,218,298,218,228,228,235,218,1,218,218,349,218,41,41,358,228,228,359,359,61,359,1,1,918,1,1,359,228,228,41,295,298,295,295,1,295,208,916,208,228,1,228,228,353,228]),
  ([15,240,3840,139810,279620,587912,983040,987409],[101,8,75,73,295,41,228,75,58,75,1,88,88,101,295,138,228,155,138,1,88,218,233,295,218,218,228,218,218,218,41,228,359,918,359,1,1,228,295,295,299,295,208,228,298,228,228]),
  ([15,240,3840,69905,139810,279620,587912,987409],[101,8,75,8,75,73,295,41,228,75,75,8,88,155,88,88,101,295,138,228,155,155,88,218,232,218,348,295,218,218,228,218,218,348,208,228,228,41,228,359,628,359,228,295,295,208,228,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p31_check : checks 6 bank3 m2p31 = true := by decide +kernel

def m2p32 : List Tagged := [
  ([15,240,3840,69905,131072,279620,587912],[101,101,462,8,493,8,75,544,75,1,1,8,341,341,919,295,295,75,41,41,58,228,228,8,75,61,75,88,665,88,1,1,155,88,721,88,920,922,921,295,295,88,138,747,138,228,228,88,155,688,155,218,1,218,232,802,232,348,348,923,295,295,235,218,208,218,218,298,218,228,228,235,348,348,924,208,208,914,228,228,1,228,228,917,358,925,358,359,926,359,228,228,41,295,298,295]),
  ([15,240,3840,69905,131072,279620,587912,983040],[101,8,75,1,927,295,41,228,75,58,88,1,88,928,295,138,228,155,138,218,232,929,295,218,218,228,218,356,208,228,228,1,918,358,359,228,295,295,299,228,298]),
  ([15,240,3840,69905,131072,139810,279620,587912],[101,8,75,1,341,75,73,295,41,228,75,88,1,88,930,88,101,295,138,228,155,218,232,349,218,233,295,218,218,228,931,1,208,228,228,932,353,41,228,61,228,295]),
  ([15,240,3840,69905,139810,279620,587912,1000516],[101,8,75,1,75,73,75,58,228,75,75,341,88,1,88,88,101,88,138,228,155,88,138,218,232,218,233,235,218,218,228,235,218,1,915,228,228,1,916,358,228,359,628,359,228,298,228,298]),
  ([15,240,3840,139810,279620,587912,629145,983040],[101,8,75,594,295,41,228,75,58,75,341,88,88,101,295,138,228,155,1,88,138,218,824,295,218,218,228,218,235,218,41,228,359,1,933,359,228,295,295,295,299,1,228,228,298,1,934]),
  ([15,240,3840,139810,279620,559240,587912,987409],[101,8,75,595,295,41,8,75,8,75,75,1,88,88,101,295,138,88,155,88,155,1,88,218,348,295,218,218,235,218,235,218,218,41,359,359,359,1,1,295,41,295,295,208,1,934,1,298]),
  ([15,240,3840,69905,131072,279620,559240,587912],[101,8,75,1,341,295,41,8,75,8,75,88,1,88,935,295,138,88,155,88,155,218,778,348,295,218,218,235,218,235,348,208,933,1,847,358,359,359,295,41,295]),
  ([15,240,3840,69905,139810,279620,587912,1017992],[101,8,75,1,75,596,295,41,8,75,8,75,88,1,88,88,101,295,138,88,155,88,155,218,779,218,825,295,218,218,235,218,218,1,208,1,848,1,934,41,359,359,628,359,41,295,295,295,298,298])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p32_check : checks 6 bank3 m2p32 = true := by decide +kernel

def m2p33 : List Tagged := [
  ([15,240,3840,61440,139810,279620,587912,987409],[101,8,75,75,73,295,41,228,75,75,1,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,352,41,295,1,353,41,228,359,1,1,228,295,295,208,228,228]),
  ([15,240,3840,61440,69905,131072,279620,587912],[101,8,75,75,1,341,295,41,228,75,88,155,1,88,936,295,138,228,155,235,218,232,348,295,218,218,228,1,869,355,41,295,348,208,228,228,358,359,228,295]),
  ([15,240,3840,61440,69905,139810,587912,1000516],[101,8,75,75,1,75,73,228,75,295,41,88,155,1,88,88,101,228,155,295,138,235,218,232,218,233,218,228,295,218,1,870,359,885,41,295,1,228,228,295,208,228,359,295,41,228,295]),
  ([15,240,3840,61440,131072,279620,559240,987409],[101,8,75,937,295,41,228,75,75,1,88,155,938,295,138,228,155,1,88,235,348,295,218,218,228,218,218,352,41,295,228,918,1,298,358,359,295,295,208,228,228]),
  ([15,240,3840,61440,139810,279620,838860,987409],[101,8,75,75,605,295,58,228,75,75,1,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,61,228,218,218,359,352,910,295,228,298,1,298,358,359,1,1,295,939,228,228]),
  ([15,240,3840,61440,139810,279620,559240,1004885],[101,8,75,75,599,75,58,228,75,75,1,88,155,88,101,88,138,228,155,1,88,235,218,348,235,218,218,228,1,218,359,352,208,298,228,916,1,298,358,359,1,1,939,228,228]),
  ([15,240,3840,61440,139810,279620,559240,1022361],[101,8,75,75,603,295,41,228,75,341,75,88,155,88,101,295,138,228,155,1,88,235,218,348,295,218,218,228,218,218,359,355,41,295,228,934,1,298,41,359,1,1,295,295,295]),
  ([15,240,3840,61440,139810,559240,987409,1000516],[101,8,75,75,606,228,75,75,1,295,41,88,155,88,101,228,155,1,88,295,138,235,218,831,218,228,218,218,295,218,359,875,228,299,1,298,41,295,359,1,1,295,41,228,228,228,295,295,208])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p33_check : checks 6 bank3 m2p33 = true := by decide +kernel

def m2p34 : List Tagged := [
  ([15,240,3840,61440,139810,279620,987409,1017992],[101,8,75,75,607,295,41,75,1,228,75,88,155,88,101,295,138,1,88,228,155,235,218,832,295,218,218,218,218,228,359,876,41,295,1,298,228,298,41,1,1,228,359,295,208,228,295,228,228]),
  ([240,3840,61440,69905,131072,131087,279620,559240],[88,155,1,88,940,101,295,138,228,155,235,218,780,941,8,295,218,218,228,1,849,942,75,41,295,228,919,943,75,1,208,228,944,945,295,41,228,75,295]),
  ([15,3840,61440,69905,131312,279620,559240],[8,494,8,75,504,75,75,546,75,1,1,8,101,101,946,295,295,75,41,41,58,228,228,8,75,61,75,235,766,235,218,1,218,781,803,797,88,88,947,295,295,235,218,208,218,218,61,218,228,228,235,1,1,298,850,871,867,155,155,948,41,41,911,295,295,298,228,228,298,920,936,935,1,155,1,88,88,949,208,208,950,228,228,951,295,295,88,138,952,138,228,228,88,155,953,155,295,954,295]),
  ([15,3840,61440,69905,131072,131312,279620,559240],[8,75,75,1,940,101,295,41,228,75,235,218,782,955,88,295,218,218,228,1,851,956,155,41,295,228,921,957,1,88,208,228,958,959,295,138,228,155,295]),
  ([15,240,3840,61440,69905,131312,279620,559240],[463,8,75,75,1,341,295,41,228,75,666,689,1,722,295,748,228,755,235,218,783,348,295,218,218,228,1,852,355,41,295,228,922,1,348,208,228,295,358,228,359,295]),
  ([15,240,61440,69905,131072,134912,279620,559240],[101,75,75,1,941,8,295,41,228,75,155,1,88,955,88,295,138,228,155,1,853,960,235,41,295,228,923,348,218,785,208,228,961,962,295,218,218,228,295]),
  ([15,240,3840,69905,131072,192512,279620,559240],[101,8,75,1,942,75,295,41,228,75,88,1,88,956,155,295,138,228,155,218,784,960,235,295,218,218,228,352,1,854,208,228,963,355,41,295,228,926,295]),
  ([15,240,3840,61440,131072,200977,279620,559240],[101,8,75,943,75,1,295,41,228,75,88,155,957,1,88,295,138,228,155,235,348,218,785,295,218,218,228,352,1,854,41,295,228,924,964,965,208,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p34_check : checks 6 bank3 m2p34 = true := by decide +kernel

def m2p35 : List Tagged := [
  ([15,240,3840,61440,131072,279620,349525,559240],[101,8,75,341,75,58,75,1,228,75,88,155,950,88,138,1,88,228,155,235,348,235,218,1,218,218,228,355,208,298,1,298,228,914,358,348,359,966,228]),
  ([15,240,3840,61440,131072,279620,559240,629145],[101,8,75,341,295,41,228,75,58,75,88,155,951,295,138,228,155,1,88,235,348,295,218,218,228,218,235,355,41,295,228,933,1,847,358,359,359,295,295]),
  ([15,240,3840,61440,69905,131072,410692,559240],[101,8,75,75,1,944,295,41,228,75,88,155,1,88,958,295,138,228,155,235,218,786,961,295,218,218,228,1,855,963,41,295,228,925,964,208,228,967,295]),
  ([15,240,3840,61440,69905,131072,279620,690312],[101,8,75,75,1,945,295,41,228,75,88,155,1,88,959,295,138,228,155,235,218,787,962,295,218,218,228,1,856,355,41,295,228,926,965,208,228,967,295]),
  ([15,240,3840,61440,69905,131072,279620,838860],[101,8,75,75,1,341,295,58,228,75,88,155,1,88,954,295,138,228,155,235,218,788,348,295,218,61,228,1,857,355,912,295,228,298,348,966,228,358,359]),
  ([15,3840,61440,69905,131312,139810,279620,559240],[8,75,75,1,101,75,608,295,41,228,75,235,218,792,88,218,833,295,218,218,228,1,862,155,298,877,41,295,228,930,1,88,1,208,228,88,101,295,138,228,155,41,61,295]),
  ([15,240,3840,61440,139810,200977,279620,559240],[101,8,75,75,609,75,1,295,41,228,75,88,155,88,101,1,88,295,138,228,155,235,218,348,218,349,295,218,218,228,298,352,1,353,41,295,228,931,1,1,41,61,208,228,295]),
  ([15,240,3840,61440,69905,139810,410692,559240],[101,8,75,75,1,75,610,295,41,228,75,88,155,1,88,88,101,295,138,228,155,235,218,793,218,834,295,218,218,228,1,863,298,878,41,295,228,932,1,208,228,295,41,61,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p35_check : checks 6 bank3 m2p35 = true := by decide +kernel

def m2p36 : List Tagged := [
  ([15,240,3840,61440,69905,139810,279620,690312],[101,8,75,75,1,75,611,295,41,228,75,88,155,1,88,88,101,295,138,228,155,235,218,794,218,835,295,218,218,228,1,864,359,355,41,295,228,353,1,208,228,41,228,359,295]),
  ([240,3840,61440,69905,131087,279620,559240,983040],[88,155,1,88,101,295,138,228,155,138,235,218,789,8,295,218,218,228,218,1,858,75,41,295,228,927,298,75,1,208,228,1,937,295,41,228,75,75,359,295,295,968,228,969]),
  ([15,3840,61440,69905,131312,279620,559240,983040],[8,75,75,1,101,295,41,228,75,58,235,218,790,88,295,218,218,228,218,1,859,155,41,295,228,928,298,1,88,208,228,1,938,295,138,228,155,88,359,295,295,970,228,971]),
  ([15,240,61440,69905,134912,279620,559240,983040],[101,75,75,1,8,295,41,228,75,58,155,1,88,88,295,138,228,155,138,1,860,235,41,295,228,929,298,218,356,208,228,1,348,295,218,218,228,218,218,295,295,972,228,973]),
  ([15,240,3840,69905,192512,279620,559240,983040],[101,8,75,1,75,295,41,228,75,58,88,1,88,155,295,138,228,155,138,218,791,235,295,218,218,228,218,1,356,208,228,1,352,41,295,228,359,298,359,295,295,974,228,355]),
  ([15,240,3840,61440,69905,131072,559240,1000516],[101,8,75,75,1,968,228,75,295,41,88,155,1,88,970,228,155,295,138,235,218,216,972,218,228,295,218,1,296,974,228,299,41,295,356,228,295,208,359,228,295]),
  ([15,240,3840,61440,69905,131072,279620,1017992],[101,8,75,75,1,969,295,41,228,75,88,155,1,88,971,295,138,228,155,235,218,236,973,295,218,218,228,1,861,355,41,295,228,298,356,208,228,228,358,228,295]),
  ([15,240,3840,61440,139810,559240,629145,1000516],[101,8,75,75,601,228,75,58,75,295,41,88,155,88,101,228,155,1,88,295,138,235,218,829,218,228,218,235,295,218,359,874,228,299,1,299,41,295,359,1,295,41,228,295,295,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p36_check : checks 6 bank3 m2p36 = true := by decide +kernel

def m2p37 : List Tagged := [
  ([15,240,3840,61440,139810,559240,1000516,1004885],[101,8,75,75,614,228,75,75,58,75,1,88,155,88,101,228,155,88,138,1,88,235,218,838,218,228,235,218,1,218,359,880,228,299,208,298,1,298,359,208,359,1,1,228,975,228,228]),
  ([15,240,3840,61440,69905,139810,1000516,1035468],[101,8,75,75,1,75,615,295,58,228,75,88,155,1,88,88,101,295,138,228,155,235,218,216,218,839,295,218,61,228,1,296,359,882,913,295,228,298,1,295,975,228,228,295,359,228,359]),
  ([15,240,3840,61440,139810,349525,559240,1000516],[101,8,75,75,598,75,1,228,75,75,341,88,155,88,101,1,88,228,155,88,138,235,218,827,1,218,218,228,235,218,359,873,1,298,228,915,208,298,1,359,208,359,228,1,208,228,976]),
  ([15,240,3840,61440,69905,139810,838860,1000516],[101,8,75,75,1,75,612,228,75,295,341,88,155,1,88,88,101,228,155,295,138,235,218,795,218,836,61,228,295,218,1,865,359,879,228,298,341,295,1,228,295,939,359,295,359,228,295]),
  ([15,240,3840,61440,69905,139810,279620,1035468],[101,8,75,75,1,75,613,295,58,228,75,88,155,1,88,88,101,295,138,228,155,235,218,236,218,837,295,218,341,228,1,866,359,355,913,295,228,298,1,976,228,228,358,228,359]),
  ([15,240,3840,61440,69905,139810,1000516,1017992],[101,8,75,75,1,75,616,295,41,228,75,88,155,1,88,88,101,295,138,228,155,235,218,216,218,840,295,218,218,228,1,296,359,883,41,295,228,298,1,295,208,228,228,295,41,228,359,228,295]),
  ([15,240,3840,61440,139810,279620,349525,1017992],[101,8,75,75,600,75,58,75,1,228,75,88,155,88,101,88,138,1,88,228,155,235,218,828,235,218,1,218,218,228,359,355,208,298,1,298,228,298,358,1,228,359,228,976,228,228]),
  ([15,240,3840,61440,139810,279620,1017992,1022361],[101,8,75,75,617,295,41,228,75,58,75,88,155,88,101,295,138,228,155,1,88,235,218,841,295,218,218,228,218,218,359,355,41,295,228,298,1,298,41,228,359,1,1,228,295,295,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p37_check : checks 6 bank3 m2p37 = true := by decide +kernel

def m2p38 : List Tagged := [
  ([15,240,3840,61440,139810,279620,629145,1017992],[101,8,75,75,602,295,41,58,75,228,75,88,155,88,101,295,138,1,88,228,155,235,218,830,295,218,218,235,218,228,359,355,41,295,1,848,228,298,41,1,228,359,295,228,295,1,228]),
  ([15,240,3840,61440,139810,349525,838860,983040],[101,8,75,75,597,295,1,228,75,341,88,155,88,101,295,88,228,155,138,235,218,826,295,218,61,228,218,359,872,1,295,228,298,298,1,359,966,359,228,228,295,939,228,976])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m2p38_check : checks 6 bank3 m2p38 = true := by decide +kernel

def bank2 : Array (List Wire) := (m2p0.map Prod.fst ++ m2p1.map Prod.fst ++ m2p2.map Prod.fst ++ m2p3.map Prod.fst ++ m2p4.map Prod.fst ++ m2p5.map Prod.fst ++ m2p6.map Prod.fst ++ m2p7.map Prod.fst ++ m2p8.map Prod.fst ++ m2p9.map Prod.fst ++ m2p10.map Prod.fst ++ m2p11.map Prod.fst ++ m2p12.map Prod.fst ++ m2p13.map Prod.fst ++ m2p14.map Prod.fst ++ m2p15.map Prod.fst ++ m2p16.map Prod.fst ++ m2p17.map Prod.fst ++ m2p18.map Prod.fst ++ m2p19.map Prod.fst ++ m2p20.map Prod.fst ++ m2p21.map Prod.fst ++ m2p22.map Prod.fst ++ m2p23.map Prod.fst ++ m2p24.map Prod.fst ++ m2p25.map Prod.fst ++ m2p26.map Prod.fst ++ m2p27.map Prod.fst ++ m2p28.map Prod.fst ++ m2p29.map Prod.fst ++ m2p30.map Prod.fst ++ m2p31.map Prod.fst ++ m2p32.map Prod.fst ++ m2p33.map Prod.fst ++ m2p34.map Prod.fst ++ m2p35.map Prod.fst ++ m2p36.map Prod.fst ++ m2p37.map Prod.fst ++ m2p38.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank2_ok : Excludes 7 bank2.toList := by

  unfold bank2

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m2p0_check bank3_ok) (page_excludes m2p1_check bank3_ok)) (page_excludes m2p2_check bank3_ok)) (page_excludes m2p3_check bank3_ok)) (page_excludes m2p4_check bank3_ok)) (page_excludes m2p5_check bank3_ok)) (page_excludes m2p6_check bank3_ok)) (page_excludes m2p7_check bank3_ok)) (page_excludes m2p8_check bank3_ok)) (page_excludes m2p9_check bank3_ok)) (page_excludes m2p10_check bank3_ok)) (page_excludes m2p11_check bank3_ok)) (page_excludes m2p12_check bank3_ok)) (page_excludes m2p13_check bank3_ok)) (page_excludes m2p14_check bank3_ok)) (page_excludes m2p15_check bank3_ok)) (page_excludes m2p16_check bank3_ok)) (page_excludes m2p17_check bank3_ok)) (page_excludes m2p18_check bank3_ok)) (page_excludes m2p19_check bank3_ok)) (page_excludes m2p20_check bank3_ok)) (page_excludes m2p21_check bank3_ok)) (page_excludes m2p22_check bank3_ok)) (page_excludes m2p23_check bank3_ok)) (page_excludes m2p24_check bank3_ok)) (page_excludes m2p25_check bank3_ok)) (page_excludes m2p26_check bank3_ok)) (page_excludes m2p27_check bank3_ok)) (page_excludes m2p28_check bank3_ok)) (page_excludes m2p29_check bank3_ok)) (page_excludes m2p30_check bank3_ok)) (page_excludes m2p31_check bank3_ok)) (page_excludes m2p32_check bank3_ok)) (page_excludes m2p33_check bank3_ok)) (page_excludes m2p34_check bank3_ok)) (page_excludes m2p35_check bank3_ok)) (page_excludes m2p36_check bank3_ok)) (page_excludes m2p37_check bank3_ok)) (page_excludes m2p38_check bank3_ok))

def m1p0 : List Tagged := [
  ([240,255,3840,61440,69905,139810,279620,559240,983040],[400,401,1,402,359,101,295,403,228,404,405,8,75,75,1,75,406,295,41,228,75,341,235,218,407,218,408,295,218,218,228,218,1,409,359,410,41,295,228,411,298,1,208,228,1,412,41,359,413,359,295,295,414,228,415]),
  ([15,240,3855,61440,69905,139810,279620,559240,983040],[101,416,417,1,359,418,295,41,228,61,341,88,155,1,88,88,101,295,138,228,155,138,235,218,1,218,419,295,218,218,228,218,1,420,359,421,41,295,228,422,298,1,208,228,1,423,41,359,424,359,295,295,425,228,426]),
  ([15,240,3840,61455,69905,139810,279620,559240,983040],[101,416,75,1,75,427,295,41,228,75,341,88,155,1,88,88,101,295,138,228,155,138,235,218,428,218,429,295,218,218,228,218,298,1,359,430,208,295,228,61,298,1,208,228,1,431,41,359,432,359,295,295,433,228,434]),
  ([1,15,240,3840,61440,139810,279620,559240,983040],[435,436,437,1,438,439,440,101,417,75,75,441,295,41,228,75,341,88,155,88,101,295,138,228,155,138,235,218,442,295,218,218,228,218,359,443,41,295,228,444,298,41,359,445,359,295,295,446,228,447]),
  ([240,3840,61440,69905,139823,279620,559240,983040],[88,448,88,155,449,155,1,1,155,88,450,88,75,75,88,101,406,101,295,295,88,138,451,138,228,228,88,155,452,155,138,453,138,235,454,235,218,1,218,9,9,455,218,75,218,8,8,456,295,295,235,218,208,218,218,61,218,228,228,235,218,349,218,1,1,298,13,13,457,75,75,298,75,75,458,41,41,459,295,295,298,228,228,298,73,73,460,298,353,298,75,75,441,1,8,1,208,208,461,228,228,462,1,341,1,463,465,464,295,295,75,41,41,358,228,228,359,75,61,75,75,466,75,359,341,359,295,467,295,295,341,295,468,470,469,228,341,228,471,473,472]),
  ([240,3840,61440,69905,139810,139823,279620,559240,983040],[88,155,1,88,88,101,75,101,295,138,228,155,138,235,218,9,218,474,218,8,295,218,218,228,218,1,13,298,475,75,75,41,295,228,73,298,1,75,1,208,228,1,476,41,61,466,341,295,41,228,75,75,341,295,295,477,228,478]),
  ([15,240,3840,61440,69905,139823,279620,559240,983040],[101,418,427,441,1,295,41,228,61,341,88,155,1,88,88,101,295,138,228,155,138,235,218,479,218,419,295,218,218,228,218,1,480,359,430,41,295,228,481,298,359,1,208,228,1,482,295,41,228,359,483,359,295,295,484,228,485]),
  ([15,240,4080,61440,69905,139810,279620,559240,983040],[400,8,75,75,1,75,448,295,41,228,75,341,486,1,88,88,109,295,487,228,488,489,235,218,490,218,491,295,218,218,228,218,1,492,359,493,41,295,228,494,298,1,208,228,1,495,41,359,496,359,295,295,497,228,498])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p0_check : checks 7 bank2 m1p0 = true := by decide +kernel

def m1p1 : List Tagged := [
  ([15,240,3840,61680,69905,139810,279620,559240,983040],[401,8,75,75,1,75,449,295,41,228,75,341,486,1,92,155,113,295,499,228,155,500,235,218,501,218,502,295,218,218,228,218,1,503,359,504,41,295,228,505,298,1,208,228,1,506,41,359,507,359,295,295,508,228,509]),
  ([15,240,3840,61440,69905,139810,279620,559240,983280],[405,8,75,75,1,75,453,295,41,228,75,341,489,500,1,96,359,510,295,138,228,159,235,218,511,218,512,295,218,218,228,218,1,513,359,514,41,295,228,515,298,1,208,228,1,516,41,359,517,359,295,295,518,228,519]),
  ([15,240,3840,61440,70129,139810,279620,559240,983040],[402,8,75,75,1,75,450,295,41,228,75,341,88,92,88,520,295,521,228,522,96,235,218,490,218,523,295,218,218,228,218,1,503,359,524,41,295,228,525,298,1,1,295,208,228,228,1,516,41,359,526,359,295,295,527,228,528]),
  ([15,240,3840,61440,69905,140018,279620,559240,983040],[101,8,75,75,1,75,406,295,41,228,75,341,109,113,1,520,295,529,228,530,510,235,218,531,218,491,295,218,218,228,218,1,532,359,504,41,295,228,533,298,1,1,208,228,1,534,295,41,228,359,483,359,295,295,535,228,536]),
  ([15,240,3840,61440,69905,139810,279796,559240,983040],[403,8,75,75,1,75,451,295,41,228,75,341,487,499,1,521,359,529,228,537,138,235,218,538,218,539,295,218,218,228,218,1,540,359,541,41,295,228,542,298,1,295,208,228,1,543,295,41,359,544,359,228,295,295,518,228,545]),
  ([15,240,3840,61440,69905,139810,279620,559352,983040],[404,8,75,75,1,75,452,295,41,228,75,341,488,155,1,522,155,530,295,537,159,235,218,546,218,547,295,218,218,228,218,1,548,359,549,41,295,228,505,298,1,208,228,228,1,550,41,228,359,551,359,228,295,295,552,228,519]),
  ([15,240,3840,65280,69905,139810,279620,559240,983040],[101,8,75,75,1,75,454,295,41,228,75,341,88,88,1,88,88,101,295,138,228,155,138,1,553,359,554,295,208,61,228,349,1,555,359,556,41,295,298,228,298,1,208,228,1,557,41,359,558,359,295,295,559,228,560]),
  ([15,240,61440,73489,139810,279620,559240,983040],[101,101,407,75,428,75,218,218,75,1,1,8,75,359,75,9,479,9,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,155,501,155,218,218,155,88,490,88,88,359,88,101,531,101,295,295,88,138,538,138,228,228,88,155,546,155,138,511,138,218,218,298,235,235,561,359,359,298,562,564,563,41,41,565,295,295,298,228,228,298,232,232,566,298,353,298,218,359,218,1,356,1,295,295,1,218,208,218,218,61,218,228,228,235,218,341,218,218,349,218,41,41,358,359,61,359,567,569,568,359,341,359,295,570,295,295,341,295,216,571,216,228,341,228,236,572,236])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p1_check : checks 7 bank2 m1p1 = true := by decide +kernel

def m1p2 : List Tagged := [
  ([15,240,61440,69905,73489,139810,279620,559240,983040],[101,75,75,8,218,8,75,455,295,41,228,75,341,155,155,88,218,88,88,101,295,138,228,155,138,298,573,218,235,359,574,41,295,228,232,298,356,208,228,341,575,218,356,295,218,218,228,218,218,41,359,576,359,295,295,216,228,236]),
  ([15,240,3840,61440,73489,139810,279620,559240,983040],[101,8,75,75,1,75,9,295,41,228,75,341,88,155,1,88,88,101,295,138,228,155,138,553,359,577,295,208,61,228,349,1,555,359,578,41,295,228,579,298,1,1,295,208,1,228,1,349,41,359,580,359,295,295,581,228,582]),
  ([15,240,61440,69905,143138,279620,559240,983040],[101,101,408,75,429,75,75,442,75,1,1,8,218,218,75,8,419,8,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,155,502,155,1,1,155,88,523,88,218,218,88,88,491,88,295,295,88,138,539,138,228,228,88,155,547,155,138,512,138,1,1,298,583,585,584,218,218,298,235,235,586,41,41,587,295,295,298,228,228,298,233,233,588,298,353,298,218,218,1,1,356,1,208,208,589,228,228,590,1,341,1,348,348,591,295,295,359,218,41,218,218,61,218,228,228,359,218,592,218,218,341,218,295,593,295,295,341,295,594,596,595,228,341,228,597,599,598]),
  ([15,240,61440,69905,139810,143138,279620,559240,983040],[101,75,75,1,75,474,218,8,295,41,228,75,341,155,1,88,88,101,218,88,295,138,228,155,138,1,600,298,601,218,235,41,295,228,233,298,1,218,1,208,228,1,602,41,61,592,341,295,218,218,228,218,218,295,295,603,228,604]),
  ([15,240,3840,61440,69905,143138,279620,559240,983040],[101,8,75,75,1,75,8,295,41,228,75,341,88,155,1,88,88,88,295,138,228,155,138,554,1,577,295,208,61,228,348,1,605,359,556,41,295,228,606,298,1,1,208,228,1,348,295,41,359,228,483,359,295,295,607,228,608]),
  ([15,240,3840,127249,139810,279620,559240,983040],[101,101,409,8,420,8,75,298,75,75,1,75,75,359,75,13,480,13,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,88,492,88,1,1,155,88,503,88,88,359,88,101,532,101,295,295,88,138,540,138,228,228,88,155,548,155,138,513,138,218,1,218,235,555,235,218,359,218,583,605,600,295,295,235,218,208,218,218,61,218,228,228,235,218,349,218,1,359,1,1,356,1,1,41,1,295,295,298,228,228,1,228,228,609,1,341,1,298,353,298,41,41,358,359,61,359,610,612,611,359,341,359,295,613,295,295,341,295,296,614,296,228,341,228,615,617,616]),
  ([15,240,3840,69905,127249,139810,279620,559240,983040],[101,8,75,8,75,75,75,457,295,41,228,75,341,88,155,88,155,88,88,101,295,138,228,155,138,218,573,218,235,218,584,295,218,218,228,218,356,208,228,341,618,359,356,41,295,228,228,298,298,41,359,619,359,295,295,296,228,620]),
  ([15,240,3840,61440,127249,139810,279620,559240,983040],[101,8,75,75,75,75,13,295,41,228,75,341,88,155,1,88,88,101,295,138,228,155,138,235,218,235,218,585,295,218,218,228,218,359,621,41,295,228,622,353,1,1,1,295,228,228,1,353,41,359,623,359,295,295,624,228,625])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p2_check : checks 7 bank2 m1p2 = true := by decide +kernel

def m1p3 : List Tagged := [
  ([15,240,3840,69905,193058,279620,559240,983040],[101,101,410,8,421,8,75,443,75,1,1,8,75,359,75,75,430,75,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,88,493,88,1,1,155,88,524,88,88,359,88,155,504,155,295,295,88,138,541,138,228,228,88,155,549,155,138,514,138,218,1,218,562,578,574,218,359,218,235,556,235,295,295,235,218,208,218,218,61,218,228,228,235,218,349,218,1,359,1,1,356,1,208,208,626,228,228,627,1,341,1,352,352,628,41,41,359,295,295,298,228,228,359,359,61,359,298,629,298,359,341,359,295,630,295,295,341,295,631,633,632,228,341,228,355,355,634]),
  ([15,240,3840,69905,139810,193058,279620,559240,983040],[101,8,75,1,75,475,75,75,295,41,228,75,341,88,1,88,88,101,88,155,295,138,228,155,138,218,563,218,601,218,235,295,218,218,228,218,1,1,1,208,228,1,635,41,61,629,341,41,295,228,61,298,298,295,295,636,228,637]),
  ([15,240,3840,61440,69905,193058,279620,559240,983040],[101,8,75,75,1,75,75,295,41,228,75,341,88,155,1,88,88,155,295,138,228,155,138,235,218,564,218,235,295,218,218,228,218,1,621,41,295,228,638,355,1,1,208,228,1,352,41,295,228,359,483,359,295,295,639,228,355]),
  ([15,240,3840,16384,69905,139810,279620,559240,983040],[101,8,640,75,1,75,459,75,41,228,75,341,88,641,1,88,88,101,41,138,228,155,138,642,218,565,218,587,41,218,218,228,218,643,644,645,298,1,208,228,1,646,41,359,647,359,648,41,649,228,650]),
  ([15,240,3840,69905,139810,279620,587912,983040],[101,101,411,8,422,8,75,444,75,1,1,8,75,359,75,73,481,73,295,295,75,41,41,58,228,228,8,75,61,75,341,341,58,88,494,88,1,1,155,88,525,88,88,359,88,101,533,101,295,295,88,138,542,138,228,228,88,155,505,155,138,515,138,218,1,218,232,579,232,218,359,218,233,606,233,295,295,235,218,208,218,218,298,218,228,228,235,218,349,218,1,356,1,208,208,651,228,228,1,228,228,652,1,341,1,653,655,654,41,41,358,228,228,359,359,61,359,656,658,657,359,341,359,228,228,41,295,298,295,295,341,295,299,659,299,228,341,228,298,353,298]),
  ([15,240,3840,69905,139810,279620,559240,587912,983040],[101,8,75,1,75,460,295,41,8,75,8,75,341,88,1,88,88,101,295,138,88,155,88,155,138,218,566,218,588,295,218,218,235,218,235,218,1,208,660,1,609,1,661,41,359,359,359,662,359,295,41,295,295,299,341,663,298,298]),
  ([15,240,3840,61440,69905,139810,279620,587912,983040],[101,8,75,75,1,75,73,295,41,228,75,341,88,155,1,88,88,101,295,138,228,155,138,235,218,232,218,233,295,218,218,228,218,1,622,359,638,41,295,353,1,208,228,228,1,664,41,228,359,665,359,228,295,295,666,228,353]),
  ([15,240,3840,61440,139810,279620,559240,987409],[101,101,412,8,423,8,75,431,75,75,359,75,463,482,476,295,295,75,41,41,58,228,228,8,75,61,75,75,341,75,1,1,8,88,495,88,155,506,155,88,359,88,101,534,101,295,295,88,138,543,138,228,228,88,155,550,155,1,1,155,88,516,88,235,557,235,218,359,218,348,348,602,295,295,235,218,208,218,218,61,218,228,228,235,218,1,218,218,349,218,359,359,298,352,352,635,41,41,646,295,295,298,228,228,298,653,664,661,1,1,298,298,353,298,41,41,358,359,61,359,1,1,667,1,1,359,295,668,295,295,1,295,208,669,208,228,1,228,228,670,228])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p3_check : checks 7 bank2 m1p3 = true := by decide +kernel

def m1p4 : List Tagged := [
  ([15,240,3840,61440,69905,139810,279620,559240,987409],[101,8,75,75,8,75,465,295,41,228,75,75,8,88,155,155,88,88,101,295,138,228,155,155,88,235,218,575,218,348,295,218,218,228,218,218,298,618,359,352,41,295,228,655,298,298,348,208,228,41,359,483,359,295,295,208,228,228]),
  ([15,240,3840,61440,139810,279620,559240,983040,987409],[101,8,75,75,464,295,41,228,75,58,75,1,88,155,88,101,295,138,228,155,138,1,88,235,218,591,295,218,218,228,218,218,218,359,628,41,295,228,654,298,1,298,41,359,667,359,1,1,295,295,671,295,208,228,672,228,228]),
  ([15,240,3840,61440,69905,131072,279620,559240],[101,101,413,8,424,8,75,432,75,75,445,75,1,1,8,341,341,673,295,295,75,41,41,58,228,228,8,75,61,75,88,496,88,155,507,155,1,1,155,88,526,88,674,676,675,295,295,88,138,544,138,228,228,88,155,551,155,235,558,235,218,1,218,567,580,576,348,348,677,295,295,235,218,208,218,218,61,218,228,228,235,1,1,298,610,623,619,355,355,678,41,41,647,295,295,298,228,228,298,656,665,662,348,348,679,208,208,680,228,228,681,358,682,358,359,683,359,295,684,295]),
  ([15,240,3840,61440,69905,131072,139810,279620,559240],[101,8,75,75,1,341,75,466,295,41,228,75,88,155,1,88,685,88,101,295,138,228,155,235,218,569,349,218,592,295,218,218,228,1,612,353,298,629,41,295,228,658,686,1,208,228,687,688,41,61,295]),
  ([15,240,3840,61440,69905,131072,279620,559240,983040],[101,8,75,75,1,689,295,41,228,75,58,88,155,1,88,690,295,138,228,155,138,235,218,568,691,295,218,218,228,218,1,611,692,41,295,228,657,298,356,208,228,1,667,358,359,295,295,693,228,694]),
  ([15,240,3840,61440,69905,139810,559240,1000516],[101,101,414,8,425,8,75,433,75,75,446,75,1,1,8,75,359,75,468,484,477,228,228,8,75,61,75,295,295,75,41,41,58,88,497,88,155,508,155,1,1,155,88,527,88,88,359,88,101,535,101,228,228,88,155,552,155,295,295,88,138,518,138,235,559,235,218,1,218,216,581,216,218,359,218,594,607,603,218,61,218,228,228,235,295,295,235,218,208,218,1,1,298,296,624,296,359,359,298,631,639,636,228,228,298,299,666,299,41,41,649,295,295,298,1,356,1,228,228,695,295,295,1,208,208,696,359,61,359,295,295,693,41,41,359,228,295,228,295,295,697]),
  ([15,240,3840,61440,69905,139810,279620,559240,1000516],[101,8,75,75,1,75,470,75,58,228,75,75,341,88,155,1,88,88,101,88,138,228,155,88,138,235,218,571,218,596,235,218,218,228,235,218,1,614,359,633,649,298,228,659,341,298,1,698,228,1,669,358,359,483,359,699,228,700]),
  ([15,240,3840,61440,69905,139810,559240,983040,1000516],[101,8,75,75,1,75,469,228,75,58,295,41,88,155,1,88,88,101,228,155,138,295,138,235,218,216,218,595,218,228,218,295,218,1,296,359,632,228,299,298,41,295,1,228,1,671,295,208,359,693,359,295,41,228,701,228,295])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p4_check : checks 7 bank2 m1p4 = true := by decide +kernel

def m1p5 : List Tagged := [
  ([15,240,3840,61440,69905,139810,279620,1017992],[101,101,415,8,426,8,75,434,75,75,447,75,1,1,8,75,359,75,471,485,478,295,295,75,41,41,58,228,228,8,75,341,75,88,498,88,155,509,155,1,1,155,88,528,88,88,359,88,101,536,101,295,295,88,138,545,138,228,228,88,155,519,155,235,560,235,218,1,218,236,582,236,218,359,218,597,608,604,295,295,235,218,208,218,218,341,218,228,228,218,1,1,298,615,625,620,359,359,298,355,355,637,41,41,650,295,295,298,228,228,298,298,353,298,1,356,1,208,208,702,228,228,1,228,228,703,41,41,358,228,228,694,359,341,359,228,228,295,295,700,295]),
  ([15,240,3840,61440,69905,139810,279620,559240,1017992],[101,8,75,75,1,75,473,295,41,8,75,8,75,88,155,1,88,88,101,295,138,88,155,88,155,235,218,572,218,599,295,218,218,235,218,218,1,617,359,355,41,295,298,663,298,298,1,208,704,1,670,41,359,483,359,295,295,295]),
  ([15,240,3840,61440,69905,139810,279620,983040,1017992],[101,8,75,75,1,75,472,295,41,58,228,75,88,155,1,88,88,101,295,138,138,228,155,235,218,236,218,598,295,218,218,218,228,1,616,359,634,41,295,298,228,298,1,208,1,672,228,228,41,694,359,228,359,295,701,228,295]),
  ([15,240,3840,61440,139810,279620,349525,559240,983040],[101,8,75,75,461,75,58,75,1,228,75,341,88,155,88,101,88,138,1,88,228,155,138,235,218,589,235,218,1,218,218,228,218,359,626,208,298,1,298,228,651,298,358,1,359,680,359,705,208,698,228,1,669,228,702]),
  ([15,240,3840,61440,139810,279620,559240,629145,983040],[101,8,75,75,462,295,41,228,75,58,75,341,88,155,88,101,295,138,228,155,1,88,138,235,218,590,295,218,218,228,218,235,218,359,627,41,295,228,660,1,609,298,41,359,1,681,359,295,295,295,695,228,704,1,670]),
  ([15,240,3840,61440,69905,139810,279620,838860,983040],[101,8,75,75,1,75,467,295,58,228,75,341,88,155,1,88,88,101,295,138,228,155,138,235,218,570,218,593,295,218,61,228,218,1,613,359,630,648,295,228,298,298,1,705,228,1,668,358,359,684,359,295,699,228,700])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m1p5_check : checks 7 bank2 m1p5 = true := by decide +kernel

def bank1 : Array (List Wire) := (m1p0.map Prod.fst ++ m1p1.map Prod.fst ++ m1p2.map Prod.fst ++ m1p3.map Prod.fst ++ m1p4.map Prod.fst ++ m1p5.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank1_ok : Excludes 8 bank1.toList := by

  unfold bank1

  exact (append_excludes (append_excludes (append_excludes (append_excludes (append_excludes (page_excludes m1p0_check bank2_ok) (page_excludes m1p1_check bank2_ok)) (page_excludes m1p2_check bank2_ok)) (page_excludes m1p3_check bank2_ok)) (page_excludes m1p4_check bank2_ok)) (page_excludes m1p5_check bank2_ok))

def m0p0 : List Tagged := [
  ([15,240,3840,61440,983040,69905,139810,279620,559240],[101,101,400,8,401,8,75,402,75,341,341,58,75,403,75,1,1,8,75,359,75,404,406,405,295,295,75,41,41,58,228,228,8,75,61,75,88,407,88,155,408,155,138,409,138,1,1,155,88,410,88,88,359,88,101,411,101,295,295,88,138,412,138,228,228,88,155,413,155,235,414,235,218,349,218,218,1,218,415,417,416,218,359,218,418,420,419,295,295,235,218,208,218,218,61,218,228,228,235,298,353,298,1,1,298,421,423,422,359,359,298,424,426,425,41,41,427,295,295,298,228,228,298,428,430,429,1,341,1,431,432,433,1,356,1,208,208,443,228,228,444,434,435,436,359,341,359,41,41,358,359,61,359,295,341,295,437,438,439,295,445,295,228,341,228,440,441,442])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem m0p0_check : checks 8 bank1 m0p0 = true := by decide +kernel

def bank0 : Array (List Wire) := (m0p0.map Prod.fst).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in

theorem bank0_ok : Excludes 9 bank0.toList := by

  unfold bank0

  exact (page_excludes m0p0_check bank1_ok)

theorem roots_checked : Excludes 9 roots := by
  have exact_roots : bank0.toList = roots := by decide +kernel
  rw [← exact_roots]
  exact bank0_ok

theorem excluded : ¬ BuildSymmetry.build ops goal 9 initial := excludes_of_roots roots_checked

end Mono124375

end PEqualNP.Outside.V_meta_124375__k13

open PEqualNP.Outside.V_meta_124375__k13

theorem PEqualNP.Outside.V_meta_124375__k13 :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  exact complete Mono124375.roots_checked
