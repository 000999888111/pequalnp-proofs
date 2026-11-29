import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2652

abbrev Point := Fin 3 ⊕ Fin 7

def start (e : Fin 11) : Point :=
  ![.inl 1, .inr 3, .inl 2, .inr 4, .inl 0, .inr 5,
    .inl 0, .inr 0, .inr 1, .inl 0, .inr 6] e

def finish (e : Fin 11) : Point :=
  ![.inr 3, .inr 0, .inr 4, .inr 1, .inr 5, .inr 2,
    .inr 0, .inr 1, .inr 2, .inr 6, .inr 2] e

def parityEdge (e : Fin 11) : Bool := decide (e.val < 6)

def edgeCondition (e : Fin 11) (permitted : Bool) (height : Point → Int) : Prop :=
  let d := height (finish e) - height (start e)
  if parityEdge e then d.natAbs = 1
  else d = 1 ∨ (d = 0 ∧ (if e = 10 then permitted else true) = true)

local instance decidableEdgeCondition (e : Fin 11) (permitted : Bool) (height : Point → Int) :
    Decidable (edgeCondition e permitted height) := by
  unfold edgeCondition
  split <;> infer_instance

def bitHeight (x : Bool) : Int := if x then 1 else 0

def jump (x y : Bool) : Int := if x = y then 0 else 1

def localHeight (x y z : Bool) : Point → Int
  | .inl i => ![bitHeight x, bitHeight y, bitHeight z] i
  | .inr i =>
    let first := bitHeight x + jump x y
    let second := first + jump y z
    let third := second + jump z x
    ![first, second, third, bitHeight y + 1, bitHeight z + 1, bitHeight x + 1,
      bitHeight x + (if x = y ∧ y = z then 0 else 1)] i

set_option maxRecDepth 100000 in
theorem localAllowed : ∀ x y z permitted : Bool,
    (permitted = true ∨ x ≠ y ∨ y ≠ z) →
    (∀ e, edgeCondition e permitted (localHeight x y z)) ∧
    ∀ p, 0 ≤ localHeight x y z p ∧ localHeight x y z p < 4 := by
  decide +kernel

def windingColor (r : Fin 4) (i : Nat) : Fin 3 :=
  ⟨(if i ≤ 12 + 3 * r.val then i else 24 - i) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
theorem windingFour (r : Fin 4) :
    windingColor r 0 = 0 ∧ windingColor r 24 = 0 ∧
    (∀ i : Fin 24, windingColor r i.val ≠ windingColor r (i.val+1)) ∧
    (∑ i ∈ Finset.range 24, if ((windingColor r i).val+1) % 3 =
      (windingColor r (i+1)).val then (1 : Int) else -1) = 6 * (r.val : Int) := by
  fin_cases r <;> decide +kernel

theorem parityAlongTwo {a b c : Int} (ab : (b-a).natAbs = 1) (bc : (c-b).natAbs = 1) :
    c % 2 = a % 2 := by
  obtain h | h := Int.natAbs_eq_iff.mp ab <;>
    obtain k | k := Int.natAbs_eq_iff.mp bc <;> omega

theorem releaseIfSame (height : Point → Int) (permitted : Bool)
    (edges : ∀ e, edgeCondition e permitted height)
    (xy : height (.inl 0) % 2 = height (.inl 1) % 2)
    (yz : height (.inl 1) % 2 = height (.inl 2) % 2) : permitted = true := by
  have cY : height (.inr 0) % 2 = height (.inl 1) % 2 :=
    parityAlongTwo (edges 0) (edges 1)
  have cZ : height (.inr 1) % 2 = height (.inl 2) % 2 :=
    parityAlongTwo (edges 2) (edges 3)
  have cX : height (.inr 2) % 2 = height (.inl 0) % 2 :=
    parityAlongTwo (edges 4) (edges 5)
  have e6 : height (.inr 0) - height (.inl 0) = 1 ∨
      (height (.inr 0) - height (.inl 0) = 0 ∧ true = true) := edges 6
  have e7 : height (.inr 1) - height (.inr 0) = 1 ∨
      (height (.inr 1) - height (.inr 0) = 0 ∧ true = true) := edges 7
  have e8 : height (.inr 2) - height (.inr 1) = 1 ∨
      (height (.inr 2) - height (.inr 1) = 0 ∧ true = true) := edges 8
  have z6 : height (.inr 0) = height (.inl 0) := by
    rcases e6 with h | ⟨h, _⟩ <;> omega
  have z7 : height (.inr 1) = height (.inr 0) := by
    rcases e7 with h | ⟨h, _⟩ <;> omega
  have z8 : height (.inr 2) = height (.inr 1) := by
    rcases e8 with h | ⟨h, _⟩ <;> omega
  have e9 : height (.inr 6) - height (.inl 0) = 1 ∨
      (height (.inr 6) - height (.inl 0) = 0 ∧ true = true) := edges 9
  have e10 : height (.inr 2) - height (.inr 6) = 1 ∨
      (height (.inr 2) - height (.inr 6) = 0 ∧ permitted = true) := edges 10
  rcases e10 with h | ⟨_, release⟩
  · rcases e9 with step | ⟨step, _⟩ <;> omega
  · exact release

abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
abbrev Vertex (n : Nat) := Fin n ⊕ (Triple n × Fin 7)
abbrev Edge (n : Nat) := Triple n × Fin 11

abbrev increasing {n : Nat} (j : Triple n) : Prop := j.1 < j.2.1 ∧ j.2.1 < j.2.2

def locate {n : Nat} (j : Triple n) : Point → Vertex n
  | .inl i => .inl (![j.1, j.2.1, j.2.2] i)
  | .inr i => .inr (j, i)

def edgeTag {n : Nat} (edge : Edge n) : Option (Triple n) :=
  if edge.2 = 10 ∧ increasing edge.1 then some edge.1 else none

theorem tagExact {n : Nat} (edge : Edge n) (j : Triple n) :
    edgeTag edge = some j ↔ edge.1 = j ∧ edge.2 = 10 ∧ increasing j := by
  rcases edge with ⟨k, e⟩
  change (if e = 10 ∧ increasing k then some k else none) = some j ↔
    k = j ∧ e = 10 ∧ increasing j
  by_cases key : e = 10 ∧ increasing k
  · rw [ite_eq_left key]
    constructor
    · intro he
      have same := Option.some.inj he
      subst j
      exact ⟨rfl, key⟩
    · rintro ⟨rfl, _⟩
      rfl
  · rw [ite_eq_right key]
    constructor
    · intro he
      cases he
    · rintro ⟨rfl, h⟩
      exact (key h).elim

def permission {n : Nat} (release : Triple n → Bool) (j : Triple n) : Bool :=
  if increasing j then release j else true

theorem tagPermission {n : Nat} (release : Triple n → Bool) (edge : Edge n) :
    (edgeTag edge).elim true release = (if edge.2 = 10 then permission release edge.1 else true) := by
  rcases edge with ⟨j, e⟩
  change (if e = 10 ∧ increasing j then some j else none).elim true release =
    (if e = 10 then permission release j else true)
  by_cases lastEdge : e = 10
  · rw [ite_eq_left lastEdge]
    unfold permission
    by_cases sorted : increasing j
    · rw [ite_eq_left ⟨lastEdge, sorted⟩, ite_eq_left sorted]
      rfl
    · rw [ite_eq_right (fun h => sorted h.2), ite_eq_right sorted]
      rfl
  · rw [ite_eq_right (fun h => lastEdge h.1), ite_eq_right lastEdge]
    rfl

def heightModel {n : Nat} (labels : Fin n → Bool) : Vertex n → Int
  | .inl v => bitHeight (labels v)
  | .inr (j, i) => localHeight (labels j.1) (labels j.2.1) (labels j.2.2) (.inr i)

theorem heightModelLocal {n : Nat} (labels : Fin n → Bool) (j : Triple n) :
    (fun p => heightModel labels (locate j p)) =
      localHeight (labels j.1) (labels j.2.1) (labels j.2.2) := by
  funext p
  cases p with
  | inl i => fin_cases i <;> rfl
  | inr i => rfl

theorem heightModelRange {n : Nat} (labels : Fin n → Bool) (v : Vertex n) :
    0 ≤ heightModel labels v ∧ heightModel labels v < 4 := by
  cases v with
  | inl i =>
    change 0 ≤ bitHeight (labels i) ∧ bitHeight (labels i) < 4
    cases labels i <;> decide
  | inr ji =>
    exact (localAllowed (labels ji.1.1) (labels ji.1.2.1) (labels ji.1.2.2) true
      (Or.inl rfl)).2 (.inr ji.2)

theorem heightModelParity (value : Bool) : bitHeight value % 2 = bitHeight value := by
  cases value <;> decide

theorem heightModelLegal {n : Nat} (release : Triple n → Bool) (labels : Fin n → Bool)
    (good : ∀ j, increasing j → release j = true ∨
      labels j.1 ≠ labels j.2.1 ∨ labels j.2.1 ≠ labels j.2.2)
    (j : Triple n) (e : Fin 11) :
    edgeCondition e (permission release j) (fun p => heightModel labels (locate j p)) := by
  have allowed : permission release j = true ∨
      labels j.1 ≠ labels j.2.1 ∨ labels j.2.1 ≠ labels j.2.2 := by
    by_cases sorted : increasing j
    · simpa [permission, sorted] using good j sorted
    · exact Or.inl (by simp [permission, sorted])
  rw [heightModelLocal]
  exact (localAllowed _ _ _ _ allowed).1 e

theorem releasesValidated {n : Nat} (release : Triple n → Bool) (labels : Fin n → Bool)
    (h : Vertex n → Int)
    (port : ∀ v, h (.inl v) % 2 = bitHeight (labels v))
    (edges : ∀ j e, edgeCondition e (permission release j) (fun p => h (locate j p))) :
    ∀ j, increasing j → release j = true ∨
      labels j.1 ≠ labels j.2.1 ∨ labels j.2.1 ≠ labels j.2.2 := by
  intro j sorted
  by_cases xy : labels j.1 = labels j.2.1
  · by_cases yz : labels j.2.1 = labels j.2.2
    · apply Or.inl
      have a : h (locate j (.inl 0)) % 2 = h (locate j (.inl 1)) % 2 := by
        change h (.inl j.1) % 2 = h (.inl j.2.1) % 2
        rw [port j.1, port j.2.1, xy]
      have b : h (locate j (.inl 1)) % 2 = h (locate j (.inl 2)) % 2 := by
        change h (.inl j.2.1) % 2 = h (.inl j.2.2) % 2
        rw [port j.2.1, port j.2.2, yz]
      simpa [permission, sorted] using releaseIfSame (fun p => h (locate j p))
        (permission release j) (edges j) a b
    · exact Or.inr (Or.inr yz)
  · exact Or.inr (Or.inl xy)

end PEqualNP.Outside.L_lib_2652

open PEqualNP.Outside.L_lib_2652 in
theorem PEqualNP.Outside.L_lib_2652 : (∀ n : Nat,
  let V := Fin n
  let J := V × V × V
  let triple := fun j : J => j.1 < j.2.1 ∧ j.2.1 < j.2.2
  ∃ m s : Nat, m ≤ 32*(n+1)^3 ∧ s ≤ 32*(n+1)^3 ∧
    ∃ (port : V → Fin m) (a b : Fin s → Fin m) (par : Fin s → Bool) (tag : Fin s → Option J),
      Function.Injective port ∧
      (∀ e j, tag e = some j → triple j ∧ par e = false) ∧
      (∀ j, triple j → ∃! e, tag e = some j) ∧
      ∀ (release : J → Bool) (labels : V → Bool),
        (∀ j, triple j → release j = true ∨
          labels j.1 ≠ labels j.2.1 ∨ labels j.2.1 ≠ labels j.2.2) ↔
        ∃ (h : Fin m → Int) (p : Fin m → Nat → Fin 3) (mid : Fin s → Fin 3),
          (∀ z, p z 0 = 0 ∧ p z 24 = 0 ∧ (∀ i < 24, p z i ≠ p z (i+1)) ∧
            (∑ i ∈ Finset.range 24, if ((p z i).val+1) % 3 = (p z (i+1)).val then (1 : Int) else -1) =
              6*h z) ∧
          (∀ v, h (port v) % 2 = (if labels v then 1 else 0)) ∧
          ∀ e, mid e ≠ p (a e) 24 ∧ mid e ≠ p (b e) 24 ∧
            let d := h (b e) - h (a e)
            if par e then d.natAbs = 1 else
              d = 1 ∨ (d = 0 ∧ (tag e).elim true release = true)) := by
  intro n
  dsimp only
  let m := Fintype.card (Vertex n)
  let s := Fintype.card (Edge n)
  let pointCode := Fintype.equivFin (Vertex n)
  let edgeCode := Fintype.equivFin (Edge n)
  have cardM : m = n + 7 * n^3 := by
    simp [m, Triple, Fintype.card_sum, Fintype.card_prod]
    ring
  have cardS : s = 11 * n^3 := by
    simp [s, Triple, Fintype.card_prod]
    ring
  have expansion : (n+1)^3 = n^3 + 3 * n^2 + 3*n + 1 := by ring
  have goodM : m ≤ 32 * (n+1)^3 := by rw [cardM, expansion]; omega
  have goodS : s ≤ 32 * (n+1)^3 := by rw [cardS, expansion]; omega
  refine ⟨m, s, goodM, goodS, (fun v => pointCode (.inl v)),
    (fun e => pointCode (locate (edgeCode.symm e).1 (start (edgeCode.symm e).2))),
    (fun e => pointCode (locate (edgeCode.symm e).1 (finish (edgeCode.symm e).2))),
    (fun e => parityEdge (edgeCode.symm e).2), (fun e => edgeTag (edgeCode.symm e)),
    ?_, ?_, ?_, ?_⟩
  · intro x y same
    exact Sum.inl.inj (pointCode.injective same)
  · intro e j named
    obtain ⟨_, last, sorted⟩ := (tagExact (edgeCode.symm e) j).mp named
    exact ⟨sorted, by simp [parityEdge, last]⟩
  · intro j sorted
    refine ⟨edgeCode (j, 10), ?_, ?_⟩
    · change edgeTag (edgeCode.symm (edgeCode (j, 10))) = some j
      rw [edgeCode.symm_apply_apply]
      exact (tagExact (j, 10) j).mpr ⟨rfl, rfl, sorted⟩
    · intro e named
      have loc := (tagExact (edgeCode.symm e) j).mp named
      apply edgeCode.symm.injective
      rw [edgeCode.symm_apply_apply]
      exact Prod.ext loc.1 loc.2.1
  · intro release labels
    constructor
    · intro good
      let h : Fin m → Int := fun w => heightModel labels (pointCode.symm w)
      have hrange (w) : 0 ≤ h w ∧ h w < 4 := heightModelRange labels _
      let level (w : Fin m) : Fin 4 :=
        ⟨(h w).toNat, (Int.toNat_lt (hrange w).1).mpr (hrange w).2⟩
      let p (w : Fin m) : Nat → Fin 3 := windingColor (level w)
      have endpoint (w : Fin m) : p w 24 = 0 := (windingFour (level w)).2.1
      refine ⟨h, p, (fun _ => 1), ?_, ?_, ?_⟩
      · intro w
        obtain ⟨first, last, adjacent, winding⟩ := windingFour (level w)
        have level_eq : ((level w).val : Int) = h w := Int.toNat_of_nonneg (hrange w).1
        exact ⟨first, last, fun i hi => adjacent ⟨i, hi⟩, winding.trans (congrArg (6 * ·) level_eq)⟩
      · intro v
        change h (pointCode (.inl v)) % 2 = bitHeight (labels v)
        simpa only [h, pointCode.symm_apply_apply, heightModel] using heightModelParity (labels v)
      · intro e
        simp only [endpoint]
        refine ⟨by decide, by decide, ?_⟩
        simpa only [h, pointCode.symm_apply_apply, edgeCondition, tagPermission] using
          heightModelLegal release labels good (edgeCode.symm e).1 (edgeCode.symm e).2
    · rintro ⟨h, _, _, _, portParity, conditions⟩
      let height : Vertex n → Int := fun w => h (pointCode w)
      apply releasesValidated release labels height
      · intro v
        exact portParity v
      · intro j e
        obtain ⟨_, _, adj⟩ := conditions (edgeCode (j, e))
        simpa only [height, edgeCode.symm_apply_apply, edgeCondition, tagPermission] using adj
