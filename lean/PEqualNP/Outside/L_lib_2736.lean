import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2736

abbrev Point := Fin 3 ⊕ (Fin 3 ⊕ Fin 6)

def anchor (i : Fin 3) : Point := .inl i
def localPort (i : Fin 3) : Point := .inr (.inl i)
def copyIndex (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def midIndex (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩
def copyPoint (i : Fin 3) : Point := .inr (.inr (copyIndex i))
def midPoint (i : Fin 3) : Point := .inr (.inr (midIndex i))

def portWire (i : Fin 3) : Fin 10 := ⟨i.val, by omega⟩
def copyWire (i : Fin 3) : Fin 10 := ⟨i.val + 3, by omega⟩

def start (sign : Fin 3 → Bool) (e : Fin 10) : Point :=
  ![localPort 0, localPort 1, localPort 2,
    if sign 0 then localPort 0 else midPoint 0,
    if sign 1 then localPort 1 else midPoint 1,
    if sign 2 then localPort 2 else midPoint 2,
    anchor 0, copyPoint 0, copyPoint 1, copyPoint 2] e

def finish (e : Fin 10) : Point :=
  ![midPoint 0, midPoint 1, midPoint 2, copyPoint 0, copyPoint 1, copyPoint 2,
    copyPoint 0, copyPoint 1, copyPoint 2, anchor 2] e

def isWire (e : Fin 10) : Bool := decide (e.val < 6)

def edgeOK (sign : Fin 3 → Bool) (release : Bool) (height : Point → Int) (e : Fin 10) : Prop :=
  let d := (height (finish e) - height (start sign e)).natAbs
  if isWire e then d = 1 else
    d ≤ 1 ∨ (d = 2 ∧ (if e = 9 then release else false) = true)

local instance edgeOKDecidable (sign : Fin 3 → Bool) (release : Bool)
    (height : Point → Int) (e : Fin 10) : Decidable (edgeOK sign release height e) := by
  unfold edgeOK
  split <;> infer_instance

def bitHeight (b : Bool) : Int := if b then 1 else 0

def portHeight (b : Bool) : Int := -1 + bitHeight b

def anchorHeight (positive : Bool) (i : Fin 3) : Int :=
  ![-1, 0, if positive then 1 else -1] i

def copyHeight (positive : Bool) (label sign : Fin 3 → Bool) (i : Fin 3) : Int :=
  if label i ≠ sign i then 0
  else if positive = true ∧ ((0 < i.val ∧ label 0 ≠ sign 0) ∨
    (1 < i.val ∧ label 1 ≠ sign 1)) then 1 else -1

def localHeight (positive : Bool) (label sign : Fin 3 → Bool) : Point → Int
  | .inl a => anchorHeight positive a
  | .inr (.inl i) => portHeight (label i)
  | .inr (.inr i) => ![copyHeight positive label sign 0, copyHeight positive label sign 1,
      copyHeight positive label sign 2, portHeight (label 0) + 1,
      portHeight (label 1) + 1, portHeight (label 2) + 1] i

set_option maxRecDepth 100000 in
private theorem finiteHeights : ∀ p r b₀ b₁ b₂ s₀ s₁ s₂ : Bool,
    (p = false ∨ r = true ∨ b₀ ≠ s₀ ∨ b₁ ≠ s₁ ∨ b₂ ≠ s₂) →
    let label : Fin 3 → Bool := ![b₀,b₁,b₂]
    let sign : Fin 3 → Bool := ![s₀,s₁,s₂]
    (∀ e, edgeOK sign r (localHeight p label sign) e) ∧
    ∀ v, -1 ≤ localHeight p label sign v ∧ localHeight p label sign v ≤ 1 := by
  decide +kernel

theorem localForward (p r : Bool) (label sign : Fin 3 → Bool)
    (good : p = false ∨ r = true ∨ label 0 ≠ sign 0 ∨ label 1 ≠ sign 1 ∨ label 2 ≠ sign 2) :
    (∀ e, edgeOK sign r (localHeight p label sign) e) ∧
    ∀ v, -1 ≤ localHeight p label sign v ∧ localHeight p label sign v ≤ 1 := by
  have assembled (a : Fin 3 → Bool) : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [assembled] using
    finiteHeights p r (label 0) (label 1) (label 2) (sign 0) (sign 1) (sign 2) good

def windingColor (r : Fin 3) (i : Nat) : Fin 3 :=
  ⟨(if i ≤ 3 + 3 * r.val then i else 12 - i) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
theorem windingThree (r : Fin 3) :
    windingColor r 0 = 0 ∧ windingColor r 12 = 0 ∧
    (∀ i : Fin 12, windingColor r i.val ≠ windingColor r (i.val+1)) ∧
    (∑ i ∈ Finset.range 12, if ((windingColor r i).val+1) % 3 =
      (windingColor r (i+1)).val then (1 : Int) else -1) = 6 * ((r.val : Int) - 1) := by
  fin_cases r <;> decide +kernel

theorem portWireShape (sign : Fin 3 → Bool) (i : Fin 3) :
    start sign (portWire i) = localPort i ∧ finish (portWire i) = midPoint i ∧
    isWire (portWire i) = true := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

theorem copyWireShape (sign : Fin 3 → Bool) (i : Fin 3) :
    start sign (copyWire i) = (if sign i then localPort i else midPoint i) ∧
    finish (copyWire i) = copyPoint i ∧ isWire (copyWire i) = true := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

private theorem parityAtCopy (sign : Fin 3 → Bool) (r : Bool) (height : Point → Int)
    (edges : ∀ e, edgeOK sign r height e) (i : Fin 3) :
    (height (copyPoint i) - height (localPort i)) % 2 = bitHeight (sign i) := by
  obtain ⟨pStart, pEnd, pWire⟩ := portWireShape sign i
  obtain ⟨cStart, cEnd, cWire⟩ := copyWireShape sign i
  have p := edges (portWire i)
  have c := edges (copyWire i)
  simp only [edgeOK, pStart, pEnd, pWire, ite_true] at p
  simp only [edgeOK, cStart, cEnd, cWire, ite_true] at c
  cases signed : sign i
  · simp only [signed, Bool.false_eq_true, ite_false] at c
    change (height (copyPoint i) - height (localPort i)) % 2 = 0
    obtain h | h := Int.natAbs_eq_iff.mp p <;>
    obtain k | k := Int.natAbs_eq_iff.mp c <;> omega
  · simp only [signed, ite_true] at c
    change (height (copyPoint i) - height (localPort i)) % 2 = 1
    obtain k | k := Int.natAbs_eq_iff.mp c <;> omega

private theorem equalOfEvenShort {a b : Int} (parity : a % 2 = b % 2)
    (short : (b-a).natAbs ≤ 1) : a = b := by omega

theorem localReverse (label sign : Fin 3 → Bool) (r : Bool) (height : Point → Int)
    (span : height (anchor 2) = height (anchor 0) + 2)
    (portParity : ∀ i, (height (localPort i) - height (anchor 0)) % 2 = bitHeight (label i))
    (edges : ∀ e, edgeOK sign r height e) :
    r = true ∨ label 0 ≠ sign 0 ∨ label 1 ≠ sign 1 ∨ label 2 ≠ sign 2 := by

  by_contra bad
  push Not at bad
  obtain ⟨closed, c₀, c₁, c₂⟩ := bad
  have cp (i : Fin 3) (same : label i = sign i) :
      height (copyPoint i) % 2 = height (anchor 0) % 2 := by
    have h := portParity i
    have k := parityAtCopy sign r height edges i
    rw [same] at h
    omega
  have short₀ : (height (copyPoint 0) - height (anchor 0)).natAbs ≤ 1 ∨
      ((height (copyPoint 0) - height (anchor 0)).natAbs = 2 ∧ false = true) := edges 6
  have short₁ : (height (copyPoint 1) - height (copyPoint 0)).natAbs ≤ 1 ∨
      ((height (copyPoint 1) - height (copyPoint 0)).natAbs = 2 ∧ false = true) := edges 7
  have short₂ : (height (copyPoint 2) - height (copyPoint 1)).natAbs ≤ 1 ∨
      ((height (copyPoint 2) - height (copyPoint 1)).natAbs = 2 ∧ false = true) := edges 8
  have short₃ : (height (anchor 2) - height (copyPoint 2)).natAbs ≤ 1 ∨
      ((height (anchor 2) - height (copyPoint 2)).natAbs = 2 ∧ r = true) := edges 9
  have z₀ := equalOfEvenShort (cp 0 c₀).symm (short₀.resolve_right (by simp))
  have z₁ := equalOfEvenShort ((cp 0 c₀).trans (cp 1 c₁).symm) (short₁.resolve_right (by simp))
  have z₂ := equalOfEvenShort ((cp 1 c₁).trans (cp 2 c₂).symm) (short₂.resolve_right (by simp))
  have z₃ := equalOfEvenShort (a := height (copyPoint 2)) (b := height (anchor 2))
    (by rw [cp 2 c₂, span]; omega) (short₃.resolve_right (fun h => closed h.2))
  omega

abbrev Literal (n : Nat) := Fin n × Bool
abbrev Clause (n : Nat) := Literal n × Literal n × Literal n
abbrev Vertex (n : Nat) := Fin 3 ⊕ (Fin n ⊕ (Clause n × Fin 6))
abbrev Edge (n : Nat) := Clause n × Fin 10

def literal {n : Nat} (j : Clause n) (i : Fin 3) : Literal n :=
  ![j.1, j.2.1, j.2.2] i

def sign {n : Nat} (j : Clause n) (i : Fin 3) : Bool := (literal j i).2

def label {n : Nat} (labels : Fin n → Bool) (j : Clause n) (i : Fin 3) : Bool :=
  labels (literal j i).1

def terminal {n : Nat} (a : Fin 3) : Vertex n := .inl a
def port {n : Nat} (i : Fin n) : Vertex n := .inr (.inl i)

def locate {n : Nat} (j : Clause n) : Point → Vertex n
  | .inl a => terminal a
  | .inr (.inl i) => port (literal j i).1
  | .inr (.inr r) => .inr (.inr (j, r))

def edgeStart {n : Nat} (e : Edge n) : Vertex n := locate e.1 (start (sign e.1) e.2)
def edgeFinish {n : Nat} (e : Edge n) : Vertex n := locate e.1 (finish e.2)
def edgeTag {n : Nat} (e : Edge n) : Option (Clause n) := if e.2 = 9 then some e.1 else none

theorem tagExact {n : Nat} (e : Edge n) (j : Clause n) :
    edgeTag e = some j ↔ e.1 = j ∧ e.2 = 9 := by
  by_cases last : e.2 = 9 <;> simp [edgeTag, last]

def literalIndex (r : Fin 6) : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

@[simp] theorem literalIndexCopy (i : Fin 3) : literalIndex (copyIndex i) = i := by
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp] theorem literalIndexMid (i : Fin 3) : literalIndex (midIndex i) = i := by
  apply Fin.ext
  change (i.val + 3) % 3 = i.val
  omega

def group {n : Nat} : Vertex n → Fin (n+1)
  | .inl _ => 0
  | .inr (.inl i) => i.succ
  | .inr (.inr (j, r)) => (literal j (literalIndex r)).1.succ

private theorem portAndMidGroup {n : Nat} (j : Clause n) (i : Fin 3) :
    group (locate j (midPoint i)) = group (locate j (localPort i)) := by
  simp [locate, midPoint, localPort, group, port]

private theorem portAndCopyGroup {n : Nat} (j : Clause n) (i : Fin 3) :
    group (locate j (copyPoint i)) = group (locate j (localPort i)) := by
  simp [locate, copyPoint, localPort, group, port]

def Join {n : Nat} (a b : Vertex n) : Prop :=
  (a = terminal 0 ∧ b = terminal 1) ∨ (a = terminal 1 ∧ b = terminal 0) ∨
  (a = terminal 1 ∧ b = terminal 2) ∨ (a = terminal 2 ∧ b = terminal 1) ∨
  ∃ e : Edge n, isWire e.2 = true ∧
    ((edgeStart e = a ∧ edgeFinish e = b) ∨ (edgeStart e = b ∧ edgeFinish e = a))

private theorem joinSymm {n : Nat} {a b : Vertex n} (h : Join a b) : Join b a := by
  rcases h with h | h | h | h | ⟨e, wire, h | h⟩
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, wire, Or.inr h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, wire, Or.inl h⟩)))

private theorem wireJoin {n : Nat} (e : Edge n) (wire : isWire e.2 = true) :
    Join (edgeStart e) (edgeFinish e) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨e, wire, Or.inl ⟨rfl, rfl⟩⟩)))

private theorem wireGroup {n : Nat} (e : Edge n) (wire : isWire e.2 = true) :
    group (edgeStart e) = group (edgeFinish e) := by
  let (j, r) := e
  have small : r.val < 6 := of_decide_eq_true wire
  change group (locate j (start (sign j) r)) = group (locate j (finish r))
  by_cases first : r.val < 3
  · let i : Fin 3 := ⟨r.val, first⟩
    have eqr : r = portWire i := rfl
    obtain ⟨a, b, _⟩ := portWireShape (sign j) i
    rw [eqr, a, b]
    exact (portAndMidGroup j i).symm
  · let i : Fin 3 := ⟨r.val - 3, by omega⟩
    have eqr : r = copyWire i := by
      apply Fin.ext
      change r.val = r.val - 3 + 3
      omega
    obtain ⟨a, b, _⟩ := copyWireShape (sign j) i
    rw [eqr, a, b]
    split
    · exact (portAndCopyGroup j i).symm
    · exact (portAndMidGroup j i).trans (portAndCopyGroup j i).symm

private theorem joinGroup {n : Nat} {a b : Vertex n} (h : Join a b) : group a = group b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨e, wire, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  all_goals first | rfl | exact wireGroup e wire | exact (wireGroup e wire).symm

private abbrev Path {n : Nat} : Vertex n → Vertex n → Prop := Relation.ReflTransGen Join

private theorem pathSymm {n : Nat} {a b : Vertex n} (h : Path a b) : Path b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (joinSymm h)

private theorem portToMid {n : Nat} (j : Clause n) (i : Fin 3) :
    Path (locate j (localPort i)) (locate j (midPoint i)) := by
  obtain ⟨a, b, wire⟩ := portWireShape (sign j) i
  have h := wireJoin (j, portWire i) wire
  exact .single (by simpa only [edgeStart, edgeFinish, a, b] using h)

private theorem portToCopy {n : Nat} (j : Clause n) (i : Fin 3) :
    Path (locate j (localPort i)) (locate j (copyPoint i)) := by
  obtain ⟨a, b, wire⟩ := copyWireShape (sign j) i
  have h := wireJoin (j, copyWire i) wire
  have link : Join (locate j (if sign j i then localPort i else midPoint i))
      (locate j (copyPoint i)) := by
    simpa only [edgeStart, edgeFinish, a, b] using h
  cases signed : sign j i
  · exact (portToMid j i).tail (by simpa only [signed, Bool.false_eq_true, ite_false] using link)
  · exact .single (by simpa only [signed, ite_true] using link)

private def groupRoot {n : Nat} : Fin (n+1) → Vertex n := Fin.cases (terminal 0) port

private theorem pathToRoot {n : Nat} (a : Vertex n) : Path a (groupRoot (group a)) := by
  rcases a with i | i | ⟨j,r⟩
  · change Path (terminal i) (terminal 0)
    have first : Join (terminal 1 : Vertex n) (terminal 0) := Or.inr (Or.inl ⟨rfl,rfl⟩)
    have second : Join (terminal 2 : Vertex n) (terminal 1) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    fin_cases i
    · exact .refl
    · exact .single first
    · exact (Relation.ReflTransGen.single second).tail first
  · simpa only [group, groupRoot, Fin.cases_succ, port] using (Relation.ReflTransGen.refl : Path (port i) (port i))
  · have rootPort : groupRoot (group (.inr (.inr (j,r)))) = port (literal j (literalIndex r)).1 := by
      simp only [group, groupRoot, Fin.cases_succ]
    rw [rootPort]
    by_cases first : r.val < 3
    · let i : Fin 3 := ⟨r.val, first⟩
      have eqr : r = copyIndex i := rfl
      rw [eqr, literalIndexCopy]
      exact pathSymm (portToCopy j i)
    · let i : Fin 3 := ⟨r.val - 3, by omega⟩
      have eqr : r = midIndex i := by
        apply Fin.ext
        change r.val = r.val - 3 + 3
        omega
      rw [eqr, literalIndexMid]
      exact pathSymm (portToMid j i)

theorem connectedExactly {n : Nat} (a b : Vertex n) : Path a b ↔ group a = group b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (joinGroup edge)
  · intro same
    exact (pathToRoot a).trans (pathSymm (same ▸ pathToRoot b))

def modelHeight {n : Nat} (p : Bool) (labels : Fin n → Bool) : Vertex n → Int
  | .inl a => anchorHeight p a
  | .inr (.inl i) => portHeight (labels i)
  | .inr (.inr (j, r)) => localHeight p (label labels j) (sign j) (.inr (.inr r))

theorem modelAt {n : Nat} (p : Bool) (labels : Fin n → Bool) (j : Clause n) (v : Point) :
    modelHeight p labels (locate j v) = localHeight p (label labels j) (sign j) v := by
  rcases v with a | i | r <;> rfl

def ClauseOK {n : Nat} (release : Clause n → Bool) (labels : Fin n → Bool) (j : Clause n) : Prop :=
  release j = true ∨ labels j.1.1 ≠ j.1.2 ∨ labels j.2.1.1 ≠ j.2.1.2 ∨
    labels j.2.2.1 ≠ j.2.2.2

theorem modelRange {n : Nat} (p : Bool) (release : Clause n → Bool) (labels : Fin n → Bool)
    (good : ∀ j, p = false ∨ ClauseOK release labels j) (v : Vertex n) :
    -1 ≤ modelHeight p labels v ∧ modelHeight p labels v ≤ 1 := by
  rcases v with a | i | ⟨j,r⟩
  · have all : ∀ (b : Bool) (a : Fin 3), -1 ≤ anchorHeight b a ∧ anchorHeight b a ≤ 1 := by decide
    exact all p a
  · have all : ∀ b : Bool, -1 ≤ portHeight b ∧ portHeight b ≤ 1 := by decide
    exact all (labels i)
  · exact (localForward p (release j) (label labels j) (sign j) (good j)).2 (.inr (.inr r))

theorem tagPermission {n : Nat} (release : Clause n → Bool) (j : Clause n) (e : Fin 10) :
    (edgeTag (j,e)).elim false release = if e = 9 then release j else false := by
  by_cases named : e = 9 <;> simp [edgeTag, named]

theorem modelLegal {n : Nat} (p : Bool) (release : Clause n → Bool) (labels : Fin n → Bool)
    (good : ∀ j, p = false ∨ ClauseOK release labels j) (j : Clause n) (e : Fin 10) :
    let d := (modelHeight p labels (edgeFinish (j,e)) -
      modelHeight p labels (edgeStart (j,e))).natAbs
    if isWire e then d = 1 else d ≤ 1 ∨ (d = 2 ∧ (edgeTag (j,e)).elim false release = true) := by
  simpa only [edgeStart, edgeFinish, modelAt, tagPermission, edgeOK] using
    (localForward p (release j) (label labels j) (sign j) (good j)).1 e

theorem modelPortParity {n : Nat} (p : Bool) (labels : Fin n → Bool) (i : Fin n) :
    (modelHeight p labels (port i) - modelHeight p labels (terminal 0)) % 2 = bitHeight (labels i) := by
  have all : ∀ b : Bool, (portHeight b - (-1)) % 2 = bitHeight b := by decide
  exact all (labels i)
end PEqualNP.Outside.L_lib_2736

open PEqualNP.Outside.L_lib_2736

theorem PEqualNP.Outside.L_lib_2736 : (∀ n : Nat, let V := Fin n
  let Lit := V × Bool
  let J := Lit × Lit × Lit
  ∃ k q : Nat, k ≤ 128*(n+1)^3 ∧ q ≤ 128*(n+1)^3 ∧
    ∃ (s m t : Fin k) (port : V → Fin k) (u v : Fin q → Fin k)
        (wire : Fin q → Bool) (tag : Fin q → Option J) (group : Fin k → Fin (n+1)),
      s ≠ m ∧ m ≠ t ∧ s ≠ t ∧ Function.Injective port ∧
      group s = 0 ∧ group m = 0 ∧ group t = 0 ∧ (∀ i, (group (port i)).val = i.val+1) ∧
      (∀ j, ∃! e, tag e = some j) ∧ (∀ e j, tag e = some j → wire e = false) ∧
      let join := fun a b : Fin k =>
        (a=s ∧ b=m) ∨ (a=m ∧ b=s) ∨ (a=m ∧ b=t) ∨ (a=t ∧ b=m) ∨
          ∃ e, wire e = true ∧ ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
      (∀ a b, Relation.ReflTransGen join a b ↔ group a = group b) ∧
      ∀ (release : J → Bool) (labels : V → Bool),
        let sat := fun l : Lit => labels l.1 ≠ l.2
        let good := fun (direction : Int) =>
          ∃ (h : Fin k → Int) (p : Fin k → Nat → Fin 3) (mid : Fin q → Fin 3) (left right : Fin 3),
            (∀ z, p z 0 = 0 ∧ p z 12 = 0 ∧ (∀ i < 12, p z i ≠ p z (i+1)) ∧
              (∑ i ∈ Finset.range 12, if ((p z i).val+1) % 3 = (p z (i+1)).val then (1 : Int) else -1) =
                6*h z) ∧
            (∀ i, (h (port i) - h s) % 2 = (if labels i then 1 else 0)) ∧
            left ≠ p s 12 ∧ left ≠ p m 12 ∧ right ≠ p m 12 ∧ right ≠ p t 12 ∧
            h m - h s = 1 ∧ h t - h m = direction ∧ direction.natAbs = 1 ∧
            ∀ e, mid e ≠ p (u e) 12 ∧ mid e ≠ p (v e) 12 ∧
              let d := (h (v e) - h (u e)).natAbs
              if wire e then d = 1 else
                d ≤ 1 ∨ (d = 2 ∧ (tag e).elim false release = true)
        good (-1) ∧ (good 1 ↔ ∀ j : J, release j = true ∨ sat j.1 ∨ sat j.2.1 ∨ sat j.2.2)) := by
  intro n
  dsimp only
  let k := Fintype.card (Vertex n)
  let q := Fintype.card (Edge n)
  let pointCode := Fintype.equivFin (Vertex n)
  let edgeCode := Fintype.equivFin (Edge n)
  have cardK : k = 3 + n + 48 * n^3 := by
    simp [k, Clause, Literal, Fintype.card_sum, Fintype.card_prod]
    ring
  have cardQ : q = 80 * n^3 := by
    simp [q, Clause, Literal, Fintype.card_prod]
    ring
  have expansion : (n+1)^3 = n^3 + 3 * n^2 + 3*n + 1 := by ring
  have boundK : k ≤ 128 * (n+1)^3 := by rw [cardK, expansion]; omega
  have boundQ : q ≤ 128 * (n+1)^3 := by rw [cardQ, expansion]; omega
  let s := pointCode (terminal 0)
  let m := pointCode (terminal 1)
  let t := pointCode (terminal 2)
  let ports (i : Fin n) := pointCode (port i)
  let u (e : Fin q) := pointCode (edgeStart (edgeCode.symm e))
  let v (e : Fin q) := pointCode (edgeFinish (edgeCode.symm e))
  let wire (e : Fin q) := isWire (edgeCode.symm e).2
  let tag (e : Fin q) := edgeTag (edgeCode.symm e)
  let groups (a : Fin k) := group (pointCode.symm a)
  have separate {a b : Fin 3} (hne : a ≠ b) :
      pointCode (terminal a) ≠ pointCode (terminal b) :=
    fun eq => hne (Sum.inl.inj (pointCode.injective eq))
  refine ⟨k, q, boundK, boundQ, s, m, t, ports, u, v, wire, tag, groups,
    separate (by decide), separate (by decide), separate (by decide), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b same
    exact Sum.inl.inj (Sum.inr.inj (pointCode.injective same))
  · simp [groups, s, terminal, group]
  · simp [groups, m, terminal, group]
  · simp [groups, t, terminal, group]
  · intro i
    simp [groups, ports, port, group]
  · intro j
    refine ⟨edgeCode (j, 9), ?_, ?_⟩
    · change edgeTag (edgeCode.symm (edgeCode (j,9))) = some j
      rw [edgeCode.symm_apply_apply]
      exact (tagExact (j, 9) j).mpr ⟨rfl, rfl⟩
    · intro e named
      have loc := (tagExact (edgeCode.symm e) j).mp named
      apply edgeCode.symm.injective
      rw [edgeCode.symm_apply_apply]
      exact Prod.ext loc.1 loc.2
  · intro e j named
    have last := ((tagExact (edgeCode.symm e) j).mp named).2
    change isWire (edgeCode.symm e).2 = false
    rw [last]
    rfl
  · let join (a b : Fin k) : Prop :=
      (a=s ∧ b=m) ∨ (a=m ∧ b=s) ∨ (a=m ∧ b=t) ∨ (a=t ∧ b=m) ∨
      ∃ e, wire e = true ∧ ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
    change ∀ a b, Relation.ReflTransGen join a b ↔ groups a = groups b
    have link (a b : Vertex n) : join (pointCode a) (pointCode b) ↔ Join a b := by
      simp only [join, s, m, t, u, v, wire, Equiv.apply_eq_iff_eq, Join]
      rw [← edgeCode.symm.surjective.exists (p := fun e : Edge n =>
        isWire e.2 = true ∧ (edgeStart e = a ∧ edgeFinish e = b ∨
          edgeStart e = b ∧ edgeFinish e = a))]
    have pull (a b : Fin k) (h : join a b) : Join (pointCode.symm a) (pointCode.symm b) := by
      apply (link _ _).mp
      simpa only [pointCode.apply_symm_apply] using h
    intro a b
    constructor
    · intro h
      exact (connectedExactly _ _).mp (Relation.ReflTransGen.lift pointCode.symm pull a b h)
    · intro h
      have step := (connectedExactly _ _).mpr h
      have push (x y : Vertex n) (hxy : Join x y) : join (pointCode x) (pointCode y) :=
        (link x y).mpr hxy
      simpa only [Function.onFun, pointCode.apply_symm_apply] using
        Relation.ReflTransGen.lift (p := join) pointCode push (pointCode.symm a) (pointCode.symm b) step
  · intro release labels
    let good (direction : Int) :=
      ∃ (h : Fin k → Int) (p : Fin k → Nat → Fin 3) (mid : Fin q → Fin 3) (left right : Fin 3),
        (∀ z, p z 0 = 0 ∧ p z 12 = 0 ∧ (∀ i < 12, p z i ≠ p z (i+1)) ∧
          (∑ i ∈ Finset.range 12, if ((p z i).val+1) % 3 = (p z (i+1)).val then (1 : Int) else -1) =
            6*h z) ∧
        (∀ i, (h (ports i) - h s) % 2 = (if labels i then 1 else 0)) ∧
        left ≠ p s 12 ∧ left ≠ p m 12 ∧ right ≠ p m 12 ∧ right ≠ p t 12 ∧
        h m - h s = 1 ∧ h t - h m = direction ∧ direction.natAbs = 1 ∧
        ∀ e, mid e ≠ p (u e) 12 ∧ mid e ≠ p (v e) 12 ∧
          let d := (h (v e) - h (u e)).natAbs
          if wire e then d = 1 else d ≤ 1 ∨ (d = 2 ∧ (tag e).elim false release = true)
    change good (-1) ∧ (good 1 ↔ ∀ j, ClauseOK release labels j)
    have construct (positive : Bool) (allowed : ∀ j, positive = false ∨ ClauseOK release labels j) :
        good (if positive then 1 else -1) := by
      let h (a : Fin k) := modelHeight positive labels (pointCode.symm a)
      have hrange (a) := modelRange positive release labels allowed (pointCode.symm a)
      let level (a : Fin k) : Fin 3 := ⟨(h a + 1).toNat, by
        have limits : -1 ≤ h a ∧ h a ≤ 1 := hrange a
        omega⟩
      let p (a : Fin k) : Nat → Fin 3 := windingColor (level a)
      have endpoint (a : Fin k) : p a 12 = 0 := (windingThree (level a)).2.1
      have anchorSteps (b : Bool) :
          anchorHeight b 1 - anchorHeight b 0 = 1 ∧
          anchorHeight b 2 - anchorHeight b 1 = (if b then 1 else -1) ∧
          Int.natAbs (if b then 1 else -1) = 1 := by
        cases b <;> decide
      obtain ⟨step, direction, absDirection⟩ := anchorSteps positive
      refine ⟨h, p, (fun _ => 1), 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, absDirection, ?_⟩
      · intro a
        obtain ⟨startAtZero, endAtZero, adjacent, sum⟩ := windingThree (level a)
        have levelEq : ((level a).val : Int) - 1 = h a := by
          have limits : -1 ≤ h a ∧ h a ≤ 1 := hrange a
          change (↑(h a + 1).toNat : Int) - 1 = h a
          omega
        exact ⟨startAtZero, endAtZero, fun i hi => adjacent ⟨i, hi⟩,
          sum.trans (congrArg (6 * ·) levelEq)⟩
      · intro i
        simpa only [h, ports, s, pointCode.symm_apply_apply, bitHeight] using modelPortParity positive labels i
      · rw [endpoint]; decide
      · rw [endpoint]; decide
      · rw [endpoint]; decide
      · rw [endpoint]; decide
      · simpa only [h, m, s, pointCode.symm_apply_apply, terminal, modelHeight] using step
      · simpa only [h, t, m, pointCode.symm_apply_apply, terminal, modelHeight] using direction
      · intro e
        rw [endpoint (u e), endpoint (v e)]
        have different : (1 : Fin 3) ≠ 0 := by decide
        refine ⟨different, different, ?_⟩
        simpa only [h, u, v, wire, tag, pointCode.symm_apply_apply] using
          modelLegal positive release labels allowed (edgeCode.symm e).1 (edgeCode.symm e).2
    refine ⟨construct false (fun _ => Or.inl rfl), ?_⟩
    constructor
    · rintro ⟨h, _, _, _, _, _, portParity, _, _, _, _, first, second, _, edges⟩ j
      have fullSpan : h t = h s + 2 := by omega
      let localH (a : Point) := h (pointCode (locate j a))
      apply localReverse (label labels j) (sign j) (release j) localH fullSpan
      · intro i
        exact portParity (literal j i).1
      · intro e
        obtain ⟨_, _, valid⟩ := edges (edgeCode (j,e))
        simpa only [u, v, wire, tag, edgeCode.symm_apply_apply, edgeStart, edgeFinish,
          tagPermission, edgeOK, localH] using valid
    · intro allowed
      exact construct true (fun j => Or.inr (allowed j))
