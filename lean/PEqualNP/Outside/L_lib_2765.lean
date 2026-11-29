import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2765

abbrev Word (r : Nat) := Fin r → Bool

inductive Wall where
  | anchor
  | seed
  | input
  | output (expected : Bool)
  | final (released : Bool)

def Wall.allowed : Wall → Finset Int
  | .anchor => {0, 2}
  | .seed => {-2, 0, 2}
  | .input => {-1, 0}
  | .output false => {0, 1, 3}
  | .output true => {0, 1, 2}
  | .final false => {-2, 0}
  | .final true => {-2, 0, 2}

def Wall.sameParity (wall : Wall) : Prop :=
  ∀ x y : Int, x ∈ wall.allowed → y ∈ wall.allowed → x % 2 = y % 2

def Wall.mixed : Wall → Bool
  | .input | .output _ => true
  | _ => false

theorem wallParity (wall : Wall) : wall.sameParity ↔ wall.mixed = false := by
  have evenSet (d : Wall)
      (h : ∀ x : Int, x ∈ d.allowed → x % 2 = 0) : d.sameParity :=
    fun x y hx hy => (h x hx).trans (h y hy).symm
  have both (d : Wall) (a b : Int) (ha : a ∈ d.allowed) (hb : b ∈ d.allowed)
      (ne : a % 2 ≠ b % 2) : ¬d.sameParity := fun h => ne (h a b ha hb)
  cases wall with
  | anchor =>
    simp only [Wall.mixed, iff_true]
    apply evenSet
    simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton]
    intro x h
    omega
  | seed =>
    simp only [Wall.mixed, iff_true]
    apply evenSet
    simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton]
    intro x h
    omega
  | input =>
    simp only [Wall.mixed, Bool.true_eq_false, iff_false]
    exact both .input 0 (-1) (by decide) (by decide) (by decide)
  | output expected =>
    simp only [Wall.mixed, Bool.true_eq_false, iff_false]
    exact both (.output expected) 0 1 (by cases expected <;> decide)
      (by cases expected <;> decide) (by decide)
  | final released =>
    simp only [Wall.mixed, iff_true]
    apply evenSet
    cases released <;>
      simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] <;>
      intro x h <;> omega

theorem wallRadius (wall : Wall) (x : Int) (h : x ∈ wall.allowed) : x.natAbs ≤ 3 := by
  cases wall with
  | output b | final b =>
    cases b <;> simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] at h <;> omega
  | anchor | seed | input =>
    simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] at h
    omega

theorem wallConvex (wall : Wall) (x y z : Int)
    (hx : x ∈ wall.allowed) (hz : z ∈ wall.allowed)
    (xy : x % 2 = y % 2) (yz : y % 2 = z % 2) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ wall.allowed := by
  cases wall with
  | output b | final b =>
    cases b <;> simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] at hx hz ⊢ <;> omega
  | anchor | seed | input =>
    simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] at hx hz ⊢
    omega

def bitHeight (b : Bool) : Int := if b then 1 else 0

theorem anchorAllowed {a : Int} (h : a = 0 ∨ a = 2) : a ∈ Wall.anchor.allowed := by
  rcases h with rfl | rfl <;> decide

theorem anchorValues {a : Int} (h : a ∈ Wall.anchor.allowed) : a = 0 ∨ a = 2 := by
  simpa only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] using h

theorem matchingStep (bit : Bool) (a b hidden : Int)
    (ha : a ∈ Wall.anchor.allowed) (hb : b ∈ Wall.anchor.allowed)
    (link : hidden - bitHeight bit ∈ Wall.seed.allowed)
    (enter : hidden - a ∈ Wall.input.allowed)
    (exit : b - hidden ∈ (Wall.output bit).allowed) :
    b = a := by
  cases bit <;>
    simp only [Wall.allowed, bitHeight, Bool.false_eq_true, ite_false, ite_true,
      Finset.mem_insert, Finset.mem_singleton] at ha hb link enter exit <;> omega

def heightAlong {r : Nat} (w g : Word r) (base : Int) (i : Nat) : Int :=
  if ∃ t : Fin r, t.val < i ∧ w t ≠ g t then 2 else base

theorem heightAtZero {r : Nat} (w g : Word r) (base : Int) :
    heightAlong w g base 0 = base := by simp [heightAlong]

theorem heightValues {r : Nat} (w g : Word r) {base : Int} (allowed : base = 0 ∨ base = 2)
    (i : Nat) : heightAlong w g base i = 0 ∨ heightAlong w g base i = 2 := by
  unfold heightAlong
  split
  · exact Or.inr rfl
  · exact allowed

private theorem prefixMismatch {r : Nat} (w g : Word r) (t : Fin r) :
    (∃ s : Fin r, s.val < t.val + 1 ∧ w s ≠ g s) ↔
      (∃ s : Fin r, s.val < t.val ∧ w s ≠ g s) ∨ w t ≠ g t := by
  constructor
  · rintro ⟨s, hs, hd⟩
    by_cases earlier : s.val < t.val
    · exact Or.inl ⟨s, earlier, hd⟩
    · have same : s = t := Fin.ext (by omega)
      exact Or.inr (same ▸ hd)
  · rintro (⟨s, hs, hd⟩ | hd)
    · exact ⟨s, by omega, hd⟩
    · exact ⟨t, by omega, hd⟩

private theorem forwardCases : ∀ (base seen expected bit : Bool),
    let a : Int := if seen then 2 else 2 * bitHeight base
    let b : Int := if seen = true ∨ expected ≠ bit then 2 else 2 * bitHeight base
    let u := a - bitHeight bit
    (u - bitHeight bit ∈ Wall.seed.allowed) ∧
      (u - a ∈ Wall.input.allowed) ∧ (b - u ∈ (Wall.output expected).allowed) := by decide

theorem forwardStep {r : Nat} (w g : Word r) (base : Int) (allowed : base = 0 ∨ base = 2) (t : Fin r) :
    let a := heightAlong w g base t.val
    let b := heightAlong w g base (t.val + 1)
    let u := a - bitHeight (g t)
    (u - bitHeight (g t) ∈ Wall.seed.allowed) ∧
      (u - a ∈ Wall.input.allowed) ∧ (b - u ∈ (Wall.output (w t)).allowed) := by
  have checked (b : Bool) : let a := heightAlong w g (2 * bitHeight b) t.val
      let next := heightAlong w g (2 * bitHeight b) (t.val + 1)
      let u := a - bitHeight (g t)
      (u - bitHeight (g t) ∈ Wall.seed.allowed) ∧
        (u - a ∈ Wall.input.allowed) ∧ (next - u ∈ (Wall.output (w t)).allowed) := by
    by_cases seen : ∃ s : Fin r, s.val < t.val ∧ w s ≠ g s
    · simpa only [heightAlong, prefixMismatch w g t, seen, eq_self, true_or, ite_true] using
        forwardCases b true (w t) (g t)
    · simpa only [heightAlong, prefixMismatch w g t, seen, Bool.false_eq_true, false_or, ite_false] using
        forwardCases b false (w t) (g t)
  rcases allowed with rfl | rfl
  · exact checked false
  · exact checked true

def windingColor (level : Fin 4) (i : Nat) : Fin 3 :=
  ⟨(if i ≤ 6 + 3 * level.val then i else 18 - i) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
theorem windingFour (level : Fin 4) :
    windingColor level 0 = 0 ∧ windingColor level 18 = 0 ∧
    (∀ i : Fin 18, windingColor level i.val ≠ windingColor level (i.val+1)) ∧
    (∑ i ∈ Finset.range 18, if ((windingColor level i).val+1) % 3 =
      (windingColor level (i+1)).val then (1 : Int) else -1) = 6 * ((level.val : Int) - 1) := by
  fin_cases level <;> decide +kernel

abbrev Key (k r : Nat) := Word r × Fin k × Fin k
abbrev Vertex (k r : Nat) := Unit ⊕ (Fin k ⊕ (Fin r ⊕ (Key k r × (Fin r ⊕ Fin r))))
abbrev Edge (k r : Nat) := Fin k ⊕ ((Key k r × Fin r × Fin 4) ⊕ Key k r)
abbrev Release (k r : Nat) := Word r → Fin k → Fin k → Bool

def anchor {k r : Nat} : Vertex k r := .inl ()
def port {k r : Nat} (i : Fin k) : Vertex k r := .inr (.inl i)
def seed {k r : Nat} (t : Fin r) : Vertex k r := .inr (.inr (.inl t))
def evenNode {k r : Nat} (key : Key k r) (t : Fin r) : Vertex k r := .inr (.inr (.inr (key, .inl t)))
def hidden {k r : Nat} (key : Key k r) (t : Fin r) : Vertex k r := .inr (.inr (.inr (key, .inr t)))

def chain {k r : Nat} (key : Key k r) : Fin (r+1) → Vertex k r :=
  Fin.cases (port key.2.1) (evenNode key)

def portEdge {k r : Nat} (i : Fin k) : Edge k r := .inl i
def bitEdge {k r : Nat} (key : Key k r) (t : Fin r) (step : Fin 4) : Edge k r := .inr (.inl (key,t,step))
def endEdge {k r : Nat} (key : Key k r) : Edge k r := .inr (.inr key)

def start {k r : Nat} : Edge k r → Vertex k r
  | .inl _ => anchor
  | .inr (.inl (key,t,step)) => ![anchor, seed t, chain key t.castSucc, hidden key t] step
  | .inr (.inr key) => chain key (Fin.last r)

def finish {k r : Nat} : Edge k r → Vertex k r
  | .inl i => port i
  | .inr (.inl (key,t,step)) => ![evenNode key t, hidden key t, hidden key t, evenNode key t] step
  | .inr (.inr key) => port key.2.2

def openLast {k r : Nat} (release : Release k r) (key : Key k r) : Bool :=
  decide (key.2.1 ≠ key.2.2) && release key.1 key.2.1 key.2.2

def wall {k r : Nat} (release : Release k r) : Edge k r → Wall
  | .inl _ => .anchor
  | .inr (.inl (key,t,step)) => ![.anchor, .seed, .input, .output (key.1 t)] step
  | .inr (.inr key) => .final (openLast release key)

def fixed {k r : Nat} (e : Edge k r) : Finset Int := (wall (fun _ _ _ => false) e).allowed

def tag {k r : Nat} : Edge k r → Option (Key k r)
  | .inr (.inr key) => if key.2.1 = key.2.2 then none else some key
  | _ => none

theorem tagExact {k r : Nat} (e : Edge k r) (key : Key k r) :
    tag e = some key ↔ e = endEdge key ∧ key.2.1 ≠ key.2.2 := by
  rcases e with i | ⟨p,t,step⟩ | p
  · simp [tag, endEdge]
  · simp [tag, endEdge]
  · by_cases same : p.2.1 = p.2.2
    · simp [tag, endEdge, same]
      rintro rfl
      exact same
    · simp [tag, endEdge, same]
      rintro rfl
      exact same

theorem finalNoTwo {k r : Nat} (key : Key k r) : (2 : Int) ∉ fixed (endEdge key) := by
  simp [fixed, endEdge, wall, openLast, Wall.allowed]

def Permit {k r : Nat} (release : Release k r) (e : Edge k r) (x : Int) : Prop :=
  x ∈ fixed e ∨ (x = 2 ∧ ∃ w i j, tag e = some (w,i,j) ∧ release w i j = true)

theorem permitWall {k r : Nat} (release : Release k r) (e : Edge k r) (x : Int) :
    Permit release e x ↔ x ∈ (wall release e).allowed := by
  rcases e with i | ⟨key,t,step⟩ | ⟨w,i,j⟩
  · simp [Permit, tag, fixed, wall]
  · simp [Permit, tag, fixed, wall]
  · by_cases same : i = j
    · simp [Permit, tag, fixed, wall, openLast, same]
    · cases rel : release w i j <;>
        simp [Permit, tag, fixed, wall, openLast, Wall.allowed, same, rel, or_assoc]

def group {k r : Nat} : Vertex k r → Nat
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr (.inl t)) => t.val + 1
  | .inr (.inr (.inr (_, .inl _))) => 0
  | .inr (.inr (.inr (_, .inr t))) => t.val + 1

private theorem chainGroup {k r : Nat} (key : Key k r) (i : Fin (r+1)) :
    group (chain key i) = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem groupBound {k r : Nat} (a : Vertex k r) : group a ≤ r := by
  rcases a with a | i | t | ⟨key,t | t⟩
  all_goals simp only [group]
  all_goals first | exact Nat.zero_le _ | exact t.isLt

def Link {k r : Nat} (release : Release k r) (a b : Vertex k r) : Prop :=
  ∃ e, ((start e = a ∧ finish e = b) ∨ (start e = b ∧ finish e = a)) ∧
    (wall release e).sameParity

private theorem edgeGroup {k r : Nat} (release : Release k r) (e : Edge k r)
    (parity : (wall release e).sameParity) : group (start e) = group (finish e) := by
  rcases e with i | ⟨key,t,step⟩ | key
  · rfl
  · have unmixed := (wallParity _).mp parity
    fin_cases step
    · rfl
    · rfl
    · exact False.elim (Bool.noConfusion unmixed)
    · exact False.elim (Bool.noConfusion unmixed)
  · exact chainGroup key (Fin.last r)

private abbrev Path {k r : Nat} (release : Release k r) :=
  Relation.ReflTransGen (Link release)

private theorem pathSymm {k r : Nat} {release : Release k r} {a b : Vertex k r}
    (h : Path release a b) : Path release b a := by
  induction h with
  | refl => exact .refl
  | tail _ last ih =>
    obtain ⟨e, incident, parity⟩ := last
    exact ih.head ⟨e, incident.symm, parity⟩

private theorem edgePath {k r : Nat} (release : Release k r) (e : Edge k r)
    (even : (wall release e).mixed = false) : Path release (start e) (finish e) :=
  .single ⟨e, Or.inl ⟨rfl,rfl⟩, (wallParity _).mpr even⟩

private def root {k r : Nat} (g : Nat) : Vertex k r :=
  if h : 0 < g ∧ g ≤ r then seed ⟨g - 1, by omega⟩ else anchor

private theorem rootZero {k r : Nat} : (root 0 : Vertex k r) = anchor := by simp [root]

private theorem rootSeed {k r : Nat} (t : Fin r) : (root (t.val+1) : Vertex k r) = seed t := by
  have h := t.isLt
  simp only [root, dite_eq_left (show 0 < t.val+1 ∧ t.val+1 ≤ r by omega)]
  rfl

private theorem pathRoot {k r : Nat} (release : Release k r) (a : Vertex k r) :
    Path release a (root (group a)) := by
  rcases a with ⟨⟩ | i | t | ⟨key,t | t⟩
  · change Path release anchor (root 0)
    rw [rootZero]
  · change Path release (port i) (root 0)
    rw [rootZero]
    exact pathSymm (edgePath release (portEdge i) rfl)
  · change Path release (seed t) (root (t.val+1))
    rw [rootSeed]
  · change Path release (evenNode key t) (root 0)
    rw [rootZero]
    exact pathSymm (edgePath release (bitEdge key t 0) rfl)
  · change Path release (hidden key t) (root (t.val+1))
    rw [rootSeed]
    exact pathSymm (edgePath release (bitEdge key t 1) rfl)

theorem pathGroup {k r : Nat} (release : Release k r) (a b : Vertex k r) :
    Relation.ReflTransGen (Link release) a b ↔ group a = group b := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩, parity⟩ := h
      · exact ih.trans (edgeGroup release e parity)
      · exact ih.trans (edgeGroup release e parity).symm
  · intro same
    exact (pathRoot release a).trans (pathSymm (same ▸ pathRoot release b))

def ModelOK {k r : Nat} (release : Release k r) (g : Word r) (z : Fin k → Int) : Prop :=
  (∀ i, z i = 0 ∨ z i = 2) ∧ ∀ i j, release g i j = false → z j ≤ z i

def modelHeight {k r : Nat} (g : Word r) (z : Fin k → Int) : Vertex k r → Int
  | .inl _ => 0
  | .inr (.inl i) => z i
  | .inr (.inr (.inl t)) => bitHeight (g t)
  | .inr (.inr (.inr (key, .inl t))) => heightAlong key.1 g (z key.2.1) (t.val + 1)
  | .inr (.inr (.inr (key, .inr t))) => heightAlong key.1 g (z key.2.1) t.val - bitHeight (g t)

private theorem modelChain {k r : Nat} (g : Word r) (z : Fin k → Int)
    (key : Key k r) (t : Fin (r+1)) :
    modelHeight g z (chain key t) = heightAlong key.1 g (z key.2.1) t.val := by
  refine Fin.cases ?_ (fun _ => ?_) t
  · exact (heightAtZero key.1 g (z key.2.1)).symm
  · rfl

theorem modelRange {k r : Nat} (g : Word r) (z : Fin k → Int) (legal : ∀ i, z i = 0 ∨ z i = 2)
    (a : Vertex k r) : -1 ≤ modelHeight g z a ∧ modelHeight g z a ≤ 2 := by
  have bit (b : Bool) : 0 ≤ bitHeight b ∧ bitHeight b ≤ 1 := by cases b <;> decide
  rcases a with ⟨⟩ | i | t | ⟨key,t | t⟩
  · change -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 2
    decide
  · change -1 ≤ z i ∧ z i ≤ 2
    have := legal i
    omega
  · change -1 ≤ bitHeight (g t) ∧ bitHeight (g t) ≤ 2
    have := bit (g t)
    omega
  · change -1 ≤ heightAlong key.1 g (z key.2.1) (t.val + 1) ∧
      heightAlong key.1 g (z key.2.1) (t.val + 1) ≤ 2
    have := heightValues key.1 g (legal key.2.1) (t.val + 1)
    omega
  · change -1 ≤ heightAlong key.1 g (z key.2.1) t.val - bitHeight (g t) ∧
      heightAlong key.1 g (z key.2.1) t.val - bitHeight (g t) ≤ 2
    have := heightValues key.1 g (legal key.2.1) t.val
    have := bit (g t)
    omega

private theorem modelFinal {k r : Nat} (release : Release k r) (g : Word r) (z : Fin k → Int)
    (good : ModelOK release g z) (w : Word r) (i j : Fin k) :
    z j - heightAlong w g (z i) r ∈ (Wall.final (openLast release (w,i,j))).allowed := by
  have zi := good.1 i
  have zj := good.1 j
  by_cases sameWord : w = g
  · subst w
    have endHeight : heightAlong g g (z i) r = z i := by simp [heightAlong]
    rw [endHeight]
    by_cases same : i = j
    · subst j
      simp [openLast, Wall.allowed]
    · cases rel : release g i j
      · have below := good.2 i j rel
        have shut : openLast release (g,i,j) = false := by simp [openLast, rel]
        rw [shut]
        simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton]
        omega
      · have opened : openLast release (g,i,j) = true := by simp [openLast, same, rel]
        rw [opened]
        simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton]
        omega
  · have seen : ∃ t : Fin r, t.val < r ∧ w t ≠ g t := by
      by_contra h
      apply sameWord
      funext t
      by_contra neq
      exact h ⟨t, t.isLt, neq⟩
    have endHeight : heightAlong w g (z i) r = 2 := ite_eq_left seen
    rw [endHeight]
    cases opened : openLast release (w,i,j) <;>
      simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem modelLegal {k r : Nat} (release : Release k r) (g : Word r) (z : Fin k → Int)
    (good : ModelOK release g z) (e : Edge k r) :
    modelHeight g z (finish e) - modelHeight g z (start e) ∈ (wall release e).allowed := by
  rcases e with i | ⟨key,t,step⟩ | ⟨w,i,j⟩
  · change z i - 0 ∈ Wall.anchor.allowed
    simpa only [sub_zero] using anchorAllowed (good.1 i)
  · obtain ⟨seedOK, inputOK, outputOK⟩ := forwardStep key.1 g (z key.2.1) (good.1 key.2.1) t
    fin_cases step
    · change heightAlong key.1 g (z key.2.1) (t.val + 1) - 0 ∈ Wall.anchor.allowed
      simpa only [sub_zero] using anchorAllowed (heightValues key.1 g (good.1 key.2.1) (t.val + 1))
    · exact seedOK
    · change modelHeight g z (hidden key t) - modelHeight g z (chain key t.castSucc) ∈ Wall.input.allowed
      rw [modelChain]
      exact inputOK
    · exact outputOK
  · change z j - modelHeight g z (chain (w,i,j) (Fin.last r)) ∈
      (Wall.final (openLast release (w,i,j))).allowed
    rw [modelChain]
    exact modelFinal release g z good w i j

theorem modelNecessary {k r : Nat} (release : Release k r) (g : Word r) (z : Fin k → Int)
    (h : Vertex k r → Int) (base : h anchor = 0) (ports : ∀ i, h (port i) = z i)
    (seeds : ∀ t, h (seed t) = bitHeight (g t))
    (edges : ∀ e, h (finish e) - h (start e) ∈ (wall release e).allowed) :
    ModelOK release g z := by
  have portAllowed (i : Fin k) : z i ∈ Wall.anchor.allowed := by
    have valid := edges (portEdge i)
    change h (port i) - h anchor ∈ Wall.anchor.allowed at valid
    simpa only [base, ports, sub_zero] using valid
  refine ⟨fun i => anchorValues (portAllowed i), ?_⟩
  intro i j closed
  let key : Key k r := (g,i,j)
  have evenAllowed (t : Fin r) : h (evenNode key t) ∈ Wall.anchor.allowed := by
    have valid := edges (bitEdge key t 0)
    change h (evenNode key t) - h anchor ∈ Wall.anchor.allowed at valid
    simpa only [base, sub_zero] using valid
  have aAllowed (t : Fin (r+1)) : h (chain key t) ∈ Wall.anchor.allowed := by
    refine Fin.cases ?_ (fun t => ?_) t
    · change h (port i) ∈ Wall.anchor.allowed
      simpa only [ports i] using portAllowed i
    · exact evenAllowed t
  have stays (t : Fin (r+1)) : h (chain key t) = z i := by
    induction t using Fin.induction with
    | zero => exact ports i
    | succ t ih =>
      have seedEdge := edges (bitEdge key t 1)
      have enters := edges (bitEdge key t 2)
      have exits := edges (bitEdge key t 3)
      change h (hidden key t) - h (seed t) ∈ Wall.seed.allowed at seedEdge
      change h (hidden key t) - h (chain key t.castSucc) ∈ Wall.input.allowed at enters
      change h (evenNode key t) - h (hidden key t) ∈ (Wall.output (g t)).allowed at exits
      rw [seeds] at seedEdge
      have equal := matchingStep (g t) _ _ _ (aAllowed t.castSucc) (evenAllowed t) seedEdge enters exits
      exact equal.trans ih
  have last := edges (endEdge key)
  change h (port j) - h (chain key (Fin.last r)) ∈ (Wall.final (openLast release key)).allowed at last
  have notOpen : openLast release key = false := by simp [openLast, key, closed]
  rw [ports, stays, notOpen] at last
  simp only [Wall.allowed, Finset.mem_insert, Finset.mem_singleton] at last
  omega
end PEqualNP.Outside.L_lib_2765

open PEqualNP.Outside.L_lib_2765

theorem PEqualNP.Outside.L_lib_2765 : (∀ k r : Nat, let V := Fin k
  let W := Fin r → Bool
  let bound := 16*(k+r+1)*(1+2^r*(k+1)^2)
  ∃ n q : Nat, n ≤ bound ∧ q ≤ bound ∧
    ∃ (s : Fin n) (port : V → Fin n) (seed : Fin r → Fin n)
      (u v : Fin q → Fin n) (fixed : Fin q → Finset Int)
      (tag : Fin q → Option (W × V × V)) (group : Fin n → Nat),
      Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
      (∀ i, group (port i) = 0) ∧ (∀ t, group (seed t) = t.val+1) ∧
      (∀ a, group a ≤ r) ∧
      (∀ w i j, i ≠ j → ∃! e, tag e = some (w,i,j)) ∧
      (∀ e w i j, tag e = some (w,i,j) → i ≠ j ∧ (2 : Int) ∉ fixed e) ∧
      ∀ release : W → V → V → Bool,
        let allow := fun (e : Fin q) (x : Int) => x ∈ fixed e ∨
          (x=2 ∧ ∃ w i j, tag e = some (w,i,j) ∧ release w i j = true)
        let link := fun (a b : Fin n) => ∃ e, ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a)) ∧
          ∀ x y, allow e x → allow e y → x % 2 = y % 2
        (∀ e x, allow e x → x.natAbs ≤ 3) ∧
        (∀ e x y z, allow e x → allow e z → x % 2 = y % 2 → y % 2 = z % 2 →
          x ≤ y → y ≤ z → allow e y) ∧
        (∀ a b, Relation.ReflTransGen link a b ↔ group a = group b) ∧
        ∀ (g : W) (z : V → Int),
          (∃ (h : Fin n → Int) (color : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
            h s = 0 ∧ (∀ i, h (port i) = z i) ∧
            (∀ t, h (seed t) = (if g t then 1 else 0)) ∧
            (∀ a, color a 0 = 0 ∧ color a 18 = 0 ∧
              (∀ j < 18, color a j ≠ color a (j+1)) ∧
              (∑ j ∈ Finset.range 18,
                 if ((color a j).val+1)%3 = (color a (j+1)).val then (1 : Int) else -1) = 6*h a) ∧
            ∀ e, mid e ≠ color (u e) 18 ∧ mid e ≠ color (v e) 18 ∧ allow e (h (v e)-h (u e))) ↔
          (∀ i, z i = 0 ∨ z i = 2) ∧ ∀ i j, release g i j = false → z j ≤ z i) := by
  intro k r
  dsimp only
  let n := Fintype.card (Vertex k r)
  let q := Fintype.card (Edge k r)
  let pointCode := Fintype.equivFin (Vertex k r)
  let edgeCode := Fintype.equivFin (Edge k r)
  let count := 2^r*k^2
  have cardN : n = 1 + k + r + count * (2*r) := by
    simp [n, Key, Word, count, Fintype.card_sum, Fintype.card_prod]
    ring
  have cardQ : q = k + count * (4*r+1) := by
    simp [q, Key, Word, count, Fintype.card_sum, Fintype.card_prod]
    ring
  let size := 16*(k+r+1)
  let countBound := 2^r*(k+1)^2
  have countLe : count ≤ countBound := Nat.mul_le_mul_left _ (by
    exact Nat.pow_le_pow_left (Nat.le_succ _) _)
  have sizeN : n ≤ size*(1+countBound) := calc
    n = 1 + k + r + count * (2*r) := cardN
    _ ≤ size + countBound * size :=
      Nat.add_le_add (by dsimp [size]; omega) (Nat.mul_le_mul countLe (by dsimp [size]; omega))
    _ = _ := by ring
  have sizeQ : q ≤ size*(1+countBound) := calc
    q = k + count * (4*r+1) := cardQ
    _ ≤ size + countBound * size :=
      Nat.add_le_add (by dsimp [size]; omega) (Nat.mul_le_mul countLe (by dsimp [size]; omega))
    _ = _ := by ring
  let s := pointCode anchor
  let ports (i : Fin k) := pointCode (port i)
  let seeds (t : Fin r) := pointCode (seed t)
  let u (e : Fin q) := pointCode (start (edgeCode.symm e))
  let v (e : Fin q) := pointCode (finish (edgeCode.symm e))
  let sets (e : Fin q) := fixed (edgeCode.symm e)
  let tags (e : Fin q) := tag (edgeCode.symm e)
  let groups (a : Fin n) := group (pointCode.symm a)
  refine ⟨n, q, sizeN, sizeQ, s, ports, seeds, u, v, sets, tags, groups,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j same
    exact Sum.inl.inj (Sum.inr.inj (pointCode.injective same))
  · intro i same
    exact Sum.inr_ne_inl (pointCode.injective same)
  · simp [groups, s, anchor, group]
  · intro i
    simp [groups, ports, port, group]
  · intro t
    simp [groups, seeds, seed, group]
  · intro a
    exact groupBound (pointCode.symm a)
  · intro w i j diff
    let key : Key k r := (w,i,j)
    refine ⟨edgeCode (endEdge key), ?_, ?_⟩
    · change tag (edgeCode.symm (edgeCode (endEdge key))) = some key
      rw [edgeCode.symm_apply_apply]
      exact (tagExact _ _).mpr ⟨rfl,diff⟩
    · intro e named
      apply edgeCode.symm.injective
      rw [edgeCode.symm_apply_apply]
      exact ((tagExact _ _).mp named).1
  · intro e w i j named
    obtain ⟨last, diff⟩ := (tagExact _ _).mp named
    refine ⟨diff, ?_⟩
    change (2 : Int) ∉ fixed (edgeCode.symm e)
    rw [last]
    exact finalNoTwo (w,i,j)
  · intro release
    let allow (e : Fin q) (x : Int) := Permit release (edgeCode.symm e) x
    let link (a b : Fin n) :=
      ∃ e, ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a)) ∧
        ∀ x y, allow e x → allow e y → x % 2 = y % 2
    have allowWall (e : Fin q) (x : Int) : allow e x ↔ x ∈ (wall release (edgeCode.symm e)).allowed :=
      permitWall release (edgeCode.symm e) x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e x h
      exact wallRadius _ x ((allowWall e x).mp h)
    · intro e x y z hx hz xy yz hxy hyz
      exact (allowWall e y).mpr
        (wallConvex _ x y z ((allowWall e x).mp hx) ((allowWall e z).mp hz) xy yz hxy hyz)
    · change ∀ a b, Relation.ReflTransGen link a b ↔ groups a = groups b
      have linkAt (a b : Vertex k r) : link (pointCode a) (pointCode b) ↔ Link release a b := by
        have parity (e : Fin q) :
            (∀ x y, allow e x → allow e y → x % 2 = y % 2) ↔
              (wall release (edgeCode.symm e)).sameParity := by
          simp only [allowWall, Wall.sameParity]
        simp only [link, Link, u, v, Equiv.apply_eq_iff_eq, parity]
        rw [← edgeCode.symm.surjective.exists (p := fun e : Edge k r =>
          ((start e = a ∧ finish e = b) ∨ (start e = b ∧ finish e = a)) ∧
          (wall release e).sameParity)]
      have pull (a b : Fin n) (h : link a b) : Link release (pointCode.symm a) (pointCode.symm b) := by
        apply (linkAt _ _).mp
        simpa only [pointCode.apply_symm_apply] using h
      intro a b
      constructor
      · intro h
        exact (pathGroup release _ _).mp (Relation.ReflTransGen.lift pointCode.symm pull a b h)
      · intro h
        have path := (pathGroup release _ _).mpr h
        have push (x y : Vertex k r) (hxy : Link release x y) : link (pointCode x) (pointCode y) :=
          (linkAt x y).mpr hxy
        simpa only [Function.onFun, pointCode.apply_symm_apply] using
          Relation.ReflTransGen.lift (p := link) pointCode push (pointCode.symm a) (pointCode.symm b) path
    · intro g z
      constructor
      · rintro ⟨h, _, _, base, atPort, atSeed, _, adj⟩
        apply modelNecessary release g z (fun a => h (pointCode a)) base atPort atSeed
        intro e
        have edgeOK := (allowWall (edgeCode e) _).mp (adj (edgeCode e)).2.2
        simpa only [u, v, edgeCode.symm_apply_apply] using edgeOK
      · intro good
        let h (a : Fin n) := modelHeight g z (pointCode.symm a)
        have hrange (a : Fin n) : -1 ≤ h a ∧ h a ≤ 2 := modelRange g z good.1 (pointCode.symm a)
        let level (a : Fin n) : Fin 4 := ⟨(h a + 1).toNat, by have := hrange a; omega⟩
        let color (a : Fin n) := windingColor (level a)
        have endpoint (a : Fin n) : color a 18 = 0 := (windingFour (level a)).2.1
        refine ⟨h, color, (fun _ => 1), ?_, ?_, ?_, ?_, ?_⟩
        · simp [h, s, anchor, modelHeight]
        · intro i
          simp [h, ports, port, modelHeight]
        · intro t
          simp [h, seeds, seed, modelHeight, bitHeight]
        · intro a
          obtain ⟨startAtZero, endAtZero, adjacent, sum⟩ := windingFour (level a)
          have levelEq : ((level a).val : Int) - 1 = h a := by
            have := hrange a
            change (↑(h a + 1).toNat : Int) - 1 = h a
            omega
          exact ⟨startAtZero, endAtZero, fun i hi => adjacent ⟨i, hi⟩,
            sum.trans (congrArg (6 * ·) levelEq)⟩
        · intro e
          rw [endpoint (u e), endpoint (v e)]
          have different : (1 : Fin 3) ≠ 0 := by decide
          refine ⟨different, different, (allowWall e _).mpr ?_⟩
          simpa only [h, u, v, pointCode.symm_apply_apply] using
            modelLegal release g z good (edgeCode.symm e)
