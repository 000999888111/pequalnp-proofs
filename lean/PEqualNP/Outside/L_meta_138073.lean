import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138073_aux
open PEqualNP.AndCount
open PEqualNP.AndCount.AndCountCircuit

abbrev V := Fin 8

def vars (C : AndCountCircuit 8) (s : Bool) (i : Fin C.size) : Finset V :=
  if s then C.rightVars i else C.leftVars i

def refs (C : AndCountCircuit 8) (s : Bool) (i : Fin C.size) : Finset (Fin C.size) :=
  if s then C.rightGates i else C.leftGates i

def bare (C : AndCountCircuit 8) (i : Nat) (s : Bool) (v : V) : Bool :=
  if h : i < C.size then decide (v ∈ vars C s ⟨i, h⟩) else false

def wire (C : AndCountCircuit 8) (i j : Nat) (s : Bool) : Bool :=
  decide (j < i) && (if hi : i < C.size then
    if hj : j < C.size then decide ((⟨j, hj⟩ : Fin C.size) ∈ refs C s ⟨i, hi⟩) else false else false)

def tap (C : AndCountCircuit 8) (i : Nat) : Bool :=
  if h : i < C.size then decide ((⟨i, h⟩ : Fin C.size) ∈ C.outGates) else false

def side (C : AndCountCircuit 8) (U : Finset V) (i : Nat) (s : Bool)
    (previous : Fin 4 → Bool) : Bool :=
  decide ((∃ v ∈ U, bare C i s v = true) ∨
    ∃ j : Fin 4, wire C i j s = true ∧ previous j = true)

def sim (C : AndCountCircuit 8) (U : Finset V) : Nat → Nat → Bool
  | 0, _ => false
  | d + 1, i => side C U i false (fun j => sim C U d j) &&
                side C U i true (fun j => sim C U d j)

theorem side_eq (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (i : Fin C.size) (s : Bool) (p : Fin 4 → Bool) (q : Fin C.size → Bool)
    (eq : ∀ j : Fin C.size, p ⟨j.val, Nat.lt_of_lt_of_le j.isLt small⟩ = q j) :
    side C U i s p = sideTrue U (vars C s i) (refs C s i) i q := by
  unfold side sideTrue
  apply decide_eq_decide.mpr
  constructor
  · rintro (⟨v, hv, hb⟩ | ⟨j, hw, hp⟩)
    · exact Or.inl ⟨v, by simpa [bare, i.isLt] using hb, hv⟩
    · by_cases hj : j.val < C.size
      · simp [wire, i.isLt, hj] at hw
        let k : Fin C.size := ⟨j.val, hj⟩
        exact Or.inr ⟨k, hw.2, hw.1, (eq k).symm.trans hp⟩
      · simp [wire, hj] at hw
  · rintro (⟨v, hv, hu⟩ | ⟨k, hk, hi, hq⟩)
    · exact Or.inl ⟨v, hu, by simpa [bare, i.isLt] using hv⟩
    · let j : Fin 4 := ⟨k.val, Nat.lt_of_lt_of_le k.isLt small⟩
      exact Or.inr ⟨j, by simpa [wire, j, i.isLt, k.isLt] using And.intro hi hk, (eq k).trans hq⟩

theorem sim_eq (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (d : Nat)
    (i : Fin C.size) : sim C U d i = C.gateValFuel U d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [sim, gateValFuel]
    rw [side_eq C small U i false _ _ ih, side_eq C small U i true _ _ ih]
    rfl

theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v1 v2 : Fin k → Bool) (h : ∀ j, j < i → v1 j = v2 j) :
    sideTrue U B F i v1 = sideTrue U B F i v2 := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [← h j hji]⟩
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [h j hji]⟩

theorem gateValFuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      ∀ (d1 d2 : ℕ), i.val < d1 → i.val < d2 →
        C.gateValFuel U d1 i = C.gateValFuel U d2 i := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi d1 d2 hd1 hd2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d1 ≠ 0) with ⟨k1, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0) with ⟨k2, rfl⟩
    simp only [gateValFuel]
    have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U k1 j = C.gateValFuel U k2 j := by
      intro j hji
      exact ih j (by omega) k1 k2 (by omega) (by omega)
    rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

theorem gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
       sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have heq : C.gateVal U i = C.gateValFuel U (i.val + 1) i :=
    gateValFuel_indep C U C.size i i.isLt C.size (i.val + 1) i.isLt (Nat.lt_succ_self _)
  rw [heq]
  simp only [gateValFuel]
  have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U i.val j = C.gateVal U j := by
    intro j hji
    exact gateValFuel_indep C U C.size j j.isLt i.val C.size hji j.isLt
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
      sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

def eval3 (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  decide (∃ i : Fin 4, tap C i = true ∧ sim C U 4 i = true)

theorem eval3_eq (C : AndCountCircuit 8) (small : C.size ≤ 4) (emptyOut : C.outVars = ∅)
    (U : Finset V) : eval3 C U = C.eval U := by
  unfold eval3 eval
  apply decide_eq_decide.mpr
  have stable (i : Fin C.size) : sim C U 4 i = C.gateVal U i := by
    rw [sim_eq C small U]
    exact gateValFuel_indep C U C.size i i.isLt 4 C.size (Nat.lt_of_lt_of_le i.isLt small) i.isLt
  constructor
  · rintro ⟨i, hi, hg⟩
    by_cases lt : i.val < C.size
    · let j : Fin C.size := ⟨i.val, lt⟩
      exact Or.inr ⟨j, by simpa [tap, lt, j] using hi, (stable j).symm.trans hg⟩
    · simp [tap, lt] at hi
  · rintro (⟨v, hv, _⟩ | ⟨j, hj, ht⟩)
    · simp [emptyOut] at hv
    · let i : Fin 4 := ⟨j.val, Nat.lt_of_lt_of_le j.isLt small⟩
      exact ⟨i, by simpa [tap, i, j.isLt] using hj, (stable j).trans ht⟩

theorem sim_absent (C : AndCountCircuit 8) (U : Finset V) (d i : Nat) (h : ¬ i < C.size) :
    sim C U d i = false := by
  cases d with
  | zero => rfl
  | succ d => simp [sim, side, bare, wire, h]

def raw (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (s : Bool) :=
  side C U i s (fun j => sim C U 4 j)

theorem unfold3 (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (i : Fin 4) :
    sim C U 4 i = (raw C U i false && raw C U i true) := by
  change sim C U 4 i = sim C U 5 i
  by_cases lt : i.val < C.size
  · let j : Fin C.size := ⟨i.val, lt⟩
    change sim C U 4 j = sim C U 5 j
    rw [sim_eq C small U, sim_eq C small U]
    exact gateValFuel_indep C U C.size j lt 4 5 i.isLt (by omega)
  · rw [sim_absent C U _ _ lt, sim_absent C U _ _ lt]

def pick (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) := raw C U i false

theorem chosen_off (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (i : Fin 4)
    (off : sim C U 4 i = false) : raw C U i (pick C U i) = false := by
  rw [unfold3 C small] at off
  unfold pick
  cases h : raw C U i false <;> simp_all

def reach3 (C : AndCountCircuit 8) (_ : Finset V) : Bool := tap C 3
def reach2 (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  tap C 2 || (reach3 C U && wire C 3 2 (pick C U 3))
def reach1 (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  tap C 1 || (reach2 C U && wire C 2 1 (pick C U 2)) || (reach3 C U && wire C 3 1 (pick C U 3))
def reach0 (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  tap C 0 || (reach1 C U && wire C 1 0 (pick C U 1)) || (reach2 C U && wire C 2 0 (pick C U 2)) || (reach3 C U && wire C 3 0 (pick C U 3))
def reach (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) : Bool :=
  if i = 0 then reach0 C U else if i = 1 then reach1 C U else if i = 2 then reach2 C U else reach3 C U

theorem tap_reach (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4)
    (ht : tap C i = true) : reach C U i = true := by
  fin_cases i <;> simp [reach, reach0, reach1, reach2, reach3, ht]

theorem wire_lt (C : AndCountCircuit 8) (i j : Fin 4) (s : Bool)
    (hw : wire C i j s = true) : j < i := by
  unfold wire at hw
  rw [Bool.and_eq_true] at hw
  exact of_decide_eq_true hw.1

theorem follow (C : AndCountCircuit 8) (U : Finset V) (i j : Fin 4)
    (hr : reach C U i = true) (hw : wire C i j (pick C U i) = true) :
    reach C U j = true := by
  have lt := wire_lt C i j _ hw
  fin_cases i <;> fin_cases j
  all_goals simp_all [reach, reach0, reach1, reach2, reach3]

theorem fromParent (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (hi : reach C U i = true) :
    tap C i = true ∨ ∃ j : Fin 4, i < j ∧ reach C U j = true ∧ wire C j i (pick C U j) = true := by
  fin_cases i
  · change reach0 C U = true at hi
    simp only [reach0, Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with (((t | p1) | p2) | p3)
    · exact Or.inl t
    · exact Or.inr ⟨1, by decide, p1.1, p1.2⟩
    · exact Or.inr ⟨2, by decide, p2.1, p2.2⟩
    · exact Or.inr ⟨3, by decide, p3.1, p3.2⟩
  · change reach1 C U = true at hi
    simp only [reach1, Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with ((t | p2) | p3)
    · exact Or.inl t
    · exact Or.inr ⟨2, by decide, p2.1, p2.2⟩
    · exact Or.inr ⟨3, by decide, p3.1, p3.2⟩
  · change reach2 C U = true at hi
    simp only [reach2, Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with (t | p3)
    · exact Or.inl t
    · exact Or.inr ⟨3, by decide, p3.1, p3.2⟩
  · exact Or.inl hi

theorem reach_off (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) (hi : reach C U i = true) : sim C U 4 i = false := by
  induction k : 4 - i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases fromParent C U i hi with ht' | ⟨j, _, rj, w⟩
    · have yes : eval3 C U = true := decide_eq_true ⟨i, ht', ht⟩
      simp [off] at yes
    · have oj := ih (4 - j.val) (by omega) j rj rfl
      have os := chosen_off C small U j oj
      have pos : raw C U j (pick C U j) = true := decide_eq_true (Or.inr ⟨i, w, ht⟩)
      simp [os] at pos

def selected (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (s : Bool) : Bool :=
  reach C U i && (pick C U i == s)

theorem noSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) (s : Bool) (v : V) (mem : v ∈ U)
    (sel : selected C U i s = true) : bare C i s v = false := by
  unfold selected at sel
  rw [Bool.and_eq_true] at sel
  obtain ⟨hr, hs⟩ := sel
  have hs' : pick C U i = s := by simpa using hs
  subst s
  have no := chosen_off C small U i (reach_off C small U off i hr)
  apply Bool.eq_false_iff.mpr
  intro hv
  have yes : raw C U i (pick C U i) = true := decide_eq_true (Or.inl ⟨v, mem, hv⟩)
  simp [no] at yes

theorem someSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (v : V) (on : eval3 C (insert v U) = true) :
    ∃ i : Fin 4, ∃ s : Bool, selected C U i s = true ∧ bare C i s v = true := by
  by_contra! none
  have preserve (i : Fin 4) (hr : reach C U i = true) : sim C (insert v U) 4 i = false := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin 4 → Fin 4 → Prop)).induction) with
    | h i ih =>
      have hs : selected C U i (pick C U i) = true := by simp [selected, hr]
      have sideOff : raw C (insert v U) i (pick C U i) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        rcases of_decide_eq_true yes with ⟨u, hu, b⟩ | ⟨j, w, t⟩
        · rcases Finset.mem_insert.mp hu with rfl | old
          · simpa [none i _ hs] using b
          · simp [noSelectedVar C small U off i _ u old hs] at b
        · simp [ih j (wire_lt C i j _ w) (follow C U i j hr w)] at t
      rw [unfold3 C small]
      cases h : pick C U i <;> simp_all
  obtain ⟨i, t, g⟩ := of_decide_eq_true on
  simp [preserve i (tap_reach C U i t)] at g

def swap (C : AndCountCircuit 8) (f : Nat → Bool) : AndCountCircuit 8 where
  size := C.size
  leftVars i := vars C (f i.val) i
  rightVars i := vars C (!(f i.val)) i
  leftGates i := refs C (f i.val) i
  rightGates i := refs C (!(f i.val)) i
  outVars := C.outVars
  outGates := C.outGates

def flipSide (f : Nat → Bool) (i : Nat) (s : Bool) := if f i then !s else s

theorem swap_bare (C : AndCountCircuit 8) (f : Nat → Bool) (i : Nat) (s : Bool) (v : V) :
    bare (swap C f) i s v = bare C i (flipSide f i s) v := by
  cases hf : f i <;> cases s <;> simp [bare, vars, swap, flipSide, hf]

theorem swap_refs (C : AndCountCircuit 8) (f : Nat → Bool) (i : Fin C.size) (s : Bool) :
    refs (swap C f) s i = refs C (flipSide f i.val s) i := by
  cases s <;> simp [refs, swap, flipSide] <;> cases h : f i.val <;> simp

theorem swap_wire (C : AndCountCircuit 8) (f : Nat → Bool) (i j : Nat) (s : Bool) :
    wire (swap C f) i j s = wire C i j (flipSide f i s) := by
  by_cases hi : i < C.size
  · have hi' : i < (swap C f).size := hi
    by_cases hj : j < C.size
    · have hj' : j < (swap C f).size := hj
      simp only [wire, dif_pos hi', dif_pos hj', dif_pos hi, dif_pos hj]
      exact congrArg (fun S : Finset (Fin C.size) => decide (j < i) && decide ((⟨j, hj⟩ : Fin C.size) ∈ S)) (swap_refs C f ⟨i, hi⟩ s)
    · have hj' : ¬ j < (swap C f).size := hj
      simp only [wire, dif_pos hi', dif_neg hj', dif_pos hi, dif_neg hj]
  · have hi' : ¬ i < (swap C f).size := hi
    simp only [wire, dif_neg hi', dif_neg hi]

theorem swap_side (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) (i : Nat)
    (s : Bool) (p : Fin 4 → Bool) :
    side (swap C f) U i s p = side C U i (flipSide f i s) p := by
  simp only [side, swap_bare, swap_wire]

theorem swap_sim (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) (d i : Nat) :
    sim (swap C f) U d i = sim C U d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [sim, ih, swap_side]
    cases h : f i <;> simp [flipSide, h, Bool.and_comm]

theorem swap_eval3 (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) :
    eval3 (swap C f) U = eval3 C U := by
  simp only [eval3, swap_sim]
  rfl

theorem swap_raw (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) (i : Fin 4) (s : Bool) :
    raw (swap C f) U i s = raw C U i (flipSide f i s) := by
  simp only [raw, swap_sim, swap_side]

def orientBy (C : AndCountCircuit 8) (U : Finset V) (i : Nat) :=
  if h : i < 4 then pick C U ⟨i, h⟩ else false

theorem firstLeft (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) :
    selected (swap C (orientBy C U)) U i true = false := by
  let D := swap C (orientBy C U)
  change selected D U i true = false
  by_cases hr : reach D U i = true
  · have hh : sim D U 4 i = false :=
      reach_off D small U (by simpa [D, swap_eval3] using off) i hr
    have hs : sim C U 4 i = false := by simpa [D, swap_sim] using hh
    have sideOff := chosen_off C small U i hs
    have hp : pick D U i = false := by
      change raw (swap C (orientBy C U)) U i false = false
      rw [swap_raw]
      have eq : flipSide (orientBy C U) i false = pick C U i := by
        unfold flipSide orientBy
        rw [dif_pos i.isLt]
        cases pick C U i <;> rfl
      rw [eq]
      exact sideOff
    simp [selected, hp]
  · simp [selected, Bool.eq_false_iff.mpr hr]

def Free (C : AndCountCircuit 8) (v : V) : Finset (Fin C.size) :=
  Finset.univ.filter (fun i => v ∉ C.leftVars i ∧ v ∉ C.rightVars i)

def sideL (C : AndCountCircuit 8) (I : Finset V) (i : Fin C.size) : Bool :=
  sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)

def sideR (C : AndCountCircuit 8) (I : Finset V) (i : Fin C.size) : Bool :=
  sideTrue I (C.rightVars i) (C.rightGates i) i (C.gateVal I)

theorem unionSide (C : AndCountCircuit 8) (U I J B : Finset V)
    (F : Finset (Fin C.size)) (i : Fin C.size) (hU : U ⊆ I ∪ J)
    (ih : ∀ j < i, C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true) :
    sideTrue U B F i (C.gateVal U) = true →
    sideTrue I B F i (C.gateVal I) = true ∨ sideTrue J B F i (C.gateVal J) = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, hv, hu⟩ | ⟨j, hj, hji, ht⟩)
  · rcases Finset.mem_union.mp (hU hu) with h | h
    · exact Or.inl (Or.inl ⟨v, hv, h⟩)
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
  · rcases ih j hji ht with h | h
    · exact Or.inl (Or.inr ⟨j, hj, hji, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hji, h⟩)

theorem mergeInput (C : AndCountCircuit 8) (I J U : Finset V) (v : V)
    (hi : v ∈ I) (hj : v ∈ J) (hU : U ⊆ I ∪ J)
    (hs : ∀ i ∈ Free C v, sideL C I i = sideL C J i) :
    C.eval U = true → C.eval I = true ∨ C.eval J = true := by
  have gate (i : Fin C.size) : C.gateVal U i = true →
      C.gateVal I i = true ∨ C.gateVal J i = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro ht
      rw [gateVal_unfold, Bool.and_eq_true] at ht
      rw [gateVal_unfold C I, gateVal_unfold C J]
      change (sideL C I i && sideR C I i) = true ∨ (sideL C J i && sideR C J i) = true
      have hl : sideL C I i = true ∨ sideL C J i = true := unionSide C U I J _ _ i hU ih ht.1
      have hr : sideR C I i = true ∨ sideR C J i = true := unionSide C U I J _ _ i hU ih ht.2
      simp only [Bool.and_eq_true]
      by_cases h₁ : v ∈ C.leftVars i
      · have a : sideL C I i = true := decide_eq_true (Or.inl ⟨v, h₁, hi⟩)
        have b : sideL C J i = true := decide_eq_true (Or.inl ⟨v, h₁, hj⟩)
        tauto
      by_cases h₂ : v ∈ C.rightVars i
      · have a : sideR C I i = true := decide_eq_true (Or.inl ⟨v, h₂, hi⟩)
        have b : sideR C J i = true := decide_eq_true (Or.inl ⟨v, h₂, hj⟩)
        tauto
      have hh := hs i (by simp [Free, h₁, h₂])
      rw [hh] at hl ⊢
      tauto
  simp only [eval, decide_eq_true_eq]
  rintro (⟨w, hw, h⟩ | ⟨i, hi', h⟩)
  · rcases Finset.mem_union.mp (hU h) with h | h
    · exact Or.inl (Or.inl ⟨_, hw, h⟩)
    · exact Or.inr (Or.inl ⟨_, hw, h⟩)
  · rcases gate i h with h | h
    · exact Or.inl (Or.inr ⟨i, hi', h⟩)
    · exact Or.inr (Or.inr ⟨i, hi', h⟩)

def containing {m : Nat} (R : Fin m → Finset V) (v : V) : Finset (Fin m) :=
  Finset.univ.filter (fun j => v ∈ R j)

theorem countOccurrences {m : Nat} (R : Fin m → Finset V) (C : AndCountCircuit 8)
    (small : C.size ≤ 4) (empty : C.outVars = ∅)
    (hd : ∀ a b : Fin m, a ≠ b → ∃ w ∈ R a, w ∉ R b)
    (sep : ∀ j, eval3 C (R j) = false ∧ ∀ v : V, v ∉ R j → eval3 C (insert v (R j)) = true)
    (v : V) (G : Finset (Fin 4)) (reads : ∀ i ∈ G, ∃ s : Bool, bare C i s v = true) :
    (containing R v).card ≤ 2 ^ (Finset.univ \ G).card := by
  let rest : Finset (Fin 4) := Finset.univ \ G
  let code (a : ↥(containing R v)) (i : ↥rest) :=
    if hi : i.val.val < C.size then sideL C (R a.val) ⟨i.val.val, hi⟩ else false
  have inj : Function.Injective code := by
    intro a b eq
    by_contra ne
    have neq : a.val ≠ b.val := fun hab => ne (Subtype.ext hab)
    obtain ⟨w, ha, hb⟩ := hd a.val b.val neq
    have av : v ∈ R a.val := (Finset.mem_filter.mp a.property).2
    have bv : v ∈ R b.val := (Finset.mem_filter.mp b.property).2
    have left := sep a.val
    have right := sep b.val
    simp only [eval3_eq C small empty] at left right
    have yes := mergeInput C (R a.val) (R b.val) (insert w (R b.val)) v av bv
      (Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right)
    have equalFree : ∀ i ∈ Free C v, sideL C (R a.val) i = sideL C (R b.val) i := by
      intro i hi
      let j : Fin 4 := ⟨i.val, Nat.lt_of_lt_of_le i.isLt small⟩
      have no : j ∉ G := by
        intro hg
        obtain ⟨s, hv⟩ := reads j hg
        have free := (Finset.mem_filter.mp hi).2
        cases s <;> simp [bare, j, i.isLt, vars, free.1, free.2] at hv
      have mem : j ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, no⟩
      have heq := congrFun eq (⟨j, mem⟩ : ↥rest)
      simpa [code, j, i.isLt] using heq
    have contradiction := yes equalFree (right.2 w hb)
    simp [left.1, right.1] at contradiction
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at le
  exact le

theorem differingChoice (C : AndCountCircuit 8) (small : C.size ≤ 4) (I J : Finset V) (v : V)
    (mem : v ∈ I) (offI : eval3 C I = false) (offJ : eval3 C J = false)
    (on : eval3 C (insert v J) = true) :
    ∃ i : Fin 4, ∃ s : Bool, selected C I i s = true ∧ selected C J i (!s) = true := by
  by_contra! none
  have agree i (ri : reach C I i = true) (rj : reach C J i = true) :
      pick C I i = pick C J i := by
    cases pi : pick C I i <;> cases pj : pick C J i <;> try rfl
    · have bad := none i false (by simp [selected, pi, ri])
      simp [selected, pj, rj] at bad
    · have bad := none i true (by simp [selected, pi, ri])
      simp [selected, pj, rj] at bad
  have transfer (i : Fin 4) (rj : reach C J i = true) : reach C I i = true := by
    induction k : 4 - i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      rcases fromParent C J i rj with ht | ⟨j, _, r, w⟩
      · exact tap_reach C I i ht
      · have ri := ih (4 - j.val) (by omega) j r rfl
        rw [← agree j ri r] at w
        exact follow C I j i ri w
  obtain ⟨i, s, hs, b⟩ := someSelectedVar C small J offJ v on
  simp only [selected, Bool.and_eq_true, beq_iff_eq] at hs
  have ri := transfer i hs.1
  have si : selected C I i s = true := by simp [selected, ri, agree i ri hs.1, hs.2]
  have no := noSelectedVar C small I offI i s v mem si
  simp [no] at b

def digit (C : AndCountCircuit 8) (g : Fin 4) (n : Nat) : Bool :=
  bare C g (decide (n % 2 = 1)) (Fin.ofNat 8 (n / 2))

def bitPrefix (C : AndCountCircuit 8) (g : Fin 4) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * bitPrefix C g n + (digit C g n).toNat

noncomputable def order (C : AndCountCircuit 8) : Equiv.Perm (Fin 4) :=
  Tuple.sort (fun g => bitPrefix C g 16)

theorem orderedPrefix (C : AndCountCircuit 8) (g h : Fin 4) (le : g ≤ h) (n : Nat) (hn : n ≤ 16) :
    bitPrefix C (order C g) n ≤ bitPrefix C (order C h) n := by
  have dec (k : Nat) (step : bitPrefix C (order C g) (k + 1) ≤ bitPrefix C (order C h) (k + 1)) :
      bitPrefix C (order C g) k ≤ bitPrefix C (order C h) k := by
    simp only [bitPrefix] at step
    cases ha : digit C (order C g) k <;> cases hb : digit C (order C h) k <;> simp [ha, hb] at step <;> omega
  have top : bitPrefix C (order C g) 16 ≤ bitPrefix C (order C h) 16 :=
    Tuple.monotone_sort (fun i => bitPrefix C i 16) le
  have descend (m : Nat) (bound : n ≤ m) (hm : bitPrefix C (order C g) m ≤ bitPrefix C (order C h) m) :
      bitPrefix C (order C g) n ≤ bitPrefix C (order C h) n := by
    induction m with
    | zero =>
      have eq : n = 0 := by omega
      subst n
      exact hm
    | succ m ih =>
      by_cases eq : n = m + 1
      · simpa [eq] using hm
      · exact ih (by omega) (dec m hm)
  exact descend 16 hn top

noncomputable def rankedBare (C : AndCountCircuit 8) (g : Fin 4) (s : Bool) (v : V) := bare C (order C g) s v
noncomputable def rankedSelect (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) (s : Bool) := selected C U (order C g) s
noncomputable def rankedReach (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) := reach C U (order C g)
noncomputable def rankedTap (C : AndCountCircuit 8) (g : Fin 4) := tap C (order C g)
noncomputable def rankedWire (C : AndCountCircuit 8) (g j : Fin 4) (s : Bool) := wire C (order C g) (order C j) s
noncomputable def ltVal (C : AndCountCircuit 8) (a b : Fin 4) := decide ((order C a).val < (order C b).val)
noncomputable def lessPrefix (C : AndCountCircuit 8) (g h : Fin 4) (n : Nat) :=
  decide (bitPrefix C (order C g) n < bitPrefix C (order C h) n)

theorem mapRemaining (p : Equiv.Perm (Fin 4)) (G : Finset (Fin 4)) :
    (Finset.univ \ G.map p.toEmbedding).card = (Finset.univ \ G).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem hasRanked (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (v : V)
    (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ∃ g : Fin 4, ∃ s : Bool, rankedSelect C U g s = true ∧ rankedBare C g s v = true := by
  obtain ⟨i, s, hs, hb⟩ := someSelectedVar C small U off v on
  exact ⟨(order C).symm i, s, by simpa [rankedSelect] using hs, by simpa [rankedBare] using hb⟩

theorem hasOpposite (C : AndCountCircuit 8) (small : C.size ≤ 4) (I J : Finset V) (v : V)
    (mem : v ∈ I) (oi : eval3 C I = false) (oj : eval3 C J = false) (on : eval3 C (insert v J) = true) :
    ∃ g : Fin 4, ∃ s : Bool, rankedSelect C I g s = true ∧ rankedSelect C J g (!s) = true := by
  obtain ⟨i, s, hi, hj⟩ := differingChoice C small I J v mem oi oj on
  exact ⟨(order C).symm i, s, by simpa [rankedSelect] using hi, by simpa [rankedSelect] using hj⟩

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

def Trie.get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def Trie.root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def Trie.left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def Trie.right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def Trie.set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def Trie.All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ Trie.All P l ∧ Trie.All P r

theorem Trie.All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, Trie.All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact Trie.All.get hr h
      · rw [h1] at h; exact Trie.All.get hl h
    · rw [h0] at h; exact hv c h

theorem Trie.All.root {P : Nat → Prop} {t : Trie} (h : Trie.All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem Trie.All.left {P : Nat → Prop} {t : Trie} (h : Trie.All P t) : Trie.All P t.left := by
  cases t with | nil => trivial | node _ _ _ => exact h.2.1

theorem Trie.All.right {P : Nat → Prop} {t : Trie} (h : Trie.All P t) : Trie.All P t.right := by
  cases t with | nil => trivial | node _ _ _ => exact h.2.2

theorem Trie.All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      Trie.All P t → (∀ c, o = some c → P c) → Trie.All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change Trie.All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases Nat.beq k 0
    · cases Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, Trie.All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, Trie.All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]; exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]; exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 32 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 16

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 32 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 32 (Nat.sub q 1) (some (mask lits)))

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

def MaskSat (a : Nat → Bool) (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true
def BitsFalse (a : Nat → Bool) (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false
def EntriesSat (a : Nat → Bool) (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail
def HintInv (a : Nat → Bool) (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U (a : Nat → Bool) {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (a : Nat → Bool) (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (a : Nat → Bool) (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h; exact absurd h (by simp [stop])

theorem tokenStep_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h; exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h; exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h; exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    · rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    · rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 32 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h
          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 32 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runWord_good (a : Nat → Bool) {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good a W M hk fuel _) _
    · exact hk

theorem runW_good (a : Nat → Bool) {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good a he W ws) fuelW w

theorem clauseSat_of_maskSat (a : Nat → Bool) {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h; exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat (a : Nat → Bool) {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h; exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (a : Nat → Bool) (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all (a : Nat → Bool) : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all a cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 32 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all (a : Nat → Bool) : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all a es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => loadB_all a es
      (Trie.All.set 32 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self)))
      (fun e he => hB e (List.mem_cons_of_mem _ he))

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

end

def block0 : List (List Nat) := [[151,131], [157,131], [163,133], [169,133], [171,130], [173,132], [177,130], [179,132], [245], [249], [253], [257], [189,242,244], [181,188], [243,135,190], [243,137,192]]
def block1 : List (List Nat) := [[243,139,194], [191,246,248], [247,190], [183,190], [247,147,188], [247,149,192], [247,151,194], [413,242], [415,244], [417,250], [419,252], [421,170], [423,256], [191,182,412,414,416,418,420,422], [193,250,252], [251,192]]
def block2 : List (List Nat) := [[185,192], [251,161,190], [251,163,194], [195,254,256], [255,194], [187,194], [425,242], [425,138], [427,244], [429,246], [429,150], [431,248], [433,250], [435,252], [195,186,424,426,428,430,432,434], [259,261]]
def block3 : List (List Nat) := [[261,141,196], [197,262,264], [263,196], [265,196], [263,265], [183,196], [267,198], [269,198], [267,269], [437,136], [439,142], [441,262], [441,148], [443,154], [445,270], [445,172]]
def block4 : List (List Nat) := [[447,178], [199,184,436,438,440,442,444,446], [271,200], [271,273], [449,138], [451,144], [453,150], [455,156], [457,162], [459,268], [201,186,448,450,452,454,456,458], [203,274,276], [275,277], [205,278,280], [281,204], [279,281]]
def block5 : List (List Nat) := [[461,134], [463,276], [465,282], [467,166], [469,286], [471,176], [205,182,460,462,464,466,468,470], [283,206], [283,285], [283,159,202], [285,165,202], [285,167,204], [473,274], [473,136], [475,276], [475,142]]
def block6 : List (List Nat) := [[477,278], [477,148], [479,280], [479,154], [481,286], [481,172], [483,178], [207,184,472,474,476,478,480,482], [287,208], [289,208], [287,289], [289,175,202], [289,177,204], [485,138], [487,144], [489,278]]
def block7 : List (List Nat) := [[489,150], [491,156], [493,162], [495,284], [495,168], [209,186,484,486,488,490,492,494], [291,210], [293,210], [291,293], [497,146], [499,152], [501,298], [501,158], [503,300], [503,164], [505,302]]
def block8 : List (List Nat) := [[507,174], [211,180,496,498,500,502,504,506], [213,294,296], [295,212], [297,212], [295,297], [509,134], [511,140], [513,298], [513,160], [515,300], [515,166], [517,302], [519,176], [213,182,508,510,512,514,516,518], [299,301]]
def block9 : List (List Nat) := [[303,305], [305,177,212], [215,306,308], [307,309], [309,141,216], [309,143,218], [309,145,220], [217,310,312], [311,313], [183,216], [313,153,214], [313,155,218], [313,157,220], [219,314,316], [315,218], [317,218]]
def block10 : List (List Nat) := [[315,317], [315,161,216], [315,163,220], [317,167,216], [521,136], [523,308], [523,142], [525,310], [525,148], [527,312], [527,154], [529,318], [529,172], [531,320], [531,178], [219,184,520,522,524,526,528,530]]
def block11 : List (List Nat) := [[221,318,320], [319,220], [321,220], [319,321], [321,179,218], [533,306], [533,138], [535,308], [535,144], [537,310], [537,150], [539,312], [539,156], [541,314], [541,162], [543,316]]
def block12 : List (List Nat) := [[543,168], [221,186,532,534,536,538,540,542], [323,325], [323,137,224], [323,139,226], [325,143,224], [325,145,226], [327,222], [327,329], [327,149,224], [327,151,226], [329,155,224], [329,157,226], [545,134], [547,140], [549,160]]
def block13 : List (List Nat) := [[551,332], [553,334], [555,336], [223,182,544,546,548,550,552,554], [225,330,332], [331,224], [333,224], [185,224], [331,163,226], [333,169,226], [557,136], [559,324], [559,142], [561,326], [561,148], [563,154]]
def block14 : List (List Nat) := [[565,334], [567,336], [225,184,556,558,560,562,564,566], [227,334,336], [337,226], [187,226], [337,179,224], [569,322], [571,144], [573,150], [575,328], [577,330], [579,332], [227,186,568,570,572,574,576,578], [339,341], [343,228]]
def block15 : List (List Nat) := [[345,228], [343,345], [581,134], [583,140], [585,160], [587,348], [589,350], [591,176], [229,182,580,582,584,586,588,590], [347,349], [353,230], [351,353], [593,138], [595,144], [597,342], [599,156]]
def block16 : List (List Nat) := [[601,162], [603,348], [231,186,592,594,596,598,600,602], [355,357], [355,137,234], [355,139,236], [357,143,234], [357,145,236], [361,232], [359,361], [359,149,234], [359,151,236], [361,155,234], [361,157,236], [605,354], [607,140]]
def block17 : List (List Nat) := [[609,362], [611,364], [613,366], [615,368], [233,182,604,606,608,610,612,614], [235,362,364], [363,234], [365,234], [363,365], [185,234], [363,163,236], [365,169,236], [237,366,368], [369,236], [367,369], [187,236]]
def block18 : List (List Nat) := [[367,173,234], [369,179,234], [371,373], [371,137,238], [373,143,238], [375,377], [377,155,238], [239,378,380], [379,238], [381,238], [617,370], [617,136], [619,372], [619,142], [621,374], [621,148]]
def block19 : List (List Nat) := [[623,376], [623,154], [625,382], [625,172], [627,178], [239,184,616,618,620,622,624,626], [241,382,384], [383,240], [385,240], [383,385], [383,173,238], [385,179,238], [629,370], [629,138], [631,144], [633,374]]
def block20 : List (List Nat) := [[633,150], [635,376], [635,156], [637,378], [637,162], [639,380], [639,168], [241,186,628,630,632,634,636,638], [243,3], [251,67], [255,99], [243,5], [247,37], [251,69], [255,101], [243,9]]
def block21 : List (List Nat) := [[247,41], [251,73], [259,7], [261,23], [263,39], [265,55], [267,71], [269,87], [271,103], [259,11], [261,27], [263,43], [265,59], [267,75], [269,91], [271,107]]
def block22 : List (List Nat) := [[275,9], [277,25], [279,41], [281,57], [283,73], [285,89], [287,105], [289,121], [275,11], [277,27], [279,43], [281,59], [289,123], [291,7], [293,23], [295,39]]
def block23 : List (List Nat) := [[297,55], [299,71], [301,87], [291,13], [293,29], [295,45], [297,61], [299,77], [301,93], [303,109], [305,125], [313,51], [315,67], [317,83], [319,99], [321,115]]
def block24 : List (List Nat) := [[307,9], [309,25], [311,41], [313,57], [315,73], [317,89], [319,105], [321,121], [307,13], [309,29], [313,61], [315,77], [317,93], [319,109], [321,125], [325,19]]
def block25 : List (List Nat) := [[327,35], [329,51], [331,67], [333,83], [335,99], [337,115], [327,37], [329,53], [331,69], [333,85], [335,101], [337,117], [323,15], [325,31], [327,47], [329,63]]
def block26 : List (List Nat) := [[333,95], [335,111], [337,127], [339,11], [341,27], [343,43], [345,59], [347,75], [349,91], [351,107], [353,123], [339,15], [341,31], [343,47], [345,63], [347,79]]
def block27 : List (List Nat) := [[349,95], [351,111], [353,127], [357,19], [359,35], [361,51], [363,67], [365,83], [367,99], [369,115], [359,37], [361,53], [363,69], [365,85], [367,101], [369,117]]
def block28 : List (List Nat) := [[355,17], [357,33], [359,49], [361,65], [363,81], [365,97], [367,113], [379,69], [381,85], [383,101], [385,117], [371,7], [373,23], [375,39], [377,55], [379,71]]
def block29 : List (List Nat) := [[381,87], [383,103], [385,119], [371,17], [373,33], [375,49], [377,65], [385,129], [641,6], [643,244], [645,246], [645,38], [647,248], [649,250], [649,70], [651,252]]
def block30 : List (List Nat) := [[653,254], [653,102], [655,256], [640,642,644,646,648,650,652,654], [657,242], [657,10], [659,244], [661,42], [663,248], [665,250], [665,74], [667,252], [669,254], [671,256], [656,658,660,662,664,666,668,670], [673,242]]
def block31 : List (List Nat) := [[673,12], [675,244], [677,246], [677,44], [679,248], [681,250], [683,252], [685,108], [687,256], [672,674,676,678,680,682,684,686], [689,242], [689,14], [691,244], [693,246], [693,46], [695,248]]
def block32 : List (List Nat) := [[697,250], [699,252], [701,254], [701,110], [703,256], [688,690,692,694,696,698,700,702], [705,242], [705,16], [707,244], [709,246], [709,48], [711,248], [713,250], [715,252], [717,254], [717,112]]
def block33 : List (List Nat) := [[719,256], [704,706,708,710,712,714,716,718], [721,2], [723,18], [725,34], [727,50], [729,66], [731,82], [733,270], [733,98], [735,272], [735,114], [720,722,724,726,728,730,732,734], [737,4], [739,20], [741,36]]
def block34 : List (List Nat) := [[743,52], [745,266], [745,68], [747,268], [747,84], [749,270], [749,100], [751,272], [751,116], [736,738,740,742,744,746,748,750], [753,258], [753,8], [755,260], [755,24], [757,262], [757,40]]
def block35 : List (List Nat) := [[759,264], [759,56], [761,266], [761,72], [763,268], [763,88], [765,270], [765,104], [767,272], [767,120], [752,754,756,758,760,762,764,766], [769,258], [769,12], [771,260], [771,28], [773,262]]
def block36 : List (List Nat) := [[773,44], [775,264], [775,60], [777,266], [777,76], [779,268], [779,92], [781,270], [781,108], [783,272], [783,124], [768,770,772,774,776,778,780,782], [785,258], [785,14], [787,260], [787,30]]
def block37 : List (List Nat) := [[789,262], [789,46], [791,264], [791,62], [793,266], [793,78], [795,268], [795,94], [797,270], [797,110], [799,272], [799,126], [784,786,788,790,792,794,796,798], [801,2], [803,18], [805,34]]
def block38 : List (List Nat) := [[807,50], [809,282], [809,66], [811,284], [811,82], [813,286], [813,98], [815,288], [815,114], [800,802,804,806,808,810,812,814], [817,4], [819,20], [821,36], [823,52], [825,282], [825,68]]
def block39 : List (List Nat) := [[827,284], [827,84], [829,286], [829,100], [831,288], [831,116], [816,818,820,822,824,826,828,830], [833,6], [835,276], [835,22], [837,278], [837,38], [839,280], [839,54], [841,282], [841,70]]
def block40 : List (List Nat) := [[843,284], [843,86], [845,286], [845,102], [847,288], [847,118], [832,834,836,838,840,842,844,846], [849,274], [849,12], [851,276], [851,28], [853,278], [853,44], [855,280], [855,60], [857,282]]
def block41 : List (List Nat) := [[857,76], [859,284], [859,92], [861,286], [863,124], [848,850,852,854,856,858,860,862], [865,274], [865,14], [867,276], [867,30], [869,278], [869,46], [871,280], [871,62], [873,282], [873,78]]
def block42 : List (List Nat) := [[875,284], [875,94], [877,286], [877,110], [879,288], [879,126], [864,866,868,870,872,874,876,878], [881,2], [883,18], [885,34], [887,50], [889,298], [889,66], [891,82], [893,302], [893,98]]
def block43 : List (List Nat) := [[895,304], [895,114], [880,882,884,886,888,890,892,894], [897,4], [899,20], [901,36], [903,52], [905,298], [905,68], [907,300], [907,84], [909,302], [909,100], [911,304], [911,116], [896,898,900,902,904,906,908,910]]
def block44 : List (List Nat) := [[913,290], [913,8], [915,292], [915,24], [917,294], [917,40], [919,296], [919,56], [921,298], [921,72], [923,300], [923,88], [925,302], [925,104], [927,304], [927,120]]
def block45 : List (List Nat) := [[912,914,916,918,920,922,924,926], [929,290], [929,10], [931,292], [931,26], [933,294], [933,42], [935,296], [935,58], [937,298], [937,74], [939,300], [939,90], [941,302], [941,106], [943,304]]
def block46 : List (List Nat) := [[943,122], [928,930,932,934,936,938,940,942], [945,290], [945,14], [947,292], [947,30], [949,294], [949,46], [951,296], [951,62], [953,298], [953,78], [955,300], [955,94], [957,302], [957,110]]
def block47 : List (List Nat) := [[959,304], [959,126], [944,946,948,950,952,954,956,958], [961,4], [963,20], [965,36], [967,52], [969,314], [969,68], [971,316], [971,84], [973,318], [973,100], [975,320], [975,116], [960,962,964,966,968,970,972,974]]
def block48 : List (List Nat) := [[977,306], [977,6], [979,308], [979,22], [981,310], [983,312], [983,54], [985,314], [985,70], [987,86], [989,318], [989,102], [991,320], [991,118], [976,978,980,982,984,986,988,990], [993,306]]
def block49 : List (List Nat) := [[995,26], [997,42], [999,312], [999,58], [1001,74], [1003,316], [1005,318], [1005,106], [1007,320], [1007,122], [992,994,996,998,1000,1002,1004,1006], [1009,306], [1011,308], [1011,30], [1013,310], [1015,312]]
def block50 : List (List Nat) := [[1015,62], [1017,314], [1017,78], [1019,316], [1019,94], [1021,318], [1021,110], [1023,320], [1023,126], [1008,1010,1012,1014,1016,1018,1020,1022], [1025,322], [1027,324], [1027,22], [1029,326], [1031,54], [1033,330]]
def block51 : List (List Nat) := [[1033,70], [1035,332], [1037,334], [1039,336], [1039,118], [1024,1026,1028,1030,1032,1034,1036,1038], [1041,8], [1043,324], [1043,24], [1045,326], [1045,40], [1047,56], [1049,330], [1049,72], [1051,332], [1053,334]]
def block52 : List (List Nat) := [[1055,336], [1055,120], [1040,1042,1044,1046,1048,1050,1052,1054], [1057,322], [1057,10], [1059,324], [1059,26], [1061,326], [1061,42], [1063,328], [1063,58], [1065,330], [1065,74], [1067,332], [1069,334], [1071,336]]
def block53 : List (List Nat) := [[1056,1058,1060,1062,1064,1066,1068,1070], [1073,330], [1075,322], [1075,16], [1077,32], [1079,326], [1079,48], [1081,328], [1081,64], [1083,330], [1083,80], [1085,332], [1085,96], [1087,334], [1089,336], [1089,128]]
def block54 : List (List Nat) := [[1074,1076,1078,1080,1082,1084,1086,1088], [1091,2], [1093,18], [1095,34], [1097,50], [1099,66], [1101,82], [1103,350], [1103,98], [1105,352], [1105,114], [1090,1092,1094,1096,1098,1100,1102,1104], [1107,4], [1109,20], [1111,36], [1113,52]]
def block55 : List (List Nat) := [[1115,346], [1115,68], [1117,348], [1117,84], [1119,350], [1119,100], [1121,352], [1121,116], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,338], [1123,6], [1125,340], [1125,22], [1127,342], [1127,38], [1129,344]]
def block56 : List (List Nat) := [[1129,54], [1131,346], [1131,70], [1133,348], [1133,86], [1135,350], [1135,102], [1137,352], [1137,118], [1122,1124,1126,1128,1130,1132,1134,1136], [1139,338], [1139,8], [1141,340], [1141,24], [1143,342], [1143,40]]
def block57 : List (List Nat) := [[1145,344], [1145,56], [1147,346], [1147,72], [1149,348], [1149,88], [1151,350], [1151,104], [1153,352], [1153,120], [1138,1140,1142,1144,1146,1148,1150,1152], [1155,12], [1157,340], [1159,342], [1161,60], [1163,346]]
def block58 : List (List Nat) := [[1163,76], [1165,348], [1165,92], [1167,350], [1167,108], [1169,352], [1169,124], [1154,1156,1158,1160,1162,1164,1166,1168], [1171,6], [1173,356], [1173,22], [1175,358], [1177,54], [1179,362], [1181,364], [1181,86]]
def block59 : List (List Nat) := [[1183,366], [1185,368], [1185,118], [1170,1172,1174,1176,1178,1180,1182,1184], [1187,354], [1187,8], [1189,356], [1189,24], [1191,358], [1191,40], [1193,360], [1193,56], [1195,362], [1195,72], [1197,364], [1197,88]]
def block60 : List (List Nat) := [[1199,366], [1199,104], [1201,368], [1201,120], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,354], [1203,10], [1205,26], [1207,358], [1207,42], [1209,360], [1209,58], [1211,362], [1211,74], [1213,364], [1215,366]]
def block61 : List (List Nat) := [[1215,106], [1217,368], [1217,122], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,354], [1219,14], [1221,356], [1221,30], [1223,358], [1225,62], [1227,362], [1229,94], [1231,366], [1233,368], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,2]]
def block62 : List (List Nat) := [[1237,18], [1239,34], [1241,50], [1243,378], [1243,66], [1245,380], [1245,82], [1247,382], [1247,98], [1249,384], [1249,114], [1234,1236,1238,1240,1242,1244,1246,1248], [1251,8], [1253,372], [1253,24], [1255,374]]
def block63 : List (List Nat) := [[1255,40], [1257,376], [1257,56], [1259,378], [1259,72], [1261,380], [1261,88], [1263,382], [1263,104], [1265,120], [1250,1252,1254,1256,1258,1260,1262,1264], [1267,370], [1267,14], [1269,372], [1269,30], [1271,374]]
def block64 : List (List Nat) := [[1271,46], [1273,376], [1273,62], [1275,378], [1277,380], [1277,94], [1279,382], [1279,110], [1281,384], [1281,126], [1266,1268,1270,1272,1274,1276,1278,1280], [1283,260], [1285,244], [1287,264], [1289,248], [1291,250]]
def block65 : List (List Nat) := [[1293,252], [1295,254], [1297,256], [1282,1284,1286,1288,1290,1292,1294,1296], [1299,276], [1301,244], [1303,246], [1303,280], [1305,248], [1307,250], [1309,252], [1311,254], [1313,256], [1298,1300,1302,1304,1306,1308,1310,1312], [1315,242], [1315,308]]
def block66 : List (List Nat) := [[1317,244], [1319,246], [1319,312], [1321,248], [1323,250], [1323,316], [1325,252], [1327,254], [1327,320], [1329,256], [1314,1316,1318,1320,1322,1324,1326,1328], [1331,242], [1331,324], [1333,244], [1335,246], [1335,328]]
def block67 : List (List Nat) := [[1337,248], [1339,250], [1339,332], [1341,252], [1343,254], [1343,336], [1345,256], [1330,1332,1334,1336,1338,1340,1342,1344], [1347,242], [1347,340], [1349,244], [1351,246], [1351,344], [1353,248], [1355,250], [1357,252]]
def block68 : List (List Nat) := [[1359,254], [1361,256], [1346,1348,1350,1352,1354,1356,1358,1360], [1363,242], [1363,356], [1365,244], [1367,246], [1367,360], [1369,248], [1371,250], [1371,364], [1373,252], [1375,254], [1375,368], [1377,256], [1362,1364,1366,1368,1370,1372,1374,1376]]
def block69 : List (List Nat) := [[1379,242], [1379,372], [1381,244], [1383,246], [1383,376], [1385,248], [1387,250], [1387,380], [1389,252], [1391,254], [1393,256], [1378,1380,1382,1384,1386,1388,1390,1392], [1395,258], [1395,276], [1397,260], [1397,274]]
def block70 : List (List Nat) := [[1399,280], [1401,264], [1401,278], [1403,266], [1405,282], [1407,270], [1407,288], [1409,272], [1409,286], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,258], [1411,292], [1413,260], [1413,290], [1415,262], [1415,296]]
def block71 : List (List Nat) := [[1417,264], [1417,294], [1419,266], [1419,300], [1421,268], [1421,298], [1423,270], [1423,304], [1425,272], [1425,302], [1410,1412,1414,1416,1418,1420,1422,1424], [1427,324], [1429,260], [1431,262], [1433,326], [1435,332]]
def block72 : List (List Nat) := [[1437,330], [1439,336], [1441,334], [1426,1428,1430,1432,1434,1436,1438,1440], [1443,258], [1443,340], [1445,260], [1445,338], [1447,262], [1447,344], [1449,264], [1449,342], [1451,266], [1451,348], [1453,268], [1453,346]]
def block73 : List (List Nat) := [[1455,270], [1455,352], [1457,272], [1457,350], [1442,1444,1446,1448,1450,1452,1454,1456], [1459,258], [1461,354], [1463,262], [1465,264], [1467,364], [1469,362], [1471,368], [1473,366], [1458,1460,1462,1464,1466,1468,1470,1472], [1475,274], [1477,276]]
def block74 : List (List Nat) := [[1477,290], [1479,278], [1481,294], [1483,282], [1483,300], [1485,284], [1485,298], [1487,286], [1487,304], [1489,288], [1489,302], [1474,1476,1478,1480,1482,1484,1486,1488], [1491,274], [1493,306], [1495,278], [1495,312]]
def block75 : List (List Nat) := [[1497,280], [1497,310], [1499,282], [1499,316], [1501,284], [1501,314], [1503,320], [1505,318], [1490,1492,1494,1496,1498,1500,1502,1504], [1507,274], [1507,324], [1509,276], [1509,322], [1511,278], [1511,328], [1513,280]]
def block76 : List (List Nat) := [[1513,326], [1515,282], [1515,332], [1517,330], [1519,336], [1521,334], [1506,1508,1510,1512,1514,1516,1518,1520], [1523,274], [1523,340], [1525,276], [1525,338], [1527,278], [1527,344], [1529,280], [1529,342], [1531,282]]
def block77 : List (List Nat) := [[1531,348], [1533,284], [1533,346], [1535,286], [1535,352], [1537,288], [1537,350], [1522,1524,1526,1528,1530,1532,1534,1536], [1539,290], [1541,338], [1543,294], [1543,344], [1545,296], [1545,342], [1547,298], [1547,348]]
def block78 : List (List Nat) := [[1549,300], [1549,346], [1551,302], [1551,352], [1553,304], [1553,350], [1538,1540,1542,1544,1546,1548,1550,1552], [1555,306], [1555,324], [1557,308], [1557,322], [1559,310], [1559,328], [1561,312], [1561,326], [1563,314]]
def block79 : List (List Nat) := [[1563,332], [1565,316], [1565,330], [1567,318], [1567,336], [1569,320], [1569,334], [1554,1556,1558,1560,1562,1564,1566,1568], [1571,306], [1571,356], [1573,308], [1573,354], [1575,310], [1575,360], [1577,312], [1577,358]]
def block80 : List (List Nat) := [[1579,314], [1579,364], [1581,316], [1581,362], [1583,318], [1583,368], [1585,320], [1585,366], [1570,1572,1574,1576,1578,1580,1582,1584], [1587,322], [1587,340], [1589,324], [1589,338], [1591,326], [1591,344], [1593,328]]
def block81 : List (List Nat) := [[1593,342], [1595,330], [1597,332], [1599,334], [1601,336], [1586,1588,1590,1592,1594,1596,1598,1600], [1603,322], [1603,356], [1605,324], [1605,354], [1607,326], [1607,360], [1609,328], [1609,358], [1611,330], [1611,364]]
def block82 : List (List Nat) := [[1613,332], [1613,362], [1615,334], [1615,368], [1617,336], [1617,366], [1602,1604,1606,1608,1610,1612,1614,1616], [1619,322], [1619,372], [1621,324], [1621,370], [1623,326], [1623,376], [1625,328], [1625,374], [1627,330]]
def block83 : List (List Nat) := [[1629,378], [1631,334], [1633,336], [1618,1620,1622,1624,1626,1628,1630,1632], [1635,338], [1635,356], [1637,340], [1637,354], [1639,342], [1641,358], [1643,364], [1645,362], [1647,368], [1649,366], [1634,1636,1638,1640,1642,1644,1646,1648], [1651,338]]
def block84 : List (List Nat) := [[1653,370], [1655,342], [1657,374], [1659,380], [1661,378], [1663,384], [1665,352], [1650,1652,1654,1656,1658,1660,1662,1664], [1667,354], [1667,372], [1669,356], [1669,370], [1671,358], [1671,376], [1673,360], [1673,374]]
def block85 : List (List Nat) := [[1675,362], [1675,380], [1677,364], [1677,378], [1679,366], [1681,368], [1681,382], [1666,1668,1670,1672,1674,1676,1678,1680], [3,67,99], [19,67,99], [19,83,115], [35,67,99], [51,67,99], [51,83,99], [51,83,115], [53,69,101]]
def block86 : List (List Nat) := [[53,85,101], [53,85,117], [7,39,71], [7,39,87], [23,39,71], [23,39,87], [7,39,103], [7,39,119], [23,39,103], [23,39,119], [23,55,103], [11,59,75], [11,43,107], [11,43,123], [11,59,107], [11,59,123]]
def block87 : List (List Nat) := [[11,75,107], [11,75,123], [31,47,95,111], [3,34], [387,34], [386,2,35], [386,19,50], [389,386,50], [388,387], [388,18,51], [388,5,36], [391,388,36], [390,389], [390,4,37], [390,21,52], [393,390,52]]
def block88 : List (List Nat) := [[392,391], [392,7,38], [395,392,7], [395,392,38], [394,23,54], [397,394,54], [396,9,40], [399,396,40], [398,25,56], [35,66], [401,66], [400,51,82], [403,400,82], [402,37,68], [405,402,68], [404,403]]
def block89 : List (List Nat) := [[404,36,69], [404,53,84], [67,98], [407,67], [407,98], [406,83,114], [409,406,83], [409,406,114], [408,69,100], [411,408,69], [411,408,100], [410,85,116]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74 ++ block75 ++ block76 ++ block77 ++ block78 ++ block79 ++ block80 ++ block81 ++ block82 ++ block83 ++ block84 ++ block85 ++ block86 ++ block87 ++ block88 ++ block89
def fk : List Nat := List.range' 1 1436
def seg0_0 : List Nat := [36169535522729372,40358115513753845,36328011255007232,36453114051559839,40479705988405272,36222312839696410,39232215674052865,36327865944179100,43470516811514271,36030945312147485,39459479582402570,36646731189846270,40338951320197146,36187128501168168,36032533766428921,39459574134597642,36032509666738362,36560264984614938,36034320456053171,47411192482211848,36560652453562368,44457627429634699,40550083323000872,47434068178065890,36544493851247244,47552025205994119,36169537271419363,36034492268228853,47763044855957513,36736703179804672,44703952398189215,47786083782787117,47692668238614528,44725100940154910,40338951320705050,36187129541356017,36034664071143673,48114974534920202,36842367982000128,36034675387736736,36562395288901658,36490534654657195,44967732097057459,40409328654858269,36204721811288575,36034835911805181,48136286221371403,36486196793557684,48325995677149875,48466698060560424,36543438207860736,45231649251656391,40479705989011486,36222314081239565,48490114049933569,48466695892132552,36738626391259165,36039835195050703,58705378284120072,36565479996803072,54326843800552717,40550083324315688,58733769050225682,36550008589255950,58846211339253001,36169539964163091,36040007007381749,59057230645282825,36741504953241600,54537984397018401,59085784655368674,58986854371872768,54564647678306334,40338951322019866,36187132234099744,36040178810296569,59409160324245514,44534972236716032,36040192819803426,36567910028224538,36495356300707117,54836948467975477,40409328656173085,36204724504032304,36040350650964221,59430583688235019,36486199487616310,59620181810408757,59760883859589160,36548265751101440,55118457808618825,40479705990326302,36222316773983295,59789812279937281,59760879333963082,36744141130582045,36040522390967633,60112753406748680,36565978213009408,55364782777173341,40550083324479528,60141831464115278,36550695784023390,60253586558350681,36169540299707471,36040694114193653,60464425396062217,36214271947853824,55628699931772273,60493847069397003,60394049202343936,55656050282162185,36029503025319944,60992415607852426,36199145637912627,37765080498841667,60640571693309276,38037647757386114,37471425275119616,60590982244146569,36920424053645699,48286771275945309,60143924633335374,41784929372243532,55288458054711628,59993574977039703,44951097941787097,41714613653870606,59229073354927385,60214331542972445,59580994670449982,43191919563507280,60086728062982473,44590300989602863,41737840842908978,58989375170222339,36567890860226117,39971458961671747,36040295980652736,40974972718097687,38440602144616633,38918408762960066,59500953495233033,39602128398468143,45301339978246299,64264599952713896,39408421867393552,58986605555937499,39285766570426722,39497525362968836,60016328991645839,55303976648726694,38757888992358760,38988811883292693,59645836195625485,42446223655462238,37231594023718472,59103659350938359,42760751691224651,43209528934368597,39865251839764811,41061151920040393,39988860931320175,61226796766857233,39180287596898712,39093330906564889,41643986136113683,45075725438941514,64229335678141117,59007289854670118,36859186646638918,39022295574161609,45266140708991503,44584511298190383,41737840363558194,38915144717453327,41061667660182025,49405528062349352,52079625561223942,49757543045047024,49792744479843230,36035346417865470,48701675897924293,41171783001428882,36855880431968812,49843717180354819,46362198810298939,40642890083504900,61579472659245108,52538156949259370,49865899216032876,61614676438983568,52573392886133872,36038541873575344,36855828753471834,55827672446968067,46661222957653124,40678236817103638,56453833282996654,52483749180079527,56498185453782164,36788877542551894,48492082193054063,52114243710290837,38142370566968017,45319353960376814,39270314115354988,41890114980282611,39424235940653307,39020645530786060,44773618907161103,65595616573813112,65436996440600200,43860594489244756,60438709508147565,60089152321121618,42549546779315844,55178373966569762,64284620495103568,64451464654924858,50995930285079389,41890509786836019,51154345901841695,55000602025473085,43945696638481693,37527620766370294,38055687066875904,61259511092794779,36961914740060664,43858305063321700,41820123728497005,59095049430600182,64416268855432779,59176348361022514,64486671976132175,37528445104290869,43857320228397109,41820123728497005,55358861179934107,59593966490289499,44898769496591644,42488909282451862,59199897857587604,60227508534580817,37757160702737460,43201083165747603,60977344625646994,37483560733041041,43121585162524053,41960844188043597,59121526518209823,64451478863058509,54989476835556429,36975023382129983,41845472757348352,43207123731130813,43148281119543365,61013160320863626,60253237424597500,44864386986868853,36029252703539267,43771516332759478,40517640544625007,59130165094144505,64486680415014477,54969804979862818,45018659947078975,36029252703539532,43780865308912928,40517640544625007,59200533838322169,60227508534580817,36552797107911732,36029252703539713,41837097736960440,37211787024660735,43202657241967100,64451471439636809,43129988792908876,43148282522521683,61048353276972316,40447297687773252,36550476840463649,55345018997234166,37492720492759404,61045462479808845,45030603479601554,44913583246540853,43148282218462795,45065367368912156,43201084856975459,43840600973387150,43218710764874091,61214721674734881,41960844188043378,59191929634716963,36539225157512785,45599403636949735,36965572337580439,45018407876149869,36037105605259317,55613266952563199,45061139235600384,40010112433526343,36030872824697468,36682513699783963,38686952937515195,41663752512882888,59430584767838841,39514133095916588,47132198595231889,64233505027238205,47219371344879810,58951416448415034,39318854990082404,39442875934869767,47097007697424709,54881489286437932,38792523608584520,41663752512518166,40182221541882489,59567741396783742,40280048328701518,36663722189522266,42418576074619135,45284444349290904,64416274365160141,45112491842362654,64257991709298243,43912884975768857,42311432813422609,41611578076072134,47132203731264117,45223654045655516,42629896977135664,41698919692167437,37842881717353083,50741178384647314,46946039006196968,56826940548392166,37249875474796730,50887462337605824,41922180222186656,42418576074618889,53692528691890208,56778072776482019,53860509070608683,40218288873963900,52693975800540079,36986850351096984,36064184773124103,44702727494944931,47221619723743878,37982209440971032,50667188261663861,52537620682121610,51200480861901658,50919881672680364,42017940037199872,43419896050906504,51005323874154523,60894556167215736,41256840886235190,48820724123060565,40937696629197735,48808054031997275,52360680008100773,42557992146592392,40182229326567723,55135855066805454,52537625329919180,52499330117588090,58232283580875592,58273398335468144,57714176337568896,50921960848847936,43910102113487089,39321002618394641,39514945620302085,42418576074619025,54906870573980056,47450228711826747,51003329451231276,57517297214039091,37951749698661289,59664356018829797,41715256872122686,55088501227442813,55295917379203563,38667986736918888,40692076068866499,38650213300863335,36031606775214098,47202605651902595,52558369332877425,56144496364061847,36108437881579823,54965413557713067,51020553503189019,42663568173066272]
def seg0_1 : List Nat := [60819586098637268,47379840748476423,53714296800496625,56637289652643045,36790769148365431,40308165422549644,36444717485497387,59219452760109469,54644151844974620,37140670384810296,53357591522306442,56179696237573321,53296533111968734,41996220765097998,56058531790455690,49968563361383312,52223456113607804,59292215764636408,56302935723995934,49757545284760478,52258614668165884,41468089734032500,54652653416291359,37034876184842552,45905910523509314,49575261326865143,52712652846633874,52256990606246834,52888660044399512,49512369685914382,52202123438842636,46064214465821233,40642744180679412,36946142461782389,52765360101916937,46363522289384001,36244817911943936,57669214441345395,57641331099694238,56231433821349448,52256853913518936,50848791021798522,49722341694718446,58232283580875514,51203143163048560,58273261223273230,50883992598934656,59651397195069006,50921960848847936,39707637282530076,39441949131801946,38581365587376451,43209528934390215,59312370104764747,49075099311900716,64240258645130163,59132810439670078,64381066699265613,58989650488201733,64293174454953541,40763900862088475,36859187502270621,53344964046010570,49914129621138631,53448746462333248,43488187184200904,36700479689978841,36155886549168370,47139305713322319,52096523560573761,42256774477613611,51040524798951703,44537157437237882,36542347552554274,46134024569145729,49315685915302659,47518909766680580,50952652251718487,47149414956536454,47255755727986964,41584238695477474,51377365417346252,46629021641855768,52256853913518936,51417530591134842,55916009501643610,42931482743329608,52887476662423621,55988220862198638,52292055473877854,63021794187281648,64471791981749100,56023694801241406,40275079838884686,60132842222815463,56848467172974592,43842985116686565,59593952521404779,59168098536999413,57728463626464847,59402623392377116,64416274365161053,59088542129085402,64557079263745611,44590037122297112,40365667393830198,39548583703345567,57587686181601607,59308405597395266,56144497841067607,59369802320495923,41704666515945846,40586419848165837,36164046122525027,44392277831007102,46498323616100997,40467432303107028,50688512954716753,36790691230386648,37827332383834764,53455570820872459,42031409079958724,51713239711456456,36986476379786341,42502924865815423,50723711233788201,40510351445146327,46586328364888661,42275415708451452,39900470688512057,39138143741660049,62849936254619966,51967390099138957,48083766356625746,42379672428190031,52378142610782235,49000045124328148,41207127604173732,48634629149725045,37687125041410274,51414216503673848,58557774140942543,44480575937180526,36037581496514144,41924543052880256,58502858425182451,43209666420792100,59593951941790027,50020711748164644,51251726720019441,54582398789011548,64697878476502307,36605728364420099,59219452760109241,54855258078585308,36877707205742838,39548583703345567,38650213300863303,54081603093772440,51357341988750585,52069225519438012,53856538250644599,54039567548860601,42549268546428151,43297575117923625,58362052041125919,39273209515711261,53979781353460247,50190631323771558,41996217157472574,51969731678625969,44456298213149811,52021486501995418,40904865358024728,37827280609056775,49856598952327651,49962292558464114,56197366081406076,49722342097011608,56266671283520250,52329060778205966,49757543675294462,48511479040705276,52202128241626005,48704967365140480,36458818834695058,42135796799153036,43042650576298027,48803224261548452,43007459109641125,60894538974960340,41256841289074742,52082646162866903,56231433819243248,56197366081770248,49722342097011608,50075596185420538,52292055473878142,52612029740807296,49064610083922716,56179695952231347,54625860791123993,41456258213944615,46126928171690377,52131725120924419,36108979337140781,36844421334725556,40010781693102509,53903267770570334,49690197958017976,52223456113939386,49722342097244920,40427437880146682,50074907465745662,52292055473878142,44480574317720704,52609420750354016,52090466083562268,59312370104765561,48441075920029714,36556565759744913,52005295408982444,56126998986187893,54852783507616230,56084155473756406,64506958788662002,55914500408435836,56271304592737018,59651532679021678,42031408953681008,43209666419370397,64557082620975435,59387626476117036,41808239457678939,41942581277865006,49350890438088745,59362549278360883,36718853342986614,51756277382101333,55792471725835367,49582906519116681,52082649201415284,52818413111591664,49722049972917146,52853649031688954,49757285909791644,48511479040705276,56162180949703573,52079384254526160,40677945741029720,38369083317680558,52765366551683367,46152458956192322,49544642153648901,42555603520393954,41889707588218908,51377365131060808,46629021641855768,52538465582760522,50004213024768922,37246026298938122,58552160570831098,56273008458429374,52853647822972014,56023694800905132,40275079838884686,41115688974909671,44895716195173722,64733073149780871,42714456410684253,37703629435895875,37577624045922713,42919437254441245,59437773390208049,59664361021056609,54748833839713118,38160539609283887,52127434396989546,49421290596355195,53550920911064458,51674130539031771,47878899397359807,51990910222441323,48088905628969958,51146134850538363,60767663099107968,58291649037912085,46046716765670297,51462940236618495,37795276812642963,42848964783659489,51291869413383539,55546068428213319,53520920284502708,51638928978683097,51256650673200502,42467738376289347,48000875962477536,37809439395165043,51604042861975992,57974846764999775,36476275365411688,55458091841312824,42276713339286194,42228747132160281,47791711858557616,38091020563671911,44528426233297147,52061313343143202,54601881530436837,36542347275727156,41851889314220417,49597306652348421,45835507403565965,52096523560573683,51439875715992107,36574313168870483,49072349317872494,55634123772185523,51510264450532031,41503283844856154,40411374467725666,39847599733504349,37390725290863258,63254621279248589,38721785141685472,51234270328692919,36276608496730773,46287131291132039,40374172769088151,41996218427478607,57862668035889523,42100169246164485,57944328127559919,36169792304395785,49969990247371772,52256853913519228,50005036106564730,52893468788773642,52573667160486686,59362619490042780,49475930646475774,52694966586632192,45800305843215243,41538475790435057,44534545015979042,36542347552554274,46129349534992769,52131725120924419,36512456622185005,41503286839822376,53946404179096350,55953016189993976,56197366081770248,50006703291745176,52884260378891018,52853648964973342,49512370642150316,56021616373101886,51984912967295772,49280484354952307,36444786230156337,41749806557519902,54826919130278796,40365671612101939,48511479040788816,56162180949703573,42839931780973457,59241980001487161,54599842498034557,36471908917332276,45835507402807870,49368574155195123,42610544691724998,40655988856684605,46154005790341698,49544642900544261,41977174500062074,52785289776820247,56480645825979160,56197366081770248,50006703291745176,52884260378891018,56586216130507550,56302936386298638,54019407039951774,49475930646873006,48365347536449536,45047365205875761,41432896703115961,54808330107328847,48154165228139827,44361224580346342,40365667393829556,43329951504122914,37105304974557247,43578516939327875,52166926144176471,50075258616826782,53803859044002805]
def seg0_2 : List Nat := [43560901684556573,56390893477562709,48705087679011523,41136578338020240,49929312744329587,49968546047632502,56197367021692044,50073910344401816,56302937342997646,36035363069227934,45835507403565965,37034876184842995,48546680603429790,56056627841829783,51973779598639824,40572341059977554,36855742988986606,56355705264595205,46664428457335374,36843132844567316,49934784469852589,49969989274140919,52819100365481100,41013934530999194,56269830182794538,44903199896433808,36031282716140846,41924543052880256,37316084789575923,37894609628096600,39366058889722143,48511479043398686,56214897378294677,47593402553649865,52342934483028827,36388039439153721,59219447923107987,36770353331013753,41468089888165912,38604603319167329,39600658601756887,37918482322737306,44808346494224559,38214583722271372,39741857613982197,49295822648355558,56049186148656050,49969990775309200,52256853913519228,50005036106564730,52893468788773642,52573667160486686,59362619490042780,36035363002180526,52249050252299153,37690263598883956,56234628605658707,52818411887285356,55916009535361962,42927368097518362,56269830182793466,52853647824159854,59367565521904556,49475930646873006,59236091403698465,59593951439167810,44122243489946660,41747923994468375,45941112084618131,52342934483028729,49039089925093945,59453173987961777,54855258079867366,36752963129899254,52062075641248489,49350887475653751,48441075920029788,37014727101078417,44537157440358787,36542347552554274,52026719380490625,49315685915303029,46064231646479258,41242184386380534,42611221958509104,40655988856684605,51798055340686205,55775006894980201,46073990524437067,64319893013172482,51377365132153916,55953017751458584,49687691248423514,55916011297002426,41013934464488264,52995912349127626,47017166968967237,63057253235553536,56581525959079054,52292055473877854,50039448962139054,42504706770592524,36040566442164560,42292433041373689,64451478863054921,54989476835556429,54032540987639103,50173955488512765,52237329801976827,48687486843996723,37964138270542751,40024929198569889,39003744542111971,49474717494436607,40517675038666852,45125632342321436,42463758488119324,40280048328626245,42488960410898800,55411672114264398,39459480450688351,41769332216514843,64706002415108193,55953016862447130,52223456113971976,42931482744017656,55988218436767813,52329060778238734,63624879000453886,36035363002877230,40068742187633901,59593952521404603,58304224180132900,41456258213944861,42802039403025438,36190005609404441,48476277481937470,63395429853784979,45800305843215243,52694962474619633,41942444618629147,43576203560835319,58163409345094903,36646207736592706,56231433819242504,56197366081770248,49722342097011608,50075591689126650,52292055473878142,59367566620816512,36035363002180526,45800305843215243,59312370104765169,52055536205803609,40376954553952296,44590071489862700,63521794162038784,56234628605658706,52538465583387756,52501615367934874,42931482743329898,56548144733212741,52853649107547262,49512370642150316,59369510363264608,49475930646873006,59593952521404416,42850421576417377,36169836459769913,41924818067569899,59453168629004531,54855258079867366,41783160107497718,58236932940974416,52166926681275929,58173138333575727,36296220157102402,36774414401980801,47786393254084647,64506956581236847,56231433485534200,56197366081770248,50005036584387480,37246025980171018,51482970894627066,52573667160486686,51446135770055580,54019407041724896,36035363002180526,44637365329321009,37682677289130649,47676912940128608,48154165295274849,44361362030496228,41808236629813940,43329917047370238,40940126614556735,47752643188832925,63510660764742501,52785292293926472,55953017749947240,52538465582761098,51410899833181082,49722342911066970,42933201534352122,58513758558757824,56548144399119616,49793295930586238,52329060778206140,63617471514108670,56021616171152686,42504794863592220,53044778843689296,54688020652293425,64768266926607659,54989047137996068,39459274250198335,49471417741420572,48646918219291597,49527752446306818,41606895703145416,36438082435668771,41538475790514286,54459150369343843,59149082007203095,54573611237282274,36542347418312946,37365881872894337,49597306652348691,45835507403565965,52096523560573683,36352751937489451,52694965919459359,42256774589887115,49969990245971968,49690319643731084,52223456113939386,49722342911066872,52920666912871162,56548144733213636,52853649107547262,49512370642150316,52609007158392126,36035363002180720,43242548530919929,53152561020057701,38851865060434723,42452642283632955,49969302784165458,51097694527284364,56197366081770248,52502456987796376,39676928325112938,52995912349127626,52893111726624837,55988219310306158,52573667159897232,51446135770055580,54019407987278684,49757544488203214,60132979661835004,63536236950702080,45250360001841911,59664360005593801,36034270164050687,64317247347745103,41907741534918883,41810271180220671,45284323884390629,42381852720108237,40727363579078860,60086724294889623,41663786890025282,59993575023108729,44247410498634247,47096997068945779,64334934974904638,52785292296516602,52818413044884248,55916009585693610,42927368097518362,56266669756502085,52292055473878126,59367570254000644,49757544488203262,59056974297893628,37316085995331942,54908332653733976,48013384823678267,43701455890401639,37140671077304355,48581882161502609,50301311544040345,48687486845676803,50336513121176479,46707285569576308,60086727928703781,60629607738358505,59993575430219795,55224934591961694,36190005810960626,36697781275012347,52096523560573948,42276713338997291,63782653682854169,42749950058642466,59149079766472803,58652929780181495,50266116683005489,38615064730724745,49597306497091891,45835507403565965,38039604219593459,49067778413492242,36732723031190451,42259103970579720,41563739589869847,36241664511494295,38862524792148159,37929964913670297,47851141744062641,38513685275084937,36244165994230279,38335874618271886,52730159271711015,53916358085262066,56519247498265528,56475953431536764,52256853913518936,50004213024768514,52960813418795786,40427440280830344,52893108985623806,56269833277862766,49793295929468014,52605072556516284,49757543272252576,41942933595196156,43998063043873088,41043326262780001,59438220236451927,63641843184807521,49495610233551912,41078665455025103,48581882163620700,51427735436893081,48687486844197521,51462937014029215,36032929198697107,64733069797548367,36670872228587680,41887791797292617,64717615221755120,55953016189994578,56197366081770248,50006703291745176,40427437881283338,49795632316609470,52329060778206140,59651535230038782,50041939229767216,51984915509011212,49280484354952307,54688020649695676,63853064276221227,54654881541769603,41456258213944615,38615064730724745,56109292781170995,58412545406180035,52694962474620451,41942444618629147,60086719338766583,58470535779132680,36347682656231778,49336362840141848,56480783331279161,50003524949627802,56586353635816186,50038760886502300,42846777946145532,56179695938523193,43550439672672845,55521660829978963,42931276752884674,48983659094344786,49054062215046230,50638132974440517,58552160570831598,56554483435140030,56581525891937406,52292055473877854,56866039128925068,49475930646279280,41942933595196140,36538976161040704,51918873796852455,49443641447598588,50582907392480203,54908332654680612]
def seg0_3 : List Nat := [63888271144461627,54989614333230157,59382774240916799,42352770205874983,55634121338343545,58605964946588351,52342934483029549,51517044421032505,40713001272457562,43470972130017910,37386618034178123,37016545607694705,53926940537745677,46538833916709611,62973020583940889,51854045952109473,46357517290703981,46239629252516768,50829319196119817,48597686871251692,44878742501479323,45957483945581142,64511353985639163,45941112084618131,41922180874844921,36482617430859009,40306577144283144,54811372188409080,60063946331190579,55303564299973094,41808234895520104,41942856428536866,41501272813926441,48511479043935487,49949330367413141,58687738881326332,36039741892464164,39971458759686185,64426709511974426,63624879000421726,40940057765008686,40938607242361168,39424236477526381,55278746355751985,64381075742356823,44590300990172449,40295479155762482,40586402664686636,41712740133271907,37678662640654431,44438753437594073,39603112876757091,64345866741799241,37243388575141158,43857325555161338,42418575881587053,54906870573980056,41960844188044603,40915693623991583,40303828020928747,59191929634716963,42276262082883153,54811372185852099,64240262077533491,55303701751575019,42346669519501672,59018018688743624,64283076320638535,36040565711841365,43842589787122109,42524103219659115,59123588993288597,39988860931321421,59191929634716963,41747951198418513,58980720285195543,64328359442603589,40693807008400455,63416001417064487,43878658044114504,48961201537863914,40986010800096602,42417150086396089,45494374624528401,64416278452435216,37210369991346617,60227517124516111,59219121009757476,42311433717337668,55303976650447940,38757888992358760,37088133778810901,39532451122514361,37244582983758260,39547239975549178,42452342293449033,54906493388675350,40818493487111483,59103624981269788,43787473228729931,37210369991346617,60227517124516111,37131053356453156,41737844926919101,37051919172401349,43805108322480567,59024886269792317,64257990703857223,55242510492668395,43736992181655908,40149201493309766,60136406550457882,63465845131108352,45522491722546223,59664355650480242,39444468732629478,63430643553972547,37527964778313767,36040568312680517,43842589787122109,39424236343574891,45494374626876465,64416269862500624,39760360260033776,38439142031425761,37210369991346617,64451475077712143,54989476835556429,41781795909399871,37050372324474138,38757330988388791,37088108026386493,40374248866861204,54864183118941469,59430584879897911,40587960823522372,64275466840052067,36662335996304662,51482970892521541,55988219311817502,49793295929467998,45114168555955132,48961537867987448,36965572338700676,49355628956039197,50477311301364677,44230013210798623,42769293415174263,45512043386077496,42919394582515826,51942316243430778,55757260400634993,45746824591211198,58256452143297263,43795054461159730,41679180098480497,60766792343648323,52941377853153301,45553190239472307,49773305595609825,51463580345166390,51850120548295765,36527728464861803,40235865113247828,36718732244261179,40726375677671623,45763677690223139,52893107414509596,56269833277862766,51203296901395566,52010442991461134,41116246880535044,43839733369676511,59593952521404779,59127646638019099,42524108590216781,43174310194088341,64451474281357639,54989476835556429,64310665198234943,44678032420158534,42301001038771538,39444731625350188,64240262077532483,52671348647972134,52783245910660026,49441967521448872,42931465555067818,49795768279494906,52329060778206140,50040274393101054,56074087995794188,54682984776501953,41538475790507307,54599842498427938,36471908917332276,48476277481937470,36662350812638099,56199427062093381,52503264039195788,49687140552909720,52884260377914104,51203299258692382,44903199829517070,50040274393101662,36040566443074316,42311996045727001,59593952319422553,37894609630223396,36577703927224607,45976313644968853,56320502453795579,47628638490524367,52694968063632221,41941889245164011,56144491131750441,42790701387000517,40306577010000179,54801289050753671,38615025683854643,44537283889965069,41808235946298662,42960661227619362,49949331181488189,42801994881743502,39812372311509301,38739737742842505,39108352274639001,47503189209327706,44878751057838124,49084012081789301,52642298676360117,52814518367107810,51132896137990938,44832796708815626,41049101648315306,56548144733213064,52853647824159870,59367565521904556,41119504769016750,37034876184842240,42311999979288988,59593952319422553,47536552448084327,59453174659357527,45976313644968853,56320502453795579,47628638490524367,36169840751227741,42786314072507439,40306577010000179,47411294986434975,52765366244139857,48511479042325075,38615023342418837,38157657764636685,40904866097007089,37355523729176722,51023018117615819,38176461433436267,44949135040995827,38300724614903934,41184333714108627,41711187886183154,55917816189604794,52503264039195788,49971536107381656,40430211981361928,55988219310306238,52573667159897232,52612032155861916,41119504769016944,37597569547112448,36726261206866993,59453171202472249,45976313644968853,56320504392389371,44585190304840399,40365671528209718,41941854715487263,36471908917332009,48511479040723279,49597306257898389,45835507403565965,56074091962092275,49071077428333249,52184613360816158,52075801655882298,40677945741029720,42611221960272763,40655988856684605,51798055340686205,55775006894980201,46073990524437067,58124926364324098,52820542910120972,52503264039785242,58201500834587544,49405527525970858,50075595933471112,52292055473878142,59644094466753776,49757544077161774,48512441520227068,52096524030534549,36652649716210724,41538475682900024,50307394462951837,41456258213944323,48477239959931265,52184613839164307,44176524756898803,54208534820913223,41764024913771310,50005191808917826,49725521187296394,52534669435814840,49405527525971052,58232284935006493,55988219310306238,52292055473878160,64469578875564548,54019408055633214,49757544077558702,59004197739760380,64240259660607047,37577675394517802,41890509786835227,54688020649753984,41078665455025451,48617083724327926,51110930067598235,59123313992162591,58291649963091533,46046716765670297,64328357324823295,59042457052781944,42381852661358920,60570336319633823,63747463098746883,60630845264411719,51533349211426835,55247051946627563,36613197056317796,51017418244036867,37014266685414453,58514026044967299,51075730848683561,42945176261956067,51005332088199197,58613149216087288,37457648067023210,42732220426885558,55088505990479955,48086825974876844,37964139319593851,50193386163920934,54278925044392254,48115182177819006,51762139979756413,36348070596135921,41503283118592040,47641762931980642,51040524672744287,54854076814747725,39249482025868599,37936040149018772,59430579732508849,47432923599607947,44984372943939596,38529388664988716,52659752333535445,49090336840562819,58548942716507061,61656217388020670,46382610718651534,52573667159897232,40096923488379804,43104191786846593,36539427824076122,51918873796852455,54688020651231740,38126270609800491,42435643997137354,41078665455024251,36523716947186203,56038882421700677,48388144661297972,49245273868970895,52239303763786743,49526895277407361,47049041685253224,41960844188044093,61029621542029695,51955708662089765,59168923460422255,60227516990238287,58663889074818340,54032540987639345,46596199405157520]
def seg0_4 : List Nat := [49491684522867485,60696406403803685,51885314131324933,60787370204179052,55510871843795337,45553190239472307,51850121160911585,51657008463059563,50565358151924828,51545830369743401,41030339234482524,43631483554390563,42135424852639839,38545228499708280,41008141957802283,50181808608270392,51427744840903675,56566947153238615,56214890492001709,47614466613009281,55968478016975707,48562485310900970,44843540941128601,45976313644968853,51392536587215611,46525796292844684,49421281402166041,36394427736528909,41818344412475718,54876808219929243,41737844926919991,41922447364559915,51286938599499785,48431769365027407,41538475723377553,42259103967922531,59241979599028503,38692701749361760,39635862461550809,47967588357371916,39143542429633376,54589712996055131,40854742591912244,38390574349301901,41996216581792253,56422530667817036,60579496219889061,38362961861322894,52202115940151593,52719728422054381,52679687445000415,39235285319189024,52256973434770426,52220276279169786,52292192183382776,63899585174041502,42942529340466174,41430860960630813,46135416762481916,49315685915302659,36107836344835320,41538482185191480,38693939247179010,38510567883079897,50265575089228577,37970863286819836,40954782659801297,51263986424792022,50813589939475306,51200804997714906,50920293989540716,51075728968835072,42259103969065596,51322131704193303,47963491593267851,40902486538892128,47664407242250889,36245473020097360,60818825909645943,37852667570552870,41412249736110862,63476611020047592,53242411729466358,54960653456455208,41756450389648932,47263436981129398,53384010501809706,44272803060733162,54021486820034094,58406059077241822,53786148260494883,58479253340982016,53856542791261735,39441949133810436,55194098720022851,49799464006830935,63430641069911004,49718632701336402,63553898079144254,50209002549840324,55088506055659630,52990543745350593,40024177727171748,40066671196554167,38686952962572475,51054904793663686,47167402236583984,44283509754542398,58115642540339575,36145109003501653,38790780380211330,41593383768791330,50949341611440757,51017736620763192,49265956875703218,55920443166412982,52256836725265242,55951210927801082,52216978690590122,55990846287115000,52604659970864030,49475930647524464,37461076845003057,52730167752538575,38563147138247249,51216524903625007,48932093104257610,39125755788420013,47535908368069269,52765358105014332,42493241358626946,41136870403807271,38142773123104129,61459466299363621,46111363665009346,36134387662807811,56977040251414840,44134710489729351,41752720941847778,50004504344514742,52783244703389100,51095201893897128,63794752261096264,55951213529715884,49687142701093850,49406766163120520,61649878352000238,51446135770285166,57153011513451356,56021616373597744,49757545821795294,36031418358795004,49636278969355501,36859187317507031,43296767932479874,53926931288805407,38693647077526279,52694965923633369,47646402567412377,40954781610875743,37401478646634579,57024483631796428,47428646889689116,36471635074616145,53947859835759598,42616929690461414,42890086517523393,53434152018250047,36451021355911937,52823179015331896,49441966699074330,52888643460154136,52327102407013150,36035363002180350,45904501128600259,40295272863064823,49064685592443293,52096522083531699,46062957332236843,40642744037796596,46375278964381743,36385832379257617,63697496249026887,39242010381410848,50004504344515878,52783244703389100,51095201893897128,64357702214517576,55112150932612650,50849892093743654,58163137573602730,52892954936525994,58275067273474926,50883993059980190,63905134273524180,56021616373102112,49757545821795294,36031418358795004,39532468969240990,40940059067420894,59182197093573676,38231069598062161,46469118308219024,53293369709355797,43301562291497611,36190005676609567,49229664930691732,53821347168936893,53705126935632613,52096523761986787,59035585143605803,63782662443649384,54591207642577848,59289820015891747,38846226871477285,37034876184842555,36053736344177415,51005323372857368,47435820614425208,41151311312076812,49301425882041088,36999529590375350,49793096134605574,37829895045526492,60341530459648631,55779633861324801,61579475567614902,52256836725265514,49974268521173754,50075593829303048,52573667160454576,56021615298540444,36035363002181038,48543621244103399,40295272863064983,49064685592443293,52096522083531699,44709856801163819,49597295709589765,36101683118840364,52392029729461138,50708656348275606,55920443167185732,52537486942749450,49687142701093996,49795633600066456,52607890063418284,49757545821795440,36155077702686720,54802447147280504,50688511469281522,41922447365937858,49878927603413001,48695637501053633,40693656734892948,46187523005297348,52431045383662343,46355774050937408,40607688526846722,37014013046467152,52748541661222308,61579475567614788,56232670771303530,55951212504667034,56196111339967306,61649878687138712,52573667160454270,50883185816634268,50044670425924526,56179692651668236,54823773829642951,36838047184148804,43575923546585501,49878928060787031,45800305843215243,56091813825245937,48765773405660044,52659753423217571,38371086317757170,52431049117317417,46445631765566166,40624595590542101,36750087570297402,44125882120545332,53948964712061476,55920443166249914,56232670771303258,50813589939278746,63803099070292432,45713817387295916,61544703646196650,57044674939470616,52892954936525946,55988220526654318,51446135770055920,63873501460325212,54019407989540016,61615106766898094,41941844910170908,54819649790935345,41781620439064900,47747796278962554,50758906335746917,59006967355603357,49808516014450247,48632888431602414,51286938599500701,59053194511260950,52765365713566024,47699840915421853,41996217140686862,56420520375114088,52378144499027365,36141525383158409,51075726493554744,47400636242344572,36139770435617600,49012162647628147,52712667437824945,49335689136841446,42932170198078192,49476497783124728,40691173161607168,45887613642489217,49298205054319351,47147267095401094,36739657111374100,52818205963686834,49441967521514250,52888643460911880,56302936453051518,36035363002119070,42469910584013433,36471635012393253,45816677704440514,36380877455649523,42937120434434055,41151258486928784,55961076135106898,41221650328540549,40567817718482042,51340773678720392,51418131995498052,64359710902215450,51481545543603788,64430114022916894,36035640573130320,56196187793661034,41140266682475908,38142129578570323,37069726673598757,48849735152114387,52360683188728743,43312050969654554,51322137332105263,40954852475079318,51271762940764994,51412565576782610,52503266733318938,64359435756098298,49973992426919500,50074907464679816,49512490080175616,64471637362959870,49476070710866862,51357335555565568,55980595164625532,36152117430486407,47207019053714039,60966692637603878,36511803493952230,40620761350326530,45822194787093202,49368576219665139,38142129436435563,52659752450842915,49002401735981784,36492413230336930,42382507111008686,62832216851767573,40356711913991369,62986850114851834,61016387772175788,49441967521481656,44198790480741882,57082613199009004,45713816447669836,61544703646196650,40447806226875786,63057253235553518,56305857778152880,51165608235496350,60214056691082060,54019407989540016,61615106766898094,40275079838885262,36239908998318416,59523562354127039,59180742334823457,38231072904949329]
def seg0_5 : List Nat := [36364431672309904,58186057976338615,48581882163846077,59430582359268249,49235182013151818,52307723451558845,55224934591441103,36613197400203506,36275166338816259,41712739689490567,58472626546387796,52096523560574501,37440854278244907,51286938599500237,36060164332755535,56144494600415273,36527883155188421,37034601298483480,48546680602966744,56091812213918615,52008981150601936,40607542620328276,38142772330420644,61459465493717283,44709727814491001,40643038914480916,40620367622001366,50745540058154082,55915478024758166,50813726917186314,49406764409050220,52327101677925230,50921548120023806,36436329287377676,47174318203344943,49280475160763203,51798596791780233,40960073754474550,37419122686445909,49386079841814807,46362877675387549,36526312014336770,42241357103809069,51286929875276053,48438712729371344,36242928059068424,42966752914051353,52255479186932630,52220279582835450,52327101677400824,49475932936430334,40937695769991168,45904518316862149,49263020833297143,42224654051459627,36990913662843155,42039170140146326,49667703191843081,43336153759892527,51357337781395519,48421137721923955,52114240975455121,41218606536640865,61016388912500776,59574361150444442,42931605686867052,49795631175680920,51446135769589136,61052157426266956,36823649438130956,48504208692951407,49632507809856405,51756277382798723,60931493359508583,47139116644350662,60896280800398145,36246390985726525,50706232798077209,42468006890091129,60861087855847717,41236097487621232,52436884227891480,61022987334214506,50849478552011688,63339413369542058,51447632508253616,61057378889331532,60931496330321920,47224911979952855,60896285768823623,47141583027451924,36436562441100097,57850282965014648,50741417547828739,47207826890695910,36492414388979750,40215867938060628,61494655711922517,47722408682654359,51304644556923747,43576242767312011,36739683052959756,49402229200405242,36035363279102718,60857876452817236,43025035610300811,36187252883210795,50003750837331446,50074170325718524,36035640238798336,57546129311045984,62849937064418803,54872936815374822,37140669626407240,46661274525272653,60952579228090387,63268325089690532,63233004355282428,62951392014058892,55951214593590120,49687142568121162,50074906634998152,55988220528166416,56303075856511758,59644764272718590,61057378889728942,57649596873597724,60896283226007033,52061766239689294,41236095854279799,51793654918003056,49914122986550377,51697959212955668,36436562441100387,48722430575319160,42053000182385569,52085992672905457,56074088032007289,46066139458406955,40677945925985014,48766047980935588,36052723909968803,52436883970470148,62993326589825064,62148884413240748,62951392014058892,52541764386112970,49973994976859244,51481269523727112,56272324360438558,61092858271659118,62183965655827372,56021617714291564,49757545688822606,45869316750443260,37069855316286197,48838305382517091,62057822435773351,45774939136426554,36225275747041538,57059442422586526,41140705356615108,40972304880575187,49336501696693154,52543001009669580,62177369316557560,37069854143407022,48838305382517091,62057822435773351,48736834546369249,40869740659435530,56853028221266273,61467192589639109,62957320680576504,61621018597262762,40869741980358656,57556457871092938,62885121927456243,40271473944474763,36040565640564755,43195199182187007,55613267561661239,48088905628969958,48893284035273595,51379899092573586,50336522239835215,60977858349558297,57904439996729745,46767669829065573,42849001985323817,60570340590132620,55299693409667075,45394757439695529,57869238377624277,46732468268714852,57763662459349799,46679640158378849,57798855396201249,46697249528490850,57992463940360995,46890858106225515,38042916422214446,48135248336913385,40818494217074992,42769500781382073,38091017476280641,43665868655950137,42205810910908543,38563147137102074,41078665455024431,58648634346469443,57165281744809519,58366901552282677,54032540987639329,47385527566924556,52061313343142735,53891319211883125,52906177031326959,48983511836359333,63078627824577455,52188452169288851,55722051467226239,47649685360503030,63325018277434207,49235182014598314,52307723451558845,38267446231853755,56320504165812729,57761737652107983,60825882841136639,47330379159005858,44280257306661709,55832234588732560,49773305595610495,36351892533013046,37245518611122426,45941112084618131,55651652348963577,45641219910159032,36128802680330985,46943694806498158,42954615281482549,48194510307503486,48998888716325761,46926085436386157,55669307607151411,45764373831766719,42158454438861546,45654164944544441,42453769045033228,43488701758204313,37668101592434779,42311776427227506,40726392916328537,59097643257129973,57094879496900171,54936236203339040,45723882788412731,47876544758012708,52554150882491243,56572051681471713,51146141753675181,49707661747837510,63254615425289179,49164778893896870,56250099685575609,57691334531406539,60755479720435195,47259976038304414,61565059603796809,46525796292779122,40356709974285081,45865363103107408,62093018687525621,36054406657756273,36436329399767300,51729027236894767,60579488972678245,57652007491045930,51357335010084345,56437992001780348,36222437261800871,51693825676032020,37055401200913507,51776081321707942,60685085063795817,55902783846691721,41984913072450932,43541065986774111,51322137339912207,47963749417159319,36040565640407058,61118756411644235,60016318560114755,60588473983245705,42524102047232387,60704857632025975,40376924560644132,53066382677433414,36037133341565888,49354390439569919,52959070116371397,36679951591714174,42348188562804834,61152561797413270,64345868932782487,54864183118937370,42453716387540279,43156803903187347,64416269862500689,55411672116485170,59664361021056351,55250890833695211,42276249218933092,58947615568042178,36662974851135043,43214745247687616,37254962724986880,42379888608296987,45542357978891846,64424527610106077,36033459528029776,59058318299838729,64222802857027145,39233346300059841,36032138663305354,36170110070919178,36937801227061330,42837047606254964,36199154233454592,61150443925055586,57974843234881943,60960061837273544,57939638024609827,53497869384735818,57763659752971479,60130535749686677,57798857578188819,36029120596956139,61064629845797366,36727098861840787,40006660538816069,36030397012832477,40623146185463065,45406996157313163,38580016993319096,37773282051768435,41960844188043264,43780865308912928,64451474650603887,41036518658313508,42311467542190317,58982782751877318,64293174924895813,54872834071704038,40499359934464328,60705108027556496,59030795023259006,44695418366642665,58960414966481565,44607343380701229,40940127641444394,55726492407601228,48942166137064821,48701461858001296,48893282255650816,45405601253137803,36842679175256791,36662820301049954,36965572338185308,36172876153539068,36656700700180867,36373712834321380,55581262900835674,60622721939946875,57834045348485139,51439738280520182,57763664599385171,53683289537523088,42792799663000800,51634072985994104,57386346775367732,64468220793484332,36029510161888574,53119909926120391,57341296785380537,50816605413788492,41890458247216165,53175367635197215,59593966490289341,50957299994417997,41700655007411232,58954207978006787,64275462614033987,44590335349333036,41808235373673782,59059778299312393,37130840830432841,41599322283794744,54641334025135080]
def seg0_6 : List Nat := [59312377268049191,50008281940187925,41418733161348064,48278972831783059,54685658389771308,39547639691215906,54736517826867529,44957109872591321,37386935749711886,42872483807926527,43752618480314702,43201084496013677,61193967083641930,36679948901853593,49313656457930770,36345743926619073,64292298261926242,64436471681365178,53019048870412371,41890458247216307,59120168788450591,64328358780902989,40693807008400330,37489261759072334,38090614880940032,60695766460766613,43183503660544005,61158696786221817,41643989799065698,36670432178504443,43244934941114451,41608793176186981,61158799901207930,52941377282492823,42774970983749013,53059923236874561,42872483809742884,60695782785419442,53152552251287557,40445140205964019,45397035706261817,36671208315503632,41887623450460243,41501272788703301,42734282040932429,53082158047815997,36455623056997179,54525318674409667,37440837040102137,39318855050490191,50649793747556386,40024177592894493,50533712530565310,41468090992146456,50722868749277378,54718985119599649,39620423998300348,41539931626946643,45397035705271316,36671208315503632,38703300547182675,41922867591549239,42734282041100366,45477394455845181,39978495379900433,40024177592894005,50639480441387233,45582998792817691,50702287458650144,37302556392852504,39778640103887676,39882836651927776,40009468133824667,41730547089072686,39250942428293269,45495055403325975,50825166302819152,39925732868514120,50666530093924435,38055378684754256,42752505595687088,37245535843557475,43136909483966547,43201084879847523,54408834931930518,36768308978082352,37489264471212058,57341293504452608,44657570012547916,54701327021656729,53046120915348241,53539761085363381,43121585162811469,58960410426730829,54969804976953368,59101186512469311,59097901654501902,64416268855432779,36829476896234546,40290263612992144,41923104297180527,57446888974090249,49954657046330137,45406999916688365,42839129436307518,59030795829938233,36301676941298188,45829522696638601,50524974549083156,37231598080531475,43842605607932663,39865252175462763,50597146862349119,54578126059381785,39145372064868436,45336534542805311,36359226162030632,36331719219556706,43951338820416797,36349943284162609,39270228216017116,53523989718315227,39145372064416746,45371738092519743,50001537532914454,41418734057126880,41623645374226597,57035517363442852,54861616872804571,64436466738090058,40976746090070099,42417150086396089,50843573872650454,54771729252785191,50811947660036884,47661419475799077,37391945619807046,64381071471143167,54936665904737214,48294953215487291,45082721443839052,53680539886903997,50723907554050896,36296219878695234,41924971886561475,45195737588291593,52735219260861720,59500950813854883,41942593521037821,38757330237564969,39023979069258681,41659809304449551,52971061628881287,37765099383729329,52927736482331064,57006968581235887,41116035164373969,45371743963465907,59229068019780893,54861610380556370,64436466738090058,42872483807926308,37386153464371582,36128802367858943,55388580063526292,53117352243471711,61171550159506163,42524102250006642,53191636461255102,45249851423827135,41819358745707016,36670658291123174,43120347108606035,53680538410281293,37458282471643897,37231594666546120,39761185440465099,37058181339676690,37339814497920582,36675986649042986,36595088616325203,54736524561938617,49900591444343571,54701324747363305,50776728915618577,41641412916708387,43121585162811469,36128802367859021,45047365205875761,60227505840708281,45082583950294068,54806920830083773,38799114248444734,47569661643430202,44544043759240016,57059681261721842,36292758526282557,41747923994468489,44952511389403958,54384522164265649,44994680728166873,38650214506133750,42910090680887464,54595709194467449,61159427260855701,42488909105059938,54651770714573187,59149083520116007,43895154306417617,53187758407813237,49407173585087415,41855316816420932,37121446178674965,54826219849898017,64457993181353006,36697300436854350,41641409031858565,60695766461053005,53152552226111493,49427991396809804,39899777765710795,49507161048248347,42524153853245556,61160896739456405,42488913960476770,54817753990820815,64457993181353006,36697300436854350,41958035068981637,60695766461053005,59664358318790661,49319241503669324,53163819077372865,42767603919880368,43183501118142579,36944438498823121,36951967419712702,54822062428038726,64457993181353006,37067474730034766,49401014626697278,39424236272990276,50649776891000917,54861610212168733,64436466738090058,50876602388652728,54666124857066537,45074042784839757,41782090577636029,39925650080021786,36664993483170353,37436764964520019,41971185140351944,59056968901216776,38055378715992422,37386095767462648,41890458247215359,43843221130529033,39865252175462763,55304022146088012,40165340565251415,42760713638709460,38652318438705471,55240796471138534,45266140020431204,40642477372250286,37120940672645263,37502816680427857,37231594503448576,37397216767890167,41890458247215359,43209528934446485,39865251839764811,59103693721238604,64416268855432779,40902680359066674,39424235898577131,40974943089555896,64486675547893945,36737046446901419,64293176063620677,40746308676044059,41818344839858331,54874538693916842,59430581356035383,39497245288329382,36670439472320564,50816605411606611,57235690442669093,36609926463822662,42453716976167247,43209528934295955,64451465708202315,45077341837290318,64381072947765949,50908055296404430,54771721552421931,45042123095279633,47569660401371833,36294760603865573,41957898477445257,36354659743599908,38204603053004874,59004704616832368,57411691945563719,53260681790999499,42264724596491442,40585321113064259,48435747719876965,44416469893782807,36877712642093764,45370404315542813,42399172355535454,39073774942814291,42453718461350208,40833483605776767,42522797866265187,43774642841916820,37350567181853039,40141547128414404,39248622331796425,36875481312151603,42302809021970573,37386095767462648,41890458247215359,40808851442617496,42276253979683423,41889839952124348,59664346560917755,56693529865215129,61881839488374197,36329797806676245,39056132702007489,42752165802537131,43201089346265187,56770969614546077,41766632884652400,53076001441874281,64275456895129636,50765719388925195,64029078543979555,40699843763293310,64205054764663143,43444310719134849,37231595124087127,43121585162975265,57270887382575437,43852024641604880,64451466043900267,50924169351789843,57376492046842925,56291126729141536,57341288212229531,50871358425521425,63941186312287273,58725780501079171,42276248950661460,40789024989829540,39477514784881245,53111317934391345,54613434206672057,60447813636477764,57411691945562219,41942873863717843,36670439474427472,50802313119400019,54666127122932773,36609700153926392,41890457785100623,36347613838727576,64169862268528964,58875132791319374,64099479382027837,39453325030148939,63958675381322051,50960617059715907,37056377954788390,55048915431106798,36895011691947331,43874912343042415,43218710127558757,42292050746195348,42336907982615698,63677056281647173,36893934146899199,63853065573087599,58701101527043335,41634143203241518,61168882882419129,45215088036848022,37497274289385996,37231594503522304,61171168044503799,39865252309754262,42751031884584340,39285765960173887,39111991562897579,54866319602567221,36029510136514586,49409213340530953]
def seg0_7 : List Nat := [41922462987952196,43121585162811469,57270887516850509,43842880336640952,40447297553482091,59147327592118693,62797007012011599,59573165649165364,57094877961156203,54935823693507858,57411685168311611,53142537915169728,40165345165436091,39771376507280657,64873869022855393,37132497035840784,41764262636970321,39032521877490964,38651759514415631,38990239238867144,48136289658173965,44930565545759206,41996217351233778,39494536384879004,63993885699448975,52736748873161993,64011550528451747,59605286684166195,57165281081855599,53124868429961638,57183015677836473,52741463712934147,57006964635026597,57526933410225337,36883659898953192,56903461758935408,55182139958085256,37491821565552102,57446886854535168,57509443484879810,40515470446226929,36893676274411959,41855316816421231,45077341835614541,57376492323771069,51153503693138878,57411685294187581,53142795701287872,62726619392763067,45042123097103193,42335119739886265,45221190255610306,36314733125493445,60091657626556883,37176327960948358,50991384372562776,41747923994468674,44362851125922299,40360847256580788,57421248846248350,62568315471384041,52761341850887108,64462236748023832,37489261762630702,37231599076390912,36946691882603255,40515467290413098,43842589761956279,40447297553482091,59036160835899550,57306087919074887,59147327593860026,59664351415658063,59121526518209823,40165345769657933,57369776619981012,59993573482952167,55248822236839108,38546730325510500,38958354836166915,64275472479568395,36883422180121541,39180281295260016,61155000676300181,45336533654040674,59070786697304094,38652319040594278,39023979067136203,54853613108959759,36029514463194146,41889839952124348,41922911027693819,43121585162811469,64381068318935373,54916994046494737,64451471439637819,40913373351312460,40303828020928747,55224647360911620,64275471069699411,44590335349890326,41808235373673782,59059778299312393,36954918969988681,37489261762630702,37231598463758336,50914939124742177,38439345608797229,38439339512840267,43839727974117445,40447297553482091,43753957449496625,64416273090255213,55329083041668382,64486680415014235,40913373351312460,40303828020928747,55224647360911620,64275471069699411,44590335349890326,41808235373673782,59059778299312393,36972511156033097,36029510136514802,54811234702892099,37231596776924467,43753957449431073,42485551601588589,41889839952124348,60227508534579451,44695693350829120,64381077034750621,54936665900899402,64486681715797307,39760360260201787,59875538587650273,44667737390500329,59782445663204694,55296716782739501,41808234895520104,37119875374302268,42346668792242513,40271323603445781,45301343847086423,38998110972890425,64310659805909517,39494681229475128,42031341587796111,59510548329420966,64257986515803749,59640557004356924,36356908248473186,50778230274785303,60377410515764034,37289696705587303,47312649466837637,36825998017428299,55072892674752871,36894679605877822,43753957449484553,55018102962559341,55356833072331847,59993576621923675,51020402127905632,36670439678674976,36697757498474579,40286561595015557,43753957449431073,41608794157652333,43842880335003003,40447297553482091,51189547458906447,54278924931824703,54529587856178240,64381075574525215,50644172505672622,59312377419107355,52649716093832575,40165345098296479,50375442961652569,59875538587651081,50500667913591833,45195735272096785,50938736653535294,54314117902238767,42382507110354996,59734758435508501,54243884823780372,58937969260578051,54449933476442591,36752963974228248,37419070832027669,54419726952737047,47191240102406312,54173337976136517,50533712531176061,43042651772663832,60924515635014017,59171590648615308,50995930283923621,42972260198863923,60834111679967715,56637288366542855,36348128476662391,56672495216353303,50340078171462444,64345861379211590,36911490298661719,42276252788021604,52667205151949747,45282731703742832,40744826442564891,36029510135285778,43787957962549286,41608796824557683,61176409275510138,52941377282492822,42757361617802644,36665268412864831,43878253638713427,53076269957234789,49469275987634557,53117348318323661,36504771290335987,36879794596215758,37489259076223287,63465839692922880,36617663122357295,41890457785100623,54654744031521149,63641847553226023,58276723483606068,63571440064108059,44592065185143845,41737844859804978,38617623730693151,63395433219051827,42382395063766263,54912505499260964,36348609065237551,41922466876119409,43121585162811469,41500380526012749,36453904619628828,59593965357342915,39397248572262612,45266131464079903,40023572999428383,39285203852538083,54821882478125137,38581365819660612,39266953319446725,45406997742694935,39355112548786369,40444729296998714,40903705821980674,39177859259992299,36294012373919749,45336543132741769,39111905621604522,37489259213111344,59523571959521280,36348609063178289,41922466876119409,43121585162811469,64486676127017293,41036793636879651,39459480869695725,55358861181844532,59593966490289499,41082419551296249,40024173825255611,39338018123387366,41737840031613467,39516697807787051,38474249673248913,39244350006278328,38669224902003221,59006313799760074,64257990703855175,55242510492668395,64283961136257380,55274648899757640,42485521445909847,43753957449500690,64486676194171245,54969804984057123,60157122593750335,44678066797178144,42301001038771538,39444731625350188,64240262077532483,45498004047762726,42485515844491300,36617663120377874,42453716976167247,55400518461843859,41958034725463391,49428232004835352,39321003398396875,36716782400510179,41554367614415388,36629775519537434,39865251344158971,36329797806676245,39072288905115841,36737029258647726,37489264443476019,42485517220151296,36617663120377874,42453716976167247,39549958835825043,64451480029571399,36453904619628828,64381075775922371,49427957029170464,64310660724816843,40023572999428383,40356896615598307,39302240796727484,64222807327871513,39267005895484695,38880365510730263,39831828534251709,38368575995580747,39760360257278110,39177859259992289,39059215004035077,36665191064203793,58543029664874579,42520469827579433,37386273112868939,41890458247215359,59200807220406653,64451479895293521,37412803311664389,59664352229699921,58578231227939879,64416268855432747,58593485958208752,59312379643006509,55305775244000539,59993578644415831,58989650320761924,64222807196163653,58408829090600200,41466046590619954,58153612562439400,59500953428098581,54644151847301603,41501273920782648,58401862473272558,36029510137813040,36664887137215767,42520469827578214,37386273112868939,41890458247215359,41027770398665085,39459480869695725,49427957028617268,59453172972125131,40656840149031199,39899774686009489,39270372828885478,41808234444890647,39337477471774902,38880365511051803,39831828534251709,38368575995580747,39760360257278110,39177859259992289,39059215004035077,37489257903878673,42327115584077824,37351380734408749,40515467290414025,42734282041158071,64486676311329085,41036793636879651,39459480869695725,59121526518209823,45582998792818253,41089501450353947,40024173800085691,39312645173993553,40295479155761689,36313322509076743,64275467729223819,59053194509068470,45512600863531336,39355112548786369,41853667548647738,38809504884185122,39988860931320026,36118295577233425,38652318438705325,36294012101228806,45336543132741769,39023961879636136,36346961791885839]
def seg0_8 : List Nat := [37383704787550291,41890458247215359,43174310196205578,60227502794760519,59123588995349556,37753077387859533,55288458057501981,42488914470073687,44590300987554196,64451471439637810,40587960823522372,64275466840052067,50296348900203798,36667373104697344,48080157499458427,37489103081728045,36345461589771110,36682826256429139,37246472135151616,60977975943895478,36682551383581073,37246162897506304,60977975943895442,64471599678251409,60206480345948197,37489103082280526,41889144604311578,43113062387566661,36679937197641098,42415182848299008,59077646380357642,37753078537588299,43139194535693597,64486675866865999,45082996422901026,36035162202544829,50472224557180954,36896140049829888,48220499884376965,36679931243182130,36697300109728622,36955633936814469,36489535500059015,36035128025929765,50402147862325299,37353519572948992,48185040739238785,36117196037818445,36926003150484211,36028977623293957,60766769480051199,36965572336699471,49029875084572724,37440827735250944,46918540782994227,36398671014402130,36926003158882996,49158993294878741,49100040359604968,36949921698883594,50320644336863971,50214974292300584,36544273805543424,36035930122474300,37126565009144215,36526793322300209,51587921062126462,51703744023991152,51939919492352690,36898572960007054,51844880409975685,53136738176017087,36489535500059592,36504022001281061,55284033334178896,55398180403168330,55741636445039467,36917969049093210,55539248950047831,57783447262956408,36039402210112728,36644940056815664,60608405261254658,36169534717073458,36345894490845571,36709336218677248,42943204739330055,36032233206818177,43136501399328786,61080387882844229,52784774130946110,56480645825979160,56197366081770248,50006703291745176,50076093144093450,49788038748042382,52329060778206352,52601586730005246,36035363002180720,52248990217685071,49690197958181114,52223456248156958,49440729086116600,49795764965994552,52329060778206140,50040274393101054,42943204740817676,36177660753287203,52786458546197406,49441967521448872,49722049368212394,50069513791460286,49512626788295596,49757543675295038,36471977845719804,49440626190071833,50847949543416560,37418582922650446,60904208232096137,36041035044640142,41218663785449551,61016388910793578,59574361150444442,52220279918318700,61086792033202936,50884130037887900,49762920571307326,36260871613186812,63162637076668429,50004506280280996,63239618604918268,49443907958498764,59574361151919610,60986975769027498,51481269524513560,56272324360438558,61092858271659118,62183965655827372,56021617714291564,49757545688822606,36049765380653820,36345462114160641,53101584158070867,36662424956199880,43071927947289310,36803566244987600,36908977937911852,36486906896188510,53095107343249445,37454082025194440,41517559342137370,43095445757081985,53649256715722121,36926450416172257,36919053415095667,57763664616165395,42749407432977376,64328840496014650,37203717857113680,36057105043555272,43095445156712546,43780040344804745,41643987128066415,36946890528913738,57834045348485171,54959664342657787,36363478542210367,36690320630926306,57798856462037179,49444763230687251,42735337392263252,43156803903187353,38580018863548753,41625063048833308,64303853353312887,40623403890255142,47097006548064395,55303976650447940,38793081954382184,41663752512518166,40186033476352633,60135560713474274,64401271858283870,39321001120992842,54976423207274724,39459480526279999,59000383593396737,38476354213691746,41606766366763267,47132203731264117,55277745523569131,38685406749288694,41786880627562818,37192616034607179,45677658993852484,36656697152656107,45642457434999318,48787701761809129,45359098287808530,40818606019543761,45513313450432895,37383707657552607,62993326589825064,62148884413240748,49441967521482124,52537486734153210,49973994976859244,63028528150176520,63338574675969454,56267769203422670,51487524632650652,50079599658099534,59574396609098510,49350883628172606,45941112084618131,63184210021622521,48795308610440354,36506759250078629,48767764705360211,61424256165864355,57652007491045930,50794107963237881,55990770494617625,36151976727180679,49003888365079250,42101726401446822,56480618993174876,55845375580407209,51745098361021588,36455795497646422,42238969332726189,51251736720234773,40004805709208216,60212231524701762,64388026170771016,40057407908484682,37752841255198907,60960375155687450,51674130539030563,51533777227827810,51955708049474651,54981983181851247,41643987262358847,60570334856214858,51603736008267779,36844267512605279,60509092486568318,48036094700197938,55229305672893303,45359538699471527,37809533842524881,46697249528490850,50899722316821283,47066908857662325,37507188034450237,41758176383330760,42505162014673535,51634055732767167,52061312730526817,51410820979620469,50371723800185937,36372635111062043,50560195599862730,36530844450902067,48906589846918012,48293268303831922,40748202765549868,46815404102447975,37703766678487326,42998284444424616,37562495854717021,37016390758652047,37914812114372875,38563009694206203,41113849760002353,46574035475662915,63289825970021147,51821473973660882,56250099022574699,51868320950704843,63254615425289325,48865711731141798,62128211599195049,56513328387410590,49984526107252139,46609237037042243,63325027530371869,52226111440944340,49773315612228737,56149443903261924,52342925011910031,46011515205319575,62233816280247037,56618933068462756,50090130788304305,37389986208184905,40376954360893480,55286533075905146,60270929479038295,55479589252272619,41737840842908020,40588361286597068,50723710403228003,41636904500963644,41775074862772855,41786880626571466,37000337378904698,47136615949810301,36697632436920326,36152158496240750,36041035053028748,42022286458433574,59580903040708871,64471588047344252,37203717853955662,60975358647730244,55370074284640657,45429976184113836,55651653138817753,46996505736661752,41925652803294009,36945782511368574,55299688226330675,45394757439695529,41941723047359189,54969942472026875,36363480790402367,46732468268714852,51533350067440423,44215359097080413,42804477720152167,43154639113419170,51568543037853811,47350326006192734,52026111782792013,54190369186376307,50090137087192321,48386890023504759,49245273868970895,46873274505923434,37507187975707439,36617671476961325,49153009359317898,36212381220761627,42735339982365484,48293268303831922,40748202765549868,46815404102447975,60438703613460766,43488701760138244,37668273391126619,38545228499700101,40726392916328747,40445356621920689,41395651171043681,37209956419848550,50019733966489873,57750865647065820,55933270703242749,48617083723340358,55968477949832091,56976792268462721,52518943367343565,47828305523498191,61565061181993833,46221487059524722,51462947752393481,58044707969231449,61635475787916815,46312404214352792,62198623385363213,48668089992903799,52307732922678175,57029482889341495,61670665863046609,46027887067565176,36733145915116287,42261939008178807,50758903793352983,54864183118478419,60270926583747895,36796687673102827,42300997021895304,44121805900358700,42276249414471703,47167908312316317,64275470801165123,47404305680411646,36984253592449862,43315202385130778,58397266915887151,3082]
def seg0 : List Nat := seg0_0 ++ seg0_1 ++ seg0_2 ++ seg0_3 ++ seg0_4 ++ seg0_5 ++ seg0_6 ++ seg0_7 ++ seg0_8
def bnd0_0 : List (List Nat) := [[3,163,133],[4,169,133],[6,173,132],[8,179,132],[16,243,137,192],[17,243,139,194],[22,247,149,192],[23,247,151,194],[32,251,192],[33,185,192],[35,251,163,194],[38,187,194],[48,259,261],[55,267,198],[56,269,198],[57,267,269],[58,437,136],[59,439,142],[60,441,262],[61,441,148],[62,443,154],[64,445,172],[65,447,178],[66,199,184,436,438,440,442,444,446],[67,271,200],[68,271,273],[69,449,138],[70,451,144],[71,453,150],[72,455,156],[73,457,162],[74,459,268],[75,201,186,448,450,452,454,456,458],[77,275,277],[88,283,206],[89,283,285],[102,481,172],[103,483,178],[105,287,208],[106,289,208]]
def bnd0_1 : List (List Nat) := [[107,287,289],[110,485,138],[111,487,144],[113,489,150],[114,491,156],[115,493,162],[116,495,284],[117,495,168],[118,209,186,484,486,488,490,492,494],[144,299,301],[145,303,305],[148,307,309],[151,309,145,220],[153,311,313],[157,313,157,220],[159,315,218],[160,317,218],[161,315,317],[163,315,163,220],[165,521,136],[167,523,142],[168,525,310],[169,525,148],[170,527,312],[171,527,154],[172,529,318],[174,531,320],[175,531,178],[176,219,184,520,522,524,526,528,530],[177,221,318,320],[179,321,220],[181,321,179,218],[182,533,306],[183,533,138],[185,535,144],[186,537,310],[187,537,150],[188,539,312],[189,539,156],[190,541,314]]
def bnd0_2 : List (List Nat) := [[192,543,316],[193,543,168],[194,221,186,532,534,536,538,540,542],[195,323,325],[197,323,139,226],[198,325,143,224],[199,325,145,226],[201,327,329],[202,327,149,224],[203,327,151,226],[204,329,155,224],[205,329,157,226],[213,225,330,332],[214,331,224],[215,333,224],[216,185,224],[217,331,163,226],[218,333,169,226],[219,557,136],[220,559,324],[223,561,148],[224,563,154],[225,565,334],[226,567,336],[227,225,184,556,558,560,562,564,566],[228,227,334,336],[229,337,226],[230,187,226],[231,337,179,224],[232,569,322],[233,571,144],[234,573,150],[235,575,328],[236,577,330],[237,579,332],[238,227,186,568,570,572,574,576,578],[242,343,345],[250,347,349],[252,351,353],[260,355,357]]
def bnd0_3 : List (List Nat) := [[261,355,137,234],[263,357,143,234],[264,357,145,236],[266,359,361],[267,359,149,234],[268,359,151,236],[269,361,155,234],[270,361,157,236],[278,235,362,364],[280,365,234],[281,363,365],[282,185,234],[283,363,163,236],[284,365,169,236],[285,237,366,368],[286,369,236],[288,187,236],[290,369,179,234],[291,371,373],[292,371,137,238],[293,373,143,238],[294,375,377],[295,377,155,238],[296,239,378,380],[297,379,238],[298,381,238],[299,617,370],[302,619,142],[303,621,374],[304,621,148],[306,623,154],[308,625,172],[309,627,178],[310,239,184,616,618,620,622,624,626],[311,241,382,384],[312,383,240],[313,385,240],[314,383,385],[315,383,173,238],[317,629,370]]
def bnd0_4 : List (List Nat) := [[318,629,138],[319,631,144],[320,633,374],[321,633,150],[323,635,156],[324,637,378],[325,637,162],[326,639,380],[327,639,168],[328,241,186,628,630,632,634,636,638],[329,243,3],[330,251,67],[331,255,99],[334,251,69],[336,243,9],[337,247,41],[338,251,73],[341,263,39],[343,267,71],[344,269,87],[345,271,103],[347,261,27],[350,267,75],[351,269,91],[352,271,107],[355,279,41],[356,281,57],[357,283,73],[358,285,89],[359,287,105],[361,275,11],[368,295,39],[370,299,71],[376,299,77],[377,301,93],[378,303,109],[380,313,51],[381,315,67],[383,319,99],[384,321,115]]
def bnd0_5 : List (List Nat) := [[385,307,9],[386,309,25],[387,311,41],[388,313,57],[389,315,73],[390,317,89],[392,321,121],[396,315,77],[397,317,93],[399,321,125],[400,325,19],[401,327,35],[402,329,51],[403,331,67],[405,335,99],[406,337,115],[409,331,69],[410,333,85],[412,337,117],[413,323,15],[414,325,31],[415,327,47],[416,329,63],[417,333,95],[419,337,127],[424,347,75],[426,351,107],[428,339,15],[432,347,79],[433,349,95],[434,351,111],[436,357,19],[438,361,51],[439,363,67],[441,367,99],[442,369,115],[445,363,69],[446,365,85],[448,369,117],[449,355,17]]
def bnd0_6 : List (List Nat) := [[450,357,33],[451,359,49],[456,379,69],[457,381,85],[458,383,101],[459,385,117],[461,373,23],[462,375,39],[463,377,55],[465,381,87],[466,383,103],[468,371,17],[470,375,49],[473,641,6],[475,645,246],[476,645,38],[478,649,250],[481,653,254],[486,657,10],[507,689,242],[508,689,14],[511,693,46],[513,697,250],[515,701,254],[519,705,242],[520,705,16],[522,709,246],[523,709,48],[525,713,250],[527,717,254],[531,721,2],[533,725,34],[535,729,66],[537,733,270],[538,733,98],[539,735,272],[540,735,114],[546,745,266],[547,745,68],[548,747,268]]
def bnd0_7 : List (List Nat) := [[549,747,84],[550,749,270],[551,749,100],[552,751,272],[553,751,116],[555,753,258],[559,757,262],[563,761,266],[564,761,72],[565,763,268],[566,763,88],[568,765,104],[569,767,272],[570,767,120],[580,777,266],[581,777,76],[582,779,268],[583,779,92],[585,781,108],[586,783,272],[587,783,124],[597,793,266],[598,793,78],[599,795,268],[600,795,94],[602,797,110],[603,799,272],[604,799,126],[606,801,2],[607,803,18],[608,805,34],[609,807,50],[610,809,282],[611,809,66],[614,813,286],[616,815,288],[617,815,114],[623,825,282],[624,825,68],[625,827,284]]
def bnd0_8 : List (List Nat) := [[626,827,84],[628,829,100],[629,831,288],[630,831,116],[632,833,6],[634,835,22],[635,837,278],[637,839,280],[639,841,282],[640,841,70],[641,843,284],[642,843,86],[644,845,102],[645,847,288],[647,832,834,836,838,840,842,844,846],[663,865,274],[664,865,14],[666,867,30],[667,869,278],[668,869,46],[669,871,280],[670,871,62],[671,873,282],[672,873,78],[673,875,284],[674,875,94],[676,877,110],[677,879,288],[679,864,866,868,870,872,874,876,878],[680,881,2],[681,883,18],[682,885,34],[683,887,50],[684,889,298],[685,889,66],[687,893,302],[690,895,114],[696,905,298],[697,905,68],[698,907,300]]
def bnd0_9 : List (List Nat) := [[699,907,84],[701,909,100],[702,911,304],[703,911,116],[713,921,298],[714,921,72],[715,923,300],[716,923,88],[718,925,104],[719,927,304],[720,927,120],[723,929,10],[725,931,26],[726,933,294],[730,937,298],[731,937,74],[732,939,300],[733,939,90],[735,941,106],[736,943,304],[742,947,30],[746,951,62],[747,953,298],[748,953,78],[749,955,300],[750,955,94],[752,957,110],[753,959,304],[754,959,126],[760,969,314],[761,969,68],[762,971,316],[763,971,84],[764,973,318],[766,975,320],[767,975,116],[769,977,306],[772,979,22],[773,981,310],[775,983,54]]
def bnd0_10 : List (List Nat) := [[777,985,70],[778,987,86],[779,989,318],[782,991,118],[783,976,978,980,982,984,986,988,990],[803,1017,78],[804,1019,316],[809,1023,126],[851,1075,322],[853,1077,32],[855,1079,48],[856,1081,328],[858,1083,330],[860,1085,332],[862,1087,334],[863,1089,336],[865,1074,1076,1078,1080,1082,1084,1086,1088],[866,1091,2],[867,1093,18],[868,1095,34],[869,1097,50],[870,1099,66],[872,1103,350],[875,1105,114],[881,1115,346],[882,1115,68],[883,1117,348],[884,1117,84],[886,1119,100],[887,1121,352],[888,1121,116],[891,1123,6],[898,1131,346],[899,1131,70],[900,1133,348],[901,1133,86],[903,1135,102],[904,1137,352],[912,1143,40],[915,1147,346]]
def bnd0_11 : List (List Nat) := [[916,1147,72],[917,1149,348],[918,1149,88],[920,1151,104],[921,1153,352],[922,1153,120],[929,1163,76],[930,1165,348],[933,1167,108],[934,1169,352],[949,1187,354],[950,1187,8],[951,1189,356],[952,1189,24],[953,1191,358],[954,1191,40],[956,1193,56],[957,1195,362],[959,1197,364],[960,1197,88],[961,1199,366],[963,1201,368],[964,1201,120],[965,1186,1188,1190,1192,1194,1196,1198,1200],[992,1235,2],[993,1237,18],[994,1239,34],[995,1241,50],[996,1243,378],[997,1243,66],[1000,1247,382],[1002,1249,384],[1003,1249,114],[1005,1251,8],[1006,1253,372],[1009,1255,40],[1011,1257,56],[1012,1259,378],[1014,1261,380],[1017,1263,104]]
def bnd0_12 : List (List Nat) := [[1018,1265,120],[1019,1250,1252,1254,1256,1258,1260,1262,1264],[1020,1267,370],[1023,1269,30],[1024,1271,374],[1026,1273,376],[1028,1275,378],[1029,1277,380],[1032,1279,110],[1034,1281,126],[1035,1266,1268,1270,1272,1274,1276,1278,1280],[1045,1299,276],[1047,1303,246],[1048,1303,280],[1050,1307,250],[1052,1311,254],[1055,1315,242],[1056,1315,308],[1058,1319,246],[1059,1319,312],[1061,1323,250],[1064,1327,254],[1065,1327,320],[1068,1331,242],[1069,1331,324],[1071,1335,246],[1072,1335,328],[1074,1339,250],[1075,1339,332],[1077,1343,254],[1078,1343,336],[1092,1363,242],[1093,1363,356],[1095,1367,246],[1096,1367,360],[1098,1371,250],[1099,1371,364],[1101,1375,254],[1102,1375,368],[1105,1379,242]]
def bnd0_13 : List (List Nat) := [[1106,1379,372],[1108,1383,246],[1109,1383,376],[1111,1387,250],[1112,1387,380],[1114,1391,254],[1117,1395,258],[1124,1403,266],[1125,1405,282],[1127,1407,288],[1128,1409,272],[1138,1417,294],[1139,1419,266],[1140,1419,300],[1141,1421,268],[1142,1421,298],[1144,1423,304],[1145,1425,272],[1157,1443,258],[1160,1445,338],[1161,1447,262],[1165,1451,266],[1166,1451,348],[1167,1453,268],[1168,1453,346],[1170,1455,352],[1171,1457,272],[1187,1481,294],[1188,1483,282],[1189,1483,300],[1190,1485,284],[1191,1485,298],[1193,1487,304],[1194,1489,288],[1197,1491,274],[1198,1493,306],[1199,1495,278],[1200,1495,312],[1201,1497,280],[1202,1497,310]]
def bnd0_14 : List (List Nat) := [[1203,1499,282],[1204,1499,316],[1205,1501,284],[1206,1501,314],[1207,1503,320],[1208,1505,318],[1209,1490,1492,1494,1496,1498,1500,1502,1504],[1210,1507,274],[1213,1509,322],[1215,1511,328],[1216,1513,280],[1218,1515,282],[1220,1517,330],[1221,1519,336],[1222,1521,334],[1223,1506,1508,1510,1512,1514,1516,1518,1520],[1230,1529,280],[1232,1531,282],[1233,1531,348],[1234,1533,284],[1235,1533,346],[1237,1535,352],[1238,1537,288],[1243,1543,294],[1247,1547,298],[1248,1547,348],[1249,1549,300],[1250,1549,346],[1252,1551,352],[1253,1553,304],[1256,1555,306],[1257,1555,324],[1258,1557,308],[1259,1557,322],[1260,1559,310],[1261,1559,328],[1262,1561,312],[1263,1561,326],[1264,1563,314],[1265,1563,332]]
def bnd0_15 : List (List Nat) := [[1267,1565,330],[1268,1567,318],[1271,1569,334],[1272,1554,1556,1558,1560,1562,1564,1566,1568],[1273,1571,306],[1276,1573,354],[1277,1575,310],[1278,1575,360],[1279,1577,312],[1280,1577,358],[1281,1579,314],[1282,1579,364],[1284,1581,362],[1285,1583,318],[1288,1585,366],[1289,1570,1572,1574,1576,1578,1580,1582,1584],[1290,1587,322],[1293,1589,338],[1295,1591,344],[1296,1593,328],[1298,1595,330],[1299,1597,332],[1300,1599,334],[1301,1601,336],[1302,1586,1588,1590,1592,1594,1596,1598,1600],[1303,1603,322],[1304,1603,356],[1305,1605,324],[1306,1605,354],[1307,1607,326],[1308,1607,360],[1309,1609,328],[1310,1609,358],[1311,1611,330],[1312,1611,364],[1313,1613,332],[1314,1613,362],[1315,1615,334],[1316,1615,368],[1317,1617,336]]
def bnd0_16 : List (List Nat) := [[1318,1617,366],[1319,1602,1604,1606,1608,1610,1612,1614,1616],[1320,1619,322],[1323,1621,370],[1325,1623,376],[1326,1625,328],[1328,1627,330],[1329,1629,378],[1330,1631,334],[1331,1633,336],[1332,1618,1620,1622,1624,1626,1628,1630,1632],[1333,1635,338],[1336,1637,354],[1337,1639,342],[1338,1641,358],[1339,1643,364],[1340,1645,362],[1341,1647,368],[1342,1649,366],[1343,1634,1636,1638,1640,1642,1644,1646,1648],[1344,1651,338],[1345,1653,370],[1346,1655,342],[1347,1657,374],[1348,1659,380],[1349,1661,378],[1350,1663,384],[1351,1665,352],[1352,1650,1652,1654,1656,1658,1660,1662,1664],[1353,1667,354],[1354,1667,372],[1355,1669,356],[1356,1669,370],[1357,1671,358],[1358,1671,376],[1359,1673,360],[1360,1673,374],[1361,1675,362],[1364,1677,378],[1365,1679,366]]
def bnd0_17 : List (List Nat) := [[1366,1681,368],[1368,1666,1668,1670,1672,1674,1676,1678,1680],[1369,3,67,99],[1370,19,67,99],[1372,35,67,99],[1373,51,67,99],[1379,7,39,71],[1380,7,39,87],[1384,7,39,119],[1396,3,34],[1418,35,66],[1419,401,66],[1427,67,98],[1428,407,67],[1432,409,406,114],[1433,408,69,100],[1434,411,408,69],[1436,410,85,116],[18,193,250],[25,195,254],[44,640,644,648,652],[474,688,692,696,700],[477,704,708,712,716],[483,1298,1302,1306,1310],[484,1314,1318,1322,1326],[487,1330,1334,1338,1342],[492,1362,1366,1370,1374],[12,1378,1382,1386,1390],[31,1603,528,530,234,224,192,219,1342,1338],[41,1605,528,530,234,224,192,219,1374,1370],[444,969,1342,1374,332,1612,1614,364,1608,1681],[495,69,361,219,528,364,522,524,530,184,243],[498,376,1678,1666,1390,1680,1672,85],[503,1371,405],[514,1607,194,236,638,226,636,1338,1342,241],[517,1603,194,236,638,226,636,1338,1342,241],[518,194,236,638,226,1608,69,1338,1614,1374,1616,1342,241,1370],[1,41,207,482,234,224,1562,69,250,480,1614,1374,1616,1566,1342,1568,1326,1370],[7,56,1444,1122,928,834,950,836,1331,954,794,1452,1130,778,952,936,1148,922,762,840,938,1132,842,1450,792,776,1146,920,760,958,798,1456,1150,1134,782,956,940,924,1152,926,766,844,942,1136,846,1454,796,780,764],[13,281,930,752,1480,932,756,1484,936,762,1482,938,760,1488,940,766,1486,942,764]]
def bnd0_18 : List (List Nat) := [[15,11,1446,1528,1442,1532,1452,1530,1450,1536,1456,1534,1454],[10,98,85,1248],[40,1605,538,536,236,226,221,542,540,186],[43,250,254,656,280,1408,1404,1402,1406,1394],[52,748,746,744,750],[11,814,812,808,802,804,800,806],[30,828,826,824,830],[29,894,892,886,888,884,880,882],[34,908,906,904,910],[28,1104,1102,1090,1092,1094,1098,1096],[46,1118,1116,1120,1114],[50,1248,1246,1236,1240,1238,1242,1234],[49,35,2],[51,19,50],[9,51,18],[39,7,38],[53,51,400],[54,404,69],[63,1018,958,956,952,792,1164,1148,1132,1162,776,954,938,922,1146,920,760,936,1130,794,778,762,1022,1016,798,1166,1150,1134,250,782,1168,940,924,1152,926,766,1342,1326,110,942,1136,796,780,764],[24,922,250,952,792,1148,776,798,938,954,1146,920,760,936,794,778,762,56,958,8,1150,782,956,940,924,1152,926,766,1342,1326,942,796,780,764],[36,40,946,8,926,794,1146,1152,952,936,920,1148,922,762,938,792,776,760,778,958,954,1150,250,798,940,924,782,956,766,1342,1326,942,796,780,764],[14,260,1480,778,1542,932,40,1416,874,794,1532,1452,1130,1548,1546,1484,1420,936,1148,762,1530,1482,872,840,1338,938,1132,842,1450,1418,792,776,1146,760,878,798,1552,1536,1456,1150,1134,782,1550,1488,1424,940,1152,766,1534,1486,876,844,1342,942,1136,846,1454,1422,796,780,764],[2,98,1370],[20,974,970,968,972],[37,734,732,724,728,400,720],[45,98,1116,66,50,1118],[19,220,970,968],[27,240,66],[47,382,1338,636,1370,1374,1608,1616,1614,1612,1610,66,968],[42,638,236,226,1602,1338,636,1370,1374,1608,1616,1614,1612,1610,241],[76,84,748,318,66,68],[78,40,874,794,1548,1532,1452,1130,778,1546,1484,1420,936,1148,922,762,1530,1482,872,840,938,1132,842,1450,1418,792,776,876,796,1550,1534,1454,1152,1136,780,1552,1486,1422,942,926,1150,924,764,1536,1488,878,846,940,1456,1424,798,782,766,1134,844,1338,1342,72],[26,7,1420,1418,1422,1424],[5,1602,1338,636,1370,1374,1608,1616,1614,72,1612,1610,66,68]]
def bnd0 : List (List Nat) := bnd0_0 ++ bnd0_1 ++ bnd0_2 ++ bnd0_3 ++ bnd0_4 ++ bnd0_5 ++ bnd0_6 ++ bnd0_7 ++ bnd0_8 ++ bnd0_9 ++ bnd0_10 ++ bnd0_11 ++ bnd0_12 ++ bnd0_13 ++ bnd0_14 ++ bnd0_15 ++ bnd0_16 ++ bnd0_17 ++ bnd0_18
def seg1_0 : List Nat := [63063538566496276,63303526651581290,56234389598467582,61585817429595034,49757388652823658,52327258981824016,61544704258167082,61651097694553482,36739067632219536,37306967720092782,47933910201401410,62128208594811759,57955612643510942,61037100734428683,60960375157115609,36093556749869091,46725009554090591,50160531273870119,42329258916929546,52307732922677353,38052568753498679,59642979502257731,36030868594847938,41027874362984889,37423013075294445,63338571160375568,51412325855163854,55920446263026458,61621018990011244,49441967521891456,50886343194640666,37190505404682988,56166778295812840,49808507155961233,45499846464371256,50829312284588767,60981795208826069,48858087820118417,45387871616978995,48717316947516117,37014708200593758,52554150617096459,56513345580395396,49984526107252139,36382962271930947,37442477364018092,64328840496014650,64366063830333008,37752839841390658,60960375155687450,51674130539030563,36105430066874978,53082158324747842,45641219910159032,41925651217629929,36945782511368574,55299688226330675,45394757439695529,42749408578155221,36919947116812312,51638928978681875,47983266591488608,48717319183199089,44069312755542210,51568543037853797,51908386515130974,55722058840284271,45711623030860476,37507190487986925,41943046208074798,38052571109795881,46873274505923434,55415621052062511,36669090787221532,41347531369298652,43648535107269221,37949585184249967,37209956420257936,50054935526840593,56607253241822435,56038874100319663,58060925137259382,61072302294779409,48368885318908639,55662066678342543,51552200519602209,41030339234482524,42646440723544496,37597569437956189,46574035475683416,63008224703875867,46277168278105231,52272531362327307,60130126592465461,40458306651833694,36029381414639180,36486822335025153,41643989787984112,36459370691164490,47237803351806147,43226857476837456,53117358335744085,44076792717451814,42786859827851647,49154467785961930,57974834362531906,60960375155687450,48858092885975075,60570334856479030,48787706945144835,53515593365825994,48717321004317913,36936628418607656,40783408359639788,42768949607371754,41624627093492033,45476652932063268,36029381411512399,45677658996140915,53082155331113707,36345894674057762,37809535011877084,36809289375087477,36806135893874786,42347461050880236,36030869869548156,41624410381388039,36840849141269111,63268325091561586,56231314309604860,50851145410139034,41277937574237610,59649451001770266,51404367901349226,50371723800185937,49164778892360219,52237320330857401,47828718023592619,50266110327780201,52133131890572009,43095447343045755,45432468349721993,36093556749869785,46714858898602851,36363481092498213,46732468268714852,51533350067440423,51269825700891229,50160531617956933,36530844450873380,40783294861693820,46815404102447975,37843747568548126,40445391015544899,41395651171043681,48943944511474022,50899722316821421,46631538475764882,49526886083218207,46609237037411055,63043426264226589,51924449073396881,63360219820999793,49270349198425256,52342925011909567,46011515205319575,51498141796969213,36380700975987332,50688512954716200,47747316048247138,60368302887916389,44590436415290414,41737840910044466,47164918805346764,50776601659755331,47694824217445030,37034602200870926,56418236644366763,36134405572826533,41819711512748147,47255482288951932,43156803902505201,40024174160830801,41694830401933356,37225632865947668,55475675441614848,45517988679121585,36656697152656095,48071296258857956,48858091064857465,48282539978301519,49139669187918729,53497869382031412,51603736008269015,36193356628961887,41890509853966434,51309478783522866,50230917558785097,47983266592365535,48717319183199089,54934723730340170,55264500439254331,36669015977597608,59664351482792668,36514489307523552,50313741727753294,51354876609327640,41065429125656926,37208359690262879,37985249536133393,38563009694206203,41113849760002353,47350326006475486,61107495130927949,46327091740544103,49245265010475791,47066908857662325,51462945528427325,57786067207121497,56320496373108223,46312266704063367,62198623385363213,48369022830148727,49491694665382799,55850393924537557,50934914204640639,36826853697780340,50560195599862876,48293543689085475,37632693618573612,43630915137747287,37668101592434783,37577675393030287,55968478688370971,56061173616499329,49984526040112523,49211883665246787,50019733966490555,56572051681471713,55933269419267501,56976792268331590,52518943367343565,45976313644968853,62128211599194875,47260113541262436,37295829580565321,44422427250526680,36701383008803465,42012675844583898,63184208956915975,48795308610440354,49350881109623717,36855863143047181,61424255351824643,36246373798747228,62937809262039321,47217530481168869,47266448271886451,43786952078120282,37752841255561585,59191929634716963,42488914503642705,41027169673705876,39459480408627437,36763846639474975,42381854017908296,55251165732584519,47076742411721060,39406549608978448,39971459356127858,64401198580947183,39283626315263562,54916994046613535,37752842832864571,42751891411270072,64486675866865983,55384746463755554,48646918353560927,59229068019771432,36894681109950024,45215020212332810,60086723925342917,45170843127775708,42559511036305424,41329346258172166,64390227066202731,43329554512746058,40251146379870271,36388967574315087,42735343654981746,43789813228988861,41679180098480497,54934586237647173,45371737958247739,43774822127439873,41643987128066415,41712466040191306,40024174160830842,36065656530955003,42417183913492613,36635263661398232,39072288905115899,49418384223721749,47061744178202940,38827286892611891,36064035544336602,64401220257405043,40280012935657034,41960844188043264,55411672113942529,42488915653371231,40024260257413524,47217780214780131,41605864070590788,37225633654260658,55475675441614848,45517988679121585,37597843452355295,60960375158004809,55370079350497315,45429976184113836,51955708662090457,52167525623351842,49456492156705917,60570334855892993,55299693409667075,45394757439695529,36363479120761557,48036094702701538,57763662795047799,46679640158378849,59664348671415073,51274260045986855,50160531617956933,36514489307684900,50313741727753294,51354876609327640,41065429125656926,44070771374643551,42240995232680037,42329420157118841,50090128757420137,45728682393238089,52026111782791919,46609924550519334,55757253094720285,48967294664600136,52061303939167151,46011515205319575,55662066320644861,51547409508749345,37632693685832028,40410069200295992,52554148801182043,45922282385230420,50019734302190329,48861689984310162,36240207763620777,37203717854463557,58972053931294788,45371737958246724,37421405859971098,42311436295716948,54883854963505565,42453769045034295,55253239310477721,47272999603613011,36057895634918474,41925651217629282,59199897857554814,53152554936768081,54969804977637547,40444474144365887,49427877253001707,40365872983869756,41941644803019819,38034357806069801,43156803903248386,40200585639143761,36752000960370915,38881515681522300,41785961100636376,41747840213487835,39495738413023760,45230938451689615,64302283743076527,47255482288969022,42524101831003450,40024260257417621,38898181438703843,41619325001464132,40429635293430290,39285765208940610,38828760397202715,60157107374975194,37420641412570161,52694962995224660,43227275789012993,42488911079231821,41836960205666708]
def seg1_1 : List Nat := [45336534996101375,54969804976953368,41836040419308863,42819724454893588,45266130248040759,44671045049433158,42300996055283026,64366064867254534,62480212104978498,39080623602236456,43095445156712979,46770711972355465,41816744628609833,46997055759097935,36093556749869881,59046293810887649,42735342513651273,36911268485622205,50230919044206611,41753140561091551,59593965474828927,36053289466768352,41925651217629282,59199897857554814,62515411843356241,54969804978547451,53093386191691071,49427877250717700,59312365295929660,54802447149358105,36577703750861042,36292758524795074,52694968642676873,59219774272576790,42399548760456774,53656511058253826,41503286013150433,36892937258842466,62374619444696286,54441558181592238,41065429461843223,44079577800708579,41456253914009701,47083813541028884,40867302304160575,57081881322704925,62392269546948051,64387423144564824,60974517115295306,57904439996729745,46767669829065573,41658471410610985,51528234810624013,50547705832129627,60570334857218594,55299693409667075,45394757439695529,38160810719867605,54883854963677567,41890509786836279,51309478783522866,50230917558785097,47983266592365535,48717319183199089,48687486844041802,58010047721098143,46873274505923434,60157118917958447,51274260046011442,50160531617956933,36897102118457353,51721272110931166,43139194534060042,40783292526121295,48100046776562663,64486675997468974,54969804979862818,47520623242591551,44070771374643551,42240995232680037,42329420157118841,40444471288221801,56162344063570406,49245265144763793,47066908857662325,52870973247009597,46312266703366745,52906169037208333,52203844366334687,49491693717056639,54822828584335988,49153006911969604,36546753035690029,36190004452322106,48293543689085475,52694963537019180,43630915137755486,37668101592434783,48907043205634191,49984526107251627,49211883665246787,56214888947825595,49164778892450374,52237320330857401,45976313644968853,36732785137863419,36787384143317464,37225632623415940,42453767798552576,59123588993280409,64317384374097485,41942444618547267,42418523358400759,41819333651487122,60086719338766587,43780693438348334,41643987128066415,58613432786090314,63817860659082797,54688020651760713,63923473930071339,55393804923075874,59382764635530591,44537249532645867,41737840842908962,39444731625317407,64275466772846915,58419832796818683,63765152799471139,40693806882571547,36029379289526278,54635209721297990,42418523358401831,41819333651487122,41925651217629435,59129529113377150,64381068184657485,58261296871697650,59593956884893211,58683835908971556,63641852916078129,55393667412753668,59382764635530591,44537249532645867,41737840842908962,39444731625317407,64275466772846915,58173542192196859,63395433277802005,59007289854670118,41818345720793414,58700929640254719,41493341994991142,41517637012407533,63501031341955400,54883425268087842,41855264167335223,43138197635062140,40517640477471055,54918644013001970,63641851690820923,54740831582616819,59149083999155503,39444331237090348,63430638115789123,42520422082714855,36029382116443719,59007289851619775,41888833994144070,49399425365547297,38757892049335241,39101343818467528,40447262218555923,42760484143790250,39424236024647999,54962533997374203,59430583234764095,54802447147328249,38439056270751986,64299552350421006,36029382661922856,52796956116469019,59593966423151783,55359136171432172,37189920680179035,39547639691950345,42418523355482441,59551707214535058,48224569565703785,54883717470601225,42488911280690487,59586925950564756,40165345165436525,39763297841569041,40356529249976545,52931466048424323,39459486165408943,36245926954269748,39318858642610545,44361327669721110,57165282886148784,54822174724679964,36279443737631044,43540739175094466,46040741812128083,58771951520652213,42299780673447477,40113234694670599,40024265934355003,59534853341918526,42100178096267606,41799142551434517,37217753793442992,41517641975822336,43735022301169666,40447263193731435,43779593487894915,40517640544625007,59084829722045729,57024483975859787,59155232842747173,59430584801404495,39443764351738924,64240255381436739,53001448151391157,42299777176095908,57142110415003907,36029377564264006,42847190438255895,41799138425487417,43735022301169666,41573601187238251,39560631218949051,42488913865853255,59130079087327636,64381066564986445,58243567175396594,57130081208315417,58331579674688802,64257989944419871,42786985068217269,63395428041101619,41535422872988906,37217753793442992,41501272788703232,36066798940659732,42418523358400553,52832042115291538,42276254399290537,43779593488447688,41643987128066415,59084829722045729,63536239460456011,58240336038866201,57130081208315417,58331579674688802,64222805580719647,42804560066036663,63430629601448245,45352764035865832,40147299446436059,39778793992224835,37765082029537611,54936665898604873,60157122593748283,42751891411270072,39424236024647999,39050939091553573,59664351415656977,59229068019771432,39983266044876820,39161700783626604,59095014269649069,40356531348043339,42716947699406226,41959340454332731,39161247157198855,42488915636584668,40904024371394964,59312366755899627,52971523894578468,40024179942692017,41124342087948312,41535419816739185,41026275028359397,45512597149126893,36726181475698874,64222801889918533,39216046175525011,45424682832771605,42435211341926584,59106013990617156,57094878624110155,36054716039434244,36750094858465378,42716672671046070,42488909921929531,41836960205666708,40165346891557119,54681162173843668,64451471439637803,54730965924080379,39318855864067375,39302824869541910,53117347938236953,36364938416027839,38076071832552398,43262357044185479,40200589692246353,54644018633971939,59149080680848679,59217948353636391,42302809223503426,39425335570245813,45460923166867990,53117346608457289,59042457053100223,53082153923125576,42714675511249161,39899233621002555,43139194535197767,40517640477471055,49463416373438653,60227502576026573,44668166841724947,42300995947459922,43262357044433987,40200585235956049,40660121147611363,45442197759615121,45370351698368700,39972274279850520,39161700783626474,42714675511165101,41959340949178683,43771249410973703,45547794572550511,40024260257073155,39321003398398179,39267108726802695,36259155556033047,37227076657498648,41810271180220416,36067117887768791,38652317939015996,55346349587777801,37765081412730203,55296751158417737,41643987932894551,39038718761761098,60227502576026129,55224934593106411,38474248918413554,39235068111374351,45370353073332757,37228193798688943,60157122459469824,36046956160761890,42418524448680034,43771516332693906,40517640477471087,58602673791928770,39988860931321389,58676067282017316,39459486098269745,45218079326174247,45458327016565445,39284640708952540,40374256018667830,54626788974381208,63712264450471207,54602044898087395,36241167257944372,39918612450965065,59042457051988035,42522762585635144,41819333651010962,42381853147551995,41846034191935692,60157109513611519,39347875029764282,59993572887282203,40657625289532484,45442197683732625,40286218521454774,36029377563428424,61126554505813035,40517640192149602,54969358134926385,59500953478446399,54644151847301603,64282115466215736,40194367801042202,39336128278783152,42381888182409372,42432624512348191,55358861179093060,41869424988124507,36054716039434244,39971285296269410]
def seg1_2 : List Nat := [41819333651552694,41925651217629435,49436234602903934,40165346919386059,59199363969247421,45970313055901265,36347131507665659,53163750211504348,49507161046636581,42524153878427764,41035298406828443,46005500194003181,36244568391633113,40286219971634761,36293873878151174,38650213761593481,39305729132243126,64264592981160473,40656779672072385,64240265296490853,40018432029194459,38739910737844786,36029381742694668,49399425365925919,42417166092200905,41819471182239122,64416275766956283,42751891411270072,64381062621057343,59199595903310897,53152554936768081,49512778207722548,41960895727663220,41009336537278748,41747959788353705,58982782752323776,64334733028451909,54883829238313446,36259214794477896,64275456895099204,36575400337972268,53082153923125612,40955341123401912,41855264167334251,49436200238963068,42488915636587467,41836960205666708,45547799926337791,59199595903310897,53152554936768081,36374589349435416,59500948694838222,54855258077373182,41960895727663350,41026275028646088,64310659399489773,39619055859058874,45512602482507933,59219868883503116,41704665599292994,36029387866415300,36102292630082841,42311436295716930,42714675510684093,60016327859521851,43139194534386426,40517640477471055,36357237770348733,39459483538675932,36688074581408844,38076076220438715,43894621894034503,38685407504554353,39302894490970396,38793081629760025,36719523039082688,64264427419082786,36575400335908877,53082153923125612,43861916196149442,37765082021150805,41819333651487122,53117361924387067,43139194535701793,40517640477471055,45040644224343326,64486675719426745,36459370693950754,53163752376242371,43893503826450469,40200586067237233,39407949625891043,40356533074158111,59023081354704166,45477400022667624,39336533459003661,45389500759667227,44931629333184985,36030953100968178,41851846356246562,36137855113826304,43840311880843627,37225357728536588,36626933039000007,36030454960334916,47446271862495234,36578253237915648,45038152355676857,40444452897441827,36063986873088524,36040161680738555,59585133715904514,36864847815643136,44863544801363291,40444452898822157,36099170305682518,36041828266068299,63561243306907652,37429455961989120,58848705603700283,41851844962703440,36099172587441438,36039062337452363,64405710083676166,37517820753358848,59957288210794123,42696338610317397,36239908465193283,36039612121946491,58459611560925196,37638509401497600,59394475721492061,42696338612414556,36239910285536580,36030386553919867,37753106263836692,36046403545430016,41835060361429247,37753106129877087,36591748377674110,36031949932634210,39460116956909600,36451216712009728,44475236757799565,40514813051660387,36046392212529666,36040058856304895,59374551431641089,37937885281781760,54960179640272191,40514813053040751,36046395039528012,36033341100837119,53147016960276575,38146414802565120,49718258349114333,41641520414001273,37700061265908919,36038134796359999,62787580756392032,38238309989941248,58373751326115361,41923003980839038,37717653653290259,36042807741845839,57122941762697312,38324029081454592,59200858952304209,42485962524358787,37752832035923284,37017017609431235,37225357731051841,36867131879835679,57896628018910555,37993066406471779,60016331835313503,43040738864606134,38055188867332221,44669366163948827,57165287850661206,46046716765670297,55475675441615615,45517988679121585,42346668356381407,55274950877084062,57869238374863094,46732468268714852,48224567811752743,51291869413383539,50195724588371015,53480599173114388,51568543037854933,53468565249530462,51533350067440851,44936638724901469,36190009547655410,44219363763155943,57077332649592935,61228068628560774,52026111782791576,52906139605133939,43183518278086744,61133578515835237,62163413159544899,47013565111687840,51990910222441275,51319857204386340,50266119119135819,36530844450867734,48906589846918012,46815404102447975,37985250245132574,42664084457609641,37879053029769325,47905867932698730,52589352442841965,56607253241822435,55757253027577263,57012028205197896,52624548031610319,48652285283957437,63078615928126365,47365718222474409,61670665795904335,45728957415066744,51932421343505135,51516311864983581,40995137674131802,43470972128875041,37386618034178123,42294201421019505,51392540410232905,57974304848530005,61565072667215371,46242001093651348,50829319196119817,56079040782560480,52272521891208587,46561135355063438,49456482962516763,37023769495244877,52888816097747900,49477169081775022,55703306816545598,56301715810018188,36063981426176926,59656036155611387,47031707297311603,55626881953768251,36933076736819233,41277239917773544,43613316413182574,42170609157617743,42294201421031799,52800568128815177,52151291267828309,52835763222619261,52133578755889883,49421290596355195,45957483945581142,54958332896656123,55746342380494904,58237956600492812,52572584752768126,50602931415118622,56305856302805740,36031684610093982,37427882839361567,65250213593534011,38254750236797027,56144496364062271,39547639693790194,55194098862694729,51083805285788158,36279445607074873,43279691448553978,65085032498886979,50995792792628492,58045246407349299,59728333785262536,64134673158090363,58926989932882779,42581727634982454,41130946871346446,42629896904083827,59722101421223232,50912138824924793,36327871027495756,59585134818579081,37643662115166221,59374549761836637,38151808440989804,41503289434702813,54883992474204496,60368303492179255,44584141935164449,59149084199509298,55470950217678891,36138405878364532,41130730470381762,36697627794119027,59294079752772903,38134151137199701,59444612309368163,53398963182136918,49789121876380424,37425228557480918,36031689977890872,43041164714188834,38055188867332221,59007289852108837,49808519245435206,48687486845029369,58010047721098143,46873274505923434,36613199122979631,43066111356344755,54982901393408035,48000875962477536,57869241664336755,46732468268714852,57834045348485927,46714858898602851,57763662450959141,46679640158378849,57949084762280737,44069312755659751,50899719169886309,48352943099659672,49210072308620173,61136340023246149,55370075819757635,45429976184113836,51721272110930649,51357879048429578,41065429125656926,43506431387267608,37949585184249963,37894472184989840,52870971249531169,59786334387628633,49773315545085569,48369022829198064,56285302605464463,47364738511596237,50090128295830351,36433769709140519,36031689977890839,36778896042346527,63561243809641771,37846814143469654,59656036155612447,42780082408847482,41775069636647027,51415100652896335,36929755728266321,39547536553376158,40975252037835081,51309478783522866,51322139563983945,53497869383346686,50195725469555927,36198598751337708,59241985112238147,53487730212518935,50160532499141845,51256650674569689,59430582527126595,44532774696278885,36279448165618978,36506573663039537,41456256107435086,53606167154828308,42193544098408830,37368440885408357,37809539942666515,40445391016762009,63395427898315105,47913138449484438,51498140051420013,43350003576526071,51427741191161951,36827938659953523,42123252861303898,63415140824926639,36041842876265956,37359575634597927,59093044250703341,38187972078172267,63632017044268575,58214958882212227,59241984835288601,54460679975816383,58867600365395223,38617223568925727,63395427839533363,57082001633488045,62673870144388563,38845974252737775,62409818786414909]
def seg1_3 : List Nat := [41887317869128884,36574155737548359,60148093429052089,37537988748662864,42485967734616701,38134078785316963,64476485318343629,59007289851554201,39003741890224454,43312401962916602,41818344362115119,57505296935421975,36363480731366895,48036094702701538,48224566200435575,51291869413383539,50195724588371015,57399107871222292,53187756018742759,48000875962477536,48136287425852275,47983266592365535,48717319183199089,44930565545017363,41714613482928370,58934400368265551,62585823293822531,51319857203347482,50266119119135819,36750566312299030,38090924031009004,48388144659405241,49245273868970895,48159308749671402,48963687155975039,36530844451926065,48906589846918012,48100046776562663,40783292656724270,43647083076598225,42240995215886447,42329420157118841,40832040547078249,48352943100553859,49210072308620173,48948310276172527,49773315679372205,48668089991953136,52307732922678175,46626571395000887,49526886083218207,52065088554747957,39901004166715431,44620710660747794,36575812727603527,39284164507300537,37934775071545442,39319671899426111,38880604426738044,36647959702335651,38041258044311752,36093559443550701,44361373074401887,59430582527126192,36313059614495226,44561944128026763,39006394825853092,44667531688206648,37860867299510389,50336513322596639,45216423332653066,36626932859116050,45335072802533444,43860037420098298,37352455314667885,36626932295681607,48290818368217156,37693140159289390,42485963859097785,36057925941586019,41775069636647441,43719478085314597,36647959702335539,39761167388031178,36363479396956385,45007746531511266,57834045348485813,39576298469673072,45371734794535061,44356801279732704,59430584348244656,54819332601964712,38546172449009988,36965676112361582,41559267257390027,38071363869569063,42436597358237864,41008117681018968,50582907048390892,43787957962506524,58010047989655667,47069800934531101,36437344502364260,40309114677739833,37524133755658605,42485967734616701,42838579889969250,36190004536137785,38781522064447816,36363478633578653,48036094702701538,36644939233428343,47983266592365535,48717319183199089,41610975956058130,55264500439253621,53504738022103720,51603736008269015,49387496162273887,40251145289720122,48071296257133962,48858091064857465,41008830147195207,38090924031009004,48388144659405241,49245273868970895,48159308749671402,48963687155975039,36530844451926065,48906589846918012,48100046776562663,40783292656724270,43506431386921417,37949585184249963,37208376929257616,52026111782791441,49246964907895411,52589352442842045,49264832115116952,52342925011909567,46011515205319575,49808507155960573,41746524116875832,41660178101922035,41851844959868488,36844162347567124,64370501681773883,37547197166938195,41641521187058907,37789691072444513,45335077793790669,38329654483773559,36366476722316881,41799112756697282,62480216179068931,37352772955175677,38581366216402503,36312171109697551,57798852584947851,46697249528490850,63430643553973027,53462954241109180,51533350067440851,36369244121270877,47132204385838024,53520834346633380,51638928978683097,53511621545900640,51603736008269015,49387496162273887,37210739146541370,60976578523335104,51674130539030929,45165405879749218,36877708865495745,41942994722992649,47167391599208489,36437927720631183,45213423583447353,39760265432297638,47273004929304908,41030425246130217,38090923141894512,51635892984715705,50653310513181793,51415100654320168,50371723800185937,57399107871242779,55415623194349031,36669090787221532,42757593671682780,46815404102447975,37809534543118622,40445356621920689,41395651171043681,51600227001649510,50618108952831071,46609924550519334,56320494216344349,48967294664600136,56285301195568047,46625866697730765,49526886083218207,44021096105656402,42453795850822264,44057058161886418,36035208164442353,37745916715984981,47132198796796271,41781880161179717,57869238374863486,41018015579717958,38090924031009004,53662620791839161,57949084821019873,45461494285393956,39547801588091150,36929933009185318,40713001145354984,37509676992055352,36030745089278171,37447674020583466,57896629772131915,37755984164812895,59656036155611331,38329654483773559,36084391114079825,49493238324550394,64300085600648143,36874416017565872,55229307468838947,45359538699471527,64275460955085521,37230470071163948,55299693409667521,45394757439695529,64222801914477269,38879308280345062,41808235357321379,60976578523804718,51674130539030929,37301698717895266,36929443151583689,36416178708867276,55264500439253143,53522330208148136,51638928978683097,37283298188802656,47167404360104391,40656778933708870,42505162321080556,43787957964446751,55757262375819379,45746824591211198,55475675441615599,45517988679121585,57949083047891679,36212381220761627,37034878998487852,48100046776562663,40783292656724270,43506431386921417,37949585184249963,37208376929257616,52026111782791441,49246964907895411,52589352442842045,49264832115116952,52342925011909567,46011515205319575,49808507155960573,42520382734334520,51519283934732390,50180512690897696,51660091653898964,51976904245691176,59585129270956858,43787957964503148,50899722316820595,47066908857662325,36926448326488893,47102110418013047,55475673351930687,45517988679121585,55334881252709087,36827380020132522,50525011219385434,51269918118068275,50160531617956933,46973699454849904,40783292572698906,36212381220761627,37351844846861100,38545091057084665,40761577296806189,51353936397031775,41065429125656926,48877907155307167,62973023143525289,51854045952695437,50829319196120173,56079040782560480,52272521891208587,47863507083848913,61600262742344555,46256688619875444,52589352300159755,46631538475764882,49526886083218207,42664084457617841,37879053029769325,46609237036042346,63043426264226589,51924449073396881,63360219820999793,48971282035670184,56285301195568047,57796904835934925,51498141595553281,40180690689096324,36030745089116525,36867131878547490,59656031407641947,38329654484596847,47257053420904017,39882208848161094,36855630714257728,57896628824075611,38116486598588513,55686857824124271,47031707297012474,53187752846500667,55458885548873737,41559268916338019,42989446419394571,37210737966063693,46235361894446163,43095445156713225,48071296256384393,48858091064857465,36310711915333968,57834045348485356,46714858898602851,36363481092498213,53465815678634978,51533350067440851,53486441142487645,58010044986150101,44212449077293105,36187195837401191,50110109571256689,50180512691958480,51660091653898964,51976904245691176,47446271792206650,43898113511315542,36926445667076213,53662620793469630,48963687491669217,48037332179261490,57798855441326967,36893135667436200,37843750860416222,48100322191116355,37809539388784942,48343670881618064,61072299198067597,36933763947018576,41277241171038952,38549977362354721,36138405712740653,36480812751543411,64319781876178952,36099750021300450,39424262246773067,37447948902717486,42485969286504011,37993066405435490,53147018461187423,51576587768985727,51990909609825373,49493238324255345,42450127541332943,40910147692935243,37386789687113963,46232842044328324,43095445156713225,48071296256384393,48858091064857465,51291869413383539,50195724588371015,51256650674645524,50125338647542851,41028147580668434,38987087270127853,36734418085898457,36409561183221317,36030745089278171,36383758911952900,60148093429051585]
def seg1_4 : List Nat := [37942609027684432,45335077793791295,39086135677450367,64300084589773331,40904694717704637,64264600161788139,41658370804029470,41641520411383368,38827853714216981,53117347929846077,40251076365929207,36602424621794528,42769276020510818,60112806111976796,57974834376392723,53490892671470562,36398659014687957,36626932295680218,41851846012178500,36867131879151622,39460116650724699,37993066407753835,63596804603886943,38329654484994173,41571694162542161,58256072012070920,38231243134320155,39196379956103559,49808516478703795,46046716765670297,55475675441615615,45517988679121585,38076072516072159,43895813227118610,40200586255774065,36311141496076753,56003678977403245,51601392369560195,50618108952831071,41765869467429414,43183518343899304,44192713818138841,37219731678052439,51863250539055316,55686857279933549,45676421470509754,36656697152656107,46767669829065573,44491509148463913,51281253940434996,50195724588371015,51298977925474836,50230917558785097,46679640158378849,55264498274046753,36669015977597608,51721272110930652,51353912595800074,41065429125656926,43648558909577567,37949585184249967,37894472184989840,61670666257494305,45728957415066744,50054935526841071,56607253241822435,55757253027577263,57012028205197896,52624548031610319,48652285283957437,63078615928126365,47365718222474409,49117825009427279,36546735855816749,42123253649574712,42170894919488183,40761576399745099,42628865717336495,37316085879699533,48872862723401816,50829319196119977,46561135355063438,49456482962516763,57973067340270239,61565072667215371,57990522016623508,61001899174077965,57727893918014171,51427738474851837,40180553248491520,37225357728224840,36383758911952900,60148093429051585,37766687167240272,60219011945947331,38329654482864129,41658366187056721,53657156887656523,42450083370800353,41765869467202053,38368584929822888,39091375018805460,64229335678140947,36031967057167654,49443641447311479,50582907392480203,49505418427718180,41559267257392079,42714456408615307,43095447410188355,48071296256384393,48858091064857465,51291869413383539,50195724588371015,51256650674645524,50125338647542851,64317109527022098,36137193420357858,59585130078970219,37502787183630383,59656032129060429,38267548729014383,40180559707903567,41038782195486741,42453767798407536,39760360257513881,45371743208540385,59229068019771432,36099172512532480,39424262246773067,37694239506057251,60219009320296633,36177893013882881,42338044338894932,43227138304394524,36894683696722253,39760360257571081,60086724294889697,39601291802286369,59993575023108251,39023979067906222,42300996475433487,38915144990083087,39882991195206153,49419157091510431,36169701781912523,41528279378690288,36030738413341057,36647641702619140,65496435948354249,37696868218824789,48643254945777849,38365388629276783,64317110494445755,59042457052743680,40200591706335560,39620705050003906,65472192377278621,44408133537938503,36314735885376192,43913285192066116,47097003463301475,36817178297846058,38987091600390782,41010621177389381,38368584929823085,40905055008157993,39177859394609387,40643285379016709,47061744019200143,41399732195789107,36031683237620335,40024164644059232,41939771530123267,36028797509708181,36029887970859344,48959124234993664,36191757150459904,46866571477386031,38051924185708560,36081578211840689,36039525937139827,49240721919809539,36438159432624128,48379516665463695,38087125737830425,36116762651054846,36035660500154485,52899972252956679,36598215725824000,50244374293906431,38263064778770469,36063981743389705,59374552236601595,36177893015550060,51773944386046687,36426554030589970,53181396981693167,36581018268010522,55686858033660863,45677108971592442,41559267257391851,42714456408615307,56496482177843267,48581882162989636,43095447343045529,48071296256384393,48858091064857465,60570334857780003,55299693409667075,45394757439695529,57869238374863573,46732468268714852,55229307468839719,45359538699471527,55264500439253713,36669015977597608,55415623194348252,45465183809429532,42193545571809550,42206113613574830,40832039767425131,40445391015193033,41395651171043681,51905035038312806,49526886083218543,45712310532242293,50054935862541037,51924449072810917,49773315738117233,52203981876591327,49491693717056639,36933763948793901,41277239917773544,43470972128875041,37281013378304075,50140041154488463,49984532741839865,52153250607876826,55933277950450813,48597686871251692,49738104035259291,41887012413233716,36173048142903296,43858041392595309,37506600777017353,36116759668871624,36129084857661557,36066824676180193,36030815670804813,40904967913691142,42731497213913094,36239904253969412,36189662322116987,36205303137567128,36030334662134170,40076932566122496,38051924184707072,43892535953506313,36187677199978496,39091375030927891,43171224553134090,36204723488949651,36029097718786115,43083467134736394,36216899687698432,51281523017516103,36644626612271130,36239903264138209,36029235158816803,55222069780842519,36546400720314368,53462679276225747,36926101588690972,36239908456692580,36028960363974707,55257159654545420,36616778121543680,53480408918000853,55468317219123232,36442823320557568,55257164045935683,37541730244886555,57825744105024731,36619999399811101,36031803538115797,42749118822641696,36037383589724160,43649220095246447,42749115167352842,36310272721326537,36242602093207791,54167294313497855,37805693710329856,36345458234249766,36030497901639853,37002801113954326,49174859808354573,64334624579865121,48572327125884928,37789605158377519,39987087596026573,36208558593234948,42338044677755325,40708741301683484,38757331127257237,55296029151865354,48417786661301591,55241545119076843,38546730760829284,37176060337301561,36043229607180309,37688587277699092,60500544426549433,36099887350446211,43892530953093355,43946981622409226,42276249372477489,45213147594008842,65366591766426309,44406448801564732,40290557205908160,37103097251944742,36152502500051387,36380647787014581,65496433188477121,38339532796749917,38421824949749391,41151207033215235,65366585765820787,45155891677510988,48488160562952897,44279946780849487,47446271790755861,44385145680324632,36328236238422661,42010466779660551,36697480478046230,36327866031450573,36039714897254663,65460726131308566,36427500405960704,37682469554475365,43892530936291513,36399933809354762,38546732019104185,38755646229557313,60429276347985920,38116211709958234,39987087201611119,36241956315588614,41818375315295487,55532411211729190,59430584507698535,55470950219190283,42557989253343604,54230005112613886,38755645986297862,36151944531695677,36043116469637275,36312290647459934,43857407582935279,36138138384871442,42268046033308091,37050321721391396,36082133755873719,37518317644154512,60219013346815627,36148721195710595,42309403407301051,60089028006128970,42338453304598150,53075677947839559,59656037355132928,36077854670911599,64334625895366989,53093236523433987,53181397241935872,41587953660479494,36070522399756288,38828669031940314,39424260727515139,36058200833447983,40162996042869265,36734357075957769,39424260727511046,36057925942892590,40162996042869265,36558435215513609,64370495934574596,38329654485084243,64264288138692177,41763855200819206,36092798767734784,39550034546524489,41816652000114692,36838043155438639,59514405381170491,36081574592127462,36031580185124146]
def seg1_5 : List Nat := [38438956759093251,40286141210992640,37682464688185359,39987084047419577,36068508333807625,41728718204305626,38438952276852750,9278865412]
def seg1 : List Nat := seg1_0 ++ seg1_1 ++ seg1_2 ++ seg1_3 ++ seg1_4 ++ seg1_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a bnd0 := checkFirst_sound F fk 11 seg0 bnd0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a bnd0 → False := checkLast_sound bnd0 11 seg1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ => checked1 a (checked0 a (ha))

def row (j : Fin 9) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[11,20,24,36,41,67,80,131,134] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) : Prop :=
  C.size ≤ 4 ∧ ∀ j : Fin 9, eval3 C (row j) = false ∧ ∀ v : V, v ∉ row j → eval3 C (insert v (row j)) = true

def clauseB (a : Nat → Bool) : List Nat → Bool
  | [] => false
  | l :: ls => litVal a l || clauseB a ls

theorem toClause {a : Nat → Bool} {cs : List Nat} (h : clauseB a cs = true) : ClauseSat a cs := by
  induction cs with
  | nil => contradiction
  | cons l ls ih =>
    change (litVal a l || clauseB a ls) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with left | right
    · exact ⟨l, List.mem_cons_self, left⟩
    · obtain ⟨v, hv, hp⟩ := ih right
      exact ⟨v, List.mem_cons_of_mem _ hv, hp⟩

theorem andLeft (x y : Bool) : (((x && y) == false) || ((x == true) || false)) = true := by cases x <;> cases y <;> rfl
theorem andRight (x y : Bool) : (((x && y) == false) || ((y == true) || false)) = true := by cases x <;> cases y <;> rfl

theorem rowDiff : ∀ i j : Fin 9, i ≠ j → ∃ v ∈ row i, v ∉ row j := by decide +kernel

theorem ltTrans (C : AndCountCircuit 8) (a b c x1 y1 x2 y2 x3 y3 : Fin 4) (p1 p2 p3 : Bool)
    (h1 : (x1 = a ∧ y1 = b ∧ p1 = false) ∨ (x1 = b ∧ y1 = a ∧ p1 = true ∧ x1 ≠ y1))
    (h2 : (x2 = b ∧ y2 = c ∧ p2 = false) ∨ (x2 = c ∧ y2 = b ∧ p2 = true ∧ x2 ≠ y2))
    (h3 : (x3 = a ∧ y3 = c ∧ p3 = true) ∨ (x3 = c ∧ y3 = a ∧ p3 = false ∧ x3 ≠ y3)) :
    ((ltVal C x1 y1 == p1) || ((ltVal C x2 y2 == p2) || ((ltVal C x3 y3 == p3) || false))) = true := by
  have hne : ∀ u v : Fin 4, u ≠ v → (order C u).val ≠ (order C v).val :=
    fun u v h e => h ((order C).injective (Fin.ext e))
  have e1 : (ltVal C x1 y1 == p1) = !ltVal C a b := by
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hne1⟩
    · cases ltVal C x1 y1 <;> rfl
    · have := hne x1 y1 hne1; unfold ltVal; by_cases h : (order C x1).val < (order C y1).val <;> simp [h] <;> omega
  have e2 : (ltVal C x2 y2 == p2) = !ltVal C b c := by
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hne2⟩
    · cases ltVal C x2 y2 <;> rfl
    · have := hne x2 y2 hne2; unfold ltVal; by_cases h : (order C x2).val < (order C y2).val <;> simp [h] <;> omega
  have e3 : (ltVal C x3 y3 == p3) = ltVal C a c := by
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hne3⟩
    · cases ltVal C x3 y3 <;> rfl
    · have := hne x3 y3 hne3; unfold ltVal; by_cases h : (order C x3).val < (order C y3).val <;> simp [h] <;> omega
  rw [e1, e2, e3]
  unfold ltVal
  by_cases h1' : (order C a).val < (order C b).val <;> by_cases h2' : (order C b).val < (order C c).val <;> simp [h1', h2']
  omega

theorem wireLtPos (C : AndCountCircuit 8) (g j : Fin 4) (s : Bool) :
    (((rankedWire C g j s) == false) || (((ltVal C j g) == true) || false)) = true := by
  cases hw : rankedWire C g j s
  · rfl
  · have := wire_lt C (order C g) (order C j) s hw
    simp [ltVal, this]

theorem wireLtNeg (C : AndCountCircuit 8) (g j : Fin 4) (s : Bool) :
    (((rankedWire C g j s) == false) || (((ltVal C g j) == false) || false)) = true := by
  cases hw : rankedWire C g j s
  · rfl
  · have : (order C j).val < (order C g).val := wire_lt C (order C g) (order C j) s hw
    have : ¬ ((order C g).val < (order C j).val) := by omega
    simp [ltVal, this]

theorem reachOr (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) :
    (((rankedReach C U g) == false) || (((rankedSelect C U g false) == true) || (((rankedSelect C U g true) == true) || false))) = true := by
  cases hr : rankedReach C U g
  · rfl
  · cases hp : pick C U (order C g) <;> simp [rankedSelect, selected, rankedReach] at hr ⊢ <;> simp [hr, hp]

theorem selReach (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) (s : Bool) :
    (((rankedSelect C U g s) == false) || (((rankedReach C U g) == true) || false)) = true := by
  cases hs : rankedSelect C U g s
  · rfl
  · have hr : rankedReach C U g = true := by
      simp [rankedSelect, selected] at hs; exact hs.1
    simp [hr]

theorem excludeSide (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) :
    (((rankedSelect C U g false) == false) || (((rankedSelect C U g true) == false) || false)) = true := by
  cases e : pick C U (order C g) <;> simp [rankedSelect, selected, e]

theorem tapReach (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) :
    (((rankedTap C g) == false) || (((rankedReach C U g) == true) || false)) = true := by
  cases ht : rankedTap C g
  · rfl
  · simp [rankedReach, tap_reach C U (order C g) ht]

theorem followCl (C : AndCountCircuit 8) (U : Finset V) (g j : Fin 4) (s : Bool) :
    (((rankedSelect C U g s) == false) || (((rankedWire C g j s) == false) || (((rankedReach C U j) == true) || false))) = true := by
  cases hs : rankedSelect C U g s
  · rfl
  · cases hw : rankedWire C g j s
    · rfl
    · simp only [rankedSelect, selected, Bool.and_eq_true, beq_iff_eq] at hs
      have h1 : wire C (order C g) (order C j) (pick C U (order C g)) = true := hs.2 ▸ hw
      simp [rankedReach, follow C U (order C g) (order C j) hs.1 h1]

theorem fromParentCl (C : AndCountCircuit 8) (U : Finset V) (g j0 j1 j2 : Fin 4)
    (hcov : ∀ j : Fin 4, j ≠ g → j = j0 ∨ j = j1 ∨ j = j2) :
    (((rankedReach C U g) == false) || (((rankedTap C g) == true) ||
    ((((rankedSelect C U j0 false) && (rankedWire C j0 g false)) == true) ||
    ((((rankedSelect C U j0 true) && (rankedWire C j0 g true)) == true) ||
    ((((rankedSelect C U j1 false) && (rankedWire C j1 g false)) == true) ||
    ((((rankedSelect C U j1 true) && (rankedWire C j1 g true)) == true) ||
    ((((rankedSelect C U j2 false) && (rankedWire C j2 g false)) == true) ||
    ((((rankedSelect C U j2 true) && (rankedWire C j2 g true)) == true) || false)))))))) = true := by
  cases hr : rankedReach C U g
  · rfl
  · rcases fromParent C U (order C g) hr with ht | ⟨k, hlt, hk, hw⟩
    · simp [rankedTap, ht]
    · let j := (order C).symm k
      have hne : j ≠ g := fun heq => by
        have : k = order C g := by rw [← heq]; simp [j]
        exact absurd this (ne_of_gt hlt)
      have hsel : rankedSelect C U j (pick C U k) = true := by simp [rankedSelect, selected, j, hk]
      have hwr : rankedWire C j g (pick C U k) = true := by simp [rankedWire, j, hw]
      rcases hcov j hne with rfl | rfl | rfl <;> cases hp : pick C U k <;> simp_all

theorem firstOff (C : AndCountCircuit 8) (g : Fin 4) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    (((rankedSelect C (row 0) g true) == false) || false) = true := by simp [rankedSelect, hc]

theorem away (C : AndCountCircuit 8) (h : Feasible C) (j : Fin 9) (g : Fin 4) (s : Bool) (v : V) (mem : v ∈ row j) :
    (((rankedSelect C (row j) g s) == false) || (((rankedBare C g s v) == false) || false)) = true := by
  cases e : rankedSelect C (row j) g s
  · rfl
  · simp [rankedBare, noSelectedVar C h.1 _ (h.2 j).1 _ s v mem e]

theorem covering (C : AndCountCircuit 8) (h : Feasible C) (j : Fin 9) (v : V) (miss : v ∉ row j) :
    ((((rankedSelect C (row j) 0 false) && (rankedBare C 0 false v)) == true) ||
    ((((rankedSelect C (row j) 0 true) && (rankedBare C 0 true v)) == true) ||
    ((((rankedSelect C (row j) 1 false) && (rankedBare C 1 false v)) == true) ||
    ((((rankedSelect C (row j) 1 true) && (rankedBare C 1 true v)) == true) ||
    ((((rankedSelect C (row j) 2 false) && (rankedBare C 2 false v)) == true) ||
    ((((rankedSelect C (row j) 2 true) && (rankedBare C 2 true v)) == true) ||
    ((((rankedSelect C (row j) 3 false) && (rankedBare C 3 false v)) == true) ||
    ((((rankedSelect C (row j) 3 true) && (rankedBare C 3 true v)) == true) || false)))))))) = true := by
  obtain ⟨g, s, p, b⟩ := hasRanked C h.1 _ v (h.2 j).1 ((h.2 j).2 v miss)
  fin_cases g <;> cases s <;> simp_all

theorem separating (C : AndCountCircuit 8) (h : Feasible C) (j1 j2 : Fin 9) (v : V)
    (hv1 : v ∈ row j1) (hv2 : v ∉ row j2) :
    ((((rankedSelect C (row j1) 0 false) && (rankedSelect C (row j2) 0 true)) == true) ||
    ((((rankedSelect C (row j1) 0 true) && (rankedSelect C (row j2) 0 false)) == true) ||
    ((((rankedSelect C (row j1) 1 false) && (rankedSelect C (row j2) 1 true)) == true) ||
    ((((rankedSelect C (row j1) 1 true) && (rankedSelect C (row j2) 1 false)) == true) ||
    ((((rankedSelect C (row j1) 2 false) && (rankedSelect C (row j2) 2 true)) == true) ||
    ((((rankedSelect C (row j1) 2 true) && (rankedSelect C (row j2) 2 false)) == true) ||
    ((((rankedSelect C (row j1) 3 false) && (rankedSelect C (row j2) 3 true)) == true) ||
    ((((rankedSelect C (row j1) 3 true) && (rankedSelect C (row j2) 3 false)) == true) || false)))))))) = true := by
  obtain ⟨g, s, p1, p2⟩ := hasOpposite C h.1 (row j1) (row j2) v hv1 (h.2 j1).1 (h.2 j2).1 ((h.2 j2).2 v hv2)
  fin_cases g <;> cases s <;> simp_all

theorem forbid1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (g0 : Fin 4) (s0 : Bool)
    (bad : 2 ^ (Finset.univ \ ({g0} : Finset (Fin 4))).card < (containing row v).card) :
    (((rankedBare C g0 s0 v) == false) || false) = true := by
  by_contra nope
  have b0 : bare C (order C g0) s0 v = true := by cases eq : rankedBare C g0 s0 v <;> simp_all [rankedBare]
  have bound := countOccurrences row C h.1 he rowDiff h.2 v
    (({g0} : Finset (Fin 4)).map (order C).toEmbedding) (by
      intro k hk; simp only [Finset.mem_map, Finset.mem_singleton, Equiv.toEmbedding_apply] at hk
      rcases hk with ⟨g, rfl, rfl⟩; exact ⟨_, b0⟩)
  rw [mapRemaining] at bound; omega

theorem forbid2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (g0 : Fin 4) (s0 : Bool) (g1 : Fin 4) (s1 : Bool)
    (bad : 2 ^ (Finset.univ \ ({g0, g1} : Finset (Fin 4))).card < (containing row v).card) :
    (((rankedBare C g0 s0 v) == false) || (((rankedBare C g1 s1 v) == false) || false)) = true := by
  by_contra nope
  have b0 : bare C (order C g0) s0 v = true := by cases eq : rankedBare C g0 s0 v <;> simp_all [rankedBare]
  have b1 : bare C (order C g1) s1 v = true := by cases eq : rankedBare C g1 s1 v <;> simp_all [rankedBare]
  have bound := countOccurrences row C h.1 he rowDiff h.2 v
    (({g0, g1} : Finset (Fin 4)).map (order C).toEmbedding) (by
      intro k hk; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply] at hk
      rcases hk with ⟨g, rfl | rfl, rfl⟩
      · exact ⟨_, b0⟩
      · exact ⟨_, b1⟩)
  rw [mapRemaining] at bound; omega

theorem forbid3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (g0 : Fin 4) (s0 : Bool) (g1 : Fin 4) (s1 : Bool) (g2 : Fin 4) (s2 : Bool)
    (bad : 2 ^ (Finset.univ \ ({g0, g1, g2} : Finset (Fin 4))).card < (containing row v).card) :
    (((rankedBare C g0 s0 v) == false) || (((rankedBare C g1 s1 v) == false) || (((rankedBare C g2 s2 v) == false) || false))) = true := by
  by_contra nope
  have b0 : bare C (order C g0) s0 v = true := by cases eq : rankedBare C g0 s0 v <;> simp_all [rankedBare]
  have b1 : bare C (order C g1) s1 v = true := by cases eq : rankedBare C g1 s1 v <;> simp_all [rankedBare]
  have b2 : bare C (order C g2) s2 v = true := by cases eq : rankedBare C g2 s2 v <;> simp_all [rankedBare]
  have bound := countOccurrences row C h.1 he rowDiff h.2 v
    (({g0, g1, g2} : Finset (Fin 4)).map (order C).toEmbedding) (by
      intro k hk; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply] at hk
      rcases hk with ⟨g, rfl | rfl | rfl, rfl⟩
      · exact ⟨_, b0⟩
      · exact ⟨_, b1⟩
      · exact ⟨_, b2⟩)
  rw [mapRemaining] at bound; omega

theorem forbid4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (g0 : Fin 4) (s0 : Bool) (g1 : Fin 4) (s1 : Bool) (g2 : Fin 4) (s2 : Bool) (g3 : Fin 4) (s3 : Bool)
    (bad : 2 ^ (Finset.univ \ ({g0, g1, g2, g3} : Finset (Fin 4))).card < (containing row v).card) :
    (((rankedBare C g0 s0 v) == false) || (((rankedBare C g1 s1 v) == false) || (((rankedBare C g2 s2 v) == false) || (((rankedBare C g3 s3 v) == false) || false)))) = true := by
  by_contra nope
  have b0 : bare C (order C g0) s0 v = true := by cases eq : rankedBare C g0 s0 v <;> simp_all [rankedBare]
  have b1 : bare C (order C g1) s1 v = true := by cases eq : rankedBare C g1 s1 v <;> simp_all [rankedBare]
  have b2 : bare C (order C g2) s2 v = true := by cases eq : rankedBare C g2 s2 v <;> simp_all [rankedBare]
  have b3 : bare C (order C g3) s3 v = true := by cases eq : rankedBare C g3 s3 v <;> simp_all [rankedBare]
  have bound := countOccurrences row C h.1 he rowDiff h.2 v
    (({g0, g1, g2, g3} : Finset (Fin 4)).map (order C).toEmbedding) (by
      intro k hk; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply] at hk
      rcases hk with ⟨g, rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨_, b0⟩
      · exact ⟨_, b1⟩
      · exact ⟨_, b2⟩
      · exact ⟨_, b3⟩)
  rw [mapRemaining] at bound; omega

theorem lexZero0 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    ((x == false) || ((y == true) || false)) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexZero1 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == false) || ((x == false) || false)) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexZero2 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == false) || ((y == true) || false)) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexZero3 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == true) || ((x == true) || ((y == false) || false))) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexNext0 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (a < b)) == true) || ((x == false) || ((y == true) || false))) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexNext1 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == false) || (((decide (a < b)) == true) || ((x == false) || false))) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexNext2 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == false) || (((decide (a < b)) == true) || ((y == true) || false))) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexNext3 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == true) || (((decide (a < b)) == false) || false)) = true := by cases x <;> cases y <;> simp_all <;> omega
theorem lexNext4 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2 * a + x.toNat ≤ 2 * b + y.toNat) :
    (((decide (2 * a + x.toNat < 2 * b + y.toNat)) == true) || ((x == true) || ((y == false) || false))) = true := by cases x <;> cases y <;> simp_all <;> omega

noncomputable def part0 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1))) else (if n < 4 then (rankedBare C 0 false 2) else (if n < 5 then (rankedBare C 0 false 3) else (rankedBare C 0 false 4)))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (if n < 8 then (rankedBare C 0 false 6) else (rankedBare C 0 false 7))) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (rankedBare C 0 true 3) else (if n < 14 then (rankedBare C 0 true 4) else (rankedBare C 0 true 5))) else (if n < 16 then (rankedBare C 0 true 6) else (if n < 17 then (rankedBare C 0 true 7) else (rankedBare C 1 false 0)))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 22 then (rankedBare C 1 false 4) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6))))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (rankedBare C 1 false 7) else (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1))) else (if n < 28 then (rankedBare C 1 true 2) else (if n < 29 then (rankedBare C 1 true 3) else (rankedBare C 1 true 4)))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (if n < 32 then (rankedBare C 1 true 6) else (rankedBare C 1 true 7))) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (if n < 38 then (rankedBare C 2 false 4) else (rankedBare C 2 false 5))) else (if n < 40 then (rankedBare C 2 false 6) else (if n < 41 then (rankedBare C 2 false 7) else (rankedBare C 2 true 0)))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (if n < 44 then (rankedBare C 2 true 2) else (rankedBare C 2 true 3))) else (if n < 46 then (rankedBare C 2 true 4) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6))))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (rankedBare C 2 true 7) else (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1))) else (if n < 52 then (rankedBare C 3 false 2) else (if n < 53 then (rankedBare C 3 false 3) else (rankedBare C 3 false 4)))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (if n < 56 then (rankedBare C 3 false 6) else (rankedBare C 3 false 7))) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (rankedBare C 3 true 3) else (if n < 62 then (rankedBare C 3 true 4) else (rankedBare C 3 true 5))) else (if n < 64 then (rankedBare C 3 true 6) else (if n < 65 then (rankedBare C 3 true 7) else (ltVal C 1 3)))) else (if n < 69 then (if n < 67 then (ltVal C 2 3) else (if n < 68 then (rankedWire C 0 1 false) else (rankedWire C 0 2 false))) else (if n < 70 then (rankedWire C 0 3 false) else (if n < 71 then (rankedWire C 0 1 true) else (rankedWire C 0 2 true))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedWire C 0 3 true) else (if n < 74 then (rankedWire C 1 0 false) else (rankedWire C 1 2 false))) else (if n < 76 then (rankedWire C 1 3 false) else (if n < 77 then (rankedWire C 1 0 true) else (rankedWire C 1 2 true)))) else (if n < 81 then (if n < 79 then (rankedWire C 1 3 true) else (if n < 80 then (rankedWire C 2 0 false) else (rankedWire C 2 1 false))) else (if n < 82 then (rankedWire C 2 3 false) else (if n < 83 then (rankedWire C 2 0 true) else (rankedWire C 2 1 true))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedWire C 2 3 true) else (if n < 86 then (rankedWire C 3 1 false) else (rankedWire C 3 2 false))) else (if n < 88 then (rankedWire C 3 0 true) else (if n < 89 then (rankedWire C 3 1 true) else (rankedWire C 3 2 true)))) else (if n < 93 then (if n < 91 then (rankedTap C 0) else (if n < 92 then (rankedTap C 1) else (rankedTap C 2))) else (if n < 94 then (rankedTap C 3) else (if n < 95 then (rankedReach C (row 0) 0) else (rankedReach C (row 0) 1))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedReach C (row 0) 2) else (if n < 98 then (rankedReach C (row 0) 3) else (rankedReach C (row 1) 1))) else (if n < 100 then (rankedReach C (row 1) 2) else (if n < 101 then (rankedReach C (row 1) 3) else (rankedReach C (row 2) 0)))) else (if n < 105 then (if n < 103 then (rankedReach C (row 2) 1) else (if n < 104 then (rankedReach C (row 2) 2) else (rankedReach C (row 2) 3))) else (if n < 106 then (rankedReach C (row 3) 0) else (if n < 107 then (rankedReach C (row 3) 1) else (rankedReach C (row 4) 0))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedReach C (row 4) 1) else (if n < 110 then (rankedReach C (row 4) 2) else (rankedReach C (row 4) 3))) else (if n < 112 then (rankedReach C (row 5) 1) else (if n < 113 then (rankedReach C (row 5) 2) else (rankedReach C (row 5) 3)))) else (if n < 117 then (if n < 115 then (rankedReach C (row 6) 1) else (if n < 116 then (rankedReach C (row 6) 3) else (rankedReach C (row 7) 1))) else (if n < 118 then (rankedReach C (row 7) 2) else (if n < 119 then (rankedReach C (row 7) 3) else (rankedReach C (row 8) 2))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedReach C (row 8) 3) else (if n < 122 then (rankedSelect C (row 0) 0 false) else (rankedSelect C (row 0) 0 true))) else (if n < 124 then (rankedSelect C (row 0) 1 false) else (if n < 125 then (rankedSelect C (row 0) 1 true) else (rankedSelect C (row 0) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 0) 2 true) else (if n < 128 then (rankedSelect C (row 0) 3 false) else (rankedSelect C (row 0) 3 true))) else (if n < 130 then (rankedSelect C (row 1) 0 false) else (if n < 131 then (rankedSelect C (row 1) 0 true) else (rankedSelect C (row 1) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 1) 1 true) else (if n < 134 then (rankedSelect C (row 1) 2 false) else (rankedSelect C (row 1) 2 true))) else (if n < 136 then (rankedSelect C (row 1) 3 false) else (if n < 137 then (rankedSelect C (row 1) 3 true) else (rankedSelect C (row 2) 0 false)))) else (if n < 141 then (if n < 139 then (rankedSelect C (row 2) 0 true) else (if n < 140 then (rankedSelect C (row 2) 1 false) else (rankedSelect C (row 2) 1 true))) else (if n < 142 then (rankedSelect C (row 2) 2 false) else (if n < 143 then (rankedSelect C (row 2) 2 true) else (rankedSelect C (row 2) 3 false))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then (rankedSelect C (row 2) 3 true) else (if n < 146 then (rankedSelect C (row 3) 0 false) else (rankedSelect C (row 3) 0 true))) else (if n < 148 then (rankedSelect C (row 3) 1 false) else (if n < 149 then (rankedSelect C (row 3) 1 true) else (rankedSelect C (row 3) 2 false)))) else (if n < 153 then (if n < 151 then (rankedSelect C (row 3) 2 true) else (if n < 152 then (rankedSelect C (row 3) 3 false) else (rankedSelect C (row 3) 3 true))) else (if n < 154 then (rankedSelect C (row 4) 0 false) else (if n < 155 then (rankedSelect C (row 4) 0 true) else (rankedSelect C (row 4) 1 false))))) else (if n < 162 then (if n < 159 then (if n < 157 then (rankedSelect C (row 4) 1 true) else (if n < 158 then (rankedSelect C (row 4) 2 false) else (rankedSelect C (row 4) 2 true))) else (if n < 160 then (rankedSelect C (row 4) 3 false) else (if n < 161 then (rankedSelect C (row 4) 3 true) else (rankedSelect C (row 5) 0 false)))) else (if n < 165 then (if n < 163 then (rankedSelect C (row 5) 0 true) else (if n < 164 then (rankedSelect C (row 5) 1 false) else (rankedSelect C (row 5) 1 true))) else (if n < 166 then (rankedSelect C (row 5) 2 false) else (if n < 167 then (rankedSelect C (row 5) 2 true) else (rankedSelect C (row 5) 3 false))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then (rankedSelect C (row 5) 3 true) else (if n < 170 then (rankedSelect C (row 6) 0 false) else (rankedSelect C (row 6) 0 true))) else (if n < 172 then (rankedSelect C (row 6) 1 false) else (if n < 173 then (rankedSelect C (row 6) 1 true) else (rankedSelect C (row 6) 2 false)))) else (if n < 177 then (if n < 175 then (rankedSelect C (row 6) 2 true) else (if n < 176 then (rankedSelect C (row 6) 3 false) else (rankedSelect C (row 6) 3 true))) else (if n < 178 then (rankedSelect C (row 7) 0 false) else (if n < 179 then (rankedSelect C (row 7) 0 true) else (rankedSelect C (row 7) 1 false))))) else (if n < 186 then (if n < 183 then (if n < 181 then (rankedSelect C (row 7) 1 true) else (if n < 182 then (rankedSelect C (row 7) 2 false) else (rankedSelect C (row 7) 2 true))) else (if n < 184 then (rankedSelect C (row 7) 3 false) else (if n < 185 then (rankedSelect C (row 7) 3 true) else (rankedSelect C (row 8) 0 false)))) else (if n < 189 then (if n < 187 then (rankedSelect C (row 8) 0 true) else (if n < 188 then (rankedSelect C (row 8) 1 false) else (rankedSelect C (row 8) 1 true))) else (if n < 190 then (rankedSelect C (row 8) 2 false) else (if n < 191 then (rankedSelect C (row 8) 2 true) else (rankedSelect C (row 8) 3 false))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then (rankedSelect C (row 8) 3 true) else (if n < 194 then (lessPrefix C 0 1 1) else (lessPrefix C 0 1 2))) else (if n < 196 then (lessPrefix C 0 1 3) else (if n < 197 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))) else (if n < 201 then (if n < 199 then (lessPrefix C 0 1 6) else (if n < 200 then (lessPrefix C 0 1 7) else (lessPrefix C 1 2 1))) else (if n < 202 then (lessPrefix C 1 2 2) else (if n < 203 then (lessPrefix C 1 2 3) else (lessPrefix C 2 3 1))))) else (if n < 210 then (if n < 207 then (if n < 205 then (lessPrefix C 2 3 2) else (if n < 206 then (lessPrefix C 2 3 3) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 1 false)))) else (if n < 208 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 1 true)) else (if n < 209 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 1 true))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 1 false)) else (if n < 212 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 3 false)))) else (if n < 214 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 3 true)) else (if n < 215 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 3 true)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 3 false)) else (if n < 218 then ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 2 false)))) else (if n < 220 then ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 2 true)) else (if n < 221 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 2 false)) else ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 2 true))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 2 false)) else (if n < 224 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 2 true)) else ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 3 false)))) else (if n < 226 then ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 3 true)) else (if n < 227 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 3 true)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 3 false)) else (if n < 230 then ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 1 false)))) else (if n < 232 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 1 true)) else (if n < 233 then ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 1 true))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 3 false) && (rankedWire C 3 1 false)) else (if n < 236 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 2 false)))) else (if n < 238 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 2 true)) else (if n < 239 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 2 false)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 2 true)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 false) && (rankedWire C 3 2 false)) else (if n < 242 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 2 true)) else ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 3 false)))) else (if n < 244 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 3 true)) else (if n < 245 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 3 true))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 3 false)) else (if n < 248 then ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 0 false)))) else (if n < 250 then ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 0 true)) else (if n < 251 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 0 false)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 0 true)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 3) 3 false) && (rankedWire C 3 0 false)) else (if n < 254 then ((rankedSelect C (row 3) 3 true) && (rankedWire C 3 0 true)) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 1 false)))) else (if n < 256 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 1 true)) else (if n < 257 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 1 true))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 3) 3 false) && (rankedWire C 3 1 false)) else (if n < 260 then ((rankedSelect C (row 3) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 2 false)))) else (if n < 262 then ((rankedSelect C (row 4) 0 true) && (rankedWire C 0 2 true)) else (if n < 263 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 2 false)) else ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 2 true)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 4) 3 false) && (rankedWire C 3 2 false)) else (if n < 266 then ((rankedSelect C (row 4) 3 true) && (rankedWire C 3 2 true)) else ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 3 false)))) else (if n < 268 then ((rankedSelect C (row 4) 0 true) && (rankedWire C 0 3 true)) else (if n < 269 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 3 true))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 4) 2 false) && (rankedWire C 2 3 false)) else (if n < 272 then ((rankedSelect C (row 4) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 1 false)))) else (if n < 274 then ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 1 true)) else (if n < 275 then ((rankedSelect C (row 5) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 5) 2 true) && (rankedWire C 2 1 true)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 5) 3 false) && (rankedWire C 3 1 false)) else (if n < 278 then ((rankedSelect C (row 5) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 2 false)))) else (if n < 280 then ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 2 true)) else (if n < 281 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 2 false)) else ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 2 true))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 5) 3 false) && (rankedWire C 3 2 false)) else (if n < 284 then ((rankedSelect C (row 5) 3 true) && (rankedWire C 3 2 true)) else ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 3 false)))) else (if n < 286 then ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 3 true)) else (if n < 287 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 3 true)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 5) 2 false) && (rankedWire C 2 3 false)) else (if n < 290 then ((rankedSelect C (row 5) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 1 false)))) else (if n < 292 then ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 1 true)) else (if n < 293 then ((rankedSelect C (row 6) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 1 true))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 6) 3 false) && (rankedWire C 3 1 false)) else (if n < 296 then ((rankedSelect C (row 6) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 3 false)))) else (if n < 298 then ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 3 true)) else (if n < 299 then ((rankedSelect C (row 6) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 3 true)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 6) 2 false) && (rankedWire C 2 3 false)) else (if n < 302 then ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 1 false)))) else (if n < 304 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 1 true)) else (if n < 305 then ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 1 false)) else ((rankedSelect C (row 7) 2 true) && (rankedWire C 2 1 true))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 1 false)) else (if n < 308 then ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 1 true)) else ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 2 false)))) else (if n < 310 then ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 2 true)) else (if n < 311 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 2 false)) else ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 2 true)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 8) 3 false) && (rankedWire C 3 2 false)) else (if n < 314 then ((rankedSelect C (row 8) 3 true) && (rankedWire C 3 2 true)) else ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 3 false)))) else (if n < 316 then ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 3 true)) else (if n < 317 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 3 false)) else ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 3 true))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 8) 2 false) && (rankedWire C 2 3 false)) else (if n < 320 then ((rankedSelect C (row 8) 2 true) && (rankedWire C 2 3 true)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 2)))) else (if n < 322 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 2)) else (if n < 323 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 2)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 2)) else (if n < 326 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 2)))) else (if n < 328 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2)) else (if n < 329 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 4))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 4)) else (if n < 332 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 4)))) else (if n < 334 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 4)) else (if n < 335 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 4)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5)) else (if n < 338 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)))) else (if n < 340 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)) else (if n < 341 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)) else (if n < 344 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)))) else (if n < 346 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)) else (if n < 347 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6)) else (if n < 350 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)))) else (if n < 352 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else (if n < 353 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 7))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 7)) else (if n < 356 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 7)))) else (if n < 358 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 7)) else (if n < 359 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 7)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 0)) else (if n < 362 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 0)))) else (if n < 364 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 0)) else (if n < 365 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 0))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 0)) else (if n < 368 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 1)))) else (if n < 370 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 1)) else (if n < 371 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 1)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 1)) else (if n < 374 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 1)))) else (if n < 376 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 1)) else (if n < 377 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)) else (if n < 380 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)))) else (if n < 382 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)) else (if n < 383 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5)) else (if n < 386 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)))) else (if n < 388 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)) else (if n < 389 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)) else (if n < 392 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)))) else (if n < 394 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)) else (if n < 395 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6)) else (if n < 398 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)))) else (if n < 400 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)) else (if n < 401 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 0))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 0)) else (if n < 404 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 0)))) else (if n < 406 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 0)) else (if n < 407 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 0)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 1)) else (if n < 410 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 1)))) else (if n < 412 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 1)) else (if n < 413 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 1))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 1)) else (if n < 416 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 2)))) else (if n < 418 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 2)) else (if n < 419 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 2)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 2)) else (if n < 422 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 2)))) else (if n < 424 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 2)) else (if n < 425 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)) else (if n < 428 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5)))) else (if n < 430 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)) else (if n < 431 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 6)) else (if n < 434 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 6)))) else (if n < 436 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 6)) else (if n < 437 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 6))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 6)) else (if n < 440 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 0)))) else (if n < 442 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 0)) else (if n < 443 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 0)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 0)) else (if n < 446 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 0)))) else (if n < 448 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 0)) else (if n < 449 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 1))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 1)) else (if n < 452 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 1)))) else (if n < 454 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 1)) else (if n < 455 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 1)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3)) else (if n < 458 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)))) else (if n < 460 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)) else (if n < 461 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3))))) else (if n < 465 then (if n < 463 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)) else (if n < 464 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4)))) else (if n < 466 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)) else (if n < 467 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4)) else (if n < 470 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)))) else (if n < 472 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)) else (if n < 473 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6)) else (if n < 476 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)))) else (if n < 478 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)) else (if n < 479 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1)) else (if n < 482 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)))) else (if n < 484 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)) else (if n < 485 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)) else (if n < 488 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 2)))) else (if n < 490 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 2)) else (if n < 491 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 2)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 2)) else (if n < 494 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 2)))) else (if n < 496 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 2)) else (if n < 497 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)) else (if n < 500 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4)))) else (if n < 502 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)) else (if n < 503 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else (if n < 506 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)))) else (if n < 508 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else (if n < 509 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else (if n < 512 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 2)))) else (if n < 514 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 2)) else (if n < 515 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 2)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 2)) else (if n < 518 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 2)))) else (if n < 520 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 2)) else (if n < 521 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)) else (if n < 524 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3)))) else (if n < 526 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)) else (if n < 527 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 4)) else (if n < 530 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 4)))) else (if n < 532 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 4)) else (if n < 533 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 4))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 4)) else (if n < 536 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5)))) else (if n < 538 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 7)) else (if n < 539 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 7)) else (if n < 542 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 7)))) else (if n < 544 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 7)) else (if n < 545 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)) else (if n < 548 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)))) else (if n < 550 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0)) else (if n < 551 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)) else (if n < 554 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 1)))) else (if n < 556 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 1)) else (if n < 557 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 1))))) else (if n < 561 then (if n < 559 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 1)) else (if n < 560 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 1)))) else (if n < 562 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else (if n < 563 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else (if n < 566 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)))) else (if n < 568 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else (if n < 569 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 3))))) else (if n < 573 then (if n < 571 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 3)) else (if n < 572 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 3)))) else (if n < 574 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 3)) else (if n < 575 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 3)) else (if n < 578 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 5)))) else (if n < 580 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 5)) else (if n < 581 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 5))))) else (if n < 585 then (if n < 583 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 5)) else (if n < 584 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 5)))) else (if n < 586 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 2)) else (if n < 587 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 594 then (if n < 591 then (if n < 589 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 2)) else (if n < 590 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 2)))) else (if n < 592 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 2)) else (if n < 593 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3))))) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)) else (if n < 596 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)))) else (if n < 598 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3)) else (if n < 599 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)) else (if n < 602 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)))) else (if n < 604 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)) else (if n < 605 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)) else (if n < 608 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4)))) else (if n < 610 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else (if n < 611 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 618 then (if n < 615 then (if n < 613 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)) else (if n < 614 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)))) else (if n < 616 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)) else (if n < 617 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0))))) else (if n < 621 then (if n < 619 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)) else (if n < 620 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)))) else (if n < 622 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0)) else (if n < 623 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 636 then (if n < 630 then (if n < 627 then (if n < 625 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)) else (if n < 626 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)))) else (if n < 628 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)) else (if n < 629 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3))))) else (if n < 633 then (if n < 631 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)) else (if n < 632 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)))) else (if n < 634 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 6)) else (if n < 635 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 642 then (if n < 639 then (if n < 637 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 6)) else (if n < 638 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 6)))) else (if n < 640 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 6)) else (if n < 641 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true))))) else (if n < 645 then (if n < 643 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)) else (if n < 644 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)))) else (if n < 646 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true)) else (if n < 647 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)))))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 660 then (if n < 654 then (if n < 651 then (if n < 649 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)) else (if n < 650 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)))) else (if n < 652 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)) else (if n < 653 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)) else (if n < 656 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)))) else (if n < 658 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 659 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 662 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 664 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 665 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 668 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 670 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 671 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 684 then (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 674 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 676 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 677 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 680 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 682 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 683 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 690 then (if n < 687 then (if n < 685 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 686 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 688 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 689 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 693 then (if n < 691 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 692 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 694 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 695 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 708 then (if n < 702 then (if n < 699 then (if n < 697 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 698 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)))) else (if n < 700 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)) else (if n < 701 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)) else (if n < 704 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)))) else (if n < 706 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else (if n < 707 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else (if n < 710 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)))) else (if n < 712 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else (if n < 713 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 716 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 718 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 719 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 732 then (if n < 726 then (if n < 723 then (if n < 721 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 722 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 724 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 725 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 729 then (if n < 727 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 728 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 730 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 731 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 734 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 736 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 737 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 740 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 742 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 743 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 756 then (if n < 750 then (if n < 747 then (if n < 745 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 746 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 748 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 749 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 753 then (if n < 751 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 752 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 754 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 755 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 762 then (if n < 759 then (if n < 757 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 758 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 760 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 761 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 765 then (if n < 763 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 764 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 766 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 767 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 780 then (if n < 774 then (if n < 771 then (if n < 769 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 770 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 772 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 773 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 777 then (if n < 775 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 776 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 778 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 779 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 786 then (if n < 783 then (if n < 781 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 782 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 784 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 785 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true))))) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)) else (if n < 788 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)))) else (if n < 790 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true)) else (if n < 791 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 804 then (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)) else (if n < 794 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 796 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 797 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 801 then (if n < 799 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 800 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 802 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 803 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 810 then (if n < 807 then (if n < 805 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 806 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 808 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 809 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 813 then (if n < 811 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 812 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 814 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 815 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 828 then (if n < 822 then (if n < 819 then (if n < 817 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 818 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 820 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 821 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 825 then (if n < 823 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 824 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 826 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 827 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 834 then (if n < 831 then (if n < 829 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 830 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 832 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 833 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 837 then (if n < 835 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 836 then ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 838 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 839 then ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool := ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 8) 3 false))
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool := (if n < 432 then (if n < 216 then (if n < 96 then (if n < 48 then (if n < 24 then part0 C n else part1 C n) else (if n < 72 then part2 C n else part3 C n)) else (if n < 144 then (if n < 120 then part4 C n else part5 C n) else (if n < 168 then part6 C n else (if n < 192 then part7 C n else part8 C n)))) else (if n < 312 then (if n < 264 then (if n < 240 then part9 C n else part10 C n) else (if n < 288 then part11 C n else part12 C n)) else (if n < 360 then (if n < 336 then part13 C n else part14 C n) else (if n < 384 then part15 C n else (if n < 408 then part16 C n else part17 C n))))) else (if n < 648 then (if n < 528 then (if n < 480 then (if n < 456 then part18 C n else part19 C n) else (if n < 504 then part20 C n else part21 C n)) else (if n < 576 then (if n < 552 then part22 C n else part23 C n) else (if n < 600 then part24 C n else (if n < 624 then part25 C n else part26 C n)))) else (if n < 744 then (if n < 696 then (if n < 672 then part27 C n else part28 C n) else (if n < 720 then part29 C n else part30 C n)) else (if n < 792 then (if n < 768 then part31 C n else part32 C n) else (if n < 816 then part33 C n else (if n < 840 then part34 C n else part35 C n))))))
theorem satBlock0 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (wireLtNeg C 1 3 false),
    toClause (wireLtNeg C 1 3 true),
    toClause (wireLtNeg C 2 3 false),
    toClause (wireLtNeg C 2 3 true),
    toClause (wireLtPos C 3 1 false),
    toClause (wireLtPos C 3 2 false),
    toClause (wireLtPos C 3 1 true),
    toClause (wireLtPos C 3 2 true),
    toClause (firstOff C 0 hc),
    toClause (firstOff C 1 hc),
    toClause (firstOff C 2 hc),
    toClause (firstOff C 3 hc),
    toClause (reachOr C (row 0) 0),
    toClause (tapReach C (row 0) 0),
    toClause (followCl C (row 0) 0 1 false),
    toClause (followCl C (row 0) 0 2 false)⟩
theorem satBlock1 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (followCl C (row 0) 0 3 false),
    toClause (reachOr C (row 0) 1),
    toClause (selReach C (row 0) 1 false),
    toClause (tapReach C (row 0) 1),
    toClause (followCl C (row 0) 1 0 false),
    toClause (followCl C (row 0) 1 2 false),
    toClause (followCl C (row 0) 1 3 false),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 0) 1 0 2 3 (by decide)),
    toClause (reachOr C (row 0) 2),
    toClause (selReach C (row 0) 2 false)⟩
theorem satBlock2 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (tapReach C (row 0) 2),
    toClause (followCl C (row 0) 2 1 false),
    toClause (followCl C (row 0) 2 3 false),
    toClause (reachOr C (row 0) 3),
    toClause (selReach C (row 0) 3 false),
    toClause (tapReach C (row 0) 3),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 0) 3 0 1 2 (by decide)),
    toClause (excludeSide C (row 1) 0)⟩
theorem satBlock3 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (followCl C (row 1) 0 1 true),
    toClause (reachOr C (row 1) 1),
    toClause (selReach C (row 1) 1 false),
    toClause (selReach C (row 1) 1 true),
    toClause (excludeSide C (row 1) 1),
    toClause (tapReach C (row 1) 1),
    toClause (selReach C (row 1) 2 false),
    toClause (selReach C (row 1) 2 true),
    toClause (excludeSide C (row 1) 2),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock4 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (fromParentCl C (row 1) 2 0 1 3 (by decide)),
    toClause (selReach C (row 1) 3 false),
    toClause (excludeSide C (row 1) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 1) 3 0 1 2 (by decide)),
    toClause (reachOr C (row 2) 0),
    toClause (excludeSide C (row 2) 0),
    toClause (reachOr C (row 2) 1),
    toClause (selReach C (row 2) 1 true),
    toClause (excludeSide C (row 2) 1)⟩
theorem satBlock5 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 2) 1 0 2 3 (by decide)),
    toClause (selReach C (row 2) 2 false),
    toClause (excludeSide C (row 2) 2),
    toClause (followCl C (row 2) 2 0 false),
    toClause (followCl C (row 2) 2 0 true),
    toClause (followCl C (row 2) 2 1 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock6 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 2) 2 0 1 3 (by decide)),
    toClause (selReach C (row 2) 3 false),
    toClause (selReach C (row 2) 3 true),
    toClause (excludeSide C (row 2) 3),
    toClause (followCl C (row 2) 3 0 true),
    toClause (followCl C (row 2) 3 1 true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock7 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 2) 3 0 1 2 (by decide)),
    toClause (selReach C (row 3) 0 false),
    toClause (selReach C (row 3) 0 true),
    toClause (excludeSide C (row 3) 0),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock8 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (fromParentCl C (row 3) 0 1 2 3 (by decide)),
    toClause (reachOr C (row 3) 1),
    toClause (selReach C (row 3) 1 false),
    toClause (selReach C (row 3) 1 true),
    toClause (excludeSide C (row 3) 1),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 3) 1 0 2 3 (by decide)),
    toClause (excludeSide C (row 3) 2)⟩
theorem satBlock9 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (excludeSide C (row 3) 3),
    toClause (followCl C (row 3) 3 1 true),
    toClause (reachOr C (row 4) 0),
    toClause (excludeSide C (row 4) 0),
    toClause (followCl C (row 4) 0 1 true),
    toClause (followCl C (row 4) 0 2 true),
    toClause (followCl C (row 4) 0 3 true),
    toClause (reachOr C (row 4) 1),
    toClause (excludeSide C (row 4) 1),
    toClause (tapReach C (row 4) 1),
    toClause (followCl C (row 4) 1 0 true),
    toClause (followCl C (row 4) 1 2 true),
    toClause (followCl C (row 4) 1 3 true),
    toClause (reachOr C (row 4) 2),
    toClause (selReach C (row 4) 2 false),
    toClause (selReach C (row 4) 2 true)⟩
theorem satBlock10 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (excludeSide C (row 4) 2),
    toClause (followCl C (row 4) 2 1 false),
    toClause (followCl C (row 4) 2 3 false),
    toClause (followCl C (row 4) 2 1 true),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 4) 2 0 1 3 (by decide))⟩
theorem satBlock11 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (reachOr C (row 4) 3),
    toClause (selReach C (row 4) 3 false),
    toClause (selReach C (row 4) 3 true),
    toClause (excludeSide C (row 4) 3),
    toClause (followCl C (row 4) 3 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock12 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (fromParentCl C (row 4) 3 0 1 2 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (followCl C (row 5) 0 2 false),
    toClause (followCl C (row 5) 0 3 false),
    toClause (followCl C (row 5) 0 2 true),
    toClause (followCl C (row 5) 0 3 true),
    toClause (selReach C (row 5) 1 false),
    toClause (excludeSide C (row 5) 1),
    toClause (followCl C (row 5) 1 2 false),
    toClause (followCl C (row 5) 1 3 false),
    toClause (followCl C (row 5) 1 2 true),
    toClause (followCl C (row 5) 1 3 true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock13 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 5) 1 0 2 3 (by decide)),
    toClause (reachOr C (row 5) 2),
    toClause (selReach C (row 5) 2 false),
    toClause (selReach C (row 5) 2 true),
    toClause (tapReach C (row 5) 2),
    toClause (followCl C (row 5) 2 3 false),
    toClause (followCl C (row 5) 2 3 true),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock14 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 5) 2 0 1 3 (by decide)),
    toClause (reachOr C (row 5) 3),
    toClause (selReach C (row 5) 3 true),
    toClause (tapReach C (row 5) 3),
    toClause (followCl C (row 5) 3 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 5) 3 0 1 2 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (selReach C (row 6) 1 false)⟩
theorem satBlock15 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (selReach C (row 6) 1 true),
    toClause (excludeSide C (row 6) 1),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 6) 1 0 2 3 (by decide)),
    toClause (excludeSide C (row 6) 2),
    toClause (selReach C (row 6) 3 true),
    toClause (excludeSide C (row 6) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock16 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 6) 3 0 1 2 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (followCl C (row 7) 0 2 false),
    toClause (followCl C (row 7) 0 3 false),
    toClause (followCl C (row 7) 0 2 true),
    toClause (followCl C (row 7) 0 3 true),
    toClause (selReach C (row 7) 1 true),
    toClause (excludeSide C (row 7) 1),
    toClause (followCl C (row 7) 1 2 false),
    toClause (followCl C (row 7) 1 3 false),
    toClause (followCl C (row 7) 1 2 true),
    toClause (followCl C (row 7) 1 3 true),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock17 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (fromParentCl C (row 7) 1 0 2 3 (by decide)),
    toClause (reachOr C (row 7) 2),
    toClause (selReach C (row 7) 2 false),
    toClause (selReach C (row 7) 2 true),
    toClause (excludeSide C (row 7) 2),
    toClause (tapReach C (row 7) 2),
    toClause (followCl C (row 7) 2 3 false),
    toClause (followCl C (row 7) 2 3 true),
    toClause (reachOr C (row 7) 3),
    toClause (selReach C (row 7) 3 true),
    toClause (excludeSide C (row 7) 3),
    toClause (tapReach C (row 7) 3)⟩
theorem satBlock18 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (followCl C (row 7) 3 2 false),
    toClause (followCl C (row 7) 3 2 true),
    toClause (excludeSide C (row 8) 0),
    toClause (followCl C (row 8) 0 2 false),
    toClause (followCl C (row 8) 0 2 true),
    toClause (excludeSide C (row 8) 1),
    toClause (followCl C (row 8) 1 2 true),
    toClause (reachOr C (row 8) 2),
    toClause (selReach C (row 8) 2 false),
    toClause (selReach C (row 8) 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock19 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 8) 2 0 1 3 (by decide)),
    toClause (reachOr C (row 8) 3),
    toClause (selReach C (row 8) 3 false),
    toClause (selReach C (row 8) 3 true),
    toClause (excludeSide C (row 8) 3),
    toClause (followCl C (row 8) 3 2 false),
    toClause (followCl C (row 8) 3 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (fromParentCl C (row 8) 3 0 1 2 (by decide)),
    toClause (away C h 0 0 false 0 (by decide)),
    toClause (away C h 0 2 false 0 (by decide)),
    toClause (away C h 0 3 false 0 (by decide)),
    toClause (away C h 0 0 false 1 (by decide)),
    toClause (away C h 0 1 false 1 (by decide)),
    toClause (away C h 0 2 false 1 (by decide)),
    toClause (away C h 0 3 false 1 (by decide)),
    toClause (away C h 0 0 false 3 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 0 1 false 3 (by decide)),
    toClause (away C h 0 2 false 3 (by decide)),
    toClause (away C h 1 0 false 2 (by decide)),
    toClause (away C h 1 0 true 2 (by decide)),
    toClause (away C h 1 1 false 2 (by decide)),
    toClause (away C h 1 1 true 2 (by decide)),
    toClause (away C h 1 2 false 2 (by decide)),
    toClause (away C h 1 2 true 2 (by decide)),
    toClause (away C h 1 3 false 2 (by decide)),
    toClause (away C h 1 0 false 4 (by decide)),
    toClause (away C h 1 0 true 4 (by decide)),
    toClause (away C h 1 1 false 4 (by decide)),
    toClause (away C h 1 1 true 4 (by decide)),
    toClause (away C h 1 2 false 4 (by decide)),
    toClause (away C h 1 2 true 4 (by decide)),
    toClause (away C h 1 3 false 4 (by decide))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 2 0 false 3 (by decide)),
    toClause (away C h 2 0 true 3 (by decide)),
    toClause (away C h 2 1 false 3 (by decide)),
    toClause (away C h 2 1 true 3 (by decide)),
    toClause (away C h 2 2 false 3 (by decide)),
    toClause (away C h 2 2 true 3 (by decide)),
    toClause (away C h 2 3 false 3 (by decide)),
    toClause (away C h 2 3 true 3 (by decide)),
    toClause (away C h 2 0 false 4 (by decide)),
    toClause (away C h 2 0 true 4 (by decide)),
    toClause (away C h 2 1 false 4 (by decide)),
    toClause (away C h 2 1 true 4 (by decide)),
    toClause (away C h 2 3 true 4 (by decide)),
    toClause (away C h 3 0 false 2 (by decide)),
    toClause (away C h 3 0 true 2 (by decide)),
    toClause (away C h 3 1 false 2 (by decide))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 2 false 2 (by decide)),
    toClause (away C h 3 2 true 2 (by decide)),
    toClause (away C h 3 0 false 5 (by decide)),
    toClause (away C h 3 0 true 5 (by decide)),
    toClause (away C h 3 1 false 5 (by decide)),
    toClause (away C h 3 1 true 5 (by decide)),
    toClause (away C h 3 2 false 5 (by decide)),
    toClause (away C h 3 2 true 5 (by decide)),
    toClause (away C h 3 3 false 5 (by decide)),
    toClause (away C h 3 3 true 5 (by decide)),
    toClause (away C h 4 1 true 0 (by decide)),
    toClause (away C h 4 2 false 0 (by decide)),
    toClause (away C h 4 2 true 0 (by decide)),
    toClause (away C h 4 3 false 0 (by decide)),
    toClause (away C h 4 3 true 0 (by decide))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 4 0 false 3 (by decide)),
    toClause (away C h 4 0 true 3 (by decide)),
    toClause (away C h 4 1 false 3 (by decide)),
    toClause (away C h 4 1 true 3 (by decide)),
    toClause (away C h 4 2 false 3 (by decide)),
    toClause (away C h 4 2 true 3 (by decide)),
    toClause (away C h 4 3 false 3 (by decide)),
    toClause (away C h 4 3 true 3 (by decide)),
    toClause (away C h 4 0 false 5 (by decide)),
    toClause (away C h 4 0 true 5 (by decide)),
    toClause (away C h 4 1 true 5 (by decide)),
    toClause (away C h 4 2 false 5 (by decide)),
    toClause (away C h 4 2 true 5 (by decide)),
    toClause (away C h 4 3 false 5 (by decide)),
    toClause (away C h 4 3 true 5 (by decide)),
    toClause (away C h 5 0 true 0 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 5 1 false 0 (by decide)),
    toClause (away C h 5 1 true 0 (by decide)),
    toClause (away C h 5 2 false 0 (by decide)),
    toClause (away C h 5 2 true 0 (by decide)),
    toClause (away C h 5 3 false 0 (by decide)),
    toClause (away C h 5 3 true 0 (by decide)),
    toClause (away C h 5 1 false 1 (by decide)),
    toClause (away C h 5 1 true 1 (by decide)),
    toClause (away C h 5 2 false 1 (by decide)),
    toClause (away C h 5 2 true 1 (by decide)),
    toClause (away C h 5 3 false 1 (by decide)),
    toClause (away C h 5 3 true 1 (by decide)),
    toClause (away C h 5 0 false 6 (by decide)),
    toClause (away C h 5 0 true 6 (by decide)),
    toClause (away C h 5 1 false 6 (by decide)),
    toClause (away C h 5 1 true 6 (by decide))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 5 2 true 6 (by decide)),
    toClause (away C h 5 3 false 6 (by decide)),
    toClause (away C h 5 3 true 6 (by decide)),
    toClause (away C h 6 0 false 4 (by decide)),
    toClause (away C h 6 0 true 4 (by decide)),
    toClause (away C h 6 1 false 4 (by decide)),
    toClause (away C h 6 1 true 4 (by decide)),
    toClause (away C h 6 2 false 4 (by decide)),
    toClause (away C h 6 2 true 4 (by decide)),
    toClause (away C h 6 3 false 4 (by decide)),
    toClause (away C h 6 3 true 4 (by decide)),
    toClause (away C h 6 0 false 6 (by decide)),
    toClause (away C h 6 0 true 6 (by decide)),
    toClause (away C h 6 1 false 6 (by decide)),
    toClause (away C h 6 1 true 6 (by decide)),
    toClause (away C h 6 2 false 6 (by decide))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 6 2 true 6 (by decide)),
    toClause (away C h 6 3 false 6 (by decide)),
    toClause (away C h 6 3 true 6 (by decide)),
    toClause (away C h 7 0 true 0 (by decide)),
    toClause (away C h 7 1 false 0 (by decide)),
    toClause (away C h 7 1 true 0 (by decide)),
    toClause (away C h 7 2 false 0 (by decide)),
    toClause (away C h 7 2 true 0 (by decide)),
    toClause (away C h 7 3 false 0 (by decide)),
    toClause (away C h 7 3 true 0 (by decide)),
    toClause (away C h 7 1 false 1 (by decide)),
    toClause (away C h 7 1 true 1 (by decide)),
    toClause (away C h 7 2 false 1 (by decide)),
    toClause (away C h 7 2 true 1 (by decide)),
    toClause (away C h 7 3 false 1 (by decide)),
    toClause (away C h 7 3 true 1 (by decide))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 7 0 false 7 (by decide)),
    toClause (away C h 7 0 true 7 (by decide)),
    toClause (away C h 7 1 false 7 (by decide)),
    toClause (away C h 7 1 true 7 (by decide)),
    toClause (away C h 7 2 false 7 (by decide)),
    toClause (away C h 7 2 true 7 (by decide)),
    toClause (away C h 7 3 false 7 (by decide)),
    toClause (away C h 8 2 false 1 (by decide)),
    toClause (away C h 8 2 true 1 (by decide)),
    toClause (away C h 8 3 false 1 (by decide)),
    toClause (away C h 8 3 true 1 (by decide)),
    toClause (away C h 8 0 false 2 (by decide)),
    toClause (away C h 8 0 true 2 (by decide)),
    toClause (away C h 8 1 false 2 (by decide)),
    toClause (away C h 8 1 true 2 (by decide)),
    toClause (away C h 8 2 false 2 (by decide))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (away C h 8 2 true 2 (by decide)),
    toClause (away C h 8 3 false 2 (by decide)),
    toClause (away C h 8 3 true 2 (by decide)),
    toClause (away C h 8 0 false 7 (by decide)),
    toClause (away C h 8 0 true 7 (by decide)),
    toClause (away C h 8 1 false 7 (by decide)),
    toClause (away C h 8 1 true 7 (by decide)),
    toClause (away C h 8 3 true 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 4 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (covering C h 0 7 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 6 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 1 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 6 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 1 (by decide))⟩
theorem satBlock44 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (covering C h 3 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 3 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 6 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 1 (by decide))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 2 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (covering C h 5 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (covering C h 5 7 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 5 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock61 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block61, ClauseSat (model C) c := by
  simp only [block61, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 7 6 (by decide)),
    toClause (andRight _ _)⟩
theorem satBlock62 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block62, ClauseSat (model C) c := by
  simp only [block62, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 0 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock63 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block63, ClauseSat (model C) c := by
  simp only [block63, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock64 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block64, ClauseSat (model C) c := by
  simp only [block64, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 6 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock65 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block65, ClauseSat (model C) c := by
  simp only [block65, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 1 0 (by decide) (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 2 0 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock66 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block66, ClauseSat (model C) c := by
  simp only [block66, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 4 1 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock67 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block67, ClauseSat (model C) c := by
  simp only [block67, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 5 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock68 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block68, ClauseSat (model C) c := by
  simp only [block68, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 6 0 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 7 3 (by decide) (by decide))⟩
theorem satBlock69 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block69, ClauseSat (model C) c := by
  simp only [block69, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 8 0 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock70 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block70, ClauseSat (model C) c := by
  simp only [block70, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 2 2 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock71 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block71, ClauseSat (model C) c := by
  simp only [block71, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 3 4 (by decide) (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock72 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block72, ClauseSat (model C) c := by
  simp only [block72, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 5 2 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock73 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block73, ClauseSat (model C) c := by
  simp only [block73, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 6 2 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 7 2 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock74 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block74, ClauseSat (model C) c := by
  simp only [block74, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 3 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock75 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block75, ClauseSat (model C) c := by
  simp only [block75, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 4 4 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock76 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block76, ClauseSat (model C) c := by
  simp only [block76, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 5 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock77 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block77, ClauseSat (model C) c := by
  simp only [block77, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 6 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock78 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block78, ClauseSat (model C) c := by
  simp only [block78, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 6 2 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock79 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block79, ClauseSat (model C) c := by
  simp only [block79, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 4 5 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock80 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block80, ClauseSat (model C) c := by
  simp only [block80, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 4 7 3 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock81 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block81, ClauseSat (model C) c := by
  simp only [block81, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 5 6 0 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock82 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block82, ClauseSat (model C) c := by
  simp only [block82, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 5 7 6 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock83 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block83, ClauseSat (model C) c := by
  simp only [block83, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 5 8 0 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 6 7 4 (by decide) (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock84 (C : AndCountCircuit 8) (h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block84, ClauseSat (model C) c := by
  simp only [block84, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 6 8 4 (by decide) (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock85 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block85, ClauseSat (model C) c := by
  simp only [block85, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 7 8 0 (by decide) (by decide)),
    toClause (forbid3 C h he 0 0 false 2 false 3 false (by decide)),
    toClause (forbid3 C h he 0 0 true 2 false 3 false (by decide)),
    toClause (forbid3 C h he 0 0 true 2 true 3 true (by decide)),
    toClause (forbid3 C h he 0 1 false 2 false 3 false (by decide)),
    toClause (forbid3 C h he 0 1 true 2 false 3 false (by decide)),
    toClause (forbid3 C h he 0 1 true 2 true 3 false (by decide)),
    toClause (forbid3 C h he 0 1 true 2 true 3 true (by decide)),
    toClause (forbid3 C h he 1 1 true 2 false 3 false (by decide))⟩
theorem satBlock86 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block86, ClauseSat (model C) c := by
  simp only [block86, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid3 C h he 1 1 true 2 true 3 false (by decide)),
    toClause (forbid3 C h he 1 1 true 2 true 3 true (by decide)),
    toClause (forbid3 C h he 2 0 false 1 false 2 false (by decide)),
    toClause (forbid3 C h he 2 0 false 1 false 2 true (by decide)),
    toClause (forbid3 C h he 2 0 true 1 false 2 false (by decide)),
    toClause (forbid3 C h he 2 0 true 1 false 2 true (by decide)),
    toClause (forbid3 C h he 2 0 false 1 false 3 false (by decide)),
    toClause (forbid3 C h he 2 0 false 1 false 3 true (by decide)),
    toClause (forbid3 C h he 2 0 true 1 false 3 false (by decide)),
    toClause (forbid3 C h he 2 0 true 1 false 3 true (by decide)),
    toClause (forbid3 C h he 2 0 true 1 true 3 false (by decide)),
    toClause (forbid3 C h he 4 0 false 1 true 2 false (by decide)),
    toClause (forbid3 C h he 4 0 false 1 false 3 false (by decide)),
    toClause (forbid3 C h he 4 0 false 1 false 3 true (by decide)),
    toClause (forbid3 C h he 4 0 false 1 true 3 false (by decide)),
    toClause (forbid3 C h he 4 0 false 1 true 3 true (by decide))⟩
theorem satBlock87 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block87, ClauseSat (model C) c := by
  simp only [block87, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid3 C h he 4 0 false 2 false 3 false (by decide)),
    toClause (forbid3 C h he 4 0 false 2 false 3 true (by decide)),
    toClause (forbid4 C h he 6 0 true 1 false 2 true 3 false (by decide)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero3 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext3 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext4 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext3 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext4 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide)))⟩
theorem satBlock88 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block88, ClauseSat (model C) c := by
  simp only [block88, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (lexNext3 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext3 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide)))⟩
theorem satBlock89 (C : AndCountCircuit 8) (_h : Feasible C) (_he : C.outVars = ∅) (_hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block89, ClauseSat (model C) c := by
  simp only [block89, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (lexNext4 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide)))⟩

theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc, satBlock61 C h he hc, satBlock62 C h he hc, satBlock63 C h he hc, satBlock64 C h he hc, satBlock65 C h he hc, satBlock66 C h he hc, satBlock67 C h he hc, satBlock68 C h he hc, satBlock69 C h he hc, satBlock70 C h he hc, satBlock71 C h he hc, satBlock72 C h he hc, satBlock73 C h he hc, satBlock74 C h he hc, satBlock75 C h he hc, satBlock76 C h he hc, satBlock77 C h he hc, satBlock78 C h he hc, satBlock79 C h he hc, satBlock80 C h he hc, satBlock81 C h he hc, satBlock82 C h he hc, satBlock83 C h he hc, satBlock84 C h he hc, satBlock85 C h he hc, satBlock86 C h he hc, satBlock87 C h he hc, satBlock88 C h he hc, satBlock89 C h he hc⟩

def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 9, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 9, v ∈ row j := by decide

theorem ruleOut (C : AndCountCircuit 8) (small : C.size ≤ 4)
    (sep : ∀ I : Finset V, ((∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
      (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)) →
      C.eval I = false ∧ ∀ v, v ∉ I → C.eval (insert v I) = true) : False := by
  have empty : C.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨j, mem⟩ := covered v
    have yes : C.eval (row j) = true := decide_eq_true (Or.inl ⟨v, hv, mem⟩)
    simp [(sep _ (rowGood j)).1] at yes
  apply impossible (swap C (orientBy C (row 0)))
  · refine ⟨small, ?_⟩
    intro j
    simpa only [swap_eval3, eval3_eq C small empty] using sep _ (rowGood j)
  · exact empty
  · exact firstLeft C small (row 0) (by simpa only [eval3_eq C small empty] using (sep _ (rowGood 0)).1)

end PEqualNP.Outside.L_meta_138073_aux

theorem PEqualNP.Outside.L_meta_138073 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138073_aux.ruleOut C small sep
