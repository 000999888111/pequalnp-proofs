import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount
open PEqualNP.AndCount.AndCountCircuit

abbrev V := Fin 8

def vars (C : AndCountCircuit 8) (s : Bool) (i : Fin C.size) : Finset V :=
  if s then C.rightVars i else C.leftVars i

def refs (C : AndCountCircuit 8) (s : Bool) (i : Fin C.size) : Finset (Fin C.size) :=
  if s then C.rightGates i else C.leftGates i

def bare (C : AndCountCircuit 8) (i : Nat) (s : Bool) (v : V) : Bool :=
  if h : i < C.size then decide (v ∈ vars C s ⟨i,h⟩) else false

def wire (C : AndCountCircuit 8) (i j : Nat) (s : Bool) : Bool :=
  decide (j < i) && (if hi : i < C.size then
    if hj : j < C.size then decide ((⟨j,hj⟩ : Fin C.size) ∈ refs C s ⟨i,hi⟩) else false else false)

def tap (C : AndCountCircuit 8) (i : Nat) : Bool :=
  if h : i < C.size then decide ((⟨i,h⟩ : Fin C.size) ∈ C.outGates) else false

def side (C : AndCountCircuit 8) (U : Finset V) (i : Nat) (s : Bool)
    (previous : Fin 4 → Bool) : Bool :=
  decide ((∃ v ∈ U, bare C i s v = true) ∨
    ∃ j : Fin 4, wire C i j s = true ∧ previous j = true)

def sim (C : AndCountCircuit 8) (U : Finset V) : Nat → Nat → Bool
  | 0, _ => false
  | d+1, i => side C U i false (fun j => sim C U d j) &&
              side C U i true (fun j => sim C U d j)

theorem side_eq (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (i : Fin C.size) (s : Bool) (p : Fin 4 → Bool) (q : Fin C.size → Bool)
    (eq : ∀ j : Fin C.size, p ⟨j.val, Nat.lt_of_lt_of_le j.isLt small⟩ = q j) :
    side C U i s p = sideTrue U (vars C s i) (refs C s i) i q := by
  unfold side sideTrue
  apply decide_eq_decide.mpr
  constructor
  · rintro (⟨v,hv,hb⟩ | ⟨j,hw,hp⟩)
    · exact Or.inl ⟨v,by simpa [bare,i.isLt] using hb,hv⟩
    · by_cases hj : j.val < C.size
      · simp [wire,i.isLt,hj] at hw
        let k : Fin C.size := ⟨j.val,hj⟩
        exact Or.inr ⟨k,hw.2,hw.1,(eq k).symm.trans hp⟩
      · simp [wire,hj] at hw
  · rintro (⟨v,hv,hu⟩ | ⟨k,hk,hi,hq⟩)
    · exact Or.inl ⟨v,hu,by simpa [bare,i.isLt] using hv⟩
    · let j : Fin 4 := ⟨k.val,Nat.lt_of_lt_of_le k.isLt small⟩
      exact Or.inr ⟨j,by simpa [wire,j,i.isLt,k.isLt] using And.intro hi hk,(eq k).trans hq⟩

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
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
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
  · rintro ⟨i,hi,hg⟩
    by_cases lt : i.val < C.size
    · let j : Fin C.size := ⟨i.val,lt⟩
      exact Or.inr ⟨j,by simpa [tap,lt,j] using hi,(stable j).symm.trans hg⟩
    · simp [tap,lt] at hi
  · rintro (⟨v,hv,_⟩ | ⟨j,hj,ht⟩)
    · simp [emptyOut] at hv
    · let i : Fin 4 := ⟨j.val,Nat.lt_of_lt_of_le j.isLt small⟩
      exact ⟨i,by simpa [tap,i,j.isLt] using hj,(stable j).trans ht⟩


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
  · let j : Fin C.size := ⟨i.val,lt⟩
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

def reach3 (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  tap C 3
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
  fin_cases i <;> simp [reach,reach0,reach1,reach2,reach3,ht]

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
  all_goals simp_all [reach,reach0,reach1,reach2,reach3]

theorem fromParent (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (hi : reach C U i = true) :
    tap C i = true ∨ ∃ j : Fin 4, i < j ∧ reach C U j = true ∧ wire C j i (pick C U j) = true := by
  fin_cases i
  · change reach0 C U = true at hi
    simp only [reach0,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with (((t | p1) | p2) | p3)
    · exact Or.inl t
    · exact Or.inr ⟨1,by decide,p1.1,p1.2⟩
    · exact Or.inr ⟨2,by decide,p2.1,p2.2⟩
    · exact Or.inr ⟨3,by decide,p3.1,p3.2⟩
  · change reach1 C U = true at hi
    simp only [reach1,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with ((t | p2) | p3)
    · exact Or.inl t
    · exact Or.inr ⟨2,by decide,p2.1,p2.2⟩
    · exact Or.inr ⟨3,by decide,p3.1,p3.2⟩
  · change reach2 C U = true at hi
    simp only [reach2,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with (t | p3)
    · exact Or.inl t
    · exact Or.inr ⟨3,by decide,p3.1,p3.2⟩
  · exact Or.inl hi

theorem reach_off (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) (hi : reach C U i = true) : sim C U 4 i = false := by
  induction k : 4 - i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases fromParent C U i hi with tap | ⟨j,lt,rj,w⟩
    · have yes : eval3 C U = true := decide_eq_true ⟨i,tap,ht⟩
      simp [off] at yes
    · have oj := ih (4-j.val) (by omega) j rj rfl
      have os := chosen_off C small U j oj
      have pos : raw C U j (pick C U j) = true := decide_eq_true (Or.inr ⟨i,w,ht⟩)
      simp [os] at pos

def selected (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (s : Bool) : Bool :=
  reach C U i && (pick C U i == s)

theorem noSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) (s : Bool) (v : V) (mem : v ∈ U)
    (sel : selected C U i s = true) : bare C i s v = false := by
  unfold selected at sel
  rw [Bool.and_eq_true] at sel
  obtain ⟨hr,hs⟩ := sel
  have hs' : pick C U i = s := by simpa using hs
  subst s
  have no := chosen_off C small U i (reach_off C small U off i hr)
  apply Bool.eq_false_iff.mpr
  intro hv
  have yes : raw C U i (pick C U i) = true := decide_eq_true (Or.inl ⟨v,mem,hv⟩)
  simp [no] at yes

theorem someSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (v : V) (on : eval3 C (insert v U) = true) :
    ∃ i : Fin 4, ∃ s : Bool, selected C U i s = true ∧ bare C i s v = true := by
  by_contra! none
  have preserve (i : Fin 4) (hr : reach C U i = true) : sim C (insert v U) 4 i = false := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin 4 → Fin 4 → Prop)).induction) with
    | h i ih =>
      have hs : selected C U i (pick C U i) = true := by simp [selected,hr]
      have sideOff : raw C (insert v U) i (pick C U i) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        rcases of_decide_eq_true yes with ⟨u,hu,b⟩ | ⟨j,w,t⟩
        · rcases Finset.mem_insert.mp hu with rfl | old
          · simpa [none i _ hs] using b
          · simp [noSelectedVar C small U off i _ u old hs] at b
        · simp [ih j (wire_lt C i j _ w) (follow C U i j hr w)] at t
      rw [unfold3 C small]
      cases h : pick C U i <;> simp_all
  obtain ⟨i,t,g⟩ := of_decide_eq_true on
  simp [preserve i (tap_reach C U i t)] at g

end PEqualNP.Outside.L_meta_139063.Graph
namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount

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
  cases hf : f i <;> cases s <;> simp [bare,vars,swap,flipSide,hf]

theorem swap_refs (C : AndCountCircuit 8) (f : Nat → Bool) (i : Fin C.size) (s : Bool) :
    refs (swap C f) s i = refs C (flipSide f i.val s) i := by
  cases s <;> simp [refs,swap,flipSide] <;> cases h : f i.val <;> simp

theorem swap_wire (C : AndCountCircuit 8) (f : Nat → Bool) (i j : Nat) (s : Bool) :
    wire (swap C f) i j s = wire C i j (flipSide f i s) := by
  by_cases hi : i < C.size
  · have hi' : i < (swap C f).size := hi
    by_cases hj : j < C.size
    · have hj' : j < (swap C f).size := hj
      simp only [wire,dif_pos hi',dif_pos hj',dif_pos hi,dif_pos hj]
      exact congrArg (fun S : Finset (Fin C.size) => decide (j < i) && decide ((⟨j,hj⟩ : Fin C.size) ∈ S)) (swap_refs C f ⟨i,hi⟩ s)
    · have hj' : ¬ j < (swap C f).size := hj
      simp only [wire,dif_pos hi',dif_neg hj',dif_pos hi,dif_neg hj]
  · have hi' : ¬ i < (swap C f).size := hi
    simp only [wire,dif_neg hi',dif_neg hi]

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
    cases h : f i <;> simp [flipSide,h,Bool.and_comm]

theorem swap_eval3 (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) :
    eval3 (swap C f) U = eval3 C U := by
  simp only [eval3,swap_sim]
  rfl

theorem swap_raw (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) (i : Fin 4) (s : Bool) :
    raw (swap C f) U i s = raw C U i (flipSide f i s) := by
  simp only [raw,swap_sim,swap_side]

def orientBy (C : AndCountCircuit 8) (U : Finset V) (i : Nat) :=
  if h : i < 4 then pick C U ⟨i,h⟩ else false

theorem firstLeft (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 4) :
    selected (swap C (orientBy C U)) U i true = false := by
  let D := swap C (orientBy C U)
  change selected D U i true = false
  by_cases hr : reach D U i = true
  · have hh : sim D U 4 i = false :=
      reach_off D small U (by simpa [D,swap_eval3] using off) i hr
    have hs : sim C U 4 i = false := by simpa [D,swap_sim] using hh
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
    simp [selected,hp]
  · simp [selected,Bool.eq_false_iff.mpr hr]
end PEqualNP.Outside.L_meta_139063.Graph

namespace PEqualNP.Outside.L_meta_139063.Graph.Counting
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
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
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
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


end PEqualNP.Outside.L_meta_139063.Graph.Counting
namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount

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
    if hi : i.val.val < C.size then Counting.sideL C (R a.val) ⟨i.val.val,hi⟩ else false
  have inj : Function.Injective code := by
    intro a b eq
    by_contra ne
    have neq : a.val ≠ b.val := fun hab => ne (Subtype.ext hab)
    obtain ⟨w,ha,hb⟩ := hd a.val b.val neq
    have av : v ∈ R a.val := (Finset.mem_filter.mp a.property).2
    have bv : v ∈ R b.val := (Finset.mem_filter.mp b.property).2
    have left := sep a.val
    have right := sep b.val
    simp only [eval3_eq C small empty] at left right
    have yes := Counting.mergeInput C (R a.val) (R b.val) (insert w (R b.val)) v av bv
      (Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right)
    have equalFree : ∀ i ∈ Counting.Free C v, Counting.sideL C (R a.val) i = Counting.sideL C (R b.val) i := by
      intro i hi
      let j : Fin 4 := ⟨i.val,Nat.lt_of_lt_of_le i.isLt small⟩
      have no : j ∉ G := by
        intro hg
        obtain ⟨s,hv⟩ := reads j hg
        have free := (Finset.mem_filter.mp hi).2
        cases s <;> simp [bare,j,i.isLt,vars,free.1,free.2] at hv
      have mem : j ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩
      have heq := congrFun eq (⟨j,mem⟩ : ↥rest)
      simpa [code,j,i.isLt] using heq
    have contradiction := yes equalFree (right.2 w hb)
    simp [left.1,right.1] at contradiction
  have hc := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using hc
end PEqualNP.Outside.L_meta_139063.Graph
namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount

theorem differingChoice (C : AndCountCircuit 8) (small : C.size ≤ 4) (I J : Finset V)
    (v : V) (mem : v ∈ I) (offI : eval3 C I = false) (offJ : eval3 C J = false)
    (on : eval3 C (insert v J) = true) :
    ∃ i : Fin 4, ∃ s : Bool, selected C I i s = true ∧ selected C J i (!s) = true := by
  by_contra! none
  have agree i (ri : reach C I i = true) (rj : reach C J i = true) :
      pick C I i = pick C J i := by
    cases pi : pick C I i <;> cases pj : pick C J i <;> try rfl
    · have bad := none i false (by simp [selected,pi,ri])
      simp [selected,pj,rj] at bad
    · have bad := none i true (by simp [selected,pi,ri])
      simp [selected,pj,rj] at bad
  have transfer (i : Fin 4) (rj : reach C J i = true) : reach C I i = true := by
    induction k : 4 - i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      rcases fromParent C J i rj with tap | ⟨j,lt,r,w⟩
      · exact tap_reach C I i tap
      · have ri := ih (4-j.val) (by omega) j r rfl
        rw [← agree j ri r] at w
        exact follow C I j i ri w
  obtain ⟨i,s,hs,b⟩ := someSelectedVar C small J offJ v on
  simp only [selected,Bool.and_eq_true,beq_iff_eq] at hs
  have ri := transfer i hs.1
  have si : selected C I i s = true := by simp [selected,ri,agree i ri hs.1,hs.2]
  have no := noSelectedVar C small I offI i s v mem si
  simp [no] at b
end PEqualNP.Outside.L_meta_139063.Graph
namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount

def digit (C : AndCountCircuit 8) (g : Fin 4) (n : Nat) : Bool :=
  bare C g (decide (n % 2 = 1)) (Fin.ofNat 8 (n / 2))

def bitPrefix (C : AndCountCircuit 8) (g : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * bitPrefix C g n + (digit C g n).toNat

noncomputable def order (C : AndCountCircuit 8) : Equiv.Perm (Fin 4) :=
  Tuple.sort (fun g => bitPrefix C g 16)

theorem orderedPrefix (C : AndCountCircuit 8) (g h : Fin 4) (le : g ≤ h) (n : Nat) (hn : n ≤ 16) :
    bitPrefix C (order C g) n ≤ bitPrefix C (order C h) n := by
  have dec (k : Nat) (step : bitPrefix C (order C g) (k+1) ≤ bitPrefix C (order C h) (k+1)) :
      bitPrefix C (order C g) k ≤ bitPrefix C (order C h) k := by
    simp only [bitPrefix] at step
    cases ha : digit C (order C g) k <;> cases hb : digit C (order C h) k <;> simp [ha,hb] at step <;> omega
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
      by_cases eq : n = m+1
      · simpa [eq] using hm
      · exact ih (by omega) (dec m hm)
  exact descend 16 hn top

noncomputable def rankedBare (C : AndCountCircuit 8) (g : Fin 4) (s : Bool) (v : V) := bare C (order C g) s v
noncomputable def rankedSelect (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) (s : Bool) := selected C U (order C g) s
noncomputable def lessPrefix (C : AndCountCircuit 8) (g h : Fin 4) (n : Nat) :=
  decide (bitPrefix C (order C g) n < bitPrefix C (order C h) n)

theorem mapRemaining (p : Equiv.Perm (Fin 4)) (G : Finset (Fin 4)) :
    (Finset.univ \ G.map p.toEmbedding).card = (Finset.univ \ G).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem hasRanked (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (v : V)
    (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ∃ g : Fin 4, ∃ s : Bool, rankedSelect C U g s = true ∧ rankedBare C g s v = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  exact ⟨(order C).symm i,s,by simpa [rankedSelect] using hs,by simpa [rankedBare] using hb⟩
theorem hasOpposite (C : AndCountCircuit 8) (small : C.size ≤ 4) (I J : Finset V) (v : V)
    (mem : v ∈ I) (oi : eval3 C I = false) (oj : eval3 C J = false) (on : eval3 C (insert v J) = true) :
    ∃ g : Fin 4, ∃ s : Bool, rankedSelect C I g s = true ∧ rankedSelect C J g (!s) = true := by
  obtain ⟨i,s,hi,hj⟩ := differingChoice C small I J v mem oi oj on
  exact ⟨(order C).symm i,s,by simpa [rankedSelect] using hi,by simpa [rankedSelect] using hj⟩
end PEqualNP.Outside.L_meta_139063.Graph
namespace PEqualNP.Outside.L_meta_139063.Certificate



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

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t


def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel


def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie



theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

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
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))


def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)


def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode


def stop : Cont := fun _ _ _ _ _ _ => false


def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks


def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w


def fuelW : Nat := 1024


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
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))


def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))


def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0


def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0


def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0


def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0


def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0



section Soundness

variable (a : Nat → Bool)


def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true


def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false


def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail


def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)


theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩


def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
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
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    · 
      rw [hP] at h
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
    · 
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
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
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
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
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness


theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h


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




def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w


def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words


def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_meta_139063.Certificate

namespace PEqualNP.Outside.L_meta_139063.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [291,2], [293,132], [295,34], [297,136], [299,66], [301,140], [303,142], [303,98], [305,144], [290,292,294,296,298,300,302,304], [307,4], [309,132]]
def block1 : List (List Nat) := [[311,36], [313,136], [315,138], [315,68], [317,140], [319,100], [321,144], [306,308,310,312,314,316,318,320], [323,6], [325,132], [327,134], [327,38], [329,136], [331,70], [333,140], [335,102]]
def block2 : List (List Nat) := [[337,144], [322,324,326,328,330,332,334,336], [131,9], [135,41], [139,73], [143,105], [339,10], [341,132], [343,42], [345,136], [347,74], [349,140], [351,106], [353,144], [338,340,342,344,346,348,350,352], [371,14]]
def block3 : List (List Nat) := [[373,132], [375,46], [377,136], [379,78], [381,140], [383,110], [385,144], [370,372,374,376,378,380,382,384], [131,17], [135,49], [139,81], [143,113], [147,149], [151,153], [155,67], [157,83]]
def block4 : List (List Nat) := [[159,99], [161,115], [149,21], [151,37], [155,69], [157,85], [161,117], [387,6], [389,148], [389,22], [391,150], [391,38], [393,54], [395,154], [395,70], [397,156]]
def block5 : List (List Nat) := [[397,86], [399,158], [401,160], [401,118], [386,388,390,392,394,396,398,400], [403,8], [405,148], [407,40], [409,152], [411,154], [411,72], [413,156], [413,88], [415,158], [415,104], [417,160]]
def block6 : List (List Nat) := [[417,120], [402,404,406,408,410,412,414,416], [419,146], [419,10], [421,148], [421,26], [423,42], [425,152], [427,154], [429,156], [429,90], [431,158], [433,160], [433,122], [418,420,422,424,426,428,430,432], [147,17]]
def block7 : List (List Nat) := [[149,33], [157,97], [163,165], [171,173], [171,67], [173,83], [175,99], [177,115], [467,4], [469,20], [471,36], [473,52], [475,170], [475,68], [477,84], [479,174]]
def block8 : List (List Nat) := [[481,176], [481,116], [466,468,470,472,474,476,478,480], [167,39], [169,55], [171,71], [499,10], [501,26], [503,166], [505,168], [507,74], [509,172], [511,174], [513,176], [498,500,502,504,506,508,510,512], [515,14]]
def block9 : List (List Nat) := [[517,30], [519,166], [521,168], [523,78], [525,172], [527,174], [529,176], [514,516,518,520,522,524,526,528], [531,16], [533,32], [535,166], [537,168], [539,80], [541,172], [543,112], [545,176]]
def block10 : List (List Nat) := [[530,532,534,536,538,540,542,544], [179,181], [187,189], [191,193], [547,2], [549,18], [551,34], [553,50], [555,66], [557,188], [559,190], [561,114], [546,548,550,552,554,556,558,560], [563,4], [565,20], [567,36]]
def block11 : List (List Nat) := [[569,52], [571,186], [573,84], [575,100], [577,116], [562,564,566,568,570,572,574,576], [183,39], [185,55], [179,15], [181,31], [187,79], [191,111], [611,16], [613,180], [613,32], [615,182]]
def block12 : List (List Nat) := [[617,184], [619,80], [621,188], [623,112], [625,192], [610,612,614,616,618,620,622,624], [195,197], [203,205], [207,209], [627,2], [629,18], [631,34], [633,50], [635,66], [637,204], [639,206]]
def block13 : List (List Nat) := [[641,208], [641,114], [626,628,630,632,634,636,638,640], [643,4], [645,20], [647,36], [649,52], [651,202], [653,84], [655,100], [657,116], [642,644,646,648,650,652,654,656], [199,39], [201,55], [207,103], [209,119]]
def block14 : List (List Nat) := [[197,25], [211,213], [215,217], [219,67], [221,83], [223,99], [225,115], [215,37], [219,69], [221,85], [225,117], [707,6], [709,22], [711,214], [711,38], [713,54]]
def block15 : List (List Nat) := [[715,218], [715,70], [717,220], [717,86], [719,222], [721,224], [721,118], [706,708,710,712,714,716,718,720], [211,11], [213,27], [215,43], [221,91], [225,123], [755,210], [757,30], [759,46]]
def block16 : List (List Nat) := [[761,216], [763,218], [765,220], [767,222], [769,224], [754,756,758,760,762,764,766,768], [771,16], [773,212], [773,32], [775,48], [777,216], [779,218], [781,96], [783,222], [785,224], [770,772,774,776,778,780,782,784]]
def block17 : List (List Nat) := [[227,229], [231,233], [235,237], [239,241], [787,2], [789,18], [791,34], [793,50], [795,234], [795,66], [797,236], [797,82], [799,238], [801,240], [801,114], [786,788,790,792,794,796,798,800]]
def block18 : List (List Nat) := [[235,69], [237,85], [239,101], [241,117], [803,6], [805,22], [807,230], [807,38], [809,54], [811,234], [811,70], [813,236], [813,86], [815,238], [815,102], [817,240]]
def block19 : List (List Nat) := [[817,118], [802,804,806,808,810,812,814,816], [229,27], [231,43], [235,75], [239,107], [227,15], [229,31], [231,47], [851,226], [853,32], [855,48], [857,232], [859,80], [861,236], [863,112]]
def block20 : List (List Nat) := [[865,240], [850,852,854,856,858,860,862,864], [243,245], [251,253], [867,2], [869,18], [871,34], [873,50], [875,250], [875,66], [877,252], [877,82], [879,254], [881,256], [866,868,870,872,874,876,878,880], [251,69]]
def block21 : List (List Nat) := [[253,85], [255,101], [257,117], [247,39], [249,55], [251,71], [253,87], [255,103], [257,119], [899,242], [901,26], [903,246], [905,248], [907,74], [909,252], [911,254]]
def block22 : List (List Nat) := [[913,256], [898,900,902,904,906,908,910,912], [245,31], [259,261], [263,265], [267,269], [271,273], [947,2], [949,18], [951,34], [953,50], [955,66], [957,268], [959,270], [961,114], [946,948,950,952,954,956,958,960]]
def block23 : List (List Nat) := [[963,4], [965,20], [967,36], [969,52], [971,266], [973,84], [975,100], [977,116], [962,964,966,968,970,972,974,976], [979,6], [981,22], [983,262], [985,54], [987,70], [989,86], [991,102]]
def block24 : List (List Nat) := [[993,118], [978,980,982,984,986,988,990,992], [263,41], [269,89], [273,121], [259,11], [263,43], [267,75], [271,107], [1011,258], [1013,30], [1015,46], [1017,264], [1019,78], [1021,268], [1023,110]]
def block25 : List (List Nat) := [[1025,272], [1010,1012,1014,1016,1018,1020,1022,1024], [275,277], [283,67], [285,83], [287,99], [289,115], [279,37], [283,69], [285,85], [289,117], [279,39], [281,55], [1043,8], [1045,24], [1047,278]]
def block26 : List (List Nat) := [[1049,280], [1051,282], [1053,284], [1055,286], [1057,288], [1042,1044,1046,1048,1050,1052,1054,1056], [1107,16], [1109,32], [1111,278], [1113,280], [1115,282], [1117,284], [1119,286], [1121,288], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,148]]
def block27 : List (List Nat) := [[1125,132], [1127,152], [1129,136], [1131,156], [1133,140], [1135,160], [1137,144], [1122,1124,1126,1128,1130,1132,1134,1136], [1139,130], [1141,132], [1143,168], [1145,136], [1147,172], [1149,140], [1151,176], [1153,144]]
def block28 : List (List Nat) := [[1138,1140,1142,1144,1146,1148,1150,1152], [1155,130], [1157,132], [1159,184], [1161,136], [1163,188], [1165,140], [1167,192], [1169,144], [1154,1156,1158,1160,1162,1164,1166,1168], [1171,196], [1173,132], [1175,200], [1177,136], [1179,204], [1181,140]]
def block29 : List (List Nat) := [[1183,208], [1185,144], [1170,1172,1174,1176,1178,1180,1182,1184], [1187,212], [1189,132], [1191,216], [1193,136], [1195,220], [1197,140], [1199,224], [1201,144], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,130], [1203,228], [1205,132], [1207,232]]
def block30 : List (List Nat) := [[1209,136], [1211,236], [1213,140], [1215,240], [1217,144], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,244], [1221,132], [1223,248], [1225,136], [1227,252], [1229,140], [1231,256], [1233,144], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,260]]
def block31 : List (List Nat) := [[1237,132], [1239,264], [1241,136], [1243,268], [1245,140], [1247,272], [1249,144], [1234,1236,1238,1240,1242,1244,1246,1248], [1251,130], [1251,276], [1253,132], [1255,280], [1257,136], [1259,284], [1261,140], [1263,288]]
def block32 : List (List Nat) := [[1265,144], [1250,1252,1254,1256,1258,1260,1262,1264], [1299,196], [1301,148], [1303,200], [1305,198], [1307,154], [1309,156], [1311,158], [1313,160], [1298,1300,1302,1304,1306,1308,1310,1312], [1315,146], [1315,212], [1317,148], [1317,210], [1319,150]]
def block33 : List (List Nat) := [[1319,216], [1321,152], [1321,214], [1323,154], [1323,220], [1325,156], [1325,218], [1327,158], [1329,222], [1314,1316,1318,1320,1322,1324,1326,1328], [1331,146], [1331,228], [1333,148], [1333,226], [1335,232], [1337,152]]
def block34 : List (List Nat) := [[1339,154], [1341,156], [1341,234], [1343,158], [1345,160], [1345,238], [1330,1332,1334,1336,1338,1340,1342,1344], [1379,146], [1379,276], [1381,148], [1381,274], [1383,150], [1383,280], [1385,278], [1387,154], [1387,284]]
def block35 : List (List Nat) := [[1389,156], [1389,282], [1391,158], [1393,286], [1378,1380,1382,1384,1386,1388,1390,1392], [1427,162], [1427,212], [1429,164], [1429,210], [1431,166], [1433,168], [1435,170], [1435,220], [1437,172], [1437,218], [1439,174]]
def block36 : List (List Nat) := [[1441,222], [1426,1428,1430,1432,1434,1436,1438,1440], [1491,162], [1491,276], [1493,164], [1493,274], [1495,166], [1495,280], [1497,168], [1497,278], [1499,170], [1499,284], [1501,172], [1501,282], [1503,174], [1505,286]]
def block37 : List (List Nat) := [[1490,1492,1494,1496,1498,1500,1502,1504], [1507,178], [1509,180], [1509,194], [1511,182], [1511,200], [1513,184], [1513,198], [1515,204], [1517,188], [1519,208], [1521,192], [1506,1508,1510,1512,1514,1516,1518,1520], [1683,210], [1683,228], [1685,212]]
def block38 : List (List Nat) := [[1685,226], [1687,214], [1687,232], [1689,216], [1689,230], [1691,218], [1693,234], [1695,222], [1697,224], [1697,238], [1682,1684,1686,1688,1690,1692,1694,1696], [1699,244], [1701,212], [1703,248], [1705,246], [1707,218]]
def block39 : List (List Nat) := [[1709,250], [1711,222], [1713,224], [1698,1700,1702,1704,1706,1708,1710,1712], [1731,210], [1731,276], [1733,212], [1733,274], [1735,214], [1735,280], [1737,278], [1739,218], [1739,284], [1741,220], [1741,282], [1743,222]]
def block40 : List (List Nat) := [[1745,286], [1730,1732,1734,1736,1738,1740,1742,1744], [1763,226], [1765,258], [1767,264], [1769,232], [1771,234], [1771,268], [1773,236], [1775,238], [1775,272], [1777,240], [1762,1764,1766,1768,1770,1772,1774,1776], [1779,226], [1781,274], [1783,280]]
def block41 : List (List Nat) := [[1785,278], [1787,234], [1789,282], [1791,238], [1793,286], [1778,1780,1782,1784,1786,1788,1790,1792], [3,35,67], [19,51,99], [19,67,99], [35,67,99], [51,67,99], [51,83,99], [5,37], [5,101], [5,117], [21,101]]
def block42 : List (List Nat) := [[37,69], [53,69], [53,101], [69,101], [69,117], [85,101], [7,39], [7,55], [23,39], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119], [55,103]]
def block43 : List (List Nat) := [[71,119], [87,103], [3,34], [1843,34], [1842,19,50], [1845,1842,50], [1844,5,36], [1847,1844,36], [1846,21,52], [1849,1846,52], [1848,7,38], [1851,1848,38], [1850,23,54], [35,66], [1875,66], [1874,51,82]]
def block44 : List (List Nat) := [[1877,1874,82], [1876,37,68], [1879,1876,68], [1881,1878,84], [1880,39,70], [67,98], [1907,67], [1906,83,114], [1909,1906,114], [1908,69,100]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44
def keys_0 : List Nat := [
46109257115924494,
45059423350174201,
36597659197608625,
36241632135219746,
36345536034390514,
37458265403529720,
39037767581342249,
45461905314929013,
43668093969449399,
51162495927169591,
45817545170297357,
48187421535697772,
36982254341326914,
39002453040345256,
37155429058420975,
46519787446151762,
36698074571333695,
42645538759753966,
48293774719961980,
43053689515807091,
40164963167994750,
51882450004279658,
39201086356691180,
36908821653907907,
36627103231285281,
36452392669065627,
50407961448898583,
50672637509741357,
50250193057700539,
48315301797419830,
49546230511514402,
49404831665203970,
46163684222464759,
41646514242724554,
41488706359955665,
41537858410494266,
51513778915369272,
50880419621405558,
43984272340419333,
41366506932400821,
48964030325455317,
44268315099103906,
41238653717385522,
41326597479424302,
46995114354704721,
37948622163327001,
42820566352656567,
37125921005752363,
40075492578424891,
42136970842991300,
42928322154656581,
42699638738516353,
47750925184162180,
47557385347437201,
38950294391147156,
37370828690688433,
37419638028839077,
43735016657387624,
38052336698079333,
46427643616272709,
38019523429412955,
43634148233721909,
48824613744685857,
48244056430973681,
46132229270069978,
47906349355516062,
38915307771412896,
42029588789289755,
49246991348298074,
47398823648322186,
50266470261979781,
46099011211873137,
44215007773342411,
40923094567510474,
40957075618634009]

def keys_1 : List Nat := [
38440052346908951,
38299323452362887,
43073405185685640,
51605461334337718,
51394226555648861,
43401383430036331,
39936084453558398,
46958844987005646,
46659754152604248,
46607046364322404,
46782804995013205,
45285355654183532,
42454782565122411,
49667460312324874,
49737750866850339,
44884334575356410,
44990481487211279,
50846154221437757,
42295997653629483,
45848314113640970,
39305342462945644,
45952381250558471,
45147014888178208,
47415745852742276,
51268126285757295,
46870138671813108,
41997170878964434,
47010893292802585,
46853216642710129,
39513710340018781,
40675420118847684,
39392402360103169,
51055771286769925,
40340953781474131,
42580410421305998,
40639625626517750,
51986121433415932,
37649504018916236,
39078989255873299,
39993233376532656,
49823030130159961,
40833802922568468,
39975632596357751,
51584344691226968,
51253128126464848,
44353940263705042,
50795970133048146,
41009828735076792,
50228073606310590,
50038983792116528,
39179030059621053,
37015060023111857,
39090784050159727,
42752432530340015,
47625391922997632,
50426078816902022,
50074176632496956,
38796888649562812,
43299405297769026,
39798579502310099,
48645177979779482,
46461315900932138,
49053458527019097,
46355713858087482,
39868953090121730,
43139547718621405,
36562621466811273,
19474304800846]

def keys : List Nat := keys_0 ++ keys_1

def proof_0 : List Nat := [
38509398332762464,
36239908272792047,
36031520046022797,
42172767000619020,
45321749629263872,
44808509086237917,
42083448202629554,
44824891518284122,
36038807498238301,
41746886654453772,
48013397010180096,
44896401301176613,
38368669434391294,
36257500224344569,
36039562431025285,
56669003221051405,
42190426379151360,
44984362231399589,
38368669434554894,
36257500492784126,
36031385459226757,
42598046135248908,
47063504863127552,
45072391876904141,
38509398332926494,
36257500156858883,
36039322323918981,
57302399270012942,
45409882341404672,
45160318455776409,
38439046768511741,
36275092628105736,
36039459339257993,
41817246892574734,
51092201383424000,
45248279385997689,
38439046768445793,
57888931602719245,
57794849464059102,
45345760122161679,
58170561282904403,
45352660926690540,
56692077191273701,
36038972461606042,
45433136957663764,
38368669432719785,
36239908541194775,
36039595964547213,
56055398549178382,
56269677023970422,
45520788668810368,
57396109758533819,
45556522805101760,
51074785510225081,
45600157458235773,
38368669432653830,
36239908072311329,
36039287968436365,
56178397864536077,
36121465807990784,
45688084037108025,
38509398332861230,
36275089071489574,
36031657766107273,
41259536925091852,
50335995081551872,
45776113691002017,
38579792845212502,
36292685116103211,
36039114986971281,
57725342047307791,
48101830437140480,
45864074621223217,
38579792846785272,
36292681156008496]

def proof_1 : List Nat := [
36038565247944849,
57440061750544399,
49456471712233472,
45952035551446161,
38579792845113414,
36292681291086389,
36039529447141521,
36649422171703311,
41694058833248259,
36631819017263202,
37752835224257082,
36031299555809283,
51282556158482530,
41188229575282688,
46126737989304947,
36082415391807694,
37752834552375871,
36029097948872707,
46180330301952322,
36645099057428771,
37207475795419714,
36044628395431971,
41224378440030275,
44020640382064640,
46267750225544119,
36645099057920154,
37207476801774151,
68468831224479779,
36069015249111040,
36081574861189173,
41535195530142017,
39776527814600710,
41640765817903205,
36044671247470600,
37810712696928579,
36556562881388582,
51282557412890419,
37267010611624004,
41817246099716433,
36809786641754185,
36926634573490503,
36836311008127010,
41499968166492165,
36220601706326018,
50155718904416263,
36367077308672027,
44244624755171801,
37777888749066396,
51388135971642133,
37369917938694191,
69577759222991019,
37807661223770326,
50369224061024341,
36419922600458318,
39126396638902752,
36893022650599526,
50121026231218291,
41782155501340833,
51405771124233069,
38916064391254095,
40199562749700330,
46415154128771152,
37823905771195181,
36908880147561039,
37858834437479205,
37260251393306679,
41817246099716433,
41817238596626505,
41922885106958439,
37207782881222737,
41675922239188992,
36137038806378500,
36926634573490485,
36836311008127010,
41499968166492165]

def proof_2 : List Nat := [
36220601706326018,
41711220763465735,
36367077308672027,
44244624755171801,
36859057663178805,
38756300829589679,
36610808356821046,
42912443592239579,
46494456409110572,
41552813494384741,
38965490412036107,
44490836553422965,
41838307315091623,
38792213689313681,
36662588599986771,
42854883128697225,
36662588583700564,
36097404952379459,
41535195530142017,
41880270441916422,
40973108513500397,
41913600505465428,
58956553059466471,
46568913495994492,
39532532920927255,
37331460724148825,
68521580971495475,
36031434258917421,
36398465076433207,
36384703859566610,
41078830114341335,
36970247791770202,
39107838803632287,
46674501237143600,
38756303498310683,
36610808358689375,
41640772495370715,
39864477738979336,
38036187914778484,
46726229814872087,
59132570561982753,
46788473195268706,
41044468769532961,
41984553426151592,
59062247188802795,
39020587920068947,
54382738534756361,
46927330666519145,
36597081423701076,
46990009542519406,
40080373976368403,
36556562881388599,
51282557412890419,
47048266052319300,
57584624558382289,
37893895679781493,
66586902904680727,
39067497617766507,
51919970892424599,
36627369741717533,
36117152243126069,
36066652861339679,
44279686980753461,
36595792916432915,
51317755391304147,
38815174548301923,
61382067212215145,
39092303229778093,
39107839616792273,
42093421129562160,
62436585014381983,
47166119986227309,
44385374878029275,
37976282159831166,
40973111239274187]

def proof_3 : List Nat := [
38265144987699311,
57549501170548423,
39794386499553916,
37525001418776831,
37408815638608031,
44473237299571487,
37824712495308823,
38052320399243505,
47295641379473511,
37490343725567183,
38903170035575111,
40429664359054186,
47325156401959076,
52025631198943307,
47421406641412741,
51849748160987380,
42115919460967050,
66517573248157909,
40019491814154417,
38897862100488356,
40052623982237735,
36662976253896149,
36097404952379459,
41535195530142017,
42161195729922054,
56948917707402413,
42248572567259487,
36698369959859305,
36545129632413736,
48679546815471714,
37336709288998953,
68521580971495475,
36031434258917421,
68556826546802999,
38251485720492042,
38122776963436763,
37102393780242492,
39794257954953929,
38290828934170710,
53393393044339681,
38334258525153410,
53428615584687071,
38429770205022342,
43472276171368710,
38194001925138494,
42978175013263759,
37597843414587427,
42890069052301713,
42292929779511359,
36398466637186151,
36384703859566610,
43613032617673175,
40149483333711919,
44385369575285163,
36172274729719885,
69596560882686266,
36434397469321382,
38862574435283425,
42337100452782102,
37506722852191343,
42363333319780489,
55928670791617707,
42459584360943979,
36506758781038804,
47502520221997121,
36663458519275939,
37298226449088579,
41957966408202569,
36563357525383237,
37753085464264499,
36836293962995786,
41499968166492165,
36859692881913858,
44314890453745839,
36050469562701900]

def proof_4 : List Nat := [
44279686980755255,
37806468347369504,
44473237299570773,
39267829853429783,
38122774124029119,
36908604063320176,
50332017732174629,
36194127964223576,
50155717579003705,
40081967152248919,
50208549040658487,
39285353471225970,
50085624685995191,
38779990176237671,
69577760540137491,
38879719206518944,
49997674686173267,
39302980130263204,
38317813471239355,
39339590733023402,
59482351654377700,
42559081596389614,
43013433054428481,
37492376360777781,
42837275322724507,
36665560654424148,
38668167727360393,
40279999605164096,
41711220528677273,
40288906700814418,
43190904265875590,
42629433179896181,
59625533348487579,
40367900427348344,
38634562880522644,
36029372696395841,
37280737333450782,
41746885928698189,
39254927634643012,
36926634573491393,
36574197928536098,
36364390542410035,
37935565246081123,
48679549165400287,
42609640623044986,
43613032332646815,
37493063241005103,
43542672229251227,
36610808356821046,
49454891474874843,
37390089652164666,
41499968854337395,
36363503832512513,
36398472609417689,
36767729005275154,
41711222508319427,
38213552541964420,
38122774060943398,
36733369593247831,
50190940396326999,
38002463694268473,
53498940296913713,
39831552809273433,
53463782810454827,
38375559034206290,
43013430461973469,
40288906701793370,
36753272308752518,
40078496933362320,
53358252972384311,
36686657375062077,
48519622596770182,
38422623077085236,
40075979959478534,
39215260066170944]

def proof_5 : List Nat := [
40128962688626731,
40113698475440377,
43472283402758569,
42773281410369918,
49384569824464617,
37807661223453040,
50085631129587797,
36437540559841301,
40269390767521908,
36892198113315201,
67293430694492275,
42843718883342520,
43367918692154113,
37425426406217890,
40199563432502042,
39333767393171642,
38317809385989298,
42891699973847429,
36329771185295387,
42500274997668231,
49598043506829733,
47693252367016597,
36597462518252301,
36452290101944986,
49314275025991891,
47769349474017526,
40766834064775256,
47848369439300253,
43384356819722669,
43048166819893645,
43065671718048416,
60360947025825828,
38071888255727868,
39813306147519849,
36550318795143423,
59411020820734050,
40570046857509037,
38826417185977713,
39013276397041923,
66657735051335963,
39365635008157779,
59340076534199595,
39418343063967854,
59180909915725091,
36716696971022597,
66482400963641621,
37208272510789808,
38756299739230208,
37966369144377373,
59304888211207883,
38229186299254924,
66657730160714015,
40596573141035147,
60536935701378415,
43077088541309101,
40939191081103396,
40526152837937402,
60394978408513223,
47862626975824124,
60325273018697874,
37659115449297091,
39760033835525410,
38511107828652071,
41130864649991877,
47868914142544507,
37208272349649304,
37664872649349794,
36035627134031939,
69015858084714589,
47997299196094464,
47956875072766251,
37208272349813188,
47991484796668583,
41259535839873323,
48082032899201707]

def proof_6 : List Nat := [
43106758374551847,
48134816859685006,
41345081768349790,
43100856283312817,
36029701878550670,
39108660835938706,
38562475947520000,
36962025087172767,
37753638705756358,
37682463442663549,
36034150398124130,
51217075590629638,
49316850781663232,
48238745895305759,
37881946559019896,
38544485659472568,
36033327228698799,
62472157669980303,
38635387635398656,
36874725787435487,
39108657938430761,
38562077375503034,
36032503010042015,
43049325768800400,
38703866526859264,
40586539608049007,
38827191553358245,
39512056168733045,
36043786950455583,
60536009989355718,
49893657029259264,
48328201205712641,
39952670554159893,
37700057912031932,
36034973585363167,
65849915557214303,
38128289637922816,
39074161158522575,
39952670553376914,
37700060737726721,
55978673971046623,
37225792250741136,
37721074871304246,
57160001030339279,
42196311392741724,
55963772233907365,
38606921344960865,
48572555220786481,
41711270852577316,
37559661100185607,
36771010671159353,
48613241798073027,
37030111468083903,
42890069069132493,
37143203777524417,
39794262846869654,
37542431084038208,
55858254248949977,
42275373379414280,
57054557251325095,
42408551735974293,
55770361472179307,
36452282329899373,
59199364513532115,
37474904306161856,
39529645390496532,
49944803630667603,
43195663430228037,
48607857607866419,
36029106483308562,
36557404809132180,
51352917584430899,
37231895785445531,
37246174440336151,
36384738226907237]

def proof_7 : List Nat := [
36401765382148567,
36591791651072018,
44350064449464787,
42802785175928854,
48718841270446305,
42330245571086574,
50228474460644463,
37830768403679447,
50404416695777521,
41753121168783460,
51493695421592367,
38797548103223347,
36929555084929893,
36633743478966430,
50032859389697845,
43349312821377025,
37565415223740652,
39846361562568869,
50297343211394875,
36943789186160686,
36028960718557988,
48520091322128414,
36034201314015282,
45688671080323189,
43370863302780928,
37770587136852757,
36364053577935591,
38087086767487133,
36662983368527891,
44456725524490240,
41880270442899873,
62507335801269485,
38137257092118796,
61346278063763151,
43277372091185172,
36401764391657477,
48607666200815717,
44244624772747318,
36402261682354254,
40973105224522205,
36415888244951151,
66552335992254944,
40826181736380687,
38069689523408345,
48644465015533672,
50121022963278113,
37895003710126417,
61204693062052119,
40675584022825015,
66625208459882717,
43428331306014993,
62440850453993165,
48723502000040656,
62295890441877780,
36710099849717901,
39724376538947266,
40006460822071475,
38669151329783189,
41675914509099125,
36137038806378500,
41640764920332597,
38949145880934400,
41570431399950405,
65774057883615240,
59508203430667580,
43435114426386070,
59693481224346943,
40895683191179987,
40043441338158738,
53059313028534387,
59539317632382262,
42059829985588520,
36101923144728612,
41464835359123773,
43481691178240146]

def proof_8 : List Nat := [
42031384630215009,
48790548053887159,
36610812085315605,
42662314152471254,
38088376792253747,
36152809973778710,
53042850195618111,
36582428680763392,
38458237997039923,
37190578261336075,
39881701496916123,
40332655691750103,
59623593508132155,
37658660598765851,
36225988438658340,
43596350805682200,
37914864187262613,
39268776134805936,
42119425051511999,
41027273196982707,
37509001445436363,
48881496022804917,
50988439440841565,
38053842809987260,
37753638705272952,
43189531443894471,
36927029300512970,
38139861999880925,
36036299153928243,
52798042222467192,
51621787670396928,
37348649562276633,
36927029303158810,
36117797477652510,
41078148699312128,
36591790429569491,
36117797333244365,
38157453892360618,
36034321556373509,
41429841743980665,
44367759513208832,
36673403119804455,
41429846391312384,
36101854434273286,
48678404764997949,
38626265003751569,
42942838362729775,
36152809972414464,
37225161476292927,
37060526270240793,
42978175013229259,
36079847007148221,
36152035975907381,
36756149907494947,
37559661301454871,
37087670019958841,
48642877131246289,
36685806937335870,
38668166989261190,
40692040849606742,
49153363623296295,
48560533704941652,
36537226766581796,
41535195496591667,
38635197935773700,
47343048506014175,
37298295160866886,
48678404781918537,
41153578983999777,
47061617158464119,
36152809972414464,
37225161476292927,
36052531251959833,
68556826546804535,
36770443453020170]

def proof_9 : List Nat := [
47378282546518723,
41222555021781010,
47589406361825929,
36386268393703447,
44420452865102295,
41310524554897707,
39585004883348106,
37437934105934562,
41905285614893387,
49047765115940946,
47272818248892623,
37089827020505131,
39571201019291766,
36486194007224358,
41464835334006581,
36084296603781125,
41957968027255105,
37315852991359047,
51322792683815237,
38763087991093402,
41499969869441891,
36172274726021136,
39881700796291386,
36079847005902906,
36152035975907381,
49141048882632721,
68593798774612679,
49158658310846684,
39917848018507860,
36791423141112223,
37284276584178384,
38863982576536302,
51476137926364017,
49242711248810066,
36029106881671614,
36136987366369306,
41605555667609909,
37280737330333699,
41746885928698189,
38160879523887200,
37805746552832005,
36225008339122183,
48607709175531588,
37196848360282209,
68521574889795739,
36220601706326018,
53252682651080711,
36774566743906321,
42942839436972739,
36932123388463238,
36433769645099817,
37577519641376827,
53287848585019495,
37512631151044658,
48713281980039557,
37439616841615488,
53463782810454347,
38375559034206290,
43013430461973469,
37462199972227162,
48519621858402630,
40288357175799845,
39794255941832838,
42714197842505791,
39847041102532657,
49261069109348416,
65710589453241175,
43780827446098105,
59270339469266585,
36316940950161648,
45428300852716076,
37441431174955624,
45587842055653376,
39622371238299850,
45653494614878759]

def proof_10 : List Nat := [
43827454461139700,
47010137270364771,
49382917361697526,
38052320122402992,
39727975919352016,
36029106881733393,
36101854434273286,
41429839999146301,
41081869616916506,
56319118240487891,
49461473644374777,
56459901204423825,
39604761869429502,
45688670405419563,
36044662633470158,
68556826546802999,
43877686614964234,
36697679413329974,
37916445610719540,
39287201973401767,
37986831545154304,
56143282171283625,
49614546314266795,
41640764920332901,
40973387547922440,
45971036511983697,
41486437812447250,
44490836565865017,
41540091773061431,
44420452126335543,
41574407345400122,
39303658755656250,
49629181658884546,
46957423425499677,
49685119319169799,
56072971852640272,
49760583828118282,
39413214808140942,
39707205448210481,
39760146691686961,
68486603609284757,
36119412264769564,
41675915838628153,
38116624211609751,
61381455112290001,
40756431853254926,
37805746552833503,
36225008339122183,
61310693428742212,
39954286346917998,
66657735051337181,
36058304031807554,
68556826546804535,
37175063732041738,
36982611960526995,
37859836532672617,
66552336529094982,
40826181736380687,
38967611370857945,
37008660169799786,
60306801253656265,
39162585710891269,
66498795920719555,
49822883455082672,
39917847309749653,
40843791515052253,
62277890766900699,
39179210371437330,
52851430192798531,
66010339111052964,
36029397199767206,
44023837592771012,
52692518194527159,
49941324685118228,
66065454153648655]

def proof_11 : List Nat := [
37750609780725971,
40451263621023979,
43613360418548507,
67543252425656559,
44118886666076618,
39143035805169778,
50120270245464246,
45095677735801361,
50212534756905764,
50813174090905844,
44934813919264883,
37246989289625236,
65849916741208064,
37749765832103961,
39143041957155051,
44125612633688246,
65621226866433697,
42891709851423532,
36029106487468880,
36498160271194264,
41464835334006581,
36084296603781125,
66728182589667649,
41081869615110605,
45935837569417683,
43508441394383271,
45794206350201173,
39657504079165644,
47202328893786659,
41188711824865571,
56882523712375411,
36312943467752238,
41552813494384741,
37948777134432267,
66622554361614029,
36187581972068353,
41711219169580857,
37893895342403688,
40973110526195991,
38493034785421439,
38651859631889771,
38081371820468418,
40885929774341481,
36712187037259815,
39776139685951170,
43572867546524078,
41996235264589835,
50420460138507057,
67437886828304401,
37916445610719540,
45166196023730343,
42112750490990932,
39287206872463609,
37986831545879352,
45201423353890985,
50596855049337659,
38458243019304087,
36509105065724185,
47378286506453013,
41416034704533813,
46041415741905865,
41237089740933415,
46182161853758097,
40942644580223254,
53042848517964751,
41275314404440377,
44420454232420999,
41047493392492843,
47466296916358090,
36611625273381179,
39303658890422442,
43945926813313486,
39356444051075245,
50638533949553103,
44990359407532539]

def proof_12 : List Nat := [
44214636589902656,
46957423559839211,
50713713066469694,
42207374212733451,
50736227167154610,
65714014211680471,
39706555271400263,
45847043407518257,
41378454537761073,
39709584801560782,
50836892741241277,
46799035181216927,
50878151766872906,
39466541134801092,
44345274598889943,
36486194007226688,
41464835334006581,
36084296603781125,
60500839319779649,
40776067823601782,
62507336564503969,
39442961904105740,
37805746552833381,
36225008339122183,
61310693428742212,
39954286346917998,
66657735051337181,
36058304031807554,
68556826546804535,
37878751173818378,
41764743731706137,
40811183509027135,
62366642000461271,
37895003707617324,
66586902626918679,
39488702798055540,
62295890441877780,
38541748187048077,
61134780133064914,
39918569085117264,
62401834971074845,
40017430825443505,
44386623668295844,
48678403418693747,
36101854434273286,
41429839999146301,
40870076177033242,
36999121664290463,
36044662633154596,
68556826546802999,
36313596447176714,
41552813494384741,
36980106782187531,
42876221054689675,
37595524026675401,
43013427819528593,
37155985681035301,
39881706119331993,
37031749365422138,
48713281518523077,
36791420238317629,
39847041022732998,
36933016957012408,
50297340787100457,
37618991675025458,
50367399739966253,
38458494857850932,
65710591457065193,
39505746834565315,
65643739871232212,
43555187229043538,
59586837178012989,
44122586279774390,
65656414782791329,
51036876616339701]

def proof_13 : List Nat := [
36662841029400804,
41429846391312384,
36101854434273286,
52974033485961533,
39587256022079776,
45723846204348969,
41117638345173197,
47131968747934329,
43985852230248740,
52762869775608763,
51060660483500487,
42668405741500801,
44395817817844569,
47309403804555379,
39565300203620561,
50402575589169190,
36312943466989619,
41552813494384741,
38652051781197835,
50190936378002219,
36187581972068353,
50155717579003705,
37583893385361448,
50208549065951335,
51140889602895986,
53287852479013239,
37567778854471808,
53252685167855687,
38412255311620229,
40692857723700182,
41455929902152541,
39532534599186615,
40902013058239328,
45971039129777093,
41223380877068594,
47589406361825929,
41262069807450423,
46146988144114319,
41276140267911448,
47519066978054791,
41314786265393466,
40710760439601802,
44157986025132333,
39356444051075341,
51254260461107663,
47237626563597531,
44231541646121425,
53962692252868077,
44091499885981906,
39655399481574334,
51318065417712073,
40838937929752687,
51372476850997717,
57973758401360895,
51442733941787498,
40610307413601490,
44316945130298223,
62561872265317859,
51581839376098162,
36029106900150302,
36101923148507162,
41464835359123773,
38585840561657884,
49987014569251215,
37249452781119905,
49529628091857683,
36032503010360184,
41640764920332599,
36169989786023937,
38458244435298618,
51685902770118667,
40163794613309513,
36844110837372953,
42837277772358435,
40148761804856187]

def proof_14 : List Nat := [
50297347231179179,
39764896171579450,
43155755713349781,
41661916663851203,
53358252972384311,
39571775886346301,
38122774060943398,
36733369593247831,
53287853732319319,
38005212360288306,
53498940296913713,
38341852198111321,
53428614896782303,
37615504228509752,
53305484245347117,
36685806938173492,
40639118878753158,
37138943342751858,
36757759215814806,
38456888819992824,
39847040322619625,
42734917024794688,
67152665851150055,
42755533461371065,
43507470668630777,
51798280006506971,
40201899840129108,
39307516580260008,
67223079114048699,
37422266313402744,
40272225705816862,
39328973355190658,
38317809385989298,
39021419044075909,
67047191445518345,
40363073509038317,
38147565455940000,
51864113282014082,
43384356866894257,
43012982450889100,
36030645852207362,
40941115389583513,
44440035352954880,
40427153409441943,
36663429976697735,
38720409354128262,
44551180656588836,
40534245478761769,
39815205830932969,
44420277048656127,
36040696146278679,
59237039837067741,
44686317850652672,
40445734801114471,
69039511929262401,
41046686314436807,
44476637257533440,
40673839855698141,
37474113643932129,
44455461429131668,
36040713314310429,
66660971431127519,
44511839392825344,
43155532755764523,
38794901989190117,
44490644333222294,
36030621895383197,
44519630154860690,
59272237845257515,
38137257091754469,
66625799151630031,
38700122702760424,
60468566911047025,
38714708427749868,
66517572778339695]

def proof_15 : List Nat := [
39474134046548060,
38615407871234196,
40632203898034215,
36030611567336805,
66488679413490572,
52038906976104448,
39425903473722661,
66488679315940239,
44611114389354985,
66693006799877835,
59152763664631926,
59342615171854336,
44519562844654052,
59410071968587051,
52055279656536156,
36030054983298756,
40909693151417232,
52143575594207232,
37173547075895445,
40909692346243989,
52143245229863108,
52160835476656277,
60500839271019875,
44678442312747501,
60536015077463405,
2139]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 11 keys) 11 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_139063.Certificate

namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_139063.Certificate
def row (j : Fin 10) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[136,131,37,100,44,19,82,70,24,7] : Array Nat).getD j.val 0).testBit v.val)
def Feasible (C : AndCountCircuit 8) := C.size ≤ 4 ∧ ∀ j, eval3 C (row j) = false ∧ ∀ v : V, v ∉ row j → eval3 C (insert v (row j)) = true
def clauseB (a : Nat → Bool) : List Nat → Bool
  | [] => false
  | l :: cs => litVal a l || clauseB a cs

theorem toClause {a : Nat → Bool} {cs : List Nat} (h : clauseB a cs = true) : ClauseSat a cs := by
  induction cs with
  | nil => contradiction
  | cons l ls ih =>
    change (litVal a l || clauseB a ls) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with left | right
    · exact ⟨l,List.mem_cons_self,left⟩
    · obtain ⟨v,hv,hp⟩ := ih right
      exact ⟨v,List.mem_cons_of_mem _ hv,hp⟩

theorem andLeft (x y : Bool) : (((x && y) == false) || ((x == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andRight (x y : Bool) : (((x && y) == false) || ((y == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andIntro (x y : Bool) : (((x && y) == true) || ((x == false) || ((y == false) || false))) = true := by
  cases x <;> cases y <;> rfl

theorem rowDiffFour : ∀ i j, i ≠ j → ∃ v ∈ row i, v ∉ row j := by decide +kernel

theorem forbid1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (i0 : Fin 4) (s0 : Bool)
    (bad : 2 ^ (Finset.univ \ ({i0} : Finset (Fin 4))).card < (containing row v).card) :
    (((bare C i0 s0 v) == false) || false) = true := by
  by_contra nope
  have b0 : bare C i0 s0 v = true := by cases eq : bare C i0 s0 v <;> simp_all
  have bound := countOccurrences row C h.1 he rowDiffFour h.2 v {i0} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    subst k
    exact ⟨_,b0⟩)
  omega
theorem forbid2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (i0 : Fin 4) (s0 : Bool) (i1 : Fin 4) (s1 : Bool)
    (bad : 2 ^ (Finset.univ \ ({i0,i1} : Finset (Fin 4))).card < (containing row v).card) :
    (((bare C i0 s0 v) == false) || (((bare C i1 s1 v) == false) || false)) = true := by
  by_contra nope
  have b0 : bare C i0 s0 v = true := by cases eq : bare C i0 s0 v <;> simp_all
  have b1 : bare C i1 s1 v = true := by cases eq : bare C i1 s1 v <;> simp_all
  have bound := countOccurrences row C h.1 he rowDiffFour h.2 v {i0,i1} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨_,b0⟩
    · exact ⟨_,b1⟩)
  omega
theorem forbid3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (i0 : Fin 4) (s0 : Bool) (i1 : Fin 4) (s1 : Bool) (i2 : Fin 4) (s2 : Bool)
    (bad : 2 ^ (Finset.univ \ ({i0,i1,i2} : Finset (Fin 4))).card < (containing row v).card) :
    (((bare C i0 s0 v) == false) || (((bare C i1 s1 v) == false) || (((bare C i2 s2 v) == false) || false))) = true := by
  by_contra nope
  have b0 : bare C i0 s0 v = true := by cases eq : bare C i0 s0 v <;> simp_all
  have b1 : bare C i1 s1 v = true := by cases eq : bare C i1 s1 v <;> simp_all
  have b2 : bare C i2 s2 v = true := by cases eq : bare C i2 s2 v <;> simp_all
  have bound := countOccurrences row C h.1 he rowDiffFour h.2 v {i0,i1,i2} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨_,b0⟩
    · exact ⟨_,b1⟩
    · exact ⟨_,b2⟩)
  omega
theorem forbid4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅)
    (v : V) (i0 : Fin 4) (s0 : Bool) (i1 : Fin 4) (s1 : Bool) (i2 : Fin 4) (s2 : Bool) (i3 : Fin 4) (s3 : Bool)
    (bad : 2 ^ (Finset.univ \ ({i0,i1,i2,i3} : Finset (Fin 4))).card < (containing row v).card) :
    (((bare C i0 s0 v) == false) || (((bare C i1 s1 v) == false) || (((bare C i2 s2 v) == false) || (((bare C i3 s3 v) == false) || false)))) = true := by
  by_contra nope
  have b0 : bare C i0 s0 v = true := by cases eq : bare C i0 s0 v <;> simp_all
  have b1 : bare C i1 s1 v = true := by cases eq : bare C i1 s1 v <;> simp_all
  have b2 : bare C i2 s2 v = true := by cases eq : bare C i2 s2 v <;> simp_all
  have b3 : bare C i3 s3 v = true := by cases eq : bare C i3 s3 v <;> simp_all
  have bound := countOccurrences row C h.1 he rowDiffFour h.2 v {i0,i1,i2,i3} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨_,b0⟩
    · exact ⟨_,b1⟩
    · exact ⟨_,b2⟩
    · exact ⟨_,b3⟩)
  omega
theorem lexZero0 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    ((x == false) || ((y == true) || false)) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexZero1 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == false) || ((x == false) || false)) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexZero2 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == false) || ((y == true) || false)) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexZero3 (a b : Nat) (x y : Bool) (pre : a = b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == true) || ((x == true) || ((y == false) || false))) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexNext0 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (a < b)) == true) || ((x == false) || ((y == true) || false))) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexNext1 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == false) || (((decide (a < b)) == true) || ((x == false) || false))) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexNext2 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == false) || (((decide (a < b)) == true) || ((y == true) || false))) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexNext3 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == true) || (((decide (a < b)) == false) || false)) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem lexNext4 (a b : Nat) (x y : Bool) (pre : a ≤ b) (post : 2*a+x.toNat ≤ 2*b+y.toNat) :
    (((decide (2*a+x.toNat < 2*b+y.toNat)) == true) || ((x == true) || ((y == false) || false))) = true := by
  cases x <;> cases y <;> simp_all <;> omega
theorem excludeSide (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) :
    (((rankedSelect C U g false) == false) || (((rankedSelect C U g true) == false) || false)) = true := by
  cases e : pick C U (order C g) <;> simp [rankedSelect,selected,e]
theorem away (C : AndCountCircuit 8) (h : Feasible C) (j) (g : Fin 4) (s : Bool) (v : V) (mem : v ∈ row j) :
    (((rankedSelect C (row j) g s) == false) || (((rankedBare C g s v) == false) || false)) = true := by
  cases e : rankedSelect C (row j) g s <;> simp [e]
  exact noSelectedVar C h.1 _ (h.2 j).1 _ s v mem e
theorem firstOff (C : AndCountCircuit 8) (g : Fin 4) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    (((rankedSelect C (row 0) g true) == false) || false) = true := by simp [rankedSelect,hc]
theorem covering (C : AndCountCircuit 8) (h : Feasible C) (j) (v : V) (miss : v ∉ row j) :
    ((((rankedSelect C (row j) 0 false) && (rankedBare C 0 false v)) == true) || ((((rankedSelect C (row j) 0 true) && (rankedBare C 0 true v)) == true) || ((((rankedSelect C (row j) 1 false) && (rankedBare C 1 false v)) == true) || ((((rankedSelect C (row j) 1 true) && (rankedBare C 1 true v)) == true) || ((((rankedSelect C (row j) 2 false) && (rankedBare C 2 false v)) == true) || ((((rankedSelect C (row j) 2 true) && (rankedBare C 2 true v)) == true) || ((((rankedSelect C (row j) 3 false) && (rankedBare C 3 false v)) == true) || ((((rankedSelect C (row j) 3 true) && (rankedBare C 3 true v)) == true) || false)))))))) = true := by
  obtain ⟨g,s,p,b⟩ := hasRanked C h.1 _ v (h.2 j).1 ((h.2 j).2 v miss)
  fin_cases g <;> cases s <;> simp_all
theorem separating (C : AndCountCircuit 8) (h : Feasible C) (i j) (ne : i ≠ j) :
    ((((rankedSelect C (row i) 0 false) && (rankedSelect C (row j) 0 true)) == true) || ((((rankedSelect C (row i) 0 true) && (rankedSelect C (row j) 0 false)) == true) || ((((rankedSelect C (row i) 1 false) && (rankedSelect C (row j) 1 true)) == true) || ((((rankedSelect C (row i) 1 true) && (rankedSelect C (row j) 1 false)) == true) || ((((rankedSelect C (row i) 2 false) && (rankedSelect C (row j) 2 true)) == true) || ((((rankedSelect C (row i) 2 true) && (rankedSelect C (row j) 2 false)) == true) || ((((rankedSelect C (row i) 3 false) && (rankedSelect C (row j) 3 true)) == true) || ((((rankedSelect C (row i) 3 true) && (rankedSelect C (row j) 3 false)) == true) || false)))))))) = true := by
  obtain ⟨v,vi,vj⟩ := rowDiffFour i j ne
  obtain ⟨g,s,p,b⟩ := hasOpposite C h.1 _ _ v vi (h.2 i).1 (h.2 j).1 ((h.2 j).2 v vj)
  fin_cases g <;> cases s <;> simp_all
noncomputable def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1))) else (if n < 4 then (rankedBare C 0 false 2) else (if n < 5 then (rankedBare C 0 false 3) else (rankedBare C 0 false 4)))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (if n < 8 then (rankedBare C 0 false 6) else (rankedBare C 0 false 7))) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (rankedBare C 0 true 3) else (if n < 14 then (rankedBare C 0 true 4) else (rankedBare C 0 true 5))) else (if n < 16 then (rankedBare C 0 true 6) else (if n < 17 then (rankedBare C 0 true 7) else (rankedBare C 1 false 0)))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 22 then (rankedBare C 1 false 4) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6))))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (rankedBare C 1 false 7) else (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1))) else (if n < 28 then (rankedBare C 1 true 2) else (if n < 29 then (rankedBare C 1 true 3) else (rankedBare C 1 true 4)))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (if n < 32 then (rankedBare C 1 true 6) else (rankedBare C 1 true 7))) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (if n < 38 then (rankedBare C 2 false 4) else (rankedBare C 2 false 5))) else (if n < 40 then (rankedBare C 2 false 6) else (if n < 41 then (rankedBare C 2 false 7) else (rankedBare C 2 true 0)))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (if n < 44 then (rankedBare C 2 true 2) else (rankedBare C 2 true 3))) else (if n < 46 then (rankedBare C 2 true 4) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6))))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (rankedBare C 2 true 7) else (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1))) else (if n < 52 then (rankedBare C 3 false 2) else (if n < 53 then (rankedBare C 3 false 3) else (rankedBare C 3 false 4)))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (if n < 56 then (rankedBare C 3 false 6) else (rankedBare C 3 false 7))) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (rankedBare C 3 true 3) else (if n < 62 then (rankedBare C 3 true 4) else (rankedBare C 3 true 5))) else (if n < 64 then (rankedBare C 3 true 6) else (if n < 65 then (rankedBare C 3 true 7) else (rankedSelect C (row 0) 0 false)))) else (if n < 69 then (if n < 67 then (rankedSelect C (row 0) 0 true) else (if n < 68 then (rankedSelect C (row 0) 1 false) else (rankedSelect C (row 0) 1 true))) else (if n < 70 then (rankedSelect C (row 0) 2 false) else (if n < 71 then (rankedSelect C (row 0) 2 true) else (rankedSelect C (row 0) 3 false))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedSelect C (row 0) 3 true) else (if n < 74 then (rankedSelect C (row 1) 0 false) else (rankedSelect C (row 1) 0 true))) else (if n < 76 then (rankedSelect C (row 1) 1 false) else (if n < 77 then (rankedSelect C (row 1) 1 true) else (rankedSelect C (row 1) 2 false)))) else (if n < 81 then (if n < 79 then (rankedSelect C (row 1) 2 true) else (if n < 80 then (rankedSelect C (row 1) 3 false) else (rankedSelect C (row 1) 3 true))) else (if n < 82 then (rankedSelect C (row 2) 0 false) else (if n < 83 then (rankedSelect C (row 2) 0 true) else (rankedSelect C (row 2) 1 false))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedSelect C (row 2) 1 true) else (if n < 86 then (rankedSelect C (row 2) 2 false) else (rankedSelect C (row 2) 2 true))) else (if n < 88 then (rankedSelect C (row 2) 3 false) else (if n < 89 then (rankedSelect C (row 2) 3 true) else (rankedSelect C (row 3) 0 false)))) else (if n < 93 then (if n < 91 then (rankedSelect C (row 3) 0 true) else (if n < 92 then (rankedSelect C (row 3) 1 false) else (rankedSelect C (row 3) 1 true))) else (if n < 94 then (rankedSelect C (row 3) 2 false) else (if n < 95 then (rankedSelect C (row 3) 2 true) else (rankedSelect C (row 3) 3 false))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedSelect C (row 3) 3 true) else (if n < 98 then (rankedSelect C (row 4) 0 false) else (rankedSelect C (row 4) 0 true))) else (if n < 100 then (rankedSelect C (row 4) 1 false) else (if n < 101 then (rankedSelect C (row 4) 1 true) else (rankedSelect C (row 4) 2 false)))) else (if n < 105 then (if n < 103 then (rankedSelect C (row 4) 2 true) else (if n < 104 then (rankedSelect C (row 4) 3 false) else (rankedSelect C (row 4) 3 true))) else (if n < 106 then (rankedSelect C (row 5) 0 false) else (if n < 107 then (rankedSelect C (row 5) 0 true) else (rankedSelect C (row 5) 1 false))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedSelect C (row 5) 1 true) else (if n < 110 then (rankedSelect C (row 5) 2 false) else (rankedSelect C (row 5) 2 true))) else (if n < 112 then (rankedSelect C (row 5) 3 false) else (if n < 113 then (rankedSelect C (row 5) 3 true) else (rankedSelect C (row 6) 0 false)))) else (if n < 117 then (if n < 115 then (rankedSelect C (row 6) 0 true) else (if n < 116 then (rankedSelect C (row 6) 1 false) else (rankedSelect C (row 6) 1 true))) else (if n < 118 then (rankedSelect C (row 6) 2 false) else (if n < 119 then (rankedSelect C (row 6) 2 true) else (rankedSelect C (row 6) 3 false))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (if n < 125 then (rankedSelect C (row 7) 1 true) else (rankedSelect C (row 7) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else (rankedSelect C (row 9) 0 false)))) else (if n < 141 then (if n < 139 then (rankedSelect C (row 9) 0 true) else (if n < 140 then (rankedSelect C (row 9) 1 false) else (rankedSelect C (row 9) 1 true))) else (if n < 142 then (rankedSelect C (row 9) 2 false) else (if n < 143 then (rankedSelect C (row 9) 2 true) else (rankedSelect C (row 9) 3 false))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then (rankedSelect C (row 9) 3 true) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 0)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 0)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 0))))) else (if n < 153 then (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 0)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 0)))) else (if n < 154 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1)) else (if n < 155 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)) else (if n < 158 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)))) else (if n < 160 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)) else (if n < 161 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 2))))) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 2)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 2)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 2)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 4)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 4)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 4))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 4)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 4)))) else (if n < 178 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5)) else (if n < 179 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)) else (if n < 182 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5)))) else (if n < 184 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)) else (if n < 185 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)) else (if n < 188 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)))) else (if n < 190 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6)) else (if n < 191 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 2)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 2)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 2))))) else (if n < 201 then (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 2)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 2)))) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)) else (if n < 209 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 4))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 4)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 4)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 4)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 4)) else (if n < 218 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)))) else (if n < 220 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)) else (if n < 221 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5)) else (if n < 224 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)))) else (if n < 226 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)) else (if n < 227 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)) else (if n < 230 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)))) else (if n < 232 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)) else (if n < 233 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 1))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 1)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 1)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 1)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 1)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 3)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 3)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 3))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 3)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 3)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 4)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 4)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 4)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 4)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 6))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 6)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 6)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 6)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 6)) else (if n < 266 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)))) else (if n < 268 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)) else (if n < 269 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)) else (if n < 272 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 0)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 0)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 0)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 0)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 1))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 1)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 1)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 1)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 1)) else (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)))) else (if n < 298 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4)) else (if n < 299 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)) else (if n < 302 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)))) else (if n < 304 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)) else (if n < 305 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 7))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 7)) else (if n < 308 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 7)))) else (if n < 310 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 7)) else (if n < 311 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 7)) else (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 0)))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 0)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 0))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 0)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 0)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)) else (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)))) else (if n < 346 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 7)) else (if n < 347 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 7)) else (if n < 350 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 7)))) else (if n < 352 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 7)) else (if n < 353 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 2))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 2)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 2)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 2)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 2)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)))) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)) else (if n < 377 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)) else (if n < 386 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 7)))) else (if n < 388 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 7)) else (if n < 389 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 7))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 7)) else (if n < 392 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 7)))) else (if n < 394 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0)) else (if n < 395 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)) else (if n < 398 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)))) else (if n < 400 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)) else (if n < 401 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 3)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 3)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 3))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 3)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 3)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 5)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 5)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 5)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 5)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 7))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 7)) else (if n < 428 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 7)))) else (if n < 430 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 7)) else (if n < 431 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 7)) else (if n < 434 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 0)))) else (if n < 436 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 0)) else (if n < 437 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 0))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 0)) else (if n < 440 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 0)))) else (if n < 442 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3)) else (if n < 443 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)) else (if n < 446 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)))) else (if n < 448 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)) else (if n < 449 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5))))) else (if n < 465 then (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)))) else (if n < 466 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 7)) else (if n < 467 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 7)) else (if n < 470 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 7)))) else (if n < 472 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 7)) else (if n < 473 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)) else (if n < 476 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)))) else (if n < 478 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0)) else (if n < 479 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)) else (if n < 482 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)))) else (if n < 484 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)) else (if n < 485 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)) else (if n < 488 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 2)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 2)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 2)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 2)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)) else (if n < 506 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 6)))) else (if n < 508 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 6)) else (if n < 509 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 6))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 6)) else (if n < 512 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 6)))) else (if n < 514 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 7)) else (if n < 515 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 7)) else (if n < 518 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 7)))) else (if n < 520 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 7)) else (if n < 521 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 3))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 3)) else (if n < 524 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 3)))) else (if n < 526 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 3)) else (if n < 527 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 3)) else (if n < 530 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 4)))) else (if n < 532 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 4)) else (if n < 533 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 4))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 4)) else (if n < 536 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 4)))) else (if n < 538 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 5)) else (if n < 539 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 5)) else (if n < 542 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 5)))) else (if n < 544 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 5)) else (if n < 545 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 6))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 6)) else (if n < 548 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 6)))) else (if n < 550 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 6)) else (if n < 551 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 6)) else (if n < 554 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 7)))) else (if n < 556 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 7)) else (if n < 557 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 7))))) else (if n < 561 then (if n < 559 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 7)) else (if n < 560 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 7)))) else (if n < 562 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else (if n < 563 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else (if n < 566 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)))) else (if n < 568 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else (if n < 569 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true))))) else (if n < 573 then (if n < 571 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 572 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 574 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 575 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 578 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 580 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 581 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 585 then (if n < 583 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 584 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 586 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 587 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 594 then (if n < 591 then (if n < 589 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 590 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 592 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 593 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 596 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 598 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 599 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 602 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 604 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 605 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 608 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 610 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 611 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 618 then (if n < 615 then (if n < 613 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 614 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 616 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 617 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 621 then (if n < 619 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 620 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 622 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 623 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 636 then (if n < 630 then (if n < 627 then (if n < 625 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 626 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 628 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 629 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 633 then (if n < 631 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 632 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 634 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 635 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)))))) else (if n < 642 then (if n < 639 then (if n < 637 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)) else (if n < 638 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)))) else (if n < 640 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)) else (if n < 641 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 645 then (if n < 643 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 644 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 646 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 647 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 649 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 650 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 652 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 653 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 656 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 658 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 659 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 662 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 664 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 665 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 668 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 670 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 671 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 684 then (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 674 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 676 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 677 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 680 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 682 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 683 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 690 then (if n < 687 then (if n < 685 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 686 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 688 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 689 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 693 then (if n < 691 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 692 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 694 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 695 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 697 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 698 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 700 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 701 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 704 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 706 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 707 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 710 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 712 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 713 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 716 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 718 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 719 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 732 then (if n < 726 then (if n < 723 then (if n < 721 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 722 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 724 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 725 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 729 then (if n < 727 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 728 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 730 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 731 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 734 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 736 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 737 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 740 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 742 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 743 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then (if n < 750 then (if n < 747 then (if n < 745 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 746 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 748 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 749 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 753 then (if n < 751 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 752 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 754 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 755 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 762 then (if n < 759 then (if n < 757 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 758 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 760 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 761 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 765 then (if n < 763 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 764 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 766 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 767 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then (if n < 774 then (if n < 771 then (if n < 769 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 770 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 772 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 773 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 777 then (if n < 775 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 776 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 778 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 779 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 786 then (if n < 783 then (if n < 781 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 782 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 784 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 785 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 788 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 790 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 791 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 794 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 796 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 797 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 801 then (if n < 799 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 800 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 802 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 803 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 810 then (if n < 807 then (if n < 805 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 806 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 808 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 809 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 813 then (if n < 811 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 812 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 814 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 815 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 822 then (if n < 819 then (if n < 817 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 818 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 820 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 821 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 825 then (if n < 823 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 824 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 826 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 827 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 834 then (if n < 831 then (if n < 829 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 830 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 832 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 833 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 837 then (if n < 835 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 836 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 838 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 839 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 852 then (if n < 846 then (if n < 843 then (if n < 841 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 842 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 844 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 845 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 849 then (if n < 847 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 848 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 850 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 851 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 858 then (if n < 855 then (if n < 853 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 854 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 856 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 857 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 861 then (if n < 859 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 860 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 862 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 863 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 870 then (if n < 867 then (if n < 865 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 866 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 868 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 869 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 873 then (if n < 871 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 872 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 874 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 875 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 882 then (if n < 879 then (if n < 877 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 878 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 880 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 881 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 885 then (if n < 883 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 884 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 886 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 887 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then (if n < 889 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 890 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 892 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 893 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 897 then (if n < 895 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 896 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 898 then ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 899 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 906 then (if n < 903 then (if n < 901 then ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 902 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 904 then ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 905 then ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 909 then (if n < 907 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 908 then ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 910 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 911 then ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 924 then (if n < 918 then (if n < 915 then (if n < 913 then ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 914 then ((rankedSelect C (row 8) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 8) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 916 then ((rankedSelect C (row 8) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 917 then ((rankedSelect C (row 8) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 8) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 921 then (if n < 919 then ((rankedSelect C (row 8) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 920 then ((rankedSelect C (row 8) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 8) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 922 then (lessPrefix C 0 1 1) else (if n < 923 then (lessPrefix C 0 1 2) else (lessPrefix C 0 1 3))))) else (if n < 930 then (if n < 927 then (if n < 925 then (lessPrefix C 0 1 4) else (if n < 926 then (lessPrefix C 0 1 5) else (lessPrefix C 0 1 6))) else (if n < 928 then (lessPrefix C 0 1 7) else (if n < 929 then (lessPrefix C 0 1 8) else (lessPrefix C 0 1 9)))) else (if n < 933 then (if n < 931 then (lessPrefix C 0 1 10) else (if n < 932 then (lessPrefix C 0 1 11) else (lessPrefix C 0 1 12))) else (if n < 934 then (lessPrefix C 0 1 13) else (if n < 935 then (lessPrefix C 0 1 14) else (lessPrefix C 0 1 15))))))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 948 then (if n < 942 then (if n < 939 then (if n < 937 then (lessPrefix C 0 1 16) else (if n < 938 then (lessPrefix C 1 2 1) else (lessPrefix C 1 2 2))) else (if n < 940 then (lessPrefix C 1 2 3) else (if n < 941 then (lessPrefix C 1 2 4) else (lessPrefix C 1 2 5)))) else (if n < 945 then (if n < 943 then (lessPrefix C 1 2 6) else (if n < 944 then (lessPrefix C 1 2 7) else (lessPrefix C 1 2 8))) else (if n < 946 then (lessPrefix C 1 2 9) else (if n < 947 then (lessPrefix C 1 2 10) else (lessPrefix C 1 2 11))))) else (if n < 954 then (if n < 951 then (if n < 949 then (lessPrefix C 1 2 12) else (if n < 950 then (lessPrefix C 1 2 13) else (lessPrefix C 1 2 14))) else (if n < 952 then (lessPrefix C 1 2 15) else (if n < 953 then (lessPrefix C 1 2 16) else (lessPrefix C 2 3 1)))) else (if n < 957 then (if n < 955 then (lessPrefix C 2 3 2) else (if n < 956 then (lessPrefix C 2 3 3) else (lessPrefix C 2 3 4))) else (if n < 958 then (lessPrefix C 2 3 5) else (if n < 959 then (lessPrefix C 2 3 6) else (lessPrefix C 2 3 7))))))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 964 then (if n < 962 then (if n < 961 then (lessPrefix C 2 3 8) else (lessPrefix C 2 3 9)) else (if n < 963 then (lessPrefix C 2 3 10) else (lessPrefix C 2 3 11))) else (if n < 966 then (if n < 965 then (lessPrefix C 2 3 12) else (lessPrefix C 2 3 13)) else (if n < 967 then (lessPrefix C 2 3 14) else (if n < 968 then (lessPrefix C 2 3 15) else (lessPrefix C 2 3 16)))))
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else if n < 624 then part25 C n else if n < 648 then part26 C n else if n < 672 then part27 C n else if n < 696 then part28 C n else if n < 720 then part29 C n else if n < 744 then part30 C n else if n < 768 then part31 C n else if n < 792 then part32 C n else if n < 816 then part33 C n else if n < 840 then part34 C n else if n < 864 then part35 C n else if n < 888 then part36 C n else if n < 912 then part37 C n else if n < 936 then part38 C n else if n < 960 then part39 C n else part40 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (firstOff C 0 hc),
    toClause (firstOff C 1 hc),
    toClause (firstOff C 2 hc),
    toClause (firstOff C 3 hc),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 0)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 0)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 0 0 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 1))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 0 1 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 2))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 0 2 (by decide)),
    toClause (away C h 0 0 false 3 (by decide)),
    toClause (away C h 0 1 false 3 (by decide)),
    toClause (away C h 0 2 false 3 (by decide)),
    toClause (away C h 0 3 false 3 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 0 4 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 6))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 0 6 (by decide)),
    toClause (away C h 0 0 false 7 (by decide)),
    toClause (away C h 0 1 false 7 (by decide)),
    toClause (away C h 0 2 false 7 (by decide)),
    toClause (away C h 0 3 false 7 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (away C h 1 2 false 0 (by decide)),
    toClause (away C h 1 2 true 0 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 1 3 false 0 (by decide)),
    toClause (away C h 1 3 true 0 (by decide)),
    toClause (away C h 1 0 true 1 (by decide)),
    toClause (away C h 1 1 false 1 (by decide)),
    toClause (away C h 1 2 false 1 (by decide)),
    toClause (away C h 1 2 true 1 (by decide)),
    toClause (away C h 1 3 true 1 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 2)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 2))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 1 2 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 1 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 4)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 1 4 (by decide)),
    toClause (away C h 1 0 false 7 (by decide))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 1 0 true 7 (by decide)),
    toClause (away C h 1 2 true 7 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 2),
    toClause (away C h 2 2 false 0 (by decide)),
    toClause (away C h 2 2 true 0 (by decide)),
    toClause (away C h 2 3 false 0 (by decide)),
    toClause (away C h 2 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 1))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 2 1 (by decide)),
    toClause (away C h 2 1 false 2 (by decide)),
    toClause (away C h 2 1 true 2 (by decide)),
    toClause (away C h 2 2 false 2 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 2 4 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 6))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 2 6 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 7)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 7))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 2 7 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 2),
    toClause (excludeSide C (row 3) 3),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 3 0 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 1))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 3 1 (by decide)),
    toClause (away C h 3 1 false 2 (by decide)),
    toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 0 false 6 (by decide)),
    toClause (away C h 3 0 true 6 (by decide)),
    toClause (away C h 3 2 false 6 (by decide)),
    toClause (away C h 3 3 false 6 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 7))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 7)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 3 7 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 2),
    toClause (excludeSide C (row 4) 3),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 0))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 4 0 (by decide)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 4 1 (by decide)),
    toClause (away C h 4 1 false 2 (by decide)),
    toClause (away C h 4 1 true 2 (by decide)),
    toClause (away C h 4 3 false 2 (by decide)),
    toClause (away C h 4 3 true 2 (by decide))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 0 true 3 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (away C h 5 2 false 0 (by decide)),
    toClause (away C h 5 2 true 0 (by decide)),
    toClause (away C h 5 3 false 0 (by decide)),
    toClause (away C h 5 3 true 0 (by decide)),
    toClause (away C h 5 1 false 1 (by decide)),
    toClause (away C h 5 2 false 1 (by decide)),
    toClause (away C h 5 2 true 1 (by decide)),
    toClause (away C h 5 3 true 1 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 2))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 5 2 (by decide)),
    toClause (away C h 5 0 false 4 (by decide)),
    toClause (away C h 5 0 true 4 (by decide)),
    toClause (away C h 5 1 false 4 (by decide)),
    toClause (away C h 5 2 true 4 (by decide)),
    toClause (away C h 5 3 true 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 6))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 5 6 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 7)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 5 7 (by decide))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 6 0 (by decide))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 false 1 (by decide)),
    toClause (away C h 6 3 true 1 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 6 2 (by decide)),
    toClause (away C h 6 0 true 4 (by decide)),
    toClause (away C h 6 1 false 4 (by decide)),
    toClause (away C h 6 2 false 4 (by decide)),
    toClause (away C h 6 3 false 4 (by decide)),
    toClause (away C h 6 0 false 6 (by decide)),
    toClause (away C h 6 0 true 6 (by decide)),
    toClause (away C h 6 1 false 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 7)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 7))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 6 7 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 2),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 7 0 (by decide)),
    toClause (away C h 7 2 false 1 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 7 2 true 1 (by decide)),
    toClause (away C h 7 3 false 1 (by decide)),
    toClause (away C h 7 3 true 1 (by decide)),
    toClause (away C h 7 1 false 2 (by decide)),
    toClause (away C h 7 1 true 2 (by decide)),
    toClause (away C h 7 2 false 2 (by decide)),
    toClause (away C h 7 2 true 2 (by decide)),
    toClause (away C h 7 3 false 2 (by decide)),
    toClause (away C h 7 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 4))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 7 4 (by decide)),
    toClause (away C h 7 0 true 6 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 1),
    toClause (excludeSide C (row 8) 2),
    toClause (excludeSide C (row 8) 3),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 8 0 (by decide))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 8 1 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 2))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 8 2 (by decide)),
    toClause (away C h 8 1 false 3 (by decide)),
    toClause (away C h 8 2 true 3 (by decide)),
    toClause (away C h 8 3 true 3 (by decide)),
    toClause (away C h 8 0 false 4 (by decide)),
    toClause (away C h 8 1 false 4 (by decide)),
    toClause (away C h 8 2 false 4 (by decide)),
    toClause (away C h 8 3 false 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 6))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 8 6 (by decide)),
    toClause (excludeSide C (row 9) 0),
    toClause (away C h 9 2 false 0 (by decide)),
    toClause (away C h 9 2 true 0 (by decide)),
    toClause (away C h 9 3 false 0 (by decide)),
    toClause (away C h 9 3 true 0 (by decide)),
    toClause (away C h 9 1 false 1 (by decide)),
    toClause (away C h 9 2 false 1 (by decide)),
    toClause (away C h 9 2 true 1 (by decide)),
    toClause (away C h 9 3 true 1 (by decide)),
    toClause (away C h 9 1 false 2 (by decide)),
    toClause (away C h 9 1 true 2 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 3))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 9 3 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 9 7 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 1) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 1) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 1) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 1) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 1) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 1) 3 false)),
    toClause (separating C h 0 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 2) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 2) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 2) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 2) 3 false))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 0 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (separating C h 0 3 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 4) 2 false))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 0 4 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 0 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 6) 1 true))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 0 6 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 0 7 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 0 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 9) 3 true))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 0 9 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 1 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 5) 1 true))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 1 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 6) 1 false))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 1 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 9) 2 true))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 1 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 5) 3 true))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 2 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 9) 3 false))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 2 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 3 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 6) 0 false))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 5 6 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 7) 2 true))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 5 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 9) 3 true))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 5 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 6 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 9) 1 true))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 6 9 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 3) true (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 1 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 2 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide)))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide)))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc⟩
end PEqualNP.Outside.L_meta_139063.Graph

namespace PEqualNP.Outside.L_meta_139063.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 10, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 10, v ∈ row j := by decide

theorem ruleOut (C : AndCountCircuit 8) (small : C.size ≤ 4)
    (sep : ∀ I : Finset V, ((∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
      (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)) →
      C.eval I = false ∧ ∀ v, v ∉ I → C.eval (insert v I) = true) : False := by
  have empty : C.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨j,mem⟩ := covered v
    have yes : C.eval (row j) = true := decide_eq_true (Or.inl ⟨v,hv,mem⟩)
    simp [(sep _ (rowGood j)).1] at yes
  apply impossible (swap C (orientBy C (row 0)))
  · refine ⟨small, ?_⟩
    intro j
    simpa only [swap_eval3,eval3_eq C small empty] using sep _ (rowGood j)
  · exact empty
  · exact firstLeft C small (row 0) (by simpa only [eval3_eq C small empty] using (sep _ (rowGood 0)).1)
end PEqualNP.Outside.L_meta_139063.Graph

theorem PEqualNP.Outside.L_meta_139063 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_139063.Graph.ruleOut C small sep
