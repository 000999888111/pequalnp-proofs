import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139083.Graph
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

end PEqualNP.Outside.L_meta_139083.Graph
namespace PEqualNP.Outside.L_meta_139083.Graph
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
end PEqualNP.Outside.L_meta_139083.Graph

namespace PEqualNP.Outside.L_meta_139083.Graph.Counting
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


end PEqualNP.Outside.L_meta_139083.Graph.Counting
namespace PEqualNP.Outside.L_meta_139083.Graph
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
end PEqualNP.Outside.L_meta_139083.Graph
namespace PEqualNP.Outside.L_meta_139083.Graph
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
end PEqualNP.Outside.L_meta_139083.Graph
namespace PEqualNP.Outside.L_meta_139083.Graph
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
end PEqualNP.Outside.L_meta_139083.Graph
namespace PEqualNP.Outside.L_meta_139083.Certificate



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

end PEqualNP.Outside.L_meta_139083.Certificate

namespace PEqualNP.Outside.L_meta_139083.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [139,67], [143,99], [275,130], [275,4], [277,132], [279,134], [279,36], [281,136], [283,138], [283,68], [285,140], [287,142]]
def block1 : List (List Nat) := [[287,100], [289,144], [274,276,278,280,282,284,286,288], [291,130], [291,6], [293,132], [295,134], [295,38], [297,136], [299,138], [299,70], [301,140], [303,142], [303,102], [305,144], [290,292,294,296,298,300,302,304]]
def block2 : List (List Nat) := [[131,9], [135,41], [139,73], [143,105], [131,13], [135,45], [139,77], [143,109], [323,130], [323,14], [325,132], [327,134], [327,46], [329,136], [331,138], [331,78]]
def block3 : List (List Nat) := [[333,140], [335,142], [335,110], [337,144], [322,324,326,328,330,332,334,336], [147,149], [151,153], [155,157], [159,161], [355,2], [357,18], [359,34], [361,50], [363,66], [365,156], [365,82]]
def block4 : List (List Nat) := [[367,158], [367,98], [369,160], [369,114], [354,356,358,360,362,364,366,368], [147,5], [149,21], [151,37], [153,53], [155,69], [157,85], [159,101], [161,117], [371,146], [371,6], [373,22]]
def block5 : List (List Nat) := [[375,150], [375,38], [377,152], [377,54], [379,154], [379,70], [381,156], [381,86], [383,158], [383,102], [385,160], [385,118], [370,372,374,376,378,380,382,384], [147,9], [149,25], [151,41]]
def block6 : List (List Nat) := [[153,57], [155,73], [157,89], [159,105], [161,121], [147,13], [149,29], [151,45], [153,61], [155,77], [157,93], [159,109], [161,125], [403,146], [403,14], [405,148]]
def block7 : List (List Nat) := [[405,30], [407,150], [407,46], [409,152], [411,154], [411,78], [413,156], [413,94], [415,158], [415,110], [417,160], [417,126], [402,404,406,408,410,412,414,416], [163,165], [167,169], [171,173]]
def block8 : List (List Nat) := [[171,67], [173,83], [175,99], [177,115], [435,162], [435,4], [437,164], [437,20], [439,166], [439,36], [441,52], [443,170], [443,68], [445,172], [445,84], [447,174]]
def block9 : List (List Nat) := [[449,176], [449,116], [434,436,438,440,442,444,446,448], [163,7], [165,23], [167,39], [169,55], [171,71], [173,87], [175,103], [177,119], [451,162], [451,8], [453,164], [453,24], [455,166]]
def block10 : List (List Nat) := [[455,40], [457,168], [457,56], [459,170], [459,72], [461,172], [461,88], [463,174], [463,104], [465,176], [465,120], [450,452,454,456,458,460,462,464], [163,11], [165,27], [167,43], [169,59]]
def block11 : List (List Nat) := [[173,91], [179,181], [183,185], [187,189], [187,67], [189,83], [191,99], [193,115], [515,178], [515,4], [517,180], [517,20], [519,182], [519,36], [518,183,37], [521,184]]
def block12 : List (List Nat) := [[521,52], [523,186], [523,68], [525,188], [525,84], [527,190], [527,100], [529,192], [529,116], [514,516,518,520,522,524,526,528], [179,7], [181,23], [183,39], [185,55], [187,71], [189,87]]
def block13 : List (List Nat) := [[193,119], [179,9], [181,25], [183,41], [185,57], [187,73], [189,89], [191,105], [193,121], [531,10], [533,180], [535,182], [537,58], [539,186], [541,188], [543,190]]
def block14 : List (List Nat) := [[545,192], [530,532,534,536,538,540,542,544], [547,178], [547,12], [549,180], [549,28], [551,182], [551,44], [553,184], [555,186], [555,76], [557,188], [557,92], [559,190], [559,108], [561,192]]
def block15 : List (List Nat) := [[561,124], [546,548,550,552,554,556,558,560], [563,178], [563,14], [565,180], [565,30], [567,182], [567,46], [569,184], [569,62], [571,186], [571,78], [573,188], [573,94], [575,190], [575,110]]
def block16 : List (List Nat) := [[577,192], [562,564,566,568,570,572,574,576], [195,197], [199,201], [203,205], [207,209], [595,2], [597,18], [599,34], [601,50], [603,66], [605,204], [605,82], [607,206], [607,98], [609,208]]
def block17 : List (List Nat) := [[609,114], [594,596,598,600,602,604,606,608], [611,4], [613,20], [615,198], [615,36], [617,200], [617,52], [619,202], [619,68], [621,204], [621,84], [623,206], [623,100], [625,208], [625,116]]
def block18 : List (List Nat) := [[610,612,614,616,618,620,622,624], [199,39], [203,71], [205,87], [207,103], [209,119], [627,8], [629,24], [631,198], [631,40], [633,56], [635,202], [635,72], [637,204], [637,88], [639,206]]
def block19 : List (List Nat) := [[639,104], [641,208], [641,120], [626,628,630,632,634,636,638,640], [643,194], [645,26], [647,42], [649,200], [651,202], [653,204], [655,106], [657,208], [642,644,646,648,650,652,654,656], [211,213], [215,217], [219,221]]
def block20 : List (List Nat) := [[223,225], [691,2], [693,18], [695,34], [697,50], [699,66], [701,220], [701,82], [703,222], [703,98], [705,224], [705,114], [690,692,694,696,698,700,702,704], [213,21], [215,37], [217,53]]
def block21 : List (List Nat) := [[219,69], [221,85], [223,101], [225,117], [707,210], [707,6], [709,22], [711,214], [711,38], [713,216], [713,54], [715,218], [715,70], [717,220], [717,86], [719,222]]
def block22 : List (List Nat) := [[719,102], [721,224], [721,118], [706,708,710,712,714,716,718,720], [211,9], [213,25], [215,41], [217,57], [219,73], [221,89], [223,105], [225,121], [739,12], [741,212], [741,28], [743,214]]
def block23 : List (List Nat) := [[743,44], [745,216], [745,60], [747,218], [747,76], [749,220], [751,222], [751,108], [753,224], [753,124], [738,740,742,744,746,748,750,752], [211,15], [213,31], [215,47], [217,63], [219,79]]
def block24 : List (List Nat) := [[221,95], [223,111], [225,127], [227,229], [231,233], [235,237], [239,241], [771,2], [773,18], [775,34], [777,50], [779,66], [781,236], [781,82], [783,238], [783,98]]
def block25 : List (List Nat) := [[785,240], [785,114], [770,772,774,776,778,780,782,784], [231,37], [233,53], [235,69], [237,85], [239,101], [241,117], [227,7], [229,23], [231,39], [233,55], [235,71], [237,87], [241,119]]
def block26 : List (List Nat) := [[227,9], [229,25], [231,41], [233,57], [237,89], [239,105], [787,226], [789,26], [791,230], [793,232], [795,234], [797,90], [799,238], [801,122], [786,788,790,792,794,796,798,800], [803,12]]
def block27 : List (List Nat) := [[805,228], [805,28], [807,230], [807,44], [809,232], [811,234], [811,76], [813,236], [815,238], [817,124], [802,804,806,808,810,812,814,816], [819,226], [821,30], [823,230], [823,46], [825,232]]
def block28 : List (List Nat) := [[827,234], [829,236], [831,238], [833,126], [818,820,822,824,826,828,830,832], [243,245], [247,249], [251,253], [251,67], [253,83], [255,99], [257,115], [851,4], [853,244], [853,20], [855,246]]
def block29 : List (List Nat) := [[855,36], [857,248], [857,52], [859,250], [859,68], [861,252], [861,84], [863,254], [863,100], [865,256], [865,116], [850,852,854,856,858,860,862,864], [867,242], [867,6], [869,244], [869,22]]
def block30 : List (List Nat) := [[871,246], [871,38], [870,247,39], [873,248], [873,54], [875,250], [875,70], [877,252], [877,86], [879,254], [879,102], [881,256], [881,118], [866,868,870,872,874,876,878,880], [243,9], [245,25]]
def block31 : List (List Nat) := [[247,41], [249,57], [251,73], [253,89], [255,105], [257,121], [899,12], [901,244], [901,28], [903,246], [903,44], [905,248], [905,60], [907,250], [907,76], [909,252]]
def block32 : List (List Nat) := [[909,92], [911,254], [911,108], [913,256], [898,900,902,904,906,908,910,912], [243,15], [245,31], [247,47], [249,63], [251,79], [253,95], [255,111], [267,269], [271,273], [931,2], [933,18]]
def block33 : List (List Nat) := [[935,34], [937,50], [939,66], [941,268], [941,82], [943,270], [943,98], [945,272], [945,114], [930,932,934,936,938,940,942,944], [259,5], [263,37], [265,53], [267,69], [269,85], [271,101]]
def block34 : List (List Nat) := [[273,117], [259,7], [263,39], [265,55], [269,87], [947,258], [947,8], [949,24], [951,262], [951,40], [953,264], [953,56], [955,266], [955,72], [957,268], [957,88]]
def block35 : List (List Nat) := [[959,270], [959,104], [961,272], [961,120], [946,948,950,952,954,956,958,960], [261,27], [271,107], [273,123], [1011,130], [1011,148], [1013,132], [1015,134], [1015,152], [1017,136], [1019,138], [1019,156]]
def block36 : List (List Nat) := [[1021,140], [1023,142], [1023,160], [1025,144], [1010,1012,1014,1016,1018,1020,1022,1024], [1027,130], [1027,164], [1029,132], [1031,168], [1033,136], [1035,138], [1035,172], [1037,140], [1039,142], [1039,176], [1041,144]]
def block37 : List (List Nat) := [[1026,1028,1030,1032,1034,1036,1038,1040], [1043,130], [1043,180], [1045,132], [1047,134], [1047,184], [1049,136], [1051,138], [1051,188], [1053,140], [1055,142], [1055,192], [1057,144], [1042,1044,1046,1048,1050,1052,1054,1056], [1059,196], [1061,132]]
def block38 : List (List Nat) := [[1063,134], [1065,136], [1067,204], [1069,140], [1071,142], [1073,144], [1058,1060,1062,1064,1066,1068,1070,1072], [1075,212], [1077,132], [1079,216], [1081,136], [1083,138], [1083,220], [1085,140], [1087,142], [1087,224]]
def block39 : List (List Nat) := [[1089,144], [1074,1076,1078,1080,1082,1084,1086,1088], [1091,130], [1091,228], [1093,132], [1095,134], [1095,232], [1097,136], [1099,236], [1101,140], [1103,142], [1105,144], [1090,1092,1094,1096,1098,1100,1102,1104], [1107,130], [1107,244], [1109,132]]
def block40 : List (List Nat) := [[1111,134], [1111,248], [1113,136], [1115,138], [1115,252], [1117,140], [1119,142], [1119,256], [1121,144], [1106,1108,1110,1112,1114,1116,1118,1120], [1155,180], [1157,148], [1157,178], [1159,150], [1159,184], [1161,152]]
def block41 : List (List Nat) := [[1161,182], [1163,154], [1165,156], [1165,186], [1167,192], [1169,190], [1154,1156,1158,1160,1162,1164,1166,1168], [1187,146], [1187,212], [1189,148], [1189,210], [1191,150], [1191,216], [1193,152], [1193,214], [1195,154]]
def block42 : List (List Nat) := [[1195,220], [1197,156], [1197,218], [1199,158], [1199,224], [1201,160], [1201,222], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,146], [1203,228], [1205,148], [1205,226], [1207,150], [1207,232], [1209,152], [1209,230]]
def block43 : List (List Nat) := [[1211,154], [1211,236], [1213,156], [1213,234], [1215,158], [1215,240], [1217,160], [1217,238], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,146], [1219,244], [1221,148], [1221,242], [1223,150], [1223,248], [1225,152]]
def block44 : List (List Nat) := [[1225,246], [1227,154], [1227,252], [1229,156], [1229,250], [1231,256], [1233,160], [1233,254], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,260], [1237,148], [1239,264], [1241,262], [1243,154], [1245,266], [1247,158]]
def block45 : List (List Nat) := [[1249,270], [1234,1236,1238,1240,1242,1244,1246,1248], [1251,162], [1251,180], [1253,164], [1253,178], [1255,166], [1255,184], [1257,168], [1257,182], [1259,170], [1259,188], [1261,172], [1261,186], [1263,174], [1263,192]]
def block46 : List (List Nat) := [[1265,176], [1265,190], [1250,1252,1254,1256,1258,1260,1262,1264], [1299,162], [1301,226], [1303,166], [1303,232], [1305,230], [1307,170], [1307,236], [1309,234], [1311,174], [1313,176], [1298,1300,1302,1304,1306,1308,1310,1312], [1315,162], [1317,242]]
def block47 : List (List Nat) := [[1319,248], [1321,168], [1323,252], [1325,172], [1327,174], [1327,256], [1329,176], [1329,254], [1314,1316,1318,1320,1322,1324,1326,1328], [1379,178], [1379,228], [1381,180], [1381,226], [1383,182], [1383,232], [1385,184]]
def block48 : List (List Nat) := [[1385,230], [1387,186], [1387,236], [1389,188], [1389,234], [1391,190], [1393,192], [1393,238], [1378,1380,1382,1384,1386,1388,1390,1392], [1395,178], [1395,244], [1397,180], [1397,242], [1399,182], [1399,248], [1401,184]]
def block49 : List (List Nat) := [[1401,246], [1403,186], [1403,252], [1405,188], [1405,250], [1407,190], [1407,256], [1409,192], [1409,254], [1394,1396,1398,1400,1402,1404,1406,1408], [1491,210], [1491,228], [1493,212], [1493,226], [1495,214], [1495,232]]
def block50 : List (List Nat) := [[1497,216], [1497,230], [1499,218], [1499,236], [1501,220], [1501,234], [1503,222], [1503,240], [1505,224], [1505,238], [1490,1492,1494,1496,1498,1500,1502,1504], [1539,226], [1539,244], [1541,228], [1541,242], [1543,230]]
def block51 : List (List Nat) := [[1543,248], [1545,232], [1545,246], [1547,234], [1549,236], [1549,250], [1551,256], [1553,254], [1538,1540,1542,1544,1546,1548,1550,1552], [1555,226], [1557,258], [1559,230], [1559,264], [1561,232], [1561,262], [1563,234]]
def block52 : List (List Nat) := [[1565,266], [1567,238], [1567,272], [1569,240], [1569,270], [1554,1556,1558,1560,1562,1564,1566,1568], [3,35,67], [35,67,99], [51,67,99], [51,83,99], [51,83,115], [5,37,85], [21,37,85], [21,53,69], [5,37,101], [5,37,117]]
def block53 : List (List Nat) := [[21,37,101], [21,37,117], [5,69,101], [21,69,101], [37,69,101], [37,69,117], [37,85,101], [37,85,117], [53,69,101], [53,69,117], [53,85,101], [7,39], [7,55], [23,39], [23,55], [7,71]]
def block54 : List (List Nat) := [[7,87], [23,71], [7,103], [7,119], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119], [55,103], [71,103], [71,119], [87,103], [9,41], [9,57]]
def block55 : List (List Nat) := [[25,41], [25,57], [9,73], [9,89], [25,73], [25,89], [9,105], [9,121], [25,105], [25,121], [41,73], [41,89], [57,73], [57,89], [41,105], [41,121]]
def block56 : List (List Nat) := [[57,105], [57,121], [73,105], [73,121], [89,105], [89,121], [3,34], [1587,34], [1586,19,50], [1589,1586,50], [1588,5,36], [1591,1588,5], [1591,1588,36], [1590,21,52], [1593,1590,21], [1593,1590,52]]
def block57 : List (List Nat) := [[1592,7,38], [1595,1592,38], [1594,23,54], [1597,1594,54], [1596,22,55], [1596,9,40], [1599,1596,40], [1598,25,56], [35,66], [1619,66], [1618,51,82], [1621,1618,82], [1620,37,68], [1623,1620,37], [1623,1620,68], [1622,53,84]]
def block58 : List (List Nat) := [[1625,1622,84], [1624,39,70], [1627,1624,39], [1627,1624,70], [1629,1626,86], [1628,41,72], [1631,1628,72], [1630,57,88], [67,98], [1651,67], [1651,98], [1650,83,114], [1653,1650,83], [1653,1650,114], [1652,69,100], [1655,1652,100]]
def block59 : List (List Nat) := [[1654,85,116], [1657,1654,116], [1656,71,102], [1659,1656,102], [1661,1658,118], [1660,73,104], [1682,1684,1686,1688], [1683,130,132], [1739,1702], [1741,136], [1743,138], [1745,140], [1747,142], [1749,144], [131,1682,1738,1740,1742,1744,1746,1748], [1685,134,136]]
def block60 : List (List Nat) := [[1751,1690], [1750,131,1691], [1751,134,136], [1753,132], [1755,138], [1754,139,1719], [1755,134,136], [1757,140], [1759,142], [1761,144], [135,1684,1750,1752,1754,1756,1758,1760], [1687,138,140], [1763,1694], [1762,131,1695], [1763,138,140], [1765,132]]
def block61 : List (List Nat) := [[1767,1706], [1766,135,1707], [1767,138,140], [1769,136], [1771,142], [1770,143,1735], [1771,138,140], [1773,144], [139,1686,1762,1764,1766,1768,1770,1772], [1689,142,144], [1774,131,1699], [1775,142,144], [1778,135,1711], [1779,142,144], [1782,139,1723], [1783,142,144]]
def block62 : List (List Nat) := [[1787,1702], [1789,152], [1791,154], [1793,1716], [1795,1726], [1797,160], [147,1682,1786,1788,1790,1792,1794,1796], [1685,150,152], [1799,1690], [1801,1692], [1803,154], [1805,156], [1807,158], [1809,1732], [151,1684,1798,1800,1802,1804,1806,1808], [1687,154,156]]
def block63 : List (List Nat) := [[1811,1694], [1810,147,1695], [1811,154,156], [1813,148], [1813,1696], [1815,150], [1814,151,1707], [1815,154,156], [1817,1708], [1816,153,1709], [1817,154,156], [1819,1734], [1821,160], [1820,161,1737], [1821,154,156], [157,1686,1810,1812,1814,1816,1818,1820]]
def block64 : List (List Nat) := [[1823,1698], [1825,148], [1825,1700], [1827,150], [1827,1710], [1829,152], [1829,1712], [1828,153,1713], [1829,158,160], [1831,154], [1831,1722], [1833,156], [1833,1724], [159,1688,1822,1824,1826,1828,1830,1832], [161,1688,1822,1824,1826,1828,1830,1832], [1683,162,164]]
def block65 : List (List Nat) := [[1685,166,168], [1687,170,172], [1859,162], [1859,1694], [1858,163,1695], [1859,170,172], [1861,1696], [1863,166], [1863,1706], [1865,168], [1865,1708], [1867,1734], [1869,176], [1868,177,1737], [1869,170,172], [171,1686,1858,1860,1862,1864,1866,1868]]
def block66 : List (List Nat) := [[173,1686,1858,1860,1862,1864,1866,1868], [1871,162], [1871,1698], [1873,1700], [1875,166], [1875,1710], [1877,168], [1877,1712], [1879,170], [1879,1722], [1881,172], [175,1688,1870,1872,1874,1876,1878,1880], [177,1688,1870,1872,1874,1876,1878,1880], [1683,178,180], [1882,183,1703], [1883,178,180]]
def block67 : List (List Nat) := [[1884,185,1705], [1885,178,180], [1886,187,1715], [1887,178,180], [1888,189,1717], [1889,178,180], [1685,182,184], [1894,179,1691], [1895,182,184], [1896,181,1693], [1897,182,184], [1900,189,1721], [1901,182,184], [1906,179,1695], [1907,186,188], [1908,181,1697]]
def block68 : List (List Nat) := [[1909,186,188], [1910,183,1707], [1911,186,188], [1912,185,1709], [1913,186,188], [1914,191,1735], [1915,186,188], [1918,179,1699], [1919,190,192], [1920,181,1701], [1921,190,192], [1922,183,1711], [1923,190,192], [1924,185,1713], [1925,190,192], [1926,187,1723]]
def block69 : List (List Nat) := [[1927,190,192], [1928,189,1725], [1929,190,192], [1683,210,212], [1978,215,1703], [1979,210,212], [1986,223,1727], [1987,210,212], [2003,1694], [2002,211,1695], [2003,218,220], [2005,212], [2004,213,1697], [2005,218,220], [2007,214], [2009,1708]]
def block70 : List (List Nat) := [[2008,217,1709], [2009,218,220], [2011,1734], [2013,224], [221,1686,2002,2004,2006,2008,2010,2012], [2020,217,1713], [2021,222,224], [2028,233,1705], [2029,226,228], [2032,237,1717], [2033,226,228], [2038,227,1691], [2039,230,232], [2040,229,1693], [2041,230,232], [2044,237,1721]]
def block71 : List (List Nat) := [[2045,230,232], [2048,241,1733], [2049,230,232], [2050,227,1695], [2051,234,236], [2056,233,1709], [2057,234,236], [2075,246], [2075,1702], [2077,1704], [2079,250], [2079,1714], [2081,1716], [2080,253,1717], [2081,242,244], [2083,254]]
def block72 : List (List Nat) := [[2085,256], [243,1682,2074,2076,2078,2080,2082,2084], [2087,1690], [2089,244], [2089,1692], [2091,250], [2091,1718], [2093,1720], [2095,254], [2097,256], [247,1684,2086,2088,2090,2092,2094,2096], [249,1684,2086,2088,2090,2092,2094,2096], [2098,243,1695], [2099,250,252], [2100,245,1697], [2101,250,252]]
def block73 : List (List Nat) := [[2104,249,1709], [2105,250,252], [2106,255,1735], [2107,250,252], [2112,245,1701], [2113,254,256], [2116,249,1713], [2117,254,256], [2118,251,1723], [2119,254,256], [2147,1694], [2149,1696], [2151,262], [2153,1708], [2155,270], [2157,1736]]
def block74 : List (List Nat) := [[269,1686,2146,2148,2150,2152,2154,2156]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74
def keys_0 : List Nat := [
1252011556989563116,
1274024259157868545,
1434137410068701274,
1322719995415228422,
1436369286401548977,
1204999133853786422,
1165595654701933553,
1342945224632733965,
1208471529132331524,
1263329592632439800,
1206130187977073232,
1471069267393938105,
1216817642846323861,
1321525910452765501,
1229202462628582296,
1157480564073726826,
1177692684815945833,
1165045750642511949,
1205307186708832894,
1297616142643475290,
1391665755663044904,
1361523752016548605,
1359627092363244406,
1402924360480051935,
1331992793605190409,
1187856575001502007,
1536624344279736351,
1345768584519193178,
1413041022098387884,
1184457699281171120,
1365471541987107203,
1270861723318849671,
1161094931727949918,
1179674203679797394,
1531598416382107754,
1255950899958297887,
1305481285816480348,
1393325605447975386,
1381501047517697144,
1262792546432430652,
1198531036201611955,
1281080242116087948,
1237659703352156269,
1362709925680521652,
1519491556398175518,
1343811026709955869,
1356763272140571251,
1357044544734814799,
1287527160044516110,
1287225637451752013,
1264141236494463372,
1414504877695038223,
1471350811107263045,
1269738651735594134,
1213724779447018865,
1218885471996289241,
1232035221697929977,
1334207405981545370,
1230906232887690144,
1375582990505627926,
1259090420721848624,
1534694830038831847,
1536101673155753282,
1382071070564361552,
1483732412508033084,
1386568413699941514,
1225636470100103278,
1323274002223325664,
1234281243442319676,
1517162430961444213,
1181411228259831899,
1298543440394702941,
1314818843840541213,
1364635311238476436,
1371104069409076576]

def keys_1 : List Nat := [
1274558289987281801,
1356493902744871702,
1487681980092486369,
1484013956221001827,
1306066845889709195,
1268344250988548262,
1221964528092340265,
1294557577363277010,
1278509444210636224,
1554121776671805839,
1551305995980391823,
1420420806418744726,
1339642712511529915,
1420669777066173080,
1419261925897655679,
1165314253595038644,
1160804454432629031,
1248092556116463796,
1233465889379963733,
1215727484931805619,
1163706429111918773,
1174920485759651997,
1221043340704092594,
1333632427701112979,
1264679925000581346,
1405446898136760876,
1388599494787716287,
1571794017079960176,
1233178169270251924,
1487913089731658285,
1484295499933970679,
1306363304195880076,
1276582824926933317,
1384394273600402038,
1355087082198163854,
1395571635541156072,
1237111533353271505,
1201068171848761871,
1207860276084663706,
1273744710054573056,
1442076504577024359,
1224487140664689672,
1252353302891693066,
1157164606167237325,
1216043574225204242,
1447087596013436967,
1449125762880017434,
1451075957824804166,
1475846224480453215,
1452209543391109816,
1532423243700716588,
1293169649961329137,
1456353804999152688,
1167036090914431297,
1458677620438602808,
1399527199893295506,
1267282677210186575,
1190383727987462547,
1212608703842730118,
1199115775580451075,
1183336611246358757,
1270617289449103930,
1317889280091308541,
1270043758071984715,
1325507881101779368,
1306667670978684193,
1244994285123899839,
1555247728754087080,
1552150008476280208,
1406029224016967048,
1225063231770444088,
1262462693044142883,
1396977976832610926,
1523402380644856674,
1398145597515896031]

def keys_2 : List Nat := [
1382379836901905201,
1487118497212932912,
1246120654152811316,
1227241228880482535,
1192620954978922982,
1204175584797295354,
1193766517159178508,
1208962102929948989,
1281562169356591427,
1364062929198211637,
1283839264146059919,
1260488936931193399,
1517773493579620626,
1331436927982203760,
1359292977459467539,
1395049024878154210,
1349439974740472419,
1470502252290282171,
1474444012970119966,
1347802255563875739,
1476946973946880785,
1178031613521019686,
1186988239165685890,
1187326393886191992,
1317596394291568814,
1413331019647652215,
1319871771244978587,
1499794758345237337,
1368013337071219111,
1247801670883967736,
1484577042587718212,
1207248591769416363,
1560532115651969876,
1294819611324961330,
1175158322295788317,
1299597469609185612,
1385783443984131390,
1182212857229693756,
1477228379685523905,
1572421705697862593,
1473596289018229536,
1461211801504392257,
1477819031389848711,
1462623368426857693,
1464253941150979152,
1465153415213044819,
1466842469602173844,
1467630544679634012,
1512172175942349292,
1377908749423899908,
1578052442486904299,
1549586763639334370,
1529320849824040318,
1427989162320782648,
1360717131156009938,
1543951636791461106,
1416750649879266174,
1378470453249541475,
1416127010240648325,
1390569404304106852,
1541733491464794484,
1235438966304141682,
1409649235335463763,
1351673360015192428,
1490467121580360485,
1380696628583449773,
1523996258927018792,
1543634067245528525,
1390826005398074726,
1543352179850429687,
1389418287823336802,
1513298006929003766,
1528782638629778693,
1567636079863399877,
1568198893634364364]

def keys_3 : List Nat := [
1387754806107137465,
1524277802606445376,
1529638402793518304,
1493845174446990646,
1514102641988539078,
1398416555727656193,
1398734805961712865,
1571279241544594277,
1328886394804389318,
1307221756507628747,
1418416740872487459,
1415883882443219877]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2 ++ keys_3

def boundaryWords1_0 : List Nat := [
1153484456221798401,
1608629698060181885,
1176113668006363136,
1152929410584694784,
1154891831827361798,
1152946449911121461,
1253971708442202121,
1156299210283331584,
1253150923228709225,
1255966366047306086,
1180800652956139888,
1152933891611357184,
1157706579581554704,
1152993952555688978,
1158269530322612242,
1259038945216635245,
1257655622501924918,
1260471065454805366,
1186162009226346880,
1236821256058269696,
1180805051170423086,
1152934166556413952,
1281305300214489114,
1152953398197010890,
1152923978598400027,
1161084280861888540,
1464234890433429963,
1161647247646368854,
1280431868080435375,
1221677471938641944,
1152926319986745344,
1152924005156745251,
1163336079383883812,
1397525870709236175,
1205911025052811286,
1152932571110342656,
1164743454787285033,
1181658272512344355,
1152938619900706816,
1165869354760843309,
1206123505021038769,
1197982859172773971,
1152924049761046528,
1167276732651515954,
1152969128076640955,
1347424424368500789,
1168684114996588544,
1349438878752916146,
1169247065070101180,
1398990572235408226,
1169528543000322924,
1215694547582263997,
1222803647209930977,
1170935913233248256,
1152962668663931477,
1322092569817329730,
1321284507453898752,
1324099944585732696,
1152931267856322560,
1172906230269718598,
1224139621517321069,
1176044029205282899,
1152921784098791424,
1233442731503722571,
1152925360565043200,
1174876553966235725,
1608916395716993897,
1372196009022865445,
1176002465666240512,
1152974488715920135,
1369663077832757332,
1372525463216349956,
1256791680891290382,
1152947000992333938,
1178254255096049752]

def boundaryWords1_1 : List Nat := [
1354745316380918039,
1159162677746991190,
1352817403306037248,
1355632840438227656,
1152924261019934720,
1179943105325764703,
1547645652682884466,
1180224600975861116,
1372760195926877035,
1220773399609999442,
1167667494090326016,
1152929625601888256,
1181913428116934758,
1617362363005592607,
1258481836418867283,
1186730458147192982,
1152927559655534592,
1488521472959455340,
1153003988082934954,
1183883752465191021,
1203313153300890305,
1163910506730225845,
1152924324370780160,
1185291131039985778,
1217950195687056759,
1211510151903707175,
1152926384344506368,
1187824404711026811,
1258483210808275117,
1172358329679216678,
1152928381370101760,
1190357680016650368,
1487604460326569123,
1198551445582905492,
1152929547487313920,
1191765052034019465,
1204440977352647537,
1168415343777939641,
1152934722117619712,
1193172427166290062,
1194308221788385319,
1222260627297271957,
1152933332091740160,
1194579802874900627,
1543900486460753277,
1217755928242159850,
1152926250730876928,
1196268651674693784,
1282129170436026549,
1152981087010422954,
1197676030034604189,
1199375870880966297,
1224475456300908567,
1152924187737333760,
1199083403375980707,
1467903342260626605,
1220529446591660115,
1152934584645218304,
1542577865849446568,
1153017185444480362,
1200772250866299049,
1419208583605748661,
1422077156698842036,
1163910985891447742,
1186419709831020631,
1439532729393414144,
1195775454305321982,
1152928526057021440,
1203587001592098995,
1392187673036211027,
1395048960253846356,
1546154554019939166,
1182226722372714676,
1152927226024132608,
1205275851987546297]

def boundaryWords1_2 : List Nat := [
1223584574303473813,
1152970092431016009,
1206401752749404349,
1600479980436091051,
1440883737360547861,
1194649279822561422,
1152936222504271872,
1208653550768648389,
1548970472015652225,
1223949615519236286,
1209779465657028608,
1152985760723370917,
1416677645281276108,
1415883195010572288,
1418698632143217576,
1152926524266835968,
1211749775159742672,
1423433388316132281,
1213801948013133944,
1152931969983397888,
1152926204717002965,
1493026172366954710,
1153005087863063738,
1213720100518465751,
1325480577456947811,
1198040036646322196,
1152936917886418944,
1215690425289248989,
1448767098293011297,
1192967852169101450,
1152923226705108992,
1217097801949180131,
1490425738443826531,
1215491485386932382,
1152934034755448832,
1218505174318526696,
1326915381715419746,
1218786659628671596,
1211765923816620649,
1191880985126371447,
1152936145396363264,
1220756975487930608,
1152944462449893698,
1221319928212549874,
1223025541361148763,
1176067121851924537,
1152940269571633152,
1223008778274451704,
1216833504189383107,
1163096870474481893,
1152933066777288704,
1445163603656188159,
1152934032641622016,
1506540270589452545,
1153008387203450090,
1225823524196544770,
1488176068934067369,
1180619512559435926,
1152924051104096256,
1227230901351846151,
1280447879718872427,
1159973020735897764,
1152924599249317888,
1228638277407822092,
1197131698929045647,
1164245860461051989,
1152939111574736896,
1574110761701941522,
1153024883905381850,
1230608599657992467,
1329425350299648631,
1159720133262835720,
1330293906269630464,
1333109343400731256,
1152927287462690816]

def boundaryWords1_3 : List Nat := [
1232297451497910553,
1442015753301082737,
1199732598448849060,
1152924738567393280,
1233704827154190622,
1311130232728322625,
1313964370918859316,
1353070072979259966,
1193013208114266150,
1634534496719220736,
1153039046370541568,
1235675176288719141,
1223591996007207149,
1186991045590647037,
1152933630592585728,
1237082551105114410,
1422876623115748285,
1177985770565140584,
1152922893308583936,
1238489900179255599,
1446520864756761211,
1172104345513099394,
1630030621945573376,
1152930992912293888,
1240741700109480247,
1505068209668826341,
1200502257091608738,
1152925424185225216,
1242430550327144765,
1297621564149965323,
1300450272696361476,
1467913993780789774,
1190715504210215168,
1152934722386796544,
1244119401361830211,
1418937691429127403,
1172081256104460560,
1152939117446983680,
1245526800674935112,
1350821090662228673,
1216629756494086366,
1163447431528235008,
1152929351798673408,
1247215625801101646,
1173492267658012491,
1186984998964559977,
1152923992853913600,
1248623000619307347,
1493811134745912011,
1217180474565197978,
1152931695307354112,
1250030373032415576,
1168426405265827001,
1168978297204244551,
1152927486642077696,
1251437750183063901,
1445398263385073379,
1186993245586981006,
1152934570150473728,
1253408074348130660,
1312542417975190067,
1196901632143524022,
1152934716447817728,
1254815449066951017,
1255096924374820737,
1255378424668313472,
1480301985137403735,
1206133131887771802,
1152930730583977984,
1152934426996855152,
1153038124603359601,
1676592670363529586,
1153049903903311686,
1257630198735860083,
1545604729490032457]

def boundaryWords1_4 : List Nat := [
1166165609474425076,
1152928583905669120,
1259037572018041208,
1235982598699123327,
1194098427584053382,
1152935955646627840,
1260444947726209405,
1576004714163529185,
1629867871104401630,
1152931017608663040,
1153040735305376130,
1262133796494020995,
1508451132069635313,
1207001059281600686,
1152930993449496576,
1263541172837872008,
1548420922359235077,
1206441270507995386,
1152934296010932224,
1265230021808607629,
1610345829552722157,
1481993308892120662,
1203666378154836158,
1152934718327042048,
1266918874473370004,
1480075161570395266,
1267200364751938700,
1654819356909741197,
1201406332104605838,
1152926798340263936,
1268607720925073818,
1167867990797094937,
1205585706396045381,
1185051509058961479,
1152935671004524544,
1270296572584530336,
1492690526238868671,
1199677625132384406,
1152923499973197824,
1271703948420280741,
1164491046991741885,
1219996187780710473,
1152932382670229504,
1273111321760108970,
1327746877080555741,
1190658331434287308,
1152927624349806592,
1274800169775083952,
1399241933481632067,
1176624577418100986,
1152928723358138368,
1276489020608197045,
1679591422602400007,
1176285653059502242,
1496404683932042610,
1499220134052267206,
1223374712453727440,
1679395712503889920,
1682223547481925456,
1152924543415472128,
1278740820153766334,
1223602510087431371,
1617468817007444047,
1203681909561884755,
1152934433483665408,
1446278093442101700,
1204809183908593763,
1152922126087122944,
1281555569115214280,
1573195118357063123,
1176865370867237090,
1152926522086834176,
1283525895986164174,
1575447399207192027,
1195731616178110684]

def boundaryWords1_5 : List Nat := [
1152932244929474560,
1286059172286869976,
1297913690645816151,
1176601488345006084,
1152929823977226240,
1287466544517059037,
1543360694970958389,
1486758669176537324,
1290281293862741156,
1479184606439367817,
1156360991357796502,
1406873796196872192,
1409689233328219016,
1637912471385587712,
1152938980042264576,
1292251618767237614,
1308896584085422626,
1292533102452859436,
1461170757685707305,
1192966757237653736,
1462056226431905792,
1219425130204103758,
1152934157733548032,
1294503418848711158,
1602753152007106797,
1603034695703167001,
1541110269546235452,
1601139283601653988,
1168418648486838310,
1152937467777634304,
1297036696547594751,
1260198723826050519,
1182487312181756060,
1152927486105890816,
1298444069748617732,
1155490376086425817,
1177975603740016729,
1172627460284518400,
1152926521281781760,
1153038949304205835,
1152934426996871692,
1301540296843850255,
1224733976271384821,
1181925462008397935,
1152933469297397760,
1303510618021270038,
1277363688232927666,
1304355049595199932,
1396434399259738633,
1179419537737515264,
1152926524805074944,
1306043894925898270,
1418389859760218895,
1224561637000740962,
1223154193414488320,
1224478761345353393,
1152938562222710784,
1308295693667602983,
1542239399269426095,
1223915674036863208,
1152939525067157504,
1309703068397335084,
1460049049666449657,
1186983903177474276,
1152931694502940672,
1152925242208014898,
1311673392781636147,
1572639521387414713,
1212696807344177380,
1152937610149326848,
1313080770018783800,
1491575071691993159,
1216617665892712594,
1152934432678854656,
1314488141390623293]

def boundaryWords1_6 : List Nat := [
1360971026096046829,
1361263712010240012,
1364079151827288806,
1186986102502720240,
1206977789134381056,
1635100885097132032,
1152928721647452160,
1316739944492610117,
1652579651723358471,
1189916644705566862,
1181917216593938083,
1152937742722965504,
1318428793534927435,
1311995342220214819,
1204752011602427934,
1152934433215803392,
1319836167643132496,
1466806923008708633,
1191836186117669002,
1152932919407644672,
1324621240737682010,
1406572789821206781,
1200240715863425268,
1152926191945428992,
1679971194751349356,
1153050728738408274,
1327998943078847085,
1408262189437682927,
1223434913768800332,
1223153370089390332,
1204187825319184045,
1159963122583683072,
1227555666705731666,
1172456813161873461,
1223396705873952868,
1152937610921353216,
1331939591523725947,
1268354289417929106,
1332221071752552860,
1261333213667238299,
1222787301654921376,
1152936923021967360,
1333628443687776897,
1216860510943744243,
1163912714678960137,
1152935121652305920,
1335317289666884230,
1487395298342535237,
1165357473041743925,
1152927621599256576,
1337569092959048335,
1155499928094475639,
1182477006676164649,
1153038221671215104,
1338976467772396180,
1163381571039036347,
1381806221686100037,
1219968566577594604,
1152930235757989888,
1340946791133287066,
1378710409258779427,
1381534862031348516,
1379554902911681326,
1183612115278102756,
1630601411591553024,
1223870413858820096,
1152923437965664256,
1152921874852967084,
1346013341484298925,
1346294815570153477,
1279351048150270397,
1205362517111472244,
1152929484944125952,
1152929545406468788,
1152928404277260982]

def boundaryWords1_7 : List Nat := [
1349953990938964665,
1681299101600105229,
1680415174965592232,
1282975389730554310,
1682125525220951798,
1216302577512751564,
1202532512073515129,
1152939250122809344,
1355583489149481679,
1310315563331568165,
1179676826528645310,
1152926736601399296,
1357553815899017941,
1279616725232181273,
1152928721111187456,
1358679713271149273,
1590102446096516623,
1586498671594176766,
1589314122202252806,
1165897334677046800,
1152931956832202752,
1360368566608360160,
1666101102124658911,
1628062204089599650,
1668146361833490206,
1157160340505495336,
1152931544414703616,
1362338890771862247,
1303561813157749747,
1203622540933595318,
1152933395948294144,
1364309216014988014,
1362672039303286793,
1223913478369050840,
1152929685197238272,
1152939101062959860,
1153038400555844343,
1367123963913868024,
1545068511406891627,
1154077310287085806,
1152928720842899456,
1368531338059690749,
1363236020049002861,
1181919418687422540,
1152935671542845440,
1370501664223122180,
1270349758771143467,
1215460570765983870,
1152930038458384384,
1371909039140238089,
1266972402647224471,
1218279306346627102,
1152928935691997184,
1373316413453964046,
1309193992751473215,
1172343634767380666,
1172344734295785573,
1172922390250782821,
1152923638487408640,
1377820014390260503,
1378101488526124693,
1153037531376862866,
1380353288508748578,
1380634763853522791,
1380916264113485670,
1298198465551040977,
1381197719344824838,
1298198465551040975,
1381479194321535494,
1214620462160822795,
1185872851090014429,
1152939937217343488,
1152927441768272698,
1152926479729161019,
1152927552883778364]

def boundaryWords1_8 : List Nat := [
1386545736922362685,
1408276826685842111,
1206534186706403578,
1205689693073572032,
1205934265724831419,
1152933080771903488,
1152934426996880205,
1153040736111272782,
1392456710811652944,
1394204177362216787,
1163090283504599288,
1176569071998955520,
1181356319302844416,
1152927621063217152,
1395552935219917658,
1743233835678598073,
1202551343676391680,
1152937606929321984,
1396960313211966306,
1521994847580988691,
1224560130574516398,
1152937331984326656,
1520054368811950951,
1153011686543836442,
1398649187637293928,
1197736086733555757,
1181365816377999461,
1152934168438947840,
1400619488245748589,
1205336392134977031,
1159970887127795256,
1311452527074205876,
1223016691361906702,
1203618139767267397,
1216021460963819619,
1152931970523025408,
1402589809185731446,
1269231692884706823,
1588652686209712222,
1543715033100346572,
1280442182348088522,
1270357730229891252,
1183912285576364192,
1269535585026424832,
1493589521346462912,
1404278659230540186,
1667800672229844771,
1160864735252448944,
1152933895104634880,
1406248986403033987,
1406530461710902933,
1406811934270985788,
1363245365898314689,
1183613218631712986,
1152928938913730560,
1408782262198014858,
1323276400241053935,
1200901389845266636,
1152935534070927360,
1410471111621505938,
1410752585891686039,
1650350804215326443,
1627497882749765290,
1411597037906847458,
1194924498062272227,
1181366916661379093,
1152928387010502656,
1413004386579714971,
1155518344913945025,
1172920193576337465,
1152935320564142080,
1415537658566767523,
1228702457334360167,
1758803437409412758,
1675966264054827114]

def boundaryWords1_9 : List Nat := [
1757312601041793187,
1637747255584753310,
1153038913598300160,
1417507985602368427,
1627834455345611195,
1760127763119521962,
1630450759084541640,
1152940095024332800,
1419196834303275953,
1385766387691995965,
1219969670853951722,
1152930177240223744,
1420604211320746934,
1385203781335114549,
1383787214030242024,
1386602648864785206,
1216591146600366912,
1152924541806948352,
1422293058241786812,
1422856008195204668,
1677155760647790765,
1423137513596561224,
1619391580433871067,
1619110174176790134,
1308080462350409799,
1177428329360261164,
1196842214261297152,
1214861014038519808,
1633972784356700160,
1633977185624440832,
1153038907961303040,
1427641110304469967,
1663641662425489565,
1427922587395139352,
1665554644852303643,
1195267493388615840,
1152931705713008640,
1509831777667151091,
1510113253274675071,
1510394728251385737,
1510676228947564424,
1510957703488026494,
1198326455758210857,
1667583274407552664,
1207333792452347686,
1196391749010849911,
1156874662388420608,
1152928310855279045,
1152936076666025214,
1152936076667270399,
1152936076667237632,
1152938276227781889,
1153039500201559299,
1514616878477088004,
1514898353631918018,
1658257529769690885,
1213574573333677758,
1195828661836580519,
1153038495142420480,
1656321524170831115,
1153044954892732158,
1517150128567637261,
1586763504160719565,
1216640630394978546,
1152937748396584960,
1519683402484290838,
1305852027159134741,
1205312911967256766,
1152934432950296576,
1521090774329603355,
1302193196058583571,
1304954972103860756,
1304163589617222174,
1169540163819274298,
1152931558107250688]

def boundaryWords1_10 : List Nat := [
1523061103046448417,
1520899733999740183,
1204280608205832362,
1217801027831464120,
1206250864356884712,
1217519484168832697,
1629320742367659677,
1740194033773490176,
1743036989483165736,
1152938719562612736,
1528409124011660591,
1528690602475956227,
1528972077184165843,
1529253551086872343,
1529535052085032726,
1529816526860728322,
1530379476814084050,
1610973513253619049,
1454473563640854104,
1165036427323375758,
1152924401685241856,
1532349775465313603,
1336817366973572167,
1210415746186739916,
1152935396868648960,
1454173002471187784,
1152934991396900864,
1534320098503447882,
1334566048196481219,
1207571859478937626,
1152928862143045632,
1535727476291441999,
1337381141561016977,
1334235530363142250,
1337050955382293126,
1199113454066074256,
1152930456448352256,
1539105172738815317,
1667270638899306771,
1158847139418210454,
1152930730051235840,
1540794023523816800,
1541075500712847235,
1676278319190492969,
1679093137677140138,
1690915155418464426,
1678811800139448506,
1666708444866711729,
1204563527449183908,
1204562702832240303,
1195831412293371563,
1152928249305042944,
1546142048751514994,
1160054448853975753,
1196393812709081193,
1198364068843356316,
1218928028675999433,
1214420855652614380,
1196393125581422812,
1217717328985194652,
1630599210960683008,
1630031722267021312,
1633978285943169024,
1152939804881072128,
1550645650628130180,
1229861342589592795,
1187316519806173307,
1152940079826108416,
1552053025578808713,
1201714188515927263,
1178309045757411419,
1152925288629854208,
1553741875338384783,
1375666136440407255,
1226753253299978470]

def boundaryWords1_11 : List Nat := [
1152923442263699456,
1555149250121250196,
1374259105153762517,
1377030162623849236,
1500359963442283294,
1503161746033829076,
1375103667527353566,
1226189891147137050,
1152923364417445888,
1152926247140021659,
1559371374335006110,
1213537992963531779,
1190661647031599145,
1168122760646000640,
1181353019965104128,
1152930466380836864,
1152928445894841776,
1563593496401769906,
1229301553731899615,
1197520263361593445,
1215547856027386016,
1196112819808895200,
1214140412474689201,
1163084796281226929,
1152929686273916928,
1567815648942069185,
1215228835695028179,
1718261142741919382,
1663337067339171802,
1212732007000309908,
1223870413828546560,
1205851614051332096,
1153040697924550656,
1570067423858382281,
1717943693850034877,
1203436529674879190,
1221464122340673183,
1183383430499403423,
1153038083262582784,
1152928652663965138,
1152929641328530899,
1152928541783340501,
1574571021029717465,
1384678558374912407,
1213208233393520686,
1152926740899557376,
1152937451392603616,
1153040599511729633,
1577104323575354850,
1577385773379774455,
1577667247550981993,
1661650553933514509,
1196392577587216542,
1629471110219071488,
1153037808183447552,
1659700048558650858,
1153045779727828746,
1579637597661066731,
1581044972554958838,
68719530131]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5 ++ boundaryWords1_6 ++ boundaryWords1_7 ++ boundaryWords1_8 ++ boundaryWords1_9 ++ boundaryWords1_10 ++ boundaryWords1_11

noncomputable def boundary1 := decodeF (unpack 12 boundaryWords1)
def boundaryWords2_0 : List Nat := [
1153765930981380098,
1608459411263587923,
1185304389871468626,
1152931267587629056,
1255097470915137543,
1155736260363456512,
1152945900205637991,
1252564539717095436,
1255403278621368676,
1446500936109719918,
1159139586727739572,
1448542128207630336,
1172353929820767262,
1152927145727700992,
1158832480025284628,
1259344890602930546,
1159113960538497404,
1234550828401385857,
1159958384092553510,
1279587030833792023,
1282431475066364356,
1599905623051141582,
1225262497766981637,
1173219245656375411,
1466560925837418496,
1159708034507736158,
1152938290731683840,
1162773129967349794,
1163054604378916407,
1283246961444675879,
1159173671957299374,
1152934441501487104,
1164461981353766952,
1234833609047953643,
1152928520419323904,
1165587882737365036,
1202745736580862091,
1176296916443463795,
1152932505914114048,
1166995254063755313,
1349676018021942363,
1167839689999335424,
1152968990671241911,
1347143086830751799,
1350001966178853556,
1256226738072715966,
1397864397380231168,
1400679834513220456,
1152927151365009408,
1170091481961984060,
1170372957967827012,
1322655244891423831,
1171217388109299712,
1152962393802801751,
1320122313699856451,
1322973769733857876,
1238213164196561502,
1191784500179239054,
1152927429195755520,
1173469179300270152,
1230332208443892317,
1231190378527326212,
1281560791645020442,
1172650798950121528,
1152925230105419776,
1152926178158657615,
1370507227884990544,
1176283940676509696,
1152974901049557763,
1371399288364474453,
1152975393799586570,
1177409829494788182,
1196294697178366323,
1152923983189221376,
1178817203910004827]

def boundaryWords2_1 : List Nat := [
1351649229075997381,
1354506665586352836,
1280999078643958478,
1202493056658440232,
1546519477825699840,
1549334914960696696,
1152926329650679808,
1180787528680132706,
1601318014455582959,
1355871903482594870,
1168170152047411318,
1185015383351263232,
1152931818820243456,
1183039329130057834,
1486758248689533389,
1489647647811331236,
1351368922335216814,
1203880778040082656,
1152924187468693504,
1185009652640280689,
1546712899765883123,
1163914904843845814,
1186135562042953728,
1350806590853022305,
1152926384344506368,
1187824404711026811,
1258483210808275117,
1172358329679216678,
1152928381370101760,
1190357680016650368,
1487604460326569123,
1185865142999449748,
1152924130560479232,
1192328004450873483,
1545025836611236025,
1167850194834817216,
1152928583367847936,
1193735378730299536,
1282691501915071865,
1181692359117635756,
1152934447441068032,
1195424229954588822,
1159405874431938827,
1159407869880172583,
1152933194619269120,
1398096998283227292,
1193007021163544822,
1152938973833334784,
1198801926465745058,
1489858321724318891,
1176360827536539866,
1152938010452058112,
1200209303887605927,
1543140953275385186,
1200490799030527340,
1420052939816358019,
1419824794022445080,
1422640244124779446,
1177412510559503296,
1152929682879606784,
1440658904248688816,
1152931966996910080,
1203305527152275634,
1392469079293715147,
1392796599356227588,
1395612047679783766,
1203683004577219424,
1152928659201028096,
1204994376695148728,
1194874057959825711,
1173486429632725017,
1206120287067422720,
1201066782325575831,
1158941746323783751,
1192961254579241012]

def boundaryWords2_2 : List Nat := [
1152931692051968000,
1208372078612082884,
1547844640827433287,
1152986035567722748,
1416114557888909514,
1210623890452955136,
1415320095470650281,
1418135544717280166,
1173482031921759152,
1152923226436599808,
1212031250659512529,
1488172701679322049,
1195787686959382744,
1172173155805777920,
1492463084936978432,
1495278522070705336,
1152925363518402560,
1214001574622671064,
1617651672002151013,
1152932519873458176,
1215127478222909660,
1396412683905090393,
1191837279321063540,
1152933759810420736,
1217660751906009317,
1419494250471351473,
1325226113143668744,
1328041556567294566,
1167600607238816368,
1152929685731979264,
1220194026362859757,
1197129568625709267,
1244704478729338969,
1394725208435515722,
1168982693522702586,
1152927155392307200,
1222727303412379895,
1279883830254150587,
1217394877789110280,
1223853211875520512,
1443139660342772327,
1442911241080144040,
1506753142522438666,
1505414079106252982,
1508229532867265766,
1163350857761162480,
1152936230591148032,
1226667951026499844,
1682394009022124263,
1205371168618447020,
1152923226168401920,
1228356799120830731,
1193190911816705397,
1176857671131725929,
1152924269342162944,
1230045652524142865,
1574673849127880146,
1230327148441363932,
1330551181487211133,
1155216396179734568,
1152923164428296192,
1330856993696981271,
1152965495778427514,
1232015974474371352,
1328862743944290927,
1199153980437954676,
1152932933096554496,
1233423348735635741,
1315352288659751773,
1311712016649420992,
1314527458344796726,
1163666418118427200,
1152931292620398592,
1153039085903749411,
1235393701479788836]

def boundaryWords2_3 : List Nat := [
1219651277620397905,
1224151927252582485,
1152929822365876224,
1236801050627068201,
1422313604449437509,
1182260809196109912,
1152927623812403200,
1238208422889214254,
1331679005539688831,
1189584931110518856,
1152926187917615104,
1153037986324947251,
1240460224680341814,
1505631090902716579,
1198606424150638770,
1152925424185225216,
1242430550327144765,
1297621564149965323,
1300450272696361476,
1467913993780789774,
1190715504210215168,
1152934722386796544,
1244119401361830211,
1418937691429127403,
1172081256104460560,
1153039183843196928,
1246371200672092491,
1247215622432310871,
1173492267658012491,
1186984998964559977,
1152923992853913600,
1248623000619307347,
1493811134745912011,
1217180474565197978,
1152931695307354112,
1250311850412446041,
1205018220957036599,
1177423920911876153,
1152936772394930176,
1252845123661607262,
1299031481654174223,
1203062745516212406,
1152934021065760768,
1254252498844103015,
1507886257970873375,
1206533766370033836,
1204000422876938432,
1637750544506291877,
1152930730583977984,
1152934426996855152,
1153038124603359601,
1676592670363529586,
1153049903903311686,
1257630198735860083,
1545604729490032457,
1166165609474425076,
1152928583905669120,
1259037572018041208,
1235982598699123327,
1194098427584053382,
1152935955646627840,
1260444947726209405,
1576004714163529185,
1629867871104401630,
1152931017608663040,
1153040735305376130,
1262696746447442307,
1246116591214264849,
1192913978901135498,
1152922887671812096,
1264104124607615370,
1313670929222197823,
1177990170222264506,
1152927624618110976,
1152927304262193552]

def boundaryWords2_4 : List Nat := [
1267481824426791316,
1444276143049467639,
1174604636682715308,
1152925150649884672,
1268889195699605915,
1269170671683129397,
1492690526238175419,
1199677625132384406,
1152923499973197824,
1271703948420280741,
1164491046991741885,
1219996187780710473,
1152932382670229504,
1273111321760108970,
1327746877080555741,
1190658331434287308,
1152927624349806592,
1274800169775083952,
1399241933481632067,
1176624577418100986,
1152928723358138368,
1276489020608197045,
1407123988743868679,
1168981597400072236,
1152926937658425344,
1152927236012593601,
1280429672213238211,
1203336792800724345,
1155464888810733577,
1152935960713662464,
1282118522714804682,
1168997189239001357,
1189589331791052873,
1176007195299213312,
1152937747554304000,
1284933272381280721,
1489879418603667833,
1214928127176736924,
1152938423944581120,
1290844243264287194,
1405719774956143491,
1408563058476344196,
1654543723091526542,
1204465372773462155,
1307207320983306281,
1310022758937297446,
1204750910513742384,
1152934157733548032,
1294784893825421814,
1295066368785356350,
1295629318476777023,
1295910793419916859,
1492696779710492905,
1601032287426707688,
1574324660396549693,
1213259893830582502,
1152932231239438336,
1298162594351804930,
1214037102523064643,
1177973404699983929,
1152927621330268160,
1152926315631182345,
1300132918651294218,
1300414421076252536,
1300977345511532409,
1228985659138507695,
1152923639023206400,
1302103244126810641,
1278777446678032559,
1167588517644075182,
1276237513381474304,
1279052950510739896,
1152925086762770432,
1305199471305822747,
1297918363569524955]

def boundaryWords2_5 : List Nat := [
1224478761345351858,
1152938562222710784,
1308858645602529833,
1420642346769302413,
1182493909956165894,
1168230718990655488,
1152926870281596928,
1311954869003457076,
1573202540060624339,
1218889806604402900,
1152936510604148736,
1313643718763033146,
1300735174921561269,
1155469288820179132,
1152936635460214784,
1315051091396538943,
1362952976975413986,
1315614053765145324,
1315895519344322437,
1316177019839158148,
1210100850895523929,
1163917111685284045,
1152931292554489856,
1153038261202903624,
1317865842687570505,
1494390989690684603,
1156336803746152604,
1152923575672688640,
1319273218932183630,
1247256303735915053,
1173470905842532462,
1152931006603665408,
1322369442906157656,
1406572789820899765,
1200240715863425268,
1152926191945428992,
1679971194751349356,
1153050728738408274,
1327998943078847085,
1408262189437682927,
1223434913768800332,
1223153370089390332,
1204187825319184045,
1181073771640352768,
1267228114567020544,
1270043551695741336,
1152932094304309248,
1333909914783789698,
1330576538973802723,
1155463792486777030,
1490210991238578176,
1335598765386122402,
1155499515776778983,
1172425761475953830,
1152927208745521152,
1337287615845733006,
1546750077002679769,
1164462608149905656,
1152928720305594368,
1338695017731256979,
1421775530940515045,
1172345831727038536,
1219405479168442469,
1152937873518460928,
1340383841227772569,
1163663389613343537,
1152927145947283832,
1341228264230892188,
1380971774605411106,
1341509752696529708,
1193218811924202277,
1222027196143501421,
1223434639763310241,
1160840542322426108,
1185856619589328896]

def boundaryWords2_6 : List Nat := [
1152929483601936384,
1152929545406468788,
1152928404277260982,
1349953990938964665,
1216302577513054989,
1202532512073515129,
1152926874308767744,
1355864965837378256,
1309189869583196719,
1207003263925223500,
1152928721111187456,
1359524138201281241,
1268095278897095063,
1184180563829850264,
1152931544414703616,
1364027740042998509,
1362672039303742935,
1223913478369050840,
1224996588845219840,
1631727311700062208,
1152935396329361408,
1368249861859390203,
1255712510225731739,
1174364949154103452,
1152928584175714304,
1369657240132776705,
1176028434969092199,
1152932231777370112,
1370783140510085893,
1364362469711536545,
1187876160504070366,
1152932369249898496,
1372190512220041994,
1380688361957745045,
1183359229382099176,
1152930035237183488,
1373597888195851023,
1154382824280400427,
1158886492626899013,
1219122275081932869,
1161661879387422791,
1152935396597919744,
1152931952490795807,
1628167154591933216,
1176319669572907008,
1297635660334645770,
1152938699696394240,
1152934701941945160,
1153039911410492233,
1390486388110447435,
1692004152966285129,
1691722746709131450,
1299065703959916735,
1167951155708297252,
1176850534120816724,
1164472369687822437,
1152928447945154560,
1402308335667901291,
1627268687893422483,
1602217483686346934,
1220256490045210633,
1210383990406512745,
1152926387099271168,
1414974711297504161,
1278242396831912183,
1172092261521948844,
1201346911219142656,
1152928583102697472,
1419478311514657714,
1386892356318307131,
1188444610918088942,
1152937323629600768,
1420885682942071735,
1383233525218444089,
1386039561438847796]

def boundaryWords2_7 : List Nat := [
1383515068917089086,
1165361876222083298,
1152925284567859200,
1152925284553704381,
1676592670363538367,
1153049903903311686,
1423418958552085440,
1423700434155431545,
1424263383867487864,
1228704793795674663,
1196393530566639703,
1214421123232432284,
1196111986904006876,
1214139579569800877,
1633805644458886829,
1153037945787969536,
1663078572946478032,
1153046604562925334,
1428204060929012689,
1663865863705069341,
1227879427833069718,
1152937598308073472,
1550927124264498565,
1378480199012167953,
1229005602701705338,
1152937873253109760,
1552334499215177098,
1377354642702577837,
1282685203562627162,
1227610092531425349,
1218278217622749239,
1152939667341508608,
1554304825258243473,
1379606923553301721,
1216588955529510940,
1152931695848673280,
1375903987771975062,
1152976493579715354,
1502035571181954455,
1153007287423321306,
1556275146672657816,
1226485017259033811,
1167841145556828187,
1282403866293305413,
1281842686487450054,
1209258923991761352,
1152930455374938112,
1560215796595914150,
1601692123286495559,
1154428797609795607,
1626743877249945637,
1163337546281779330,
1165908341940027493,
1152928723899199488,
1564156447276725684,
1564437923242829605,
1565000874270255077,
1565282374227957540,
1566689749111773156,
1220858129064018359,
1633818846970249335,
1153037949011238912,
1717134962614719939,
1153059801924470742,
1568660047698941380,
1743839048110000085,
1689795921301192954,
1719069387598315706,
1216110256543762118,
1152936634658627584,
1570911848620717515,
1571193348436998002,
1571756298390681650,
1663337960684569487,
1173583277236160160]

def boundaryWords2_8 : List Nat := [
1619721184058802280,
1619158096699981942,
1174904821610709094,
1152931819362820096,
1575696920401376733,
1381300996093600487,
1217801580691062860,
1220897736732180712,
1640560503069607621,
1218239538898284544,
1204725439098929152,
1152932255134273536,
1578230197074851302,
1686701964299708171,
1659961910237974709,
1626935767429285532,
1661389312722241286,
1628737867003987728,
1628911323743961088,
1152922400432525312]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1 ++ boundaryWords2_2 ++ boundaryWords2_3 ++ boundaryWords2_4 ++ boundaryWords2_5 ++ boundaryWords2_6 ++ boundaryWords2_7 ++ boundaryWords2_8

noncomputable def boundary2 := decodeF (unpack 12 boundaryWords2)
def segment0_0 : List Nat := [
1190373825587532776,
1206401754900370404,
1152941106472571017,
1234336715255632044,
1173819306074034176,
1152941163109507346,
1434978758239015912,
1436998755315265821,
1435812999834108197,
1191496633118004210,
1201335205655163886,
1152942481029918861,
1234550776593453213,
1436929761175839014,
1237714952974704933,
1244470845461697524,
1439814189656748032,
1438628023724147017,
1192621296074413052,
1197113081608524792,
1244704478716727441,
1244470828466495818,
1440330356528288763,
1152991134671167825,
1439252216707305707,
1442629626685546496,
1441443048067171325,
1193746165191939078,
1439532729393411074,
1442347410725536766,
1441504153930060793,
1219068141401850887,
1152992509228515461,
1444882403604074686,
1445445063714455552,
1444258072460526609,
1445163603656188158,
1443756434914328576,
1445727034796987406,
1190373825590678549,
1206401767785456657,
1152993883785863305,
1450512590500843692,
1157496849801269248,
1152993952555688978,
1447697909507249173,
1449668234528785437,
1448479373786088485,
1191496633121149983,
1201335218540250139,
1152995258343211149,
1450814887646793885,
1449596148015866918,
1453890840350028837,
1456143121082684449,
1452483655985180672,
1451294397676127289,
1192621296077493289,
1197113094225175589,
1456425344407068817,
1456143103332443194,
1453048408284828712,
1152996632984466497,
1461773307975586027,
1455299093013979136,
1454109422019150925,
1193746165192266803,
1462056226431902767,
1455019282990629966,
1464025245785728073,
1219068142744212532,
1152998007541813381,
1467403494872355006,
1458114530042888192,
1456924446412506209]

def segment0_1 : List Nat := [
1467687100693684253,
1466277526769995776,
1458398907062408251,
1219068126321784238,
1153041163507458181,
1644170330153455806,
1460366948331864064,
1459457721202902741,
1643370376707191923,
1460130363094337234,
1501744140487247569,
1191496633117337237,
1152930742398714950,
1646422748576649406,
1502307269483606016,
1191496633117337307,
1201335230083159113,
1153042538098368653,
1191000153336123549,
1153042342881355412,
1463227687541511244,
1191880985114113761,
1251232140147474432,
1192621296073615075,
1219068153750189137,
1191886498929385605,
1465997753536135168,
1464805196558239465,
1201335202923590016,
1153043362916683917,
1192109560753098909,
1153043167716451990,
1466324737103647831,
1193007021151332077,
1316816565702348800,
1193746165188323055,
1152931292620395612,
1654819306930245789,
1467620495527510158,
1467892003596547169,
1152921719677239363,
1252845827341296736,
1171294481398444032,
1469018118520046163,
1153802419581956149,
1302384730175775844,
1152985485850071043,
1171857862507377171,
1239622619569848355,
1171553553773375954,
1284088849777071208,
1152962668651778083,
1348550205791941074,
1175798700037709824,
1471553591243178759,
1162805152071708874,
1284088870381900909,
1154329379590299683,
1239724865259307075,
1600232110142115938,
1182205279631196186,
1257361848855257463,
1197404377818821291,
1627786010447705753,
1189234458139177088,
1177418075109552183,
1219639253903241346,
1259605749785507384,
1158858799383564289,
1257631571205566849,
1377540048102723725,
1626417325064976021,
1152926108897596192,
1377263800727843413,
1202181713777303603]

def segment0_2 : List Nat := [
1252010523296002580,
1201085822703780879,
1321534573554414252,
1194339425448055819,
1206792569305055258,
1176924876766904691,
1346039110179443373,
1154969902305178045,
1162793332688171696,
1159405808514428966,
1192896932796985465,
1276530253066068071,
1153229025541836815,
1261290820175307133,
1158279982378090516,
1200517302278737974,
1224136120046686741,
1441732292793177095,
1378394235679220246,
1154893418968866978,
1152928244282949699,
1192070651989737615,
1162775810328932661,
1189554625569710375,
1189036412348608664,
1206684139501355171,
1262145821987508611,
1445398223979484399,
1284456985551155803,
1643610612903846059,
1195998517429056087,
1626698883223625909,
1473592288410448675,
1632070257991472842,
1232591512169771321,
1474946491239888103,
1152926108931080721,
1239685829761741151,
1440883671040000098,
1189539708930584707,
1232583671085703271,
1173469529373798405,
1163060724466229523,
1189257548151746608,
1177418080242970679,
1174318483917754369,
1257912702100140411,
1193182462526038036,
1438349173862441109,
1174036050138988720,
1355314188305973705,
1181399340075020545,
1354188357051458249,
1241634639767687259,
1487041376507846866,
1190650354913136773,
1488176020229988803,
1179101496819081645,
1283246895661179335,
1262446815371506131,
1187004236713107648,
1182491849177829511,
1490425071398658513,
1220200073134915609,
1489879353593094301,
1158910958560260567,
1192070646906236935,
1152928244284305798,
1186426034708836495,
1202749655774728292,
1233705171268424399,
1173769551964295637,
1213456286109503766,
1181354258993017027,
1354745249121403593]

def segment0_3 : List Nat := [
1303559754559549559,
1351649172251848727,
1274519732569841979,
1165882828023333187,
1273451557711474972,
1261290830913344507,
1182205279632617514,
1260163545778172279,
1158576636759093324,
1194871105472164210,
1202530784997486786,
1394160678822531224,
1323274273981198359,
1163905090694353147,
1172684746375196808,
1397525816770335597,
1184744810799833145,
1392469024887111925,
1474143487127842976,
1395301285773389909,
1298804229367271646,
1474365929134518796,
1192070655581388821,
1152928244284305798,
1186426034708836495,
1202749655774728292,
1233705171268424399,
1173769551964295637,
1213456286109503766,
1181354258993017027,
1354745249121403593,
1303559754559549559,
1351649172251848727,
1274519732569841979,
1165882828023333187,
1273489073042845980,
1261290830913344507,
1182205279632617514,
1260163545778172279,
1158576636759093324,
1194871105472164210,
1202530784997486786,
1299606870721876120,
1286155034308587672,
1549533288807363075,
1252660337988857869,
1548420857853235727,
1242245490952352347,
1301562148178588171,
1179692707796709490,
1203599439042835828,
1171780810496790636,
1246116524827471872,
1262988047386288436,
1355871836759929167,
1172392690273644674,
1154361113740071195,
1177991882791268425,
1353063616954241060,
1186747500493762689,
1172914417600667735,
1178537317014220978,
1212052908196348613,
1220497702656209327,
1222465340958327110,
1207316207442948568,
1260729313364366335,
1158295300713574448,
1259605749852541305,
1206708651702046735,
1437506040140198034,
1241315095611400367,
1167849375486226489,
1220774497850069212,
1399241868975657839]

def segment0_4 : List Nat := [
1174654934759665752,
1400910388371153769,
1215186986486616101,
1393056497491448050,
1190439248743715054,
1279875930248447141,
1273756118862696706,
1280999010609856646,
1161425061504430259,
1449884622191214767,
1196280409889288434,
1300728458045682123,
1304414418728505778,
1187012620487352576,
1182491849177829511,
1490425071398658513,
1191777564295718009,
1446219547416821945,
1161648948684472334,
1177698594539540933,
1285229937880060143,
1478032475742368941,
1192070646906236935,
1152928244284108869,
1154361113740071055,
1177991882791268425,
1353063616954241060,
1273700041164943408,
1280999010609856646,
1220774497850044595,
1206684132991173487,
1163066630182531466,
1449884632662884815,
1323236893105582273,
1394725154396508411,
1284409564179706459,
1457837664606199979,
1262766777855750367,
1198810749607588171,
1189234458139242648,
1177418075109552183,
1190647331302043778,
1398095564617695683,
1174644076496523283,
1354188351380702057,
1172674026352922625,
1355314182635037549,
1191533124838232085,
1257912702100140913,
1158610721990004827,
1396682763293540722,
1215141910835437759,
1212892032382071026,
1207544488256401839,
1243867626936329203,
1323846499959132696,
1195717801165128758,
1192612640708199008,
1170733319056498741,
1174091024143708444,
1393615054835663305,
1379515820820219005,
1396412642939629685,
1477239779554181813,
1202745672090112114,
1324345888101634052,
1315352227741032543,
1159997764329590890,
1203875897497743812,
1233776497574236637,
1204174500770415158,
1171813178272350232,
1201085819953475584,
1172350017676751451,
1444289273486594331]

def segment0_5 : List Nat := [
1346944294844216449,
1202181689514657005,
1172081525597663245,
1648115308350013743,
1285020205320171908,
1231176637987721221,
1166434778883842477,
1154971206731333783,
1159139462543979184,
1199935454217122086,
1186981559870910625,
1181923186834067527,
1224783871359807662,
1259605749718381801,
1158858799383564289,
1168122465327595905,
1224147389150564738,
1686372070365611015,
1232417726538981630,
1198823257206710436,
1240546195664483112,
1152946449895392485,
1322655195615998430,
1167074969161424896,
1479718564792369851,
1171813175959531599,
1287466559229166730,
1153032761478000707,
1283862982362935774,
1298761010551009800,
1202467560140841484,
1252290074880999529,
1301848526846062785,
1156616831084404996,
1299320323205111999,
1300449997751361619,
1204161908161118722,
1206713119792029800,
1181949648318181636,
1207246458849583218,
1185856620730696069,
1213456285510026402,
1225833901026087170,
1490425055025677479,
1275727130202345607,
1489295238007734427,
1467903275340320931,
1242721784101339219,
1185292984015388928,
1299368689860555012,
1299857153852203464,
1154927846035055108,
1282691436097548288,
1188985701233537176,
1283862970401054883,
1163417855343784746,
1154927841488429173,
1216294908093014016,
1190995344084365531,
1440950552842051745,
1186477433705361538,
1163905090692972615,
1174598859552616584,
1399779871005573993,
1196047720201547907,
1396682766028001303,
1161945542030205149,
1355314188305974355,
1178303251195130144,
1352493528563524301,
1219926985441812572,
1455548768488800469,
1187850721984778261,
1260163545778172279,
1158576636759093324]

def segment0_6 : List Nat := [
1194871105472164210,
1183390280742228101,
1195427532225245209,
1348266593146990849,
1488738901430382661,
1174912506685051272,
1224139554173236820,
1160807834104213553,
1465360740394877387,
1184463745452630336,
1280999010878828585,
1304109320809254987,
1214034493749907508,
1202253784051314864,
1196856220701815802,
1381771323869348535,
1489858273053647067,
1152925010697465963,
1226112920904414352,
1152925016632227443,
1482534356968091650,
1167306758831902731,
1275926079512781972,
1152969402992906291,
1371633284924256693,
1210423146098413568,
1483939589243536297,
1167306758830502430,
1600185674670223957,
1599663319031697408,
1305480947973522090,
1152962531196248083,
1347987187941061150,
1175520592047235072,
1485344766865441541,
1158306775124562121,
1160054450518881438,
1467903273545965651,
1216329997406425159,
1465360740193009909,
1193470875686371389,
1546154488334042489,
1194311314941915335,
1224699207420532093,
1179758456447955142,
1545303326283228320,
1224139571571867648,
1161945543912828977,
1222731509342000211,
1183417080495435819,
1547844595546280117,
1486002955387392046,
1185016757758214243,
1243292633490264068,
1204437977302050177,
1192897960686728223,
1154054207742673255,
1276777600165888115,
1204431448732676121,
1448754319640945695,
1156958243974238316,
1447345432811742227,
1180835631338328202,
1154897554238301556,
1547844576352694272,
1165945976579601198,
1507320720249139389,
1254343563203498107,
1203315989572895981,
1189036412353589370,
1505068163014000803,
1159408554710069278,
1526520252473032959,
1486847518616523139,
1505908741227959601]

def segment0_7 : List Nat := [
1193465313440006239,
1223011731581931766,
1383244383923639089,
1523398873765238055,
1184744820846837792,
1154894374027797303,
1370507172232097792,
1176336911769301073,
1415551486247338761,
1210406381098266826,
1594040695171273641,
1349407619663204676,
1226979535783351841,
1324918593961431650,
1591211033041098263,
1305869283817828596,
1372477774700348175,
1384310164990640333,
1228157034793943308,
1289262947425694178,
1154894374028141736,
1180562635616165888,
1153877256398197430,
1300728441841274962,
1185096036614435171,
1545908678770189687,
1154894374030827701,
1195427551787360256,
1191491756236763837,
1261290825846244209,
1202802982354579586,
1177418080343728847,
1153252252961919046,
1399218707490107773,
1189257822562201778,
1353620118315520055,
1191204782977028115,
1258483154018239335,
1189046167343411352,
1279875958905204899,
1348265493534478471,
1230332160415264837,
1153877256399073605,
1206123439204053074,
1193812276076859463,
1448754348028879309,
1204515757971845169,
1280431799781786655,
1161375580793742135,
1224699207420530863,
1234383842724409349,
1231176641141688051,
1234552067231080877,
1680707090941073071,
1159689619467101352,
1203587979969365015,
1178561360104091801,
1257068634958877381,
1206742737184628828,
1221053639499690130,
1184742818217283727,
1496644527438975221,
1325541738332958852,
1465360722848564419,
1165041972060925980,
1497765804149518583,
1179412038676156491,
1207270435100987568,
1244814363186958811,
1748841586691400911,
1306972711790727530,
1223320654218151601,
1277733334750155079,
1486758669161248598,
1153484455181362340]

def segment0_8 : List Nat := [
1253408627138524755,
1156042124934148105,
1347987179888124265,
1168168639399686196,
1172067190338237113,
1157788839160164477,
1350239469060104347,
1225556827598934034,
1488176002747270313,
1156347657062912085,
1197410093306704238,
1169539592723751241,
1490425071398658273,
1283621552975667307,
1542577869909574084,
1245823850336223239,
1541091099815806309,
1186729496544948352,
1202181688307183703,
1199678168463306765,
1205293946751317359,
1235398692761944549,
1282120444557189205,
1488752833286476175,
1164544057040672347,
1385732579275436858,
1489289263387349049,
1154894395250909365,
1255097429351473152,
1155760924818558984,
1349675955358052707,
1167887439284097075,
1609192659707191987,
1194595950908424270,
1489858256678933869,
1246171844391317521,
1255661119817885271,
1225355752597516549,
1195427544641315031,
1181077182098338051,
1181922367199335121,
1186724822079303857,
1260163551482716247,
1174362740249358455,
1353620104591970683,
1233988979437047827,
1159405949443097287,
1178561360104099948,
1257068627979530949,
1241596158521647196,
1212892032382070994,
1289799915526574213,
1207246452959662194,
1325842868888997982,
1350855387841282147,
1166199207948124172,
1197678709721976992,
1217461672752312379,
1180818677374039217,
1152921986264686674,
1351097412070223874,
1206684133798070307,
1153001844391735462,
1449884633197838479,
1489379144671899800,
1684147002392973493,
1156941532011811646,
1172067190338237459,
1157802033048105000,
1479747438466482331,
1166527482464989445,
1181922380186812567,
1162215059918876856,
1235959028572848427,
1200218244327284758]

def segment0_9 : List Nat := [
1186426044171587597,
1186758908685258889,
1399218721012342871,
1191262094834757761,
1541661128681014119,
1227310418743406819,
1159406355870773412,
1211201466481070265,
1397525806100386021,
1386908782491750533,
1464516517967591409,
1215135316637524025,
1225262432285376754,
1266451648805925266,
1480586175150044049,
1266929610501038247,
1179155856006992058,
1387508034209304941,
1448754331725264565,
1157568121352090800,
1204714551838696470,
1278013574966595850,
1736749431982412679,
1307468378693133123,
1407971524690039689,
1166730972365168669,
1176010297053438204,
1608629629340381221,
1175774099221295183,
1371633278163165959,
1209843568550260936,
1416677592178406311,
1195147425353125891,
1219070899171242251,
1180289246492209634,
1592345866547192589,
1264774214277034245,
1216833117996581123,
1307786692163351009,
1418085033281143729,
1180524615828431181,
1594603713841815793,
1180870136238830265,
1152921986264686674,
1154055248875433986,
1202745691232321729,
1174987947114303582,
1543900421683314756,
1226481516430061899,
1280512224385388775,
1163348587069067878,
1175269284633378823,
1371070190804337419,
1209269896378069074,
1416114504819577771,
1276271937982181579,
1217960186202169607,
1288047298439377507,
1590648151269656085,
1153830598678204513,
1219070874054092373,
1288981334987944086,
1373353727713027613,
1210677752315441696,
1229504967409816496,
1353068840154493026,
1353927924531365407,
1281403019349794955,
1206517778557493429,
1152932644887298500,
1165337398321934775,
1282120471971541065,
1179412038681981291,
1679873105751085232,
1254650799209582945]

def segment0_10 : List Nat := [
1204156773780858753,
1203315970798546981,
1276776143404871802,
1224139560397697049,
1165928525791080497,
1201625149197267133,
1193822037537558790,
1546712849819779533,
1215417003679846655,
1488738885055812449,
1189876575798652976,
1261290825846243447,
1164792865902456962,
1354745249121403263,
1203028931542241281,
1168411499497308875,
1177717210121801829,
1258483154018238503,
1240752900767895863,
1193172433843545315,
1159408554710069278,
1440883692064719103,
1267322601956020382,
1508451071117379319,
1203927782989435267,
1505908721649234100,
1232595761183682713,
1352493522825048230,
1241099245318394392,
1351649166564081833,
1353644578158501917,
1212052898801514325,
1193189469730660672,
1212892029968015509,
1165142512495661168,
1487604408568783095,
1179180249677902003,
1393615076745949639,
1202249657859224266,
1167849370369590262,
1221097413305274588,
1173481960872780026,
1160817855617937425,
1489858273053647307,
1235964870837207065,
1490987936260075681,
1283327158873944283,
1543621997895381173,
1152922008868513624,
1245823850341929100,
1541091099815806309,
1163183185275269248,
1193190844841812142,
1234383842724016563,
1693659765936908019,
1200045409615508295,
1680707111846585706,
1389489201523433735,
1328023916801078971,
1226386473645920438,
1186426052323922151,
1194023931497353353,
1399779871005573999,
1189291907755569271,
1163905090659340343,
1245823850339790984,
1545587483898119525,
1189036412353523939,
1505068172140908707,
1217747133912592518,
1176059994370942311,
1172919216706867323,
1159988634368753917,
1254323627711320209,
1507320728235566317]

def segment0_11 : List Nat := [
1166810331802424138,
1280431822899803227,
1182026887426618547,
1207246452959662194,
1354489544066469915,
1679018598269895695,
1243370700716044909,
1505908741194917249,
1326603184080838939,
1677930283989455305,
1232367958491484873,
1397525802375573668,
1184744810799833145,
1465360740193009909,
1184463745452630336,
1280999014065680425,
1203964409380573328,
1281838769700028596,
1165311351854899354,
1627786011252416651,
1256318139393537205,
1633482197672707957,
1492778424628338855,
1676766849138321223,
1247062383569695565,
1163341715405034321,
1159506685937582087,
1409382901613330687,
1265607086869049357,
1172067190338237585,
1157802033048105000,
1185052002662924443,
1242855314149085211,
1207246465309160543,
1254051223625470092,
1205003861642109983,
1194877154719002648,
1479184540252702057,
1186437851924295810,
1163905081029038151,
1322389369605222435,
1406001112712642690,
1194077395364573315,
1399779871005573999,
1174598859552632928,
1216833106486002537,
1216828627662295370,
1199101562143384931,
1183322385307238431,
1221898339626053813,
1265864644920496165,
1684710780335961219,
1326168067392746177,
1396682770020959109,
1215244517221965840,
1205841413884735730,
1255665169359549626,
1408262149528858811,
1352301106449404309,
1541931418036815905,
1391346762061022030,
1407739743865389117,
1391755095850472133,
1408820264553308410,
1161146272124874801,
1222731494851339350,
1464316530669649963,
1467695074099659972,
1264396388351870150,
1466769491517763837,
1306401646024884665,
1495479510362214646,
1154894373440598197,
1217960187172757504,
1165595722919612565]

def segment0_12 : List Nat := [
1609192655815041201,
1164185177914962251,
1207246473294069995,
1325778284479713420,
1168996162341078374,
1159426835134255312,
1202181707803836671,
1222464174473146404,
1498321952517985211,
1242796621323833371,
1164495860410016863,
1308876722277216349,
1497213576010728375,
1158893023275741315,
1400348043907703169,
1172630733585903658,
1172914411963159405,
1189257822562857056,
1259038891143647287,
1187884258665066584,
1419527583763583351,
1196018170776400000,
1257912702131945495,
1158616221763391525,
1194029991155962226,
1184738418577318109,
1464516523336286453,
1182763988577694309,
1281838777984262605,
1247504317947346972,
1423433335687000185,
1163341715408167082,
1153877186403368967,
1219070874054092373,
1154055248874492052,
1449902298699972801,
1246121678032539693,
1164495860410017367,
1159689619468218461,
1542774590429746199,
1161396748640989312,
1280488019660521647,
1278193821428376166,
1203952114662158393,
1215762580136603662,
1173472204717973642,
1182789394848125228,
1163341734227317197,
1175269284633378823,
1371070190804337419,
1209269896378069074,
1416114504819577771,
1276271937982181579,
1217960186202169607,
1288047298439377507,
1590648151269656085,
1153830598678204513,
1219070874054092373,
1288981334987944086,
1373353727713093149,
1210677752315441696,
1229504967409816496,
1353068840154493026,
1496072787770246687,
1392233798133231689,
1159395443570230258,
1193172440755863807,
1205285403024683201,
1394725156812407035,
1202519927404060847,
1496893616466804888,
1392821887352934499,
1280160649255338834,
1280742786537473226,
1221319926670451552]

def segment0_13 : List Nat := [
1222448786459373625,
1276547782459298337,
1193172433843545935,
1159408554710069278,
1653685376441245951,
1234633987224039460,
1173552978407339695,
1179412038676164636,
1207270435100987568,
1244814363186958811,
1748841586691400911,
1306972711790727530,
1223320654218151601,
1350927475851743559,
1680437448617146043,
1496404680694825216,
1679363717802533045,
1222448799445966848,
1204161908166136353,
1206713120531202152,
1254650041047446059,
1749415242017720193,
1277168867248198178,
1680144230814725324,
1327283507135750586,
1228663247422093142,
1186426029086896165,
1189539708933705865,
1260729321652822119,
1153263247739416696,
1399218707490107773,
1174598859550601292,
1163905082337604457,
1195731472954585224,
1505631045587280051,
1389770541527347328,
1279875948502812483,
1388881590771871792,
1204192708395917429,
1159679729818374282,
1280999030981936151,
1165881244068947141,
1467903277785182397,
1193737101603106999,
1682393961460040141,
1233228396213940262,
1498347944586449757,
1156933760245846047,
1257912702098575540,
1168991004824850469,
1221053638425441122,
1184728530605920399,
1496644524452880629,
1161987330571317427,
1465360742074438739,
1165041972059595072,
1497765804149518583,
1226111822283444299,
1202745669774112371,
1179397813776945156,
1679018598269895121,
1225063697795183213,
1199949337737327848,
1497575739387834738,
1200782841131143631,
1210914902555000860,
1627786012326076603,
1497812814737658223,
1630609864170866747,
1236637024766460345,
1677897835361519429,
1247062383569695946,
1176004171842134643,
1155198249708027957,
1252845814556954981]

def segment0_14 : List Nat := [
1167324764173668363,
1347424367306556085,
1198816977476096054,
1489295236931851437,
1205075947532669193,
1350239468959322261,
1212046169880317970,
1488735654199743655,
1156347657062912085,
1197410093306704238,
1169539592723751241,
1490425071398658273,
1312379007241338987,
1738991748558096420,
1311149227523387966,
1170692640312832000,
1352807847448130371,
1223348532464973854,
1222777127951459022,
1464309671689323356,
1177800497906581511,
1163354590994681895,
1237646929989693474,
1392469010657944405,
1170150385075450193,
1466486635922932823,
1235692465891025138,
1315194306759976142,
1308896859338703408,
1626379123631056930,
1152933745869932380,
1329162450169442660,
1308329648686780967,
1352499915791647948,
1280436492957918888,
1600185654916968530,
1186477433705361538,
1163905090692972615,
1174598859552616584,
1399779871005573993,
1227291442616430723,
1397525802375573668,
1161663862709559353,
1464516506960138264,
1386842950487388404,
1212893903613777905,
1183333105432474206,
1683558901111066805,
1355340847373168654,
1437506040140370469,
1162494200955240685,
1218533281319237175,
1324073210614149616,
1438630703163561015,
1160275388547552083,
1299065639847366661,
1152956904214982745,
1224699207420530831,
1181702255495213061,
1463422575738307615,
1355619708946477280,
1395845414272934447,
1202199005673697984,
1462015269489996794,
1253694224646840389,
1219383893823287452,
1228927800594190744,
1179711244420251733,
1347177389983748929,
1300728454925115921,
1304674814425158066,
1185052773980062269,
1356727049104658436,
1739845425400242737,
1191777578974675669]

def segment0_15 : List Nat := [
1447627463233323193,
1242221227945271614,
1335060900301922490,
1487395298342535237,
1212046169878822965,
1488735654199743655,
1198535502497165329,
1329695163048146091,
1154610354591187012,
1601045954700871221,
1180896860559266061,
1230332139808071732,
1212613652735160409,
1176624093882263127,
1160008283709653118,
1152952436057194958,
1393868010086896026,
1280999011956617305,
1182508058620497995,
1481124165720314321,
1152922005138714804,
1156941532010598406,
1481993243376800787,
1177763803317202944,
1163354590994681895,
1192613051403300898,
1203315990280331417,
1394154838661026498,
1479184555286388887,
1163697549975068688,
1395015070309241020,
1154610354584887410,
1372195967465432629,
1176055711653711952,
1417240264669737731,
1210125180982677705,
1609192663734338467,
1288892268975243892,
1592900019936200221,
1177744974099960053,
1163354590994681895,
1329972840038101026,
1218533306605609225,
1288047298439385947,
1590648151269656085,
1176630351786742092,
1219935448454714126,
1222180911916835367,
1594040716914041105,
1180790277561733604,
1608629629340381266,
1179164034216448006,
1279875930248446407,
1160259028228657421,
1163905080626548741,
1180896860565635309,
1172104986050441268,
1173770377487602075,
1173472203879239962,
1161396904502538268,
1160008277132722351,
1165595727011467433,
1228085639111893169,
1395289680772837623,
1419527583763583929,
1160024148565348458,
1182526337160884680,
1211815681734447662,
1192897088070525889,
1292923763381239815,
1163905093176398927,
1162494200955240685,
1218533281319237175,
1202471616957936112,
1261290815746487287]

def segment0_16 : List Nat := [
1186724822076780674,
1172914411963158615,
1158273310901383244,
1197129506197324153,
1293447549139472782,
1459763468466582603,
1193188103662682306,
1257361846777483411,
1180873426984194063,
1608629629340381266,
1160529177433296902,
1207246485175263489,
1395846573615280530,
1231459139764409633,
1177710201638244378,
1600750555726008359,
1329799184303472739,
1233713483273056324,
1355874447261802570,
1395919223855636597,
1157796547502452776,
1218533299959808155,
1204719980614087891,
1237084791577735471,
1322389369605222435,
1400910375654273154,
1172630733587935378,
1168411507818890093,
1221661255873761357,
1198810743734407395,
1161375580798661474,
1467907400987144367,
1500968557692973923,
1190928323720335449,
1501681391028302552,
1646995398986663573,
1196127728216150885,
1636862504976887831,
1398145927173219174,
1219435258664835111,
1503926646639829049,
1395301287868618425,
1161945542037787496,
1222777155504440403,
1152921987021206753,
1175269284639887366,
1371070190804337419,
1209269896378069074,
1416114504819577771,
1177755696133451979,
1163354590994681895,
1329972840038101026,
1218533306605609225,
1288047298439385947,
1590648151269656085,
1153830598678204513,
1219070874056345173,
1288981334987944086,
1373353727713224221,
1210677752315441696,
1229504967409816496,
1353068840154493026,
1505079987024987679,
1310266016705949876,
1448754319640944722,
1203940150044913847,
1204714567138084213,
1185096036613058698,
1154898644905477495,
1203315997457539072,
1276776138740805754,
1224139560397697049,
1187602098997801009,
1282691464753602733,
1219633755627843748]

def segment0_17 : List Nat := [
1600750529637570104,
1173469521940529251,
1186426033768075539,
1194023931497353353,
1399779871005573999,
1189291907755569271,
1398095569817489463,
1152952499339669632,
1206684121447915663,
1197414273501884439,
1654819318037354137,
1173809960478109732,
1172084139168649498,
1160810856230195244,
1203672982993363403,
1169025296125489305,
1221890643262821218,
1161101333529702432,
1190661142675928150,
1234552067232403531,
1680707090941073071,
1182605306880655385,
1225293244096868472,
1203673183807619619,
1358122407004471303,
1185016757758214243,
1505424869155672091,
1549541808982213935,
1505621814532829805,
1224139574023210289,
1166804707995791559,
1548403951819482203,
1187615151554998595,
1507886211483758765,
1195782600917119159,
1505631045587280051,
1240832077143355520,
1546154502795617507,
1191777696183574544,
1546712852135407799,
1232675131882365184,
1200512288994951334,
1170182270322970667,
1464234843846157399,
1383747753604170547,
1154896592143585522,
1176040893543636992,
1279135754391794393,
1601045954700871285,
1180896860559266061,
1330575509877796916,
1189059496975007751,
1163905079016259747,
1186703382891688065,
1186426030815453271,
1187292446504222957,
1353070010549388659,
1181376384819687560,
1259605758107243209,
1153263110739243186,
1399779881575096701,
1194066263481511978,
1355871841222218607,
1177975324671414409,
1600750529099702551,
1192613051397910601,
1488735655274868889,
1187548571122692306,
1467903277785182381,
1166745460577243576,
1180837631399949403,
1165595714313990404,
1203673182440382641,
1178561360104091801,
1257068634958877381]

def segment0_18 : List Nat := [
1206742737184628828,
1221053639499690130,
1184742818217283727,
1487041392881979637,
1243069776264507424,
1164469679394377862,
1174063396782575859,
1232601258008670665,
1188397109923143754,
1197736019769737316,
1217129619468972906,
1281838782077621423,
1304928650864656412,
1489858273053647067,
1330532219793608811,
1152947000978374663,
1351937177205895799,
1196636437779804160,
1506736041954902883,
1312253454504383722,
1152928310856798770,
1229500359634202779,
1315352223177261937,
1165064037973881388,
1159679048965275895,
1227587355730137295,
1199101560767242453,
1156921872126931103,
1224699213697111059,
1263835771072606449,
1463422559897780799,
1287820519214936756,
1456674789830267097,
1293170407670837744,
1219383893823288394,
1304642504070918866,
1313381978535649853,
1268902189117186443,
1399218723931447367,
1159736828392202256,
1400629037025775800,
1204154695239827642,
1192328004534747161,
1219070892493579633,
1255389047939322004,
1479747442156921995,
1294507343308034458,
1217393525983774270,
1310557733876281849,
1478052682389001349,
1266999209959551142,
1478897313577464973,
1194873935206187175,
1163906932361703654,
1205643851568751153,
1311149362680664179,
1164461980315238425,
1589539363014947107,
1309461247595122692,
1222448788340064319,
1399791899235095404,
1586734783261373955,
1156687412916645911,
1193172435924983999,
1268902189117665348,
1237084800001253447,
1355040741782692127,
1223602442005000270,
1400444466209124467,
1223016691348129287,
1203618139767267397,
1164289699024470115,
1196551320185049323,
1253487862780309868,
1194873989642711607]

def segment0_19 : List Nat := [
1287264446225863216,
1481993243376800309,
1507097227683434500,
1480867687005335605,
1180867111239779184,
1163056942749222454,
1397301573475643440,
1234833540328600594,
1220774497850110107,
1449884616822358895,
1268902189117665348,
1237084808019075143,
1159185834939166816,
1163619961990644006,
1201904132051660939,
1399779884192288887,
1223095567466827913,
1176033582855708741,
1255097402189557940,
1155760924818558984,
1322655182227550563,
1171258542135791679,
1349675959384810067,
1167887439284097075,
1372195951997051571,
1176055711653711952,
1351937176719667971,
1188189239092621352,
1354199428940574939,
1198603675825188881,
1311452481825744043,
1216255024155603376,
1217393522611011829,
1190090843232088405,
1492122356104795299,
1197687300332081285,
1352493531146637335,
1173235876259483745,
1546154491420680797,
1208389598875561998,
1548970406499636609,
1165047956190588928,
1547277857196720375,
1269196028901798770,
1373902188020269665,
1168444273454407692,
1197410094649000638,
1246667933095879070,
1181956998057586926,
1214299612568752187,
1355314196628763825,
1270097493248250739,
1547852615425733823,
1263554092187762783,
1175188746834112762,
1220498254595936346,
1213464257737015622,
1178899189131407555,
1168128113981698760,
1205854820373192963,
1493263460767613081,
1498679155690537173,
1498105234630403590,
1203618133392729226,
1217686245619007587,
1159679053832025447,
1325571439319797985,
1586734783261373635,
1325194432665235961,
1199101562142786757,
1157203347103641759,
1478052682389000565,
1358697236439052302,
1206684139200103953,
1154127744298578086]

def segment0_20 : List Nat := [
1481430431969685697,
1358482836756566156,
1587569191842190863,
1205854764286968692,
1168437472981340311,
1194940930199089256,
1480586146491741545,
1289449656934637735,
1177444339356020972,
1192917133437329544,
1260729308902252647,
1398147438712721429,
1268917802716751038,
1159986011137877180,
1491559338774163456,
1508225737923580089,
1163626903698522517,
1359258538664456476,
1267806952257585559,
1270307027575070933,
1204154713420578966,
1180799898184601614,
1253408627138523136,
1156042124934148105,
1347987179888124265,
1168168639399686196,
1370507172232098489,
1176336911769301073,
1546712857704424201,
1268327894847402869,
1602753084245626921,
1257647035996422648,
1212893903880062323,
1190367918820044932,
1159406358220539045,
1169300724798345253,
1546154491420680893,
1208389598875561998,
1548970406499636609,
1157783480064077824,
1259606503317471387,
1248702923548504700,
1494373899127481531,
1508530719848583316,
1497215928579117305,
1166790332455613302,
1179703481767977212,
1330910247351275962,
1185352156756538893,
1246419649610322005,
1167882766107173649,
1176613644647456780,
1197410108221563662,
1180803888124387657,
1184215807257900601,
1269762290879500386,
1494942195578807489,
1241880455359656827,
1204743985013585275,
1508709657073377424,
316273777119271]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 12 keys) 12 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1152941185556561980,
1174896005861298182,
1154330670878003237,
1185378608048316490,
1203591749659484409,
1152947000975556707,
1467907426556711055,
1161945543908360223,
1549533288807363667,
1185106343578300429,
1222448802230392183,
1156958024197705872,
1159406358220538899,
1279926576388395045,
1548118923798626491,
1166731169426809225,
1190661160341460059,
1194423891639595298,
1260163540914106556,
1217740814241149191,
1217393518685615463,
1508997592457294329,
1257912721125607201,
1157802033048105000,
1480301947135139995,
1265887879399714903,
1481993263510086787,
1160534591911071902,
1481430437090238721,
1509963669014253708,
1203048550114666377,
1510208360615010708,
1631234792515319485,
1510692007986160104,
1666101064093914921,
1510960356972400828,
1259069734212477089,
1237953415260631164,
1601032287410012543,
1234833540329432637,
1159223570150354979,
1172627021627593002,
1280442180184314201,
1153484456221950034,
1253408627138524755,
1156042124934148105,
1370507172232098153,
1176336911769301073,
1396970987592901385,
1268327894851481714,
1602753084245626921,
1257647035996422648,
1491559338774164851,
1205075947532669193,
1487604411824169109,
1163337661961355528,
1233705168919331685,
1164185177612963843,
1196551314580250859,
1158041725731320148,
1446500890827247981,
1220853803042992151,
1548970406499636079,
1196848575407124548,
1205588341241217895,
1194394809928233276,
1399779871006486716,
1246396555788236025,
1167882766107173649,
1162545393856602124,
1219935435301463607,
1180517116821082211,
1495505073071390961,
1191491775413088672,
1217950127606453105]

def segment1_1 : List Nat := [
1180026189990097017,
1398371621542908779,
1295633029943689724,
1203592643012683019,
1155003086310211683,
1253971645710762347,
1167020061359484938,
1348550198460363451,
1175205926151073845,
1371070190804337419,
1154663750896201810,
1159679048898164277,
1294507343308034458,
1221898362561726014,
1311689131709247520,
1212893905491940819,
1205075947537912373,
1487604411824169109,
1163337661961355528,
1233705168919331685,
1164185177612963843,
1575454365830320363,
1188189239097348244,
1196551319379472603,
1248707322976400635,
1268651445135525051,
1169300724796338263,
1224699210339787453,
1172138703879336177,
1212342343027376431,
1512762201147912931,
1738758925279295427,
1170151480994272513,
1587298299649324119,
1235692465894563869,
1636302139584549115,
1330898153544004017,
1657694311870330381,
1245270655881393016,
1163369489582310081,
1168427779855962739,
1600750542135837374,
1246667933095682274,
1198241682643366126,
1514343014914199611,
1163652535979222719,
1514700488247481209,
1269794805528393477,
1333148990852576518,
1177421719926158815,
1296556830348505262,
1400910388371154393,
1169068249762717909,
1213192267793830758,
1515190316869165947,
1656568751080752807,
1280460820629665033,
1153484456221950034,
1257354635723839059,
1153785652111273984,
1196551295369201237,
1181703626882003031,
1199101547813028895,
1516331332156879007,
1163910095638667446,
1187844674556096536,
1236802577111253367,
1249472232536391718,
1181939129216503895,
1158295711302251064,
1261290820175307129,
1223016680629788692,
1152928310856794294,
1165627534495977476,
1170692643970474161]

def segment1_2 : List Nat := [
1174036048949514716,
1547277846727274953,
1253504211756675228,
1446500890827248183,
1208389598873604573,
1548970406499636609,
1163066630182531466,
1467907399108002255,
1360932141626511473,
1464516517433491471,
1400931955739406708,
1313670863641129523,
1179700939755860284,
1179417195371570556,
1324345886491255177,
1282688754360492285,
1161115821645606961,
1190661149335589974,
1163706616042913885,
1176041352098951738,
1608629629340758196,
1154095992322273321,
1202745677542711489,
1286907932178190430,
1281560723881669177,
1154338706377429445,
1172065953387655455,
1156911294395035773,
1206684127992861715,
1163066630182531466,
1238213113174974927,
1159162818475487267,
1172627023035846954,
1250031958411743276,
1186456061227786295,
1181399200892235804,
1355871846826447561,
1178269392491561052,
1179711244351496278,
1304668198511825239,
1311130181641069117,
1255953584126779408,
1164469675386232966,
1159989647948656888,
1204167063448036627,
1153484456221950034,
1221408854552368723,
1358415898970445071,
1545025771129554447,
1221351880082001965,
1222448786459373625,
1253503114193965932,
1233705168919331383,
1164185177612963843,
1543900443697451243,
1358697236440437185,
1544464607849010705,
1264135938129981470,
1163706637434778171,
1270593921001091183,
1587297821328495047,
1295078603726659751,
1216833435622727908,
1359066968595640568,
1223333683458549260,
1182762871780905358,
1361496188037218765,
1152928325320466619,
1172071629909536809,
1397272778068574511,
1159115466544951329,
1518841380167315750,
1261051749428879398,
1259415139122644346,
1234833540328599732]

def segment1_3 : List Nat := [
1156958158427992150,
1549533288807363603,
1153018196233285645,
1238213113174974607,
1159139725979840547,
1172627023035846954,
1250031958411743276,
1257912712366846007,
1297062806420951059,
1177989202931880092,
1163661332626264407,
1447345453330412571,
1187270666321600607,
1164469679328542898,
1230328844964106694,
1329988310773351031,
1493026152585355542,
1164180504837883070,
1196551314580250859,
1211197067096731988,
1491559355149279461,
1330333753988870357,
1330897263478179006,
1164180521362726981,
1196551314580250859,
1295642033239339348,
1492696728556634345,
1163627040755261456,
1177993394602033340,
1404603912692412719,
1329143954596253721,
1333638549051834644,
1492138041830248675,
1176014963822469333,
1608629629340758196,
1155479312386142215,
1254534733069590887,
1170976929703374910,
1322092511078126167,
1175774099221295183,
1371633278163165959,
1153017645070954651,
1609192652828332175,
1177420479385059388,
1323218826422522235,
1159467103721803794,
1449884629171376383,
1196835522061758507,
1331109894338184039,
1518653918082216677,
1324368152758669427,
1171805479579488588,
1197410094649000542,
1163915389521682846,
1211758503876628641,
1332237627810017914,
1332809873667780993,
1270041415185339110,
1208979212238668991,
1186981559871107187,
1186428985484693575,
1180026189992391300,
1400910388371153771,
1169025296125621119,
1185293750768030568,
1152928310855279126,
1177148350666190850,
1306414774191407475,
1280461625191239725,
1233705168919331269,
1157711253148618755,
1446500873747656859,
1519696524901176598,
1283246895661179423,
1172133208469401702]

def segment1_4 : List Nat := [
1258483147037880623,
1361514941126176904,
1172627023035846843,
1258479638135551256,
1181939129216503831,
1157175171967578680,
1260729313230139765,
1297062806420983829,
1177989202931880092,
1182770845874573826,
1305289163290538445,
1256013226928353318,
1164469678320484486,
1174063396782575962,
1198529666793705929,
1232298225865216310,
1442858194279969795,
1521383798240019740,
1497447516609830970,
1180871797886476614,
1500013965151924224,
1334495892170403840,
1221363975600238723,
1522300465089622531,
1498603086834238661,
1278758006481543730,
1261069886101893766,
1499166930846073214,
1498040891420246928,
1177128354269176186,
1497215936598401395,
1307187315700437541,
1283246895661179791,
1207318675871821824,
1206145362629252095,
1160875028762628302,
1204714567138083275,
1158273451979665547,
1258194527953662329,
1166442820723630184,
1497789116124430373,
1173469521941459033,
1191769797768290579,
1522560488045859224,
1282401719448207369,
1264396388352229482,
1408820277404918013,
1207536596090298543,
1161113072611000468,
1290906174479675881,
1204157853712762148,
1196550127658680402,
1608629634222691171,
1154338706382082054,
1154330670878003487,
1172362658134962249,
1282120444287303818,
1362433930176770521,
1217950127607419415,
1192341264278130837,
1172065953387656561,
1156676133141262376,
1541669325827104959,
1177420479389052942,
1280460819567206779,
1179392316521026282,
1409935856604656081,
1270589522891829574,
1257912702098567623,
1192917133437530285,
1186428990450212967,
1187000799932715029,
1235676664604790855,
1277899491106120057,
1400354574807692167]

def segment1_5 : List Nat := [
1229542416121762430,
1399779884225921905,
1232877305604759609,
1205601723520663599,
1295161066092146951,
1519179895464235236,
1222727924923965667,
1300154722659537347,
1232668486544757605,
1522557462813103335,
1396151555854340351,
1298495422007350557,
1161401975016722819,
1508451085347860655,
1243874009391362084,
1505345776360088811,
1250323131609612788,
1281560725660327993,
1397836345729168226,
1200862619645842714,
1204157855646794476,
1196550127658680402,
1608629634222691171,
1362433930181169158,
1217950127607419415,
1192341264278130837,
1233705168919332209,
1164185177612963843,
1206684141815939307,
1156957063416836262,
1259606501975200787,
1362932974761062846,
1283813831377867001,
1244745094659051547,
1281021346553722063,
1201642308194365591,
1181923191765864535,
1158840659656306730,
1172914548093763969,
1259057774723248161,
1407123920780304518,
1332562948212650007,
1400919665366160233,
1169025846438441056,
1166170348971475814,
1226962284863320260,
1203039672902251883,
1295097364490523078,
1300154721047761124,
1262495472929674078,
1479747434138718737,
1265872897128296803,
1742671237998359683,
1252643986145341988,
1283246895661179407,
1166442820727206081,
1231459156172144677,
1286078067671846938,
1191769797768290819,
1160808102199857196,
1205929250279322059,
1159990060482138412,
1205018153177100744,
1399247920465613245,
1688095970680796295,
1242570825772127107,
1628951234957885964,
1286457007794787623,
1740419638151544916,
1229063325476901736,
1741295053568618653,
1525374830080143718,
1224154894186508538,
1200271775976923879,
1527316842524090381]

def segment1_6 : List Nat := [
1180799898183491699,
1234833567490514944,
1362927333605257371,
1542217217526456569,
1152952642132079336,
1609192652828332175,
1194595950908424252,
1498321952517985645,
1156957063412691031,
1400354574807692307,
1161461345486106637,
1449884622191214767,
1154059568617287748,
1283813832719970497,
1266416466649354380,
1163668770386109329,
1195440102219346031,
1177421717241827351,
1270586225409290382,
1257912724949127623,
1179963650051821605,
1399779875937588075,
1159140411446915114,
1190665073325216038,
1232863494832873628,
1244977306160316463,
1200023144044933766,
1155485981026956642,
1182205301040623864,
1195737868090294647,
1192050448648069139,
1447627462157840569,
1163627040755261456,
1177993394602033340,
1159990060483653660,
1185012263963104557,
1156017734417719365,
1253971645677216105,
1168146098638180360,
1348550198426817209,
1154658390223048755,
1351383914937296437,
1169543789479190583,
1255661128173596897,
1216560000874778709,
1490987935183564958,
1406263493053198791,
1487621316513605180,
1335038365319528957,
1526722636816986165,
1446224072920211494,
1156128986217054307,
1253971645677216105,
1171523798358708232,
1321529423685751385,
1210383838742925375,
1416114504786031529,
1164526509599903945,
1417806300188074275,
1308078953964704294,
1423480878055514382,
1171822185139261512,
1181956998814098014,
1176871960539820074,
1197410087669383537,
1163964935693570561,
1193172432738308257,
1169921397532782597,
1421747085556408388,
1161391800050102289,
1449884622191214767,
1187844674553049156,
1191786290710929783,
1258479638133628961,
1282120443986546711]

def segment1_7 : List Nat := [
1158576911704084495,
1177128423942783356,
1236814041402675439,
1447345447390831549,
1184459346785362286,
1420622831394594857,
1222727939540095184,
1160008285253693891,
1178064108557910186,
1364079426639192808,
1197129499909546730,
1314276697415995822,
1189564327096152813,
1270860416020988098,
1361585596776308765,
1574011990304813631,
1490231901172917432,
1278177870405633216,
1492696736075796713,
1241386495714890244,
1219070892929003673,
1188189239097807414,
1489858278155579611,
1198603675825188881,
1572632050913490091,
1259421579847802987,
1194871106815430802,
1248987284373393657,
1574011997665449139,
1490231901172917432,
1164180504837817536,
1494373903724929259,
1198904945819889789,
1493811068626080941,
1298173111942426786,
1488735655543165145,
1363829215099252946,
1212892033410332119,
1183141934777643140,
1194588965849601188,
1223018877970956852,
1492138041830248675,
1331408120915206357,
1330282086621037180,
1282994015757140422,
1283527612209913856,
1231179796233802005,
1335899206198420082,
1490773822596079625,
1198816977473241157,
1489295236931851437,
1259333555210236359,
1408226681417086115,
1180859134373544050,
1255097429351473152,
1155760924818558984,
1322655182227550563,
1171258542135791679,
1349675959384810067,
1167887439284097075,
1372195951997051571,
1176055711653711952,
1234833553364431619,
1154658942276022358,
1233705168919332405,
1188110550633369603,
1354199421393854683,
1180250623489716241,
1323218825080185613,
1163066630181670930,
1440883686341239247,
1269196028902568004,
1373902188020269665,
1168444273454407692,
1197410094649000638]

def segment1_8 : List Nat := [
1246667933095879070,
1182511632954323182,
1331391004343194503,
1220763712277950567,
1269816155692339837,
1364371345245701313,
1202768895751492326,
1364934365296407247,
1270118528456519899,
1163708838405735615,
1185304812892876911,
1172914543396483303,
1334222663983657133,
1574324611960898167,
1162258902475558927,
1354745254053417259,
1227803063147978774,
1169010189687881773,
1404885111783854155,
1353620109993783351,
1182243694558273556,
1196000098896326806,
1202476019680956464,
1231459159158633463,
1212082458325962778,
1178064110332712103,
1230077329683882058,
1173472203879240317,
1160803433337827631,
1336223981858947531,
1153484456221950034,
1257354635723839059,
1181641779120779278,
1233705171603964959,
1157711253148618755,
1280460805338656923,
1191777580651848587,
1447627455145316537,
1157450876119576611,
1205841416568267802,
1258480605222690849,
1181939129216503831,
1157169811395408440,
1260729313230139765,
1160003184460566549,
1276787334406209619,
1372502925474481522,
1280179678239769180,
1282431203107701368,
1170695867024277966,
1320403592565490261,
1175493036543938626,
1369944359650530053,
1179412038677467219,
1324368148497092784,
1176607047780733260,
1219935436107539214,
1361783168105779327,
1364652957661364865,
1152921506268528804,
1446500885089116303,
1163630542475043467,
1204714567138083867,
1243924306745585802,
1507886192153572587,
1156666662422884759,
1202181708340277439,
1232368853486334340,
1442858206391444483,
1232590472137826560,
1281843035219660966,
1330282086621004226,
1159958386777571782,
1178012361966391760,
1238213444711731474]

def segment1_9 : List Nat := [
1219665574705345147,
1409117415054627725,
1259345440458040053,
1164461983720243572,
1235959034142875939,
1158571482915762300,
1181634839623897470,
1203612984066388342,
1177187934990762083,
1199135104492921203,
1157203347103641759,
1679591356618727797,
1336448835343102086,
1193172433876676633,
1165941028188975206,
1447345447390830781,
1213161072438771736,
1168412188000694905,
1234293680441299021,
1634545120656680691,
1230329942587552035,
1224139560431506039,
1187603206361165873,
1282691464753602733,
1161426162372571159,
1654819295957500079,
1172138703882653854,
1206684123326861615,
1182488473368330265,
1207270435086868600,
1191510033768124891,
1747730045899903857,
1365845578951103042,
1163669580757864535,
1179950182859829369,
1397808657781138283,
1182211809794809876,
1163339381457727638,
1160259028233056317,
1230332158279798789,
1366298917088477216,
1680144204388652709,
1255225983769489899,
1152928310856492340,
1154635850837012521,
1159406358222538293,
1181641779118034959,
1176047206575170591,
1157497329042575406,
1168412183420306454,
1154349702634246163,
1200782841136492831,
1165311285836152860,
1232583669676380299,
1201619287506313238,
1186428985753002071,
1158858799383564289,
1195149904213787009,
1160259028228657200,
1201058746743431173,
1224699204216434868,
1208666675639488709,
1283246895661180287,
1197516807725445120,
1449884633197840025,
1336257718595432462,
1206123439204053074,
1226699630617546823,
1548403966281410393,
1157521521003311153,
1204714551838696470,
1191882635283173488,
1280999010879250615,
1174128268328382755,
1280431799782654409]

def segment1_10 : List Nat := [
1190650357962392304,
1259410611538457027,
1275649406091763799,
1282120445932064841,
1179412038681981839,
1207270435100987568,
1365567406697615835,
1681272535903381569,
1366396364970590651,
1545604679336067317,
1170187687052009501,
1538263706789019896,
1281867975323582924,
1372760127207518290,
1183333174468792392,
1202181694715719705,
1182508263419998244,
1169003924438347896,
1230333248899682640,
1331678947440419447,
1163653234400153874,
1164461980314476924,
1159405946171732259,
1172071629909872655,
1236802564444533039,
1312803076738146337,
1261290820074549367,
1176034134914740981,
1153593649909465187,
1253408627138524755,
1156042124934148105,
1320966405147058537,
1171539742251380800,
1347987179888124505,
1168168639399686196,
1169010453574492857,
1183333174468907222,
1155490317920718873,
1259890320479826196,
1330551113457361537,
1152965422661145155,
1609192652828332175,
1200556682669404391,
1228085632451199925,
1229266716450337015,
1422023280777040823,
1157712428051513765,
1201345171284127899,
1299033199657447938,
1610072602104533030,
1177975325714637199,
1230332139808071959,
1165315888028688458,
1331958704464130121,
1366856446692344720,
1217950137218593387,
1409921844312969365,
1542217205948224103,
1264964695088353559,
1543360660666274029,
1528424317758320765,
1663890330473134035,
1194649832319972242,
1323218825080186221,
1216828626953490450,
1544464607849010531,
1205909103498408851,
1438630729240248473,
1411103467865273236,
1629803202118166242,
1529255006996869263,
1487058281470075107,
1259695427916550360,
1206974344216605861,
1411886385988559609]

def segment1_11 : List Nat := [
1324368152758669413,
1156342032016085320,
1350520727996215662,
1245540935103275234,
1211758504814211294,
1412523968883986491,
1326326053295993457,
1282775343584989831,
1608629629340758098,
1170398449538125830,
1321529423719297627,
1152962806122098753,
1609192652828332175,
1222464174471528508,
1543900421683315643,
1173213749071949841,
1159965803748700765,
1196030405245620393,
1203313090838458391,
1199659476384624867,
1278777380894270831,
1182769674325389809,
1177445152263684184,
1298726169693049230,
1182516166697472041,
1153233433787863616,
1543360644690948477,
1230392204424851732,
1331109886788956791,
1237126440701104336,
1423433330352178111,
1281855467827216554,
1327736645346844757,
1198250453872304647,
1217950130308133047,
1201905231043260537,
1276530278317195383,
1194903553938190566,
1261290820175308137,
1177975325714637199,
1600750529099702551,
1213468530357383241,
1191769797768290915,
1231215190083932204,
1210100785601905276,
1182205301292970744,
1195737868090294647,
1295632962297225235,
1326607584276336873,
1322163221758562496,
1459763461806195125,
1412738585498223126,
1185294223114473648,
1199969682813505866,
1219964854753047920,
1188675782752133534,
1328906734864535761,
1172347218384507112,
1255097402190643900,
1155760924818558984,
1349675955358052707,
1167887439284097075,
1214037045496996531,
1311402435849065102,
1219964847807579321,
1176863440665784324,
1494942200441897329,
1168427779861901952,
1215431560796185278,
1214298512402550823,
1490425071667901617,
1219413244240597631,
1543703898396976496,
1183896124419735651,
1206684141648490675]

def segment1_12 : List Nat := [
1292824394922913958,
1543360644690949199,
1309797902318838258,
1530678038295257316,
1392197646020853875,
1546459545484682070,
1152928316564931416,
1187273754398113963,
1224699212858512755,
1156639986902634693,
1301283167634481343,
1154070432098873344,
1301848503475089601,
1203622877320319514,
1223306882019742554,
1278758210157400429,
1547844595680358479,
1220571433002119730,
1156891845155926338,
1180793169971081955,
1351937190845751296,
1155198249714536454,
1252845814556954981,
1167324764173668363,
1347424367306556085,
1175493036544331830,
1369944359650530053,
1154338706378756179,
1172065953387655455,
1164246134920622230,
1214573137745232107,
1177420479387709779,
1350239462114070907,
1183333174467809298,
1159405959073402905,
1174043683086684251,
1196008754883600440,
1278192790027342170,
1155518280372269289,
1357559939664744907,
1611782549684805737,
1293742084258041957,
1547299031423894025,
1308370947905786510,
1546750022663882087,
1237148292186058983,
1611219545103340479,
1235409906120987549,
1300728441873588309,
1178280434651746738,
1163653246413411021,
1316471044447765821,
1186428985753002247,
1308894313075532175,
1355871846826447799,
1178882626258358603,
1154330680542696134,
1207827281458982946,
1167882917201522902,
1208092046372565365,
1393040352978960711,
1245270655881393470,
1255942183888143041,
1216588589386424375,
1219935436375625886,
1180521515197272103,
1495505089996890353,
1270118528456519899,
1414456382130226367,
1153484456221548999,
1322655181053269587,
1171258542135791679,
1417240261716877907,
1210125180982677705,
1193172441997558691]

def segment1_13 : List Nat := [
1169921397532782597,
1543900421683314756,
1221908920042893329,
1323218825080185773,
1183333174467809298,
1454473505475219481,
1270598868018458976,
1200512285538635942,
1184449679484678255,
1217992255078322311,
1298730566144791184,
1187032136636411993,
1299027290356740349,
1452221912126329212,
1194956319036306755,
1331678947340010857,
1259925913813373202,
1177128426323141249,
1250605218618695713,
1210124631812301005,
1532676144627757463,
1336254509096756267,
1192400729222947070,
1199102780639924416,
1213165052430665032,
1207902171695452793,
1231236497267888541,
1334003109069107830,
1334256126797406275,
1228957616208208070,
1534897412505375648,
1337943964968607851,
1163711378644071760,
1275715118924825010,
1234833540328599930,
1152952231139143710,
1445398213172334735,
1299027290353758276,
1196866790345499004,
1228924559236096001,
1219665574169157717,
1267512411805102269,
1277661941851960331,
1224209861181464830,
1199949338808090792,
1302977845110460825,
1176033468134547897,
1164573235518373987,
1193172433913909539,
1169921397532782597,
1421747085556408388,
1157802033048105000,
1259606519962132635,
1200492495470543019,
1159405950751339445,
1216828626953523215,
1544464607849010531,
1222738433635708996,
1189839053387948040,
1413007211592823426,
1182521527352971321,
1232327501301650158,
1460104386344846339,
1211533656537321802,
1422876570452927417,
1408285351408898153,
1202745683733028978,
1354756724267683844,
1545025775428284674,
1536937971989156243,
1163711363108806661,
1186995852918091937,
1181923186834067527,
1194956319032307886,
1260163544469607785]

def segment1_14 : List Nat := [
1199954283069960234,
1205293928430003562,
1227853646789108089,
1407123924152074285,
1334757574143086635,
1180793170016616774,
1234833567490514944,
1183333174472822790,
1193172442198741017,
1153785652111929412,
1228085632451200597,
1537729500370678007,
1279960734984966601,
1160814488851359065,
1192049551218561096,
1282121343495606793,
1187003068295999545,
1217961672997777441,
1421181467019506611,
1159179997021991211,
1163619974943252774,
1281948653095797157,
1163358852106219605,
1173750996918169689,
1259350267531661586,
1152928315520876994,
1154669936855429206,
1224139554175108661,
1364948785114362055,
1548403951819481965,
1226679839043268931,
1444276095486953305,
1183333174468202641,
1159405950751338521,
1183909384665059365,
1505631045587280051,
1220853803042992151,
1548970406499636079,
1262145821987508611,
1193172434044470511,
1197516537769980310,
1445398213439653529,
1179412038675460101,
1186468843334570160,
1309987371844637025,
1400910380116561977,
1230459417883316585,
1631735327063106167,
1153331696062788340,
1199935454219104637,
1192895832413401249,
1680745518551117927,
1180039242836775167,
1504782824107058027,
1232308791954514232,
1200226704003425283,
1174620985375289730,
1397808657630053225,
1166449211098095720,
1231459143320252453,
1173545526268809242,
1232302551836250387,
1172360046089609677,
1221327717755285642,
1228203908576031211,
1546993031877932405,
1244976473965937083,
1180790360421705392,
1224139554175107072,
1165945976579928263,
1203598775017877693,
1159491294788792430,
1206684142151684351,
1215981726280970438,
1204465306312311903]

def segment1_15 : List Nat := [
1185086004660237218,
1464234845219128695,
1228092091483504735,
1758674850207437042,
1757539342727829332,
1180818894561568876,
1280999010613211136,
1226679839038448076,
1203598759180179289,
1161396884351324268,
1193172434044469423,
1197516807732162966,
1190668635346097817,
1276325128296349785,
1758438257522258183,
1415966620505481930,
1228651009668707999,
1197824221133715562,
1232425157121247008,
1152928315493336872,
1267210172043055110,
1668366537303439095,
1154444949344678470,
1633998140113953055,
1416792549736207229,
1230050738153302121,
1317021692132336987,
1666101034008815267,
1539230666800590896,
1364079151690110313,
1152991748532708074,
1207542310372987799,
1438349169334498291,
1227804296725685598,
1362101943550668845,
1279680842568734047,
1154891831106642376,
1253971645710762347,
1164486786569089034,
1417240263495758115,
1210125180982677705,
1164525972205912995,
1179142044048388367,
1206123437678707143,
1187579014051639334,
1282691464753602733,
1183333174468137898,
1280431815282823193,
1183932475680845977,
1202181695757996211,
1152952231140323364,
1652579612919160975,
1181753669782704286,
1238213112638477343,
1540262958818127885,
1186705720310358394,
1165592690197897303,
1207270435086868595,
1309985172670517963,
1178012361178808377,
1367973128743539384,
1205585640545833037,
1258196931256152185,
1418953159501762663,
1315464582343233636,
1364934385464645509,
1211511802785640679,
1422313551747957689,
1540864053668664061,
1277679451627607849,
1409396554692866859,
1627834417820350295,
1541769639090247012,
1235959060015134583,
1202791574168957216]

def segment1_16 : List Nat := [
1177461808044614351,
1256623684955070476,
1666708381139822241,
1216584122725896484,
1757875999497441438,
1297367234909872437,
1637936632574799977,
1407440790548750675,
1215183374117405423,
1406581939128500394,
1185910500120027408,
1346442919904211495,
1228413301546602945,
1159712715284649320,
1189534159782085655,
1314604905410908328,
1679606434036060899,
1263289735971951977,
1204174354476339717,
1404114511256548714,
1650350766953740067,
1411162983428670178,
1200258300236973794,
1241026816822076310,
1277088599555858599,
1303259048583066200,
1282399995554731373,
1547844576352694354,
1194311314940735537,
1203598769078297981,
1159491294788792430,
1206684142151684351,
1215981726280970438,
1189839068318819423,
1282753148385964673,
1447345453196686419,
1170104122977116189,
1222448781862674680,
1179757905802915954,
1282399995554927982,
1547844576352694354,
1194311314940735537,
1203313087601096061,
1208389598877003898,
1548970406499636609,
1250388747401883648,
1547299012360483001,
1161180428473036861,
1221603621368886354,
1180823538203828491,
1257354635723837440,
1161375580799848454,
1233705169724690607,
1262205201013731396,
1203598772670051567,
1240461805479473262,
1176034069914383589,
1267494808881647739,
1507320717834093579,
1544202718879454573,
1281932640399962169,
1206125223477944474,
1237084792718278727,
1159133402865578060,
1199935454217122086,
1192896932797444257,
1506192049987838055,
1164769635771257087,
1504782824140525951,
1232308791954514232,
1200226704003425283,
1158576911702782338,
1163339379797033334,
1173750996918169689,
1152946725594632466]

def segment1_17 : List Nat := [
1323784800821457420,
1186231211033411584,
1386271072319439551,
1180823536310219002,
1300414408226296351,
1153034964105822307,
1181966276848136716,
1152927145947267446,
1155761062291107896,
1253408627071422819,
1185613903419584519,
1321529423685751391,
1177169791491067967,
1324062904802378099,
1158840660662222965,
1256505126793847169,
1237937874625232943,
1177462535809073535,
1158577186280001551,
1163638315795191154,
1152927140761797126,
1155761062291107896,
1253408627071422819,
1168169465122566151,
1348550198426817209,
1164510014407921715,
1235959054577197347,
1268894005929877526,
1350239457786450107,
1169543923227164727,
1255661128207192287,
1190931622369099788,
1197678714841407605,
1183331044402327780,
1164490157212078261,
1363265021905461751,
1602190221968425477,
1304182977047253639,
1154375841569190409,
1339011862678880290,
1545674832175423589,
1280742755933065254,
1281305568884826181,
1254534733271105536,
1155197974865129482,
1322092507185574245,
1170976792297992308,
1322655186187186775,
1158273311068794921,
1299031416004714873,
1177420479387373782,
1324062904802378107,
1158840660662222965,
1332836794756493697,
1166176117482508306,
1333373080110788768,
1187844674553712745,
1238221068665098615,
1162219667311468566,
1159421200099885126,
1366023694595895599,
1176865434505314684,
1230081733903618287,
1280431799785693821,
1204181699188445461,
1164514411766419560,
1231214914738532628,
1172425211581141762,
1156042950338150482,
1253971645677216105,
1186160497147662344,
1347424367340118719,
1167042876898242612,
1489858256678933179,
1169329175749308433]

def segment1_18 : List Nat := [
1215979401624384189,
1158070590122094651,
1197960736870023533,
1205076773776781351,
1487604395180855445,
1205090446926819460,
1279589993389277240,
1168684110954930258,
1252845814590517615,
1154916362432704521,
1323784797012894059,
1170695592182362177,
1350806532249608789,
1167605689446273078,
1349675960928252599,
1209843431144853708,
1418388501024248743,
1205582821624295624,
1228085647299642051,
1248356573378228471,
1259606501975200459,
1244184271690322165,
1422892158264762640,
1183650656505548858,
1490988692138078432,
1171821904540791132,
1186433110683112032,
1158014511541456996,
1197960736870023533,
1182542420085543207,
1490425672391356881,
1158273311069172014,
1163713429354467705,
1201618258660192837,
1257912717669474391,
1178280434651123803,
1352775066538033869,
1205853509468643432,
1488735655274627225,
1217942853612368082,
1280431799783138227,
1200803999469228201,
1177711782707028924,
1447346949192122947,
1256226669350690885,
1155479174980734987,
1255097408178651495,
1171259092764037186,
1320966405079958099,
1168169465123549246,
1348550198426817209,
1177176388359901235,
1353070016119681395,
1248356573375852668,
1259606501975200459,
1183650656505548858,
1355325930981273824,
1185895859450400840,
1355871836760350928,
1156324287239950357,
1207246451902861680,
1163910024607691111,
1199101549156163743,
1183322385307238431,
1352493522825048245,
1163689709445132302,
1260163540914106556,
1178843041325961306,
1213816034517926600,
1225838305309454524,
1546757931038418087,
1168684104680964201,
1252845814590517615,
1154916362432704521,
1323784797012894059]

def segment1_19 : List Nat := [
1170695592182362177,
1323218823436034645,
1188683122265686083,
1255661118780604623,
1235967618642804748,
1155499938849210489,
1247218452104582517,
1329425283075551305,
1238251789156307221,
1557138685866091131,
1279589993389277240,
1168684110954930258,
1252845814590517615,
1154916362432704521,
1349113286020784491,
1167324489330667573,
1373333602967954101,
1175773961815887955,
1372195953272226567,
1188209034127126568,
1372760152358482139,
1180522547770359892,
1495505644853645551,
1183650656505548858,
1576004649184637152,
1166176117482508306,
1283814586353610912,
1213240650901352487,
1447627457599857273,
1159990199196226935,
1163713761392062916,
1185306867162501385,
1572639477718012135,
1404663015404179800,
1195171432201524406,
1271151512060256767,
1488172652975435993,
1176007195299209986,
1254534733271105536,
1155197974865129482,
1350806528222851429,
1167605689446273078,
1349675960928252599,
1176055849126260986,
1370507172164997891,
1176619074192453711,
1220200762576622352,
1169330691962179965,
1215979401624384189,
1217482566056931387,
1256505126793847985,
1272277821783932975,
1196008774076089535,
1337089230669451780,
1258758718366455257,
1168684104679924092,
1252845814590517615,
1154916362432704521,
1323784797012894059,
1170695592182362177,
1257354640958415445,
1171821904539037737,
1186433110683112032,
1156324287239950357,
1197678708647981424,
1187844674553377070,
1181966278726861175,
1258495445961891855,
1552618244278411335,
1152927140763455542,
1171259092764037186,
1320966405079958099,
1168169465123549246,
1348550198426817209,
1223338284540448819]

def segment1_20 : List Nat := [
1369944359684092687,
1175211149267857489,
1414988673699332875,
1300759986027786442,
1256226685104980911,
1155479174980734987,
1255097408178651495,
1196598713805910102,
1421747085556409187,
1166176117482508306,
1423433321627676832,
1229204049484939370,
1418647985902801847,
1300995969463157060,
1419494181904077759,
1393929577822392782,
1422023280575549465,
1220204675845898661,
1641939914416689309,
1166731171145896877,
1219658428381824091,
1339314923498411387,
1215157027509621549,
1410241113830020476,
1269223683094206103,
1172630740195262609,
1260163551482717037,
1406867678050890674,
1268651437619229419,
1180372683642613847,
1220486850884748045,
1339596535940182114,
1351083679543436079,
1419768521043083373,
1215694485861716801,
1173237118075335430,
1211476350142263901,
1158882027538706666,
1225262430960308609,
1272608916135866687,
1364925433374150781,
1237955479176081447,
1353620109993783679,
1185293749445890125,
1159405810126967015,
1420048337994018937,
1758438239877194535,
1163384802382401551,
1400348056859575141,
1169014370652872724,
1213170552437900134,
1371638078746091676,
1166176464519446573,
1335345408096833579,
1267532204006634215,
1282757473102819389,
1156592228269949058,
1340716107396411919,
1384077750787154723,
1338441150145380927,
1630681230841102548,
1416248301797897600,
1633745191086741603,
1420659814585767297,
1383233469989634873,
1223024320399164061]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 12 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
1152927140763456923,
1155761062291107896,
1253408627071422819,
1176337739219906567,
1371070190770791177,
1210395933656764496,
1416114504786031529,
1209281311227400393,
1228085636192441259,
1370236336380695938,
1196551307571770155,
1210688543975650692,
1187640031927616432,
1551227223761098118,
1373603671887451361,
1339555839766102181,
1255661121467613999,
1154055239961608204,
1197960748397392065,
1163955183668416937,
1201345185852199071,
1237370274882879594,
1377354577960558781,
1552671851581386790,
1218540018059489334,
1317307775877944717,
1376228897800159335,
1162295346147267339,
1446219534935228715,
1259046509460217878,
1156592224813854854,
1316474342204428554,
1380137382667989255,
1341032093830968720,
1160900801756517156,
1554596542605570297,
1374822007146365715,
1555995481976153494,
1600468171932406020,
1206968366326087749,
1325789069457195679,
1152927145945883240,
1155761062291107896,
1253408627071422819,
1185613903419584519,
1321529423685751391,
1164503417539088447,
1235959034210140451,
1185895859450400840,
1328299660024475856,
1166176117482508306,
1328862677187457184,
1297043783692042906,
1176865436970221724,
1162252858315415574,
1210124638203314246,
1176033377622033144,
1256226669352223178,
1155479174980734987,
1255097408178651495,
1171259092764037186,
1320966405079958099,
1210125318453833790,
1415551486180238243,
1154674885415072269,
1418647985902802485,
1300995969463157060,
1324062904802378687,
1369108513783873653,
1256505126793847423,
1211758094745993263,
1196551304983856065,
1222471869996773526,
1331109871790908347,
1557151274921332944]

def segment2_1 : List Nat := [
1164186897373340102,
1268326874539520111,
1178008375449509913,
1230955154378273044,
1331678952741835381,
1231237317673865490,
1208697821277626998,
1276221372591268394,
1326045874229989413,
1213547957857570842,
1325480509092520547,
1158279982378091167,
1159461057061244982,
1180897219625513544,
1223888182035842617,
1393301161930805301,
1602157309553111124,
1294506242269511736,
1168687838298867262,
1281842686489026598,
1210125318451364296,
1415551486180238243,
1171563384017711629,
1320403592699920985,
1170413979749937216,
1254534733271106139,
1155197974865129482,
1608629635430510949,
1153831422694477830,
1163341440024708693,
1169921538483515426,
1167856997358887198,
1160349470062514275,
1326045874124320773,
1158030596663316713,
1197960736870023533,
1173230657317851271,
1211476350142263901,
1207007517067767935,
1327451943371374613,
1271440963025584407,
1182494796363617213,
1210688543972454582,
1229218132851442608,
1211758094749266446,
1259038884298658753,
1177435814806934065,
1421775463446691994,
1200521906114106782,
1177698594539541429,
1217945050416189957,
1342365862200406963,
1421730134075007031,
1602221264987258903,
1169031351359434936,
1281868937329172934,
1336726390791209416,
1282688760735199321,
1279616443412512793,
1154610362119397458,
1256226696512677429,
1155479174980734987,
1255097408178651495,
1166176117482508306,
1283814586353610912,
1169814756134309891,
1182494796363616542,
1174880485858144438,
1609769987029999653,
1180791173661737086,
1558625834299430457,
1152927141030944793,
1155761062291107896,
1253408627071422819,
1168169465122566151]

def segment2_2 : List Nat := [
1348550198426817209,
1223338284540448819,
1369944359684092687,
1175211149267857489,
1493248416067609355,
1317687384247030053,
1575447334196257979,
1317876634451882455,
1372760147291366589,
1180522547770359892,
1495505644853645551,
1183650656505548858,
1576004649184637152,
1156324287243292901,
1197678708647981424,
1205076773781107112,
1217393502779904149,
1190159014244798597,
1491559359982032035,
1229847052517454388,
1213192267793831382,
1212327643866304700,
1558815793990149289,
1313493668211236918,
1314510846959690282,
1201654893207986510,
1352265448606311278,
1176007156862968374,
1349113286020784128,
1167324489330667573,
1322092512822895285,
1170976792297992308,
1322655186187186775,
1155761062291107896,
1253408627071422819,
1154721611334987783,
1396970972796139061,
1160242397937225731,
1326045874124320773,
1188407006456017108,
1326607577765625956,
1156324287240909105,
1185863356695900528,
1171821904540406041,
1211195555649639008,
1207074033395757336,
1327451943371374613,
1172630737393598891,
1192891306926777197,
1169285480530236066,
1215979401624384189,
1218836064300298299,
1185015505204166775,
1229559600719597595,
1315352223177261937,
1272676811377676333,
1353620113083912317,
1169014370654916685,
1222175072707162982,
1208107711913455989,
1243572958421832007,
1161937646038360093,
1630042618510082292,
1318263944212771343,
1311995304691102243,
1257476830151332137,
1308611185974748844,
1233742489486332493,
1203048517617906226,
1176033384084422766,
1416677576559854026,
1209562231029248203,
1417240267456566181,
1171259092764037186,
1320966405079958099]

def segment2_3 : List Nat := [
1156042950340620350,
1253971645677216105,
1153509399849226248,
1609192674672272979,
1160242397930869408,
1326045874124320773,
1188407006456017108,
1326607577765625956,
1156324287240909105,
1185863356695900528,
1171821904540406041,
1211195555649639008,
1207074033395757336,
1327451943371374613,
1271440963025584407,
1394160692244960189,
1204157170410119173,
1393605782436262351,
1210688543974077034,
1229218132851442608,
1154055239964029454,
1202745685562519745,
1236028034292961576,
1283814600446120057,
1211472232832176350,
1199935454222877625,
1316474342204993697,
1172914543396483335,
1329252870620868750,
1420642287562936871,
1203083768310288475,
1400348056859574987,
1200521906114106785,
1201345172642829237,
1264398588398895210,
1309743611279069437,
1233214097779315138,
1419494200457761629,
1198023062117015732,
1184201512116109566,
1205288704273854508,
1314823360469070075,
1219420733819892102,
1651440106220148375,
1256262066510148367,
1744346917139167093,
1558936725897376129,
1205003930142515254,
1159805080019431677,
1446219547065443351,
1239065217221535139,
1676209834343990943,
1279684903448105257,
1153484462212554834,
1254534733271107155,
1155197974865129482,
1322092507185574245,
1170976792297992308,
1322655186187186775,
1167887576756646006,
1347987179821023923,
1176337739221282866,
1371070190770791177,
1154663888268054608,
1396970972796139061,
1199418753246351457,
1576567530687176944,
1168450801657188775,
1215694482620994240,
1250957332441854334,
1324062904802378447,
1181077183822364789,
1328299660024476369,
1176872166597513234,
1400919655098462322]

def segment2_4 : List Nat := [
1215416991880970287,
1197678716450345825,
1153848328019767720,
1327175475791529557,
1212596743602287210,
1326045868671092311,
1162491997852102993,
1324917491742795319,
1218508820544041139,
1158845687636279913,
1237687601266397283,
1210371753475212117,
1228925732735238423,
1219651212603465885,
1285275011819294810,
1489316489002788013,
1283327647931027920,
1199675083104863707,
1184449383920468061,
1213537926780391559,
1191250965820240600,
1601908865441076071,
1270378419138622886,
1573761730458166455,
1158372410782355800,
1398654462637527417,
1178561714707330471,
1172629990236377797,
1248348606095466588,
1175223944492949722,
1274822925101735993,
1395291048851431674,
1301557749745049780,
1243572945404883055,
1259615027820814768,
1486758204986393765,
1281565608355119377,
1217396387923685602,
1212958349902696790,
1490692096292705704,
1225270951067780270,
1488738901430382807,
1155457391900922506,
1156042950338150482,
1253971645677216105,
1186160497147662344,
1347424367340118719,
1167042876898242612,
1212352058892509883,
1259329155205058939,
1351083679543436451,
1217394599707672685,
1256505126793847985,
1217108726348644399,
1167884142474499247,
1560539674711666775,
1154330676515811365,
1341551730216890402,
1325480535463964693,
1158295378945340065,
1152927139755091371,
1337678284684865538,
1609192674793373737,
1212596743599052201,
1600750533814240855,
1180791173661737086,
1601908865441076793,
1493046081974092337,
1490794713720946697,
1216860442229138622,
1314008007823937993,
1194329618561925331,
1188116528504713785,
1493811069968351451,
1312319703827198519]

def segment2_5 : List Nat := [
1573463900463912413,
1205853514770244001,
1488735655274627225,
1176103206360084690,
1608629629342220746,
1155479312386142215,
1254534733069590887,
1167324764173692984,
1347424367306556085,
1175206339541700662,
1371070190804337419,
1223343645213601874,
1350239455134425871,
1156410598652694625,
1373603670595432816,
1199380270756266031,
1215694481530188016,
1272349293210955874,
1576004665593451711,
1561163650046890407,
1194329593680462274,
1259334655896531516,
1487621316782822563,
1281638385502204360,
1217950127610312149,
1249860505749975161,
1172443083797685433,
1228925527455527124,
1219651212603465885,
1285579585199198678,
1493827927481844907,
1229847052517487055,
1213192267793831382,
1212327643866304700,
1424833705075877033,
1617651603282931753,
1243574108466651239,
1549541808982214015,
1166810195231232071,
1548403951819482203,
1199155902909886502,
1204465306312311903,
1243065452587873186,
1547277866054919255,
1156938158512873488,
1203313088674267316,
1228171189106454641,
1299856197280986485,
1617651603282932175,
1279058381479071790,
1154382757240465013,
1268609176314204821,
1299065643875536949,
1380952047601340808,
1152941163108516147,
1160259028235014150,
1424268403274981381,
1283253973029720199,
1182026886704791635,
1182207412367540338,
1315746335819559347,
1204440940124862129,
1316749772439646322,
1679606431955056367,
1267262132165071016,
1681837959925380855,
1160583667995955608,
1747730017881862401,
1234399789051343396,
1201900652793030387,
1243337719780208962,
1547844576352695681,
1194311314939892265,
1682393943205459325,
1278013978156650762]

def segment2_6 : List Nat := [
1679885229823767431,
1366291981259129124,
1406572744539853045,
1179723758027878772,
1222174248645318008,
1619328083724869675,
1345738828698093172,
1562815069164359797,
1152927216092491829,
1228363948251099353,
1172627025534406799,
1374196781906899356,
1618230432184422469,
1423426044207751204,
1154394988232259192,
1273693374872891465,
1308080394386579590,
1249844075571343621,
1492690460051965113,
1227032785878692627,
1201066716508435819,
1267772783583654828,
1220256430639886413,
1199659483463946663,
1197711288376821103,
1207362244963987880,
1207246451902936063,
1165907917314396300,
1309743634432958653,
1202477119008510093,
1542239358821721079,
1200218258627175199,
1205060630053433357,
1355339679425270255,
1203313085053030580,
1207622418056171939,
1541368468838114291,
1253705082411655343,
1196597958595809436,
1212958899641725269,
1618032034926646213,
1185901563740876800,
1237136689703908021,
1617651603282932175,
1197975033658900662,
1314796694895539039,
1154338710874026338,
1181949782730621215,
1304372703436152935,
1315352223177261921,
1166731165686632837,
1206123450747442267,
1313683100122853414,
1449890208435405325,
1268894005933240484,
1300154729287651515,
1244405626870935947,
1163075715061948699,
1203340923904218050,
1299606870727263059,
1263261154779959516,
1298747409648767493,
1285790206518452404,
1223011731849650422,
1159716015312138524,
1312617959319131159,
1156938158512873488,
1203313088674267316,
1318467485950931471,
1172356015632544309,
1234833540328534479,
1279070881987375321,
1167867923757753973,
1247781125472227548,
1225262430960382807]

def segment2_7 : List Nat := [
1233159260191724058,
1224735764723229533,
1203305882192310432,
1393040344659071827,
1278758003129295028,
1193190848651796559,
1172362662044102661,
1181949782730621066,
1159134514439712952,
1186428984662044966,
1178260234010693732,
1354188346213503693,
1259086294462591127,
1355314181831159942,
1181359495679537291,
1352775065684423369,
1208105309283049712,
1283249185047924782,
1164575438148730963,
1181949782730621219,
1159134514439712952,
1204442489818329382,
1228363948246659429,
1190665088576655503,
1227922702319939874,
1178012575359316013,
1338700011381969194,
1421181452022543291,
1309205197901304465,
1215790631889797375,
1154055240267010277,
1695381443575492801,
1355623008155734377,
1490425672393298479,
1154444949344678470,
1420622831128699167,
1233482799320666139,
1160003193538429505,
1233159260192067753,
1448754319640945501,
1187581213391704514,
1618230458994155693,
1188116528504107191,
1299905457638826203,
1563675755580928162,
1163381502406361359,
1242152721251914513,
1392469026665455802,
1237664856643301713,
1637960628218741589,
1203596484864114858,
1186712895708640090,
1235973806666076568,
1309189804640743585,
1564282157999124927,
1205094852756039653,
1159716015314211311,
1189534159782085655,
1317022312201666574,
1631735319445825187,
1253255181498462795,
1307203770690716211,
1343608991965724959,
1634829136510107676,
1564734046020915619,
1487604395252875417,
1212113235596685444,
1176315769404175527,
1234833568028266496,
1154055240263610454,
1202745689053253825,
1165940765089534572,
1448754337593700541,
1267568481428754555,
1201900642156377099]

def segment2_8 : List Nat := [
1228363885346980022,
1260729311989301391,
1159134514439647237,
1199935454217122086,
1186981559870910625,
1186428985484693575,
1157230013923094811,
1260163545811960181,
1244405638261903381,
1195427525230276891,
1158295368024682600,
1205003930142515254,
1224488098390372605,
1199102797161759746,
1183894958521401358,
1505631043172139187,
1152952848378323200,
1187548586341511385,
1224139555968573613,
1336515691544965284,
1282691435107610649,
1166810331801038886,
1280431822899803227,
1160534591904878637,
1549541813545984257,
1179101511152038210,
1279586969887420871,
1280720157106274552,
1446520800116478131,
1228171189109993933,
1465360739169535349,
1191782094847311896,
1546712835189551287,
1163653976644096144,
1164461979826725244,
1237084796744941859,
1159139803792568355,
1181644597521101102,
1176007197450814024,
1185613903418098123,
1321529423685751391,
1186176990745808959,
1347424367340118719,
1167042876898242612,
1256226696009376443,
1155479174980734987,
1255097408178651495,
1196598713811021826,
1173189654271243107,
1247280978574086566,
1187003082623594601,
1211472224477515985,
1419494181904094137,
1195207968732320336,
1422023280676532491,
1196274499860873637,
1177476280506634410,
1299291112729989121,
1163358852106221144,
1221055700683551057,
1256505126793847643,
1215416991880970287,
1600750543462671201,
1160298476765008542,
1192049564304748549,
1188407010594500677,
1394160678823637092,
1301557749745049780,
1651440082263273583,
1247053381580152837,
1400348043907753803,
1178595445333651607,
1677334815227441861,
1343215981535002922,
1206140894186367029]

def segment2_9 : List Nat := [
1178314520674144779,
1351083679543435981,
1250890121936240749,
1324062904802378447,
1181077183822364789,
1225262430960308945,
1165648424985817407,
1649185903002943665,
1262773377696362732,
1354188359702282571,
1181467927598297227,
1677897845744915145,
1207868911969394780,
1166176465004904662,
1170113952744443947,
1464234827116905559,
1239069615570035203,
1676209834345248415,
1172410079529685289,
1608629629342232658,
1155761062291107896,
1253408627071422819,
1168169465122566151,
1348550198426817209,
1154658390223048755,
1351083679543436853,
1217394599707672685,
1256505126793847985,
1253984284172558421,
1202745677542712351,
1272559365621338408,
1185863363426570365,
1217108726351532254,
1173189654271243439,
1247281664728994128,
1168997136609751145,
1229204047877869776,
1420052871518684087,
1205340931495072265,
1214601647436538107,
1264116974410715299,
1196580097003418171,
1261017448414097570,
1627786037693896427,
1196288099794137311,
1228085632502059178,
1271488168477831415,
1176878352625213708,
1237374790588003271,
1395301287517151421,
1319116620397268993,
1690282464810639917,
1184167847262000073,
1610072603983745191,
1253445946234401138,
1163358852106220087,
1162491997852102993,
1392469015373493815,
1188397109922058910,
1183648608307826788,
1372475635475968385,
1394160709257191983,
1301557749745049780,
1205095265140269167,
1159716015314211311,
1189534159782085655,
1239053743652814862,
1630609831855842975,
1253254352251007563,
1307203770489410099,
1343608163137700127,
1633706260260241436,
1425966882502562211,
1487604395250856089,
1212113235596685444]

def segment2_10 : List Nat := [
1176015190463263911,
1168169465121079755,
1348550198426817209,
1171546888825688115,
1320403592699920985,
1170413979749937216,
1256226696009376347,
1155479174980734987,
1255097408178651495,
1196598713811021826,
1172410100527149923,
1160861564761428046,
1394725143926513736,
1166176117482508306,
1396412617148887200,
1169921538483515426,
1167856997358887198,
1214904622246875328,
1392469010657944409,
1271748000339169616,
1155490592832172073,
1258763317018046740,
1329988300674761343,
1213482127618970059,
1327175484950164067,
1185895859450400840,
1328299660024475856,
1213762503405146393,
1210371753475211877,
1231215198254969412,
1224161888104948348,
1198016740092924189,
1247256236880101630,
1237376851626906276,
1200782865544032445,
1153208964000018621,
1159405806351884669,
1184213950661021733,
1399779900802932903,
1566438559629234266,
1279350986866602423,
1367436032765252332,
1278496047754482099,
1194023938188567060,
1651440078972699503,
1247053381580152837,
1351083679543437131,
1250890121936240749,
1355871836760351439,
1242729683536519253,
1202745682642928735,
1219470757410951464,
1246116541203027607,
1192095663785422944,
1353620132343095351,
1178945370516262989,
1213170564517302982,
1165028164679721116,
1465644401107419385,
1297957121841963248,
1630042622385062018,
1236647328629789347,
1282124161717049157,
1255097429351473152,
1155760924818558984,
1256226675406975331,
1170976929703374910,
1323784796912226903,
1167324764174651458,
1347424367306556085,
1154658666241822774,
1187003067741095477,
1258763317018104188,
1331109871790895743,
1319598057423278502]

def segment2_11 : List Nat := [
1155490592798625817,
1221055700682617108,
1489858256680633179,
1373355656820273358,
1489295236933567019,
1251277980115185708,
1448767057877190371,
1157992936442077338,
1350239459161178477,
1171805617021865987,
1197960742507344480,
1183616572682870869,
1185863356679090400,
1154059568616559017,
1215694482335854785,
1215451903828881636,
1679018586459394913,
1231807003159171358,
1172410093481644655,
1212596743601303857,
1326045868671092311,
1162491997852102993,
1181077663314368055,
1342694122190155991,
1167857024790696045,
1218633479049376524,
1158845687636279913,
1218282321969828056,
1176584578808853100,
1228925732735726148,
1331712406914244765,
1425795636570607617,
1163653985715972057,
1198250453872509202,
1224161889799553207,
1253445946234401138,
1314237599373910583,
1203646172673560943,
1184201515167515486,
1292264355846681358,
1447627464038994473,
1156871092917313552,
1630042618510082228,
1318263939062771822,
1311416411819078179,
1233742489491624233,
1160849358314738228,
1270976898939347532,
1196053837512790165,
1190157911222752203,
1488172652975436963,
1152926523127914603,
1170976929703374910,
1323784796912226903,
1175493036543938626,
1369944359650530053,
1247550908329398355,
1182499408941924473,
1213161074336461176,
1330551113456968313,
1299613196671357520,
1211765865617375241,
1199406727889360319,
1372477769010918161,
1316193220623647629,
1331712404699537611,
1629842030805373202,
1197194882566490070,
1490266810433519837,
1152926549791582170,
1305042871652292032,
1196580107771850971,
1219359151860920482,
1716817137135052439,
1568234833823482831]

def segment2_12 : List Nat := [
1194308156631302292,
1259682097141723374,
1204997011569816741,
1164575438148731339,
1257354642703757603,
1167605826851680306,
1349113285819191991,
1155198249710907510,
1252845814556954981,
1192071747358593035,
1259038888459391031,
1160898944416051338,
1176034410391986248,
1299982911584063534,
1355871836762171053,
1160529164728012821,
1207246473596772609,
1172923479668298049,
1689795887802110205,
1165402822315331977,
1649185901359136907,
1196288099791188358,
1354188346213781674,
1162793676470464588,
1353070010549387559,
1204722659629391894,
1159460329367277670,
1569348012265009919,
1352493522825050075,
1178866475840557057,
1215432870223495886,
1398946097124729134,
1198241657782141029,
1569586868468322413,
1247256239831246813,
1428005092603662383,
1163075712392066845,
1166447446622388236,
1196884174981566615,
1225666790861467907,
1629842059816641705,
1570920852408186316,
1243873336019624179,
1179684033976029451,
1222174245254874488,
1152953049952887068,
1196575622372471001,
1186463619848717155,
1181919070008119317,
1400919655098462322,
1205404291943829549,
1744346889287135483,
1165882207537386225,
1467903305637212349,
1251277980115185708,
1466806882593064675,
1206131960101056581,
1259605758140874823,
1158386979508023435,
1677897845744914809,
1195435704105199054,
1181923186834067479,
1163361711369253234,
1260729313297175397,
1168991279702798482,
1222175071633048422,
1239351434328297520,
1192891313536880926,
1282800703626354717,
1678458242524643458,
1260843048970613042,
1428510895517112131,
1164461986354290726,
1176034413478502691,
1165311351858524343]

def segment2_13 : List Nat := [
1205035212301267083,
1156933760248279064,
1257912702098575540,
1196295108371640998,
1259605744652374186,
1187844674553032737,
1181644601681863031,
1158275520627176008,
1429049837541659001,
1617651603284472095,
1210910298082521129,
1206123437678727355,
1165378905708122479,
1205035212301267083,
1156933760248279064,
1676766874422411444,
1251252137196466286,
1630042620473575139,
1290563664397742463,
1185016753564697475,
1266452613928325147,
1549541808982213521,
1205404291943829549,
1745469215781187835,
1388331142598939177,
1651440100180214667,
1206131960106807532,
1192891299913666631,
1261296872371667070,
1409447396923315911,
1428511831440535886,
1204442491982901286,
1185137682545012878,
1677616223766676855,
1257368924867477599,
1190665062789985964,
1227810686580527729,
1406572736286969901,
1222794652142825916,
1283920828274049483,
1173189644776075346,
1320189868684914732,
1446219547416821945,
1187273754398113806,
1185016753564697971,
1154144098220773403,
1467903297180668097,
1211001907268530362,
1466806877828661435,
1161180428473036861,
1221603621368886354,
1163720016358482187,
1154911827499418059,
1253971645710762347,
1168708911219748874,
1223584506791969135,
1328579277293429201,
1634005193643083833,
1172352830752789453,
1163075705466867995,
1211030092068253744,
1690282458366533819,
1320189868688666807,
1446219547416821945,
1571872893079076878,
1189534171879823125,
1261132362984059186,
1200782861751207659,
1162793676469203133,
1237928465814860071,
1163908788005757230,
1256789029938532513,
1156424221437580241,
1573216217873576300,
1196382110517035467]

def segment2_14 : List Nat := [
1192049551234678954,
1247232873514905806,
1232583692516135017,
1251272205199847647,
1176034416029587171,
1204448812564467758,
1618230429348164639,
1256354433019728443,
1202745703179683701,
1262543712216158212,
1619709410012717585,
1159712715284648530,
1189534159782085655,
1184000236692652046,
1676209834343989427,
1429176348691149341,
1222794644523528479,
1572728862937895537,
1204442491982901286,
1252973151932280974,
1678179196425028103,
1263378860653761477,
1300999198358163973,
1573163652490289506,
1152933074566996427,
1168708165472912342,
1375573372800163840,
1261582415571189815,
1168708155120128792,
1251437749562609978,
1152936430055825464,
1218546070926360926,
1429641987821527040,
1221323778110259449,
1168456985433576219,
1375568223151161363,
1152981513236009015,
1268112734936068887,
1579969486942994432,
1212323252060292265,
1196041601874105307,
1376131178708206131,
1153017806346879161,
1362688402122314521,
1579689181271138304,
1212046175163647143,
1214056137823720105,
1320399129326494350,
1152978223310614761,
1492729712295711315,
1344359402175803392,
1363762283783652823,
1223076325057983143,
1429611430191038525,
1163633246914277625,
1176337739218419794,
1371070190770791177,
1429946415491076176,
1349113286020784841,
1167324489330667573,
1351937175410909877,
1154669936857486297,
1323784797012895285,
1170695592182362177,
1168708165236417109,
1168760462039658498,
1252845814590517615,
1154916362432704521,
1493292591150375275,
1158016177051235292,
1185015499281449325,
1153842831984431131,
1609769961496831573,
1223860072800706620,
1323218823671615541]

def segment2_15 : List Nat := [
1188683122265686083,
1327175485084500175,
1232024015506898991,
1154330666817872497,
1162533920506786007,
1325480509090563639,
1250607347465109736,
1172661180691386455,
1191261819285631351,
1400919665500513127,
1169025985149301110,
1224154881436881770,
1162004708093964337,
1266972334449815796,
1340666210245157325,
1186433119122752291,
1169296326633787492,
1215979401624384189,
1178585142630674491,
1214306357411693253,
1374470580082111423,
1176584588994035947,
1339341168291270949,
1494390923605369645,
1176619074190955267,
1220200762576622352,
1339876906644541863,
1188135089472557183,
1272277821786624665,
1379554841154585791,
1212931073756574037,
1194603303963174068,
1574299648905540361,
1431906850159083927,
1350806522133028902,
1167605689446273078,
1349675960928252599,
1176055849126260986,
1370507172164997891,
1168793298655031375,
1252845814590517615,
1154916362432704521,
1323784797012894059,
1170695592182362177,
1168708165236417109,
1196576046584246274,
1465686878907634531,
1344708710776411610,
1609192660516333017,
1169921538477281742,
1167856997358887198,
1171821904540373225,
1211195555649639008,
1158030596663341336,
1197960736870023533,
1174919507178115207,
1324917490148548645,
1207074033395724539,
1327451943371374613,
1283260710255935767,
1215156762869175771,
1273162800169865680,
1399779871006503116,
1176619074190823425,
1220200762576622352,
1169304175035421053,
1215979401624384189,
1169585787462218392,
1364362426209263839,
1242729683536519253,
1188135097255134303,
1340443696045167367,
1196274630791340410,
1258194732737016595,
1385766320266526823]

def segment2_16 : List Nat := [
1368591743640293413,
1223320018981458667,
1161160901971136806,
1221603600130430034,
1314490280384188584,
1217200823570490083,
1281611866204680441,
1572337994117645781,
1257926109660636636,
1362160563811967191,
1174417997371953811,
1350806522133028876,
1167605689446273078,
1349675960928252599,
1176055849126260986,
1370507172164997891,
1177154273187770447,
1256226696009376115,
1155479174980734987,
1255097408178651495,
1171259092764037186,
1320966405079958099,
1153488308725461054,
1380702530672911955,
1340768198560936616,
1163685667124011811,
1153791562153554071,
1609769961496831573,
1223860072800706620,
1323218823671615541,
1188683122265686083,
1327175485084500175,
1166176117482508306,
1328862677187457184,
1213438968633380942,
1600750539334726243,
1218265827866923200,
1177433676663403116,
1158840660662931457,
1260747176636739969,
1158577050098102393,
1165641276109259126,
1420057133636809352,
1219651210304385831,
1272885724732830159,
1363785663607800029,
1199418753246351457,
1576567530687176944,
1168450801655542423,
1215694482620994240,
1272599991027626366,
1364925433374150781,
1314825372913545982,
1212639499296293604,
1223023277611303581,
1573195074653421795,
1152927140902002961,
1223306270405792537,
1369944359684092687,
1175211149267857489,
1257354637169767179,
1168169465124000728,
1348550198426817209,
1205605361007677491,
1256226696009376451,
1155479174980734987,
1255097408178651495,
1171610109936370014,
1320403592699920985,
1170413979749937216,
1465686881826898523,
1344708710774707165,
1159405806353774041,
1171821904540749915,
1186433110683112032]

def segment2_17 : List Nat := [
1283074338172244068,
1233427498344988741,
1218508820540964990,
1328299660024476265,
1156324287240909105,
1185863356695900528,
1160242397933146393,
1326045874124320773,
1213721545913102370,
1210371753475211877,
1169296326631190875,
1215979401624384189,
1187029391931994171,
1352775072259711047,
1359245898609942723,
1260163545711047063,
1237937874626154517,
1258194526645043583,
1176619074189877352,
1217950130994041616,
1576660460650894815,
1204442523395565329,
1231568830517908963,
1574884315791249492,
1229022904038838698,
1269223682993963165,
1339924318348308578,
1576004652442341503,
1242729683536519253,
1449902278566757471,
1267791826714162661,
1448767032176656523,
1577976973819753041,
1464234839195584267,
1578246962506579982,
1659961842033817245,
1331781697822872330,
1156922999377404306,
1281570076005119467,
1320699376160245205,
1251549003321966674,
1253408627138523192,
1156042124934148105,
1322655182328398185,
1171258542135791679,
1322092511279661651,
1167605826851680306,
1349113285819191991,
1175493036544356470,
1369944359650530053,
1154664166014881875,
1488825419256743477,
1344407449759355867,
1255661133175100887,
1180272750676529224,
1172375053594014477,
1168444410893369356,
1327175487784829632,
1169921538477150286,
1211476342625988894,
1223588219204796525,
1600750529099702887,
1190931553514307710,
1215694482335854709,
1223895189946298466,
1494942758485246005,
1217422091207774489,
1495505644820096177,
1207007103967695229,
1327451943371374613,
1272840638173626647,
1489879353860968669,
1283608021482328650,
1574884332133455325,
1580764319325672942]

def segment2_18 : List Nat := [
1491575022888132755,
1259683262608588907,
1212892033675665618,
1311775999130489081,
1152934509248845267,
1224202981646606932,
1581894249574907904,
1199089045783708767,
1176043409509578226,
1320680592643076279,
1581052049989931090,
1163630558362731547,
1206188513651316225,
1432707650170073235,
1153017943836266749,
1207350975653729250,
1582452595861893120,
1160529179691712769,
1448856227458131447,
1157497628821386208,
1466870763406829048,
1161161201598952103,
1207350972319798788,
1582452342679155009,
1152933899766341889,
1221706539962803703,
1583861911535976448,
1183896147203195059,
1221706539724649980,
1583859717361361009,
1153017531435819187,
1153027405801010684,
1585081483269723645,
1548499492198679929,
1586489682870908418,
17167745]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2 ++ segment2_3 ++ segment2_4 ++ segment2_5 ++ segment2_6 ++ segment2_7 ++ segment2_8 ++ segment2_9 ++ segment2_10 ++ segment2_11 ++ segment2_12 ++ segment2_13 ++ segment2_14 ++ segment2_15 ++ segment2_16 ++ segment2_17 ++ segment2_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → False :=
  checkLast_sound boundary2 12 segment2 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked2 a (checked1 a (checked0 a ha))
end PEqualNP.Outside.L_meta_139083.Certificate

namespace PEqualNP.Outside.L_meta_139083.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_139083.Certificate
def row (j : Fin 9) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[41,42,21,13,132,74,14,73,22] : Array Nat).getD j.val 0).testBit v.val)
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
noncomputable def rankedTap (C : AndCountCircuit 8) (g : Fin 4) := tap C (order C g)
noncomputable def rankedWire (C : AndCountCircuit 8) (g : Fin 4) (s : Bool) (i : Fin 4) := wire C (order C g) (order C i) s

theorem hasTap (C : AndCountCircuit 8) (U : Finset V) (yes : eval3 C U = true) :
    ∃ g : Fin 4, rankedTap C g = true := by
  obtain ⟨i,t,_⟩ := of_decide_eq_true yes
  exact ⟨(order C).symm i,by simpa [rankedTap] using t⟩

theorem reachesSide (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (r : reach C U (order C i) = true) :
    rankedSelect C U i false = true ∨ rankedSelect C U i true = true := by
  cases e : pick C U (order C i) <;> simp [rankedSelect,selected,e,r]

theorem reachesParent (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (s : Bool)
    (take : rankedSelect C U i s = true) :
    rankedTap C i = true ∨ ∃ g : Fin 4, g ≠ i ∧ ∃ t : Bool, rankedSelect C U g t = true ∧ rankedWire C g t i = true := by
  obtain ⟨r,_⟩ := Bool.and_eq_true_iff.mp take
  rcases fromParent C U (order C i) r with tap | ⟨j,lt,jr,w⟩
  · exact Or.inl tap
  · let g := (order C).symm j
    have eq : order C g = j := (order C).apply_symm_apply j
    have ne : g ≠ i := by
      intro e
      rw [← eq,e] at lt
      exact lt_irrefl _ lt
    refine Or.inr ⟨g,ne,pick C U j,?_,?_⟩
    · simp [rankedSelect,eq,selected,jr]
    · simpa [rankedWire,eq] using w

theorem tapClause (C : AndCountCircuit 8) (U : Finset V) (g : Fin 4) :
    (((rankedTap C g) == false) || (((rankedSelect C U g false) == true) || (((rankedSelect C U g true) == true) || false))) = true := by
  cases ht : rankedTap C g <;> simp [ht]
  exact reachesSide C U g (tap_reach C U (order C g) ht)

theorem followClause (C : AndCountCircuit 8) (U : Finset V) (h g : Fin 4) (s : Bool) :
    ((((rankedSelect C U h s) && (rankedWire C h s g)) == false) || (((rankedSelect C U g false) == true) || (((rankedSelect C U g true) == true) || false))) = true := by
  cases eq : rankedSelect C U h s && rankedWire C h s g <;> simp [eq]
  obtain ⟨sel,w⟩ := Bool.and_eq_true_iff.mp eq
  obtain ⟨r,pe⟩ := Bool.and_eq_true_iff.mp sel
  have pe' : pick C U (order C h) = s := by simpa using pe
  exact reachesSide C U g (follow C U (order C h) (order C g) r (by simpa [rankedWire,pe'] using w))
theorem anyTap (C : AndCountCircuit 8) (h : Feasible C) : (((rankedTap C 0) == true) || (((rankedTap C 1) == true) || (((rankedTap C 2) == true) || (((rankedTap C 3) == true) || false)))) = true := by
  obtain ⟨g,t⟩ := hasTap C _ ((h.2 0).2 1 (by decide))
  fin_cases g <;> simp_all
theorem sourceClause0 (C : AndCountCircuit 8) (U : Finset V) (s : Bool) : (((rankedSelect C U 0 s) == false) || (((rankedTap C 0) == true) || ((((rankedSelect C U 1 false) && (rankedWire C 1 false 0)) == true) || ((((rankedSelect C U 1 true) && (rankedWire C 1 true 0)) == true) || ((((rankedSelect C U 2 false) && (rankedWire C 2 false 0)) == true) || ((((rankedSelect C U 2 true) && (rankedWire C 2 true 0)) == true) || ((((rankedSelect C U 3 false) && (rankedWire C 3 false 0)) == true) || ((((rankedSelect C U 3 true) && (rankedWire C 3 true 0)) == true) || false)))))))) = true := by
  cases r : rankedSelect C U 0 s <;> simp [r]
  rcases reachesParent C U 0 s r with tap | ⟨i,ne,t,sel,w⟩
  · simp [tap]
  · fin_cases i <;> cases t <;> simp_all
theorem sourceClause1 (C : AndCountCircuit 8) (U : Finset V) (s : Bool) : (((rankedSelect C U 1 s) == false) || (((rankedTap C 1) == true) || ((((rankedSelect C U 0 false) && (rankedWire C 0 false 1)) == true) || ((((rankedSelect C U 0 true) && (rankedWire C 0 true 1)) == true) || ((((rankedSelect C U 2 false) && (rankedWire C 2 false 1)) == true) || ((((rankedSelect C U 2 true) && (rankedWire C 2 true 1)) == true) || ((((rankedSelect C U 3 false) && (rankedWire C 3 false 1)) == true) || ((((rankedSelect C U 3 true) && (rankedWire C 3 true 1)) == true) || false)))))))) = true := by
  cases r : rankedSelect C U 1 s <;> simp [r]
  rcases reachesParent C U 1 s r with tap | ⟨i,ne,t,sel,w⟩
  · simp [tap]
  · fin_cases i <;> cases t <;> simp_all
theorem sourceClause2 (C : AndCountCircuit 8) (U : Finset V) (s : Bool) : (((rankedSelect C U 2 s) == false) || (((rankedTap C 2) == true) || ((((rankedSelect C U 0 false) && (rankedWire C 0 false 2)) == true) || ((((rankedSelect C U 0 true) && (rankedWire C 0 true 2)) == true) || ((((rankedSelect C U 1 false) && (rankedWire C 1 false 2)) == true) || ((((rankedSelect C U 1 true) && (rankedWire C 1 true 2)) == true) || ((((rankedSelect C U 3 false) && (rankedWire C 3 false 2)) == true) || ((((rankedSelect C U 3 true) && (rankedWire C 3 true 2)) == true) || false)))))))) = true := by
  cases r : rankedSelect C U 2 s <;> simp [r]
  rcases reachesParent C U 2 s r with tap | ⟨i,ne,t,sel,w⟩
  · simp [tap]
  · fin_cases i <;> cases t <;> simp_all
theorem sourceClause3 (C : AndCountCircuit 8) (U : Finset V) (s : Bool) : (((rankedSelect C U 3 s) == false) || (((rankedTap C 3) == true) || ((((rankedSelect C U 0 false) && (rankedWire C 0 false 3)) == true) || ((((rankedSelect C U 0 true) && (rankedWire C 0 true 3)) == true) || ((((rankedSelect C U 1 false) && (rankedWire C 1 false 3)) == true) || ((((rankedSelect C U 1 true) && (rankedWire C 1 true 3)) == true) || ((((rankedSelect C U 2 false) && (rankedWire C 2 false 3)) == true) || ((((rankedSelect C U 2 true) && (rankedWire C 2 true 3)) == true) || false)))))))) = true := by
  cases r : rankedSelect C U 3 s <;> simp [r]
  rcases reachesParent C U 3 s r with tap | ⟨i,ne,t,sel,w⟩
  · simp [tap]
  · fin_cases i <;> cases t <;> simp_all
noncomputable def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1)) else (if n < 4 then (rankedBare C 0 false 2) else (if n < 5 then (rankedBare C 0 false 3) else (rankedBare C 0 false 4)))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (rankedBare C 0 false 6)) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (rankedBare C 0 true 3) else (if n < 14 then (rankedBare C 0 true 4) else (rankedBare C 0 true 5))) else (if n < 16 then (rankedBare C 0 true 6) else (rankedBare C 1 false 0))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 22 then (rankedBare C 1 false 4) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6))))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1)) else (if n < 28 then (rankedBare C 1 true 2) else (if n < 29 then (rankedBare C 1 true 3) else (rankedBare C 1 true 4)))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (rankedBare C 1 true 6)) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (rankedBare C 2 false 5)) else (if n < 40 then (rankedBare C 2 false 6) else (rankedBare C 2 true 0))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (if n < 44 then (rankedBare C 2 true 2) else (rankedBare C 2 true 3))) else (if n < 46 then (rankedBare C 2 true 4) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6))))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1)) else (if n < 52 then (rankedBare C 3 false 2) else (if n < 53 then (rankedBare C 3 false 3) else (rankedBare C 3 false 4)))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (rankedBare C 3 false 6)) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (rankedBare C 3 true 3) else (if n < 62 then (rankedBare C 3 true 4) else (rankedBare C 3 true 5))) else (if n < 64 then (rankedBare C 3 true 6) else (rankedSelect C (row 0) 0 false))) else (if n < 69 then (if n < 67 then (rankedSelect C (row 0) 0 true) else (if n < 68 then (rankedSelect C (row 0) 1 false) else (rankedSelect C (row 0) 1 true))) else (if n < 70 then (rankedSelect C (row 0) 2 false) else (if n < 71 then (rankedSelect C (row 0) 2 true) else (rankedSelect C (row 0) 3 false))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedSelect C (row 0) 3 true) else (if n < 74 then (rankedSelect C (row 1) 0 false) else (rankedSelect C (row 1) 0 true))) else (if n < 76 then (rankedSelect C (row 1) 1 false) else (if n < 77 then (rankedSelect C (row 1) 1 true) else (rankedSelect C (row 1) 2 false)))) else (if n < 81 then (if n < 79 then (rankedSelect C (row 1) 2 true) else (if n < 80 then (rankedSelect C (row 1) 3 false) else (rankedSelect C (row 1) 3 true))) else (if n < 82 then (rankedSelect C (row 2) 0 false) else (if n < 83 then (rankedSelect C (row 2) 0 true) else (rankedSelect C (row 2) 1 false))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedSelect C (row 2) 1 true) else (if n < 86 then (rankedSelect C (row 2) 2 false) else (rankedSelect C (row 2) 2 true))) else (if n < 88 then (rankedSelect C (row 2) 3 false) else (if n < 89 then (rankedSelect C (row 2) 3 true) else (rankedSelect C (row 3) 0 false)))) else (if n < 93 then (if n < 91 then (rankedSelect C (row 3) 0 true) else (if n < 92 then (rankedSelect C (row 3) 1 false) else (rankedSelect C (row 3) 1 true))) else (if n < 94 then (rankedSelect C (row 3) 2 false) else (if n < 95 then (rankedSelect C (row 3) 2 true) else (rankedSelect C (row 3) 3 false))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedSelect C (row 3) 3 true) else (if n < 98 then (rankedSelect C (row 4) 0 false) else (rankedSelect C (row 4) 0 true))) else (if n < 100 then (rankedSelect C (row 4) 1 false) else (if n < 101 then (rankedSelect C (row 4) 1 true) else (rankedSelect C (row 4) 2 false)))) else (if n < 105 then (if n < 103 then (rankedSelect C (row 4) 2 true) else (if n < 104 then (rankedSelect C (row 4) 3 false) else (rankedSelect C (row 4) 3 true))) else (if n < 106 then (rankedSelect C (row 5) 0 false) else (if n < 107 then (rankedSelect C (row 5) 0 true) else (rankedSelect C (row 5) 1 false))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedSelect C (row 5) 1 true) else (if n < 110 then (rankedSelect C (row 5) 2 false) else (rankedSelect C (row 5) 2 true))) else (if n < 112 then (rankedSelect C (row 5) 3 false) else (if n < 113 then (rankedSelect C (row 5) 3 true) else (rankedSelect C (row 6) 0 false)))) else (if n < 117 then (if n < 115 then (rankedSelect C (row 6) 0 true) else (if n < 116 then (rankedSelect C (row 6) 1 false) else (rankedSelect C (row 6) 1 true))) else (if n < 118 then (rankedSelect C (row 6) 2 false) else (if n < 119 then (rankedSelect C (row 6) 2 true) else (rankedSelect C (row 6) 3 false))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (if n < 125 then (rankedSelect C (row 7) 1 true) else (rankedSelect C (row 7) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1))))) else (if n < 141 then (if n < 139 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)) else (if n < 140 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)))) else (if n < 142 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1)) else (if n < 143 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 2)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 2)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 2))))) else (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 2)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2))))) else (if n < 162 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else (if n < 178 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 0)) else (if n < 179 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 0))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 0)) else (if n < 182 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 0)))) else (if n < 184 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 0)) else (if n < 185 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 2))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 2)) else (if n < 188 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 2)))) else (if n < 190 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 2)) else (if n < 191 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 2)) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6))))) else (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 218 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 1))) else (if n < 220 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 1)) else (if n < 221 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 1))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 1)) else (if n < 224 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 1)))) else (if n < 226 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 3)) else (if n < 227 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 231 then (if n < 229 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 3)) else (if n < 230 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 3)))) else (if n < 232 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 3)))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 258 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 1)) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 1)) else (if n < 260 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 1)))) else (if n < 262 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 1)) else (if n < 263 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 1))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 1)) else (if n < 266 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)))) else (if n < 268 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)) else (if n < 269 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)) else (if n < 272 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 5)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 5)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 5)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 5)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)) else (if n < 298 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 0)) else (if n < 299 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 0))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 0)) else (if n < 302 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 0)))) else (if n < 304 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 0)) else (if n < 305 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)) else (if n < 308 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)))) else (if n < 310 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1)) else (if n < 311 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)) else (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 3)))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 3)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 3))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 3)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 3)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 346 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 0)) else (if n < 347 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 0)))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 0)) else (if n < 350 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 0)))) else (if n < 352 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 0)) else (if n < 353 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 2))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 2)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 2)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 2)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 2)) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5))))) else (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 386 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0))) else (if n < 388 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else (if n < 389 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else (if n < 392 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)))) else (if n < 394 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4)) else (if n < 395 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)) else (if n < 398 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)))) else (if n < 400 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)) else (if n < 401 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 5))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 5)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 5)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 5)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 5)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6))))) else (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6))))) else (if n < 426 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 1)) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 1)) else (if n < 428 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 1)))) else (if n < 430 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 1)) else (if n < 431 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 1)) else (if n < 434 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 2)))) else (if n < 436 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 2)) else (if n < 437 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 2))))) else (if n < 439 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 2)) else (if n < 440 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 2))))) else (if n < 450 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5)) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)) else (if n < 466 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0)) else (if n < 467 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)) else (if n < 470 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)))) else (if n < 472 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)) else (if n < 473 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)) else (if n < 476 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)))) else (if n < 478 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3)) else (if n < 479 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 506 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false))) else (if n < 508 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)) else (if n < 509 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)) else (if n < 512 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)))) else (if n < 514 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 515 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)) else (if n < 518 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)))) else (if n < 520 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)) else (if n < 521 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 524 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 526 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 527 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 530 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 532 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 533 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 536 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 538 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 539 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 542 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 544 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 545 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 548 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 550 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 551 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 554 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 556 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 557 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 559 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 560 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 578 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false))) else (if n < 580 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 581 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 583 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 584 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false))))) else (if n < 594 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 596 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 598 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 599 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 602 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 604 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 605 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 608 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 610 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 611 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 618 then (if n < 615 then (if n < 613 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 614 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 616 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 617 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 621 then (if n < 619 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 620 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 622 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 623 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 630 then (if n < 627 then (if n < 625 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 626 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 628 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 629 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 631 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 632 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 650 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false))) else (if n < 652 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 653 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 656 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 658 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 659 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 663 then (if n < 661 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 662 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 664 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 690 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true)) else (if n < 693 then (if n < 691 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 692 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 694 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 695 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true))))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 702 then (if n < 699 then (if n < 697 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 698 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 700 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 701 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 703 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 704 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 750 then (if n < 747 then (if n < 746 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false))) else (if n < 748 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 749 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 751 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 752 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then (if n < 774 then (if n < 771 then (if n < 770 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false))) else (if n < 772 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 773 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 777 then (if n < 775 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 776 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 778 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 779 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 783 then (if n < 781 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 782 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 784 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 798 then (if n < 795 then (if n < 794 then (lessPrefix C 0 1 1) else (lessPrefix C 0 1 2)) else (if n < 796 then (lessPrefix C 0 1 3) else (if n < 797 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))) else (if n < 799 then (lessPrefix C 0 1 6) else (lessPrefix C 0 1 7))) else (if n < 810 then (lessPrefix C 1 2 1) else (if n < 813 then (if n < 811 then (lessPrefix C 1 2 2) else (if n < 812 then (lessPrefix C 1 2 3) else (lessPrefix C 1 2 4))) else (if n < 814 then (lessPrefix C 1 2 5) else (if n < 815 then (lessPrefix C 1 2 6) else (lessPrefix C 1 2 7))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 826 then (lessPrefix C 2 3 1) else (if n < 827 then (lessPrefix C 2 3 2) else (lessPrefix C 2 3 3))) else (if n < 829 then (lessPrefix C 2 3 4) else (if n < 830 then (lessPrefix C 2 3 5) else (lessPrefix C 2 3 6))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 852 then (if n < 846 then (if n < 843 then (if n < 842 then (rankedTap C 0) else (rankedTap C 1)) else (if n < 844 then (rankedTap C 2) else (if n < 845 then (rankedTap C 3) else (rankedWire C 0 false 1)))) else (if n < 849 then (if n < 847 then (rankedWire C 0 true 1) else (if n < 848 then (rankedWire C 0 false 2) else (rankedWire C 0 true 2))) else (if n < 850 then (rankedWire C 0 false 3) else (if n < 851 then (rankedWire C 0 true 3) else (rankedWire C 1 false 0))))) else (if n < 858 then (if n < 855 then (if n < 853 then (rankedWire C 1 true 0) else (if n < 854 then (rankedWire C 1 false 2) else (rankedWire C 1 true 2))) else (if n < 856 then (rankedWire C 1 false 3) else (if n < 857 then (rankedWire C 1 true 3) else (rankedWire C 2 false 0)))) else (if n < 861 then (if n < 859 then (rankedWire C 2 true 0) else (if n < 860 then (rankedWire C 2 false 1) else (rankedWire C 2 true 1))) else (if n < 862 then (rankedWire C 2 false 3) else (if n < 863 then (rankedWire C 2 true 3) else (rankedWire C 3 false 0))))))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 870 then (if n < 867 then (rankedWire C 3 true 1) else (if n < 868 then (rankedWire C 3 false 2) else (if n < 869 then (rankedWire C 3 true 2) else ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 0))))) else (if n < 873 then (if n < 871 then ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 0)) else (if n < 872 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 0)) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 0)))) else (if n < 874 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 0)) else (if n < 875 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 0)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 1)))))) else (if n < 882 then (if n < 879 then (if n < 877 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 1)) else (if n < 878 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 1)) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 1)))) else (if n < 880 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 1)) else (if n < 881 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 1)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 2))))) else (if n < 885 then (if n < 883 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 2)) else (if n < 884 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 2)))) else (if n < 886 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 2)) else (if n < 887 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 3)) else (if n < 892 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 0)))) else (if n < 897 then (if n < 895 then ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 0)) else (if n < 896 then ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 0)) else ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 0)))) else (if n < 898 then ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 0)) else (if n < 899 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 0)) else ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 1)))))) else (if n < 906 then (if n < 903 then (if n < 901 then ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 1)) else (if n < 902 then ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 1)) else ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 1)))) else (if n < 904 then ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 1)) else (if n < 905 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 1)) else ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 2))))) else (if n < 909 then (if n < 907 then ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 2)) else (if n < 908 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 2)))) else (if n < 910 then ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 2)) else (if n < 911 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 924 then (if n < 915 then (if n < 913 then ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 3)) else (if n < 914 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 3)))) else (if n < 916 then ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 3)))) else (if n < 930 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 2)) else (if n < 933 then (if n < 931 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 2)) else (if n < 932 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 2)))) else (if n < 934 then ((rankedSelect C (row 2) 3 false) && (rankedWire C 3 false 2)) else (if n < 935 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 948 then (if n < 942 then (if n < 939 then (if n < 937 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 3)) else (if n < 938 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 3)))) else (if n < 940 then ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 false 3)) else (if n < 941 then ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 true 3)) else ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 0))))) else (if n < 945 then (if n < 943 then ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 0)) else (if n < 944 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 0)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 0)))) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 1)))) else (if n < 954 then (if n < 951 then (if n < 949 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 1)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 1))) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 2))) else (if n < 957 then (if n < 955 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 2)) else (if n < 956 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 2)))) else (if n < 958 then ((rankedSelect C (row 3) 3 false) && (rankedWire C 3 false 2)) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 3))))))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 963 then (if n < 961 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 3)) else (if n < 962 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 3)))) else (if n < 964 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 3))))
noncomputable def part41 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 996 then (if n < 990 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 false 0)) else ((rankedSelect C (row 5) 3 false) && (rankedWire C 3 false 0))) else (if n < 1002 then ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 false 2)) else (if n < 1005 then (if n < 1003 then ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 true 2)) else (if n < 1004 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 true 2)))) else (if n < 1006 then ((rankedSelect C (row 5) 3 false) && (rankedWire C 3 false 2)) else ((rankedSelect C (row 5) 3 true) && (rankedWire C 3 true 2))))))
noncomputable def part42 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1020 then (if n < 1014 then ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 true 3)) else (if n < 1017 then (if n < 1015 then ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 true 0)) else ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 true 0))) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 1)))) else (if n < 1026 then (if n < 1023 then (if n < 1021 then ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 true 1)) else ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 true 1))) else (if n < 1025 then ((rankedSelect C (row 6) 3 true) && (rankedWire C 3 true 1)) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 2)))) else ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 true 2))))
noncomputable def part43 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1044 then (if n < 1038 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 0)) else (if n < 1041 then (if n < 1039 then ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 0)) else (if n < 1040 then ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 false 0)) else ((rankedSelect C (row 7) 2 true) && (rankedWire C 2 true 0)))) else (if n < 1042 then ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 0)) else (if n < 1043 then ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 true 0)) else ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 1)))))) else (if n < 1050 then (if n < 1047 then (if n < 1045 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 1)) else (if n < 1046 then ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 false 1)) else ((rankedSelect C (row 7) 2 true) && (rankedWire C 2 true 1)))) else (if n < 1048 then ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 1)) else (if n < 1049 then ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 true 1)) else ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 2))))) else (if n < 1053 then (if n < 1051 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 2)) else ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 2))) else ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 2)))))
noncomputable def part44 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1068 then (if n < 1059 then (if n < 1057 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 3)) else ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 3))) else ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 false 3))) else (if n < 1074 then ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 false 2)) else (if n < 1077 then (if n < 1075 then ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 true 2)) else (if n < 1076 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 true 2)))) else (if n < 1078 then ((rankedSelect C (row 8) 3 false) && (rankedWire C 3 false 2)) else ((rankedSelect C (row 8) 3 true) && (rankedWire C 3 true 2))))))
noncomputable def part45 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else if n < 624 then part25 C n else if n < 648 then part26 C n else if n < 672 then part27 C n else if n < 696 then part28 C n else if n < 720 then part29 C n else if n < 744 then part30 C n else if n < 768 then part31 C n else if n < 792 then part32 C n else if n < 816 then part33 C n else if n < 840 then part34 C n else if n < 864 then part35 C n else if n < 888 then part36 C n else if n < 912 then part37 C n else if n < 936 then part38 C n else if n < 960 then part39 C n else if n < 984 then part40 C n else if n < 1008 then part41 C n else if n < 1032 then part42 C n else if n < 1056 then part43 C n else if n < 1080 then part44 C n else part45 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (firstOff C 0 hc),
    toClause (firstOff C 1 hc),
    toClause (firstOff C 2 hc),
    toClause (firstOff C 3 hc),
    toClause (away C h 0 2 false 0 (by decide)),
    toClause (away C h 0 3 false 0 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 1 (by decide)),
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
    toClause (covering C h 0 2 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 0 0 false 3 (by decide)),
    toClause (away C h 0 1 false 3 (by decide)),
    toClause (away C h 0 2 false 3 (by decide)),
    toClause (away C h 0 3 false 3 (by decide)),
    toClause (away C h 0 0 false 5 (by decide)),
    toClause (away C h 0 1 false 5 (by decide)),
    toClause (away C h 0 2 false 5 (by decide)),
    toClause (away C h 0 3 false 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 6 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (excludeSide C (row 1) 2),
    toClause (excludeSide C (row 1) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 0 (by decide)),
    toClause (away C h 1 0 false 1 (by decide)),
    toClause (away C h 1 0 true 1 (by decide)),
    toClause (away C h 1 1 false 1 (by decide)),
    toClause (away C h 1 1 true 1 (by decide)),
    toClause (away C h 1 2 false 1 (by decide)),
    toClause (away C h 1 2 true 1 (by decide)),
    toClause (away C h 1 3 false 1 (by decide)),
    toClause (away C h 1 3 true 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (covering C h 1 2 (by decide)),
    toClause (away C h 1 0 false 3 (by decide)),
    toClause (away C h 1 0 true 3 (by decide)),
    toClause (away C h 1 1 false 3 (by decide))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 1 1 true 3 (by decide)),
    toClause (away C h 1 2 false 3 (by decide)),
    toClause (away C h 1 2 true 3 (by decide)),
    toClause (away C h 1 3 false 3 (by decide)),
    toClause (away C h 1 3 true 3 (by decide)),
    toClause (away C h 1 0 false 5 (by decide)),
    toClause (away C h 1 0 true 5 (by decide)),
    toClause (away C h 1 1 false 5 (by decide)),
    toClause (away C h 1 1 true 5 (by decide)),
    toClause (away C h 1 2 false 5 (by decide)),
    toClause (away C h 1 2 true 5 (by decide)),
    toClause (away C h 1 3 false 5 (by decide)),
    toClause (away C h 1 3 true 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 6 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 1),
    toClause (excludeSide C (row 2) 2)⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 2 false 0 (by decide)),
    toClause (away C h 2 2 true 0 (by decide)),
    toClause (away C h 2 3 false 0 (by decide)),
    toClause (away C h 2 3 true 0 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 1 (by decide)),
    toClause (away C h 2 0 false 2 (by decide)),
    toClause (away C h 2 0 true 2 (by decide)),
    toClause (away C h 2 1 false 2 (by decide)),
    toClause (away C h 2 1 true 2 (by decide)),
    toClause (away C h 2 2 false 2 (by decide)),
    toClause (away C h 2 2 true 2 (by decide)),
    toClause (away C h 2 3 false 2 (by decide)),
    toClause (away C h 2 3 true 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (covering C h 2 3 (by decide)),
    toClause (away C h 2 0 false 4 (by decide)),
    toClause (away C h 2 0 true 4 (by decide)),
    toClause (away C h 2 1 false 4 (by decide)),
    toClause (away C h 2 1 true 4 (by decide))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 2 true 4 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (excludeSide C (row 3) 2),
    toClause (away C h 3 2 false 0 (by decide)),
    toClause (away C h 3 2 true 0 (by decide)),
    toClause (away C h 3 3 false 0 (by decide)),
    toClause (away C h 3 3 true 0 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _)⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 1 (by decide)),
    toClause (away C h 3 0 false 2 (by decide)),
    toClause (away C h 3 0 true 2 (by decide)),
    toClause (away C h 3 1 false 2 (by decide)),
    toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 2 false 2 (by decide)),
    toClause (away C h 3 2 true 2 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 3 true 2 (by decide)),
    toClause (away C h 3 0 false 3 (by decide)),
    toClause (away C h 3 0 true 3 (by decide)),
    toClause (away C h 3 1 false 3 (by decide)),
    toClause (away C h 3 1 true 3 (by decide)),
    toClause (away C h 3 2 false 3 (by decide)),
    toClause (away C h 3 2 true 3 (by decide)),
    toClause (away C h 3 3 false 3 (by decide)),
    toClause (away C h 3 3 true 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (covering C h 3 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 3 5 (by decide)),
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
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (covering C h 3 6 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (excludeSide C (row 4) 2),
    toClause (excludeSide C (row 4) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 4 0 (by decide)),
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 4 1 (by decide)),
    toClause (away C h 4 1 false 2 (by decide)),
    toClause (away C h 4 2 false 2 (by decide)),
    toClause (away C h 4 2 true 2 (by decide)),
    toClause (away C h 4 3 false 2 (by decide)),
    toClause (away C h 4 3 true 2 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 4 4 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (excludeSide C (row 5) 2)⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 5) 3),
    toClause (andRight _ _),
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
    toClause (covering C h 5 0 (by decide)),
    toClause (away C h 5 0 true 1 (by decide)),
    toClause (away C h 5 1 false 1 (by decide)),
    toClause (away C h 5 1 true 1 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 5 2 false 1 (by decide)),
    toClause (away C h 5 2 true 1 (by decide)),
    toClause (away C h 5 3 false 1 (by decide)),
    toClause (away C h 5 3 true 1 (by decide)),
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
    toClause (andLeft _ _)⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 2 (by decide)),
    toClause (away C h 5 0 false 3 (by decide)),
    toClause (away C h 5 0 true 3 (by decide)),
    toClause (away C h 5 1 false 3 (by decide)),
    toClause (away C h 5 1 true 3 (by decide)),
    toClause (away C h 5 2 false 3 (by decide)),
    toClause (away C h 5 2 true 3 (by decide)),
    toClause (away C h 5 3 false 3 (by decide)),
    toClause (away C h 5 3 true 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 5 (by decide)),
    toClause (away C h 5 0 false 6 (by decide)),
    toClause (away C h 5 0 true 6 (by decide)),
    toClause (away C h 5 1 false 6 (by decide)),
    toClause (away C h 5 1 true 6 (by decide)),
    toClause (away C h 5 2 false 6 (by decide))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 5 2 true 6 (by decide)),
    toClause (away C h 5 3 false 6 (by decide)),
    toClause (away C h 5 3 true 6 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 0 (by decide)),
    toClause (away C h 6 1 false 1 (by decide)),
    toClause (away C h 6 1 true 1 (by decide)),
    toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 false 1 (by decide)),
    toClause (away C h 6 3 true 1 (by decide)),
    toClause (away C h 6 0 false 2 (by decide)),
    toClause (away C h 6 0 true 2 (by decide)),
    toClause (away C h 6 1 false 2 (by decide)),
    toClause (away C h 6 1 true 2 (by decide)),
    toClause (away C h 6 2 false 2 (by decide)),
    toClause (away C h 6 2 true 2 (by decide)),
    toClause (away C h 6 3 true 2 (by decide))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 0 false 3 (by decide)),
    toClause (away C h 6 0 true 3 (by decide)),
    toClause (away C h 6 1 false 3 (by decide)),
    toClause (away C h 6 1 true 3 (by decide)),
    toClause (away C h 6 2 true 3 (by decide)),
    toClause (away C h 6 3 false 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 4 (by decide)),
    toClause (andRight _ _)⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 6 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 1),
    toClause (excludeSide C (row 7) 2),
    toClause (away C h 7 2 false 0 (by decide)),
    toClause (away C h 7 2 true 0 (by decide)),
    toClause (away C h 7 3 false 0 (by decide)),
    toClause (away C h 7 3 true 0 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (covering C h 7 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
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
    toClause (covering C h 7 2 (by decide)),
    toClause (away C h 7 0 false 3 (by decide)),
    toClause (away C h 7 0 true 3 (by decide))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 7 1 false 3 (by decide)),
    toClause (away C h 7 1 true 3 (by decide)),
    toClause (away C h 7 2 false 3 (by decide)),
    toClause (away C h 7 2 true 3 (by decide)),
    toClause (away C h 7 3 false 3 (by decide)),
    toClause (away C h 7 3 true 3 (by decide)),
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
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 7 5 (by decide)),
    toClause (away C h 7 0 false 6 (by decide)),
    toClause (away C h 7 0 true 6 (by decide)),
    toClause (away C h 7 1 false 6 (by decide)),
    toClause (away C h 7 1 true 6 (by decide)),
    toClause (away C h 7 2 false 6 (by decide)),
    toClause (away C h 7 2 true 6 (by decide)),
    toClause (away C h 7 3 false 6 (by decide)),
    toClause (excludeSide C (row 8) 2),
    toClause (excludeSide C (row 8) 3),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 0 (by decide)),
    toClause (away C h 8 0 false 1 (by decide)),
    toClause (away C h 8 1 false 1 (by decide)),
    toClause (away C h 8 1 true 1 (by decide)),
    toClause (away C h 8 2 false 1 (by decide)),
    toClause (away C h 8 2 true 1 (by decide)),
    toClause (away C h 8 3 false 1 (by decide))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 3 true 1 (by decide)),
    toClause (away C h 8 0 false 2 (by decide)),
    toClause (away C h 8 1 false 2 (by decide)),
    toClause (away C h 8 1 true 2 (by decide)),
    toClause (away C h 8 2 true 2 (by decide)),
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
    toClause (andRight _ _)⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 3 (by decide)),
    toClause (away C h 8 0 true 4 (by decide)),
    toClause (away C h 8 3 false 4 (by decide)),
    toClause (away C h 8 3 true 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 0 2 (by decide)),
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
    toClause (separating C h 0 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 4 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (separating C h 0 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (separating C h 1 8 (by decide)),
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
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 2 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (separating C h 5 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 6 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 6 8 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 1 (order C 0) true (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) false (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) false (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) false (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 2 (order C 0) false (order C 2) true (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 3) true (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 3 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 2) true (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) true (order C 2) true (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) false (order C 3) true (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) true (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 0) true (order C 3) true (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 3 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 3 (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide)))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext4 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide)))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext2 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 5) (bitPrefix C (order C 2) 5) (digit C (order C 1) 5) (digit C (order C 2) 5) (orderedPrefix C 1 2 (by decide) 5 (by decide)) (orderedPrefix C 1 2 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 6) (bitPrefix C (order C 2) 6) (digit C (order C 1) 6) (digit C (order C 2) 6) (orderedPrefix C 1 2 (by decide) 6 (by decide)) (orderedPrefix C 1 2 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 6) (bitPrefix C (order C 2) 6) (digit C (order C 1) 6) (digit C (order C 2) 6) (orderedPrefix C 1 2 (by decide) 6 (by decide)) (orderedPrefix C 1 2 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 7) (bitPrefix C (order C 2) 7) (digit C (order C 1) 7) (digit C (order C 2) 7) (orderedPrefix C 1 2 (by decide) 7 (by decide)) (orderedPrefix C 1 2 (by decide) 8 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide)))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 4) (bitPrefix C (order C 3) 4) (digit C (order C 2) 4) (digit C (order C 3) 4) (orderedPrefix C 2 3 (by decide) 4 (by decide)) (orderedPrefix C 2 3 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 4) (bitPrefix C (order C 3) 4) (digit C (order C 2) 4) (digit C (order C 3) 4) (orderedPrefix C 2 3 (by decide) 4 (by decide)) (orderedPrefix C 2 3 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 5) (bitPrefix C (order C 3) 5) (digit C (order C 2) 5) (digit C (order C 3) 5) (orderedPrefix C 2 3 (by decide) 5 (by decide)) (orderedPrefix C 2 3 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 6) (bitPrefix C (order C 3) 6) (digit C (order C 2) 6) (digit C (order C 3) 6) (orderedPrefix C 2 3 (by decide) 6 (by decide)) (orderedPrefix C 2 3 (by decide) 7 (by decide))),
    toClause (anyTap C h),
    toClause (tapClause C (row 0) 0),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (sourceClause0 C (row 0) false),
    toClause (tapClause C (row 0) 1)⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 0 1 false),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 2 1 false),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (sourceClause1 C (row 0) false),
    toClause (tapClause C (row 0) 2),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 0 2 false),
    toClause (andLeft _ _)⟩
theorem satBlock61 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block61, ClauseSat (model C) c := by
  simp only [block61,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 1 2 false),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 3 2 false),
    toClause (andLeft _ _),
    toClause (sourceClause2 C (row 0) false),
    toClause (tapClause C (row 0) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 2 3 false)⟩
theorem satBlock62 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block62, ClauseSat (model C) c := by
  simp only [block62,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause0 C (row 1) false),
    toClause (tapClause C (row 1) 1),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause1 C (row 1) false),
    toClause (tapClause C (row 1) 2)⟩
theorem satBlock63 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block63, ClauseSat (model C) c := by
  simp only [block63,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 0 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 1 2 false),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 1 2 true),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 3 2 true),
    toClause (sourceClause2 C (row 1) true)⟩
theorem satBlock64 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block64, ClauseSat (model C) c := by
  simp only [block64,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 1 3 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause3 C (row 1) false),
    toClause (sourceClause3 C (row 1) true),
    toClause (tapClause C (row 2) 0)⟩
theorem satBlock65 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block65, ClauseSat (model C) c := by
  simp only [block65,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (tapClause C (row 2) 1),
    toClause (tapClause C (row 2) 2),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 2 false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 3 2 true),
    toClause (sourceClause2 C (row 2) false)⟩
theorem satBlock66 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block66, ClauseSat (model C) c := by
  simp only [block66,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (sourceClause2 C (row 2) true),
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
    toClause (sourceClause3 C (row 2) false),
    toClause (sourceClause3 C (row 2) true),
    toClause (tapClause C (row 3) 0),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 0 false)⟩
theorem satBlock67 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block67, ClauseSat (model C) c := by
  simp only [block67,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 0 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 0 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 0 true),
    toClause (tapClause C (row 3) 1),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 1 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 1 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 1 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 false),
    toClause (andIntro _ _)⟩
theorem satBlock68 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block68, ClauseSat (model C) c := by
  simp only [block68,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 3) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 3 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 true),
    toClause (andIntro _ _)⟩
theorem satBlock69 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block69, ClauseSat (model C) c := by
  simp only [block69,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 3) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 true),
    toClause (tapClause C (row 5) 0),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 1 0 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 3 0 false),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 0 2 false),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 0 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock70 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block70, ClauseSat (model C) c := by
  simp only [block70,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 5) 1 2 true),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause2 C (row 5) true),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 1 0 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 2 0 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 1 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 1 true),
    toClause (andIntro _ _)⟩
theorem satBlock71 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block71, ClauseSat (model C) c := by
  simp only [block71,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 6) 2 1 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 3 1 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 1 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 2 0 true),
    toClause (andLeft _ _)⟩
theorem satBlock72 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block72, ClauseSat (model C) c := by
  simp only [block72,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (sourceClause0 C (row 7) false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (sourceClause1 C (row 7) false),
    toClause (sourceClause1 C (row 7) true),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 2 true)⟩
theorem satBlock73 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block73, ClauseSat (model C) c := by
  simp only [block73,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 3 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 2 3 false),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock74 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block74, ClauseSat (model C) c := by
  simp only [block74,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact toClause (sourceClause2 C (row 8) true)
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc, satBlock61 C h he hc, satBlock62 C h he hc, satBlock63 C h he hc, satBlock64 C h he hc, satBlock65 C h he hc, satBlock66 C h he hc, satBlock67 C h he hc, satBlock68 C h he hc, satBlock69 C h he hc, satBlock70 C h he hc, satBlock71 C h he hc, satBlock72 C h he hc, satBlock73 C h he hc, satBlock74 C h he hc⟩
end PEqualNP.Outside.L_meta_139083.Graph

namespace PEqualNP.Outside.L_meta_139083.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
    obtain ⟨j,mem⟩ := covered v
    have yes : C.eval (row j) = true := decide_eq_true (Or.inl ⟨v,hv,mem⟩)
    simp [(sep _ (rowGood j)).1] at yes
  apply impossible (swap C (orientBy C (row 0)))
  · refine ⟨small, ?_⟩
    intro j
    simpa only [swap_eval3,eval3_eq C small empty] using sep _ (rowGood j)
  · exact empty
  · exact firstLeft C small (row 0) (by simpa only [eval3_eq C small empty] using (sep _ (rowGood 0)).1)
end PEqualNP.Outside.L_meta_139083.Graph

theorem PEqualNP.Outside.L_meta_139083 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_139083.Graph.ruleOut C small sep
