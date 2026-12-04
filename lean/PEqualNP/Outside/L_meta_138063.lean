import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138063.Graph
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

end PEqualNP.Outside.L_meta_138063.Graph
namespace PEqualNP.Outside.L_meta_138063.Graph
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
end PEqualNP.Outside.L_meta_138063.Graph

namespace PEqualNP.Outside.L_meta_138063.Graph.Counting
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


end PEqualNP.Outside.L_meta_138063.Graph.Counting
namespace PEqualNP.Outside.L_meta_138063.Graph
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
end PEqualNP.Outside.L_meta_138063.Graph
namespace PEqualNP.Outside.L_meta_138063.Graph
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
end PEqualNP.Outside.L_meta_138063.Graph
namespace PEqualNP.Outside.L_meta_138063.Graph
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
end PEqualNP.Outside.L_meta_138063.Graph
namespace PEqualNP.Outside.L_meta_138063.Certificate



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

end PEqualNP.Outside.L_meta_138063.Certificate

namespace PEqualNP.Outside.L_meta_138063.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [291,2], [293,132], [295,34], [297,136], [299,66], [301,140], [303,142], [303,98], [305,144], [290,292,294,296,298,300,302,304], [307,4], [309,132]]
def block1 : List (List Nat) := [[311,134], [311,36], [313,136], [315,138], [315,68], [317,140], [319,100], [321,144], [306,308,310,312,314,316,318,320], [323,6], [325,132], [327,38], [329,136], [331,138], [331,70], [333,140]]
def block2 : List (List Nat) := [[335,102], [337,144], [322,324,326,328,330,332,334,336], [131,9], [135,41], [139,73], [143,105], [339,10], [341,132], [343,42], [345,136], [347,74], [349,140], [351,106], [353,144], [338,340,342,344,346,348,350,352]]
def block3 : List (List Nat) := [[355,12], [357,132], [359,134], [359,44], [361,136], [363,76], [365,140], [367,108], [369,144], [354,356,358,360,362,364,366,368], [131,17], [135,49], [139,81], [143,113], [147,149], [151,153]]
def block4 : List (List Nat) := [[155,157], [155,67], [157,83], [159,99], [161,115], [387,4], [389,20], [391,150], [391,36], [393,152], [393,52], [395,154], [395,68], [397,84], [399,158], [401,160]]
def block5 : List (List Nat) := [[401,116], [386,388,390,392,394,396,398,400], [147,7], [151,39], [155,71], [161,119], [403,8], [405,148], [405,24], [407,150], [407,40], [409,152], [409,56], [411,72], [413,156], [415,158]]
def block6 : List (List Nat) := [[417,160], [402,404,406,408,410,412,414,416], [147,11], [149,27], [151,43], [155,75], [419,146], [419,12], [421,148], [421,28], [423,150], [423,44], [425,152], [425,60], [427,154], [427,76]]
def block7 : List (List Nat) := [[429,156], [431,158], [433,160], [433,124], [418,420,422,424,426,428,430,432], [435,146], [435,14], [437,148], [437,30], [439,150], [441,62], [443,78], [445,156], [447,158], [449,160], [434,436,438,440,442,444,446,448]]
def block8 : List (List Nat) := [[451,146], [451,16], [453,148], [453,32], [455,48], [457,152], [457,64], [459,80], [461,156], [463,158], [465,160], [450,452,454,456,458,460,462,464], [163,165], [171,173], [175,177], [467,2]]
def block9 : List (List Nat) := [[469,18], [471,34], [473,50], [475,170], [475,66], [477,172], [477,82], [479,174], [481,176], [481,114], [466,468,470,472,474,476,478,480], [167,37], [169,53], [171,69], [173,85], [175,101]]
def block10 : List (List Nat) := [[177,117], [167,39], [171,71], [173,87], [175,103], [177,119], [515,162], [515,12], [517,164], [517,28], [519,166], [519,44], [521,168], [521,60], [523,170], [523,76]]
def block11 : List (List Nat) := [[522,171,77], [525,172], [525,92], [527,174], [527,108], [529,176], [529,124], [514,516,518,520,522,524,526,528], [163,15], [165,31], [169,63], [179,181], [183,185], [187,189], [191,193], [547,2]]
def block12 : List (List Nat) := [[549,18], [551,34], [553,50], [555,186], [555,66], [557,188], [557,82], [559,190], [561,192], [561,114], [546,548,550,552,554,556,558,560], [183,37], [185,53], [187,69], [189,85], [191,101]]
def block13 : List (List Nat) := [[193,117], [183,39], [185,55], [187,71], [191,103], [193,119], [179,11], [181,27], [183,43], [579,12], [581,180], [581,28], [583,182], [585,184], [585,60], [587,76]]
def block14 : List (List Nat) := [[589,188], [589,92], [591,190], [591,108], [593,192], [593,124], [578,580,582,584,586,588,590,592], [195,197], [199,201], [203,205], [203,67], [205,83], [207,99], [209,115], [627,4], [629,20]]
def block15 : List (List Nat) := [[631,198], [631,36], [633,200], [633,52], [632,201,53], [635,202], [635,68], [637,204], [637,84], [639,206], [641,208], [641,116], [626,628,630,632,634,636,638,640], [195,7], [199,39], [201,55]]
def block16 : List (List Nat) := [[203,71], [205,87], [209,119], [643,194], [643,8], [645,196], [645,24], [647,198], [647,40], [649,200], [649,56], [651,202], [651,72], [653,204], [655,206], [657,208]]
def block17 : List (List Nat) := [[657,120], [642,644,646,648,650,652,654,656], [659,194], [661,26], [663,198], [663,42], [665,200], [667,74], [669,204], [671,206], [673,208], [658,660,662,664,666,668,670,672], [195,13], [197,29], [199,45], [201,61]]
def block18 : List (List Nat) := [[203,77], [205,93], [209,125], [675,194], [677,30], [679,46], [681,200], [683,202], [685,204], [687,206], [689,208], [674,676,678,680,682,684,686,688], [691,194], [693,196], [693,32], [695,48]]
def block19 : List (List Nat) := [[697,200], [697,64], [699,202], [699,80], [701,204], [703,206], [705,208], [690,692,694,696,698,700,702,704], [211,213], [215,217], [219,67], [221,83], [223,99], [225,115], [707,4], [709,20]]
def block20 : List (List Nat) := [[711,214], [711,36], [713,216], [713,52], [715,68], [717,220], [717,84], [719,222], [721,116], [706,708,710,712,714,716,718,720], [723,6], [725,22], [727,38], [729,54], [731,218], [731,70]]
def block21 : List (List Nat) := [[733,220], [733,86], [735,222], [737,224], [737,118], [722,724,726,728,730,732,734,736], [739,8], [741,212], [743,40], [745,216], [747,72], [749,220], [751,222], [753,120], [738,740,742,744,746,748,750,752], [771,12]]
def block22 : List (List Nat) := [[773,212], [773,28], [775,44], [777,60], [779,76], [781,220], [781,92], [783,222], [785,224], [785,124], [770,772,774,776,778,780,782,784], [213,33], [217,65], [231,233], [235,237], [239,241]]
def block23 : List (List Nat) := [[803,2], [805,18], [807,34], [809,50], [811,66], [813,236], [813,82], [815,238], [817,114], [802,804,806,808,810,812,814,816], [231,37], [233,53], [235,69], [237,85], [819,6], [821,22]]
def block24 : List (List Nat) := [[823,230], [823,38], [825,54], [827,234], [827,70], [829,236], [829,86], [831,238], [831,102], [833,240], [833,118], [818,820,822,824,826,828,830,832], [229,25], [233,57], [241,121], [227,13]]
def block25 : List (List Nat) := [[229,29], [231,45], [233,61], [235,77], [237,93], [239,109], [241,125], [867,16], [869,228], [871,48], [873,232], [875,80], [877,236], [879,112], [881,240], [866,868,870,872,874,876,878,880]]
def block26 : List (List Nat) := [[243,245], [247,249], [251,253], [255,257], [883,2], [885,18], [887,34], [889,50], [891,250], [891,66], [893,252], [893,82], [895,254], [897,256], [897,114], [882,884,886,888,890,892,894,896]]
def block27 : List (List Nat) := [[247,37], [249,53], [251,69], [253,85], [247,39], [249,55], [251,71], [253,87], [255,103], [257,119], [899,242], [901,24], [903,40], [905,248], [907,250], [909,252]]
def block28 : List (List Nat) := [[911,104], [913,256], [898,900,902,904,906,908,910,912], [243,13], [245,29], [247,45], [249,61], [251,77], [253,93], [255,109], [259,261], [263,265], [267,269], [267,67], [269,83], [271,99]]
def block29 : List (List Nat) := [[273,115], [963,4], [965,20], [967,262], [967,36], [969,52], [971,266], [971,68], [973,268], [973,84], [975,270], [977,272], [977,116], [962,964,966,968,970,972,974,976], [259,7], [263,39]]
def block30 : List (List Nat) := [[265,55], [267,71], [273,119], [979,8], [981,24], [983,40], [985,264], [987,72], [989,268], [991,270], [993,272], [978,980,982,984,986,988,990,992], [995,258], [995,10], [997,26], [999,42]]
def block31 : List (List Nat) := [[1001,264], [1003,74], [1005,268], [1007,270], [1009,272], [994,996,998,1000,1002,1004,1006,1008], [1011,12], [1013,260], [1013,28], [1015,262], [1015,44], [1017,264], [1017,60], [1019,266], [1019,76], [1021,268]]
def block32 : List (List Nat) := [[1021,92], [1023,270], [1025,272], [1025,124], [1010,1012,1014,1016,1018,1020,1022,1024], [261,31], [263,47], [265,63], [267,79], [1027,258], [1027,16], [1029,260], [1029,32], [1031,48], [1033,264], [1033,64]]
def block33 : List (List Nat) := [[1035,80], [1037,268], [1039,270], [1041,272], [1026,1028,1030,1032,1034,1036,1038,1040], [275,277], [283,285], [287,289], [1043,2], [1045,18], [1047,34], [1049,50], [1051,66], [1053,284], [1055,286], [1057,288]]
def block34 : List (List Nat) := [[1057,114], [1042,1044,1046,1048,1050,1052,1054,1056], [279,37], [281,53], [283,69], [285,85], [287,101], [289,117], [1059,6], [1061,22], [1063,38], [1065,54], [1067,282], [1069,284], [1069,86], [1071,102]]
def block35 : List (List Nat) := [[1073,118], [1058,1060,1062,1064,1066,1068,1070,1072], [277,25], [281,57], [275,11], [287,107], [1075,274], [1075,12], [1077,28], [1079,278], [1081,280], [1083,76], [1085,284], [1085,92], [1087,108], [1089,124]]
def block36 : List (List Nat) := [[1074,1076,1078,1080,1082,1084,1086,1088], [1123,148], [1125,132], [1127,134], [1127,152], [1129,136], [1131,156], [1133,140], [1135,160], [1137,144], [1122,1124,1126,1128,1130,1132,1134,1136], [1171,130], [1171,196], [1173,132], [1175,134], [1175,200]]
def block37 : List (List Nat) := [[1177,136], [1179,204], [1181,140], [1183,208], [1185,144], [1170,1172,1174,1176,1178,1180,1182,1184], [1203,228], [1205,132], [1207,232], [1209,136], [1211,236], [1213,140], [1215,240], [1217,144], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,130]]
def block38 : List (List Nat) := [[1219,244], [1221,132], [1223,248], [1225,136], [1227,252], [1229,140], [1231,256], [1233,144], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,260], [1237,132], [1239,134], [1239,264], [1241,136], [1243,268], [1245,140]]
def block39 : List (List Nat) := [[1247,272], [1249,144], [1234,1236,1238,1240,1242,1244,1246,1248], [1251,276], [1253,132], [1255,280], [1257,136], [1259,284], [1261,140], [1263,288], [1265,144], [1250,1252,1254,1256,1258,1260,1262,1264], [1299,146], [1299,196], [1301,148], [1301,194]]
def block40 : List (List Nat) := [[1303,150], [1303,200], [1305,152], [1305,198], [1307,154], [1307,204], [1309,156], [1309,202], [1311,158], [1313,206], [1298,1300,1302,1304,1306,1308,1310,1312], [1347,146], [1347,244], [1349,148], [1349,242], [1351,150]]
def block41 : List (List Nat) := [[1351,248], [1353,246], [1355,154], [1355,252], [1357,250], [1359,158], [1361,254], [1346,1348,1350,1352,1354,1356,1358,1360], [1363,146], [1363,260], [1365,148], [1365,258], [1367,150], [1367,264], [1369,152], [1369,262]]
def block42 : List (List Nat) := [[1371,154], [1371,268], [1373,156], [1373,266], [1375,158], [1377,270], [1362,1364,1366,1368,1370,1372,1374,1376], [1395,162], [1395,180], [1397,164], [1397,178], [1399,166], [1399,184], [1401,168], [1401,182], [1403,170]]
def block43 : List (List Nat) := [[1403,188], [1405,172], [1405,186], [1407,174], [1407,192], [1409,176], [1409,190], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,162], [1411,196], [1413,164], [1413,194], [1415,166], [1417,168], [1417,198], [1419,170]]
def block44 : List (List Nat) := [[1419,204], [1421,172], [1421,202], [1423,208], [1425,206], [1410,1412,1414,1416,1418,1420,1422,1424], [1443,162], [1443,228], [1445,226], [1447,232], [1449,168], [1449,230], [1451,170], [1453,234], [1455,174], [1457,176]]
def block45 : List (List Nat) := [[1442,1444,1446,1448,1450,1452,1454,1456], [1459,162], [1459,244], [1461,164], [1461,242], [1463,166], [1463,248], [1465,168], [1465,246], [1467,170], [1467,252], [1469,172], [1469,250], [1471,174], [1471,256], [1473,176]]
def block46 : List (List Nat) := [[1473,254], [1458,1460,1462,1464,1466,1468,1470,1472], [1507,178], [1507,196], [1509,180], [1509,194], [1511,182], [1513,184], [1513,198], [1515,186], [1515,204], [1517,188], [1517,202], [1519,208], [1521,206], [1506,1508,1510,1512,1514,1516,1518,1520]]
def block47 : List (List Nat) := [[1539,228], [1541,180], [1543,232], [1545,230], [1547,186], [1549,234], [1551,190], [1553,192], [1538,1540,1542,1544,1546,1548,1550,1552], [1555,178], [1555,244], [1557,180], [1557,242], [1559,182], [1559,248], [1561,184]]
def block48 : List (List Nat) := [[1561,246], [1563,186], [1563,252], [1565,188], [1565,250], [1567,190], [1567,256], [1569,192], [1569,254], [1554,1556,1558,1560,1562,1564,1566,1568], [1587,178], [1589,274], [1591,280], [1593,184], [1595,186], [1597,282]]
def block49 : List (List Nat) := [[1599,190], [1601,192], [1586,1588,1590,1592,1594,1596,1598,1600], [1603,194], [1603,212], [1605,196], [1605,210], [1607,216], [1609,200], [1611,202], [1613,204], [1613,218], [1615,206], [1617,222], [1602,1604,1606,1608,1610,1612,1614,1616], [1619,194]]
def block50 : List (List Nat) := [[1619,228], [1621,196], [1621,226], [1623,232], [1625,230], [1627,202], [1627,236], [1629,204], [1629,234], [1631,206], [1633,208], [1633,238], [1618,1620,1622,1624,1626,1628,1630,1632], [1635,194], [1635,244], [1637,196]]
def block51 : List (List Nat) := [[1637,242], [1639,198], [1639,248], [1641,246], [1643,202], [1643,252], [1645,204], [1645,250], [1647,206], [1649,208], [1649,254], [1634,1636,1638,1640,1642,1644,1646,1648], [1651,194], [1651,260], [1653,196], [1653,258]]
def block52 : List (List Nat) := [[1655,198], [1655,264], [1657,200], [1657,262], [1659,202], [1659,268], [1661,204], [1661,266], [1663,206], [1665,270], [1650,1652,1654,1656,1658,1660,1662,1664], [1667,194], [1669,196], [1671,198], [1673,278], [1675,202]]
def block53 : List (List Nat) := [[1677,204], [1679,206], [1681,208], [1666,1668,1670,1672,1674,1676,1678,1680], [1715,210], [1715,260], [1717,212], [1717,258], [1719,264], [1721,216], [1723,218], [1723,268], [1725,266], [1727,222], [1729,270], [1714,1716,1718,1720,1722,1724,1726,1728]]
def block54 : List (List Nat) := [[1747,226], [1747,244], [1749,228], [1749,242], [1751,230], [1751,248], [1753,232], [1753,246], [1755,234], [1755,252], [1757,236], [1757,250], [1759,256], [1761,240], [1761,254], [1746,1748,1750,1752,1754,1756,1758,1760]]
def block55 : List (List Nat) := [[1779,276], [1781,228], [1783,280], [1785,232], [1787,234], [1789,282], [1791,238], [1793,286], [1778,1780,1782,1784,1786,1788,1790,1792], [1795,242], [1795,260], [1797,244], [1797,258], [1799,246], [1801,248], [1801,262]]
def block56 : List (List Nat) := [[1803,250], [1805,252], [1805,266], [1807,254], [1809,270], [1794,1796,1798,1800,1802,1804,1806,1808], [1811,276], [1813,274], [1815,280], [1817,248], [1819,250], [1821,282], [1823,254], [1825,256], [1810,1812,1814,1816,1818,1820,1822,1824], [3,35,67]]
def block57 : List (List Nat) := [[35,67,99], [51,67,99], [51,83,99], [5,37], [21,37], [21,53], [37,69], [37,85], [53,69], [53,85], [37,101], [37,117], [53,101], [53,117], [69,101], [69,117]]
def block58 : List (List Nat) := [[85,101], [7,39], [23,39], [23,71], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119], [55,103], [71,103], [71,119], [87,103], [61,93,109], [3,34]]
def block59 : List (List Nat) := [[1843,34], [1842,19,50], [1845,1842,50], [1844,5,36], [1847,1844,36], [1846,21,52], [1849,1846,52], [1848,7,38], [1851,1848,38], [1853,1850,54], [1852,9,40], [1855,1852,40], [1854,25,56], [1857,1854,25], [1856,11,42], [35,66]]
def block60 : List (List Nat) := [[1875,66], [1874,51,82], [1877,1874,82], [1876,37,68], [1879,1876,68], [1878,53,84], [67,98], [1907,67], [1906,83,114], [1909,1906,83], [1909,1906,114], [1911,1908,100], [1913,1910,116], [1912,71,102]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60
def keys_0 : List Nat := [
50736543492638802,
50635331280720675,
52026934910671985,
40803031143865125,
50566608490846220,
55985122731177989,
49774935032713429,
54070573068018628,
49706458729689896,
50209038689496066,
49540690132302424,
43528740882933912,
46074227457233396,
52012607259060522,
41051789718158231,
42281677445183774,
45530815920562731,
52573435885443246,
53432601160776605,
44656907802334049,
54995538316368279,
41967038017521936,
40838869843369059,
52555913017977957,
47398909438520376,
53876570519987042,
54052561306649605,
47697857432791689,
51921697310074955,
44896497922978686,
37706403636600980,
55454651356749925,
41011964767624268,
38008373866817761,
41238370014142618,
43436406308411740,
52495479913244988,
47894254380219447,
51570406265067730,
38424540834236751,
43808289864491240,
38184626174978216,
53059546100919461,
44799147523539903,
56984158955975075,
56896708059935144,
36891226498288034,
52168665828325418,
54940597601017875,
51721650101669901,
36989108891695401,
44667671526032534,
44868279845801012,
43280957219645936,
46869136110742383,
53485601157931633,
38778540763343463,
47711091836774833,
54492032573415583,
54351191292806173,
53732175406781048,
51392251378625571,
41523463253693051,
52186251043432807,
45059477017277102,
45073761360157369,
41500508313225282,
44937813897031959,
53612070880548932,
53575563635260411,
47825625038515192,
51168200466162331,
47662895582014617,
51886556323734099,
57004930000200576]

def keys_1 : List Nat := [
39250213794310697,
46180700145408220,
48803784037783836,
40397269430984939,
38233439808049305,
45672023288369590,
55935451263001001,
56269608300280940,
36822975437137024,
41226097741546309,
40972794775169169,
37031706536003907,
42767064439615887,
55917841891135770,
56146471575323757,
41944874966273148,
36662253826843659,
56706865736276442,
38602746162357134,
51669438744805555,
39751108352442788,
52714187093058724,
50990637333185453,
46818144045339243,
50951277069408866,
42103865794044392,
47924673200007583,
42123016599568658,
46733869940409052,
55160337961441921,
47363735402187409,
43951348010701655,
51640757816791751,
48405572140179911,
55684734957650451,
42664299744881743,
42647337722177911,
47085284022284662,
48367091678841854,
48384563609649851,
46661436676557335,
39958479122241944,
50174643801867024,
50384831602950641,
50107428382421107,
45975127612498484,
50596781131043577,
39431193599985853,
53012147164543754,
40891190829709820,
48350210758834948,
49387368286133039,
38285494920239871,
39495197952278615,
51341412809420975,
56828914313789467,
56776102010315925,
38320465002555933,
42538421801687412,
39214529711827312,
41464975056371911,
43912210791657791,
45234012717300155,
41345693629638962,
44161181821079654,
56544637704638717,
40504730414652129,
52658500548795288,
46891580679599001,
41730770679388751,
40305461027530958,
42840762203787789,
43034498875375936,
43071865837484591,
44215385740048773]

def keys_2 : List Nat := [
52890361617972074,
52802563855991741,
42962765308781506,
41397207367020870,
42859024656841448,
53101558817108289,
53277595958928363,
56480851803663303,
44021519270380626,
43564191887094880,
41133032435282655,
51448426916755821,
39618454605419003,
36187969358596253,
51299477155960903,
46039506834821281,
38352924581218738,
39548463218040952,
54808799291804519,
51325482152567841,
55512869472637991,
44007672325182598,
39025425054882476,
40727775418366389,
54223438478854363,
37018247132057685,
53383295196437493,
56813917575259095,
44106922501495501,
45587483614835860,
53664933414507349,
53207167097809903,
51535075792782329,
43154039929342858,
36927778269386759,
57213939549237680,
46114036589939527,
36787651429398632,
51833722903248999,
52127918798412676,
52975589604573542,
44516188866064790,
44300268872634451,
55806752542314965,
19792287766850]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
41640721547630593,
41485003225301092,
41500001239167290,
36137124705075236,
36031563074383872,
36169534796834823,
40370570906306159,
64858857746223104,
65034865551300200,
36030524430505984,
36257495723399180,
65319907042415227,
36310278970832896,
65056050021673219,
65246074913404532,
40409405966255742,
39517470184177717,
36398238701494272,
60036238366737759,
60212251783251286,
36949028218340704,
36029407755812864,
59092376264181785,
58944995608025088,
59121003412378904,
36030902572212224,
47094539740248093,
36591749602277376,
47187674453484146,
36609341844091516,
36626931369717830,
38615149015517335,
40692985624526997,
36697303809075200,
36036399274656633,
51545457299265576,
51728675738727284,
39635555937158014,
37841402247250003,
36029785738141696,
36838038655465517,
45216387073843714,
36855631978721804,
39600423102982181,
37209217446183117,
36029511111905280,
36943591117006899,
40444890982720119,
36716601898172487,
66830145125728256,
67006152930940632,
36029390777337856,
37066736282097722,
36038955264947346,
37101920999618620,
48959586338092377,
36029263933208576,
37172289272723520,
48748514464805589,
48771741928914950,
48947752471020246,
38111006039212768,
36030982616393728,
37277842383812678,
47235638004962923,
39496133013143636,
61761120435851264,
61937128240436664,
36030215041996800,
37383396103919692,
40374736987346541,
37205987773382695,
36030814424834048,
37541726070958165,
58952162759554329]

def boundaryWords1_1 : List Nat := [
39455863462690966,
36031020155455488,
44350682702985306,
37664872288411648,
39627730899173843,
44301146503968768,
44477154306478552,
36030519934386176,
37752832269690977,
64792871605618279,
60599463533609154,
60775476748862838,
38122877475620224,
36029407135219712,
37893568794695785,
36031898434142577,
42274959368333420,
42294656548995084,
42505866918445414,
36029176482068480,
38034306346526832,
56841340952512223,
37667044061085904,
36029380543358976,
36029509257570422,
38139860178155639,
63368093514610297,
63556400016569876,
39249215040325150,
36716327309672487,
36029459295629312,
38280597152159871,
60008063289398549,
40579306828595346,
36030521956114432,
53006407605057669,
38421338360395776,
48925046210949679,
37514899231866966,
36029264336017408,
38509295982016652,
50438017160098613,
39631871453167622,
36029365947236352,
38597256460097681,
52953742714184649,
53136738152756164,
44421541074469838,
37490297705332818,
36031106080092160,
38720401937496216,
50567024247153458,
38737997161165628,
45090104272040455,
36259171129098252,
36030487512541184,
38843547310786719,
65039694785898751,
37244264878440656,
36030056598165504,
39107429866494125,
53816017528710427,
37509951597314060,
36031086014601216,
39212983819884724,
59058531919521117,
36963185101635740,
36029505139490816,
57651191397910713,
39336133133719552,
40402165440709829,
36030966829281280,
57572134756946111,
36039384979891402,
39424089951443136]

def boundaryWords1_2 : List Nat := [
65039978254042319,
39593663642206462,
36030539144503296,
39512050504358085,
60184577855247707,
40722587226997002,
36030485558085632,
39600011812378826,
64793773548648039,
40369059899900148,
36030229084794880,
39687972207012047,
39109224873305041,
39425730483847345,
36029133129947136,
66834578802321624,
36822430580211942,
36030797236852736,
39934262610712796,
53840766069375999,
54016777161524214,
37103647896634368,
36031071703736320,
42874133076015333,
40127777990981632,
40162963080970325,
42821408056849213,
42998688771748228,
40094636400476558,
39558427919253541,
36031051638212608,
40303698349893874,
61873814262601147,
38926466452291834,
36030228816441344,
40391659924211959,
50650042515829569,
36041038724333670,
62612754798708987,
38961255720943798,
60916282987900928,
61092290792019336,
62605957884540928,
62781965688853992,
37823817900883968,
38085905399416832,
36134676909789184,
37804413234452480,
36029132660285440,
36029113994688776,
40708319542167817,
66835008295395849,
36032500404846840,
43491510616658189,
36032509675135402,
40831463927392528,
53957588240630193,
36243503587524684,
36029245344507904,
41095347246487838,
64724134949053437,
36030779520258048,
41165716320336163,
64495470890083949,
64682849947792980,
47307939487352414,
37208806173704400,
36029373665073152,
41341637937068333,
60713236789851521,
40440288052773034,
36030401303119872,
41429598917617970,
63422476390475283,
38890715412955316]

def boundaryWords1_3 : List Nat := [
36030331887398912,
41517559980677431,
40236018133244123,
40266049861452017,
36029726942945280,
41640705057859902,
61944835841828211,
39419975693238448,
38050686650945536,
36029780034459648,
41746258501413188,
63457815381390873,
36033531452850358,
45689750426831178,
41886997266718720,
45636999637543101,
45814813599805988,
40412137563193902,
37087980317311037,
36029041786669056,
42133286719326554,
45232499617587627,
37267355411152972,
36029452316780544,
36029251442035046,
42379576836188520,
64689577641665091,
40476142687224012,
36030833819869184,
42467537961802093,
42485129582554964,
60115660810006919,
38714020710056088,
36031070496067584,
42573090851039603,
45830848691840339,
38087677085483090,
36030915818553344,
42819381867592065,
61910226995241489,
40545858701230336,
36030401101965312,
42907342478268806,
36683075157205633,
40299482222428261,
36030194708666368,
43012895628368268,
62543640182269315,
37526307759718596,
36030504172814336,
43153633200327057,
53923606459230245,
40646670286848060,
46272433884041216,
46448441686118984,
36030362833197056,
43628621872957870,
39498177111631925,
39491066465878045,
36030486095435776,
43734175533406645,
66801301391993061,
40509867093393636,
36030297838307328,
44086018949802433,
60890524449994337,
39454645264842946,
36030589694803968,
44226756591188433,
62544232887686531,
45811059444940978,
36977316743610922,
69047880496709716,
39418584752980036,
36030314758193152]

def boundaryWords1_4 : List Nat := [
36028848719268313,
44385086518876634,
37528281771321517,
38671260518973541,
36029039975043072,
45141549743761923,
63600210727138849,
40681872279208126,
36030280650215424,
45247103230536203,
61841043662169467,
36040472996610300,
59906040639556123,
40442333455450362,
36030986442569728,
45616539481311776,
59860236179744066,
45634136306251084,
67745385698305794,
45686914744350476,
36035731403047721,
50160064058173991,
36030844842887168,
50250210203996714,
36035809821418282,
45810052947020331,
50406397610955563,
38926055448248434,
36030349537540096,
62536682557571632,
57372937644293506,
45933202834034688,
40120554597909685,
36030863700502528,
57290522274140726,
46003571600516282,
57197075913729211,
40616949759082724,
36030073787240448,
46091528095193659,
36719814307362855,
38122604573229143,
36029681946982400,
46496148681767489,
49809190998722791,
36029315675379712,
47797969803041436,
49668496459588355,
49616581713461292,
49792589919437574,
37194651534361360,
64929203314042880,
56828230986142330,
47170826951426688,
37561081199067336,
36029866471514112,
36028848718013149,
48959054587013854,
61033624170341971,
39349162021486764,
36029778290481152,
49099791729265380,
63531774718109213,
37524591232418044,
36030483353847808,
56488510213991562,
64542196452538451,
64506997318492804,
37283996700612308,
36030555319726080,
56576471177583759,
49637615644817657,
40653425150525468,
36030091178059776,
56699615852252310]

def boundaryWords1_5 : List Nat := [
38871240735430929,
39976194728263795,
36029590571110400,
56787577611115675,
67616915681961741,
40297698821144818,
36031020761675776,
56893130282769568,
46435975223829073,
36998648566906988,
36029270243747840,
56981091370814630,
50341483475493453,
37526173659430994,
36028857968859136,
57227381366078644,
40595532665600147,
36167821587120135,
4194342]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5

noncomputable def boundary1 := decodeF (unpack 11 boundaryWords1)
def segment0_0 : List Nat := [
38580334012730163,
37400992837790453,
36031420280844433,
57445087688558670,
49722046720143360,
49417662110892365,
38509973856709431,
37418585007055610,
58064954335942797,
36039642795427046,
49515281007471356,
38509973856807685,
57255320712489727,
36039230285534392,
55963659023026944,
49774909160847360,
49593618326881505,
38580334010993419,
42329859124587268,
36031959650750824,
41682970092464901,
50320309894672384,
49681544901558621,
38580334012827832,
41766634159155977,
49715519163093320,
42227948070656333,
57888948800103634,
58008146129908956,
37400992300045070,
36039218960038033,
41542215465723983,
42016883947503616,
49857432406459497,
38439613704292913,
37436173416878867,
36031623784341641,
56741821279389776,
49986187175297024,
49945393336680745,
38439613704325306,
41203409194468120,
49979401819480362,
37882806832517417,
50033422977991025,
38439613702523691,
37436177108366109,
36039150248980617,
58077770898745425,
42210526826235904,
50121280841581781,
38369253548173894,
37453769010152226,
36031454753921157,
42310129932314705,
38885646613514240,
50209241771802949,
38369253548272426,
37418584939096871,
36038462127292557,
41983772568332369,
36031822144655702,
50316619016743722,
36039597475064157,
56812198718359632,
37056145197791232,
36038955264947346,
50429318985460528,
36071030109346973,
36031529935810866,
50509858231397173,
39290439481278781,
50561154203780301,
38369253550074043,
37400989013013307]

def segment0_1 : List Nat := [
36031385023668369,
36083810437457999,
37194013200740352,
40602767349441343,
36037758537039875,
45654569547471108,
46257021129334784,
50718299226374435,
36083806961899559,
40602768759667524,
41693678516447235,
41747650433058816,
50807121578638150,
41923589464987719,
37755073916983508,
41153115173560320,
50841996721990214,
36648656544348463,
40797338453226056,
40645191489038336,
50877444948754655,
37755073224571046,
40620358444888909,
36037449634967650,
65319902005196923,
52379223255668736,
50966891358847967,
40797336001775635,
38192640193653586,
36044338468919567,
66451522829449339,
47101610392016896,
51054852289070095,
39954105071270861,
40637956546177879,
36035110878494943,
66416347068168454,
47717379652202496,
51142401485439759,
38827380531952153,
38949101710629724,
36040058529835167,
60218228244543654,
46503561496178688,
51229812257194399,
38827380530084441,
38949101845590881,
36042944672370847,
65575134815483958,
36458466415587328,
51318185034515745,
39670843390031886,
36978777948973926,
36034838378789071,
62788663134025782,
40416751225253888,
51406145964737937,
39670843389966624,
36978777880996715,
36042672608862415,
47555204430067766,
39783475477327872,
51493171460309043,
69014850576810051,
39775934966549361,
36035748576333875,
51668571943704789,
37619687479486464,
51598320648323545,
36927828165446158,
40620357723796342,
38358585126619234,
51652986614580175,
39954105071204860,
38949101576332153]

def segment0_2 : List Nat := [
36034286106431647,
51633379015555126,
37602163945811968,
51738920701919703,
36646361778665997,
39793528218397566,
36031335782676515,
45724911481723094,
46345514769625088,
51809289446098739,
68456229604272343,
36365852639074517,
36927835894599680,
41763853046985603,
36037775712854035,
44280317736950086,
36705048290013184,
51914705593172853,
36365848873609546,
39811117040155528,
40082782446964533,
51984954082460035,
36119566858426368,
41781445894878092,
36034872243677189,
47059359183677767,
43126273446918144,
52088720022568981,
68523824019965989,
43118452042640274,
36034200211331093,
48506033043188115,
40065284682061824,
52178605886669189,
36033592551450856,
41838970028505416,
41429600429562405,
43136909786343756,
41640715294496805,
36068741612156931,
37225160940089658,
36258887973521575,
66933137211838988,
66968369245463050,
52196018202965728,
40304593742226851,
46392545037953192,
61527784664944037,
37008790775052504,
40358743502913240,
40691115355138640,
52460287509338633,
61587720098572450,
45321905849689514,
45294784028800432,
66798974539087872,
46388009738115196,
40132879755037187,
44540881948207321,
45177127649262087,
41922695851917578,
66956452845185946,
38986372064741088,
66763798689867477,
37029035121268955,
40132868978155771,
40723377576986959,
43382444962987735,
43632229452960172,
43613322720249566,
37029035121268955,
40023295772500219,
38999291599493224,
43508362563606229,
46461343331332364]

def segment0_3 : List Nat := [
66870167866886391,
36230497507391704,
43280459648168338,
37245769201801020,
66959435312439716,
37878613663549152,
42310128074183025,
46507409227188248,
41640713381243295,
36066652873369646,
37315921987531066,
39020735239084628,
36262633977064723,
37967013138339948,
39531532390676524,
52295187145246891,
58934054368356759,
36609710228811862,
43231963177085081,
52357818518391711,
45250899290909293,
53413417681375676,
45317712059060650,
43350999461365168,
45294784028799968,
56034017237008384,
42037431924648275,
43897668473363557,
46627706466401185,
41640713381243283,
36066652873369646,
37315921987531066,
39885018727635875,
61598256521713899,
37026427346180268,
45124918056231163,
52461849220557071,
61454567079063714,
52496339791018919,
43161681760686515,
42072564764093354,
38391330317843558,
52548212619524129,
53329992281678231,
52586826196370008,
40131281321914424,
46427234621737567,
61527987628899751,
52679427119452750,
44705258124712164,
47328437781262392,
43244230407094928,
37807918787185295,
36081891598268417,
38458839292449079,
36245497333303633,
47520025829013706,
43276996399352756,
43382848254587524,
43567963476792306,
36530124570452988,
39920373516468343,
56034020174267391,
42037431924648275,
43437439465473125,
39937982903683245,
54063752387200111,
43298021988862439,
53869190993961977,
43173476852609512,
40691027610241067,
46769713071471201,
55770180287142889,
44632648739508836,
47753801574138850]

def segment0_4 : List Nat := [
55919204746944954,
53699842941968812,
38123933724303164,
36042113626765024,
37896738866567168,
47838420982258025,
40761679420881306,
36680104377583717,
40781384499443715,
47485476559030410,
38980001882134747,
39582528169687227,
43264934725183535,
37384474568520333,
38254166749829466,
43437437410269547,
46859167475177962,
45338053476549267,
40815255331113576,
43931910971781553,
46903113517173353,
47591090374837217,
52778216726006379,
66974424012099089,
46936050853780058,
53816008994155491,
37949395178428690,
38391295504511334,
39039046018021596,
47700622469615657,
44717680769387452,
63181761631010872,
46972864263479790,
47644994060647065,
44578825393414556,
40060921667514392,
52948111746673599,
56832887634283146,
38341645667536896,
44764582732118187,
43383486018606231,
43567962067522546,
60138723150390620,
53941308688229594,
41974956401496092,
55893300393712753,
42196758069193045,
47838424673746137,
36377333677164557,
65074249269814625,
39935646027258471,
57968616393639023,
46642668826429568,
55770181307081831,
42240111439941984,
38615140539517188,
38303869583235087,
65109442190120275,
40005148535102066,
65180177366479049,
53019464372105839,
38688705732876330,
37096070870218787,
64000892436786521,
46381613764645442,
64114554519250026,
36526416200554042,
44772115960950903,
46464528976017989,
44724363784752070,
36210047080795106,
53042805786128802,
63991105068089523,
53142089695861706,
37261916608125972]

def segment0_5 : List Nat := [
48959577747632166,
39813943782942882,
44350676087787317,
36666127602853979,
51598211814599543,
38376933504555047,
41429602173989829,
40078342255048932,
47555203701121411,
47120801808743373,
65319899934650831,
36392469162883086,
47344784613031263,
36101975358806103,
41906005885755715,
38405383970304164,
48854033452542511,
37154894516762687,
48891076051864277,
37196178290555159,
39425592659155680,
38439657625716967,
39144539759676365,
46870129158326505,
43648550714043825,
44676310874622584,
43370040271770049,
46909712771876976,
39706667512568801,
47187888624171122,
66974424012098241,
40979907646917583,
51774395292483839,
40996880761948658,
45303492941613231,
53241077008627851,
46429402042375695,
38498773770033507,
39582525114575669,
36856291712442425,
40444917033566413,
38967560800118830,
36961235607214267,
42296109242472667,
43543636851853899,
46836010204784782,
48366387579775645,
53276793579165839,
53045922943463195,
36062255917938691,
67509659860117823,
41040624256936919,
67474498630486409,
38604918571851870,
68559816938755018,
40181257917452523,
38458839091482876,
36892138184235647,
38792042465931533,
44807979144505459,
68632624214214737,
39188476809337474,
65215517783205211,
41086664874847194,
60184417789729789,
43456386118249436,
44144332194032747,
43474802061470341,
54242269122015821,
44567015763892872,
47771300870943371,
47472336375045088,
36262832888547337,
40857741157954530,
37930052621124003]

def segment0_6 : List Nat := [
47496698880555432,
40256525796950847,
53574678903769741,
36751545731991686,
47575243816843918,
49108366719429639,
43206892033014165,
67439440223484137,
53687430413859817,
39566767992825591,
44742920511146319,
56700438615169673,
43282724663380974,
36600401943974532,
47605574749176294,
40910492168669397,
53803274297445011,
67333996603743989,
53893691970821109,
67562737976197864,
53975184700785658,
36227697228423454,
54034481031633917,
42212460427477449,
54082265329705621,
38641272098920790,
36629156200535045,
60043248295260307,
37078444620884056,
60095094853764439,
36646774345580771,
39442136433058823,
36043922219660896,
36165953713182720,
66798974539089519,
43525018712483936,
37806044633976405,
36222903796758529,
36662142786605371,
40212241228216389,
40129346551744743,
36341806865500378,
64863230514188537,
42393485079418978,
64636206688312925,
42399199915102217,
40446953553352956,
37011460122400851,
64740911313087499,
66998730772711134,
51633376565657600,
36722494528014373,
37806044147680115,
36222903796758529,
36662142786605371,
39244534735386861,
64583413403144425,
43555702551595025,
40304592533317203,
38998210348751017,
37489301505720021,
42440024318695471,
64671387893188187,
41185321903706406,
66907396668872957,
39608910192503817,
45321905838764546,
36662117924598656,
51598211814599543,
36873883900155943,
51704673929451587,
38675287316127789,
43594425917988956,
51757194354295307,
36687327325585886]

def segment0_7 : List Nat := [
51563036015670137,
37633749366519897,
37368785824571861,
43560413056815399,
44424594236977325,
39252239090180136,
69563833223772242,
39446113742268532,
57682293804794378,
45297408916292480,
65003188851310592,
39311501431310520,
64792868136803529,
36910545286547555,
45196370641956965,
36060468517157052,
41482393193830719,
37244092794609667,
64897645214484727,
54258726223244299,
45247495944679627,
38053662131675286,
57616039693326589,
37728110219829257,
54518417503680754,
69063562095931595,
57934066533987954,
36268122661374302,
39635605860152961,
37485624751691824,
40761516315881299,
42235497835583774,
40605804566447314,
37497993725218904,
47891776762360490,
42196758066888823,
48123541782723801,
38291309635078256,
40761518863708369,
54317756807800873,
47930053493457581,
54360116942086497,
36697902197826600,
38885045015937030,
47270445799770437,
40045201453197341,
42838950335162767,
38394439795636356,
59092373178729411,
36377333677164557,
58917327751652705,
38910505692503059,
41853633020567879,
40990670345367717,
40517220241266863,
37119986163775556,
36433463297047257,
40925635536136256,
48925037986101979,
43577771096997954,
40551922062727283,
40129297727097112,
39391277569896929,
40094250587748487,
53147171218211377,
42154288710150215,
43086305135258129,
40875042305247344,
64761184213271775,
39421606909708584,
67012921347411151,
54399480712165796,
47164839988079227,
36582479041939740,
39512204625681014]

def segment0_8 : List Nat := [
54431950240360494,
69034877439228299,
54479642067253487,
53024104504580777,
36611590728233326,
36864641716000921,
40033434661996911,
57829876359204471,
54537524904016922,
65215914194637483,
37487454302936093,
40728471144056898,
39523827485038788,
58863684810063197,
37578164237738000,
40620487050596610,
36409942565628274,
65102243007192107,
57958403832780052,
44315481151042718,
37651307197024346,
65284729653455315,
42179731460261912,
57793351428797661,
42019874094156114,
60253405130173545,
36874983085635604,
59023285794664515,
37053224630671453,
39548052268315798,
36892523574235283,
65144879193563405,
39188476811855957,
60184421604830555,
36321516981541286,
40638977425856120,
36611615638204502,
57829876359202969,
42230929072769391,
40605802344135890,
36629156200751446,
60008060424556691,
47196623379460117,
48173356622844602,
65593825880696450,
48401498288554624,
36544459503336478,
48681945101562485,
54594628520126973,
48366387579776653,
37701207827198010,
39529728147540168,
36359814579075727,
65452014566673015,
54659476234682399,
39851970965582102,
36135356965399039,
48545958209855557,
45059732411943211,
36134676846744067,
41747652135741440,
37616139996121249,
44245140143004121,
36704936697509924,
57721546663345013,
39329059261802681,
47094533829223621,
40060835964622878,
59127545077379461,
36101975358109721,
41906005885755715,
38405383970304164,
48854033452542511,
37154894516762687,
48891076051864277]

def segment0_9 : List Nat := [
37196178290555159,
39425592659155680,
37278573346785511,
48646811304692349,
39076377940822240,
43086309220610209,
38291309635078256,
65610389232259281,
39993097443346728,
51811398246072577,
40997481760684313,
65074245511960751,
47143790295165055,
40340952893702835,
43656685507979696,
65399315306204789,
54809719183284658,
47199941170389195,
54866828713322690,
44421532830746828,
36736556485830839,
40429369247955834,
39479039966370089,
57616034450435355,
36329995276529854,
42944968330883125,
36348807429206047,
39564912943132870,
42513915170834465,
46373245720515865,
57886920659526762,
53941303503897592,
43003980280894026,
54053900266992048,
40725913168675824,
56034020240583087,
42037431924648275,
42874126159258725,
42196758067681510,
53749356234996953,
42084126518553073,
43455004074118133,
44615348932030687,
36794461938577558,
36645837928999347,
42912817742022921,
46763410848954775,
55770181306145769,
42055926102642923,
40605798283929748,
36293326747523561,
53679338672038147,
47156424192498290,
36028848718098635,
36687310155913255,
44245141896110969,
37598564994426971,
41747652135741911,
36544459500570785,
68488229736739445,
38394439795636356,
43613324004295619,
37914262337456233,
49809186699536741,
46605680615914101,
41711108842920383,
38916785261140180,
46429396135354470,
37143367062239509,
48783681753459415,
40943297335040065,
48977215958040663,
43331212819017795,
53783497181200977,
39082958008617305]

def segment0_10 : List Nat := [
55997836827496609,
40097394335779088,
43014415654011441,
39125134082445827,
46217766873109491,
40836507594025085,
39706665205552123,
39548926749374578,
56770784089177235,
40006349452783674,
46323801051004989,
38475615302568349,
44492640703939039,
37686543325993008,
40761516315941340,
41086389397674270,
43578929277346813,
37227257284221350,
51811394160888703,
40188215316699280,
46394228531763452,
43701095679189657,
66801293763391187,
37508697950283926,
44144328571104989,
47347285885380966,
47129621866501133,
44761198470646025,
47415245119248518,
47542945666140585,
42415846153574855,
47783427177453722,
38055584436570883,
37286200810166702,
44214594587779709,
43408867749399019,
47307933650740177,
38471647660275825,
50614731505738553,
38498773770033507,
47182512694520629,
38580248350141490,
37807918657139657,
36089882720295131,
41640720704485687,
42317540289337427,
40709848832153401,
47288982634617471,
37458058239281231,
43153712403569286,
44109181033398079,
43206892030532659,
66815602396156137,
47798356940370136,
43474451421928199,
36829166339569774,
42468475176247812,
54976994653216991,
40608521099982996,
43489146764852278,
43725851946154223,
47485188729314360,
50666805787743039,
55099804975858316,
39767663778790161,
55160346847021714,
44056524721793477,
46708564186121280,
43792157198321727,
39609419302812252,
37101920392917062,
41818010570527455,
37633749366519897,
51633377236935125,
36722494528014373]

def segment0_11 : List Nat := [
45760104301740915,
45093472915499338,
46217765169977538,
37304119577090322,
41782846926766277,
38934351874496516,
39391275803550030,
37119986163087495,
36433463297047257,
40925635536136256,
48925037986101979,
39108443471544386,
37526128051042497,
40129297726073009,
43648550714042849,
38002567906818270,
54063756472785169,
38036102063294951,
40551924055735455,
43753958306220312,
63635381672879553,
38486198175758618,
63600208307405279,
38239924756052389,
37207886660728909,
42124447679928676,
44386318695983531,
37053914043635856,
51721372564649110,
38616566754009421,
40464055849171026,
36891339069448779,
39040737983373581,
47869137573632293,
46323801051005115,
44835568531523997,
43578932901510125,
41354239655762342,
61873812237024635,
41407841106553255,
40340952892886397,
55217638442113225,
39002727082144376,
43806134238693393,
61769985278467449,
43905914942568893,
63403275420061047,
37332166262464756,
60572543001712803,
37498337685645621,
45221970514792964,
51796898231648892,
36662117924597874,
51598211814599543,
36544459501705255,
41429600764490357,
37681244850776105,
56682521932571803,
36734202847942800,
39529728197464956,
36349932835692780,
47147325277313655,
36820892160911510,
37242709819363846,
36225051259121817,
41482392027996475,
45250214711406595,
45079875825849338,
45325822858334562,
37875978761929680,
42310128074183025,
38376933504841949,
36662557842617285,
39900512887648274,
42345338878871597]

def segment0_12 : List Nat := [
37950812254616068,
38986328931060078,
37771226877485207,
53076875121139765,
45167440067281119,
55310134670754056,
53799947917840412,
45321597088588946,
51796898232665040,
36032905215733874,
37633749366519897,
47270446378443221,
36034183035070493,
53852638613958963,
38615565917497455,
37191111646835165,
39056947781390856,
37389185686790213,
36231067041945778,
42415845087772987,
36421254081920070,
37806038015219764,
36823185585359086,
38950415462568454,
39623410187313155,
64819666273654370,
36042955917947516,
36544459503269895,
41429600764490357,
37059271735863587,
39529728780205206,
36192547020945610,
40356546156232296,
36908724438278166,
41499992938000485,
36066687267239937,
36028848718098464,
37104712776566945,
44350676087786207,
41803045927823451,
45689744155888167,
36687327326705995,
51563036015670137,
39311501431310520,
47270449541143753,
37142490755868701,
41711108842920663,
37178517082912773,
48891074407998163,
40885117229101221,
39109852303767743,
41326236630366485,
45863991138659713,
38486748519917704,
45303492738900447,
39431777203701822,
48977219062447729,
39988965142671427,
39706664223734017,
43577366190524528,
57686431069945971,
41241179661109479,
54063756204020353,
40132321904331171,
47235629771604449,
45093267173173385,
36258827703828674,
39135081418401948,
46217766604334067,
36241651602036890,
36530799687905915,
39575298345773297,
39623416625913267,
43471004852480663,
45830842102356557]

def segment0_13 : List Nat := [
41891066996844727,
39023939145515562,
43560401363128654,
39359501531680941,
45224538933815589,
60715129037858173,
39383916001777853,
36961329948779718,
36417951427062095,
61803104375210617,
37788325076250655,
61767926906984615,
43394366318557429,
46235853051284039,
37332169580159220,
60572543001712803,
38090991632886069,
36028797044208666,
54487522877663539,
37603463095429647,
44280315941933527,
37823801426090076,
36997256515922039,
45178203301562742,
54873249930105307,
36119532517013880,
54662173486204951,
42697760557836494,
41499993862987845,
55400499730385129,
37788025547133985,
45336571301919822,
54540331412380703,
44880108368879710,
37563888237938860,
42740604431587708,
48703557393818056,
39456477057279564,
44989398009249863,
53182315250053829,
47946979642058885,
65319905227257425,
48006338377414670,
39564913143748287,
36939822571702403,
48611608376733732,
36447599648185424,
64375674030659787,
39544462544230851,
48577905256928893,
38603357188671633,
40640012245887942,
48116905311390382,
65145822057432647,
36324053148351153,
40568337815735924,
55487996820368051,
55526890586414773,
54959655999485965,
48959577747632166,
48234329602717984,
54452330780013801,
45326449944611342,
40761516265374739,
42335160547793348,
39635550354129117,
37119985435437509,
41711110520437465,
37178517082912773,
48994814158648019,
41488645623310869,
54522084663605466,
39676574127335879,
40129339954447313,
48310559576340770]

def segment0_14 : List Nat := [
40409402638195769,
37242967310940257,
66870173780426999,
40207416587500031,
66834577024944359,
43554705417365865,
64933360836853331,
42617493167200620,
64968596949935145,
42626751728642132,
54697349276746799,
37860334804998522,
64549397236893939,
41180739847530592,
40219669809876576,
41519741718135290,
38229177942229233,
41537359048841259,
55191279207050977,
37011477422475966,
40146082575922906,
41553542783351166,
55122362085806157,
45467367209294359,
40855104492659762,
48451262735772097,
58042699261975787,
48510712941081284,
45640230653430048,
65176924656447742,
39453302247867670,
45489948576448583,
59127551042311503,
36289389921892377,
60218230404324991,
37570493245757538,
65215909555388019,
45522230338345030,
59872322303436955,
37367959452702916,
67752161304438381,
39545149860633027,
67822538704959101,
36198819875227841,
40339115543299684,
45614385337080521,
38638589882469700,
36293942673154764,
60008060147814659,
36500393389893762,
38705977331057944,
36645820749594851,
60113020843579655,
39442396725030933,
37101920392917020,
42380488261978847,
39293943599016043,
57510467635369165,
37841393614551047,
48818860496908343,
37154894515935236,
38123146364193493,
45407332059252803,
39866559518347997,
44042271594780983,
48715335645689973,
48286815970813993,
53151965173091021,
37995574627523012,
39600212873210373,
38463675147966534,
45232045068446521,
36781799594514484,
50509600570982503,
36933034256738444]

def segment0_15 : List Nat := [
38967551912349732,
39900804568037445,
59834316859164717,
40247425603484032,
42345343651945751,
36329316296008136,
67716260460720377,
37745745346574795,
42274950834464359,
38828138734557338,
45302585971794029,
37956920313346199,
40165658297889130,
40152481658427852,
39076816111792214,
39375823964625085,
40322933305994434,
38810449881588097,
65039693062013137,
39447119607003145,
36154579431194695,
67857688659283567,
36268756949338136,
60253407386039937,
36134796906919956,
37806038627407941,
36084236465862657,
64897644073461796,
48671610390460800,
58987330786054344,
37737378033678454,
67716263942446695,
37570493245757538,
65215909555388019,
45522230338345030,
59872322303436955,
37367959452702916,
67752161304438381,
39545149860633027,
67822538704959101,
36198819875227841,
40339115543299684,
45614385337080521,
38638589882469700,
36293942673154764,
60008060147814659,
36500393389893762,
38668370605802774,
36645837929459831,
60080490770299145,
55149012225013781,
55042298172589110,
64506942859949286,
41095346625000500,
58077772820885087,
45308892114106893,
37260529295721493,
37837177346218007,
36997256515922039,
37508696940562806,
54873249930106589,
36119532517013880,
54662173486204951,
39003964251248764,
66798980319499987,
44932489482010916,
38229178495647952,
45438152554551339,
66885968222090305,
42751022481269238,
37386092974151767,
45449939582544322,
54927413507517499,
43930045148352892,
58183424905971997]

def segment0_16 : List Nat := [
48494813714115091,
41101441285264622,
39694193807389201,
36028797317157497,
61099807934003507,
36805038067124474,
63599083025862913,
36222903796211734,
41640713380794683,
37242967106891778,
39251910569509111,
40463462843758843,
62651960033922439,
36341274943142335,
63458844457765113,
43823587553819068,
60679252363087289,
37765795403278797,
64933360836853347,
41600961775168210,
62684297664497851,
41343106744899888,
61838618662808955,
40317828989442100,
65039692760448445,
36200176753080783,
62524816959729252,
44228149235912800,
38932144399112370,
41424539506550859,
61733082633989651,
37325010895939891,
39127768528831936,
39707068013609280,
60818778627858623,
36523045025939557,
48959577747632166,
36561965792098332,
64514215414596211,
36601001340315759,
47199939087874118,
42597838865283174,
36997255106010161,
42615361875920958,
45232045068446761,
42633006061664298,
54732523648973871,
36119532516522267,
50473187393273879,
38515506048739705,
39919749773906739,
42385874839037993,
48871662441115229,
44016226313621814,
47308738839591963,
36421254081920086,
40409398081951796,
36910408539884217,
45196370641956965,
48318926181284106,
66869778568516665,
36066687267239937,
38967551232842038,
38722800219273453,
55016785531439623,
36803790175204047,
55157527004436737,
55591424232978545,
39694192989230131,
42811145324849310,
37648568823147025,
45389878103728576,
54838712849573975,
44130361069392024,
37386093767418090]

def segment0_17 : List Nat := [
55618205230098881,
45811059441845309,
41821360657269290,
45654568356958761,
39654449874573312,
45899997954955301,
41889700847925251,
39372473342366254,
37526345122783233,
41429598134612006,
42591705043709984,
54767688022703153,
42652660364687402,
36433461602427943,
55670774972885369,
36683178660794653,
36084313772616797,
41552765088688439,
47200419319435644,
36698966881188961,
36158256179052550,
57651187977406063,
36602236069365946,
69667247601307718,
42577859042466108,
69632071878744621,
37759025850255567,
53147171218263651,
37261993896733186,
48994814158648939,
36949853015750759,
48818864338919675,
37154894515935236,
36662556835842773,
36838906800779282,
39564913349371973,
42782720526098690,
64897650583668041,
38101316859902191,
69578092515071826,
55697841615984951,
48891354664861371,
37190329887524907,
40409404289647324,
44119082806718600,
64863228299437383,
36189310827358590,
40550371936300644,
36514361057448032,
42926579734933749,
36028848718012610,
36561965792098332,
47235629771655795,
36241647104831520,
45795330096751227,
55748470413408298,
38091096622604371,
55766045424880006,
36943782322698871,
44262807881286356,
38052268070680406,
41692005427552514,
37208477776719730,
36134679242260562,
39321250522267648,
41237082157439310,
45814068364064976,
42573659067619371,
48819320701042770,
50283006624022781,
36028848718012934,
45711433724938788,
39445051735096101,
37985954132158619,
38123143625245189]

def segment0_18 : List Nat := [
38456991573215479,
45232045068446521,
41014524945578026,
36433461602427703,
42756047837440140,
50614729684785239,
36827541315545238,
37931459923567118,
48802778860448107,
55842352158294829,
36134676671477843,
43050039564064768,
36665440986736869,
51598211814599543,
37896738867746855,
36662555300813161,
36768270262675847,
38088860332718183,
36361847049007360,
42345336890908870,
37701781312846308,
38967552764892311,
38757253948389529,
42274952938049549,
39548926747810066,
43437437384621203,
45514396243503361,
42980160431132827,
37847948633290854,
39038412912873527,
41203056008780071,
50509600570983291,
38491900655310852,
38792044973681461,
42360768934864937,
37208474861627821,
38041274995241018,
38052268305871056,
41697205082425729,
43490189432152961,
42468834330068069,
36946031879346567,
48822792627767395,
51756558686052605,
41571272593240132,
45247490592913935,
38246203364429933,
40165658974033996,
38709915104701141,
36134676671478489,
39445051448879104,
36601806625056840,
48994814158647366,
36773931155306599,
48818865459165287,
37154894515935236,
36662556835842773,
39653656567885842,
39564912602738805,
37716170945310976,
37498628730262679,
38070057883570293,
38037064516222835,
37191676776077622,
37542898211984092,
37666634313551930,
61691558885848167,
37278303621522802,
60644105772713984,
43859458776943038,
39002733001172503,
41599964164245947,
63528001040124091,
40298158986975389,
61873806725195195]

def segment0_19 : List Nat := [
43765246471498031,
61889944138008001,
39707060396749318,
60785040795533505,
39692773916150231,
37289960355864629,
65003188851310592,
36921472663193849,
37242710733621349,
36084236465854475,
64897644073461796,
37800996067719603,
39287145533792423,
43886931191220944,
64863224213835289,
37782992377133501,
60963124132305065,
37261993898133946,
62722359732639339,
42866635341945148,
39038416008611307,
40298296793356590,
64968596949935547,
38856991307589875,
62755319319527025,
40509342326394889,
38918701147643364,
37332706253972014,
61733756129663139,
42972102574254473,
60607741735755187,
42839180816413799,
63614381699372575,
41642354979766345,
39109217084672176,
37817695108598061,
36134676670321792,
41818010570526720,
36544356429699072,
41228184028504693,
46269951405288004,
51668571960451365,
39273344328771622,
57580827806387409,
45693858715412667,
50160058844132135,
37297102505783328,
62543637510906053,
40555496963516572,
39600211026393173,
36579578094016524,
39692773707788920,
41700501234096171,
45338371085890433,
36137090328766514,
41482393193830469,
38721836422340611,
36751546089132551,
55908389940378729,
51396491629409127,
39343906634582033,
45196371061578951,
37985954132158619,
41711108842920453,
38934386032457770,
37458051047057738,
41219961441180782,
51705961278185995,
45795031111195759,
38536646870844203,
56067203640036465,
40485868793996143,
40191093569776757,
40497800139588477,
41572543420917919]

def segment0_20 : List Nat := [
57686431138820623,
38678088263950381,
38325600523778140,
47624135090072099,
50337484246335505,
45764728183331961,
40220482718653230,
43226072594039932,
51326288813877477,
36134676671685759,
47094533829222400,
40555496961447966,
37260527591897173,
36773123492042775,
39445056385972327,
43025016937654344,
47135735341704675,
43611475974275103,
69632071810781301,
36787050073792770,
69562261267808371,
47130180193628276,
53138734290735748,
41429598134745804,
45908435330693530,
39635552400676025,
36904671600994715,
36662561030938893,
36840777770543495,
41482393193830469,
44842835132035802,
39564913143747207,
44748122801555587,
64897644073462409,
42781663540296064,
53218141391975753,
39830694474975531,
47491215179955927,
44664061048641588,
47572810336191107,
56332181932853265,
59799790699827320,
47526864921770081,
67011326359179505,
45970589934287412,
40185422206438586,
37490968621404215,
64396201251939463,
53142182759355388,
53101969269740236,
48506032217907200,
38376933504195070,
64481181277893573,
47982679776459430,
39512211719538369,
36213439827372252,
36662560553257161,
39658931294971950,
48715335645689973,
45061912716004012,
39799412989661894,
36646390424154352,
66310865818056969,
48182174379133447,
39768266079927874,
36294495184626334,
66244526207148291,
56617075290165940,
66758534812051044,
53138734290474594,
65003187563805388,
37896738869279008,
39512205972167017,
36207803127392476,
36662558731729097]

def segment0_21 : List Nat := [
40687230251415621,
64618582801608409,
37261993898850520,
64654417207842411,
37520671408379956,
66381185991712477,
36899155710302883,
66344017083844877,
44012051816769823,
56823264084946509,
48889759422382194,
36258827693470721,
56421190526277808,
40129340779825204,
36201069376911457,
40498876977325680,
36803790175171017,
42486427388854529,
37961473489041521,
37366892847020394,
9907425363]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 11 keys) 11 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
36028848719248523,
43628864980056125,
64828550515409093,
56458870393055965,
66766092278140485,
48943430506846411,
57197074660046419,
38439657730738648,
48646812311108557,
37261993895407648,
38123145994987115,
37119985433643075,
69667247601308377,
36119532516325439,
48748508915826711,
39653656567554099,
69632071676555381,
56487307883749741,
37190593532897363,
41677771243231348,
39705936336105586,
38048471702757442,
39623410128798879,
36028848718387928,
45890808790231602,
65003194405160125,
36544356429699072,
37260527600198261,
36435573589882922,
66938997473540299,
36253880605173836,
37526347337314939,
48911785332566087,
40340953735473180,
43744510576306608,
64793771750389461,
48935991451752884,
64828551925100117,
36421254081920139,
40129340779825204,
44262807881099695,
39692773779060566,
45948239856482401,
66869778568516791,
44282272471036160,
38052269102489428,
41678551631241474,
37208470067355506,
37473478278330605,
64897649853665107,
36764232896909429,
64689570117454029,
38030734040500268,
40271194914442975,
37006806391130425,
40146086594195162,
39451681318462006,
36257495601537107,
59127550428870273,
36392469162162201,
59058523988075871,
38652343640320180,
59023284578393723,
37525842455423118,
40657352776725785,
40596933079976055,
60077827613175959,
36321448036636759,
40568342376928884,
36629173380616362,
60045314962987157,
36716644970301461,
65284729653454848,
36374310065604632,
59023284594845025]

def segment1_1 : List Nat := [
37525842455423118,
40657352776725785,
40596933079976055,
60077827613175959,
39179147561953329,
60184421604830555,
37297105746323637,
58884781656344773,
46032325719592976,
40585302675409156,
38309914824972322,
39442405748944211,
43050037755853435,
38354290847000805,
52971227278748623,
36268756949338136,
60253407386039937,
37570493245224980,
36961234704256627,
42699612567259281,
43088026544797813,
39091598524829708,
39530104275367195,
39737372927641685,
65180075553161479,
37543023188035644,
60077823788545303,
40171319321192625,
38740445869937034,
44351252029001906,
59058529088413965,
36500445185366195,
38598723399353618,
36293959853019224,
60010139189219589,
60600031108003861,
37256029644101138,
41396020780728359,
39038544857630077,
37026561889392942,
63563177090586875,
41741250407675981,
63457807558757913,
40340317633497334,
63635384055524727,
37326478944111031,
39093617759892926,
44298645751072977,
56577343812975999,
36028851222352080,
40423398998771962,
42380488261979537,
39293943599016043,
57510467635369165,
44368217841414355,
40483044843782317,
41883517569095869,
60890522223839421,
36253948208687566,
61002117149718730,
38240838919350563,
37225556819046477,
43078669681702965,
37282753955648905,
36171656545818979,
62612746973466217,
46116241659836988,
37845726298355831,
40463462934640888,
36433461602428295,
38850582535579788,
62755319319527025,
40493673262027006,
40286931422975362,
36505341135229393]

def segment1_2 : List Nat := [
38932143426191605,
39400888849180979,
63387280957918403,
40333291882748012,
37947712163937717,
39409649879353388,
57528081954598095,
39848432483000430,
50512114168920295,
40331332686563466,
45321995724158400,
36720349049934348,
57651187977404416,
37042040720476346,
61838613427871812,
36252522885142584,
45232491350714570,
38187628826703949,
61767928315693223,
39383845927524543,
40393280189516998,
37858909759181123,
45090097867540493,
47204268378628141,
36687327325585414,
51563036015670137,
37633749366519897,
36699114523779541,
43085024756912140,
44421536228423763,
41396020780867641,
39038544857630077,
37026561889392942,
63563177090586875,
38552133859153968,
61803102956841435,
41747829952137540,
38967745937126935,
48971621698615541,
39076317895618644,
56580981916063933,
38052268305871056,
49019536842721665,
51756557294574049,
37229859827544158,
39372472738666750,
39690179514165407,
45302585703696561,
39419134155487619,
61944833162263759,
56607541457320406,
61733756398000372,
38152383778302345,
39163599839319570,
41607075088115786,
56858818730653045,
36028851222012112,
37914262337456233,
51668571960451429,
47717593630091302,
43613327007869711,
45491342376400903,
60218230404324687,
38757255408003183,
49598112024715277,
37304119577090322,
64828550515409093,
40804982485167250,
39582521838967205,
39248881711999023,
40444917037779837,
36888711873063452,
56770786966667331,
47763447063210275,
53957581442044683]

def segment1_3 : List Nat := [
39584128219961470,
50580584603442791,
42798292576745549,
40657351510589191,
37099803567438238,
43474484237704537,
46103270127189140,
38127192668328023,
40392546330478839,
36433461602427711,
38850582535579788,
56682526613411441,
56664956183396447,
43508365566201911,
38709896574650781,
36822310372639542,
37949429547285149,
40516170713184622,
45589042321455646,
38037075945145681,
56701965597870509,
54063754536861857,
39958557471115536,
37657390283777020,
38053239950172447,
38760483239414013,
56781628670957930,
60149382062159629,
36505882840993801,
59770808236826867,
56834325260804641,
40620487040366850,
42549615492638754,
47200080674991445,
36687327325585414,
51563036015670137,
37914262337456233,
53182316574861669,
39749020945361029,
39635599732269094,
37039223202814353,
53076871058829380,
36881615183653243,
37384472823627843,
38250456247425297,
50580584603441515,
43320269515274450,
46288632843324407,
46116241659836988,
37845726298355831,
36119532516538616,
50438012013928471,
37990232717666801,
36258827692614149,
42365033876789424,
38229178359022147,
48893783819130923,
51756558703006721,
56894066637926468,
42327737465354831,
46163881365692526,
36979963932754743,
45160735697292451,
53974744795786233,
56965801719259553,
37526985811871932,
38605614764415154,
53072229126284457,
65243045986992520,
40060835963338791,
53182313907302789,
36459282155055237,
65319903950851361,
36392469162883086,
58987330786143583]

def segment1_4 : List Nat := [
40253181706614902,
60113022060051399,
42478730157013251,
43014421030754695,
38600641603332233,
40709848161643466,
39197703183591994,
60149227174866269,
36321439023093909,
40607645095284338,
38300413874968610,
49064792991995219,
65003187563672187,
45711433724938788,
57372932423367461,
39751101505194545,
64864125947324454,
40687230251415629,
37225556143531737,
37014535164815407,
36961234910435579,
41162391635319003,
50300832796997229,
39673826421172308,
53076872485462993,
56981805247944787,
40061161544434477,
46005260535703793,
64793772295042227,
43678006743833012,
37516795305059603,
42399209190058382,
65020802010035819,
36787443672187040,
50406390098911347,
45746678245292145,
67011326304174318,
45983414752770612,
40115021279577270,
37244840515557970,
61057931456763276,
65003187563740784,
38978933792671994,
39038544656474299,
37367959469709701,
62649202722844269,
37397475097332112,
39249213330047223,
40463462936033531,
62579381167658375,
40511265447881165,
40286936589921762,
36505179562283474,
38932144130775285,
41442956769335497,
60607809783985685,
40507488250734836,
62746764665184325,
40409251510977934,
65003193943709073,
39067668397283495,
40444922704963755,
43049788873336908,
64864131056698857,
38171547647064141,
38967746398509239,
37297105876564220,
62543637510906053,
40509342326401180,
38918706977328612,
37332715582104110,
40303930906925219,
42990244876491060,
61733761238806035,
39451965678201225]

def segment1_5 : List Nat := [
64962537756620222,
61832365398058364,
62747176453527146,
36151942488229262,
61099807406020207,
43078669681702965,
40374735271777673,
41741250410530824,
62612746973466137,
38187079249738053,
60642375764533415,
44170431928580301,
64809696624537061,
37729759751246078,
38882726225285362,
37332173879486491,
63387280957917349,
41617504290777395,
63614381657138549,
41642354979766345,
39109217084672176,
37817695108598061,
36028851209798831,
36561965792098332,
61099802313622131,
49078754532624634,
39530097468152443,
43078669682587666,
40374735271777673,
41741250410530824,
62612746973466137,
38187079249738053,
60642375764533415,
41250249564338381,
62755319319526017,
41870124639313951,
37809749219897533,
49082518586354138,
60715132939341341,
49112394885192042,
61876195012120091,
36093644627536608,
37225161476280631,
38968161689131064,
60995457400332475,
36805040067795332,
61910224978319617,
42996995212055725,
64828551925099907,
36200081382973693,
39200184379469410,
37349611442512075,
60572543270049971,
41478141514717578,
63423212662955381,
41654173890904137,
39109217089093808,
41336132314986705,
36715608360037761,
57107681323862016,
36257495601256642,
59127550428870273,
36392469162162201,
65251128556213599,
39461017258485958,
38758142557165179,
36972410748721349,
65144884008495303,
37098562202908882,
58952154803084633,
38277186996320315,
58863684771939605,
36293934653640792,
60010134088257797,
37213873076087154]

def segment1_6 : List Nat := [
36289389919207463,
59092373178730111,
36972994126088211,
65144884008495303,
37098562202908882,
58952154803084633,
36874554637465659,
59023468926685387,
39470518338508997,
65251133194909307,
43647906095699118,
65056046880495221,
46040986646257690,
38615141511624852,
36409941550606466,
63520407533626544,
60776886177617338,
36726993079825854,
61803102956840960,
41747829952137540,
38967745937126935,
39577394350897397,
61714022231807411,
41431007910469752,
39178443249832116,
37817609246972212,
37594501603378353,
44280315941933527,
36687327326541916,
51563036015670137,
41838970028505416,
47270446714477093,
39746134290442269,
45830840451022886,
44249118134115049,
51704674424467573,
38622519947614351,
39530099973237213,
39619725010122770,
39249212995151289,
38187079249738053,
61767932006869159,
41694468948526255,
45904363370517377,
41894674542030942,
40497797119892014,
36804374496145543,
39425886889507073,
42849627332676055,
37507156702664223,
41882881738144214,
39076317895618749,
45259156381297382,
61876200231353787,
36505887022246410,
63423212662954227,
42973467585122377,
38932144118847650,
41635113649678411,
36028850244889971,
49135691707265235,
69050343111168067,
49153014578267313,
37242717273497685,
43100856628238805,
36029137087205382,
38621278684328338,
49215686673469440,
57227434428203267,
39465689982147038,
49170165451905111,
36044673638463683,
57262618800372918,
38621273641228764,
49187757898006698]

def segment1_7 : List Nat := [
36040524289018003,
65112778494974701,
46197837554739200,
46195337697689669,
36961234574210872,
47210247659043079,
57280647677480960,
59127543453882568,
44413855075989529,
65284729653456147,
36377232544082397,
60046251315471713,
39091598502042080,
38792048505287963,
36902608872990901,
60149228642806029,
36500427929860335,
38705977331057944,
36645820749594851,
60113020843579655,
36257495787204629,
65112784924341889,
36479880358238686,
58885140957289759,
44467265381009427,
40761521689527637,
39179559429793940,
60184421604830555,
39104105870321845,
39529728782484763,
36321482220222582,
40638977425856120,
36611615638204502,
60115657954134169,
46197083201726485,
59127543803375685,
44413855075989529,
65284729653456147,
36377232544082397,
60046251315471713,
36345765822110176,
39564920182499526,
38344567081832565,
38758137343415929,
39479160246523952,
59058640749210907,
39541436855867587,
65126415644808829,
36611607853580656,
60077823250995351,
38097468107966524,
68488234859104256,
42309526128535983,
36034308246880054,
37530585509637305,
68488234859104256,
42309526959008490,
36034273882947382,
47153518527818479,
47315793358475264,
57355929696573470,
47139888683868795,
49258121144954911,
36030520102007416,
69077370783646448,
37530584094208000,
57403303899138516,
36044916840747208,
44280127407436992,
39536110265941192,
49275718586476662,
36044899665225927,
38087798900303041,
69007016206668355,
46214673390342226]

def segment1_8 : List Nat := [
36030543942993986,
40732404884836931,
57493824071669760,
39478200086037787,
38762062669339858,
49310902975338693,
36043052850483403,
60193460665604851,
57528150293716992,
39531938725234301,
59067439684039881,
57520088343419356,
59092373129321753,
65171988480067608,
65224746125897728,
44434453752429768,
65319905427224181,
57579225555032080,
36031052732609814,
38730959015888074,
57667469953095680,
36646779243987209,
38730958516178128,
57667191589730671,
57684783220361481,
60193465591825751,
57749281870354912,
60253406178092379,
2069]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 11 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_138063.Certificate

namespace PEqualNP.Outside.L_meta_138063.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138063.Certificate
def row (j : Fin 10) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[136,21,70,22,37,129,42,38,69,26] : Array Nat).getD j.val 0).testBit v.val)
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
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 1)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 1)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 1))))) else (if n < 201 then (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 1)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 1)))) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)) else (if n < 209 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)) else (if n < 218 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)))) else (if n < 220 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6)) else (if n < 221 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)) else (if n < 224 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)))) else (if n < 226 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 7)) else (if n < 227 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 7)) else (if n < 230 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 7)))) else (if n < 232 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 7)) else (if n < 233 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 0))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 0)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 0)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 0)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 0)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 3)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 3)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 3))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 3)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 3)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 4)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 4)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 4)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 4)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)) else (if n < 266 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)))) else (if n < 268 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)) else (if n < 269 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)) else (if n < 272 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 0)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 0)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 0)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 0)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)) else (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 5)))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 5)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 5))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 5)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 5)))) else (if n < 298 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6)) else (if n < 299 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)) else (if n < 302 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)))) else (if n < 304 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)) else (if n < 305 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 7))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 7)) else (if n < 308 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 7)))) else (if n < 310 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 7)) else (if n < 311 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 7)) else (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 3)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 3)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 3)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 3)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)) else (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)))) else (if n < 346 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 7)) else (if n < 347 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 7)) else (if n < 350 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 7)))) else (if n < 352 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 7)) else (if n < 353 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 1))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 1)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 1)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 1)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 1)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 2)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 2)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 2))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 2)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 2)))) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)) else (if n < 377 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 4))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 4)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 4)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 4)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 4)) else (if n < 386 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)))) else (if n < 388 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5)) else (if n < 389 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)) else (if n < 392 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)))) else (if n < 394 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6)) else (if n < 395 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)) else (if n < 398 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)))) else (if n < 400 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)) else (if n < 401 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)) else (if n < 428 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)))) else (if n < 430 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6)) else (if n < 431 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6)) else (if n < 434 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 7)))) else (if n < 436 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 7)) else (if n < 437 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 7))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 7)) else (if n < 440 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 7)))) else (if n < 442 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 0)) else (if n < 443 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 0)) else (if n < 446 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 0)))) else (if n < 448 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 0)) else (if n < 449 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4))))) else (if n < 465 then (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4)))) else (if n < 466 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else (if n < 467 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)) else (if n < 470 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)))) else (if n < 472 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)) else (if n < 473 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 7))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 7)) else (if n < 476 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 7)))) else (if n < 478 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 7)) else (if n < 479 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 7)) else (if n < 482 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)))) else (if n < 484 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)) else (if n < 485 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)) else (if n < 488 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 4))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 4)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 4)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 4)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 4)) else (if n < 506 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)))) else (if n < 508 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)) else (if n < 509 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)) else (if n < 512 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)))) else (if n < 514 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 7)) else (if n < 515 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 7)) else (if n < 518 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 7)))) else (if n < 520 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 7)) else (if n < 521 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 0))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 0)) else (if n < 524 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 0)))) else (if n < 526 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 0)) else (if n < 527 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 0)) else (if n < 530 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 2)))) else (if n < 532 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 2)) else (if n < 533 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 2))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 2)) else (if n < 536 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 2)))) else (if n < 538 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 5)) else (if n < 539 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 5)) else (if n < 542 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 5)))) else (if n < 544 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 5)) else (if n < 545 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 6))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 6)) else (if n < 548 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 6)))) else (if n < 550 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 6)) else (if n < 551 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 6)))))))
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
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 0 1 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 2)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 2))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 2)),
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
    toClause (covering C h 0 4 (by decide))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 0 5 (by decide)),
    toClause (away C h 0 0 false 7 (by decide)),
    toClause (away C h 0 1 false 7 (by decide)),
    toClause (away C h 0 2 false 7 (by decide)),
    toClause (away C h 0 3 false 7 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1)⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 1) 2),
    toClause (away C h 1 2 false 0 (by decide)),
    toClause (away C h 1 2 true 0 (by decide)),
    toClause (away C h 1 3 false 0 (by decide)),
    toClause (away C h 1 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 1)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 1 1 (by decide)),
    toClause (away C h 1 0 false 2 (by decide)),
    toClause (away C h 1 1 false 2 (by decide)),
    toClause (away C h 1 2 false 2 (by decide)),
    toClause (away C h 1 3 true 2 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 1 3 (by decide)),
    toClause (away C h 1 0 false 4 (by decide)),
    toClause (away C h 1 0 true 4 (by decide)),
    toClause (away C h 1 1 false 4 (by decide)),
    toClause (away C h 1 2 false 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 5))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 1 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 1 6 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 1 7 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 2),
    toClause (excludeSide C (row 2) 3),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 0))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 2 0 (by decide)),
    toClause (away C h 2 1 false 1 (by decide)),
    toClause (away C h 2 1 true 1 (by decide)),
    toClause (away C h 2 2 false 1 (by decide)),
    toClause (away C h 2 2 true 1 (by decide)),
    toClause (away C h 2 3 false 1 (by decide))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 3 true 1 (by decide)),
    toClause (away C h 2 1 false 2 (by decide)),
    toClause (away C h 2 2 false 2 (by decide)),
    toClause (away C h 2 2 true 2 (by decide)),
    toClause (away C h 2 3 false 2 (by decide)),
    toClause (away C h 2 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 2 5 (by decide)),
    toClause (away C h 2 0 false 6 (by decide)),
    toClause (away C h 2 0 true 6 (by decide)),
    toClause (away C h 2 1 true 6 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (excludeSide C (row 3) 2),
    toClause (excludeSide C (row 3) 3),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 0))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 3 0 (by decide)),
    toClause (away C h 3 1 false 1 (by decide)),
    toClause (away C h 3 1 true 1 (by decide)),
    toClause (away C h 3 2 false 1 (by decide)),
    toClause (away C h 3 2 true 1 (by decide)),
    toClause (away C h 3 3 false 1 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 3 true 1 (by decide)),
    toClause (away C h 3 1 false 2 (by decide)),
    toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 2 false 2 (by decide)),
    toClause (away C h 3 3 false 2 (by decide)),
    toClause (away C h 3 3 true 2 (by decide)),
    toClause (away C h 3 0 false 4 (by decide)),
    toClause (away C h 3 0 true 4 (by decide)),
    toClause (away C h 3 1 false 4 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 5))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 3 5 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (excludeSide C (row 4) 2),
    toClause (away C h 4 2 false 0 (by decide)),
    toClause (away C h 4 2 true 0 (by decide)),
    toClause (away C h 4 3 false 0 (by decide)),
    toClause (away C h 4 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 1))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 1)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 1)),
    toClause (andIntro (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 4 1 (by decide)),
    toClause (away C h 4 0 false 2 (by decide)),
    toClause (away C h 4 1 false 2 (by decide)),
    toClause (away C h 4 1 true 2 (by decide))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 2 false 2 (by decide)),
    toClause (away C h 4 2 true 2 (by decide)),
    toClause (away C h 4 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 3)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 3))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 4 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 4 4 (by decide)),
    toClause (away C h 4 0 false 5 (by decide)),
    toClause (away C h 4 0 true 5 (by decide)),
    toClause (away C h 4 1 false 5 (by decide)),
    toClause (away C h 4 1 true 5 (by decide))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 2 false 5 (by decide)),
    toClause (away C h 4 2 true 5 (by decide)),
    toClause (away C h 4 3 true 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 6)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 4 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 7))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 7)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 4 7 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (away C h 5 2 false 0 (by decide)),
    toClause (away C h 5 2 true 0 (by decide)),
    toClause (away C h 5 3 false 0 (by decide)),
    toClause (away C h 5 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 1))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 1)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 1)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 5 1 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 2)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 2))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 5 2 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 3)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 5 3 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 5))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 5 5 (by decide)),
    toClause (away C h 5 0 true 7 (by decide)),
    toClause (away C h 5 1 true 7 (by decide)),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3)⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 6 0 (by decide)),
    toClause (away C h 6 1 false 1 (by decide)),
    toClause (away C h 6 1 true 1 (by decide)),
    toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 2))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 6 2 (by decide)),
    toClause (away C h 6 0 true 3 (by decide)),
    toClause (away C h 6 1 true 3 (by decide)),
    toClause (away C h 6 3 true 3 (by decide)),
    toClause (away C h 6 0 false 5 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 0 true 5 (by decide)),
    toClause (away C h 6 1 false 5 (by decide)),
    toClause (away C h 6 1 true 5 (by decide)),
    toClause (away C h 6 2 false 5 (by decide)),
    toClause (away C h 6 2 true 5 (by decide)),
    toClause (away C h 6 3 false 5 (by decide)),
    toClause (away C h 6 3 true 5 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 7)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 6 7 (by decide))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 1),
    toClause (excludeSide C (row 7) 2),
    toClause (excludeSide C (row 7) 3),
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
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 7 0 (by decide))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 7 1 false 1 (by decide)),
    toClause (away C h 7 1 true 1 (by decide)),
    toClause (away C h 7 2 false 1 (by decide)),
    toClause (away C h 7 2 true 1 (by decide)),
    toClause (away C h 7 1 false 2 (by decide)),
    toClause (away C h 7 1 true 2 (by decide)),
    toClause (away C h 7 2 false 2 (by decide)),
    toClause (away C h 7 2 true 2 (by decide)),
    toClause (away C h 7 3 false 2 (by decide)),
    toClause (away C h 7 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 3))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 7 3 (by decide)),
    toClause (away C h 7 0 false 5 (by decide)),
    toClause (away C h 7 0 true 5 (by decide)),
    toClause (away C h 7 1 false 5 (by decide)),
    toClause (away C h 7 1 true 5 (by decide)),
    toClause (away C h 7 2 false 5 (by decide)),
    toClause (away C h 7 2 true 5 (by decide)),
    toClause (away C h 7 3 false 5 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 1),
    toClause (excludeSide C (row 8) 2),
    toClause (away C h 8 2 false 0 (by decide)),
    toClause (away C h 8 2 true 0 (by decide)),
    toClause (away C h 8 3 false 0 (by decide))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 8 1 (by decide)),
    toClause (away C h 8 0 false 2 (by decide)),
    toClause (away C h 8 1 false 2 (by decide))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 1 true 2 (by decide)),
    toClause (away C h 8 2 false 2 (by decide)),
    toClause (away C h 8 3 true 2 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 8 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 4))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 8 4 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 5))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 8 5 (by decide)),
    toClause (away C h 8 0 true 6 (by decide)),
    toClause (away C h 8 1 false 6 (by decide)),
    toClause (away C h 8 1 true 6 (by decide)),
    toClause (away C h 8 2 false 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 7))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 8 7 (by decide)),
    toClause (excludeSide C (row 9) 0),
    toClause (excludeSide C (row 9) 2),
    toClause (excludeSide C (row 9) 3),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 0))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 9 0 (by decide)),
    toClause (away C h 9 1 false 1 (by decide)),
    toClause (away C h 9 1 true 1 (by decide)),
    toClause (away C h 9 2 false 1 (by decide)),
    toClause (away C h 9 2 true 1 (by decide)),
    toClause (away C h 9 3 false 1 (by decide)),
    toClause (away C h 9 3 true 1 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 2)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 2))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 9 2 (by decide)),
    toClause (away C h 9 0 true 3 (by decide)),
    toClause (away C h 9 1 true 3 (by decide)),
    toClause (away C h 9 0 false 4 (by decide)),
    toClause (away C h 9 3 false 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 5))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 9 5 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 1) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 1) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 1) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 1) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 1) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 1) 3 false)),
    toClause (separating C h 0 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 0 4 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 0 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 0 7 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 8) 2 false))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 0 8 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 0 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 4) 0 false))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 1 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 7) 1 true))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 1 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 8) 1 false))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 1 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 3) 2 true))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (separating C h 2 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 4) 2 true))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 2 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedSelect C (row 6) 3 false))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 2 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedSelect C (row 7) 3 false))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 2 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 3 4 (by decide))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 3 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 7) 1 false))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 3 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 9) 2 false))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 3 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 4 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 4 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 7) 0 false))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 4 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 8) 0 false))⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 4 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 9) 2 true))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 4 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 5 8 (by decide))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 6 7 (by decide))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 6 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 7) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedSelect C (row 8) 1 false))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 7 8 (by decide)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 7 9 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 1 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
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
    toClause (forbid3 C h he 5 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide)))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 8) (bitPrefix C (order C 1) 8) (digit C (order C 0) 8) (digit C (order C 1) 8) (orderedPrefix C 0 1 (by decide) 8 (by decide)) (orderedPrefix C 0 1 (by decide) 9 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide)))⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 4) (bitPrefix C (order C 3) 4) (digit C (order C 2) 4) (digit C (order C 3) 4) (orderedPrefix C 2 3 (by decide) 4 (by decide)) (orderedPrefix C 2 3 (by decide) 5 (by decide)))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc⟩
end PEqualNP.Outside.L_meta_138063.Graph

namespace PEqualNP.Outside.L_meta_138063.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138063.Graph

theorem PEqualNP.Outside.L_meta_138063 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138063.Graph.ruleOut C small sep
