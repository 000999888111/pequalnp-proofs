import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138055.Graph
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

end PEqualNP.Outside.L_meta_138055.Graph
namespace PEqualNP.Outside.L_meta_138055.Graph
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
end PEqualNP.Outside.L_meta_138055.Graph

namespace PEqualNP.Outside.L_meta_138055.Graph.Counting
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


end PEqualNP.Outside.L_meta_138055.Graph.Counting
namespace PEqualNP.Outside.L_meta_138055.Graph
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
end PEqualNP.Outside.L_meta_138055.Graph
namespace PEqualNP.Outside.L_meta_138055.Graph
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
end PEqualNP.Outside.L_meta_138055.Graph
namespace PEqualNP.Outside.L_meta_138055.Graph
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
end PEqualNP.Outside.L_meta_138055.Graph
namespace PEqualNP.Outside.L_meta_138055.Certificate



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

end PEqualNP.Outside.L_meta_138055.Certificate

namespace PEqualNP.Outside.L_meta_138055.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [139,67], [143,99], [275,4], [277,132], [279,134], [279,36], [281,136], [283,138], [283,68], [285,140], [287,142], [287,100]]
def block1 : List (List Nat) := [[289,144], [274,276,278,280,282,284,286,288], [291,6], [293,132], [295,134], [295,38], [297,136], [299,138], [299,70], [301,140], [303,142], [303,102], [305,144], [290,292,294,296,298,300,302,304], [131,11], [135,43]]
def block2 : List (List Nat) := [[139,75], [143,107], [323,130], [323,12], [325,132], [327,44], [329,136], [331,76], [333,140], [335,142], [335,108], [337,144], [322,324,326,328,330,332,334,336], [131,15], [135,47], [139,79]]
def block3 : List (List Nat) := [[143,111], [147,149], [151,153], [155,157], [159,161], [355,2], [357,18], [359,34], [361,50], [363,66], [365,156], [365,82], [367,158], [367,98], [369,160], [369,114]]
def block4 : List (List Nat) := [[354,356,358,360,362,364,366,368], [151,37], [153,53], [155,69], [157,85], [159,101], [161,117], [149,23], [151,39], [153,55], [155,71], [157,87], [159,103], [161,119], [371,146], [373,24]]
def block5 : List (List Nat) := [[375,150], [377,152], [379,154], [381,156], [383,158], [383,104], [385,160], [385,120], [370,372,374,376,378,380,382,384], [147,13], [149,29], [151,45], [153,61], [157,93], [159,109], [161,125]]
def block6 : List (List Nat) := [[403,14], [405,30], [407,150], [407,46], [409,152], [409,62], [411,154], [411,78], [413,156], [413,94], [415,110], [417,160], [417,126], [402,404,406,408,410,412,414,416], [163,165], [167,169]]
def block7 : List (List Nat) := [[171,173], [175,177], [435,2], [437,18], [439,34], [441,168], [441,50], [443,66], [445,172], [445,82], [447,174], [447,98], [449,176], [449,114], [434,436,438,440,442,444,446,448], [167,37]]
def block8 : List (List Nat) := [[169,53], [171,69], [173,85], [175,101], [177,117], [451,162], [451,6], [453,22], [455,166], [455,38], [457,168], [457,54], [459,170], [459,70], [461,172], [461,86]]
def block9 : List (List Nat) := [[463,174], [463,102], [465,176], [465,118], [450,452,454,456,458,460,462,464], [163,11], [165,27], [169,59], [173,91], [175,107], [177,123], [483,162], [483,12], [485,164], [485,28], [487,166]]
def block10 : List (List Nat) := [[487,44], [489,168], [489,60], [491,170], [491,76], [493,172], [493,92], [495,108], [497,176], [497,124], [482,484,486,488,490,492,494,496], [165,31], [173,95], [175,111], [177,127], [499,16]]
def block11 : List (List Nat) := [[501,164], [503,48], [505,168], [507,170], [509,172], [511,174], [513,128], [498,500,502,504,506,508,510,512], [179,181], [187,189], [191,193], [515,2], [517,18], [519,34], [521,184], [521,50]]
def block12 : List (List Nat) := [[523,66], [525,188], [525,82], [527,190], [527,98], [529,192], [529,114], [514,516,518,520,522,524,526,528], [183,37], [185,53], [187,69], [189,85], [183,39], [185,55], [187,71], [189,87]]
def block13 : List (List Nat) := [[191,103], [193,119], [547,10], [549,180], [549,26], [551,182], [551,42], [553,184], [553,58], [555,186], [555,74], [557,188], [557,90], [559,106], [561,192], [546,548,550,552,554,556,558,560]]
def block14 : List (List Nat) := [[563,178], [563,12], [565,180], [565,28], [567,182], [569,184], [569,60], [571,186], [571,76], [573,188], [573,92], [575,190], [575,108], [577,192], [577,124], [562,564,566,568,570,572,574,576]]
def block15 : List (List Nat) := [[179,15], [181,31], [185,63], [189,95], [193,127], [195,197], [199,201], [203,205], [207,209], [595,2], [597,18], [599,34], [601,50], [603,66], [605,204], [605,82]]
def block16 : List (List Nat) := [[607,206], [607,98], [609,208], [609,114], [594,596,598,600,602,604,606,608], [611,4], [613,20], [615,198], [615,36], [617,52], [619,202], [619,68], [621,84], [623,206], [623,100], [625,116]]
def block17 : List (List Nat) := [[610,612,614,616,618,620,622,624], [627,194], [627,6], [629,22], [631,198], [631,38], [633,54], [635,202], [635,70], [637,204], [637,86], [639,206], [639,102], [641,118], [626,628,630,632,634,636,638,640], [207,105]]
def block18 : List (List Nat) := [[209,121], [195,17], [199,49], [205,97], [207,113], [209,129], [211,213], [215,217], [219,221], [223,225], [219,67], [221,83], [223,99], [225,115], [691,210], [691,4]]
def block19 : List (List Nat) := [[693,212], [693,20], [695,214], [695,36], [697,216], [697,52], [699,218], [699,68], [698,219,69], [701,220], [701,84], [703,222], [703,100], [705,224], [705,116], [690,692,694,696,698,700,702,704]]
def block20 : List (List Nat) := [[211,7], [213,23], [215,39], [217,55], [219,71], [221,87], [223,103], [225,119], [723,10], [725,26], [727,42], [729,216], [731,218], [733,220], [735,106], [737,224]]
def block21 : List (List Nat) := [[722,724,726,728,730,732,734,736], [211,13], [213,29], [215,45], [217,61], [219,77], [221,93], [223,109], [225,125], [739,210], [739,14], [741,212], [741,30], [743,214], [743,46], [745,216]]
def block22 : List (List Nat) := [[745,62], [747,218], [747,78], [749,220], [751,222], [751,110], [753,224], [753,126], [738,740,742,744,746,748,750,752], [755,210], [755,16], [757,212], [757,32], [759,214], [759,48], [761,216]]
def block23 : List (List Nat) := [[761,64], [763,218], [763,80], [765,220], [767,222], [767,112], [769,224], [754,756,758,760,762,764,766,768], [227,229], [231,233], [235,237], [239,241], [771,2], [773,18], [775,34], [777,50]]
def block24 : List (List Nat) := [[779,66], [781,82], [783,238], [783,98], [785,240], [785,114], [770,772,774,776,778,780,782,784], [231,37], [233,53], [235,69], [237,85], [239,101], [787,6], [789,22], [791,230], [793,232]]
def block25 : List (List Nat) := [[793,54], [795,234], [795,70], [797,86], [799,238], [799,102], [801,118], [786,788,790,792,794,796,798,800], [229,25], [803,226], [803,10], [805,228], [805,26], [807,42], [809,232], [811,74]]
def block26 : List (List Nat) := [[813,236], [815,238], [817,122], [802,804,806,808,810,812,814,816], [227,13], [229,29], [231,45], [235,77], [239,109], [819,226], [819,14], [821,228], [821,30], [823,46], [825,232], [825,62]]
def block27 : List (List Nat) := [[827,78], [829,236], [829,94], [831,238], [831,110], [833,240], [833,126], [818,820,822,824,826,828,830,832], [835,226], [837,32], [839,230], [841,232], [843,80], [845,96], [847,112], [849,240]]
def block28 : List (List Nat) := [[834,836,838,840,842,844,846,848], [243,245], [247,249], [251,253], [253,83], [255,99], [257,115], [851,4], [853,20], [855,246], [855,36], [857,52], [859,250], [859,68], [861,252], [861,84]]
def block29 : List (List Nat) := [[863,254], [863,100], [865,256], [865,116], [850,852,854,856,858,860,862,864], [243,7], [245,23], [247,39], [249,55], [251,71], [255,103], [899,242], [899,12], [901,28], [903,246], [903,44]]
def block30 : List (List Nat) := [[905,60], [907,250], [909,252], [909,92], [911,254], [911,108], [913,256], [913,124], [898,900,902,904,906,908,910,912], [915,14], [917,244], [917,30], [919,246], [919,46], [921,248], [921,62]]
def block31 : List (List Nat) := [[923,250], [923,78], [925,252], [927,254], [927,110], [929,256], [914,916,918,920,922,924,926,928], [243,17], [245,33], [247,49], [249,65], [251,81], [255,113], [259,261], [263,265], [267,269]]
def block32 : List (List Nat) := [[269,83], [271,99], [273,115], [931,4], [933,20], [935,262], [935,36], [937,52], [939,266], [939,68], [941,268], [941,84], [943,270], [943,100], [945,272], [945,116]]
def block33 : List (List Nat) := [[930,932,934,936,938,940,942,944], [259,7], [261,23], [263,39], [267,71], [271,103], [963,10], [965,26], [967,42], [969,264], [971,266], [973,268], [975,270], [977,272], [962,964,966,968,970,972,974,976], [979,258]]
def block34 : List (List Nat) := [[979,12], [981,28], [983,262], [983,44], [985,60], [987,266], [987,76], [986,267,77], [989,268], [991,270], [991,108], [993,272], [993,124], [978,980,982,984,986,988,990,992], [261,31], [263,47]]
def block35 : List (List Nat) := [[265,63], [267,79], [273,127], [995,258], [995,16], [997,260], [997,32], [999,262], [999,48], [1001,264], [1001,64], [1003,266], [1003,80], [1005,268], [1007,270], [1007,112]]
def block36 : List (List Nat) := [[1009,272], [994,996,998,1000,1002,1004,1006,1008], [1011,130], [1011,148], [1013,132], [1015,152], [1017,136], [1019,138], [1019,156], [1021,140], [1023,142], [1025,144], [1010,1012,1014,1016,1018,1020,1022,1024], [1027,130], [1027,164], [1029,132]]
def block37 : List (List Nat) := [[1031,168], [1033,136], [1035,138], [1035,172], [1037,140], [1039,142], [1039,176], [1041,144], [1026,1028,1030,1032,1034,1036,1038,1040], [1043,180], [1045,132], [1047,184], [1049,136], [1051,188], [1053,140], [1055,142]]
def block38 : List (List Nat) := [[1057,144], [1042,1044,1046,1048,1050,1052,1054,1056], [1059,196], [1061,132], [1063,200], [1065,136], [1067,138], [1069,140], [1071,142], [1073,144], [1058,1060,1062,1064,1066,1068,1070,1072], [1075,130], [1075,212], [1074,131,213], [1077,132], [1079,216]]
def block39 : List (List Nat) := [[1081,136], [1083,138], [1083,220], [1085,140], [1087,142], [1087,224], [1089,144], [1074,1076,1078,1080,1082,1084,1086,1088], [1091,228], [1093,132], [1095,232], [1097,136], [1099,236], [1101,140], [1103,142], [1105,144]]
def block40 : List (List Nat) := [[1090,1092,1094,1096,1098,1100,1102,1104], [1107,130], [1107,244], [1109,132], [1111,248], [1113,136], [1115,252], [1117,140], [1119,142], [1119,256], [1121,144], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,130], [1123,260], [1122,131,261], [1125,132]]
def block41 : List (List Nat) := [[1127,264], [1129,136], [1131,268], [1133,140], [1135,142], [1135,272], [1137,144], [1122,1124,1126,1128,1130,1132,1134,1136], [1155,146], [1155,180], [1157,148], [1157,178], [1159,150], [1159,184], [1161,152], [1161,182]]
def block42 : List (List Nat) := [[1163,154], [1163,188], [1165,156], [1165,186], [1167,158], [1167,192], [1169,160], [1169,190], [1154,1156,1158,1160,1162,1164,1166,1168], [1187,146], [1187,212], [1189,148], [1189,210], [1191,150], [1193,152], [1193,214]]
def block43 : List (List Nat) := [[1195,154], [1195,220], [1197,156], [1197,218], [1199,158], [1199,224], [1201,222], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,146], [1203,228], [1205,148], [1205,226], [1207,150], [1207,232], [1209,152], [1209,230]]
def block44 : List (List Nat) := [[1211,154], [1211,236], [1213,156], [1213,234], [1215,158], [1215,240], [1217,160], [1217,238], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,146], [1219,244], [1221,148], [1221,242], [1223,150], [1225,152], [1225,246]]
def block45 : List (List Nat) := [[1227,154], [1227,252], [1229,156], [1229,250], [1231,158], [1231,256], [1233,254], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,146], [1235,260], [1237,148], [1237,258], [1239,150], [1241,152], [1241,262], [1243,154]]
def block46 : List (List Nat) := [[1243,268], [1245,156], [1245,266], [1247,272], [1249,270], [1234,1236,1238,1240,1242,1244,1246,1248], [1267,162], [1269,194], [1271,200], [1273,168], [1275,170], [1277,172], [1279,174], [1281,206], [1266,1268,1270,1272,1274,1276,1278,1280], [1283,162]]
def block47 : List (List Nat) := [[1283,212], [1285,164], [1285,210], [1287,166], [1289,168], [1291,220], [1293,218], [1295,224], [1297,222], [1282,1284,1286,1288,1290,1292,1294,1296], [1331,260], [1333,164], [1335,166], [1337,168], [1339,268], [1341,266]]
def block48 : List (List Nat) := [[1343,272], [1345,270], [1330,1332,1334,1336,1338,1340,1342,1344], [1363,178], [1363,212], [1365,180], [1365,210], [1367,182], [1369,184], [1369,214], [1371,186], [1371,220], [1373,218], [1375,224], [1377,222], [1362,1364,1366,1368,1370,1372,1374,1376]]
def block49 : List (List Nat) := [[1395,178], [1397,242], [1399,182], [1401,184], [1403,252], [1405,250], [1407,190], [1409,254], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,178], [1411,260], [1413,180], [1413,258], [1415,182], [1417,184], [1419,268]]
def block50 : List (List Nat) := [[1421,188], [1421,266], [1423,272], [1425,270], [1410,1412,1414,1416,1418,1420,1422,1424], [1443,194], [1443,228], [1445,196], [1445,226], [1447,232], [1449,200], [1449,230], [1451,202], [1451,236], [1453,234], [1455,206]]
def block51 : List (List Nat) := [[1455,240], [1457,208], [1457,238], [1442,1444,1446,1448,1450,1452,1454,1456], [1459,194], [1461,242], [1463,198], [1465,246], [1467,252], [1469,204], [1469,250], [1471,256], [1473,208], [1473,254], [1458,1460,1462,1464,1466,1468,1470,1472], [1475,194]]
def block52 : List (List Nat) := [[1477,258], [1479,264], [1481,200], [1483,268], [1485,266], [1487,272], [1489,208], [1474,1476,1478,1480,1482,1484,1486,1488], [1491,210], [1493,226], [1495,232], [1497,230], [1499,218], [1499,236], [1501,220], [1503,222]]
def block53 : List (List Nat) := [[1505,224], [1505,238], [1490,1492,1494,1496,1498,1500,1502,1504], [1507,210], [1507,244], [1509,212], [1509,242], [1511,214], [1511,248], [1510,215,249], [1513,216], [1513,246], [1512,217,247], [1515,218], [1515,252], [1517,220]]
def block54 : List (List Nat) := [[1517,250], [1519,222], [1519,256], [1521,224], [1521,254], [1520,225,255], [1506,1508,1510,1512,1514,1516,1518,1520], [1523,210], [1523,260], [1525,212], [1525,258], [1527,214], [1527,264], [1526,215,265], [1529,216], [1529,262]]
def block55 : List (List Nat) := [[1528,217,263], [1531,218], [1531,268], [1533,220], [1533,266], [1535,222], [1535,272], [1537,224], [1537,270], [1522,1524,1526,1528,1530,1532,1534,1536], [1555,226], [1557,258], [1559,230], [1561,232], [1563,268], [1565,266]]
def block56 : List (List Nat) := [[1567,272], [1569,270], [1554,1556,1558,1560,1562,1564,1566,1568], [1571,242], [1571,260], [1573,244], [1573,258], [1575,246], [1575,264], [1577,248], [1577,262], [1579,268], [1581,252], [1583,254], [1583,272], [1585,256]]
def block57 : List (List Nat) := [[1585,270], [1570,1572,1574,1576,1578,1580,1582,1584], [3,35,67], [19,83,115], [35,67,99], [51,67,99], [51,83,99], [51,83,115], [5,37], [5,53], [21,37], [21,53], [21,69], [37,69], [37,85], [53,69]]
def block58 : List (List Nat) := [[53,85], [37,101], [37,117], [53,101], [53,117], [69,101], [69,117], [85,101], [85,117], [7,39], [7,55], [23,39], [23,55], [7,71], [7,87], [23,71]]
def block59 : List (List Nat) := [[7,103], [7,119], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119], [55,103], [71,103], [71,119], [87,103], [13,45,77], [13,45,93], [13,45,109], [3,34]]
def block60 : List (List Nat) := [[1587,34], [1586,19,50], [1589,1586,50], [1588,5,36], [1591,1588,36], [1590,21,52], [1593,1590,52], [1592,7,38], [1595,1592,38], [1594,23,54], [35,66], [1619,66], [1618,51,82], [1621,1618,51], [1621,1618,82], [1620,37,68]]
def block61 : List (List Nat) := [[1623,1620,68], [1622,53,84], [1625,1622,84], [1624,39,70], [67,98], [1651,98], [1650,83,114], [1653,1650,83], [1652,69,100], [1655,1652,100], [1654,85,116], [1657,1654,116], [1656,71,102]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61
def keys_0 : List Nat := [
44843109594576966,
36707001446768644,
37618914511135513,
50120149987547485,
36084918425495817,
50267781920226083,
52973330588844379,
45482769619964444,
50426194026601260,
36910305360111646,
39713243946107943,
38694549669192581,
38159600885557562,
55082458782332010,
42399926396418495,
47293260469805515,
54224574221642257,
37582394074424244,
40463979161680189,
48471009133206192,
45180352122086085,
40607775508028136,
51776845557407979,
52356162785128607,
42240310290027196,
40414639347356294,
36318179124971777,
37674381027336206,
40937184488091748,
53797128369354828,
54157120133556665,
56264480208640430,
49474883366855618,
45573770928802756,
48120206828820911,
53664649846909919,
38781686374222819,
51916864058022637,
41540154490006615,
38706195594785163,
41943260798792811,
49106528196357046,
56180247315251874,
53277545199461022,
45217693385282703,
41642998704228790,
41593731216337297,
38760406479133358,
44131167750695424,
51810871462863474,
48368908957925584,
52621253589961112,
43935635518097666,
43912700742367539,
44164299593708432,
54414213268193463,
47027719617151208,
43813351905937642,
36600539599227434,
38057235323076619,
47147456382677002,
37086364805781549,
36804118672867466,
36258132984969307,
36895152249471163,
57977036693834667,
58099135939042426,
58161160421569768,
42054595329736809,
48434356699884302,
44092599632508028,
44791632248136404,
48862670578170030,
54949539749483554,
48651659619245294]

def keys_1 : List Nat := [
40589358199147069,
52411695868451714,
52644578059981445,
43050987243659911,
55665138904284218,
49171037753612804,
53362607482366287,
47962110090509297,
47982751854310377,
49198113424713897,
41910473944206304,
56845800890700893,
43109697583338493,
57483280200893634,
36162452930835656,
36451276569600028,
40343480341868786,
42893111190344221,
46480678888796852,
41202038859735803,
48574371405152967,
40857374080549028,
39794944231967801,
48529121232132824,
47661932503007668,
42371038940150339,
36548216485962303,
36627215971020817,
45712834470945317,
53116552146369181,
42753747941638837,
49350317431083767,
56093968276118680,
46185574970135702,
44071505718294980,
55033618009351354,
54677426266446539,
48897878823989423,
54839793637274219,
49528185176871638,
39238806444510261,
39519870136038195,
52906810759412533,
47013443158007921,
50658057312137338,
50775544971447108,
50901411547462039,
52115334615430042,
40821210990021456,
51088218666600487,
38598814554618765,
45131381081832282,
51284850905193313,
37408486879800168,
39953481675563882,
49540069548854124,
51586460759102322,
41630760935289215,
55594891581944367,
53523994976781390,
45883824484225292,
37192691305855171,
55981936918821201,
36433977439109547,
39872529326065715,
42418541967898972,
57230432677227495,
46498965747331674,
52803636346637049,
58428960670979002,
43667345918724367,
47508396408721954,
38249426202110606,
53840820918706389,
54122433264704499]

def keys_2 : List Nat := [
46594223941979126,
46447378829585535,
56301681580149204,
49772592548262998,
53015500780620556,
56021830886148756,
57021990054445719,
56973287022136495,
46889820838259883,
56146248286610191,
44811568664489147,
45763095546528426,
48070447520293545,
45801227323671555,
48717670401557047,
58060281445717233,
54632856045025849,
54615195231816765,
57202140083333603,
57214884880026198,
39409290200682982,
36733320637577300,
52759782395599899,
46779711225381108,
42100903725082685,
37159554735728681,
52777984764797978,
37806982345896023,
56163892029990103,
37921800589911253,
42292328920838475,
37542790695129260,
51703976307073091,
40276530372025019,
48194421998633867,
44887111543048423,
41522399818178789,
47119734610629164,
52183822134715302,
45002410230524823,
39442216599005298,
51731597755836711,
36511585736752010,
52485533284270196,
39345818450076268,
54245622048723254,
54396138849061250,
20754831808795]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
36063981416814593,
36031392429715746,
36099166057355267,
41218534851942543,
40340969983311910,
36029645757368320,
36222311481145354,
43998177556613335,
38529490250366998,
36028850450235392,
36345457479792657,
37545685058322514,
36029674463207424,
36029776623013909,
36433417780791318,
40550194991264945,
38108669396648051,
44019534021054464,
44195541823672776,
36030936948727808,
36556563695540253,
40515070748293251,
39777745256841315,
36029648559212544,
36644524013422626,
54940732024620545,
40369471524700372,
36030641669752832,
62962803223291946,
36029132928284672,
36908406619428913,
56893567754610835,
57079312912037028,
40374513650992302,
39736238780973095,
36031139919540224,
37013960530270263,
36042377944630827,
55143209896087610,
36030656970610688,
37137105171920958,
63802810939024930,
37154703572825644,
57122386432505337,
39733369797345504,
36031140120893440,
37242658933016644,
37827177453978715,
36030931982774272,
55706434861699151,
36030897606262784,
37488949562787922,
62611311687087655,
40792302653800662,
36030985502109696,
37576910325151831,
54307868593121427,
54157562311868558,
62646607729947658,
39023411845923032,
62887570366998528,
63063578171659768,
36029539096408064,
37858384394360935,
39847203334182061,
36576397203865661,
36030882372605952,
54026556827457646,
36435247423815822,
36030210076018688,
38192636625967226,
57967335348155157,
57220114650497296,
57396126955193526,
65070103691003072]

def boundaryWords1_1 : List Nat := [
37842708278018131,
36031069488943104,
55988047344504963,
36029407957360640,
57052610395719813,
38421339316697088,
53875950084949051,
44104830186157050,
39978784564183110,
36030180665640960,
46026022961909915,
36033747229991482,
38808363173517468,
63069361358928011,
40507804338880782,
36029047020785664,
38913915649534115,
51827997426181001,
52010288221533060,
63702748777710478,
36259446061531394,
36029640707758080,
39072246248065196,
49013324968391395,
49194163393475300,
40692229560828654,
37280136478851135,
36030021349255168,
39248167687919798,
47166231333089909,
47082067929858102,
47258077574185590,
36153755581809280,
36030021483489280,
39441682154862783,
56331854751709255,
56516087946425476,
45970065763632270,
38781932015714332,
36029743652820992,
57853747239751884,
36039522485986522,
39652787840682189,
58003267044824203,
36282948311318798,
36030056128493568,
39846302441035992,
57229253808526515,
39707342937260258,
36029751101941760,
39951855650044126,
49277637256283231,
36029665550270688,
40110184571660515,
47237020984160891,
38110182101745750,
36030215042324480,
40303699135154413,
62753423564994033,
37947712154370270,
49933396159752192,
50109403962594072,
40514806989975552,
36033909103788631,
46589247927521538,
36034022242181722,
40637950773917955,
57458338774295715,
57642537877648580,
56525995865703630,
39305849604145338,
36031001205962752,
40849056542595344,
52110417296094095,
52291900704338836]

def boundaryWords1_2 : List Nat := [
45302267068089246,
40545445931384930,
36030727544424448,
41007386168985882,
41024978278393463,
62894513240500395,
40822540079202568,
41165715835262976,
36032723848004039,
41218492334602534,
38758128476698711,
37651514218512541,
41288863788388352,
36702721620837095,
36029727144269824,
41605520382093628,
56350503499524245,
39771441477976210,
36030073316980736,
41816626842442056,
57793165834818757,
40616261566071042,
36029871705206784,
42098102279932247,
45865801135691253,
36223437802307690,
36030846528581632,
42221246918883679,
57406352490136161,
40686664774844574,
36029057825712128,
42344392062585190,
53383149075211218,
42361988157731804,
49138076588509429,
37279175186317374,
36030124948936704,
63017063633891692,
62989739085530222,
42485129449007104,
37292068703306637,
65140507805745254,
36039338420600948,
57547236009462131,
42643464185952256,
36039441529177305,
42696235825027450,
54169605006121103,
36029407689435136,
42766604303866238,
61065776295343215,
38459088715120912,
36030176312451072,
43030487872338317,
56386392246583873,
39345157723652274,
36030347582687232,
54579984930476442,
36029063999838208,
43311962656250268,
54592186838656549,
37385278318444686,
36028909573984256,
43575845497174444,
44529516550513135,
44547557220679842,
44723565228933606,
37408917851996656,
36031035582812160,
43698990262036915,
39216736494547865,
36244741221777439,
36029029640161280,
43822135508343226,
53290614179394175]

def boundaryWords1_3 : List Nat := [
38325292162351132,
36029076079521792,
44050834956138951,
53396210245346021,
37407406132560138,
36029888751099904,
44156388072438221,
58779496483926643,
40719014934085850,
36030709425414144,
44402677627427291,
55788919345959323,
43315916750770668,
44092840507109934,
43952034450121492,
44455460414091264,
36041640984446429,
57266705925523937,
36030607159924736,
44561008184719844,
62245328933819861,
62429950085346772,
40167144040629726,
40155790190837997,
44648973042927616,
38218072758158473,
36030707135373312,
44719337357474285,
36040971032462731,
61101931332647408,
38251882770071822,
60916282988402688,
61092290792019336,
36031139115147264,
45211918365280761,
62826206080635443,
38783874750218500,
36029451243407360,
45510985482123802,
36031667441905986,
45563761906031132,
44565671585243633,
38643068592717852,
36029218761560064,
61514709516227115,
36041310065223082,
45862829640919598,
56598872868627587,
38215186833735870,
36030159124533248,
45985975180352052,
61700666951123689,
40298658318516418,
61761120436865024,
61937128240436664,
36030503963447296,
46091528471169595,
49298227329108217,
49475775876281076,
53520360571142910,
53699963118367716,
40379006186390510,
36881805709672497,
36028904205584384,
46232265387997763,
39358710933582575,
36035594123477079,
44601259685628493,
46460965395527680,
40308800649364961,
40331764039680007,
36029682450341888,
57466392710275669,
46548929300821156,
53890011225351643]

def boundaryWords1_4 : List Nat := [
36030606296137728,
58761871884747353,
56939345412494508,
36037580288263440,
46636885877328474,
36036693702214557,
46707254279821918,
36033670062015453,
39957094368135777,
40000098142257377,
40787202443051263,
36031087902926848,
46883176341604966,
57654902247662979,
40611332151574778,
36434267857995776,
40505177916048056,
36030744406337536,
48061853089995434,
46150196690113965,
39622802822660286,
36031017329762304,
48536842338618054,
40679250168615811,
55986981672268772,
48572029882029040,
53679892834902919,
40822404427022602,
36031002213507072,
48783132842265293,
53644811542381305,
39729644538167360,
36030896810672128,
48871092967156441,
53539301375443703,
38123928131993616,
36030844776175616,
49205344823900908,
38779706392570043,
38062091196007632,
36030073452087296,
49469227253869307,
53715515293721067,
36030672759418880,
49539597035600639,
49592373554191458,
60893187329483745,
39172329774776578,
49662746812755968,
36040267836425531,
49715518879951625,
59450688203466037,
59473016714690820,
59649026817639734,
40790243988735296,
36030604006420480,
49821071635655439,
40451195994847423,
36037793985593425,
57297750446246677,
53402678466028085,
39348339371671628,
57368122212343808,
36033964661539657,
50763902099827903,
40011808769048608,
36029487752026112,
57508857187568836,
50939875498887375,
50743033687179376,
50919039850660678,
37724910507787088,
36029631104960512,
36029458632699085,
36029733510606030]

def boundaryWords1_5 : List Nat := [
36029596071652559,
57719963462196432,
36042228262503959,
63430447852473555,
40721766942769410,
63450795334873088,
63626803137271320,
36030744868861952,
57860700220021976,
48934538088505679,
57913479510022144,
57931068967771098,
48741058401981147,
48912550910669524,
48793843551109854,
36035373553418266,
61495427646479585,
58054220026681344,
49532766903596481,
37899887601254622,
36028885953361920,
58142175817829608,
39821923156343033,
39834976547504173,
36029487416569856,
58265320516705519,
61882584585962927,
39594887905018060,
36030589839054848,
58353282253389044,
57695713026930209,
62605991270678686,
8593049070]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5

noncomputable def boundary1 := decodeF (unpack 11 boundaryWords1)
def segment0_0 : List Nat := [
38369150468926235,
37260251222303511,
36031248494805129,
41119796879976519,
36668936732950528,
36031254923620626,
50052186407217947,
50179779170201885,
50103688605204773,
38439527803079461,
37277843492254497,
36031420335460493,
41130542930102344,
50172915865964838,
41330969752971557,
41753244489845543,
50355786274187264,
50279644829581641,
38509905137265455,
37295435829314347,
41766617886580881,
41753241100906826,
50386884698458926,
36037502072097105,
53927123173517381,
50531794050756608,
50455601053959165,
38580282472794937,
53946356842386229,
50515871184978942,
54067878694601721,
37242662173670202,
36037673912752261,
54279052835702854,
50707801827325952,
50631557278336017,
54298372447670365,
54208676346066944,
50727217988135745,
38369150470499144,
37260254443621188,
36037845753407625,
54630982497888327,
43231208674574336,
36037855216186386,
50850432039299912,
50971817310575645,
50895336977204261,
38439527804652370,
37277846713572174,
36038017594062989,
54649253330716744,
50964567460762662,
54842158403458085,
54982955132619604,
51147821193242624,
51071293201581113,
38509905138805596,
37295438983523160,
55002399405426833,
54982951554905146,
51184992891554651,
36038189455701057,
55334884792870981,
51323828969811968,
51247249425957965,
38580282472958822,
55354419257029474,
51308206940488782,
55475640460848201,
37242662509306727,
36038361296355461,
55686814455056454,
51499836746381312,
51423205650334817]

def segment0_1 : List Nat := [
55706434861699150,
55616438112313344,
51519553743809390,
38369150470663029,
37260254779257713,
36038533137010825,
56038744117241927,
38323375315238912,
36038542746661986,
51642767794973557,
51728668193178733,
37215118525732899,
51703434797734507,
36031846946693154,
43683119680723243,
38657712154302464,
51773830552617475,
36084141968759039,
41288863881370496,
36645102828652547,
40025530792939520,
51844741804851235,
36646473446406262,
40022225092754308,
36033255817619491,
46568702086289635,
47330737317681152,
51932434802934535,
36646473448921093,
36042437856091017,
36438764041612170,
44838522288341059,
37756139563489419,
44844947912030211,
36116859103230003,
36682096055982115,
48431915736703012,
41312474556967048,
48185387029454869,
39201429608921097,
39886815813137471,
52029400842360969,
39776886755980283,
38465753034234037,
38704780914314230,
36205176751046714,
48256004898543831,
36029372575836172,
39230775059650565,
38478407746480757,
36082417006074035,
36930303268407439,
36644566529583111,
36662434710233363,
44865444385106148,
37525303678761061,
42819974503557422,
46815409903067755,
41380730580056567,
54307864497128035,
38500596262722449,
37285702250827815,
52179312417356692,
44069218962475127,
40096535367895223,
47237014327693947,
36456501070428235,
43945498176342481,
52215003605078200,
39499827071373506,
37673970926884976,
38986307365295110,
42837430910731163,
46855931124355271,
36116758230690099]

def segment0_2 : List Nat := [
39886812106171955,
42856996906668417,
38544508325218603,
37594941765384201,
48396878173204767,
36644566529583111,
40919736875313427,
41307889461174309,
38089041648042005,
36791214029027467,
36438763194436285,
36028861029165069,
41200910197618979,
38528734466224132,
37841763209431111,
38515265566390580,
44174625336234443,
36474580315834392,
36979566245798344,
40198146634263032,
36032603192356931,
45230776928835821,
40487591829006336,
52372514373894747,
37209509300034177,
40198151902225314,
37770743917647939,
64511199061327895,
36087612679059465,
37283232676683919,
36363935951706114,
41218526426671407,
39300995163426817,
39776889028718803,
40080955282659366,
38089041648042053,
36799178010384527,
37472965549509309,
37332517641367564,
39846391832867030,
36927235703287865,
52438621835231331,
64018819345512531,
63947639222550551,
36165583246535288,
65056225750188082,
36034778518098610,
38421927994497100,
38089041715900501,
36799178010384527,
48431918194733757,
38040267693134011,
39794160965820637,
36206651704989934,
55011268536600793,
36029243792269369,
37080643421706245,
36720296237169337,
47077302370155429,
54940726342170727,
36077677664876548,
41130540832692523,
36855681305920423,
48190410119829046,
52526857358351272,
36908473111334949,
36381629589131503,
36029244110874871,
38575979235481605,
36116859103230003,
36562498435586289,
51214201439883519,
37625142893279241,
55716068710161087,
37074098595166388]

def segment0_3 : List Nat := [
37244633629680313,
36803859183741064,
48326967002901173,
36799178010712569,
48431918857597629,
36240608412240263,
39917652969763510,
44932281714337981,
62716955245113590,
36217733031057915,
55011265021532377,
39380856110794848,
55486429303786983,
36576251062165542,
62541055630782675,
36152784389613759,
44965963124180536,
36029244110876935,
36152381015169029,
64018188509625909,
36292740353476655,
36116853659009475,
37595729950709795,
40990103891421471,
37314032927121488,
44104461534610113,
39412449748756595,
39951934714636983,
38072093410457690,
48291059398109207,
36050299270019076,
39881898373157162,
39424973944764925,
44069219247343735,
36243897672693835,
39900334008617660,
38042384700977170,
56410513128821892,
45179793945416844,
38107793609195880,
45230774529800551,
41521983507150996,
42522454094295565,
38688361532131721,
39374697464973838,
42979369412790424,
52584715429635217,
50633596281655445,
56442794102089842,
46066343319188022,
42296051122295946,
42275045267685896,
38653151377307766,
45230775217725955,
38689762836506936,
39426237206909454,
40412387300477325,
38811052598870385,
38707749827340539,
37506911630612641,
38727525195016590,
39900333678514333,
36895737489058302,
42560952772190355,
52570306034014525,
39163635901453444,
45018921161834814,
38723141937537039,
47224516192606720,
42578565455972729,
47288004926448254,
50633596281656244,
50109607126100082,
56405415228400414,
46066345080033654]

def segment0_4 : List Nat := [
42296051122295946,
49900223157977608,
42345406910412800,
38636864995547253,
45267376945797639,
42964637260482953,
46182899380637886,
38143030075287702,
37948502034729326,
43031208800680250,
38792089098522861,
45002702301681861,
38658118272014429,
40066118397696181,
37104660788150424,
40466917254285827,
40078455328789270,
43138043326030019,
55226317583425765,
37477378298247686,
44163243687084854,
56405415227712284,
50000861506285974,
42688626769908876,
45111487857742650,
45181890978324916,
54298544546988472,
42415765575480318,
39515099782396022,
43683117776910779,
40519950897699069,
49668259210070611,
43154354103392899,
39074448636948669,
45160490839595129,
46675568956285341,
38178179672566081,
42522454463114005,
52623463680969349,
43876640106988305,
41541871290478849,
39660896973502622,
47429917193237425,
40270730501132399,
47449691432749576,
50688673059806015,
38757117050590132,
54380951820564661,
45220904922028354,
37138788599572664,
36472117147879516,
38950295598275014,
43243046350942468,
54096938484062373,
57677889803247709,
62676514443289774,
63729555783894188,
57011659988157928,
57607490801906902,
63870362025297066,
57152466229560816,
62578193877968896,
41774054724577605,
57476481332381844,
39610491607619995,
40570408122598612,
43279019760134150,
62826204088823267,
37801038219123018,
40716488585098748,
38194948797360459,
52900242634565165,
36944441442931386,
36927242114181120,
36486512722946055]

def segment0_5 : List Nat := [
36152790816489015,
36276315997411328,
37279062158752047,
40675659580266498,
50510026779549830,
36457890877520180,
50087823138851281,
37806355910654027,
40657820214924061,
47494444411340881,
63737195449654489,
36848564242958375,
62611309501432023,
43331127592962462,
38686559520183433,
41950279757117966,
43193348496622759,
36299440516741648,
40866948849883587,
36664512464091225,
38089754541195546,
41976975951530057,
56525988058434331,
37771893357533452,
57901494150273483,
39645461885639609,
38458057882111115,
43424620791101597,
48220559993182619,
39658723179083968,
46533113447223315,
39691726181378317,
46603499388049765,
39744537317362004,
63913134590591337,
36567292320942239,
62788597396449535,
37543640614471840,
57157207808515583,
43462175994804314,
54026552593275935,
37070627290527860,
48343431249162937,
52842352446105703,
38792084840340987,
45396593964574976,
54237754180021453,
36435350121583247,
57122378987145473,
52857639052671246,
53822718228070612,
37673581095689150,
38986303547059206,
37648714009000256,
45581570698140105,
36029244110967858,
41447517844510725,
44209373048103031,
37355075731142769,
50050637245041103,
36717014203394066,
62611303998518761,
41941069266766238,
63982840987288743,
36869296458115319,
49874723638810169,
36644566527252495,
41078519517681939,
37438594415638565,
51249397103179844,
40398489574136145,
44104462877624491,
38062165139446099,
51074706690254869,
40288296602605809]

def segment0_6 : List Nat := [
39951935436762609,
43445423950493939,
54307864562738255,
38175241772104338,
51107398303116053,
45442489734517695,
55083179233327325,
37034397143099486,
37000697484530742,
45092698817947752,
44015866284475161,
43102282322587900,
40131238820452582,
45115222226201000,
44604447922375751,
45512106023981594,
39744399891267596,
37185252684536069,
62663888407301285,
45530734945362015,
37509894328791899,
43031974197389465,
44710021867327725,
36917848817293433,
55208733697043630,
38001046270046635,
37948502328748196,
43137441321970005,
44776762714710045,
43597605410642349,
36944441442161305,
54927475821520896,
38878980941979686,
60050412551601029,
36540088244840513,
36927239296034831,
36486512722946055,
36152790816489015,
36276315997411328,
37279062158752047,
40675659580266498,
50510026779549830,
36457890877520180,
50087823138851281,
37806355910654027,
40657820214924061,
45601068157422219,
39811515943519127,
41932428875058117,
56456895574350007,
45283584613923082,
56421719053337815,
37826423436392975,
36116854330129171,
36682173587691555,
37225754047619351,
41963419926243639,
39322121147158763,
40753511275355078,
44104461534609979,
43393010813426003,
42700784483593387,
43611708467728563,
43262796725296027,
39412449748756595,
36364820978690743,
40766224125667858,
42310995976450565,
42015303702956563,
42381390507315721,
36567292318349344,
52057627447042303,
36427656224765961,
55436597537199281,
37972862809733542]

def segment0_7 : List Nat := [
48291057594770431,
37846805186534030,
39900337839322285,
45001793901600811,
39357199763687517,
36611546868549653,
53956930629941521,
37163726652500501,
52094179497786543,
36919118495811926,
38599100141454498,
37560597310968776,
53816052647516173,
43214132717464097,
57739302607803411,
43647520208892313,
37104661329629444,
38896865332230249,
52234940834485129,
39819055269171364,
53236799296835834,
36029244110966868,
38444925073856517,
62999036492298458,
36706527959017566,
62822143926270164,
40691053844437089,
62927797261338887,
36728421766117427,
62892409608041961,
36152381015013459,
40866948849884725,
40376532656748547,
40990103891421221,
47746199251460176,
64018191982803889,
40346899303147635,
51074707035671381,
36599058019457572,
63069359416975631,
37526323393821642,
51214201439884847,
40316884138522633,
51107400334257647,
40364560713705862,
40431486030132058,
45266869334594204,
63843106071705869,
37097892211579046,
40287753111545316,
36523482787877208,
63668962571643141,
43350704967807038,
43245082497573898,
53112393022047246,
39010226141536314,
40594030413531659,
36558800286837140,
38042726083928176,
45954333339116092,
42436168869024146,
43246491263906358,
45179793608548906,
38087087140585912,
42275046772945259,
39551006044707014,
45160415080257971,
47378927748913301,
42468570122963393,
41539670190715081,
39374697532766366,
53146931396151448,
39426236876079211,
42103041734543880,
45903770387108399]

def segment0_8 : List Nat := [
47837908175030669,
39179130517748260,
40607603708983732,
43208636100825493,
39477400253612350,
36029244110967766,
41447517844510725,
37841766204203127,
37806355911342414,
57019832104743709,
53203642207287631,
56983977449546279,
36152381012752911,
64018188509625909,
37823260539340847,
40866948849883923,
36682173587421187,
37225754047619351,
43371569015642449,
38758500239171771,
38791956392139170,
37353985133060175,
40761259138833361,
42310995976450565,
39744537317362004,
57157202372217193,
47613243402778715,
49910079876735311,
41521382932834454,
38318113582807565,
36539066355195942,
36540354278782991,
37175752207178401,
48313857554652325,
45458871938371721,
38792084842254667,
45160766772701440,
57090307300665757,
47890719114811513,
39987219747742269,
39803712707065920,
36258243386902674,
38459295504767157,
38704777761182710,
43488357690466841,
49947672660941031,
62958397474908412,
63767110994581036,
62606112531232248,
63028273750214192,
41759221053654510,
62804969488770549,
36136585716539804,
63667032914190579,
63791637682268327,
62993037830116846,
62641709287294444,
63872836127634934,
39766767189358064,
36956536131983391,
62840153869247987,
36136567781691583,
63704854404587765,
37771875399571786,
36558478193459252,
62753416111259903,
37537199141419094,
63913139900841519,
36927845536182535,
62611304200292599,
37484353012348968,
63772376608931367,
39355619035222998,
62716951831025917,
38205650054932645]

def segment0_9 : List Nat := [
63807930356807213,
42544934810466580,
36718159924416890,
36032081864426302,
38019213712963724,
37279063269742695,
40675659580266498,
50510026779549830,
41626335621462172,
37138788619419832,
47224516191242559,
42578565455972729,
47288004926448254,
44935345510591467,
57327800936943994,
44970545847558972,
61643356503303356,
42788597922395328,
50670431330629038,
47292745828528944,
47044791730827728,
36028857735708694,
41359393031424291,
36048957603985550,
36789994635411750,
40110932283177635,
47201821365670525,
41926053468199053,
46005856299186359,
43357515920226460,
43998171604825223,
47200085590972465,
57194057101338995,
43058010029926595,
50441195499813042,
43721410510703575,
50163775860719628,
38257827753863385,
40078771428897976,
37649281280227648,
50266693569984969,
39269659189262888,
38950297276854902,
41711300581405351,
36895565212817577,
47995825582057912,
44850971194351017,
53457450213282781,
53712732969846800,
57322442470302265,
50640756962353980,
36153144914604864,
36363933791623168,
41288878124200239,
41870554944843777,
38686560594061359,
43067253320956251,
38723141937537084,
43093650692491777,
40013148731994930,
37532864367501994,
50640762903279894,
58559286532375342,
50391170066711166,
47292745828529406,
40852342243193296,
36153144912163442,
36363933791623168,
41288878124200239,
45723243688570881,
37560909728913451,
40096552031873256,
43963003699489403,
40718293161851215,
57265546915537463]

def segment0_10 : List Nat := [
36262899272137120,
39074444886723013,
45794497757833621,
56532225165086821,
53537398581488172,
56497067368191229,
53592922403728357,
41080749798931643,
37437358064848932,
37419928652152900,
43366208518805843,
50304650821929147,
53641833055115683,
46076242702586363,
45828928755821227,
56331851217724549,
37560865733775677,
45936951694303245,
38742885559544492,
40060878074550836,
53754464919170030,
38706576756045219,
43118921783914935,
47166224660095209,
36481033622342309,
50143556845027782,
53763424207057035,
39568151428077578,
53825436333186033,
58326795829986551,
53878169956852266,
54242079099828420,
50640762903279701,
58559286532375342,
50391170066711166,
47292745828529406,
40852342243193296,
36680876133757554,
36720853845062648,
38122267377635410,
42415767081431395,
39515821672601800,
45160415046707643,
40502324355946643,
63947641750809175,
37372463051971203,
37771878404984403,
45370686899256313,
36364821357404937,
53944379632003602,
61669366231994608,
53997561486641501,
46675568200420143,
40555117892794718,
38306968804981344,
54061831392594943,
61634241855148417,
41523049889532931,
45197248736832013,
43826671556503821,
56598865079947456,
41679677782358701,
43717941405241789,
48098549951234249,
38201478441083007,
54167845551574022,
44176369304749311,
39743902643349654,
42503753773252969,
37192226488684793,
40550192839241263,
36411282209998915,
62788923620921569,
45881497827475901,
47307390227892801]

def segment0_11 : List Nat := [
47746199818504216,
48431918874377137,
45908451645520024,
63982842381618319,
40276513383262219,
40866951727246163,
45687105215703227,
48291061093082025,
40692848248928302,
48256002273079559,
44943560158427219,
63737200759618391,
37466898364709552,
37533030228710953,
47770182681487403,
37230990940201901,
36803723145554610,
52447008870869685,
48210005774956854,
51125008696632239,
45530450665230886,
39921266866839802,
37684775402072395,
62681781350247917,
38223379977824379,
44016382543177259,
36957233456509222,
40866948849883136,
40536287941277812,
37810375378616493,
36488590604004365,
64053554319124023,
37436232443678756,
43963002994556996,
36472544865638648,
37282214731506120,
36365616952851125,
37471953342171439,
46498338148819570,
39552415020792062,
43823838085396915,
38090167068334199,
63947646011859307,
38681274361157871,
42488943643806061,
39688135789725907,
38847370850713957,
39727150508783897,
43893966336821689,
42225095641245854,
44176367894071472,
42927467995937462,
48361289161226695,
39710985431509294,
46710262963419737,
42208878079944911,
47274001521103056,
43880419121396159,
47026501824170101,
41382757410023435,
47095845505704547,
48172706664138811,
37810435508350997,
43916049377339695,
64018191269364327,
36860939631720758,
39591337879692857,
45935070942345314,
37278255765520589,
40095160395361295,
41341648445489787,
48221058200875191,
36029246321365688,
38100715036645452,
42275046772945259]

def segment0_12 : List Nat := [
39551006044707014,
46568700832639411,
42186913248090367,
42488945103426143,
41679024695757106,
64547339453118909,
39726257939781871,
63982843294288313,
39688014712051918,
46533112037175653,
39567988014389552,
38847371857627584,
43876700173730144,
39110462323345525,
36456379456059610,
46992570567930321,
42927467995937462,
46956139070732743,
41470101295344656,
64018190934343717,
41359410262647091,
63908003308452059,
62958402962195950,
36041825788581420,
40692848248928302,
62892415043934471,
37150634233776167,
48292928128454137,
37810375226531925,
41004005606009873,
45915612505057729,
37542038830356581,
36029246322143696,
39533448216549381,
46639060282130871,
40115296263125246,
37771877069918845,
38263711943858184,
48326963714985589,
41342370273515906,
62716951629369965,
37702228742498469,
40763463928372715,
36394204769802406,
62788918117967986,
40939224638162978,
40831753925041647,
39895083909118005,
44036611570763815,
36152381415176196,
48185384143707701,
39670545667791152,
46603497961222741,
38603313973676242,
43893967016358589,
36262899269810292,
46885807251904965,
36492164667226560,
36399227449998903,
36808120105711714,
43963002994557621,
38282504177053708,
47275565291444327,
44983821019992065,
44069216814762039,
36474108796717239,
39020321709605322,
45934685008057364,
46678084397947085,
42226470265684169,
38096060140943536,
43897874152847578,
37489268708973167,
39015508707639348,
65109778396889187]

def segment0_13 : List Nat := [
44920921307359681,
38034480958831451,
36235960500984048,
51001821423017989,
37192226489866285,
52662412930821679,
40950632253229079,
39987222897094127,
43958347207018530,
63807925063817921,
39361807708575910,
62681781551487229,
38933406571752126,
48362179929503229,
37074098594859557,
37809920045310649,
45659051028490284,
51216792169329573,
40362436252760756,
39794164406235990,
36206972328456698,
40690864804124889,
39384448746080352,
62894511264980455,
63780703593118051,
55984781576320504,
39037063972213488,
39817156841605368,
48415564410406928,
49139833662343911,
36979892954534018,
36575056792447236,
39078611840866476,
62746712577915166,
55639501991543902,
40409483274474988,
37058687550278682,
54923299095999543,
36136171361247311,
62577047322556659,
62918745700374625,
49165544954344950,
63904567136449262,
63795732606354926,
62993037829297658,
63780702433797612,
62605986829498644,
62672701736809966,
36204723420750938,
55011265022916825,
37410213361530957,
40321969907905618,
37737326444976159,
54747404695895523,
39700553582649361,
62113050176382412,
48444083005294010,
40312744247676353,
46016241083456054,
61753458308480437,
42838676212171808,
43348939456332863,
61862602032866492,
49160492804461450,
57428716243382682,
63863194721776830,
63903345687819774,
52080846843016686,
49264722552260096,
53419589676029482,
52293552263091756,
49478527827829644,
40815994536461036,
61806249692431239,
54625585710839890]

def segment0_14 : List Nat := [
62918751850414839,
37860635195130420,
36864727615307837,
38306651603486883,
43194887438410855,
36979892954534018,
40585413785610500,
39779395740694633,
62021573834840979,
40593051995646212,
38708894830727576,
46075236785308357,
49425586762471489,
46098017303956520,
36540354285097716,
38922344149559458,
36242853718602626,
38985547359806507,
57194053226021091,
38255799535249625,
53664744368259783,
53701062663828462,
55856302993268736,
54844482354352701,
55134152671998210,
51975791455888873,
52046194575627450,
53771464685778112,
55914430707463136,
49195556515275756,
40356810699505664,
36504310464821258,
49105838770614521,
37391857929177251,
55486428990274647,
36541066689909188,
36612423964176399,
44005782627752108,
40655680496352229,
42370429805000878,
39762251984759529,
43970613135599777,
53237033950585813,
54852541581714120,
38615596661555351,
43762136199403688,
57229250264483001,
39824197300213886,
55921116293854718,
45952654005765628,
62840148657798649,
38317998853011585,
55187152572572770,
36116758167459927,
42345406943964723,
38636933706618999,
39917651547695623,
39366889246255198,
63843106071705853,
38223379975137555,
65073565313355307,
40956541934997524,
40550192847590897,
36622954488887575,
63877800901323025,
40253455717185755,
36684670959630387,
37766515217512474,
48362174787092487,
38268992079902912,
48326963714985589,
43951216572508171,
48220559993182913,
38282504177053708,
41271278321047655]

def segment0_15 : List Nat := [
54889914705260546,
53396205863325133,
39823740133431427,
49460861479256971,
42864969133644137,
52270087331440778,
48382043848399305,
51107399990293341,
48368230483024377,
51195378091404129,
54958964374761861,
37955608466533359,
36652353492810807,
40937335940088083,
55046810586640420,
38835254014437615,
39900298095229282,
49245506199752815,
43915363268491466,
37530122614215271,
48313392604342574,
42310996312221715,
55084236357519700,
53781791399931343,
39946901115570890,
52094177626469471,
39958463171917969,
55931724640674545,
48703669434018510,
52306263892024763,
48739659242302161,
45302261619268349,
44091319501158844,
42459265798119581,
46260279034309127,
45318769874289165,
43876563120619965,
47026499400652917,
43897848408640070,
61948143843332302,
37501923824192574,
39846388330524886,
48766100456323099,
52200693443973881,
37040153191893562,
39758667423710258,
39777745252677661,
62822146209395603,
36312540932714859,
53607342511845639,
48826185804466611,
36612423964176628,
44004562934016567,
53520355160089573,
45757416402420441,
61771053693520071,
47047787110308406,
39015508707639348,
48291064422875235,
39355619035222712,
38034479155550461,
37688484667041919,
62681781350247917,
38223379977824379,
40550187344637483,
43945719832807457,
63068285407118017,
36974798209775895,
63982847412803071,
36822807769786379,
41218526425832115,
38546910910491073,
40937334909307579,
36675782412974272,
36399227449997598]

def segment0_16 : List Nat := [
36802913745707356,
41148123894121141,
38282504177053708,
41271278321047655,
36452032495890434,
44176367526480337,
36029244045925442,
44144175153780741,
64039921052311558,
36170385622937647,
36684664773060211,
36165583246563568,
36116758170553412,
64000783347246643,
40247254552058947,
36662345719625779,
36944347903699174,
36138312722208768,
55253141486123148,
36944346607831264,
37576910100302445,
36030386896343092,
40129301370216536,
48915674810204160,
55292687783297029,
36944346607561825,
37576909681474632,
36029530240075828,
37807545150185560,
41139971528245248,
55380648713519221,
38722325629946595,
39969450951357124,
36038771984509081,
57017413459560672,
44482513070391296,
43735489705936057,
38722325631617394,
39969451898813519,
36032590047772825,
44070938937215265,
46417687962257408,
55504799881232873,
39004358953679227,
41112944193794283,
36040285005979817,
45200695741466913,
56498044992323584,
47799559358775849,
39284863266835040,
39125026155829566,
36038754801045689,
60122674856577200,
56920274637258752,
55610489962497401,
39284863268571630,
39142617276114010,
36035888662370537,
50834241164363953,
57061055276615680,
45108367215035463,
40129296788208097,
39142620020542558,
36041640981381353,
63500804107487409,
55847220209354752,
36644569550422291,
36123045782723029,
55749640482373677,
36031232689135637,
48329772668955207,
44351129669220352,
36785994237739709,
37530429258118243,
41087414206308440]

def segment0_17 : List Nat := [
44317706367207424,
41483243219845823,
38089573868636628,
55784828743118921,
48964972517146198,
55822476344557846,
48976956341039387,
37379721930997811,
36029501467213395,
39332443235459806,
40925738341511905,
48959053913351272,
36033964657420566,
36368065952324320,
63947639436541952,
36327865108879566,
36030971019235410,
40762023570739217,
46322588430927872,
45723245671874603,
38392480730806734,
42432353373671756,
36030233482315812,
39252154904551788,
42459651703005184,
55925870199570663,
36368065076505737,
46302635838873758,
36033930302351379,
48934530366609992,
41263401007273984,
48749846353412845,
39917589259349215,
37911165468424914,
36039062549131485,
58746764995782763,
56850095022495744,
55997827003712859,
39917589260855774,
37911167289238640,
36041965560852701,
52023238741911659,
46625487422066688,
45636304599253917,
40481149098842180,
39160211282037243,
36040853673969917,
61847258958129330,
42596868227960832,
37702228693222891,
40481149099796536,
37928757195217019,
36037295008356621,
53715509719885932,
37952513999331328,
48644705558201451,
40762022780393846,
37928758729520244,
36040988206278925,
62962799420663916,
57721389469360128,
56138976813123099,
40762022781081655,
46320228168388732,
36035047113080875,
53050495949953609,
49021674566338560,
48449286031016343,
36859598314354986,
44156390425810043,
36036693698701359,
56982246464256462,
42558384894005248,
47500201857909959,
38690250815879544]

def segment0_18 : List Nat := [
44173981066533390,
36032982787840167,
58676379138734543,
49672620329564160,
56278839617127735,
39252152795904607,
44191577079613706,
36040819321641143,
60925997121649104,
46365315190128640,
43102841614631703,
40095727323069627,
42449951005283458,
36041658154096871,
63465602710714733,
56973437935773696,
51904719108182087,
38089573869646736,
38351670022973665,
56982246661565609,
38335254789646702,
57087528909531387,
42516947956160727,
65057001843512950,
36558478193659912,
52057628594974975,
41771581300875314,
49383980763779220,
56903614423531676,
38378806108487795,
57617583977018539,
36443924346587506,
39987224431325441,
45398123935529024,
57458335166862541,
36892069637431622,
43315488625691368,
49032921704563214,
45230775210549657,
38654511204546708,
36575057820103171,
36540088301955332,
39134970598002703,
49083292863148056,
45338870527701185,
49104293009875203,
44412634100017246,
44128041908003939,
50000826056405406,
49860397495787978,
41169624984715714,
43823838095753673,
39551006044695689,
43230350781387187,
49053828977834571,
45160415080258053,
46395019041458917,
45732075085656551,
36979892953369739,
36292928964579588,
41698182442317929,
44215556140179859,
42240334508224537,
44782114050867377,
41008866071011529,
37706454578522283,
49104580735097489,
38848015297419677,
44104633794425414,
45338872137539777,
38692072937589406,
39341119747084812,
43559862101306091,
44547111066565103,
56595476154229407]

def segment0_19 : List Nat := [
38054152140341274,
36041842918110696,
37005670719084612,
62719345335322155,
36780684151351337,
55152749733522939,
41087367482181655,
40376530098012375,
37192226491676754,
63912993863347759,
37466898365941794,
57773352030873129,
57956412744942530,
41130536401142736,
37471502727579765,
42616637519445138,
57828750549302491,
49251604312373997,
39881901892924683,
37104214614726787,
51986762021374055,
42495825722367124,
65093517664028280,
36187968543887487,
40796555384516831,
56672257827178963,
52997754188112847,
43259413752352971,
36258243454812306,
49265844716842136,
39768454588605698,
39768477258539170,
62746798471463027,
62962801253136384,
37959513842739256,
48189029212922987,
44338349532895702,
55644671515216565,
42603714906806407,
58815755541589483,
36617183581177879,
57967330857552145,
41069775297837201,
39813586117755127,
40186531571677258,
51951125804564696,
49313173882811122,
55856303553571785,
42116811279503490,
40603233287643147,
49356708984133660,
44104824929372231,
38175244464773122,
63068280927054613,
37203067073038403,
41218526425833007,
37097291754313989,
40324830347857378,
36134463586973882,
43963002994557171,
41803184969652326,
38527008963038405,
42679493760069651,
39952954484514923,
39020217204472101,
45865794756192703,
38853863390640330,
50050638813369553,
40005963742503671,
44704289084332125,
57150003727213020,
36039092922033346,
38396415481038980,
57582408346340519,
45398123935578483]

def segment0_20 : List Nat := [
57493519530562765,
36892088633430230,
62781896949734137,
37234369135379950,
63842530621475931,
44363464758515754,
48400152575001277,
44267877701114326,
62719343447993025,
41169624987818357,
62368401251359177,
56765236143647198,
57301876577983287,
36435350123821537,
55152749934872833,
46454497603844160,
52094180175975905,
37218048828176606,
55997830654299697,
37203067072346237,
39813583366321711,
37338376638118107,
48273062822421175,
38896847766864108,
40690864860140425,
38325462604073715,
40603229792824418,
36521507198884186,
36575056827494659,
41823663533464308,
49910081680075989,
36064594453179052,
50017825255090475,
37174101718508700,
62541060866249893,
36136429703602236,
57478774258829557,
37827074119505920,
38527008963037971,
42679493760069651,
38831066077126763,
41203091378731136,
45302260351455319,
47449691433040217,
57157206533673791,
36356048431282659,
38778300985977293,
44385885202209063,
44704292439544219,
36472744015989480,
36243975560849870,
37560735525859606,
39145647148187795,
39856635989989488,
54317229294953653,
47001598683009117,
40185681838065802,
44579418605254813,
50622876022020331,
38252560970541543,
40218736192672960,
60588099564304642,
51904719109133186,
38350970612811136,
56982246661565609,
56887302070918303,
56457530356745559,
56940353519606946,
60756032896638327,
37852588938811440,
56525988058358957,
37164687879887209,
52083098482162863,
44660687638962226,
39205621740482684]

def segment0_21 : List Nat := [
38756848782084783,
56350499813480627,
39453669072316815,
39409904253226126,
39768658020791466,
36041842918110696,
37027110806706231,
37471508733447725,
44271243555428420,
48329775232494273,
44355855823796695,
62684169285378749,
57060180635707758,
49984454752623687,
36183707983518457,
55153050037262434,
37332466828245180,
39830739348382391,
36599521546987624,
63913139900840207,
36569748511062025,
36716780110129407,
40815994537064452,
52057629469795207,
43445423950203541,
41359353940505679,
41740378401216773,
39723995628692965,
43505536998023580,
36439963847372813,
42069677539137536,
49910085641925507,
38333974695202817,
38123925447764219,
39624467732519127,
38230750384192289,
38886462789028330,
40060878582308892,
38465892482259125,
38774874865415162,
44579348682334722,
50017491665234155,
44160373641887996,
58621048440317196,
54016932544283812,
57052606807416832,
49233994942068870,
53890008051318025,
41169624986827131,
58815759626928585,
39804540285161522,
38650454328311954,
38007807039318250,
54219920522892291,
44087496203886789,
44138950122068055,
62639117410654307,
42696241908250086,
44601253146293255,
44494548148046116,
62333234805933239,
38399011084757470,
57017413853785255,
42586105544730990,
48189029212923373,
44338349532895702,
63807334170675893,
36763657571391530,
55082298823026173,
36381631774363665,
38544505804179058,
36593937531992073,
54026549506109711,
39345466011318363,
58849878855431263]

def segment0_22 : List Nat := [
40844649722477027,
63069359408589711,
41079877330372692,
51916877643307223,
36242437300402250,
37102814627324600,
36575980891687075,
36540353490417875,
44519271273146433,
43998175287250387,
37092068393167390,
36157037167902180,
36050263329019904,
38758687115841834,
37104076991158320,
57336044374591591,
57185713382582375,
44174627207298523,
42029659122993176,
52094674031143037,
37559421724528804,
56912561052139667,
44553766848272600,
62491615972922837,
38704858748219819,
40270730516486305,
57214042831719001,
38777959129281727,
40005380310782439,
44138949729691741,
36472822529222952,
39020321072574922,
40146855799361965,
54096938500606117,
2141]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 11 keys) 11 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
55984679542733568,
36037372879012848,
36328732709071138,
49102354192615506,
36882937624357628,
37841317287786715,
42493747993729789,
65093517664028280,
36187968543887487,
49244747532927199,
48543232935557886,
49558682996523272,
62658872007170055,
62962799307005952,
37027523177998377,
40409484304137773,
39936470032758861,
40321973657695327,
36622834390767622,
63033264503394577,
37731193926551619,
62892409607966936,
36945817084795066,
62910522886274547,
42276273895059518,
38343013830787336,
62887570427835902,
62962799374198784,
49531676529780777,
62826198597896453,
37150230579787792,
62647596510059702,
52306744927461376,
42636545644870235,
63068284224521433,
40633458591500511,
40356812902251683,
36934582263712318,
40409484509585447,
37725561185024077,
62892409607966936,
42047669837236247,
53781791332823969,
36971895054366941,
38319668494235135,
36134479106383951,
36612423042978035,
41806894726584492,
49910081680075973,
36064594499676613,
50017825255090475,
36295179480611585,
41341649095438787,
36082449830408206,
37983419905069155,
44686344215525504,
43893964835205391,
39587221821487381,
57157205326172575,
36356186087786656,
38779701145315789,
44385885202209063,
55772420149690779,
36525520573702198,
36243975010732291,
37567195997710665,
57758681114644627,
46682756306071983,
39760269669208331,
37225770115925481,
63842530814442587,
41266844818987050,
62859675582419693,
36928111796234695,
40409484509585447]

def segment1_1 : List Nat := [
37727190622750891,
62892409607966936,
57258176262146271,
37752906891436147,
36558478193752067,
41359350786228479,
44676311547050172,
63877964110148335,
43989965909100628,
36292929941305474,
39056740400173660,
63667032918438627,
37133025221810204,
40655680495623718,
42375118269315246,
49154060250718953,
39302819438039092,
41148123455782919,
39768871724996610,
37471502306608617,
37027523177142340,
62997976833938989,
46696045334718761,
60961174024317917,
38359686871529967,
56982246661565609,
36719782498777695,
41218526425487606,
37396942388971547,
37102814627038295,
36734331340638565,
56912966935526903,
46744367531010373,
38230749924600031,
36422278212745826,
65056082229376177,
37532665868585520,
38544505804178991,
37966540293306400,
55999214228202495,
38838197339224675,
55486431447131649,
36541066689909188,
40303754474610703,
37895802350672044,
53257621326587427,
37133025224174339,
40655680495623718,
37145550549809326,
62804966297519609,
43505536997953588,
45936952783929357,
36065168430026753,
39321800316086342,
44070720288249904,
57087530872890091,
39084454070639048,
38249685769204464,
41590275432309187,
53816057857308821,
38468632592066886,
39166842589254650,
38756944856801477,
37948501761921205,
41557666791795896,
53551226780176959,
49018294180738366,
39988045117653990,
59556190123755621,
39118900392745734,
49053612193736971,
42305841724517128,
38935036527607838,
49712117330749545,
65057000498156853]

def segment1_2 : List Nat := [
49751543983506187,
38051963643953422,
40588445972647424,
40572865274159873,
63064007676884514,
36767675236566514,
63807337659452923,
38979793184712760,
63719436837922341,
36312541227921471,
57713095640146704,
56938609942918320,
57863926339842048,
46524436608104824,
38600070274636994,
53399027949281825,
57151658254615690,
39981664728020112,
41277703566917842,
57052606807417575,
44731528112322694,
56422338468478345,
39962154109258217,
49036136231865073,
46672727482323400,
49174086513670223,
36914763600848999,
38599094554010786,
45846516937894324,
56387746794075267,
57325341633176050,
57585650975135932,
39728554678091891,
37955923360089577,
57617583130735723,
44430776810752370,
62333236030666201,
57343304389741024,
46612123952210759,
40502345558317309,
63068281523141207,
39962154109962832,
62262893147693809,
36721243514546241,
53608330296422646,
36104587291211827,
63773144334260519,
37860240198383693,
37000700710561853,
36734331339917495,
40831748354915831,
37218048828176606,
53781790805349937,
44818010030176477,
63033263832956223,
37428080514529346,
36612423964176628,
57416798297270600,
37283120630606661,
57426350826936322,
47063058849202183,
36364268383858689,
38831066077126758,
41185223622654735,
37561843783262463,
42266457686899267,
57157206341156031,
46788214755621347,
61101927978935263,
36523597012134120,
57758870935810309,
38307861833194088,
37138600491516168,
49827471891020230,
56490270975932572]

def segment1_3 : List Nat := [
42335281183316330,
38615595743314898,
41791776453236904,
57229248723029187,
44571556792150500,
40185682166238682,
57458100294290194,
57421982669421387,
40974247166018137,
47307390739550327,
43810024402357443,
38027194639241422,
57533729162332511,
39645709643168588,
42191261981153283,
53271068634778207,
36041794471731828,
36953168755724305,
56946469962431987,
36099500985004071,
63773144334260519,
36206574710208589,
63068285431791831,
36183707983518921,
39951932416071778,
36277415630600222,
54307864294158639,
44254664507717820,
63877964110148881,
37428080514533460,
63667032847036660,
36028858747064935,
41271278941796643,
37103801764818946,
57087528976910439,
36454986940967377,
62781921734869457,
55644668918007808,
46697471549855853,
44636446099925981,
42701125753879135,
44035745733188615,
36716748104157476,
37102814622666998,
36732819682609179,
53360170675543543,
36112712809494605,
39741015454011687,
36943840476706927,
47095847309045235,
38883585290086942,
39979990658194309,
49892427552979553,
40520044845377655,
36465182963136598,
46184300815641041,
40839996845623786,
37752906610551695,
36277415630370819,
54592182606289199,
46787373872380092,
63913139900840927,
36136446412886094,
63667035599941875,
42733661992784487,
41148127868203015,
36056062017542159,
37260268329503018,
38334981302925328,
37841317287786747,
39816022997252550,
44174627543335819,
48562835942027428,
37393943835574316,
49452438993988813]

def segment1_4 : List Nat := [
46147003311022571,
43598360372799784,
38882418597614050,
38757004176888329,
54380956064383157,
38166472679247965,
39039492573409452,
36349399563156036,
52214221374540237,
52363009081340902,
41130534127473554,
37471502727579765,
38341270071732826,
53555888971180283,
46914994467298511,
36575063667605764,
38270883440337178,
37752903855281778,
36155240982508180,
36042324223030824,
46474544268007479,
63667032914913523,
40578490498623655,
57715841174134882,
50001787660072112,
63591756253151690,
43987237874333232,
36042322601057444,
46632873942407223,
63465601717427101,
40915246620138705,
36155242731360783,
36542844539279462,
63430443097565199,
37907055200250023,
40338935230648562,
46486435550925567,
38778301510620355,
40005963742343599,
43263266823268445,
44416126008912168,
36243981400975842,
37376627181032662,
49861189212168204,
46707255315704602,
49949260859507255,
45515823264614988,
45970057293269315,
45464986708916335,
41909210940094795,
43013827793649818,
38128641893685440,
40468909297040106,
59684123811409131,
48842233682195166,
48828988048984064,
49674246374935301,
40736588900941111,
57942591002827996,
36496902503029460,
40613667863339785,
36767675170881651,
62997975156354555,
37027523177076871,
57582408346340909,
44450723083467123,
49497537262845405,
44501025752574716,
61495425209140407,
36839876174105826,
49277629903151143,
38588932778543114,
38318113581812799,
39782281329539101,
52374876689841043]

def segment1_5 : List Nat := [
39925338587301921,
63068284660980847,
36945403299930150,
62877597507366387,
44123461819842844,
52234937252017127,
39373880766380821,
63737195449604344,
37467362235091011,
41148123188037161,
41201775969660929,
47237015737149527,
49762944871332332,
53750713494709569,
38856205007321381,
62474002517722321,
49810072425302038,
46150193003985087,
45908451645520467,
37983420051125391,
58072726842604099,
47063060929786591,
42772059852953977,
61913049724087695,
39230772915632398,
56946470826218101,
58089494260718294,
57122384155673299,
46080271297546956,
37007160409237569,
58154761523022007,
47132087715678253,
58166168935451348,
57758870408483545,
41846341397748490,
63684246712649251,
43295169667455271,
57336048753469684,
42346479189354811,
57511677819127841,
58183864885815863,
38615595744714829,
41791776453236904,
61455317703511235,
44571556792150500,
40185682166238682,
58214564294200082,
57372306198459131,
46115633194953387,
36879489111946210,
42169846858810074,
39463062294579438,
46040822134847769,
61700664414522807,
46033662345742569,
39628463325693372,
39865639695184314,
61671493031397585,
62612514762373674,
62997974955079680,
37502099828988013,
55011264887279830,
36706525919705233,
49910079876724948,
36945403300423693,
38318114064174579,
39062513702172701,
57122384288748259,
36505917144402143,
36715294017884407,
36611546868692996,
57687101219189009,
39925338589988931,
63033263497649263,
42428358699580659]

def segment1_6 : List Nat := [
40655680495478262,
37462347362728110,
37284623550357033,
42664994529695746,
41148123188036379,
36364268383858689,
37983419905069158,
44686344215525504,
45865792910733583,
36423790406465738,
63641834131621041,
58360127711766546,
40585414137878788,
36041777352266998,
36750781094942855,
62962799374200317,
37473478102204606,
36715288309440039,
37051007867893764,
63068283586513975,
36575976014057529,
56946464668219603,
36270578128661079,
65056076275890629,
36188355066793992,
40796555384516831,
37638473914087438,
57157206198187023,
37537318745704915,
62877597717145135,
37456023309009180,
41148123188037161,
36066541196679183,
37841317086199878,
44219446113581249,
44209371630165261,
57925675262663256,
63760495192335564,
63870361555534562,
36035194533672144,
41267257198860343,
57899100024689389,
44712389247420791,
60925998233777547,
42566022265723249,
56457530356745415,
41816892956481564,
63702746114038997,
39085731663522148,
38249682673292016,
46814466847254534,
56562284860969233,
39612235871877245,
38600792559555794,
38756865961988868,
57515389383436469,
39452247832402478,
38846940475540624,
57749667549012120,
49022039348100068,
36039109699372432,
42654120655903094,
60961174024318167,
44641333778594287,
57052606807417993,
46797509127125126,
39881903302415757,
40727518606878823,
56490270976068749,
44818010029918496,
49263401113484607,
44784244561977547,
39202108457683070,
38756848782150091,
56350499805094067]

def segment1_7 : List Nat := [
39451621341862102,
38846944835114128,
62639160892387755,
44070934305273328,
42705232493164835,
49207898693784583,
36759792323123242,
36665246995463677,
37501924601401361,
39846388330524886,
40182674752616494,
55011267103009465,
58454771531069444,
38052079739275488,
44668753358863124,
63033546368922351,
38847541209698324,
37752906610552017,
47149386605819907,
54307861274062871,
42758350103968166,
61101927978935407,
36271110839339167,
38318113581812165,
36574283757428774,
56946467671466195,
41038087621417012,
53607343350382856,
36028858762348625,
41271278941796643,
38791371532030340,
39321800635271247,
37104214614726787,
56490273459292263,
44237315335547147,
44174629363983581,
43654780333599995,
40824838299010259,
39078715510225509,
38935029716034276,
43215231258044852,
54504109985950739,
41009002280476793,
44104461182967979,
62779915028555794,
58524612710893038,
37471502306610431,
36400415784763672,
65056076206239859,
58529209338343432,
36030709359969777,
40543409964806934,
58601974674272256,
36189039031746659,
40543408942718212,
58599578641377303,
58617169293885539,
37471509230921843,
2068]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 11 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_138055.Certificate

namespace PEqualNP.Outside.L_meta_138055.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138055.Certificate
def row (j : Fin 10) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[81,38,82,70,136,37,42,133,69,26] : Array Nat).getD j.val 0).testBit v.val)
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
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (if n < 125 then (rankedSelect C (row 7) 1 true) else (rankedSelect C (row 7) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1))))) else (if n < 141 then (if n < 139 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)) else (if n < 140 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)))) else (if n < 142 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1)) else (if n < 143 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 2)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 2)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 2))))) else (if n < 153 then (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 2)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2)))) else (if n < 154 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 3)) else (if n < 155 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 3)) else (if n < 158 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 3)))) else (if n < 160 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 3)) else (if n < 161 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5))))) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 7)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 7)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 7))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 7)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 7)))) else (if n < 178 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 0)) else (if n < 179 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 0)) else (if n < 182 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 0)))) else (if n < 184 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 0)) else (if n < 185 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3)) else (if n < 188 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)))) else (if n < 190 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)) else (if n < 191 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 4)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 4)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 4))))) else (if n < 201 then (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 4)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 4)))) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)) else (if n < 209 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 7))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 7)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 7)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 7)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 7)) else (if n < 218 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 0)))) else (if n < 220 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 0)) else (if n < 221 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 0))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 0)) else (if n < 224 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 0)))) else (if n < 226 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 2)) else (if n < 227 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 2)) else (if n < 230 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 2)))) else (if n < 232 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 2)) else (if n < 233 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 3))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 3)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 3)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 3)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 3)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 0))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 0)) else (if n < 260 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 0)))) else (if n < 262 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 0)) else (if n < 263 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 0)) else (if n < 266 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)))) else (if n < 268 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)) else (if n < 269 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3)) else (if n < 272 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 5))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 5)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 5)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 5)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 5)) else (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 7)))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 7)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 7))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 7)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 7)))) else (if n < 298 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 0)) else (if n < 299 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 0)) else (if n < 302 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 0)))) else (if n < 304 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 0)) else (if n < 305 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)) else (if n < 308 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)))) else (if n < 310 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1)) else (if n < 311 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)) else (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 2)))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 2)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 2))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 2)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 2)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 5))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 5)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 5)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 5)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 5)) else (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)))) else (if n < 346 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 1)) else (if n < 347 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 1)) else (if n < 350 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 1)))) else (if n < 352 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 1)) else (if n < 353 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 4)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 4)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 4))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 4)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 4)))) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)) else (if n < 377 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 7))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 7)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 7)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 7)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 7)) else (if n < 386 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)))) else (if n < 388 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else (if n < 389 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else (if n < 392 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)))) else (if n < 394 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else (if n < 395 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else (if n < 398 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)))) else (if n < 400 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else (if n < 401 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 7)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 7)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 7)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 7)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 1))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 1)) else (if n < 428 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 1)))) else (if n < 430 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 1)) else (if n < 431 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 1)) else (if n < 434 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)))) else (if n < 436 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)) else (if n < 437 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)) else (if n < 440 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)))) else (if n < 442 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4)) else (if n < 443 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)) else (if n < 446 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)))) else (if n < 448 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)) else (if n < 449 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6))))) else (if n < 465 then (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6)))) else (if n < 466 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1)) else (if n < 467 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)) else (if n < 470 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)))) else (if n < 472 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)) else (if n < 473 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)) else (if n < 476 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)))) else (if n < 478 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3)) else (if n < 479 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)) else (if n < 482 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 4)))) else (if n < 484 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 4)) else (if n < 485 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 4))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 4)) else (if n < 488 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 4)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 7))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 7)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 7)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 7)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 7)) else (if n < 506 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)))) else (if n < 508 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)) else (if n < 509 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)) else (if n < 512 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)))) else (if n < 514 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 515 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)) else (if n < 518 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)))) else (if n < 520 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)) else (if n < 521 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 524 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 526 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 527 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 530 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 532 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 533 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 536 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 538 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 539 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 542 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 544 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 545 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 548 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 550 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 551 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 554 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 556 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 557 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 561 then (if n < 559 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 560 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 562 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 563 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 566 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 568 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 569 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true))))) else (if n < 573 then (if n < 571 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 572 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 574 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 575 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 578 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 580 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 581 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 585 then (if n < 583 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 584 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 586 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 587 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 594 then (if n < 591 then (if n < 589 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 590 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 592 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 593 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 596 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 598 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 599 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 602 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 604 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 605 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 608 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 610 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 611 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 618 then (if n < 615 then (if n < 613 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 614 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 616 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 617 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 621 then (if n < 619 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 620 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 622 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 623 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 636 then (if n < 630 then (if n < 627 then (if n < 625 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 626 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 628 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 629 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 633 then (if n < 631 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 632 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 634 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 635 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 642 then (if n < 639 then (if n < 637 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 638 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 640 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 641 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 645 then (if n < 643 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 644 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 646 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 647 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 649 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 650 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 652 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 653 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 656 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 658 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 659 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 662 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 664 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 665 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 668 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 670 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 671 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 684 then (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 674 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 676 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 677 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 680 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 682 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 683 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 690 then (if n < 687 then (if n < 685 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 686 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 688 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 689 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 693 then (if n < 691 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 692 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 694 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 695 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 697 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 698 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 700 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 701 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 704 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 706 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 707 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 710 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 712 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 713 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 716 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 718 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 719 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 732 then (if n < 726 then (if n < 723 then (if n < 721 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 722 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 724 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 725 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 729 then (if n < 727 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 728 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 730 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 731 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 734 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 736 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 737 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 740 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 742 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 743 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then (if n < 750 then (if n < 747 then (if n < 745 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 746 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 748 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 749 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 753 then (if n < 751 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 752 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 754 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 755 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 762 then (if n < 759 then (if n < 757 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 758 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 760 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 761 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 765 then (if n < 763 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 764 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 766 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 767 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then (if n < 774 then (if n < 771 then (if n < 769 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 770 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 772 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 773 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 777 then (if n < 775 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 776 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 778 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 779 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 786 then (if n < 783 then (if n < 781 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 782 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 784 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 785 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 788 then ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 790 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 791 then ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 794 then (lessPrefix C 0 1 1) else (lessPrefix C 0 1 2))) else (if n < 796 then (lessPrefix C 0 1 3) else (if n < 797 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))) else (if n < 801 then (if n < 799 then (lessPrefix C 0 1 6) else (if n < 800 then (lessPrefix C 0 1 7) else (lessPrefix C 0 1 8))) else (if n < 802 then (lessPrefix C 0 1 9) else (if n < 803 then (lessPrefix C 0 1 10) else (lessPrefix C 0 1 11))))) else (if n < 810 then (if n < 807 then (if n < 805 then (lessPrefix C 0 1 12) else (if n < 806 then (lessPrefix C 0 1 13) else (lessPrefix C 0 1 14))) else (if n < 808 then (lessPrefix C 0 1 15) else (if n < 809 then (lessPrefix C 0 1 16) else (lessPrefix C 1 2 1)))) else (if n < 813 then (if n < 811 then (lessPrefix C 1 2 2) else (if n < 812 then (lessPrefix C 1 2 3) else (lessPrefix C 1 2 4))) else (if n < 814 then (lessPrefix C 1 2 5) else (if n < 815 then (lessPrefix C 1 2 6) else (lessPrefix C 1 2 7))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 822 then (if n < 819 then (if n < 817 then (lessPrefix C 1 2 8) else (if n < 818 then (lessPrefix C 1 2 9) else (lessPrefix C 1 2 10))) else (if n < 820 then (lessPrefix C 1 2 11) else (if n < 821 then (lessPrefix C 1 2 12) else (lessPrefix C 1 2 13)))) else (if n < 825 then (if n < 823 then (lessPrefix C 1 2 14) else (if n < 824 then (lessPrefix C 1 2 15) else (lessPrefix C 1 2 16))) else (if n < 826 then (lessPrefix C 2 3 1) else (if n < 827 then (lessPrefix C 2 3 2) else (lessPrefix C 2 3 3))))) else (if n < 834 then (if n < 831 then (if n < 829 then (lessPrefix C 2 3 4) else (if n < 830 then (lessPrefix C 2 3 5) else (lessPrefix C 2 3 6))) else (if n < 832 then (lessPrefix C 2 3 7) else (if n < 833 then (lessPrefix C 2 3 8) else (lessPrefix C 2 3 9)))) else (if n < 837 then (if n < 835 then (lessPrefix C 2 3 10) else (if n < 836 then (lessPrefix C 2 3 11) else (lessPrefix C 2 3 12))) else (if n < 838 then (lessPrefix C 2 3 13) else (if n < 839 then (lessPrefix C 2 3 14) else (lessPrefix C 2 3 15))))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (lessPrefix C 2 3 16)
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else if n < 624 then part25 C n else if n < 648 then part26 C n else if n < 672 then part27 C n else if n < 696 then part28 C n else if n < 720 then part29 C n else if n < 744 then part30 C n else if n < 768 then part31 C n else if n < 792 then part32 C n else if n < 816 then part33 C n else if n < 840 then part34 C n else part35 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (firstOff C 0 hc),
    toClause (firstOff C 1 hc),
    toClause (firstOff C 2 hc),
    toClause (firstOff C 3 hc),
    toClause (away C h 0 2 false 0 (by decide)),
    toClause (away C h 0 3 false 0 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 0 1 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 0 2 (by decide)),
    toClause (away C h 0 0 false 4 (by decide)),
    toClause (away C h 0 1 false 4 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 0 2 false 4 (by decide)),
    toClause (away C h 0 3 false 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 0 5 (by decide)),
    toClause (away C h 0 0 false 6 (by decide)),
    toClause (away C h 0 1 false 6 (by decide)),
    toClause (away C h 0 2 false 6 (by decide))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 0 3 false 6 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (excludeSide C (row 1) 2),
    toClause (excludeSide C (row 1) 3),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 0))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 1 0 (by decide)),
    toClause (away C h 1 1 false 1 (by decide)),
    toClause (away C h 1 1 true 1 (by decide)),
    toClause (away C h 1 2 false 1 (by decide)),
    toClause (away C h 1 2 true 1 (by decide)),
    toClause (away C h 1 3 false 1 (by decide)),
    toClause (away C h 1 3 true 1 (by decide)),
    toClause (away C h 1 0 true 2 (by decide)),
    toClause (away C h 1 1 false 2 (by decide)),
    toClause (away C h 1 1 true 2 (by decide)),
    toClause (away C h 1 2 false 2 (by decide)),
    toClause (away C h 1 2 true 2 (by decide)),
    toClause (away C h 1 3 false 2 (by decide)),
    toClause (away C h 1 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 1 3 (by decide)),
    toClause (away C h 1 0 false 5 (by decide)),
    toClause (away C h 1 0 true 5 (by decide)),
    toClause (away C h 1 1 false 5 (by decide)),
    toClause (away C h 1 1 true 5 (by decide)),
    toClause (away C h 1 2 true 5 (by decide)),
    toClause (away C h 1 3 false 5 (by decide)),
    toClause (away C h 1 3 true 5 (by decide))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 6)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 6)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 6)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 1 6 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 1)⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 2) 2),
    toClause (excludeSide C (row 2) 3),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 2 0 (by decide)),
    toClause (away C h 2 1 false 1 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 1 true 1 (by decide)),
    toClause (away C h 2 2 false 1 (by decide)),
    toClause (away C h 2 2 true 1 (by decide)),
    toClause (away C h 2 3 false 1 (by decide)),
    toClause (away C h 2 3 true 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 2))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 2 2 (by decide)),
    toClause (away C h 2 0 false 4 (by decide)),
    toClause (away C h 2 0 true 4 (by decide)),
    toClause (away C h 2 1 true 4 (by decide)),
    toClause (away C h 2 2 true 4 (by decide)),
    toClause (away C h 2 3 false 4 (by decide)),
    toClause (away C h 2 3 true 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 2 5 (by decide)),
    toClause (away C h 2 0 true 6 (by decide)),
    toClause (away C h 2 2 true 6 (by decide)),
    toClause (away C h 2 3 false 6 (by decide)),
    toClause (away C h 2 3 true 6 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 7))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 7)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 2 7 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 2),
    toClause (excludeSide C (row 3) 3),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 0))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 3 0 (by decide)),
    toClause (away C h 3 1 false 1 (by decide)),
    toClause (away C h 3 1 true 1 (by decide)),
    toClause (away C h 3 2 false 1 (by decide)),
    toClause (away C h 3 2 true 1 (by decide)),
    toClause (away C h 3 1 false 2 (by decide)),
    toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 2 false 2 (by decide)),
    toClause (away C h 3 2 true 2 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 3 false 2 (by decide)),
    toClause (away C h 3 3 true 2 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 4)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 3 4 (by decide))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 3 5 (by decide))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 0 false 6 (by decide)),
    toClause (away C h 3 0 true 6 (by decide)),
    toClause (away C h 3 1 true 6 (by decide)),
    toClause (away C h 3 2 true 6 (by decide)),
    toClause (away C h 3 3 true 6 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (excludeSide C (row 4) 2),
    toClause (excludeSide C (row 4) 3),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 0))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 4 0 (by decide)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 1))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 4 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 4 2 (by decide)),
    toClause (away C h 4 3 false 3 (by decide))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 3 true 3 (by decide)),
    toClause (away C h 4 0 false 7 (by decide)),
    toClause (away C h 4 1 false 7 (by decide)),
    toClause (away C h 4 2 true 7 (by decide)),
    toClause (away C h 4 3 false 7 (by decide)),
    toClause (away C h 4 3 true 7 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (excludeSide C (row 5) 2),
    toClause (excludeSide C (row 5) 3),
    toClause (away C h 5 2 false 0 (by decide)),
    toClause (away C h 5 2 true 0 (by decide)),
    toClause (away C h 5 3 false 0 (by decide)),
    toClause (away C h 5 3 true 0 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 1))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 1)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 1)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 1)),
    toClause (andIntro (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 5 1 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 5 0 false 2 (by decide)),
    toClause (away C h 5 0 true 2 (by decide)),
    toClause (away C h 5 1 false 2 (by decide)),
    toClause (away C h 5 1 true 2 (by decide)),
    toClause (away C h 5 2 false 2 (by decide)),
    toClause (away C h 5 2 true 2 (by decide)),
    toClause (away C h 5 3 false 2 (by decide)),
    toClause (away C h 5 3 true 2 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 4))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 5 4 (by decide)),
    toClause (away C h 5 0 false 5 (by decide)),
    toClause (away C h 5 0 true 5 (by decide)),
    toClause (away C h 5 1 false 5 (by decide)),
    toClause (away C h 5 1 true 5 (by decide)),
    toClause (away C h 5 2 false 5 (by decide)),
    toClause (away C h 5 2 true 5 (by decide)),
    toClause (away C h 5 3 false 5 (by decide)),
    toClause (away C h 5 3 true 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 6))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 6)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 6)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 6)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 5 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 7)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 7))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 7)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 7)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 5 7 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 0))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 6 0 (by decide)),
    toClause (away C h 6 1 false 1 (by decide)),
    toClause (away C h 6 1 true 1 (by decide)),
    toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 false 1 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 6 2 (by decide)),
    toClause (away C h 6 0 true 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 4))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 4)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 6 4 (by decide)),
    toClause (away C h 6 0 false 5 (by decide)),
    toClause (away C h 6 0 true 5 (by decide)),
    toClause (away C h 6 1 false 5 (by decide)),
    toClause (away C h 6 2 false 5 (by decide)),
    toClause (away C h 6 3 false 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 6))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 6)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 6)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 6 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 7)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 7)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 7))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 6 7 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 1),
    toClause (excludeSide C (row 7) 2),
    toClause (away C h 7 2 true 0 (by decide)),
    toClause (away C h 7 3 false 0 (by decide)),
    toClause (away C h 7 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 1)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 1))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 7 1 (by decide)),
    toClause (away C h 7 0 false 2 (by decide)),
    toClause (away C h 7 0 true 2 (by decide)),
    toClause (away C h 7 1 false 2 (by decide)),
    toClause (away C h 7 1 true 2 (by decide)),
    toClause (away C h 7 2 false 2 (by decide)),
    toClause (away C h 7 3 false 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 5))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 7 5 (by decide)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 6))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 6)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 6)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 7 6 (by decide)),
    toClause (away C h 7 0 false 7 (by decide)),
    toClause (away C h 7 0 true 7 (by decide)),
    toClause (away C h 7 1 false 7 (by decide)),
    toClause (away C h 7 1 true 7 (by decide)),
    toClause (away C h 7 2 false 7 (by decide)),
    toClause (away C h 7 3 false 7 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 1),
    toClause (excludeSide C (row 8) 2)⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 2 true 0 (by decide)),
    toClause (away C h 8 3 false 0 (by decide)),
    toClause (away C h 8 3 true 0 (by decide)),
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
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 8 1 (by decide)),
    toClause (away C h 8 0 false 2 (by decide)),
    toClause (away C h 8 0 true 2 (by decide)),
    toClause (away C h 8 1 false 2 (by decide)),
    toClause (away C h 8 2 false 2 (by decide)),
    toClause (away C h 8 3 false 2 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 8 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 5))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 5)),
    toClause (andIntro (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 5)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 5)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 8 5 (by decide)),
    toClause (away C h 8 0 true 6 (by decide)),
    toClause (away C h 8 1 false 6 (by decide))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 1 true 6 (by decide)),
    toClause (away C h 8 2 false 6 (by decide)),
    toClause (away C h 8 3 true 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 7)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 7)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 7)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 7)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 7)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 7)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 7))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 8 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 1) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 1) 1 false)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedSelect C (row 1) 2 true)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 1) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 1) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 1) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 1) 3 false)),
    toClause (separating C h 0 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 2) 0 false))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 2) 1 false)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 2) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 2) 3 false)),
    toClause (separating C h 0 2 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 3) 3 true))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (separating C h 0 3 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 0 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andIntro (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 5) 1 true))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 0 5 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 6) 3 false))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 0 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 0 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andIntro (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 8) 0 false))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 0 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 3) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 3) 1 false))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (separating C h 1 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 5) 1 false))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 1 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 6) 1 false))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 1 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 7) 1 false))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 1 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 8) 2 true))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 1 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 2 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 2 5 (by decide)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 8) 2 false))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 2 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 3 5 (by decide))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 3 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 8) 2 true))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 3 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 6) 3 true))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 4 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 4 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 8) 0 true))⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 4 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 6) 3 true))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 5 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andIntro (rankedSelect C (row 5) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andIntro (rankedSelect C (row 5) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedSelect C (row 7) 2 false))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (andIntro (rankedSelect C (row 5) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 5 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andIntro (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 5 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedSelect C (row 8) 2 false))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 6 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 7) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedSelect C (row 8) 3 false))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 7) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 7 8 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 1 (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 2) true (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 2 (order C 0) false (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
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
    toClause (forbid3 C h he 5 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 5 (order C 0) false (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 5 (order C 0) false (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide)))⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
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
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide)))⟩
theorem satBlock61 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block61, ClauseSat (model C) c := by
  simp only [block61,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 4) (bitPrefix C (order C 3) 4) (digit C (order C 2) 4) (digit C (order C 3) 4) (orderedPrefix C 2 3 (by decide) 4 (by decide)) (orderedPrefix C 2 3 (by decide) 5 (by decide)))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc, satBlock61 C h he hc⟩
end PEqualNP.Outside.L_meta_138055.Graph

namespace PEqualNP.Outside.L_meta_138055.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138055.Graph

theorem PEqualNP.Outside.L_meta_138055 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138055.Graph.ruleOut C small sep
