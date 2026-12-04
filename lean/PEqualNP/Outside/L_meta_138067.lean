import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138067.Graph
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

end PEqualNP.Outside.L_meta_138067.Graph
namespace PEqualNP.Outside.L_meta_138067.Graph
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
end PEqualNP.Outside.L_meta_138067.Graph

namespace PEqualNP.Outside.L_meta_138067.Graph.Counting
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


end PEqualNP.Outside.L_meta_138067.Graph.Counting
namespace PEqualNP.Outside.L_meta_138067.Graph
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
end PEqualNP.Outside.L_meta_138067.Graph
namespace PEqualNP.Outside.L_meta_138067.Graph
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
end PEqualNP.Outside.L_meta_138067.Graph
namespace PEqualNP.Outside.L_meta_138067.Graph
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
end PEqualNP.Outside.L_meta_138067.Graph
namespace PEqualNP.Outside.L_meta_138067.Certificate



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

end PEqualNP.Outside.L_meta_138067.Certificate

namespace PEqualNP.Outside.L_meta_138067.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [291,2], [293,132], [295,34], [297,136], [299,66], [301,140], [303,142], [303,98], [305,144], [290,292,294,296,298,300,302,304], [307,4], [309,132]]
def block1 : List (List Nat) := [[311,36], [313,136], [315,138], [315,68], [317,140], [319,142], [319,100], [321,144], [306,308,310,312,314,316,318,320], [323,130], [323,6], [325,132], [327,134], [327,38], [329,136], [331,70]]
def block2 : List (List Nat) := [[333,140], [335,102], [337,144], [322,324,326,328,330,332,334,336], [131,9], [135,41], [139,73], [143,105], [339,130], [339,10], [341,132], [343,134], [343,42], [345,136], [347,74], [349,140]]
def block3 : List (List Nat) := [[351,106], [353,144], [338,340,342,344,346,348,350,352], [131,13], [135,45], [139,77], [143,109], [355,14], [357,132], [359,46], [361,136], [363,78], [365,140], [367,110], [369,144], [354,356,358,360,362,364,366,368]]
def block4 : List (List Nat) := [[147,149], [151,153], [155,67], [157,83], [159,99], [161,115], [151,37], [155,69], [157,85], [161,117], [387,146], [387,6], [386,147,7], [389,22], [391,150], [391,38]]
def block5 : List (List Nat) := [[393,152], [393,54], [395,154], [395,70], [397,156], [397,86], [399,158], [401,160], [401,118], [386,388,390,392,394,396,398,400], [403,146], [403,8], [405,148], [405,24], [407,150], [407,40]]
def block6 : List (List Nat) := [[409,152], [409,56], [411,154], [411,72], [413,156], [413,88], [415,158], [415,104], [417,160], [417,120], [402,404,406,408,410,412,414,416], [419,146], [419,10], [421,148], [421,26], [423,150]]
def block7 : List (List Nat) := [[423,42], [425,152], [425,58], [427,154], [427,74], [429,156], [429,90], [431,158], [433,160], [433,122], [418,420,422,424,426,428,430,432], [435,12], [437,148], [439,150], [441,60], [443,76]]
def block8 : List (List Nat) := [[445,156], [447,108], [449,160], [434,436,438,440,442,444,446,448], [149,33], [151,49], [153,65], [155,81], [163,165], [167,169], [171,173], [175,177], [467,2], [469,18], [471,34], [473,50]]
def block9 : List (List Nat) := [[475,170], [475,66], [477,172], [477,82], [479,174], [481,176], [481,114], [466,468,470,472,474,476,478,480], [165,21], [171,69], [173,85], [175,101], [177,117], [163,7], [165,23], [167,39]]
def block10 : List (List Nat) := [[169,55], [171,71], [173,87], [175,103], [177,119], [163,9], [165,25], [167,41], [169,57], [171,73], [173,89], [177,121], [483,162], [483,10], [485,164], [485,26]]
def block11 : List (List Nat) := [[487,166], [487,42], [489,168], [489,58], [488,169,59], [491,170], [491,74], [493,172], [493,90], [495,174], [495,106], [497,176], [482,484,486,488,490,492,494,496], [499,162], [499,12], [501,164]]
def block12 : List (List Nat) := [[501,28], [503,166], [503,44], [505,168], [507,170], [507,76], [509,172], [509,92], [511,108], [513,176], [498,500,502,504,506,508,510,512], [515,162], [517,30], [519,166], [519,46], [521,168]]
def block13 : List (List Nat) := [[523,78], [525,172], [527,174], [529,176], [514,516,518,520,522,524,526,528], [179,181], [183,185], [187,189], [191,193], [547,2], [549,18], [551,34], [553,50], [555,186], [555,66], [557,188]]
def block14 : List (List Nat) := [[557,82], [559,190], [561,114], [546,548,550,552,554,556,558,560], [563,4], [565,20], [567,36], [569,52], [571,186], [573,84], [575,100], [577,116], [562,564,566,568,570,572,574,576], [579,6], [581,180], [581,22]]
def block15 : List (List Nat) := [[583,182], [583,38], [585,54], [587,186], [587,70], [589,188], [589,86], [591,190], [591,102], [593,192], [593,118], [578,580,582,584,586,588,590,592], [595,178], [595,8], [597,24], [599,40]]
def block16 : List (List Nat) := [[601,184], [601,56], [603,72], [605,188], [605,88], [607,104], [609,192], [609,120], [594,596,598,600,602,604,606,608], [179,11], [181,27], [183,43], [185,59], [187,75], [191,107], [193,123]]
def block17 : List (List Nat) := [[181,29], [185,61], [187,77], [189,93], [195,197], [199,201], [203,67], [205,83], [207,99], [209,115], [199,37], [203,69], [205,85], [209,117], [643,194], [643,6]]
def block18 : List (List Nat) := [[645,22], [647,198], [647,38], [649,200], [649,54], [651,202], [651,70], [653,204], [653,86], [655,206], [657,208], [657,118], [642,644,646,648,650,652,654,656], [659,8], [661,196], [661,24]]
def block19 : List (List Nat) := [[663,198], [663,40], [665,200], [665,56], [667,202], [667,72], [669,204], [669,88], [671,206], [671,104], [673,208], [673,120], [658,660,662,664,666,668,670,672], [195,11], [197,27], [199,43]]
def block20 : List (List Nat) := [[201,59], [203,75], [205,91], [209,123], [211,213], [215,217], [219,221], [223,225], [723,2], [725,18], [727,34], [729,50], [731,218], [731,66], [733,220], [733,82]]
def block21 : List (List Nat) := [[735,222], [737,224], [737,114], [722,724,726,728,730,732,734,736], [219,69], [221,85], [223,101], [225,117], [211,7], [213,23], [215,39], [217,55], [219,71], [221,87], [223,103], [225,119]]
def block22 : List (List Nat) := [[739,210], [739,8], [741,212], [741,24], [743,214], [743,40], [745,216], [745,56], [747,218], [747,72], [749,220], [749,88], [751,104], [753,224], [753,120], [738,740,742,744,746,748,750,752]]
def block23 : List (List Nat) := [[211,11], [213,27], [215,43], [217,59], [219,75], [221,91], [223,107], [225,123], [755,12], [757,212], [759,214], [761,60], [763,218], [763,76], [765,220], [767,108]]
def block24 : List (List Nat) := [[769,224], [754,756,758,760,762,764,766,768], [771,210], [771,14], [773,212], [775,214], [777,62], [779,78], [781,220], [783,222], [785,224], [770,772,774,776,778,780,782,784], [227,229], [231,233], [235,237], [235,67]]
def block25 : List (List Nat) := [[237,83], [239,99], [241,115], [231,37], [233,53], [235,69], [237,85], [241,117], [803,226], [803,6], [805,22], [807,230], [807,38], [809,232], [809,54], [811,234]]
def block26 : List (List Nat) := [[811,70], [813,236], [813,86], [815,238], [817,240], [817,118], [802,804,806,808,810,812,814,816], [227,9], [229,25], [231,41], [233,57], [235,73], [237,89], [241,121], [819,226], [819,10]]
def block27 : List (List Nat) := [[821,26], [823,230], [823,42], [825,232], [825,58], [827,234], [827,74], [829,236], [829,90], [831,238], [833,240], [833,122], [818,820,822,824,826,828,830,832], [835,12], [837,228], [837,28]]
def block28 : List (List Nat) := [[839,44], [841,232], [843,234], [843,76], [845,236], [847,108], [849,240], [849,124], [834,836,838,840,842,844,846,848], [867,226], [869,32], [871,230], [871,48], [873,232], [873,64], [875,80]]
def block29 : List (List Nat) := [[877,236], [879,238], [881,240], [866,868,870,872,874,876,878,880], [243,245], [247,249], [251,253], [251,67], [253,83], [255,99], [257,115], [883,4], [885,20], [887,36], [889,52], [891,250]]
def block30 : List (List Nat) := [[891,68], [893,84], [895,254], [897,256], [897,116], [882,884,886,888,890,892,894,896], [899,6], [901,22], [903,246], [903,38], [905,248], [905,54], [907,70], [909,252], [911,254], [913,118]]
def block31 : List (List Nat) := [[898,900,902,904,906,908,910,912], [915,242], [915,8], [917,244], [917,24], [919,246], [919,40], [921,248], [921,56], [923,72], [925,252], [927,104], [929,256], [914,916,918,920,922,924,926,928], [931,242], [931,10]]
def block32 : List (List Nat) := [[933,244], [933,26], [935,246], [935,42], [937,248], [937,58], [939,74], [941,252], [943,254], [945,256], [945,122], [930,932,934,936,938,940,942,944], [947,242], [949,28], [951,44], [953,248]]
def block33 : List (List Nat) := [[955,76], [957,252], [959,108], [961,256], [946,948,950,952,954,956,958,960], [247,47], [251,79], [259,261], [267,269], [271,273], [979,2], [981,18], [983,34], [985,50], [987,266], [987,66]]
def block34 : List (List Nat) := [[989,268], [989,82], [991,270], [993,272], [993,114], [978,980,982,984,986,988,990,992], [995,4], [997,20], [999,36], [1001,52], [1003,266], [1003,68], [1005,268], [1005,84], [1007,270], [1007,100]]
def block35 : List (List Nat) := [[1009,272], [1009,116], [994,996,998,1000,1002,1004,1006,1008], [259,7], [261,23], [263,39], [265,55], [267,71], [269,87], [271,103], [273,119], [1011,258], [1011,8], [1013,260], [1013,24], [1015,262]]
def block36 : List (List Nat) := [[1017,264], [1017,56], [1019,72], [1021,268], [1021,88], [1023,104], [1025,272], [1025,120], [1010,1012,1014,1016,1018,1020,1022,1024], [1027,258], [1027,10], [1029,260], [1029,26], [1031,262], [1033,264], [1033,58]]
def block37 : List (List Nat) := [[1035,74], [1037,268], [1039,270], [1039,106], [1041,272], [1041,122], [1026,1028,1030,1032,1034,1036,1038,1040], [259,15], [263,47], [265,63], [267,79], [271,111], [275,277], [279,281], [283,285], [287,289]]
def block38 : List (List Nat) := [[1075,2], [1077,18], [1079,34], [1081,50], [1083,66], [1085,284], [1087,286], [1089,114], [1074,1076,1078,1080,1082,1084,1086,1088], [1091,4], [1093,20], [1095,36], [1097,52], [1099,282], [1101,84], [1103,100]]
def block39 : List (List Nat) := [[1105,116], [1090,1092,1094,1096,1098,1100,1102,1104], [1107,6], [1109,22], [1111,278], [1111,38], [1113,54], [1115,282], [1115,70], [1117,284], [1117,86], [1119,102], [1121,288], [1121,118], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,8]]
def block40 : List (List Nat) := [[1125,276], [1125,24], [1127,40], [1129,280], [1131,72], [1133,284], [1135,104], [1137,288], [1137,120], [1122,1124,1126,1128,1130,1132,1134,1136], [1139,274], [1141,26], [1143,42], [1145,280], [1147,74], [1149,284]]
def block41 : List (List Nat) := [[1149,90], [1151,106], [1153,288], [1138,1140,1142,1144,1146,1148,1150,1152], [277,29], [281,61], [275,15], [1171,130], [1171,148], [1173,132], [1175,134], [1175,152], [1177,136], [1179,156], [1181,140], [1183,160]]
def block42 : List (List Nat) := [[1185,144], [1170,1172,1174,1176,1178,1180,1182,1184], [1187,130], [1187,164], [1189,132], [1191,134], [1191,168], [1193,136], [1195,138], [1195,172], [1197,140], [1199,142], [1199,176], [1201,144], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,130]]
def block43 : List (List Nat) := [[1205,132], [1207,184], [1209,136], [1211,188], [1213,140], [1215,192], [1217,144], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,130], [1219,196], [1221,132], [1223,134], [1223,200], [1225,136], [1227,204], [1229,140]]
def block44 : List (List Nat) := [[1231,208], [1233,144], [1218,1220,1222,1224,1226,1228,1230,1232], [1235,130], [1235,212], [1237,132], [1239,134], [1239,216], [1241,136], [1243,220], [1245,140], [1247,224], [1249,144], [1234,1236,1238,1240,1242,1244,1246,1248], [1251,130], [1251,228]]
def block45 : List (List Nat) := [[1253,132], [1255,134], [1255,232], [1257,136], [1259,236], [1261,140], [1263,240], [1265,144], [1250,1252,1254,1256,1258,1260,1262,1264], [1267,130], [1267,244], [1269,132], [1271,248], [1273,136], [1275,252], [1277,140]]
def block46 : List (List Nat) := [[1279,256], [1281,144], [1266,1268,1270,1272,1274,1276,1278,1280], [1283,130], [1283,260], [1285,132], [1287,264], [1289,136], [1291,268], [1293,140], [1295,272], [1297,144], [1282,1284,1286,1288,1290,1292,1294,1296], [1315,146], [1315,164], [1317,148]]
def block47 : List (List Nat) := [[1317,162], [1319,150], [1319,168], [1321,166], [1323,154], [1325,156], [1325,170], [1327,158], [1329,160], [1329,174], [1314,1316,1318,1320,1322,1324,1326,1328], [1347,146], [1347,196], [1349,148], [1349,194], [1351,150]]
def block48 : List (List Nat) := [[1351,200], [1353,152], [1353,198], [1355,154], [1355,204], [1357,156], [1357,202], [1359,158], [1361,206], [1346,1348,1350,1352,1354,1356,1358,1360], [1363,146], [1363,212], [1365,148], [1365,210], [1367,150], [1367,216]]
def block49 : List (List Nat) := [[1369,214], [1371,154], [1373,218], [1375,158], [1377,160], [1377,222], [1362,1364,1366,1368,1370,1372,1374,1376], [1379,146], [1379,228], [1381,148], [1381,226], [1383,150], [1383,232], [1385,152], [1385,230], [1387,154]]
def block50 : List (List Nat) := [[1387,236], [1389,156], [1389,234], [1391,158], [1393,238], [1378,1380,1382,1384,1386,1388,1390,1392], [1395,146], [1397,242], [1399,150], [1401,246], [1403,252], [1405,156], [1407,158], [1409,254], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,146]]
def block51 : List (List Nat) := [[1413,258], [1415,264], [1417,262], [1419,268], [1421,156], [1423,158], [1425,160], [1410,1412,1414,1416,1418,1420,1422,1424], [1459,162], [1459,196], [1458,163,197], [1461,164], [1461,194], [1463,166], [1465,168], [1465,198]]
def block52 : List (List Nat) := [[1467,170], [1467,204], [1469,202], [1471,174], [1471,208], [1473,206], [1458,1460,1462,1464,1466,1468,1470,1472], [1475,162], [1475,212], [1474,163,213], [1477,164], [1477,210], [1479,166], [1479,216], [1481,168], [1481,214]]
def block53 : List (List Nat) := [[1483,170], [1483,220], [1485,172], [1485,218], [1484,173,219], [1487,174], [1487,224], [1489,176], [1489,222], [1474,1476,1478,1480,1482,1484,1486,1488], [1491,162], [1491,228], [1493,164], [1493,226], [1495,166], [1495,232]]
def block54 : List (List Nat) := [[1497,168], [1497,230], [1499,170], [1499,236], [1501,172], [1501,234], [1503,174], [1503,240], [1502,175,241], [1505,238], [1490,1492,1494,1496,1498,1500,1502,1504], [1523,162], [1523,260], [1525,164], [1525,258], [1527,166]]
def block55 : List (List Nat) := [[1527,264], [1529,168], [1529,262], [1531,170], [1531,268], [1533,172], [1533,266], [1535,174], [1535,272], [1537,176], [1537,270], [1522,1524,1526,1528,1530,1532,1534,1536], [1555,178], [1555,196], [1557,180], [1557,194]]
def block56 : List (List Nat) := [[1559,182], [1559,200], [1561,184], [1561,198], [1563,186], [1563,204], [1565,188], [1565,202], [1567,190], [1567,208], [1569,206], [1554,1556,1558,1560,1562,1564,1566,1568], [1571,178], [1571,212], [1573,180], [1573,210]]
def block57 : List (List Nat) := [[1575,182], [1575,216], [1577,184], [1577,214], [1579,186], [1579,220], [1581,188], [1581,218], [1583,224], [1585,192], [1585,222], [1570,1572,1574,1576,1578,1580,1582,1584], [1619,178], [1621,258], [1623,264], [1625,262]]
def block58 : List (List Nat) := [[1627,268], [1629,188], [1631,272], [1633,192], [1618,1620,1622,1624,1626,1628,1630,1632], [1635,276], [1637,180], [1639,280], [1641,184], [1643,186], [1645,282], [1647,190], [1649,286], [1634,1636,1638,1640,1642,1644,1646,1648], [1651,194], [1651,212]]
def block59 : List (List Nat) := [[1653,196], [1653,210], [1655,198], [1655,216], [1657,214], [1659,202], [1661,218], [1663,206], [1665,208], [1665,222], [1650,1652,1654,1656,1658,1660,1662,1664], [1667,194], [1667,228], [1669,196], [1669,226], [1671,198]]
def block60 : List (List Nat) := [[1671,232], [1673,200], [1673,230], [1675,202], [1675,236], [1677,204], [1677,234], [1679,206], [1681,238], [1666,1668,1670,1672,1674,1676,1678,1680], [1731,210], [1731,228], [1733,212], [1733,226], [1735,214], [1737,216]]
def block61 : List (List Nat) := [[1737,230], [1739,218], [1741,234], [1743,222], [1743,240], [1745,238], [1730,1732,1734,1736,1738,1740,1742,1744], [1763,210], [1763,260], [1765,212], [1765,258], [1767,214], [1767,264], [1769,216], [1769,262], [1771,218]]
def block62 : List (List Nat) := [[1771,268], [1773,220], [1773,266], [1775,222], [1775,272], [1777,224], [1777,270], [1762,1764,1766,1768,1770,1772,1774,1776], [1795,226], [1797,242], [1799,248], [1801,232], [1803,252], [1805,236], [1807,238], [1809,254]]
def block63 : List (List Nat) := [[1794,1796,1798,1800,1802,1804,1806,1808], [1811,260], [1813,228], [1815,230], [1815,264], [1817,262], [1819,234], [1819,268], [1821,236], [1823,238], [1825,240], [1810,1812,1814,1816,1818,1820,1822,1824], [3,35,67], [19,51,99], [19,67,99], [35,67,99]]
def block64 : List (List Nat) := [[51,67,99], [51,83,99], [5,37], [21,53], [21,117], [37,69], [53,69], [37,117], [53,101], [53,117], [69,101], [69,117], [85,101], [85,117], [7,39,71], [7,39,87]]
def block65 : List (List Nat) := [[23,55,71], [7,39,103], [7,39,119], [23,39,119], [23,55,103], [39,71,119], [39,87,103], [39,87,119], [55,71,119], [55,87,103], [41,89,121], [29,61,93], [29,61,125], [31,63,111], [3,34], [1891,34]]
def block66 : List (List Nat) := [[1890,19,50], [1893,1890,50], [1892,5,36], [1895,1892,36], [1894,21,52], [1897,1894,52], [1896,7,38], [1899,1896,7], [1899,1896,38], [1898,23,54], [1901,1898,54], [1900,9,40], [1903,1900,40], [1902,25,56], [1905,1902,56], [1904,11,42]]
def block67 : List (List Nat) := [[35,66], [1923,66], [1922,51,82], [1925,1922,82], [1924,37,68], [1927,1924,68], [1929,1926,84], [1928,39,70], [1931,1928,39], [1930,55,86], [67,98], [1955,67], [1954,83,114], [1957,1954,114], [1959,1956,100], [1958,85,116]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67
def keys_0 : List Nat := [
56842621955879173,
54775268579294247,
39661991637787891,
36522293261804592,
55037592145923122,
39903214241524914,
55100483580808250,
49522579509500993,
45066434984934798,
55260522689956931,
51938338148736074,
47473169835121413,
36636445025776717,
38299718702757900,
50667892835926534,
38002223030734877,
39272047427396238,
36786748093487318,
44773662565623011,
46357713680988397,
39153516606611777,
58022467637355224,
42983141678014704,
44765182547747254,
59367435322403118,
58452698049645869,
52471386897745207,
41025823511169825,
48243122073996448,
37454082474173673,
37629782166417939,
42872347610427433,
40061351122188391,
57615313625239721,
61421288946518162,
42418001077582070,
41963449173347291,
52777881646817789,
50237712499575722,
52591251485981393,
51573394781930747,
57642675304008893,
51768679039673552,
57023933572685893,
57668462442847098,
60405108047216830,
38211310959934821,
43936494788016253,
41898695638938068,
50474658341237067,
48508414703921554,
50424116139285186,
48478106303615888,
37934767103805888,
57586916944050370,
38388469424426449,
42291952427174127,
39811374906994844,
41535804225489055,
38616199084534131,
47133724639078431,
52376699007658762,
45838557508815545,
41731252030389050,
36811137723947405,
47016509251545492,
37112738011638954,
36505281391262325,
41711640416245776,
46525835201712341,
41764626215802228,
38563517376792644,
49541727343079559,
37262638283870363,
47712640851943936]

def keys_1 : List Nat := [
49758367632628251,
49846440244807002,
57498871179639566,
57765726138063735,
40698878927965046,
60310446565443700,
37917724210673678,
40221347704432751,
43700778524342382,
38529627992312026,
42738054670326251,
52415027955376921,
49952208671261654,
48580472889716099,
52503137506479019,
59507737912538459,
52431624098112860,
50091846712010042,
41943683332375810,
37596225029492989,
37014586863534279,
36048967028480526,
52957128583606290,
58655296062895475,
61611824730929568,
46434242533427665,
45410024537618852,
50583345550484298,
46324738340571795,
61629914995416327,
61972218072901042,
50990923004101885,
52030291459612857,
39505286185903275,
39935510084775117,
38127183009541003,
41475416981417170,
62052297106633944,
45022226965768894,
42174922806851867,
41572562392925563,
40607929567003647,
60732894730465949,
49068302363206311,
51583994845014694,
62130433800143737,
58768109679447031,
53819802391182508,
60353109223773169,
46818066668141928,
59839738346570342,
52818187819590294,
50338294082177748,
50409836993201610,
52893756825258803,
46874323848944634,
53963940449778347,
45751045680948559,
44535352325938260,
41228082929931350,
55697550591846725,
37728045393709717,
61300854457838688,
55902697763423335,
48282709929843822,
42283791320056390,
56157689077808242,
56192298887549632,
38321781813270897,
38484024415446145,
61072455523128451,
45608938831631008,
62216024964119692,
51009818330438661,
45732223988171925]

def keys_2 : List Nat := [
44566137078537065,
49454627896711930,
43159156824672690,
45955644080107855,
41362752979697888,
46503424414714498,
60663641595529884,
45535789799264683,
42946840383738284,
39725614315772357,
45850039482730952,
59191354993469623,
59155998684273945,
62517112176844260,
45506361628820960,
51357908334391932,
42935312549835386,
36735563307666146,
47059950808565983,
44719794826641922,
37000797124575785,
42258458192947248,
39643340429984612,
38679224529914486,
38708725007405436,
45936018202526025,
47254092134238984,
39428127739953486,
51834304560930195,
46063871526429179,
53028323522134785,
52307111288625800,
52115599409530130,
46292595320969862,
61893127150909950,
51042256238067135,
59965867117372861,
60071454135971150,
53275446882256215,
42813826266206677,
42823387888224677,
43983962733494678,
42680250857463961,
38549971276255611,
60700260230980329,
49209418283156130,
47360254180596455,
52682586607032766,
50264022675268145,
41793683432069487,
58976967426902943,
53685060794590490,
61391229189796841,
53664762761788898,
38924131578172572,
48756061462951181,
36436652167931060,
48212924707762186,
53187657271543154,
50533101681123933,
56812802360843670,
36338164208000173,
40854974514724017,
44599930845155818,
58803929880333635,
48928966015220019,
48222200844514304,
10058660192]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
36099166251517953,
41412048898433343,
36169535841751350,
38932907913380147,
36029802330738688,
36239903541254155,
69383693428639895,
40163080998563847,
39940575985664069,
36029390643036160,
36029114196113425,
51658272618024978,
36036497351893882,
36380641094002707,
61959859637133623,
62148337602540996,
38931696697902542,
37806200611405847,
36029390374617088,
48748170868865049,
48806946228197376,
48982954031370968,
36029382455779328,
36556562626254877,
47323246747497093,
47504488496640644,
53709218872853134,
36984350071324756,
36030077535850496,
44244657140316195,
36030293676730368,
44336348065075238,
36032922193420762,
36732484750563367,
39107781764388291,
36470019185442917,
42893084089997312,
43069091892449672,
36030627560120320,
36838037603489837,
62223974356371655,
36419166802018480,
36926001564979200,
36035076479255253,
36978775781431349,
62188850113652913,
40434497396670688,
49088558711031808,
49264566514176744,
37066737962831872,
36032877489553881,
37137105664010301,
37154697147791209,
40022781596878983,
38089015798268133,
36029424667334656,
37242657958209604,
39776533942233275,
36034423723917339,
37313026685904968,
56893765322908537,
37348215999517862,
47481962969082077,
37547334569033930,
36030245123555328,
37471357013788753,
49241241703207307,
36031108831420416,
37541725317126229,
50138477550969719,
50320613324698404,
39952610422784814,
38054106400555109,
36028868838215680,
37647278491920475]

def boundaryWords1_1 : List Nat := [
43048878114955741,
36029785872463872,
37735239805925472,
39037902646502571,
39735843836919981,
36029262523998208,
37840792207366245,
38791663581247657,
37033003762843733,
36029983751360512,
37928753138571371,
58019965877508283,
37963942779639014,
50191460267938603,
36700659222839318,
36030490054199296,
38051899358247026,
37490984761689957,
38104678676015104,
40716934710297471,
38210230450116608,
46180562108621375,
37511463207698548,
45990821400672256,
46166829203313208,
36030397142007808,
38315781687412865,
40128901649212643,
43139493888262201,
43315502814904726,
37475454231249312,
36029510843641856,
38421335236892807,
40269690677155277,
40261771335827573,
36030829524441088,
38509295285606540,
40058627394300123,
65386874771865625,
65562888956561030,
37020359542703760,
36029780436748288,
38614848741140626,
45828915956265617,
40158262674325692,
36029528157763584,
62359546964643992,
36041722583508442,
38737994646304921,
44653162108232162,
38755587937235436,
39706903932502769,
39693615961735285,
36030310932344832,
38843546946779295,
38792153207519449,
38124200573010003,
41414669050916864,
36030724255856640,
39001877367965864,
50367888934062243,
36029545069238272,
39072245920815276,
48995732782559633,
69348578509717618,
36030173157885952,
39195391482607795,
40094146773434773,
43421106513641705,
43597115297710502,
60317851457683888,
60493864266057062,
38776589017679216,
36031040078596096,
39318536794171578]

def boundaryWords1_2 : List Nat := [
45723706437555851,
39371314662074368,
45635771277111855,
45814813599805988,
45899662658470446,
39138225301749874,
36029716943474688,
39476866115582147,
53429161234245669,
36986549786640652,
36030864907718656,
39617603010042059,
62366060464255311,
37548709508022440,
36030812889974784,
39740748923099346,
39848122457212263,
36435247847440443,
36029537418915840,
39828710036355287,
36037207475094487,
39881486770997466,
41783331641558769,
40787200803078182,
53312745952964608,
53488753756263384,
36030624272152576,
39987039712200928,
65603203085193707,
40039822479792128,
38123788537169377,
40092594323533824,
36033513866134057,
40198145794021612,
50262919933411735,
36489811225215030,
36029785738545152,
40303698899667186,
59709975379220195,
59895437740094788,
44527927415178574,
36490361006194850,
36029167154214912,
40409251714656504,
36037259153114075,
40728075358349563,
40479621456204768,
40798478460774651,
36037585604182289,
40602765694589187,
53946374040822770,
40708322803839996,
40725910923204461,
43261487586006315,
59191402155737242,
59367414334833958,
39905512946402608,
36030138848673792,
40849056894236945,
40866648344446827,
62957973490607602,
40884246812816892,
39461652709918345,
36224124707667979,
36029802717165568,
40972201525135640,
53517852308747047,
53699963118367716,
40833894762644462,
39144118378561655,
36030779721574400,
41077755381238046,
36032363049781123,
41236084635801895,
41854361810253987]

def boundaryWords1_3 : List Nat := [
41766616878284870,
37526701223866698,
40540103075954805,
36029029774092288,
41359230062397742,
59868820449678669,
37333600772817050,
36029579630579712,
36029509458995507,
53746782657517876,
38078159144353892,
36029675671762944,
41570335917889849,
37526864432489469,
36189077946499173,
36030744606932992,
41693481580423489,
39743522823324057,
36786971774812167,
36030210747541504,
41781442746198342,
67182160732694242,
41799041494251244,
62824522453620213,
57818524705357986,
46393437870027994,
39909756629942460,
36029400777123840,
41922180068403534,
40376953190262085,
37616330014195961,
41992553931378688,
39879107776873839,
36029270577555456,
42062916926318934,
51987864699265933,
36040197313396806,
42168470664210780,
62402516146504693,
40052624514351274,
36030588889274368,
42309207793756516,
61681279468725451,
61866725119735220,
60397058480014782,
40054136368005272,
36030087149864960,
42414761378589034,
43297496591618537,
46237231437840472,
46413240125768262,
39914309437882960,
36030711430084608,
42520314402306416,
46217851014939871,
39623213755400198,
36030455678214144,
59939790491650421,
42643460780177408,
44634614400264245,
40194942651334824,
36030556400244736,
42731420634773884,
65287892356024561,
36030539144890368,
65175671792701826,
36043097644459642,
42872158533192067,
59201056114030759,
57536912545546402,
61875085575091402,
40016495413035210,
36030056934166528,
42995302936693131,
39568236618232231]

def boundaryWords1_4 : List Nat := [
63415588931764283,
63591601576920598,
39768950703130144,
36028884676542464,
43100856800340369,
42207116064436817,
39848149921038442,
36030486296700928,
43188817556150678,
59869722392860293,
38784836302799052,
36029802079901696,
43294369943726492,
36142074222871439,
51904683539494912,
52080691342234504,
36029814461497344,
43435107647543716,
61945712015234685,
43523074041921536,
60151351988376925,
60036240069623962,
60212251783251286,
40752412444591456,
54157583401711616,
54333591204680712,
36029437016113152,
43663805797865905,
69510463683364145,
47625801423734636,
38741663408979976,
47680496297949184,
47856504100147864,
36030485759901696,
43804543758469561,
63652343039902449,
63838012499375652,
40764917589050926,
39773503565594711,
36030104405407744,
43927688599411136,
57829380998607429,
42048229935677656,
65429222550335834,
38679506705187014,
36030902573086720,
44068427033958856,
40712252697142637,
67109729389200886,
63030455375976162,
39111372359862000,
37897822686675047,
36030965563160576,
44209163565046224,
65323789692486549,
39032072039301342,
36030362833297408,
44297125344029141,
53924096085886463,
36043788434538552,
44385086375094746,
66618935767082690,
44473053638719180,
41785573614368215,
38995616432390278,
37014182164379648,
38122602196058112,
36029814058993664,
36029260975788522,
44684152725256683,
50229925994837223,
39911818893721830,
36029005950842880,
44807298485107185,
60292725131974373]

def boundaryWords1_5 : List Nat := [
38644305358749924,
36030224991762432,
44912851855419896,
63388992825020903,
39455057766252722,
36030366927020032,
45000812632439293,
40800668894037551,
36787110002294887,
36029159235913728,
45088773740837378,
40097024401831375,
36681419468046373,
36029115480944640,
52394013988059657,
52573513187144612,
39604503323706286,
37334288886136907,
36029436613650432,
45299879351409166,
45335063721750404,
53502390426986779,
38038440213741840,
45405436069847040,
52256699143988114,
45423028260893596,
61700417843102625,
38194570898440354,
36030709761105920,
45563762888686109,
54135820793166083,
40472982350463002,
36030676919715840,
45757276516588071,
47767543934707149,
37019674071793866,
36029159571546112,
45898014263675437,
67119017303226089,
38962219093852374,
36030108365070336,
45985975161731637,
56985961091175749,
39244106408394886,
36029149907896320,
46073936083995194,
53643488692159067,
36389207307976756,
36029110447894528,
46161896223185471,
47451082154395081,
36042277063229640,
46285042324224582,
63530400328635949,
40470113484275916,
36029143733915648,
46373002715912779,
39758411650302623,
52201084055269493,
37021873246044200,
37523092952745984,
36030504768802816,
46513740793420371,
59238018602678493,
40402579473039510,
36031001407961088,
58522559689757272,
36029832111507456,
46636886020823642,
36720080595748591,
36720089185368151,
55227111853766727,
36029523192649728,
46812807485880932,
55209554027455569]

def boundaryWords1_6 : List Nat := [
55389638015202372,
55367892293813326,
37340474024919322,
36031241112471552,
36029140657988204,
47059097832831602,
62088219030009287,
37477655334879446,
36030778984083456,
47147059430865527,
61912340119208361,
38996871187792080,
36030073854482432,
47235020354329212,
62967914231649821,
38608829520281868,
36031037797834752,
47393349953460869,
47803544350668329,
37404108402983000,
36028909238900736,
47516495196859020,
42948143952118569,
36775703185719448,
36029299166584832,
47674824761629333,
39957558223549529,
69892718565785707,
38644168616050756,
36031017531009024,
47850747125013151,
60083096368162035,
39843632747905240,
36030625355208704,
47938707081996964,
54312902295323665,
40682010385055850,
36031069028696064,
48026668784855721,
56248085709468763,
69399896934842652,
38635922371117063,
37559652243054592,
36030552173037568,
48343327797877434,
62862902280968377,
36717154371895460,
36031053996357632,
48431288744852160,
46572580953485671,
46518845287956520,
46694852608574038,
39058890825925216,
36029005682845696,
48554434289142470,
50425329826714421,
50602225807504180,
52413272621187902,
36033189482856458,
48677578973919950,
44934774591037938,
48695173119472124,
44919044314595841,
37384592373579944,
36029389881120768,
48783132331277012,
46396830892188653,
38143444400472150,
36031000007333888,
48923869683931868,
48941461869248392,
61737294432216691,
38679370453221570,
36030297243322368,
49029423238609634]

def boundaryWords1_7 : List Nat := [
54207881754694673,
40787615300976698,
36028887227379712,
49117384446212839,
66487270563563127,
40054687751209170,
36030711296649216,
49240529931791086,
61966147469714421,
36439894109104291,
62406020840011815,
38960450401992940,
36030741713772544,
49609964948773630,
42280663084353773,
37967093236236302,
42400245049997312,
40686254219592046,
36030246542657536,
49733110116694794,
49423150748123737,
39764846316617788,
49370171195289600,
49546178996982520,
36030693428983808,
49838663988144912,
46502899404440321,
36246391953031176,
36030710231377920,
52660241830181658,
37315048573501562,
50225694643906560,
63004558892294647,
40723551854002442,
36698306010238976,
36028884945819648,
50331244443155244,
55545523548996707,
36143862615375894,
36029420239685632,
50436798179109682,
55492798531036269,
55671250498008148,
46468015681897566,
41115407544746176,
36030604006504448,
36029682147244856,
50577535382391610,
52132759715951527,
39447207920795890,
36029401717667840,
50735865165257536,
50788641542420519,
66523270979323233,
40399711454101730,
36030879689756672,
50911786523929419,
60014222272509369,
40824999145111698,
58733769050982400,
37420739355215118,
36031104538023936,
51034932842257236,
58677276262655581,
40687079184662792,
37841127220117504,
36030212032110592,
51386776134990695,
61738488433026339,
39279171813245092,
36030521546598400,
51527513833290606,
62995247568201996,
36041998610724590,
51773804427852668]

def boundaryWords1_8 : List Nat := [
49459331552372921,
37279314894389324,
36029125883621376,
52090463259618191,
63779525611387147,
38326393611747512,
36030249420234752,
52196016976944022,
57891028604952788,
36041515317736908,
52407123251637148,
50937410187514679,
36030793413115904,
52530267714894761,
50726338314658291,
50743032500191244,
50919039850660678,
37651654358598480,
36030827789643776,
52635821358963631,
44850599715645461,
39843908766662820,
38087177503873024,
40123030109683750,
36030833821067264,
56004097208744886,
36030190683275264,
52829335054379962,
44956247321305597,
40964311161503820,
55847258299428864,
56023266101515368,
36029039640442880,
52934887929654208,
51922804534740065,
38194435242065958,
36029846809094144,
53040441724042182,
37004708078290481,
36441792484456519,
52204408360089655,
39491068755968246,
36030793346101248,
53357100786125783,
44622262074590105,
65328273638414505,
40089924686315728,
36031034719932416,
68072749154237413,
40266602494558444,
36030763130374144,
67991796620760042,
36044472705410842,
53691352901786603,
36038086953534523,
54984231455144942,
53779317248720896,
54931480664839233,
55108025532396596,
55160187675345982,
37903459999023390,
36031275758233600,
53884867022339062,
56145393041852695,
40964448852115498,
36031155440439296,
56164072342918139,
36038697449415802,
54008011353996284,
54025603703226250,
70008104363934717,
46258661793808264,
40613790592532660,
36031072175792128,
59813433275510086]

def boundaryWords1_9 : List Nat := [
55585337895863397,
38145096293548070,
36029832582813696,
59901393737665868,
64874055077316201,
36541355526193432,
36030350076051456,
59989355572436305,
64944466771169867,
40999376981590202,
36031226282944512,
60077316141972822,
64786180046648945,
64964462430598756,
50765216361973358,
39870453442937060,
36030810602264576,
60182868979780956,
60306014284671005,
46015429205928169,
36671527491469348,
36029246084954112,
60393974910831976,
55268962014896693,
39120337492770836,
36996570666762481,
40399438899839047,
36029682720415744,
60657858178432375,
65191083793364313,
39808434249400534,
36031051841918976,
60745819512388988,
64628176789714313,
40653563575140614,
36029407825756160,
36028857765860738,
60868964092865923,
42004762975032115,
38326670620360834,
36031123757500416,
61185624198090131,
61220807942260777,
57204506207052987,
39416939524653186,
57325706638317568,
39276133325210814,
36031072377307136,
61414322466250145,
62148004974764517,
55762050030688429,
37983863607132278,
36028927024379904,
61555059205524906,
46508620300789939,
36037040860561586,
61625428738878894,
52806657264554931,
52714321578295544,
52890327230301110,
36529536191431616,
36029453862541312,
61748573202398644,
61783758214602162,
64769446854001601,
40827887967797440,
36030332820910080,
61924495961796031,
64647648387442258,
61959686096877148,
40633062090335165,
39482549638004759,
36031275692083200,
62118010082766282,
58612353537190163]

def boundaryWords1_10 : List Nat := [
37666500064051330,
36030780319641600,
62417076648328663,
40685295191983503,
36030177388460032,
62505037673033184,
68041919875802507,
40579724916818188,
36030057070665728,
60951484550616549,
36041035053032842,
17592565886479]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5 ++ boundaryWords1_6 ++ boundaryWords1_7 ++ boundaryWords1_8 ++ boundaryWords1_9 ++ boundaryWords1_10

noncomputable def boundary1 := decodeF (unpack 11 boundaryWords1)
def boundaryWords2_0 : List Nat := [
36063981879429121,
51798992941555780,
36099165918337024,
41412048898433343,
36134351469662518,
36036399140438905,
38896400654243848,
38087675533590693,
36029390441699328,
36275088265623564,
48959182610770155,
37244539118813406,
51623071055908864,
51799078859428728,
36029522319022080,
62077934481838101,
36041585077413322,
36433417394792470,
38755792014485573,
36035042006270021,
48730587272747034,
48912550910669524,
41570576142631646,
36137674561552452,
36028988702912512,
47434085375938591,
36034434760467082,
36609339512809504,
38615140425380489,
36032843024957589,
44455771962775588,
44265943156654254,
44441952746127830,
37244401776329184,
36030194775048192,
36767669256812585,
42819750199347365,
42998688771748228,
39741126232277390,
36139873651917013,
36030524430577664,
62223974356596783,
36419166802018480,
36926001564979200,
36035076479255253,
36978775781431349,
62188850113652913,
40434497396670688,
49088558711031808,
49264566514176744,
37066737962831872,
36032877489553881,
37154697850054717,
40022781596878983,
38089015798268133,
36029424667334656,
37242657958209604,
39776533942233275,
36034423723917339,
57114497275727946,
36029528090499072,
37383396192966732,
62083494565819021,
37436178106054656,
44491334291375271,
38741387037900976,
37506543796787200,
40726640837814539,
50179804091121735,
50355814885049126,
37807523733963568,
36029785939560448,
37629685984073818,
44421060036307117,
36032224792936620]

def boundaryWords2_1 : List Nat := [
37717647362066527,
57052292566058159,
39073714494505132,
36030607100418048,
37805608036747364,
36698176261992771,
36029270174414848,
37875976910465128,
41571246156138665,
36141248301498506,
36029442048614400,
58240947206951021,
36030810465464320,
38016714135906415,
39952833759815875,
37490984761688289,
38104678676015104,
40716934710297471,
38157453917143040,
36033650843714103,
46145369147545723,
38074447516663908,
36029520977063936,
46026022961909887,
36033747229991482,
38298189800003712,
58037738452261025,
37033553627709668,
43174696572952576,
43350704375255448,
36029503394555904,
38403742483507334,
62154361526473451,
38089153535017178,
36030863900954624,
38491704057616523,
39882696943485331,
36470569360687325,
65422082712041472,
65598090516911752,
36029281180352512,
38597256661633169,
47588125970712749,
39340913209639030,
36030813359616000,
38702809654716567,
62394748524996050,
38720407795070428,
44509553542776455,
44688363668582884,
49277044551287278,
38088878736802016,
36030586481338368,
38843547525286046,
38792153207519449,
38124200573010003,
38984292231354368,
38897775043592937,
36035798528688137,
39054653383862443,
43084749681808891,
38040637739630710,
36030173157885952,
39195391482607795,
40094146773434773,
60317851457683689,
60493864266057062,
38776589017679216,
36031040078596096,
39318536794171578,
45723706437555851,
39371314662074368,
45635771277111855,
45814813599805988,
45899662658470446]

def boundaryWords2_2 : List Nat := [
39138225301749874,
36029716943474688,
39494458301626563,
51951426196759517,
40263833188565046,
36028874878244864,
39635195586574540,
50333030979814873,
40157300849115222,
36030125686820864,
39758341436291283,
39777762302613721,
37545136120397847,
36030500540168192,
53253411174267096,
36030862030458880,
39916671077943515,
53235861936436191,
53418350635561940,
61979186991924190,
39523672976785620,
36030259367708672,
65568027306133730,
40057413936029696,
45794435958814897,
40110186501191680,
38891539740492325,
36029142323914752,
40268514083817710,
43085342387181777,
39738301162193056,
59789833056788480,
59965840860796232,
36030190614718464,
40391659338709239,
53394423538696941,
40444439848013824,
53482540144526293,
40446608970232130,
36041932094308605,
40798478463383807,
36037516880511249,
53957459393378562,
53840766220369992,
54016777161524214,
69435096712610816,
38749359273148470,
36030121593298944,
59261809653780749,
36040210016462122,
40866649105459471,
62957973490607602,
40884246812816892,
39461652709918345,
36224124707667979,
36029802717165568,
40989793711180056,
53664761558016994,
41007389899453420,
39109869118404881,
40086898068160689,
41095354665990144,
36043976645542303,
40710818181368098,
49102299511198700,
41218498173151232,
38898865965110435,
37263094556131335,
41837020083474432,
38087814184698190,
36030999805124608,
41359229504071981,
59868820449678669,
37333600772817050,
36029579630579712]

def boundaryWords2_3 : List Nat := [
36029509458995507,
53746782657517876,
38078159144353892,
36029675671762944,
47483998785222968,
38704528601645126,
53993124800184389,
36189077946499340,
36030744606932992,
41693481580423489,
39743522823324057,
36786971774812167,
36030210747541504,
41781442746198342,
67182160732694242,
41799041494251244,
62824522453620213,
39341188855103650,
36029400777123840,
41939772254447950,
44704639547328759,
36040764215525466,
67187479084235091,
36998645014331610,
36028989777293312,
42080510077069655,
59376600017417099,
42150883303806976,
53852679369479469,
39032346439057432,
36030761778483200,
42326799979800932,
61831523559384498,
42344397985936828,
65358063531771241,
38670985104195812,
36030487647178752,
42432352983402859,
46200215878943133,
46378038565417540,
67222886792987214,
39949510994034908,
36030298106593280,
42555498067794290,
39392100009534093,
36040489484419265,
44634614402808182,
40194942651334824,
36030556400244736,
42731420634773884,
37245939211290865,
65287892357833706,
42801795596812288,
65059219707418235,
65246074913404532,
54064112022587006,
38890045737795856,
36030538347986944,
42960119271205257,
39568236618224995,
40187538224185403,
36029813119291392,
43171224998312339,
65393651630872195,
39629244048867554,
36030142741270528,
43294370346060187,
36142074222871439,
51904683539494912,
52080691342234504,
36029814461497344,
65525212287095202,
59827783432103242,
43399929987216742,
37303364685399013]

def boundaryWords2_4 : List Nat := [
36030676592306176,
61769798747294118,
43505481855877120,
39875689343616345,
36030125620156416,
60106647102198188,
36040622534747482,
54275587621009837,
54122379353260300,
54298389644329990,
37339511180493840,
36028869979768832,
43681398622095794,
43716582492039023,
47608226417492627,
47786100979446420,
39146402111357598,
38146329418924153,
36030625488957440,
43927688599411136,
41978829962523205,
44033243137888598,
60433076073244915,
38785111377838316,
67144891302301696,
67182109192603124,
63065656944719354,
36029682517170176,
44138795231050188,
36037380301390825,
44191572402432463,
52164825941296019,
39948566516465688,
36030263461844992,
44279533038352852,
63036839866832501,
37022697376448784,
44349908337999872,
40160325617583815,
66548532643813376,
66724540448134856,
36029949442721792,
44596192329939429,
44613784043573102,
44631376493885447,
40096809653351217,
38396932380426281,
36030776089733120,
44736930036734446,
67083291764769429,
37843122197102850,
36029159235913728,
45194326680959491,
52432705240957871,
52608714747495334,
37338686936843184,
51587923632488448,
41045003211899776,
36031137647202304,
45387840473729555,
52151092871431071,
52327102264689558,
40540378935329696,
45493395154585600,
39991668854035891,
39946092925681787,
36030913931438080,
45581354070972958,
58463507150066693,
39878833758798076,
36030056666052608,
45792461122230826,
47873122820539033,
38714433844805840,
36030520673544192]

def boundaryWords2_5 : List Nat := [
46003567322606134,
46641790056674471,
36207633278959688,
36030965630519296,
46373002715912779,
36740381085270687,
36029281919465472,
36029526655650385,
46496148549253714,
39921789736232275,
38678957553352791,
36030932654927872,
46584109721975383,
36039780301518066,
46619293523118681,
67260106978760307,
37559654745637136,
37278179773120631,
36038222723154039,
55262287637920352,
46777627269337088,
55438235266098253,
38078985048948836,
55284033333178368,
55460041135903816,
36031223991318528,
46883176121096808,
62369711186830397,
39517747628998886,
36030589896476672,
47199835864812154,
61701259656471845,
38608829520281796,
36031037797834752,
47463718318303881,
38338965438361963,
38926605598326797,
36029161719240704,
47657232239512212,
55614586623382699,
37913079266148406,
37241600787927040,
36030074055876608,
47815562752957085,
47430529192207233,
40576268256673957,
36030898278563840,
47885931321670305,
66521853640230601,
36494211100442836,
36031137848829952,
47973891789847206,
53925891382199305,
39734884205330696,
36029402992431104,
48149814397102763,
48167405422856043,
58042617535177109,
37068328069496962,
36030212165986304,
48448880559995585,
46484628613186135,
46659651048223316,
46537422352351838,
39411730987614232,
36028886824673280,
38409909709044429,
44829170844303405,
45005177711739382,
39129431419126272,
36030242247575552,
48765540038367954,
46396830891848799,
40540517200560214,
36029399972634624]

def boundaryWords2_6 : List Nat := [
36029398481912541,
48976646840228574,
59415143054095703,
39102476279873710,
36029849358768128,
49064607123262180,
54102345818600463,
40265897041985546,
36030659387932672,
49152568692447977,
62010005481005232,
62992763757516522,
66487296333256140,
39949237718352100,
36031241246961664,
49275714203003631,
49293306190175682,
49469227656099863,
49176739884503843,
37596540629418056,
36028918768609280,
49662741665512198,
36031942454096226,
49996992907361034,
38183164539044447,
36028884945819648,
50331244443155244,
55545523548996707,
36143862615375894,
36029420239685632,
50436798179109682,
55492798531036269,
55671250498008148,
46468015681897566,
41115407544746176,
36030604006504448,
50577535382391610,
42984831562789799,
37267219964493986,
37841539671138304,
46375977271044096,
49160371346854810,
38931972067832552,
42121298269843456,
47471504239612460,
50788641202614390,
66523270979323233,
40399711454101730,
36030879689756672,
50911786523929419,
60014222272509369,
40824999145111698,
58733769050982400,
37420739355215118,
36031104538023936,
51034932842257236,
58677276262655581,
40687079184662792,
36030212032110592,
51404368312343401,
40751070611580341,
67250502273940197,
52090469323605502,
44815355213936907,
37651654358597644,
36030207871518720,
55687463630502839,
37370162264932438,
36031206937978880,
55882459860112318,
36038559943320682,
52934887929654208,
52204408360469601,
40399574619128054,
36030590710898688]

def boundaryWords2_7 : List Nat := [
38931972546081758,
36030779991457792,
53568207597874146,
36044409116034847,
53620984056966119,
67932028842510113,
67921390115750116,
68097401301813014,
40618325968946976,
53708948538089472,
36038069777859641,
54949055672986607,
36029780841170944,
55037622411695090,
36038147425035322,
53832090497711091,
56321289132135551,
40928972409667872,
36031211962873856,
53920050404637688,
56075041477543033,
56093668729159954,
56269677023970422,
36857755755086976,
37542205562286080,
36029557217687552,
36029140116986880,
54131157214833665,
36762360253785347,
57345235105335385,
38326120906490044,
36030451385421824,
57396109758535067,
36030382632394752,
61379138219982240,
44573402526603035,
39084998724157604,
38114310349652187,
36029751641321472,
61537466846846375,
39190262316122713,
39165323236081845,
61607839552858112,
52701095558357909,
40399851472552178,
52749520989947904,
52925528790651832,
36029041520513024,
61713388964535731,
61690762756187063,
52947463472294051,
36042761815720192,
61871719126863292,
64523173429282399,
40581511472218290,
64577245266444288,
64753253068494424,
36030965699448832,
62065232461704647,
56043834244997781,
40893910259597600,
36031177587316736,
58612353537654222,
37666500064051330,
36030780319641600,
62417076648328663,
36040975251932559,
62469853753916894,
61040212650034577,
40755698308481180,
36031106753957888,
62557814658969059,
60846741553190275,
61021887671317892,
56255541775467918]

def boundaryWords2_8 : List Nat := [
4194394]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1 ++ boundaryWords2_2 ++ boundaryWords2_3 ++ boundaryWords2_4 ++ boundaryWords2_5 ++ boundaryWords2_6 ++ boundaryWords2_7 ++ boundaryWords2_8

noncomputable def boundary2 := decodeF (unpack 11 boundaryWords2)
def boundaryWords3_0 : List Nat := [
36063981879429121,
51798992941555780,
36099165918337024,
41412048898433343,
36134351469662518,
36036399140438905,
39037155322468360,
62007525272191045,
62183539162891718,
37806200611407312,
36030194775048192,
36855630656870444,
39032207741813047,
36030727401355264,
37207473656182848,
39319128514906251,
36505615991832765,
36029528090499072,
62048318786521166,
36031108831420416,
50250210203996247,
36035809821418282,
37805608292288607,
36698176261992771,
36029983751360512,
37928753138571371,
50191460267612347,
36033685195063318,
45969430107240569,
38210230450116608,
46180562108621375,
37511463207698548,
45990821400672256,
46166829203313208,
36030397142007808,
38632441044764809,
39988430448747053,
36188527561539703,
39054656437309440,
40586762342716923,
40751999150457093,
36029539163734016,
53253411174267096,
36030862030458880,
39916671077943515,
53235861936436191,
53418350635561940,
61979186991924190,
36985725320691924,
36030608300283904,
53359247758383353,
40462032017283072,
36031598690238731,
62894255545239806,
40567585276168192,
37304188643836927,
53875970918588416,
54051978721874936,
36029263329673216,
41112939285481755,
36043993829607143,
39919298657790246,
37828277951266907,
36031103404464128,
67029037740878141,
67217362293044964,
67222886795413230,
40822677929197788,
36028869979768832,
62854481956065738,
62960053245130232,
36041998610724590,
44420270906145238,
38388960874989045,
38122602196058112]

def boundaryWords3_1 : List Nat := [
36031020626057216,
45335063869028863,
53502390426986779,
36044012087410960,
46654478534277723,
46672070075136039,
46707254447192103,
36038205547480137,
55227111855762017,
36029523192649728,
46812807485880932,
55209554027455569,
55389638015202372,
55367892293813326,
37340474024919322,
36031241112471552,
48114629060250262,
37832815168979121,
36031034652325888,
36029819384806130,
37002887013415669,
36029145344991232,
50401613053106989,
55967778963866731,
37267219964494108,
36029025144690688,
38043171043576668,
55953017590150238,
56093598070068284,
36029821672932450,
63076929093225488,
38105139569969152,
36029574935508992]

def boundaryWords3 : List Nat := boundaryWords3_0 ++ boundaryWords3_1

noncomputable def boundary3 := decodeF (unpack 11 boundaryWords3)
def segment0_0 : List Nat := [
38370791146466346,
40620358824451110,
36031387070969993,
41403600865618182,
58292061254203392,
36031392429715746,
54819807400897578,
54949589528176941,
54871171824353589,
38441168480619572,
40637951094402096,
36031558911625357,
41412044813273351,
54940398351143222,
41614772669620533,
41755573498809398,
55125596564889600,
55047128048730441,
38511545814772798,
40655543364353082,
41766616876308625,
41755568973181258,
55154368253152317,
36031730773262673,
42107503160600836,
55301604341458944,
55223084273107293,
38581923148926024,
42118632566559812,
55277582303625566,
42248254727010649,
40602766890136649,
36031902613917829,
42459432822786309,
55477612118028288,
55399040497484145,
42470648169829126,
42389052378476544,
55488929105407056,
38370791148268631,
40620362515530835,
36038946402246793,
56885111320504582,
44570542686615552,
36038955264947346,
55619015105883223,
55741628138312861,
55662820196353189,
38441168482421857,
40637954785481821,
36039118242902157,
56893761426589959,
55732050415932582,
57096286626843813,
57237083955498083,
55917631483944960,
55838776420730041,
38511545816575083,
40655547055432807,
57255304506851473,
57237079241127098,
55953575958137962,
36039290104540353,
57589013615487236,
56093639260514304,
56014732645106893,
38581923150728309,
57607319118951537,
56076790006809806,
57729768684233929,
40602770581216374,
36039461945194629,
57940943277672709,
56269647037083648,
56190688869483745]

def segment0_1 : List Nat := [
57959334724145481,
57870566335698944,
56288136810392701,
38370791148432516,
40620362851167360,
36039633785849993,
58292872939858182,
37938675094927360,
36039642795422946,
56411350861556868,
56533663393004781,
56454468568351989,
38441168482585742,
40637955121118346,
36039805626505357,
58305654804482311,
56523699123639542,
58504048393090293,
58644845575015568,
56709666403000320,
56630424792728841,
38511545816738968,
40655547391069332,
58663364127402129,
58644840671900938,
56745911713811607,
36081879180694801,
45676719778355200,
56805465744474115,
36086280861850863,
45669316930116766,
36033496504137731,
48748167243504164,
39838888290754560,
56893157735924691,
36086280863456239,
36029097950129315,
36648629775309988,
58275533889925120,
56963801064407335,
36648629520218146,
44437864259640487,
36035042004516899,
53323767740439006,
53719200523284480,
57051761994630199,
36648629523126420,
36045049196543148,
36399732599368877,
57139880567768934,
51663497863602725,
36029372698629588,
38897165417519252,
69366134952239155,
37531735222692014,
51564398124563319,
40117873012111559,
40446443484707055,
38652052483332151,
51808996101150173,
38668346557456401,
70477295605377261,
38702020494809848,
40252648725347806,
36152019850561630,
69296892139411492,
39595244710730046,
41721394601996419,
37114728946145575,
69332214164559970,
48116682802804752,
62435949158090209,
48148516385310792,
38970025142413163,
44456342517333170]

def segment0_2 : List Nat := [
41923924489487831,
37138257804931369,
36981059368474665,
39627833915820134,
39143069703024089,
39575126144419976,
62383193801772511,
37736700830900320,
36031426839292069,
36504658675641523,
57227416900213051,
37207782751183016,
70423538712223744,
38914354300784701,
41431359092522853,
37295890373392403,
51775522585590649,
36998524304078933,
36399735522755451,
36036382763493447,
37506699006872449,
42202882690459965,
40269321788391332,
43647597095123081,
43366255390821681,
37851607488489622,
56774130273026205,
36256198618310976,
62333230435278886,
38474191819328249,
62260765730093459,
49435409329498501,
38757357124001071,
44546946650167562,
59147237863089447,
41641960807506469,
40057958003968226,
38308250143992497,
58090330956704995,
37139098351448754,
43190844202946601,
36739923894389057,
43104396606818156,
37105434997293123,
43333703833061474,
40184084508760270,
43137173444989335,
38079850812066278,
38632440834629639,
36927399077736291,
39123707573774500,
41500131375605765,
36256198617573541,
50405805405452326,
51253022432606899,
69442269882898441,
37278023348373576,
51564401823755125,
40117873012111559,
40446440590121199,
37948365041555511,
51808996101149483,
37841513813368849,
37808331813073053,
38460067682267485,
38037329499845867,
39127092331612288,
38994640443296161,
40198635174082662,
36437625749916457,
37137451971061870,
58111209132478599,
37552462891661804,
40011186141661986,
37207782752090176]

def segment0_3 : List Nat := [
44315016635392000,
36474846654142499,
36927399077735123,
39123707573774500,
41500131375605765,
37311729780238501,
51598491642065785,
46943538111035477,
36368393478302425,
39533673339857519,
40446440925184255,
41235286207486007,
61977607327584419,
42854891675068514,
62053018380765351,
36962184373095027,
37242736109291697,
36859761857308970,
62188844615022033,
36106836650874907,
37788045151340862,
37560820611678507,
44455763854409951,
38351681445361678,
44367814107308509,
48239237330817050,
39917873451436250,
36393381683685928,
36663118415318200,
40161612740427843,
36927399077736355,
39635238845622436,
36962601522993459,
39549425497655368,
40446440891394943,
39106115385677879,
51564401815336981,
36353118662559744,
70477295605377108,
37683443235889502,
40199438899366129,
38510712764979338,
58037736125962469,
37941605959637345,
40111714155605222,
36169740902414516,
43350862224229582,
43280459103528138,
39183478339665987,
43119644760711573,
51300593620422717,
43615281888987807,
45759020787366371,
43544414911885979,
45778382718032139,
47678588274875033,
47112218814493168,
38404283942590662,
49472880525793603,
43475064260508823,
45732555707945445,
38615132658317460,
40236930750798124,
36169873180961189,
38632440834629748,
41500133187309411,
38914354300784701,
41431359092522853,
39537278795753637,
51633799939113215,
36317925858597097,
51598491642066791,
36335569354856646,
37808331171074940,
37878673810520067]

def segment0_4 : List Nat := [
49176731600425098,
42202882694256874,
40269321788391332,
47148854904584329,
47873119394403775,
44502056345864320,
43366252244724895,
37341434093201558,
39638247726936285,
48283499851799735,
57052284701561501,
44519615979907175,
43297120434289819,
40227705413138664,
38827481198438607,
44748331153062446,
60466131127255471,
39665407598418189,
59305549896255643,
47025349444065717,
61773643987273943,
57286541225933279,
37021444378597401,
37420581716838504,
61806792535909543,
39733937205856460,
40040928781755751,
41652568711436352,
38880756043427285,
51379380861347848,
57104869095066915,
57310275571360012,
38637887310461070,
43770264034878075,
36506363639171193,
44778583555013375,
43437166122781091,
38978581322743864,
37068549110051032,
42981362881574923,
38069822093109671,
38632440834629686,
37753363437672291,
39123691010889891,
41500131375605765,
39537278795753637,
51633799939113215,
36317925858597097,
51598491642066791,
36335569354856646,
37808331171074940,
42220457704632669,
43085334472556658,
37773834409273447,
42837213566826889,
43805909796472894,
42978406941749647,
36783982264465519,
51844584687225220,
36029372695687284,
38897165417519252,
36118269127893043,
38934179266271437,
69366130740969525,
37531735222692014,
40516517561250679,
36998524304095432,
51808996101149563,
38668346557456401,
70477295605377261,
42220457703200906,
58248905825120370,
51405803768329402,
38335114829035528,
48292501941196968]

def segment0_5 : List Nat := [
62296677226601699,
39173058982260844,
57967800170555624,
63697085940174907,
63591756288054824,
40216579366977603,
39602328060678351,
42996894765476476,
63497716537661641,
43026427707177836,
39307547320901146,
40751062306906990,
67250502273940197,
37207479930029566,
62862894383056920,
40287918698701125,
67154185599446755,
45899862850390718,
62896893353273063,
40864271997852285,
40610323342439922,
49075010060947954,
63030455384367143,
43078868331365168,
37207526669042472,
47340953970888704,
40111026251503644,
60539503824335087,
47271983017720243,
47555970965177999,
47317339213199537,
40165230156567887,
37958277592803513,
65497307223190315,
39658379708885294,
59868817677256859,
37209295914031185,
40058618900815896,
37969478114093104,
65358060726493989,
39776681833554800,
50333025128571277,
37547274243158058,
39513888731644710,
36821759697564140,
59835861847875785,
40878255551236454,
65426651370395273,
44856810836533430,
38615132658157716,
45979955469097072,
67063718533897541,
62889649159751154,
67285703837345516,
49570341948753408,
67029035540584171,
39267995331596615,
67206359791254740,
57047030066275546,
49227186417660396,
49268831433623006,
43351412048921232,
36137720109154704,
38480459214094403,
42837216233349523,
47254665682948157,
39672430248427153,
39148242452380287,
43051877743401119,
38664438836320520,
65497307223191005,
40727242998044747,
38970026639919515,
44862336506706545,
62896898923493863]

def segment0_6 : List Nat := [
48393692391094544,
49075016709539321,
38546335751159864,
39002770061563960,
37422781713303682,
65426651848533159,
36170944617975881,
36468953953904803,
41811842620659956,
47376007757399539,
40343040770746547,
39776526178803738,
43867930050701673,
38392193866157797,
49578277366483007,
43014724900479244,
36559912852285516,
39513888731644550,
43876638760683531,
43277909968329113,
42345149249097870,
40022774002489572,
38698043225070328,
43117178415037659,
38391011852032416,
37858736819486799,
62911088346992697,
62810760196080136,
42401655577055746,
62986733621301516,
63021935181652492,
63057136742003214,
62967905642316304,
45920068836473334,
45113934780616183,
51545329479164178,
39776526434711582,
43863963535965043,
49602793540429541,
51630664089879413,
37989150041931838,
48416851742522232,
63474442031346023,
44521770208674214,
63899052580753836,
43632888569229806,
40216579366977603,
38827481600741583,
47219172229085679,
43544414911886877,
44877898817378347,
44563113550773797,
43052254601482421,
39181638198870026,
44914423961622804,
63424183787595283,
43026426406943227,
39307547320901146,
39733661863895918,
67101070749869796,
45218603262251782,
49765929918615914,
63021935181719036,
45330668681921038,
67045903015735296,
51630662227608437,
40701164191318078,
48426816075037560,
62841644372066663,
51547322685858673,
37989149006600222,
49648304766262020,
46272433942295773,
46202099424387658,
39340861833609283]

def segment0_7 : List Nat := [
36927399077734947,
51686008417241977,
46436235266615845,
57461132030464190,
57949245735063738,
46519412363296982,
49297447803916692,
46660216985506570,
47610795932869020,
63804490017182290,
46625704247812876,
63910060321957372,
49508657166021390,
49834667604636398,
63056173789053696,
37211048709685776,
62967913070987264,
48309921992871997,
38827477834606113,
40764661914499567,
47767541909807307,
40729580428122318,
49388922975322523,
45911562423647427,
39830146844313319,
37858892058837135,
44634487334391977,
57521993445035204,
43190844136734886,
38339071777618625,
47713773461836184,
51722610782028222,
39255838510045384,
42979420092361598,
49423148697770407,
49752536918313529,
67082831152259829,
51775612546175757,
39329049935915084,
39226411982854543,
39220679383939492,
51839958377703724,
36978849020145171,
44244648549554212,
36457220112562210,
53323770668294871,
37173289316948184,
41500133179076833,
38914354300784701,
41431359092522853,
36101871705925641,
39952602250615102,
46977401402882062,
70423533822638099,
39537278795753637,
51633799939113215,
36317925858597097,
51598491642066791,
36346187763914950,
40534968794909565,
47077405722122328,
39869858053149405,
41381043013573508,
67222879129067867,
57589903603620622,
49207666858818317,
36736616555186229,
44355237376499887,
36683805856017008,
37323558574467546,
51902130953870077,
41854355683041351,
37730816646015073,
44707820027141291,
38566861559753932]

def segment0_8 : List Nat := [
67258073517259745,
42491860378290822,
44741295010643455,
51933073293735120,
49247117660123903,
57728595427261321,
62471580231681003,
44998484945373401,
49849268274169391,
38762054724094736,
47873120804288721,
37713258229303452,
44773464324086959,
39128742467275030,
50262913025804705,
37775449720637472,
50156232976202121,
36526353349351468,
69401707876131203,
46117686188395067,
53364895518577639,
43683451917740940,
47555966124127023,
40676563372800177,
39602324880189675,
37455096393783371,
46502892504635787,
57779087306168756,
42908296617056295,
40960167462976397,
41907146333915943,
39600210409384201,
46253707033149542,
45007727261657117,
47499161678991631,
57798844705497174,
39620781608971247,
40980671900377488,
37637503918662640,
57827805643328259,
43297489803460880,
52078620076862351,
42420335920336975,
43089960392219865,
56893761730828881,
47465128056328486,
36468954541080589,
57917626421582610,
43155176353841667,
37213153503914692,
39427276590738149,
43106090052966593,
39849764034376031,
45046641085995519,
57740382729912663,
46128534544617922,
36504379632736266,
44879342794545599,
63388986269740581,
38733778137455236,
39289356045472232,
36985539176514783,
69296892139411492,
36455021131249698,
36156747127245527,
36526901742344298,
36927399077734787,
39123707573774500,
41500131375605765,
37311729780238501,
51598491642065785,
46943538111035477,
36368393478302425,
39533673339857519,
40235326102716671]

def segment0_9 : List Nat := [
40222739921603117,
47555970965176527,
47317339213199537,
40446438845306191,
39689991459952695,
39602324880190829,
39658379708885294,
59868817677256859,
37787217741764689,
50262914065564041,
36962567025042307,
39987598101633201,
41271861203929224,
44491327383504981,
36865929494104221,
47588209726981585,
36989488258812070,
50403484486784463,
36106836650874907,
37788045151340862,
37560820611678507,
44455763854409951,
36288274713508348,
37494900141028063,
36686006959663236,
39025424533082586,
38493189531161270,
44707818139033821,
41899753342326880,
62122248974786045,
57988066642979181,
38897767003082760,
52118252549511486,
61977608468276435,
37324890947164488,
38391017045118118,
37138962049220687,
39814579464476713,
44876397885380819,
62896898856686055,
42412349137504883,
61995043380546025,
47481637697429657,
36488299271098532,
36785458675989181,
62933280441852117,
36542312103758384,
67082831284892293,
43842032957528468,
47517149006571607,
36559912852613327,
38670720682865286,
36224288814411990,
40129323398686873,
45962688511756851,
60272398557418823,
41905842939371763,
36663123716933780,
36643175531544643,
48818524390496727,
38826421758892057,
57829378613053657,
37431303821674598,
36927399077735591,
39635238845622436,
36962601522993459,
39106115385673800,
51633799896905749,
46959809217140934,
48788483511382489,
39549425496795760,
51703908284189567,
37173809756575978,
37526692922673377,
36865929494071376]

def segment0_10 : List Nat := [
57969417203824081,
36348162313451574,
51791543077446525,
36734684738297859,
38052655263824047,
48208903423326244,
48929265869398099,
48226452710019109,
39073079344083114,
45749949090424972,
62122248974785997,
41739266658996297,
38896392953688228,
37765501568849963,
50218300470240709,
69296892139411492,
38897165417650410,
36118269127893043,
38934179266271437,
40516517586157621,
40135395997645000,
69366130749323515,
39519652245711022,
51808988392993651,
41606241626873873,
70442127612110949,
39848371959337311,
57687819753587505,
44492022024047148,
43366252244724895,
42281008359762070,
47803953224294605,
40806408991860839,
36156745827615149,
43683451917375594,
50296997190058799,
39583828708430118,
36468953953904649,
38322696563573607,
58059817973100777,
36029372695655877,
38815295669475476,
70423532420692615,
38914354300784701,
41431359092522853,
37295890373392403,
51775522585590649,
36998524304078933,
36399735522755451,
48526834855028807,
51721176761761909,
42169338861625362,
38037329499846566,
40257940556843102,
38862241239720145,
40272096597477677,
50334681241268625,
37846402961140067,
43297120434288797,
37893631214643383,
42837216233349923,
40222739919239400,
38827477766740175,
43808110100183535,
50296997190058383,
39658379706521869,
43261480787617947,
37754242731890769,
36468953953904850,
36542312100157717,
43155173341885061,
36559930031675791,
38708421914178184,
36224306665374272,
37032668563267735]

def segment0_11 : List Nat := [
42963753520380400,
43419071651908009,
58020306124312707,
61996688537094290,
62042800667907534,
57758565580817622,
36391345181300958,
39941032129562064,
37207782883534961,
70423538712223744,
38914354300784701,
41431359092522853,
37295890373392403,
51775522585590649,
36998524304078933,
36399735522755451,
48526834855028807,
51721176761761909,
42169338861625362,
38037329499846566,
39853460115916894,
47588204157043505,
39128742467274880,
40199435284089249,
37337604082494230,
57898733761685725,
37617704542562659,
57052290205434029,
41661982772095079,
36985537009400221,
43940395218290847,
62087764472181975,
37893631216269391,
42837216233349923,
43688540026403048,
47555966124127023,
44529527216732337,
40165230156566943,
40768061960739733,
38757358113020107,
37457295672433077,
47412300239567243,
37323228101294360,
39109861266619566,
52191116395444738,
36504378844553428,
37969478114093104,
50478090971216677,
37547291423031338,
39552182669044520,
42996599819289228,
37032669284245563,
42963753520380400,
50515063745329577,
48558024835254593,
40011434906585906,
48149891847071777,
52214735151847829,
69296892139411492,
38914354300784701,
41431359092522853,
37295890373392403,
39002752861903737,
58072814135986380,
36177042811396134,
41624513048132063,
62296677226600675,
36029373369233957,
41026964290610072,
39534080257748617,
45135580324182467,
59797512613929111,
47254665682948157,
39672429778398865,
39154307537599103]

def segment0_12 : List Nat := [
59942089836818591,
39702377812941064,
65497307223190893,
39706896208914734,
59728947638271339,
38538467691735401,
40042899845052034,
42944476318308385,
45143118551205219,
40762427368800323,
37753356223529163,
41353552323041583,
60466137166894413,
40217103842961593,
59942085004312783,
47281897489529390,
65606747981704847,
45107664266535832,
59797507782219975,
43974496044661188,
65462969622392455,
45970057641469158,
59709973781589317,
43172481379606670,
40057958003968226,
39242422498830837,
37211923070672110,
45141551382387943,
36033565395730499,
48889128376474118,
40402465577775104,
58177936947151835,
37211923072277483,
45141557456205036,
36031395044747331,
58267825148091630,
36030020659415335,
37757792954184601,
45170026291709952,
49505635166847081,
38534807357188750,
46179489034414983,
36030577560094818,
40236826585403969,
47553672155105280,
39530486275506431,
37880434730531103,
45159144123583732,
36034563328985193,
49241238435744263,
45376836729845760,
58371777415349151,
37880434731776257,
45159146338497783,
36032642271395945,
45024559820401294,
52734725610303488,
51933072249062143,
37951963116764070,
47534090717324539,
36032224791355501,
43614243693853125,
42102353889732608,
49435410484430127,
38829845843179893,
43998063065119361,
36040747038271647,
60792163449240005,
62410462503774208,
58530570669393295,
39675344513693766,
46197086261846515,
36041451759730895,
63635922729990722,
42755008731680768]

def segment0_13 : List Nat := [
58548575696586367,
39675344515791074,
43188820157745791,
36035938594167023,
51499178572347799,
41968368425416704,
45829699347154289,
40236825590040803,
43188823790127791,
36043788431651055,
67829058083715479,
53561636208556032,
58619218601445151,
40520430869280885,
47551682699911368,
36036899510954239,
60827342285044367,
58909695193413632,
58689725824763665,
37757787643615888,
58723160513255572,
36368683551860793,
47569273367247472,
36035024933081107,
53288881625275024,
53734335921291264,
58740475162526773,
37757787643681347,
58776211961944350,
36930972080326714,
46214675058602605,
36035059288623155,
53359241767000643,
53699143093327872,
58793526275605561,
36930972083234930,
36122402227951764,
36153453499879424,
39635240863400243,
36122401537366138,
47586866953954575,
36037345291939845,
55227107063638673,
59068101128652800,
38100575593748662,
48853924584671232,
36932226421012504,
44244649837083355,
37053172728903714,
63635921077131737,
36971758574012571,
37242737183064241,
36363367199922203,
37788042727006519,
36683822632630312,
39636337963573724,
43753460170381668,
39552230106084547,
51839991361714221,
63712447573001747,
38951032913439617,
48959174956202721,
38493593103949850,
63530398370640091,
47424541394307718,
63741367071792671,
48585582446698893,
52337338379292860,
63762129957163035,
36169744600846938,
41429658264383010,
37035597626251299,
44385594180227541,
42602374875642143,
52622697772404047]

def segment0_14 : List Nat := [
58910730365963538,
46537421342945041,
38479225183578291,
44491326443596179,
39461979240409097,
41623147845294117,
36663619123093507,
37472492142537183,
58984500738649366,
40199136902006139,
43208170423217433,
38792149764613451,
37641344208596250,
46679895379839148,
42258226825980267,
43366251103827151,
43146513152878892,
38392125079696707,
36820797842932293,
46572574071021767,
43878417240312031,
59797507445643416,
41916167411711259,
38615132650186900,
48619198485649684,
39291023014816675,
47609621250136310,
39412589554701223,
45202446766824734,
40307599083363236,
59142778913533215,
40367778093929848,
39804847771862308,
38935170963526234,
36029802930520552,
37035597626251299,
44385594180227541,
36897024763336711,
48783564447204057,
41084205800020019,
63635920893227423,
36173014181660713,
49030189036314787,
41759756147005579,
48995665006693093,
39461979240409097,
41623147845294117,
36277003544109059,
39899596415095519,
38495939312408881,
49171317677764827,
36736616555186229,
44402997412831407,
38458554990104708,
63530392598359275,
37633372167923872,
49207466453665964,
39970915979422059,
44741299447017963,
44994069378074760,
39706898500736559,
40923694598519431,
43366252244723873,
37027508471150864,
37015188704410344,
42962120320604371,
58108523444476329,
38308926893607837,
67614726200361188,
40342499964803999,
38953414088247781,
40356829355659768,
43190844798933175,
46052282406582779,
38706642120089113]

def segment0_15 : List Nat := [
39216617892395019,
39181638064437666,
44914664609814804,
63705632935499283,
48585582446698893,
59198290936615100,
49053356111368407,
36630942990729333,
44350401201424855,
36471238810327099,
48818525489433299,
37477635732187186,
48995665006693103,
39461979240409097,
41623147845294117,
36277003544109059,
39899596415095519,
38495939312408881,
39143072348778715,
36663619123873872,
37472492142537183,
37640227292342405,
49207466453665964,
44969846127286369,
39706898500735471,
43122717853383010,
49136410322532569,
38726775451105784,
36488298559064548,
48257059795515455,
59236245599796423,
38088903886848165,
36660784754851878,
44280023875654099,
36156022788638778,
48853924584671539,
36932226421012504,
47552283323568859,
41752605820025001,
48995665006693093,
39461979240409097,
41623147845294117,
36277003544109059,
39899596415095519,
36967600122943628,
39107775191744689,
37633774914041892,
49207466453665964,
37372787643562154,
69366127235152525,
37893628923430974,
40269684783801123,
38762054724192473,
50228099094470865,
36399633120114846,
47376008152064023,
40815723984529518,
39830146844312295,
40203720113371295,
50279209175675689,
45213928636436555,
43545153303533643,
46059875987184140,
36170983155511899,
38034306387650772,
44315010662473573,
37070799278876729,
48748163565107675,
36914651305789489,
49241236179098325,
46358976254998598,
43614245326742175,
43705338472499780,
63674060084894355,
37178655619553502]

def segment0_16 : List Nat := [
37242738256982241,
36363367199922203,
37788042727006519,
36492507517220951,
39882689276404444,
38398906571254342,
44491326443596523,
36683822632630312,
40199133298172380,
38375682134726794,
38792151174363341,
38581141846714639,
47803538902333529,
37366551196526955,
62118456316856973,
36310728838318726,
36152053357213543,
38437647753156652,
50689870750042353,
38750767132277245,
63601311115172593,
36861274005768748,
38863532003098065,
38811945155791149,
56981771254481543,
41730088171883071,
57034500417543331,
47042693665009684,
37313594442909862,
38827803126352440,
43264219432785975,
40186286305368634,
49104819144116631,
44636950999681669,
50549146927255575,
36545361562389139,
47463975881046661,
39161941616707714,
37352702473989351,
52375607952478316,
40040927478178619,
49962023706368064,
43155177495917363,
38333609208490478,
43437163123945880,
51722334512982727,
38685315050127560,
42978075184871469,
39250286737476007,
46016960341545141,
39181638064438823,
44914664609814804,
63705632935499283,
48585582446698893,
46373587310235836,
36029123927646216,
36630942994606194,
44350401201424855,
36471238810327099,
48818525489433299,
37477635732187186,
47552281847194351,
41753811379648886,
48995665006693093,
39461979240409097,
41623147845294117,
36277003544109059,
39899596415095519,
36967600122943628,
39107775191744689,
38355054541862948,
58178545654143058,
42293376747006750,
56774125372638411,
38581141846714639]

def segment0_17 : List Nat := [
37560780635748441,
42629277884377164,
69401714469404725,
36526901740713996,
40269690052315523,
38745564756015241,
57687819753413361,
44492022653159580,
43085335613762719,
37597860708235422,
36997244132082403,
36595123232032872,
49136204080171657,
37019500067694640,
47463977298514662,
37454110140051728,
36789651322853530,
50104532184873023,
43475059445092433,
44677068774226610,
51428844000582887,
42899801834871307,
38637178850600130,
36611298204983735,
36506363162595475,
50158923680258112,
51288130393176933,
47136960213237941,
43249607976493208,
41429658264381449,
37035597626251299,
44385594180227541,
39998988898502993,
59974964723783313,
37437692546021749,
41570567840614881,
36101837312567491,
39107773593557310,
38355054541862948,
65498948042987602,
38379373072177607,
59869720837083341,
44052183148550500,
56774130406313325,
38766435518351496,
38863532137844945,
41624238312192481,
57485032614873315,
43183088899398329,
57529803364839045,
46251165987844204,
38685312574394568,
39443666141853741,
59832946094122311,
41036876113787331,
65338604519798409,
36611007304733065,
59763525857542293,
38943010660686228,
36029123927650792,
36630942994606194,
44350401201424855,
36471238810327099,
48818525489433299,
37266529499654194,
43332022957329039,
47389237058566518,
36190654779596329,
40339114817921612,
36435240130410981,
36790801649969262,
62013304218826963,
38951032911075467,
41570567840615137,
36101837312567491]

def segment0_18 : List Nat := [
39952602250615102,
37090616124307470,
44704631339190492,
38417325263083660,
44491326443597261,
36683822632630312,
39636337963573724,
40797628731021895,
37595747839039917,
39671127568345451,
39037896795251501,
47397567804102708,
36964406182012465,
36256198621345808,
47340953970888711,
44990238602791048,
39706901579150895,
36861274007599751,
38863529058823633,
40958191853209901,
38896394777719591,
36719042236565545,
44579915395603907,
44896686823059476,
36754956636653610,
38827665352145142,
43190844211501111,
46052282406582779,
50262914065565209,
37547308602968458,
40146305703631658,
45230140720044554,
43207535931576747,
42979007633080766,
36208148016900519,
44914527166634431,
63424183787595283,
48603054180749755,
59514950293801146,
43811777754779798,
43104465696301466,
43562071519552746,
45043285832487324,
36032372244612254,
59306825183230326,
50937403742249407,
59324486541687280,
38601527132531127,
59341925341505569,
43207539119176117,
48167887774724581,
36826605351604358,
50218880086985639,
58019960808358391,
59356150109573817,
50726331819575731,
52552226413856047,
37655352927945540,
40121683092235569,
36029805708915556,
36630942991357959,
44350401201424855,
36968736775657531,
37242737183064241,
36363367199922203,
37788042727006519,
36683822632630312,
40199133298172380,
38428871043274890,
51534381579520241,
50201287901007155,
40011542615516002,
39857829351727233,
44828414708667210,
38034306387651064]

def segment0_19 : List Nat := [
44244649837084517,
37053172728903714,
43048871517084121,
50035880942139462,
36190651382127423,
48537073514619468,
36435240130411317,
43702331821533213,
39143070905948819,
36504378786383952,
41500130243123515,
36733343467433988,
44402997412831407,
38458554990104708,
50619508844227819,
59471718384986272,
39055436502563261,
42420509937420433,
47517147706249629,
52602105559279829,
69366127235152379,
36802913388677182,
69438704992707203,
59490030678673544,
39706898837580625,
48683223027616300,
56844485543899649,
39128742467865910,
47412300281776545,
39741221388433519,
47446402288261179,
49947868558747913,
47463977298514745,
50104281336172625,
51428840661078097,
59521473161550347,
36902290929506454,
44568494693726972,
38615132457221266,
50158923679861538,
36772438016895845,
59572839715846467,
37032669284245736,
48560148114422679,
40011437062337330,
44580566800056814,
36736217739693934,
44667720274751596,
62854481956065737,
62960053245130232,
36041998610724590,
40864289341303591,
40610323342439922,
40728067538686450,
40391660525982688,
53323766868462555,
37497358914595066,
53429152942039309,
41262181237020968,
37824944885129550,
38088921739557374,
36630942990729254,
44350401201424855,
36471238810327099,
48818525489433299,
38075770057697330,
69331788207729523,
40829052392011858,
36964405476776679,
37135790546954435,
41711932134156137,
37531803720001834,
51707944789625719,
37303036804115375,
40534968794909561]

def segment0_20 : List Nat := [
40452966125377624,
39763391380508939,
37609646647056427,
48995665006693091,
36101837313136667,
39952602250615102,
37090616124307470,
67187471410290908,
37437692544768134,
44455764105970145,
38052603343331365,
39055439983562989,
37741673962457233,
67258077585692843,
38437647754983791,
67291989523319025,
37713258229500058,
44919037776086191,
59597871399647311,
56913507095773349,
47649896499489468,
37389588993544330,
59608059698010698,
39857832621369787,
37029158996887719,
36451591411092196,
38511566244885042,
36999288002298085,
37945083691473025,
40111721172276454,
39800474634928614,
69331784453664885,
37035597626251299,
44385594180227541,
36897024763336711,
48783564447204057,
43248044683483187,
39987600324478985,
36504378786908326,
41500130243123515,
37560176211521540,
48906503624618207,
38388031732244540,
44491326443596523,
36683822632630312,
40199133298172380,
38581141848414346,
36964407246829657,
40847759178938384,
58248905825208171,
59661486340409498,
37032445207589032,
37020359542401289,
40058618904713956,
43674552315376102,
38404288560717864,
49131695242873323,
65524113989915362,
39987042035659500,
49241240155657873,
37943107532568754,
40022773963427042,
37221811787712653,
49082687113425637,
44649314232250652,
36698305157247922,
48748170217492480,
36914651305789489,
41429661330283221,
37035597626251299,
44385594180227541,
42613901301151836,
39800477777979823,
37188649984547327,
40269685245399265]

def segment0_21 : List Nat := [
37437692545824905,
41570567840614881,
36101837312567491,
39107773593557310,
37633774914041892,
49207466453665964,
42680404838355076,
58178545654144653,
37565648686307705,
48906503624618207,
38388031732244540,
49030187048555243,
40890640569387411,
40121744636029123,
39211734208202882,
43475062784596199,
40233561701655116,
47376006222619045,
38851083506559024,
43578177650364573,
39781542192658602,
69366127235152269,
36802913388677182,
69438704992707203,
38774973990144799,
56844485543899793,
38811807989467437,
42943378178144903,
36783999411308576,
36736215218712970,
37138840221438033,
37352695259529351,
50130920470264498,
56615822601247595,
38299462642634860,
36616228902602980,
50158923680258112,
43489442318066533,
52426022730810149,
6105152]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 11 keys) 11 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
36029123927557444,
37035597626251299,
44385594180227541,
36897024763336711,
48783564447204057,
38094668186441779,
39800482029605759,
43122633407027711,
41783330472823001,
36310590641252727,
36152053357213543,
36346187762767972,
37242738885962621,
37278026573797901,
51791545472533365,
38563060021461291,
36190649686940641,
40339114817921612,
67045900664527333,
36510117520672833,
41623147845294395,
36277003544109059,
39899596415095519,
38495939312408881,
39143076644165851,
36663619123873872,
39055436699216351,
39982598600349793,
63035962548777451,
39421761968634364,
44634607894982145,
40325431407135496,
38931576479371426,
42010608101468860,
67125766807632137,
36029123927402953,
37069373138741362,
44280023884091867,
37264261689292834,
43614245258349199,
38815295666452767,
39143069891211911,
39461344042715291,
37242735388506149,
37439892607535280,
50403479789036001,
36312943547611273,
41623147862089575,
36240762261424190,
39107781139662855,
36669013879953452,
39055436699216351,
38580412032913540,
40199133612802137,
42421745039468620,
58178546459769245,
46376464739748250,
36504378844553428,
40240244843620381,
36789651374688677,
37824648759294507,
47446400878985271,
52687335595788525,
47463977361999883,
37351811830075478,
37352695899842762,
46341488136833819,
38708231325198747,
38336871574845451,
40058618904942996,
43674552315376102,
38404288560717864,
62464098115924459,
62348125655515362,
38100011589829504]

def segment1_1 : List Nat := [
69861031207478143,
41652654386678097,
62337255616562645,
37278024343435474,
62260765729506165,
42221977028876385,
62418376911263195,
36259535228719253,
51707950318630981,
45089082427813905,
60396430892757223,
38855470378815794,
51663536749691037,
69861027505505140,
42228831907215477,
37242744746786986,
45265425466038387,
51738781850112891,
37524452868337681,
40117812994175638,
40022227012206757,
51563697482739169,
42602374878730526,
65568025763843407,
43272011596966294,
62404014507178005,
36182380434962584,
62418379419900067,
37614104432960837,
40206294151999573,
42950197021648909,
51707951526430866,
41912197911455777,
38689658259025221,
45284273313692164,
59832945959376772,
38844252447590684,
59904907624589469,
40318105136290200,
39480342805247298,
36670293804454293,
36705855884688364,
53535667183128576,
38563060046594249,
37805952137419745,
37673471242631476,
41783327283849333,
40988479292652093,
40709340075783146,
37790782635128844,
36030790831778606,
41986923098282270,
65568025763843439,
43182899841370484,
65426651362379397,
45107664269293778,
37248860758743239,
39963460326138382,
65462969622392137,
38369907053859122,
59904907758770381,
42690284419246536,
65498952867135117,
42956837563863222,
38650317021948050,
43147629403973744,
36734431549431107,
38933501470416904,
36029126616105014,
37262887185229938,
45024557699803791,
50305813462579993,
55791799487564903,
43038123819703057,
36468957034079443]

def segment1_2 : List Nat := [
36403364088720711,
47376010778863639,
46091709550045632,
44815467566613477,
40942591929404053,
56981775481987657,
36029802432416464,
47412303262008193,
42709140389378957,
39145045907359918,
42714714400303144,
57122646283155577,
48753025481308163,
56042745880005727,
36312943545101102,
41552782009681767,
36576459929372734,
37225298177247316,
37612842949556236,
37313594462982317,
42522057585617617,
55510350463853123,
52799759866555093,
57052286112617565,
46067021742861071,
44956243476447835,
36562154963852159,
38105934077250192,
47465651358667046,
57969417339305997,
49778930040150802,
37091020304153336,
59867801996847821,
46608385912156441,
59911095530507596,
46660543982237287,
50401857555882941,
39221221633134780,
45319077853965646,
64803710381488411,
60021065573883217,
46446504795874395,
52918948330668851,
41084807551883552,
60091485876616533,
38931955118580438,
69331784453665416,
37267835442690165,
37560781667670671,
36574885309605964,
53643483847627757,
36539168072648776,
53573120036756101,
41465787920918599,
47412302361658353,
46116739251583195,
51685996575622119,
36240489572943934,
37805797639532551,
37353734485448804,
47569532986434187,
38106462334963993,
53482402131443978,
40112142843515024,
60537615053025280,
40019071691618642,
59939787608139407,
38714656918083943,
38689663909009031,
48732341778397700,
59797514883199045,
41036876113135839,
38792144962033289,
43226037408393349,
59869719629284685]

def segment1_3 : List Nat := [
42672967308831098,
65373788900275851,
36611024300057077,
59730987176919187,
37225075281898037,
36036497309941796,
38077179082938375,
41500133808057203,
36106821597517851,
37788045134563646,
37510115389251602,
36705066081689636,
51774816491114496,
43285325943642228,
51808988391730063,
37303036804114843,
37805797073226617,
37135790548941108,
51847719945267049,
37532716581394532,
36433601886280567,
41473349072464213,
41783326840589297,
36336497197836306,
40427320179739514,
37508714957656182,
52023036052232263,
43314300724205911,
60186433780503440,
38933501470417124,
36029126616105014,
52727209348769906,
45024558035317503,
49761312373983304,
36433601215937269,
37278024341399600,
44815467566613365,
37775998440982725,
44919040719878537,
37989234841462877,
36687974933119367,
37121001661347856,
57052286112618345,
36049713627150348,
39037147382069316,
37455782778165263,
49463396719751563,
37841515482602842,
40199434528772253,
41858385184581815,
43066035760098523,
38862660347080876,
57122646283155681,
37323739793722128,
38318311838731426,
48642508808532671,
50726332893007917,
49775505201675046,
44831061172902648,
52883182151918347,
39758792911151132,
49365117376473320,
37663539359383590,
36433602867392911,
37278024341399600,
47446404435946357,
37431439705000035,
51808988391730343,
60190505212590191,
62457947946615012,
36311768234011438,
37225074987022183,
37121034159301024,
38755788436735849,
37701953379428455]

def segment1_4 : List Nat := [
42978406320596143,
37323705278032055,
43066033837237410,
38862153306083622,
57969414150443233,
37147740458796382,
40110507777456263,
40048079903748096,
36980193380470848,
38034306387849384,
43048870812335973,
36933000014100550,
48818525472658139,
37477566903666737,
43614243580869359,
37207688407484996,
36433599385672421,
36878762580191342,
51598491642550661,
40333960731236360,
50262915139643875,
37421955977332768,
63777216970605735,
40820395123559027,
51808988391729895,
37987088021928216,
41500130245540231,
37119968516192272,
39770163939264361,
36240626551188182,
39741117926737927,
37721884682410053,
38791661220873387,
38669523611969891,
47340952225898733,
36206050417383530,
39881615463231659,
37759182661179405,
43437166936702405,
41661707525761269,
47519674581678493,
40784983927872071,
63813582333111021,
40729304058390928,
44668486303984027,
38399595865462859,
50297002836243179,
37547360142524458,
38106153112537904,
38282659327541404,
39988422601285747,
39073286180821955,
57122646214896353,
36985243935082543,
43654500913769935,
37319331722103511,
62030222911980706,
38967810013458446,
37916856749887704,
46021666383349962,
43119644072892457,
38723898577865098,
36771999871408614,
41712646101451198,
63459370792409287,
42991121784191543,
36208148016900519,
44914527166634431,
63424183787595283,
53018864869503373,
53043628596932798,
36980192624197668,
38034306388931750,
49241234786674533,
37207688406091848]

def segment1_5 : List Nat := [
42872569803614949,
39502060059666843,
42943379260113801,
37989234841462877,
39078489445400967,
37120096673636768,
38791660003592041,
36294011346413642,
43014466866012379,
38389543314352398,
43066033837236971,
38862660347080876,
49277040989501665,
41207239325061193,
60254972402649218,
59863019470213346,
60352818731181420,
41957369524274502,
65603200329880945,
42602374878230754,
65393648833676623,
42956837563863222,
38650317021948050,
43147629403973744,
60390763804466499,
59895729806927210,
65454534296225414,
59974963381905408,
41989396529182946,
40016465248292207,
42356239426332736,
65373788900275843,
36611024300057077,
59730987176919187,
38943414387616309,
36029124334403638,
40824102570432798,
40094139159352039,
41043060213263715,
49136211000354153,
45107664266535879,
69880681564901575,
39963736285001922,
37473991804198217,
38053659908827296,
60468266137340141,
44047648577706392,
53061622138916203,
42822715381346477,
42933510899441986,
37655826407620646,
53781967518493071,
37614903590926447,
53709210646827093,
36776277126703317,
38845618076234128,
38563060190740731,
56963967242806639,
36168203545608230,
51774810224779571,
43285325943642228,
42943380334193551,
36037465559246941,
42908299034495873,
46116739251550227,
36962608166765543,
37311729780172974,
51598495753296761,
40831523991005756,
41711932389986155,
44639100078921756,
37805797438175255,
37461505050683440,
39080564485628299,
37710345743456352]

def segment1_6 : List Nat := [
43084741591113904,
39251568857221535,
51738774132177052,
40979846412593183,
40709333167750122,
42045934884350204,
36067541428910989,
45140476847718437,
40097016647262359,
39458210352081618,
59832946094122311,
41036876113787331,
38792144962033289,
43226037408393349,
59869719629284685,
42672967308831098,
36031468682415755,
46004597378066434,
41511821143707648,
37524450668708727,
36679725084522957,
36063985985059389,
36045079012124709,
36326533220083714,
41500362015877464,
36404487090968583,
38880233756968960,
42096791008577385,
36033685190996021,
51668299158759768,
44121821297688576,
46074391959700457,
36964137819064926,
48835910829329767,
36036399139078165,
53571797395745496,
46729759666126848,
60394158132560965,
36698718132613944,
51668301319049216,
36064438102239238,
62087765436850213,
36172876193249301,
38087887836756131,
36293263931213824,
39037152960723163,
37455095627929652,
42837213565706635,
39497833930045551,
37510114959905673,
37331967838439827,
62052052012763357,
36778347510655159,
39144572949193104,
42515512093509793,
57740386923295967,
37754653989806100,
37009283744880850,
38878731319198500,
51597936936628073,
36064438102469026,
38087885068781605,
36258079559124992,
36152048802293995,
40957384081348714,
39093094347889447,
48766426401432504,
37563132541294860,
41243068573831465,
38130602817531974,
50250190378719720,
36133053734584358,
51597933363073913,
43390914065811916,
50367884518071269]

def segment1_7 : List Nat := [
36054094376577117,
53746774489215044,
36246870146111501,
41711935473012743,
39888419016378677,
37560777850409287,
40979185784547359,
40709335541789674,
37690984775516377,
36998666590126195,
38878731319198500,
36679728811224937,
37671871828436998,
37225078022209653,
36246870146111501,
41711935473012743,
37509350475512088,
41854357381568583,
40992663767908881,
50405805333567607,
39677354917935927,
36704244128136139,
51668301319049216,
44128804716750850,
53571801288961001,
37073737503152435,
44280023884091867,
60433170709788706,
38087883650947245,
36416409233524736,
40163076632846437,
37893628921206893,
50228100571179811,
38106974313708908,
40749726203169771,
37548709504006588,
38052706875001648,
36666249698442606,
36985152873769439,
51668293362200741,
37663573922260998,
36679725305479567,
36873419607210066,
42908296893634949,
37668194743236620,
37225078022209653,
39497851033933847,
38791655344374665,
39058089169414327,
49277036904384630,
50531193313486922,
49136204221989032,
36766407227824401,
39881617719826457,
37024185517037702,
36170299574694626,
38943467501602879,
69402565514703080,
42088111137343493,
43048869679861813,
46358976255326377,
60360601213649567,
36029802433038988,
40163072693767041,
37958277592803513,
65497307222717227,
36439149106587950,
59868817677256859,
36243296616241419,
42837216904564743,
36401592057542936,
42872569812043799,
44722816600844398,
42943376770620053,
43348592980412613]

def segment1_8 : List Nat := [
38791655230488660,
38669523611969891,
47732361278392557,
48276507491854519,
50334685461109405,
39061662766759978,
39988422865504374,
48829029465442684,
49090551304800673,
43118794046353680,
57829373378515161,
41830998382168349,
36188862407283922,
38339035987220619,
38671888310710678,
36821759697498742,
59800690764126409,
52115923797961121,
38878731319423896,
41429658419337065,
38094719259621422,
51597936928865151,
44147395241154676,
53535663425655783,
36029802433280531,
37805797073226625,
37878673810520067,
52269984226873482,
37788075805342004,
41783327283849539,
36336497197836306,
40427320179739514,
40446610027073654,
38035547059287008,
45407640164827668,
36029128411034329,
36141986611939490,
43048869679862645,
36029802432919634,
39881614896925569,
37455095626422406,
42837213565706635,
37773782571243793,
36437625749916041,
45989316008424815,
36750618517469318,
46396979374311528,
69510455132117911,
37602415382841487,
36472780217023203,
53153872957876291,
39917306448656468,
36774103827114167,
38106155595186576,
40115888573579418,
36256199036895270,
41783324406128647,
41730088476691084,
50181255653149859,
53164201954291822,
41923924489486439,
36698717656348969,
51668301319049216,
44129785879439366,
36964141999395817,
37263677811927042,
48889126522800783,
36897059119736882,
43332022571158233,
46235968756578891,
47661475526954529,
37964135141255347,
42872572412488485,
47714158514608136,
47732359801606376]

def segment1_9 : List Nat := [
36029802432219457,
37805797073226625,
37948363989023028,
63847043415702315,
45770721817155622,
39037149462551195,
43717913857710304,
42978408015616427,
36809751367006220,
41711933728023171,
37987088021928216,
47446402288261511,
50532533038303469,
56899394844123304,
52126370549296072,
38318307543646375,
42275372117486275,
40199434528772301,
45020269794769398,
43014466874789931,
42541592074840384,
63530394545668749,
49796565184211004,
57829375819417131,
38477746752535405,
43066034978922899,
40275523604348958,
39689312241279136,
40040803816931545,
38200908953487537,
38797101735594364,
63881605035033073,
50545935558478788,
57740383764927137,
36280775998222467,
38671886423191774,
36786182923104886,
38720496086427859,
44881920542525485,
44563113550773797,
38733796866869879,
37052255119452648,
43894096250556815,
63497716445520051,
47371524301212561,
63581577100121635,
53024484876190139,
38932233369393344,
42096804803641382,
46039773235646517,
38179897538099320,
51774812279810611,
38077092719212855,
53607355036623731,
37268798316685730,
36987154207883919,
37835906660878495,
36468960070334633,
36539168072706512,
61977607125615237,
46408676957176472,
51808988391730073,
41448057996451841,
39881617023687663,
37349954891442311,
62118456316678795,
37793539135911948,
46180557751167299,
38230630103005342,
53709214027125309,
36332760974770592,
40403637730069370,
38106822686920831,
37349131131975946,
40445045954308348]

def segment1_10 : List Nat := [
52484590113031136,
41244169667959308,
38035544320543051,
40992663769224141,
40293210995736695,
48876737030992075,
39111364795315121,
52267135514639731,
62230337145541541,
36569241428977740,
39552182911177352,
48607718507829525,
60591968024304547,
38878731317880950,
36679728811224937,
37263677813663750,
39638244939172495,
39249516118174066,
47376006222227853,
39197386157598768,
60396429839491303,
36054094376577117,
65532483139037252,
39302687542175952,
47481960071263883,
41371144506628119,
36152047057407307,
38811686837426220,
43084742731725447,
36559930032162962,
39552182669044360,
39443390697617419,
59832946094122311,
38939910424771011,
37083031780982822,
44280023884091867,
36243914898716706,
41783324406128647,
37612819415413711,
38116668521765037,
37436785856710884,
44438181164696033,
39601505586278697,
36699599461568614,
51668301319049216,
37654880252405762,
38939911419736463,
47710475469003076,
65462964781949160,
36029802434218269,
40163072693767041,
36709232383649977,
59903994667323595,
39706895439910987,
42978411975114091,
36526901740713996,
47412299954332035,
37509350474659951,
41854357381568583,
40992663767908881,
43084741519759479,
50507367788611730,
47376007757398103,
36773278379698389,
38708421242974600,
36821742517633600,
60362678635729095,
43379094274590943,
69402565514702949,
36117075786967046,
53607355036623737,
37655826409662882,
42908297992483215,
36029802432706718,
36152049633176449]

def segment1_11 : List Nat := [
36806177627185153,
39037147382069891,
36259376696547366,
42978406714880235,
36955505811937583,
59903990372130251,
39700728338733242,
53746781099773293,
41044555071963800,
38939915689977193,
48866190711658820,
39847667899248694,
43940412660201551,
40737917035875543,
48774165190105206,
37563131488172300,
39777831332702298,
57052286714798477,
37710345743554891,
38124226397919408,
38600701469686274,
36435239255192209,
36773209463072816,
38708421242974600,
36821742517633600,
60362678635729095,
43379094274590943,
36698167672388118,
37805608712436100,
36031058416994342,
44600798767820901,
62157506143629312,
60624109867893239,
38971279116159322,
45423030503813881,
36041501861163175,
62331626042243606,
40501327554457600,
45917042334762487,
39816193671379235,
46425784714084624,
36041519037921495,
65182341869779535,
44344335643342848,
60677298981963463,
39816193673476384,
45440620810469937,
36037655039561991,
60969815430937111,
40491681460566016,
48380773018895865,
40660137566981562,
45440623973043581,
36044409112985863,
42984828870081047,
36141986608054434,
41500362170962805,
37413709547149319,
62894253365784007,
41814230851598624,
38738695641185779,
51897541633127131,
40726633168763051,
36951287279507483,
62154359357922763,
50256455101012307,
38069491933914861,
37173809752776707,
39952602565263585,
36991978603186223,
63035962556863951,
40861734826113390,
40570390808040948,
43859562553845803,
60801402684055269]

def segment1_12 : List Nat := [
44512427706897281,
41429659568664576,
37035614906800187,
44244650525004245,
36457237397821491,
48748165335190231,
36030997297314328,
39143069697884276,
45353248366168219,
44773465194326497,
36101871708305762,
39107773593557310,
44969742259648599,
44402998486528495,
37085033111412762,
37632306739161308,
42893985825839460,
39480638495313090,
37245931879452917,
53642526621393898,
41438164054653389,
38087160519242723,
40980869839550772,
36030192799994146,
36071583510153221,
41429659568664613,
37035614906800187,
44244650525004245,
36457237397821491,
48748165335190231,
37396513242990845,
67116669864146377,
36727976124434721,
63004554509399491,
36504380349311784,
41623150298925371,
36082570010034475,
39143069697884260,
37560820611614785,
48995726210928863,
36991978603186223,
44455770825610703,
42473850775009647,
48906502538342127,
37737129102893147,
62118456518271147,
42005304710256811,
61995041811896043,
39267563548971335,
67049345236687109,
51817450357336509,
38937076745544168,
41500362175358976,
37083255640004615,
44280023884091867,
36930010154448930,
48818525472658139,
37389605973444657,
47552286377014729,
41139163986466824,
69952819842687242,
36403826285883984,
61977609147312151,
36030997297305844,
39143069697884276,
45353248366200897,
62223968857582049,
47730306684188726,
37473986128390020,
36734245955379203,
47519673717274799,
36686021564233764,
39055437772935644,
38493172351295548,
62118457659293915]

def segment1_13 : List Nat := [
36391143548545159,
39723998741933508,
39793586312984621,
41535411645932167,
36030790173507784,
36269119983274342,
60466137175279851,
41356026125375526,
60430955009064269,
39737510509304111,
65462892170945895,
37543238467637665,
47467915364149804,
36030214585139318,
37389022045960284,
59376597630875081,
36914685779986778,
48853924601447125,
42780890938906649,
45759253914791545,
39340844839418043,
62223967809749539,
39781542193498269,
65253026729851277,
42785940379166855,
62118456316679803,
36437635898108251,
47588122930204827,
37775998439950508,
42984823656038793,
36878762578589717,
59201053710694789,
42365334246594804,
39549923519125654,
46466521928972333,
39448804860163703,
41695173612154924,
65117090715797715,
36391938813732962,
39969916119967182,
38282512862347697,
65323784185344115,
36492525364676799,
45846875840711388,
39355544322367548,
36504379129956542,
40343118847105217,
53270455679605221,
37248264150069446,
36034331656094346,
42602374876133446,
59903988493006159,
39805165465032727,
47323243832867463,
43137710108053747,
50490352964174020,
45814316557869876,
61787972607796026,
45458209419936232,
45794430855733735,
40097325834651878,
61945705719521829,
40333825383709094,
50624833126040035,
44110639967203481,
39390562455656554,
48946264142125332,
61892379460105653,
40252711027052735,
48953284815533015,
45815655180150100,
47574856571404357,
43470292409140024,
48889128846968159,
36897059119736882]

def segment1_14 : List Nat := [
61945706457385689,
52162850313845158,
60186520098732859,
36217339133712422,
44668490666119339,
36410011513313303,
38896394769066007,
48970659579927065,
39763448595045719,
48541008442480709,
39565213793428277,
52400037967255875,
39643012378927927,
37094869524998449,
38035795373773533,
47157634293729520,
61716460359923135,
38000791382270391,
51796172444370309,
37264447461246424,
36030214585139318,
38886333275514882,
62048316405477225,
36128707968731473,
43332022957329273,
39023017812215953,
47517150751389783,
39689990405496833,
62154353854676333,
36446156389439498,
43261484813682843,
44619377166342974,
60360596960613169,
36598697225210837,
43155170070186633,
36176449866086421,
44773468289448099,
50651222133082159,
38650316232646802,
41920902329702722,
60327915230125381,
36396971320027234,
39952826109113806,
45517298957802010,
38676072327198049,
42330314777085963,
40044116184511849,
47681725098563648,
40252651627263454,
44650009157120492,
43190845714118697,
38477564582316651,
62354406255193479,
38105278317147576,
36063982083223784,
59376595139309605,
43465354271869274,
60537610715540919,
40019071691618642,
40163072693767823,
36709232383649977,
61875084008476875,
42145888965318666,
60430955009064237,
38602849540200714,
60360601213649553,
36539168072157216,
61700409936331397,
37366551198378373,
39109861269318285,
42708874417507040,
61716460762326495,
48942718013346454,
38650317168050370,
42356239426267248]

def segment1_15 : List Nat := [
60327915162334851,
38538776673528169,
39549597098129032,
39443390697617419,
46410114422187335,
37247436326621360,
40111198088152358,
62083485976045622,
36914685780310094,
48853924601447125,
36305470420850713,
39037152960723163,
41874996144789556,
46322624934742603,
36174527138412565,
48995670249519267,
37765510081706038,
36224690507354322,
46131686929078300,
46270576395080019,
37085893508917843,
48941685094724317,
43947187763853824,
60907601689622878,
48953284815532118,
59227874180292784,
36980768426447336,
38601526037446821,
47446404102007441,
50651222131370060,
59763525656053906,
37566476746140315,
52291898246468318,
38939276842513292,
48889123263686656,
36897059119736882,
52058820591012569,
41243876599331347,
52164817456286027,
46503888676763669,
48924384816371933,
36493917940226148,
51900506431900384,
45529730547683501,
36750618890780918,
46398576884435279,
60943906168030103,
54223211208892592,
52010441380094298,
44624011361894469,
38931972546081035,
41500363303434240,
37035614906800187,
44244650525004245,
42762129986537725,
54170024273510015,
36101905965066262,
37313594114918714,
43419396418099619,
65217533053056637,
37494541816838228,
54275585451747597,
36177309226273183,
44491332089692323,
36692911439837279,
39090151602932190,
39583305284456742,
46428443256444937,
38018641678866895,
48959174537695455,
53318627908848155,
37566476988126017,
36522672649933466,
39743514875025414,
44263659388017181]

def segment1_16 : List Nat := [
62859693954229877,
40849564462626861,
54207880107298302,
40528979467731413,
54313435761404175,
45572594111404101,
40111198146216770,
36679725082814518,
36141970713475189,
46039776784262005,
38179897538099320,
59271052467554867,
36129326796507557,
60502437047995257,
42587513679022305,
38896397764504913,
37508826787702815,
46110197109788743,
39737510507874450,
61700411974813031,
37422781774244229,
61806792535909543,
36054098510792908,
38755787157309508,
36259239353997322,
38087160519241963,
41370594990084151,
59341430053047627,
42918999573256658,
60466137166894525,
38215167820196025,
46057426457715265,
38270952275732822,
37349130888159418,
41381882433202323,
39084404304083291,
41897260347222107,
39109861269325309,
42708874417507040,
61716460762326495,
48942718013346454,
38650317168050370,
42356239426267248,
60327915162334851,
39244912996784532,
38705891507467624,
36821742517633299,
59832945959375047,
47569996382267635,
37805608502837480,
65603202561142822,
36575554982672610,
37278564898903021,
38719355998716636,
38069495864333959,
38423130268451801,
37052253655288049,
47738450403031394,
37473985638459268,
38382929879382597,
57617468306462925,
42671866467608954,
58019962396882571,
38001080902492599,
65358451030753475,
42849145554479510,
38105398573891734,
36151943013445864,
45934247038513459,
36134667972356217,
46004601027046261,
40532723488639095,
60221690663668727,
48967911782140328,
38991453813384535]

def segment1_17 : List Nat := [
38236696776661978,
47588120102765117,
36416409233525405,
38087162507548773,
38267901438986364,
54240412151535802,
41835842197182768,
41640732473465421,
37191067149914116,
39881618886234185,
43524399813028265,
53924087734682971,
41139163986466824,
54275580157401354,
36750686886553914,
38604398666637337,
45547449707671580,
60047860889745667,
41491199359425182,
39976597813992015,
45495309140787586,
60257868314048635,
43549588507888354,
39763447194154322,
38679814332273182,
40111198146871472,
51563693728933942,
36159630805285175,
45934247038513459,
36134667972356217,
46004601027046261,
43277104511567991,
48783564464036751,
36474863939401752,
47446403043289811,
36054097183672466,
46145360980127812,
38250369373153289,
37349130875697722,
41835842197182768,
41640732473465421,
37191067149914116,
51738777647650889,
40464175618314257,
52305543008680189,
36575554981095766,
37278564898903021,
43335147585296727,
36433601482861457,
60968257269279061,
39921781507936643,
37084391209646915,
46428443256445661,
43313889678203293,
40361114286132102,
50685228294273038,
58393596759430034,
44016629461783355,
58323861661466869,
47352772867652182,
53946528736118390,
53915195280352892,
37383396038534156,
53887071080838601,
42780890939521281,
36468958182598265,
36716292469664092,
36134728907746755,
41693576572577904,
65117091183782099,
47828249415260901,
54045426554282995,
38019052123652150,
40798470387323103,
49055959912548817]

def segment1_18 : List Nat := [
54117264865889295,
37242883468075741,
48912703909463434,
36035156692652378,
36457237397821491,
48748165335190231,
38955483445819474,
48941688072491745,
50491480973185080,
36224690927483090,
43948195135027602,
52253844886022980,
49123795337536762,
36030214584905798,
36933825665773669,
48818525472658139,
42069127461259313,
52094030163108747,
40944791643654545,
49065182508436041,
43917837328234517,
37542378710209093,
50720173237377157,
48929263899220071,
41485253173799182,
51847722345138767,
44252097760342380,
36787375175688374,
46534280583039311,
39952826111907063,
36494048551696398,
38035793303427808,
47835361837558214,
61067628496729331,
40111198146871472,
45934245734328374,
38127138155636857,
41500363303434809,
38094703364380788,
51597933363073919,
50706306882586629,
54207873413992616,
41139163986466824,
37032445274661130,
38602831184742543,
37225078023580305,
36351873611388943,
40427319709436797,
44164196656998652,
37805802136861597,
37878673810520067,
52269984226873482,
36192066422827133,
46057427816407157,
41835842196852863,
42135897231284813,
40576473409809220,
62154359903691771,
36218971191924774,
53924093715652779,
43578155873884472,
36433601969640461,
61004899627051037,
39549923519125654,
46466521928972333,
50765657138067063,
58446019495748595,
36979791405798284,
43282404370022422,
45759253914790799,
39340844839418043,
47588121210845731,
42033307463731397,
40573338979986309,
39582480998613424]

def segment1_19 : List Nat := [
51847722612908163,
36567452012420493,
39513891885871750,
41922550066295324,
58393595112063225,
43111836258333122,
39390563485790314,
39393707119843416,
38105400671072817,
36063982083223784,
51774812279810085,
38077092719212855,
41429659568665459,
38162322527733879,
53887067238945333,
40417730651748609,
53288883135626201,
42127093682575576,
60116147614072105,
44328951777327486,
65603201772996305,
38708453500549346,
36468956579563143,
42873557585209692,
46110193460751653,
41139163987961874,
37278564911061258,
41526330707077316,
38991452084812427,
44303524561012840,
37225078023580665,
36206050417561617,
39881615463231659,
36187994369513485,
59305545127016565,
42795579581585834,
49171318071219835,
45613215872903593,
66660862995582667,
38215167817414659,
41552778858324545,
44164196657647742,
38457425985076125,
37225693012414591,
52269984235346109,
41839003625838850,
47523677147333197,
42828178013526853,
40798470374867216,
39901149717170616,
66698353075583967,
38562571545936093,
39848114710667378,
40868444484470912,
60083088415903369,
43661137118739175,
65328270825633073,
40754835502708747,
38650316820919586,
46490256814025371,
65112701524859092,
44381668214446824,
40011838835052228,
42381543544858736,
61098888895610501,
38931972546080774,
51597933363073024,
37263677813671941,
38089642941014671,
36697884210235392,
39638247315495115,
39249516118174066,
43084743847481741,
36172910768179232,
36433599345057955]

def segment1_20 : List Nat := [
36524719915411485,
42890113050567043,
39794814833930270,
39565213602699462,
62854441934997817,
67215300716537570,
36030194815854026,
40492324931651661,
67116670065833465,
36727976124434721,
63069642482089411,
36991953177309204,
39952826311289056,
61095318615783679,
40111201942386417,
51668293362460726,
37383713182164998,
62929428937864649,
41128118411311358,
62824514546845417,
37612819464460327,
38089643513761965,
44714914508335656,
51808995338055115,
36294148730527745,
67187476913281243,
45547983495771537,
67045905974628611,
49150138948495687,
62192793627973808,
40861837904836975,
40790937430435328,
39866239698798705,
20399950845681]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 11 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
38937074968824798,
39706895828647936,
47803613724191018,
37245562038664595,
38934875944522124,
45794429042352128,
40097325834651878,
37349132389966373,
38616472151054640,
42984823656038957,
36823787076892693,
38705498128259273,
43946577865914880,
37897023534088542,
40270155343495210,
38053000270702752,
37518807875551422,
37805608501620968,
36679731286011942,
37391031819020294,
46004599685103049,
40396495804016761,
53323766868462555,
37268660496017658,
45759253914790543,
39340844839418043,
39144572950866467,
36716292470638639,
51817494658221507,
38405623393689601,
62188842467528141,
36393379831306250,
36224691358340548,
38211233149262398,
46145360980128321,
48788741447400027,
37283032214186573,
44601235308042552,
46217845121572871,
45337409672189980,
42943378992184289,
43915636996356117,
53709212685167173,
38265290786721918,
39354305425348794,
38623344635041899,
53446961034527277,
41483261595644124,
47412780473293391,
40252709031673886,
45846871272716403,
39425748339388605,
42207109963161707,
44247287547965804,
49154681109217462,
36116758641357032,
36679728794448761,
40492324931651661,
67116670065833465,
36175109512710433,
61977612830523555,
38862660347081693,
62223966911647969,
39876667039025344,
67260104827645681,
36205303000992734,
62118456518015147,
42005304710256811,
39724004092716779,
61165601791846443,
39917306515738708,
40864287483226445,
40570397318067700,
37227772271665795,
51668293363639016]

def segment2_1 : List Nat := [
36838355414788102,
44385593483868471,
36630960263841850,
48889125062908375,
36897059119736882,
49241236145490649,
36049095149173027,
40534966370575232,
37577768397152256,
36190649510398067,
45354571543181352,
49277039051893217,
36279202354763865,
48906502538341087,
38581554033025115,
49207466998915161,
37518824489572486,
36151943013445750,
46039774384976179,
38179897538099320,
51774812279810611,
38077092719212855,
54027815213335411,
39819579150489848,
53253406697444311,
45383090988583139,
66555301575179167,
36758179137518155,
40116595380590617,
41576735724128386,
41640730560606276,
37191067149914116,
52269988195078217,
38217933260040201,
40163074820528705,
36305573929970137,
49171318340387035,
37353942778533926,
62402508273767051,
45782781894052310,
66594937772548761,
44200274409998965,
38896394837128085,
38228017934145771,
53709214027125309,
41138176086102142,
40427316756871434,
37225675908212819,
40481785066510525,
42071688474454212,
46393431614069643,
42053392793262384,
52588064489239437,
50759069474478623,
40817191633296371,
42716156657910360,
62471583377580273,
38693739257297638,
40007371732583892,
37156904908523760,
47873114268889317,
46557044825459221,
47625800095587583,
44375380997216719,
36737544966014660,
61170171175674530,
52519891001026649,
47909271985699413,
47678591882935205,
44017352933089951,
52414346542323955,
38113198374468242,
50367880344447030,
36756460190267474,
40116595380590617]

def segment2_2 : List Nat := [
41576735724128386,
50296997189544004,
38418956331440143,
39037149865326029,
39208129601198251,
50262914729205991,
36176449866086421,
37518827680907427,
38669523611904090,
49207670079121645,
37548710316960109,
36135261617773346,
45547983495776574,
62013300719929603,
44802806694484210,
39131424418285285,
37518877638508985,
41429658264479798,
37396100185438254,
50367880503700937,
38162322527733879,
53887067238945333,
40079768185469185,
45688893743684137,
36407090944743612,
50262914720034839,
49158933230700585,
49136204222042344,
37948363987099963,
36156126116381483,
44686137584326762,
50333022755674919,
37684525003276374,
39144574807308403,
36716292470638639,
62154353854676419,
38873878063568906,
61995041656254689,
49064702529409122,
54348070632608771,
36082441254865282,
38457421953245503,
36195880918992962,
46145362976825461,
38236523339958742,
46057429611379261,
37490546721706274,
37349130888159501,
38623757931112762,
54240416918977069,
47820355651211523,
39372935899480322,
42556624170657976,
54139686712903873,
47949149754465688,
57257295684137999,
48327321630921443,
37383396036555357,
62929428937864649,
41128118411311358,
49065182508437225,
36727976121145352,
37032669289600451,
36205304317692047,
62118456518015147,
42005304710256811,
39144572950873835,
36857975998449825,
62188847970518481,
46632480538069210,
39724004092716783,
61306339280201771,
39917306515738708,
40864287483226445,
40570397318067700]

def segment2_3 : List Nat := [
38046650736321155,
36151943013508098,
45934247038513459,
38127138155636857,
45759253914790457,
39340844839418043,
53359243306713635,
39837136980981975,
53887069202506707,
37207688406366465,
39847667417934565,
36187712131647655,
37805799208378485,
38250335018547323,
37349130875697722,
38616472152463791,
53709210965262893,
43578155873095970,
53429156927099917,
37878673810520067,
53957451107668106,
47982767589837140,
45899658316932089,
39921464117233808,
40780577833872350,
47941053092944065,
54348073786938383,
53506514683437486,
53517011578581252,
42098101896519891,
60221691913753903,
37207688407075240,
39847667417934565,
36293265247914151,
39037152491555035,
43524399812929883,
60083093327336795,
36180866661435494,
39776307538307235,
49076317450164501,
38862238964837379,
40755334736349617,
38601986367380770,
39999391343616667,
41429658264479828,
38162288175855662,
46039775458869813,
42760773489588647,
66731214476410495,
40541254667614680,
39749290960620535,
48005684657527528,
49065182508436821,
38968556771193437,
38087160381430505,
38193503579277436,
46057427799632447,
43611673898373247,
53709210965263371,
43578155873095970,
41640734419964941,
37191067149914116,
40163076683075657,
45600827489282521,
60186526147749579,
36447669610502182,
40693652649758875,
47877077040384678,
60083094720822985,
45495309142305116,
65323786879162491,
43549605680806636,
66502541798280530,
50790310078751314,
36224682000787682]

def segment2_4 : List Nat := [
49073448193902910,
54293184046269443,
42821703220330755,
38932233444653328,
41500363303434240,
40034928094496845,
53887071148385761,
37207688406366465,
39847667417934565,
36416410550225063,
41552779134638181,
40568208360755305,
62435949157575675,
36217475498956815,
62118461887414443,
37831938807449940,
53852677058486441,
36727700853168136,
40710813803150787,
53524201587894355,
39999397400088787,
36868411672655926,
38161231836141744,
38694024314288507,
40007375490915796,
40280893285220784,
37053224275935397,
44315010670905817,
41154574543656995,
39917306144299751,
37719133316933902,
36468955858263211,
38826420995565635,
37227774624479449,
37829617239119887,
38052710863501481,
43791085046319484,
49012313361033969,
41007454762659876,
57122644679872689,
38935588243839270,
62331629729159168,
53565519839005143,
49241240736050975,
36751476841199907,
49065188657682457,
38827406726902365,
62366052986298585,
61358876277557415,
39037147017764631,
36945609382877199,
62963909019764171,
45611702847756422,
62435955600694987,
53548653267544537,
39917306515738708,
40791857017874582,
68072747997817581,
49095110579162529,
62277643334008527,
41625079545008447,
67932027513952265,
53653455005751385,
39764133230528274,
36786293661246442,
39146394606747859,
41796586928220258,
49246935643559413,
61398148626514405,
38935587936251340,
44385090369678256,
36040095371501733,
61736851412953563,
41190807235909632,
47482729465382341]

def segment2_5 : List Nat := [
38935587938281859,
44385091787350883,
36979648719347877,
42824902961275524,
40111198534788848,
44350401226594304,
36648569533278265,
67116670057898451,
40510347349018913,
47552281847195127,
39409873000351776,
47588119398221313,
39737510507350188,
39952602565264743,
42480724201109540,
39055436699217647,
39020937932345476,
38792145538979927,
39039097129822341,
47517149006573051,
44062492115556691,
65534145694844269,
44082815765797319,
42983990046662922,
36559912852281656,
39513888731644550,
45934924527880203,
59800690897925449,
38043069713762579,
56198758398157158,
46347388747604556,
38117347577480156,
45759253914789888,
39340844839418043,
53359243306713635,
39837136980981975,
55054578971794387,
53753383946927085,
36504379637298227,
50331442733099850,
38879068603417685,
42529826145319207,
46464412611846723,
53770250961914047,
53446961919292481,
39900710831256561,
37912819984732430,
50472941305149950,
46428446680652065,
53835245046397651,
55563161126528129,
53851246809518854,
36787374203085078,
53887234151599094,
56075037691593847,
67285189816828922,
40110906231064012,
41429659568664576,
38162322527733879,
51668295723766325,
36141970713475189,
55332634313859957,
46751829670902367,
52622699046691907,
39934589163305030,
52448104917641428,
36546711375624404,
42872572144910981,
36730037344835627,
51847719945844898,
36526353349351468,
47588121210845571,
36583614864066961,
46110197109789677,
39500032672680215]

def segment2_6 : List Nat := [
37818042114419593,
46782562421045251,
37225298915238991,
42732424962398246,
46180556249127914,
38114169418680320,
51685991018393866,
37508851689476709,
39302034878136391,
39479290421039159,
51987858571551709,
37228186540628649,
40481785066510525,
41839003624335888,
56212321161208397,
45589439620868438,
55685707243668731,
45536327342746282,
36864383951468790,
48424616307018568,
40550745226862951,
46577505496042202,
40307599082847474,
47612480622238537,
39532417358737450,
42437911325587923,
37825865609966158,
38094327603441740,
41060167491271906,
37242736176547715,
37945282937714825,
40181738680980714,
62113165142261875,
36030790236352688,
37413676095785037,
36698172651662791,
36123141492668498,
36679728794448761,
41178541742557411,
46004599685103063,
40537233292372089,
45794431659936759,
40097325834651878,
53394417243251237,
40435288339564793,
54170021429429205,
36584454519425071,
58108521916656621,
39876667037419674,
38879072348055281,
37242735870517470,
53818211061385243,
37823669927422494,
40693647808985257,
38979552078542927,
54207353445497577,
37718835060887625,
39037894362534060,
49487584455473322,
62402511831044843,
54014446057313277,
49047503816883197,
38509501694620240,
62261783905437925,
36033753931557707,
40163072693767041,
38658641452279830,
40709334531038685,
37493845254926487,
39302035551963405,
42722737279396036,
37349130888159353,
43615814416337496,
40609212086623243,
37691287172290744]

def segment2_7 : List Nat := [
53499077065046131,
39362225144688830,
37912819916005566,
47930042567133439,
44685969329058833,
46311157434872302,
40731084300935514,
44769487021823692,
40435253982003792,
53359243289869269,
45462378008991992,
66555301575178727,
39479176525445913,
40780581189381085,
37511618598484478,
39776304476348487,
47886026064017730,
46217843779512005,
40448588052601406,
44615099504005446,
42643821896675808,
36750618056675496,
39741238337190134,
46289055496145113,
42447276279516585,
39204193857098308,
38510838931727083,
46537416259754009,
39988843656516290,
36134667971199208,
60221690101115765,
42780890940230056,
60047979059259001,
36054094376577089,
65253026729850948,
42785940378937769,
60151344048160379,
45525289488808049,
65079798318404961,
48973263131029931,
38720496804726934,
61984522652502061,
55671538116170628,
55631270744675388,
52005615648789386,
47665059152789622,
46322626242948185,
53974218519120287,
36844084920924518,
43314088031033757,
36979760451085190,
42125542004286588,
58444353929110108,
38108936524028812,
36134667971199208,
41429661992889205,
40079768184010798,
45688893743684137,
36914685778401468,
48853924601447125,
40417730651133977,
53288883135626201,
45462378008975576,
54027815213335015,
40001274010401150,
46322629489399441,
36054094376577089,
41640730560606276,
37191067149914116,
46641785740988489,
42072497465735252,
40761810492220299,
36265991707027770,
65532489456601323,
43432455336024079]

def segment2_8 : List Nat := [
65497307222718077,
36210311244798336,
39952827229339819,
36289391818603244,
65426648057285343,
38568403317917887,
48906502882587617,
37085961063952605,
39427276924182748,
41395163582650561,
46748529729206363,
37370057101867410,
54064105497723533,
54092581025782785,
51882285909582036,
49270794619951941,
44615100094980259,
37858884102472056,
39848114710667321,
49114163366054358,
65059215362236023,
38510964219363676,
65358055768031461,
40066230084970857,
52538242890511795,
65492517065155482,
65603194498331568,
45184698862041314,
36506363845925807,
43155307875871395,
36188570482953859,
38511245436688847,
52164824352469017,
40874553155797134,
37070138651885768,
50567994224916815,
52753912600480679,
66503432131998614,
52535290352174016,
52851964448199244,
62431480115946412,
66682500293088970,
62506986934383184,
44327559825893763,
52341322015491793,
45484044764150280,
36188570625759394,
47911384331114796,
62261779620699045,
44380344383052523,
39834490935600840,
46408694476425320,
52147813212265369,
50562044731929097,
40307598235570422,
61609408517884239,
46289056982465459,
61665595776411056,
61791995892334620,
61902216480293076,
46342872857986352,
39994979923124554,
40115275666707916,
51597933363073024,
36840674718107653,
62014978869324087,
43465354272192590,
59167827786292663,
45381596566092121,
65568025763842975,
36054094376577089,
41640730560606276,
48713949009006596,
37313597544435789,
44351919709018531]

def segment2_9 : List Nat := [
62435955206115021,
36712240267057167,
61875084008476875,
42145888965318666,
59305544728493357,
49998051559791119,
66698403501018033,
47898601500981400,
62170958162564805,
45071276296911170,
46217843779510446,
39600897472142027,
41766403359486287,
48642746864644576,
52771502517545005,
47177227949678004,
37032445808896168,
40874561985988653,
38685312239128201,
42883462870940244,
39507007602245794,
45402178111445455,
36455002201682836,
39524634701799783,
36063982337783412,
51668297074094117,
48056828934621605,
65182346215421365,
36054094376577089,
65253026729850948,
42921594074847270,
61840537572890045,
50908498418399345,
61681277821160889,
46603387125600641,
56225096637055170,
42123755557872732,
58444353929110108,
40733714230895548,
38106193019691233,
36134667971199208,
59167825385761653,
43481640473295193,
37278569525495135,
37175133622917452,
37225078022209653,
36216514642630671,
38755788982507691,
38028079643941290,
62223971542685919,
40942112439503005,
38862238964888137,
37578979959802096,
61912337104079105,
61774147489822921,
39741118533714881,
61815550701644456,
38705498790389958,
48970386385451019,
59993027833783639,
36610596837565050,
44624837267919703,
53420964667549276,
40057409705013738,
45723700167127595,
36930697991104743,
48818525472658139,
40397869787039793,
53323766868462555,
49248939192264954,
64628694228976101,
38568403317917887,
48906502882587617,
37085961063952605,
39427276924182748]

def segment2_10 : List Nat := [
40515587423819969,
44740878743230737,
61865253651048784,
58589265814408799,
43894741875577642,
64523165925490867,
62148277435542974,
40110906231064010,
51668293517316096,
36141970713475189,
41500365719577461,
38144747516827655,
45934248104020535,
46734254660536926,
59167826234248261,
43446456101206361,
61736853892314561,
41178541742557411,
60116147614072279,
38802720247482705,
53709214900752881,
38707731856353298,
39982096877786759,
45494398406293617,
60257870259712123,
46802920050657404,
62404014760318033,
36441062411214849,
39600337920741531,
36417843801544719,
40427320179943525,
39717342492055818,
59341426294981995,
39313563880118738,
60466135900704395,
36095979676428437,
55438229087967551,
50966737281634422,
46057426713059407,
42047635688936037,
52588064489239437,
47457080207863233,
39302035123947883,
50990651424690790,
37313600361766155,
45318115944687684,
45828911238289693,
51022539867187530,
52552362296444509,
49214667031304807,
36991441449604189,
42012004957112422,
59237049991676169,
47863606031534713,
64588256173010263,
40252305186198359,
40550745757642961,
39577464861198769,
59182419853487583,
47195042609992037,
38615132792359060,
42954237764114496,
60028212478756195,
41044376782848182,
36754285761439974,
54103868708821707,
51668293362571882,
36838355414788102,
48889124391762231,
36897059119736882,
39917875758156505,
36510082716018703,
41623150298925371,
37577768397439275,
48995725127891059]

def segment2_11 : List Nat := [
49174841619052558,
62594149917085696,
43507359875597661,
39886794345310524,
46900774963259527,
36043739252990171,
67189250890062442,
61997776528166912,
36030790236352688,
37053224278976828,
44315010670905817,
36154613984827427,
62113088907936051,
36206205345288244,
41570569552058437,
36664847333519397,
51088052289804462,
36063982364493992,
51668297074094117,
42127093683264105,
61769796333415721,
42849901824813739,
60537613257876949,
40019071691618642,
59939787608139407,
36054094376577077,
65532483139037252,
36709232383289493,
61875084008476875,
44228224639199534,
38755788982508987,
40719959141865681,
39109866816568619,
48989284835719547,
60360601213650225,
39630189883898340,
61681276398626265,
47201109129728151,
38615132792359108,
47324930643466352,
59765515090677059,
43183088900250005,
65444157661230725,
36224030206116198,
59797507647039639,
38887579812776159,
36679725082951857,
46890812283004934,
59271052467555619,
48056828934621605,
51808988391648693,
42909085678575617,
61840537572890045,
40709650045823323,
61913234206678315,
45487115502979808,
61786829523281331,
36224015416996436,
62015145299241113,
56231018193072242,
45815108150092892,
42405657682138202,
36029812637664140,
37035614906800187,
44244650525004245,
41154542126463058,
49030187048059623,
37633774914046482,
49207466453665964,
39760162891178040,
51882291996622871,
40110906232458060,
51668293517316096,
36141970713475189,
41500365719577461]

def segment2_12 : List Nat := [
38144747516827655,
45934248104020535,
46734254660536926,
53887069454535749,
40030050411608321,
62331629679156705,
41154542126463058,
52622698040416999,
42780890940828677,
53709214900754041,
39165128693508114,
39137704336489703,
43770364123511067,
62473110238077049,
46802920050657404,
49279504096021585,
36059267729459800,
39600340936460356,
42732287578036237,
47767536393108458,
36094467697269120,
55438229087967551,
50966737281634422,
46057426713059407,
37508851689476709,
52588064421883975,
37879097424599583,
40995068483729546,
41878174427965636,
55649938008881739,
37912784708716610,
53957451997806667,
45252163362973843,
55121615088991147,
51097580970633965,
47732359801553064,
54157486581041295,
36154476582875298,
43302144572410024,
49030189774906243,
49231630654478768,
36453999262443780,
37684258810150342,
40058619882029297,
38453232889768277,
58534343715771631,
43324771116980353,
62348009698190214,
47096309844783644,
37601125461555430,
46539384379492842,
49207468887393527,
37024836808391433,
40327057029051108,
44017339314118981,
36504379632736499,
44269940844664944,
65078662643654261,
47618664804725257,
62120784303392810,
36030790236221508,
36141986608132197,
69861027658863477,
36597373673961564,
38112038194715273,
46459935621528156,
47517147707137926,
48894278374287573,
47376006223726987,
36802915377883184,
65426647192494723,
47735297326921938,
37473985281132420,
38845342732847382,
40199133814073501]

def segment2_13 : List Nat := [
43229645353289969,
59869719629284685,
42672967308831098,
47393608537560715,
36224012770390376,
59835861713381529,
40878255551236454,
55697844594347657,
55108455314436686,
55777027026936954,
37805608309769304,
45759253914789926,
39340844839418043,
55054578971793955,
53753383946927085,
37564501697868851,
46659539904424889,
46358266763364423,
43919626014341873,
55510347797183045,
53766540307339633,
55142580648014913,
42557958999371965,
41119991571286209,
52927186877975348,
56321285313938529,
44253886165430636,
36787375310874806,
52856749430459382,
55810639504852073,
53922427262178298,
37507010738934034,
37383722185523432,
62155913909841353,
36154613986900046,
46004599685101875,
46694498407917689,
55262283639749705,
40417730651888225,
53288883135626201,
37263677813856472,
37564497432070799,
46657888488548428,
42983992479825991,
36878762578590449,
47340950633003397,
40992568452585500,
39988426024454417,
36857151140821046,
53709214900753873,
40940393186060413,
55614580755333705,
36417294032840139,
53659440691300453,
38195376107182132,
46180558146050623,
36382926159645284,
46057426713060802,
40446746758894181,
39760248105417030,
46831997511028841,
38390277266088218,
37190113515554984,
37349130888159305,
37145609702533648,
56108718732435497,
46852776648727344,
55967774925866107,
50298380108425898,
46428442283996263,
38281580411812563,
43085334674112673,
36559912852293788,
39513888731644550,
41536878016776203]

def segment2_14 : List Nat := [
37805608782701228,
62083490955323430,
37413744911722789,
49174844658587079,
40558708691253539,
67116670057899007,
40510347349018913,
51668300791354871,
48625120064546822,
44890424756560383,
41178541742557411,
46004599685103063,
43563089292011641,
46110198628455431,
38862660347081561,
37283031694233825,
37704464346351773,
63069642482089135,
39876667037419674,
54348073786939121,
46632480537082703,
69916440669906671,
38827406726903246,
44634606922277081,
39627833916508880,
53925885916823001,
51063582726572710,
38462193058074199,
48713390499389536,
37595747834857549,
39973805797398786,
62402513776779755,
54014446056495275,
38879072348054525,
36785339033362654,
49030187123353811,
45578906926815664,
53834317192872965,
49223142992269769,
40058619932350724,
43584341099944120,
64658599164154893,
47793186372262017,
38094329479857155,
36033753931584975,
37225074315776897,
36417843802119081,
62435950304063589,
38686011329476731,
39366504395044318,
38616446628495561,
38052712702190125,
43617337802381419,
54293180736107531,
61990090456652439,
36063982364373046,
51668297074094117,
36597373673961564,
47588119029160585,
41271992884431020,
37225078022209653,
36439009660393510,
39638246241765531,
39249516118174066,
39760248105417101,
36521576685910311,
42872572404130179,
36559912852269085,
39513888731644550,
41536878016776203,
36030796066555345,
36124360066541570,
62083490955324281,
37413744911722789,
48783564464037319]

def segment2_15 : List Nat := [
36474863939401752,
37512417903180499,
36054094376577322,
43261479645919300,
37341434093201558,
48924391006759133,
37851057556383834,
58108521245966493,
37325817212401759,
38391018084672678,
37139029111947343,
39952825408765993,
36278602254039276,
38035795373773535,
39127092331612288,
58019962585106849,
39584377646355129,
43119642100918281,
61972478801258675,
45622989797982440,
37512419278920427,
62229997033023562,
38991637766848688,
37864854438351878,
39782392315330617,
41752605819881615,
40111633544102629,
37512421141571584,
37428845091317850,
57104863709545639,
36116758924378207,
36679728794448761,
41154542126463058,
67116670057898727,
40510347349018913,
36698175101277687,
37332105222595244,
63000479164616925,
36044028505450766,
39037147017120641,
36727560090933419,
36188570692022434,
40292454377101355,
36997244132433635,
38545499493615720,
39988422601286377,
38751197205137690,
63036838730191601,
44074782831376986,
49294019386900746,
39197387700306151,
40119048993884845,
49293308682805378,
36041659327144167,
66595300219239154,
62390405309108224,
62295918220674839,
37037435729529869,
48079447585691969,
36036714623694905,
53928977642932909,
54240747084670976,
46448388417491156,
62083489102010368,
37413744911722789,
41429659568666055,
36457237397821491,
48748165335190231,
54216430722648535,
46004599685103305,
44126039245432953,
53571801288961001,
40079768185411891,
45688893743684137,
38577014043646140]

def segment2_16 : List Nat := [
45899657158945761,
41750527342446639,
66521851236905701,
36258964358439227,
38087160519241963,
44362640110082272,
46145361894448845,
41469739421104436,
41552784029426673,
38017899893817398,
48959174327013599,
36491375981001452,
39899600601928412,
46496878170641128,
46110193746544727,
41944834044291103,
53658583598100973,
37227351087894655,
45828907680880829,
39374294351014705,
39427276588575278,
43106090052966593,
54263108521056607,
50390962236991556,
51597936936626176,
36154613983946754,
44350401226594611,
36648569533278265,
62014978869324243,
44415382419564860,
67151864034559477,
45647248497821949,
50232188566064875,
36792176377641172,
63069643631726803,
36507918139295791,
41623150298925371,
37173148118130688,
39952602565263585,
36677380947736630,
67258077602871775,
37736716916678693,
62118455964684459,
36387625228032171,
38879067282230722,
50630372802836564,
62329857257984811,
38105139567104084,
46004599685101568,
36121594595223673,
51635741264161657,
46697247162476550,
55262283639749705,
40079768185608801,
45688893743684137,
40417730650773692,
53288883135626201,
41196029548075224,
62048316422743493,
42849835328407779,
62929429005411797,
36939100157098238,
48818525472658139,
37477566903666737,
49141464156932847,
49335491175594275,
69402565755104039,
54135342005955311,
65182346215421565,
43090213875583464,
39767233496922705,
46796219938382860,
46180557280773201,
38202113163208726,
62435949157575231]

def segment2_17 : List Nat := [
42785940377786477,
62963903449028219,
39982185787087200,
51882285909582315,
44263752745953390,
53499077812926069,
39411316495419565,
44773468348186113,
36581825674602621,
46057430015218669,
46821415778504721,
40427316756872266,
37227490607386742,
40481785066510525,
37508851687390033,
45828908562546759,
46850973419858250,
42420339233961083,
42067960518338756,
55121614954908555,
39381185065052909,
61984525492087342,
49260441129840829,
37912825015869603,
40167110701779199,
39969916937979347,
44283786217322898,
62982385981242879,
41889057399568497,
65323784185344172,
38580412032993660,
49279504341848153,
37090763080296655,
50138472064860380,
37893775179307313,
69493311652134918,
40694918854433456,
36736212736366445,
49100951155820755,
65059212558775927,
46128380777238978,
39126007294763018,
50367880344350774,
45646887979137780,
62860975741153003,
44618810092243181,
39767233530727217,
40286304499832875,
37233968218863331,
36945609382778890,
50297002625686987,
37332105222596055,
63000479667630301,
37548710316960109,
38898857400292130,
44804861438990877,
52115924844717070,
36063985151050050,
41500363303434277,
41507655362791429,
51563697440568183,
36054306811345427,
41640730560606276,
37191067149914116,
51738777647650889,
42739065017034783,
40709333167750122,
44156997209680124,
52182995041862557,
44473392388780329,
36980293235767430,
36141986608054390,
62506987086156661,
41178541742541557,
66555301575179735]

def segment2_18 : List Nat := [
37398320397048842,
62155913909841353,
54275459976673358,
57122649109621145,
38281582367115311,
40550745757642913,
49095110579521712,
52376520052268751,
36434001420802575,
40163073125798043,
38662771831527691,
62242458608520669,
41220451888074987,
40022773044953095,
38476885847492749,
66523266227796371,
44375372121024691,
39776302895941314,
45083945375504606,
41923923533516974,
37613442814878734,
57052285708665005,
40190775254626435,
48097578374508584,
36141986608054449,
62506987086156661,
41178541742541557,
41429659568666071,
49317316451072082,
53887067994266345,
41016125992990977,
38161231592401071,
43794656238958971,
62404015095464689,
36417843801235457,
41640736432892005,
40165657998692503,
38457421593249954,
37190096637675688,
53818211061385289,
40576284083300419,
53975054714782715,
37332922206183694,
53709211401623637,
44785077294422134,
51124242008600576,
37701577988900015,
39148506647006043,
48097043094208559,
36996955733622961,
57129198409689088,
36141986610485725,
49141461177865077,
41062799367583790,
62860975994341251,
40494816898267424,
67189255013135865,
62397503810108388,
43232910614527767,
37835378227183067,
57034499216799913,
39020199168794720,
69955327312783447,
42415525669384784,
62963903449205149,
46338445383324308,
60934634875822491,
41578032209188891,
41623154612030180,
37209295913459712,
37788041737768984,
38423267329247510,
39741117680111857,
38053247705360525,
39952602565263597]

def segment2_19 : List Nat := [
39876140534139056,
43119649652424433,
53631729616230642,
68072746523754261,
50874258526566767,
38390368723422438,
62487797281876051,
43190851596127627,
53659638322205673,
40586754374600964,
62552365282400289,
36997352844633475,
45969423877787648,
38150057599794010,
53394417335384631,
40435288339564793,
45794431475303381,
40097325834651878,
44785077989007909,
41600616374356045,
62230946996450765,
37420031845349804,
39055482660474023,
54347185248184410,
46145360980127812,
38250369373153289,
37349130875697722,
51018963313777071,
53709212618104413,
37491233880232317,
58747617472583949,
37743735334791597,
44668490732380331,
51048876761172308,
44634610144195847,
39925200544958655,
45846870052234206,
39356066304553815,
54348070418149566,
38017633977137999,
54312899083665633,
36382878437636150,
39760248512562626,
43593669237807772,
36029272645760004,
46893478741088733,
59271052467555619,
42849835328407779,
60221692643452373,
37395156746038758,
62155913909841353,
37835994014038094,
56981770113185961,
37324771862067684,
39037894777832618,
36954973812205658,
37234014079878603,
36189145382836247,
60151348947603573,
62618295306479765,
40269321985065074,
50782466763917400,
52376522593815905,
47195042609701132,
40042848364275860,
38984345641588769,
60014213787314185,
44199433076349028,
41913509231811477,
36786138044076712,
61979179134898389,
8676866562]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2 ++ segment2_3 ++ segment2_4 ++ segment2_5 ++ segment2_6 ++ segment2_7 ++ segment2_8 ++ segment2_9 ++ segment2_10 ++ segment2_11 ++ segment2_12 ++ segment2_13 ++ segment2_14 ++ segment2_15 ++ segment2_16 ++ segment2_17 ++ segment2_18 ++ segment2_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → EntriesSat a boundary3 :=
  checkSeg_sound boundary2 11 segment2 boundary3 (by decide +kernel)
def segment3_0 : List Nat := [
37002878423027239,
49363677436930327,
36038364176541751,
38109376438975222,
39148506876194816,
45651723731113448,
36031145254914166,
36160902806090275,
36698168168093696,
45651722884827623,
62669835070548086,
37806623716016199,
36029550698881062,
46637212045128227,
39995989593849332,
54359862332678198,
36037331249451233,
54073992663304951,
62965750714316800,
44281880509416959,
40837983573081117,
54377448421190234,
36035701107793927,
50203529570171923,
62734680426760192,
50630927671362347,
37572330957401584,
62698554487965903,
50309102817995557,
39008780550748916,
54395781396792111,
39853317156765936,
40259889561574950,
54395039741829214,
36033759921062128,
51822062301588316,
63384646810525696,
46796223507596369,
51822061781394453,
36124360066541570,
36030270285024121,
37813003785217045,
62821885630523392,
36945063959332299,
39046045907279356,
51175670544312491,
36033742745114725,
55446344680287069,
54453064682891264,
51153230092043714,
62201474930865617,
37396083909749052,
36031500658976201,
36840674716941813,
36030194993078583,
39767342878430231,
62911570444859392,
37878680193597578,
38891847988300825,
54465408881641640,
36029035364571348,
37322046321370136,
63086146672902144,
43628703099388915,
36196137537052189,
62927256877587244,
36038604732469459,
53968458039221754,
63668337806200832,
50384652300452971,
67052849037071390,
54548968712395298,
62929429139551985,
41126096404970525,
62860976957490921]

def segment3_1 : List Nat := [
40770167955786768,
63015924493512704,
54590842639221062,
63034960028625889,
39479180605260765,
40770166037933568,
63015210976289082,
36037307518615878,
40435253984030207,
53359243289869269,
39925204366842104,
54003613111920134,
63094390286961679,
53887069168602099,
36763332004273667,
63191674002612224,
39907588447404302,
53845334975587849,
63173544815686382,
36029686217267241,
40598455382996488,
63597334192211968,
41483263889375823,
37849871744695840,
63226324049746643,
36044024876863747,
41110543409819147,
67052856491960039,
41779101223574050,
67215447908869154,
54641330212641133,
36029585200140508,
46122443890680866,
63368128232495104,
46760765092267085,
37642991760043553,
63314279967796750,
45969423877788221,
38144805071621648,
63438507594725943,
46751902355948618,
55481524531954755,
46699070288461332,
36030399194016841,
41003185725363733,
63477886076628992,
37226667843780797,
39310048954048025,
63455016259758187,
36033588198670618,
56220538406039064,
63530666933929984,
46868036203840573,
41051683964546586,
55974161288348466,
63570135337791003,
46439244128908387,
63658405526699552,
56220542536063533,
63737484485570085,
26448904657481]

def segment3 : List Nat := segment3_0 ++ segment3_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked3 : ∀ a, EntriesSat a boundary3 → False :=
  checkLast_sound boundary3 11 segment3 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked3 a (checked2 a (checked1 a (checked0 a ha)))
end PEqualNP.Outside.L_meta_138067.Certificate

namespace PEqualNP.Outside.L_meta_138067.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138067.Certificate
def row (j : Fin 10) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[40,131,14,48,19,22,11,65,68,96] : Array Nat).getD j.val 0).testBit v.val)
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
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 4)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 4)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 4))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 4)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 4)))) else (if n < 178 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)) else (if n < 179 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)) else (if n < 182 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)))) else (if n < 184 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)) else (if n < 185 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 7))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 7)) else (if n < 188 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 7)))) else (if n < 190 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 7)) else (if n < 191 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 7)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 2)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 2)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 2))))) else (if n < 201 then (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 2)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 2)))) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)) else (if n < 209 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 4))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 4)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 4)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 4)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 4)) else (if n < 218 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)))) else (if n < 220 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)) else (if n < 221 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5)) else (if n < 224 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)))) else (if n < 226 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 6)) else (if n < 227 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 6)) else (if n < 230 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 6)))) else (if n < 232 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 6)) else (if n < 233 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 0))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 0)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 0)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 0)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 0)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 4)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 4)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 4))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 4)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 4)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 6))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 6)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 6)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 6)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 6)) else (if n < 266 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)))) else (if n < 268 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)) else (if n < 269 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)) else (if n < 272 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 0)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 0)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 0)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 0)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 1))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 1)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 1)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 1)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 1)) else (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 2)))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 2)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 2))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 2)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 2)))) else (if n < 298 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3)) else (if n < 299 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)) else (if n < 302 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3)))) else (if n < 304 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)) else (if n < 305 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6)) else (if n < 308 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)))) else (if n < 310 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)) else (if n < 311 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)) else (if n < 314 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 7)))) else (if n < 316 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 7)) else (if n < 317 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 7))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 7)) else (if n < 320 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 7)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 2)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 2)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 2)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 2)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 3))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 3)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 3)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 3)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 3)) else (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 5)))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 5)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 5))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 5)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 5)))) else (if n < 346 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else (if n < 347 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else (if n < 350 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)))) else (if n < 352 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else (if n < 353 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 7))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 7)) else (if n < 356 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 7)))) else (if n < 358 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 7)) else (if n < 359 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 7)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 0)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 0)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 0))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 0)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 0)))) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)) else (if n < 377 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)) else (if n < 386 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)))) else (if n < 388 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)) else (if n < 389 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)) else (if n < 392 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)))) else (if n < 394 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 7)) else (if n < 395 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 7)) else (if n < 398 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 7)))) else (if n < 400 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 7)) else (if n < 401 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 5)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 5)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 5)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 5)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 5)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)) else (if n < 428 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)))) else (if n < 430 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6)) else (if n < 431 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6)) else (if n < 434 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 7)))) else (if n < 436 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 7)) else (if n < 437 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 7))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 7)) else (if n < 440 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 7)))) else (if n < 442 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 1)) else (if n < 443 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 1)) else (if n < 446 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 1)))) else (if n < 448 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 1)) else (if n < 449 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 2))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 2)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 2)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 2)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 2)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3))))) else (if n < 465 then (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)))) else (if n < 466 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4)) else (if n < 467 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)) else (if n < 470 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)))) else (if n < 472 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)) else (if n < 473 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5))))) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)) else (if n < 476 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)))) else (if n < 478 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5)) else (if n < 479 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)) else (if n < 482 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 7)))) else (if n < 484 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 7)) else (if n < 485 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 7))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 7)) else (if n < 488 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 7)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)) else (if n < 506 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)))) else (if n < 508 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)) else (if n < 509 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)) else (if n < 512 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)))) else (if n < 514 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 4)) else (if n < 515 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 4)) else (if n < 518 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 4)))) else (if n < 520 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 4)) else (if n < 521 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)) else (if n < 524 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)))) else (if n < 526 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5)) else (if n < 527 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)) else (if n < 530 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 7)))) else (if n < 532 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 7)) else (if n < 533 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 7))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 7)) else (if n < 536 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 7)))) else (if n < 538 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 0)) else (if n < 539 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 0)) else (if n < 542 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 0)))) else (if n < 544 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 0)) else (if n < 545 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 1))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 1)) else (if n < 548 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 1)))) else (if n < 550 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 1)) else (if n < 551 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 1)) else (if n < 554 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 2)))) else (if n < 556 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 2)) else (if n < 557 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 2))))) else (if n < 561 then (if n < 559 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 2)) else (if n < 560 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 2)))) else (if n < 562 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 3)) else (if n < 563 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 3)) else (if n < 566 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 3)))) else (if n < 568 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 3)) else (if n < 569 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 4))))) else (if n < 573 then (if n < 571 then ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 4)) else (if n < 572 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 4)))) else (if n < 574 then ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 4)) else (if n < 575 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 4)) else (if n < 578 then ((rankedSelect C (row 9) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 9) 0 true) && (rankedBare C 0 true 7)))) else (if n < 580 then ((rankedSelect C (row 9) 1 false) && (rankedBare C 1 false 7)) else (if n < 581 then ((rankedSelect C (row 9) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 9) 2 false) && (rankedBare C 2 false 7))))) else (if n < 585 then (if n < 583 then ((rankedSelect C (row 9) 2 true) && (rankedBare C 2 true 7)) else (if n < 584 then ((rankedSelect C (row 9) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 9) 3 true) && (rankedBare C 3 true 7)))) else (if n < 586 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else (if n < 587 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)))))) else (if n < 594 then (if n < 591 then (if n < 589 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else (if n < 590 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)))) else (if n < 592 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else (if n < 593 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true))))) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 596 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 598 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 599 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 602 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 604 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 605 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 608 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 610 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 611 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 618 then (if n < 615 then (if n < 613 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 614 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 616 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 617 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 621 then (if n < 619 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 620 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 622 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 623 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 636 then (if n < 630 then (if n < 627 then (if n < 625 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 626 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 628 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 629 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 633 then (if n < 631 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 632 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 634 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 635 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 642 then (if n < 639 then (if n < 637 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 638 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 640 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 641 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 645 then (if n < 643 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 644 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 646 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 647 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 649 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 650 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 652 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 653 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 656 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 658 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 659 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)) else (if n < 662 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)))) else (if n < 664 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)) else (if n < 665 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 668 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 670 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 671 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 684 then (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 674 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 676 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 677 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 680 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 682 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 683 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 690 then (if n < 687 then (if n < 685 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 686 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 688 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 689 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 693 then (if n < 691 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 692 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 694 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 695 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 697 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 698 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 700 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 701 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 704 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 706 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 707 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 710 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 712 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 713 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 716 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 718 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 719 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 732 then (if n < 726 then (if n < 723 then (if n < 721 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 722 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 724 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 725 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 729 then (if n < 727 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 728 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 730 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 731 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 734 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 736 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 737 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 740 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 742 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 743 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then (if n < 750 then (if n < 747 then (if n < 745 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 746 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 748 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 749 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 753 then (if n < 751 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 752 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 754 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 755 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 762 then (if n < 759 then (if n < 757 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 758 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 760 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 761 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 765 then (if n < 763 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 764 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 766 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 767 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then (if n < 774 then (if n < 771 then (if n < 769 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 770 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 772 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 773 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 777 then (if n < 775 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 776 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 778 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 779 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 786 then (if n < 783 then (if n < 781 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 782 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 784 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 785 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 788 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 790 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 791 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 794 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 796 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 797 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 801 then (if n < 799 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 800 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 802 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 803 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 810 then (if n < 807 then (if n < 805 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 806 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 808 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 809 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 813 then (if n < 811 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 812 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 814 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 815 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 822 then (if n < 819 then (if n < 817 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 818 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 820 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 821 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 825 then (if n < 823 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 824 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 826 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 827 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 834 then (if n < 831 then (if n < 829 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 830 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 832 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 833 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 837 then (if n < 835 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 836 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 838 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 839 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 852 then (if n < 846 then (if n < 843 then (if n < 841 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 842 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 844 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 845 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 849 then (if n < 847 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 848 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)))) else (if n < 850 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 851 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 858 then (if n < 855 then (if n < 853 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 854 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 856 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 857 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 861 then (if n < 859 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 860 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 862 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 863 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 870 then (if n < 867 then (if n < 865 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 866 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 868 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 869 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 873 then (if n < 871 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 872 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 874 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 875 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 882 then (if n < 879 then (if n < 877 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 878 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 880 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 881 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 885 then (if n < 883 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 884 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 886 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 887 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then (if n < 889 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 890 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 892 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 893 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 897 then (if n < 895 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 896 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 898 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 899 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 906 then (if n < 903 then (if n < 901 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 902 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 904 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 905 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 909 then (if n < 907 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 908 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 910 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 911 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 924 then (if n < 918 then (if n < 915 then (if n < 913 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 914 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 916 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 917 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 921 then (if n < 919 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 920 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 922 then ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 923 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 8) 0 false)) else ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 8) 1 true)))))) else (if n < 930 then (if n < 927 then (if n < 925 then ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 8) 1 false)) else (if n < 926 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 8) 2 true)) else ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 8) 2 false)))) else (if n < 928 then ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 8) 3 true)) else (if n < 929 then ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 8) 3 false)) else ((rankedSelect C (row 7) 0 false) && (rankedSelect C (row 9) 0 true))))) else (if n < 933 then (if n < 931 then ((rankedSelect C (row 7) 0 true) && (rankedSelect C (row 9) 0 false)) else (if n < 932 then ((rankedSelect C (row 7) 1 false) && (rankedSelect C (row 9) 1 true)) else ((rankedSelect C (row 7) 1 true) && (rankedSelect C (row 9) 1 false)))) else (if n < 934 then ((rankedSelect C (row 7) 2 false) && (rankedSelect C (row 9) 2 true)) else (if n < 935 then ((rankedSelect C (row 7) 2 true) && (rankedSelect C (row 9) 2 false)) else ((rankedSelect C (row 7) 3 false) && (rankedSelect C (row 9) 3 true)))))))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 948 then (if n < 942 then (if n < 939 then (if n < 937 then ((rankedSelect C (row 7) 3 true) && (rankedSelect C (row 9) 3 false)) else (if n < 938 then ((rankedSelect C (row 8) 0 false) && (rankedSelect C (row 9) 0 true)) else ((rankedSelect C (row 8) 0 true) && (rankedSelect C (row 9) 0 false)))) else (if n < 940 then ((rankedSelect C (row 8) 1 false) && (rankedSelect C (row 9) 1 true)) else (if n < 941 then ((rankedSelect C (row 8) 1 true) && (rankedSelect C (row 9) 1 false)) else ((rankedSelect C (row 8) 2 false) && (rankedSelect C (row 9) 2 true))))) else (if n < 945 then (if n < 943 then ((rankedSelect C (row 8) 2 true) && (rankedSelect C (row 9) 2 false)) else (if n < 944 then ((rankedSelect C (row 8) 3 false) && (rankedSelect C (row 9) 3 true)) else ((rankedSelect C (row 8) 3 true) && (rankedSelect C (row 9) 3 false)))) else (if n < 946 then (lessPrefix C 0 1 1) else (if n < 947 then (lessPrefix C 0 1 2) else (lessPrefix C 0 1 3))))) else (if n < 954 then (if n < 951 then (if n < 949 then (lessPrefix C 0 1 4) else (if n < 950 then (lessPrefix C 0 1 5) else (lessPrefix C 0 1 6))) else (if n < 952 then (lessPrefix C 0 1 7) else (if n < 953 then (lessPrefix C 0 1 8) else (lessPrefix C 0 1 9)))) else (if n < 957 then (if n < 955 then (lessPrefix C 0 1 10) else (if n < 956 then (lessPrefix C 0 1 11) else (lessPrefix C 0 1 12))) else (if n < 958 then (lessPrefix C 0 1 13) else (if n < 959 then (lessPrefix C 0 1 14) else (lessPrefix C 0 1 15))))))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 972 then (if n < 966 then (if n < 963 then (if n < 961 then (lessPrefix C 0 1 16) else (if n < 962 then (lessPrefix C 1 2 1) else (lessPrefix C 1 2 2))) else (if n < 964 then (lessPrefix C 1 2 3) else (if n < 965 then (lessPrefix C 1 2 4) else (lessPrefix C 1 2 5)))) else (if n < 969 then (if n < 967 then (lessPrefix C 1 2 6) else (if n < 968 then (lessPrefix C 1 2 7) else (lessPrefix C 1 2 8))) else (if n < 970 then (lessPrefix C 1 2 9) else (if n < 971 then (lessPrefix C 1 2 10) else (lessPrefix C 1 2 11))))) else (if n < 978 then (if n < 975 then (if n < 973 then (lessPrefix C 1 2 12) else (if n < 974 then (lessPrefix C 1 2 13) else (lessPrefix C 1 2 14))) else (if n < 976 then (lessPrefix C 1 2 15) else (if n < 977 then (lessPrefix C 1 2 16) else (lessPrefix C 2 3 1)))) else (if n < 981 then (if n < 979 then (lessPrefix C 2 3 2) else (if n < 980 then (lessPrefix C 2 3 3) else (lessPrefix C 2 3 4))) else (if n < 982 then (lessPrefix C 2 3 5) else (if n < 983 then (lessPrefix C 2 3 6) else (lessPrefix C 2 3 7))))))
noncomputable def part41 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 988 then (if n < 986 then (if n < 985 then (lessPrefix C 2 3 8) else (lessPrefix C 2 3 9)) else (if n < 987 then (lessPrefix C 2 3 10) else (lessPrefix C 2 3 11))) else (if n < 990 then (if n < 989 then (lessPrefix C 2 3 12) else (lessPrefix C 2 3 13)) else (if n < 991 then (lessPrefix C 2 3 14) else (if n < 992 then (lessPrefix C 2 3 15) else (lessPrefix C 2 3 16)))))
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else if n < 624 then part25 C n else if n < 648 then part26 C n else if n < 672 then part27 C n else if n < 696 then part28 C n else if n < 720 then part29 C n else if n < 744 then part30 C n else if n < 768 then part31 C n else if n < 792 then part32 C n else if n < 816 then part33 C n else if n < 840 then part34 C n else if n < 864 then part35 C n else if n < 888 then part36 C n else if n < 912 then part37 C n else if n < 936 then part38 C n else if n < 960 then part39 C n else if n < 984 then part40 C n else part41 C n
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
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 0 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 2))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 0 2 (by decide)),
    toClause (away C h 0 0 false 3 (by decide)),
    toClause (away C h 0 1 false 3 (by decide)),
    toClause (away C h 0 2 false 3 (by decide)),
    toClause (away C h 0 3 false 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 4))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 0 4 (by decide)),
    toClause (away C h 0 0 false 5 (by decide)),
    toClause (away C h 0 1 false 5 (by decide)),
    toClause (away C h 0 2 false 5 (by decide)),
    toClause (away C h 0 3 false 5 (by decide)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedBare C 0 true 6)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedBare C 2 true 6)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 0 6 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (away C h 1 2 false 0 (by decide)),
    toClause (away C h 1 2 true 0 (by decide)),
    toClause (away C h 1 3 false 0 (by decide)),
    toClause (away C h 1 3 true 0 (by decide)),
    toClause (away C h 1 1 false 1 (by decide)),
    toClause (away C h 1 2 false 1 (by decide)),
    toClause (away C h 1 2 true 1 (by decide)),
    toClause (away C h 1 3 true 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 2)),
    toClause (andIntro (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 2))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 1 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 3))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 1 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 4))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 4)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 4)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 1 4 (by decide)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedBare C 1 true 5)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedBare C 2 false 5))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 1) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 1 5 (by decide)),
    toClause (away C h 1 0 true 7 (by decide)),
    toClause (away C h 1 1 false 7 (by decide)),
    toClause (away C h 1 1 true 7 (by decide)),
    toClause (away C h 1 2 false 7 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 1),
    toClause (excludeSide C (row 2) 2),
    toClause (excludeSide C (row 2) 3),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 0))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 2 0 (by decide)),
    toClause (away C h 2 0 true 1 (by decide)),
    toClause (away C h 2 2 false 1 (by decide)),
    toClause (away C h 2 2 true 1 (by decide)),
    toClause (away C h 2 3 false 1 (by decide)),
    toClause (away C h 2 3 true 1 (by decide)),
    toClause (away C h 2 0 false 2 (by decide)),
    toClause (away C h 2 0 true 2 (by decide)),
    toClause (away C h 2 1 false 2 (by decide))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 1 true 2 (by decide)),
    toClause (away C h 2 2 false 2 (by decide)),
    toClause (away C h 2 2 true 2 (by decide)),
    toClause (away C h 2 3 false 2 (by decide)),
    toClause (away C h 2 3 true 2 (by decide)),
    toClause (away C h 2 0 false 3 (by decide)),
    toClause (away C h 2 0 true 3 (by decide)),
    toClause (away C h 2 1 false 3 (by decide)),
    toClause (away C h 2 1 true 3 (by decide)),
    toClause (away C h 2 2 false 3 (by decide)),
    toClause (away C h 2 2 true 3 (by decide)),
    toClause (away C h 2 3 true 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 4))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 4)),
    toClause (andIntro (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 4)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 4)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 2 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 2 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedBare C 1 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedBare C 1 true 6))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 2 6 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (excludeSide C (row 3) 2),
    toClause (excludeSide C (row 3) 3),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 3 0 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 3 1 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 2)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 2)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 2))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 3 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedBare C 1 false 3))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 3 3 (by decide)),
    toClause (away C h 3 0 false 4 (by decide)),
    toClause (away C h 3 0 true 4 (by decide)),
    toClause (away C h 3 1 false 4 (by decide)),
    toClause (away C h 3 1 true 4 (by decide)),
    toClause (away C h 3 2 false 4 (by decide)),
    toClause (away C h 3 3 false 4 (by decide)),
    toClause (away C h 3 3 true 4 (by decide))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 0 true 5 (by decide)),
    toClause (away C h 3 1 true 5 (by decide)),
    toClause (away C h 3 2 false 5 (by decide)),
    toClause (away C h 3 2 true 5 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (away C h 4 2 false 0 (by decide)),
    toClause (away C h 4 2 true 0 (by decide)),
    toClause (away C h 4 3 false 0 (by decide)),
    toClause (away C h 4 3 true 0 (by decide)),
    toClause (away C h 4 1 false 1 (by decide)),
    toClause (away C h 4 2 false 1 (by decide)),
    toClause (away C h 4 2 true 1 (by decide)),
    toClause (away C h 4 3 true 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 2))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 4 2 (by decide)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedBare C 0 true 3))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 3)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedBare C 2 true 3)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 3)),
    toClause (andRight (rankedSelect C (row 4) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 4 3 (by decide)),
    toClause (away C h 4 0 false 4 (by decide)),
    toClause (away C h 4 0 true 4 (by decide)),
    toClause (away C h 4 1 false 4 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 1 true 4 (by decide)),
    toClause (away C h 4 2 false 4 (by decide)),
    toClause (away C h 4 2 true 4 (by decide)),
    toClause (away C h 4 3 true 4 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (excludeSide C (row 5) 2),
    toClause (excludeSide C (row 5) 3),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 0))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 5 0 (by decide)),
    toClause (away C h 5 2 false 1 (by decide)),
    toClause (away C h 5 2 true 1 (by decide)),
    toClause (away C h 5 3 false 1 (by decide)),
    toClause (away C h 5 3 true 1 (by decide)),
    toClause (away C h 5 0 false 2 (by decide)),
    toClause (away C h 5 0 true 2 (by decide)),
    toClause (away C h 5 1 false 2 (by decide)),
    toClause (away C h 5 1 true 2 (by decide)),
    toClause (away C h 5 2 false 2 (by decide)),
    toClause (away C h 5 2 true 2 (by decide)),
    toClause (away C h 5 3 false 2 (by decide)),
    toClause (away C h 5 3 true 2 (by decide))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 3)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 3)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 5 3 (by decide))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 5 0 false 4 (by decide)),
    toClause (away C h 5 0 true 4 (by decide)),
    toClause (away C h 5 1 false 4 (by decide)),
    toClause (away C h 5 1 true 4 (by decide)),
    toClause (away C h 5 2 false 4 (by decide)),
    toClause (away C h 5 2 true 4 (by decide)),
    toClause (away C h 5 3 false 4 (by decide)),
    toClause (away C h 5 3 true 4 (by decide)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 5)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 5)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 5))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 5 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 6)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedBare C 0 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedBare C 0 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedBare C 1 false 6)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedBare C 1 true 6)),
    toClause (andRight (rankedSelect C (row 5) 2 false) (rankedBare C 2 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedBare C 2 true 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedBare C 3 false 6)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedBare C 3 true 6)),
    toClause (covering C h 5 6 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (away C h 6 2 false 0 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 true 0 (by decide)),
    toClause (away C h 6 3 false 0 (by decide)),
    toClause (away C h 6 3 true 0 (by decide)),
    toClause (away C h 6 1 false 1 (by decide)),
    toClause (away C h 6 1 true 1 (by decide)),
    toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 true 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 6 2 (by decide)),
    toClause (away C h 6 0 false 3 (by decide)),
    toClause (away C h 6 0 true 3 (by decide)),
    toClause (away C h 6 1 false 3 (by decide)),
    toClause (away C h 6 1 true 3 (by decide)),
    toClause (away C h 6 2 false 3 (by decide)),
    toClause (away C h 6 2 true 3 (by decide)),
    toClause (away C h 6 3 true 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 4))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 4)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 4)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 4)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 6 4 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 5)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 5))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 5)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 5)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 5)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 6 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedBare C 0 false 7)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedBare C 0 true 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 7)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedBare C 1 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedBare C 1 true 7)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedBare C 2 false 7))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedBare C 2 true 7)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedBare C 3 false 7)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedBare C 3 true 7)),
    toClause (covering C h 6 7 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 1),
    toClause (excludeSide C (row 7) 2),
    toClause (away C h 7 2 false 0 (by decide)),
    toClause (away C h 7 2 true 0 (by decide)),
    toClause (away C h 7 3 false 0 (by decide)),
    toClause (away C h 7 3 true 0 (by decide)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 1))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 1)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 7 1 (by decide)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 2)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 2)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 2)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 2)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 2))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 7 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 3)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 7 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 4))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 4)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 4)),
    toClause (andRight (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 7 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 7) 0 false) (rankedBare C 0 false 5)),
    toClause (andRight (rankedSelect C (row 7) 0 true) (rankedBare C 0 true 5)),
    toClause (andRight (rankedSelect C (row 7) 1 false) (rankedBare C 1 false 5)),
    toClause (andLeft (rankedSelect C (row 7) 1 true) (rankedBare C 1 true 5))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 7) 2 false) (rankedBare C 2 false 5)),
    toClause (andLeft (rankedSelect C (row 7) 2 true) (rankedBare C 2 true 5)),
    toClause (andRight (rankedSelect C (row 7) 3 false) (rankedBare C 3 false 5)),
    toClause (andLeft (rankedSelect C (row 7) 3 true) (rankedBare C 3 true 5)),
    toClause (covering C h 7 5 (by decide)),
    toClause (away C h 7 1 false 6 (by decide)),
    toClause (away C h 7 2 false 6 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 2),
    toClause (excludeSide C (row 8) 3),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 0)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 0)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 0))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 0)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 0)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 0)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 8 0 (by decide)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 1)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 1)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 1)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 1))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 8 1 (by decide)),
    toClause (away C h 8 0 false 2 (by decide)),
    toClause (away C h 8 0 true 2 (by decide)),
    toClause (away C h 8 1 false 2 (by decide)),
    toClause (away C h 8 1 true 2 (by decide)),
    toClause (away C h 8 2 false 2 (by decide)),
    toClause (away C h 8 2 true 2 (by decide)),
    toClause (away C h 8 3 false 2 (by decide)),
    toClause (away C h 8 3 true 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 3)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 3)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 3))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 8 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 8) 0 false) (rankedBare C 0 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 8) 0 true) (rankedBare C 0 true 4)),
    toClause (andLeft (rankedSelect C (row 8) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 8) 1 true) (rankedBare C 1 true 4))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 8) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 2 true) (rankedBare C 2 true 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 4)),
    toClause (andRight (rankedSelect C (row 8) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 4)),
    toClause (andRight (rankedSelect C (row 8) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 8 4 (by decide)),
    toClause (away C h 8 0 false 6 (by decide)),
    toClause (away C h 8 1 false 6 (by decide)),
    toClause (away C h 8 1 true 6 (by decide)),
    toClause (away C h 8 2 false 6 (by decide)),
    toClause (away C h 8 3 false 6 (by decide)),
    toClause (excludeSide C (row 9) 0),
    toClause (excludeSide C (row 9) 1),
    toClause (excludeSide C (row 9) 2),
    toClause (excludeSide C (row 9) 3)⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 0)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 0)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 0)),
    toClause (andRight (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 0)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 0)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 0)),
    toClause (andLeft (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 0)),
    toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 0)),
    toClause (covering C h 9 0 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 1)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 1)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 1)),
    toClause (andRight (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 1)),
    toClause (andLeft (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 1)),
    toClause (andRight (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 1)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 1))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 1)),
    toClause (covering C h 9 1 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 2)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 2)),
    toClause (andLeft (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 2)),
    toClause (andRight (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 2)),
    toClause (andLeft (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 2)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 2)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 2)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 2)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 2)),
    toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 2)),
    toClause (covering C h 9 2 (by decide)),
    toClause (andRight (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 3))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 3)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 3)),
    toClause (andLeft (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 3)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 3)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 3)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 3)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 3)),
    toClause (andRight (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 3)),
    toClause (covering C h 9 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 9) 0 false) (rankedBare C 0 false 4)),
    toClause (andRight (rankedSelect C (row 9) 0 true) (rankedBare C 0 true 4)),
    toClause (andRight (rankedSelect C (row 9) 1 false) (rankedBare C 1 false 4)),
    toClause (andLeft (rankedSelect C (row 9) 1 true) (rankedBare C 1 true 4)),
    toClause (andRight (rankedSelect C (row 9) 2 false) (rankedBare C 2 false 4)),
    toClause (andLeft (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 4))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 9) 2 true) (rankedBare C 2 true 4)),
    toClause (andRight (rankedSelect C (row 9) 3 false) (rankedBare C 3 false 4)),
    toClause (andLeft (rankedSelect C (row 9) 3 true) (rankedBare C 3 true 4)),
    toClause (covering C h 9 4 (by decide)),
    toClause (away C h 9 0 true 5 (by decide)),
    toClause (away C h 9 1 true 5 (by decide)),
    toClause (away C h 9 0 false 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 1) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 1) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 1) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 1) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 1) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 1) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 1) 3 true))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 1) 3 false)),
    toClause (separating C h 0 1 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 2) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 2) 1 false)),
    toClause (andLeft (rankedSelect C (row 0) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 2) 2 false)),
    toClause (andLeft (rankedSelect C (row 0) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 2) 3 false)),
    toClause (separating C h 0 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 3) 0 true))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 3) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 3) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 3) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 3) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 3) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 3) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 3) 3 false)),
    toClause (separating C h 0 3 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 4) 2 false))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 0 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 0 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 6) 0 true))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 0) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 0 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 7) 2 false))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 0 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 0) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 0) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 0) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 0) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 0) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 0) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 0) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 0) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 0 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 2) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 2) 0 false))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 2) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 2) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 2) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 2) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 2) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 2) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 2) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 2) 3 false)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 2) 3 false)),
    toClause (separating C h 1 2 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 4) 1 true))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 1 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 5) 1 true))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 1 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 1) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 1) 2 false) (rankedSelect C (row 6) 2 true))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 1) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 1 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andLeft (rankedSelect C (row 1) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 1) 3 true) (rankedSelect C (row 7) 3 false)),
    toClause (separating C h 1 7 (by decide)),
    toClause (andLeft (rankedSelect C (row 1) 0 false) (rankedSelect C (row 8) 0 true))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 1) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 1) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 1) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 1) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 1) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 1) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 1) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 1 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andIntro (rankedSelect C (row 2) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 4) 1 false))⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 2 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andIntro (rankedSelect C (row 2) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 5) 1 false))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andIntro (rankedSelect C (row 2) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 2 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 6) 1 true))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andIntro (rankedSelect C (row 2) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 2 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 2) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 2) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 2) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 2) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 2) 1 false) (rankedSelect C (row 8) 1 true))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 2) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 2) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 2) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 2) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 2) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 2) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 2) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 2) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 2) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 2) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (andRight (rankedSelect C (row 2) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 2 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 4) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 4) 0 false))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 4) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 4) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 4) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 4) 2 false)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 4) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 4) 3 false)),
    toClause (separating C h 3 4 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 5) 0 false))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 3) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 3 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 3) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 3) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 3) 1 true) (rankedSelect C (row 8) 1 false))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 3) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 3) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 3) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 3) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 3 8 (by decide)),
    toClause (andRight (rankedSelect C (row 3) 0 false) (rankedSelect C (row 9) 0 true)),
    toClause (andLeft (rankedSelect C (row 3) 0 true) (rankedSelect C (row 9) 0 false)),
    toClause (andRight (rankedSelect C (row 3) 1 false) (rankedSelect C (row 9) 1 true)),
    toClause (andLeft (rankedSelect C (row 3) 1 true) (rankedSelect C (row 9) 1 false)),
    toClause (andLeft (rankedSelect C (row 3) 2 false) (rankedSelect C (row 9) 2 true)),
    toClause (andRight (rankedSelect C (row 3) 2 true) (rankedSelect C (row 9) 2 false)),
    toClause (andLeft (rankedSelect C (row 3) 3 false) (rankedSelect C (row 9) 3 true)),
    toClause (andRight (rankedSelect C (row 3) 3 true) (rankedSelect C (row 9) 3 false)),
    toClause (separating C h 3 9 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 5) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 5) 0 true))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 5) 0 false)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 5) 1 true)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 5) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 5) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 5) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 5) 3 true)),
    toClause (andLeft (rankedSelect C (row 4) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 5) 3 false)),
    toClause (separating C h 4 5 (by decide)),
    toClause (andLeft (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 4) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 4) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 4) 1 false) (rankedSelect C (row 6) 1 true))⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 4) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 4) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andRight (rankedSelect C (row 4) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 4) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andLeft (rankedSelect C (row 4) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andRight (rankedSelect C (row 4) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 4) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 4) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 4 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 6) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 6) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 6) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 6) 1 false))⟩
theorem satBlock61 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block61, ClauseSat (model C) c := by
  simp only [block61,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 6) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 6) 2 true)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 6) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedSelect C (row 6) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 6) 3 false)),
    toClause (separating C h 5 6 (by decide)),
    toClause (andLeft (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andRight (rankedSelect C (row 5) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andRight (rankedSelect C (row 5) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 5) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andLeft (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andRight (rankedSelect C (row 5) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true))⟩
theorem satBlock62 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block62, ClauseSat (model C) c := by
  simp only [block62,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight (rankedSelect C (row 5) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 5) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andRight (rankedSelect C (row 5) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 5) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andRight (rankedSelect C (row 5) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 5) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (andRight (rankedSelect C (row 5) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 5 8 (by decide)),
    toClause (andLeft (rankedSelect C (row 6) 0 false) (rankedSelect C (row 7) 0 true)),
    toClause (andRight (rankedSelect C (row 6) 0 true) (rankedSelect C (row 7) 0 false)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 7) 1 true)),
    toClause (andLeft (rankedSelect C (row 6) 1 true) (rankedSelect C (row 7) 1 false)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedSelect C (row 7) 2 true)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedSelect C (row 7) 2 false)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedSelect C (row 7) 3 true)),
    toClause (andRight (rankedSelect C (row 6) 3 true) (rankedSelect C (row 7) 3 false))⟩
theorem satBlock63 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block63, ClauseSat (model C) c := by
  simp only [block63,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 6 7 (by decide)),
    toClause (andRight (rankedSelect C (row 6) 0 false) (rankedSelect C (row 8) 0 true)),
    toClause (andLeft (rankedSelect C (row 6) 0 true) (rankedSelect C (row 8) 0 false)),
    toClause (andLeft (rankedSelect C (row 6) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 6) 1 false) (rankedSelect C (row 8) 1 true)),
    toClause (andRight (rankedSelect C (row 6) 1 true) (rankedSelect C (row 8) 1 false)),
    toClause (andLeft (rankedSelect C (row 6) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andRight (rankedSelect C (row 6) 2 false) (rankedSelect C (row 8) 2 true)),
    toClause (andLeft (rankedSelect C (row 6) 2 true) (rankedSelect C (row 8) 2 false)),
    toClause (andLeft (rankedSelect C (row 6) 3 false) (rankedSelect C (row 8) 3 true)),
    toClause (andLeft (rankedSelect C (row 6) 3 true) (rankedSelect C (row 8) 3 false)),
    toClause (separating C h 6 8 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock64 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block64, ClauseSat (model C) c := by
  simp only [block64,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 0) true (order C 3) true (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 1 (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) false (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock65 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block65, ClauseSat (model C) c := by
  simp only [block65,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 2 (order C 0) true (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) false (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) false (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) true (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) true (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 1) false (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 1) false (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 1) false (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 1) true (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 3 (order C 1) false (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 5 (order C 0) true (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 5 (order C 0) true (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 6 (order C 0) true (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide)))⟩
theorem satBlock66 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block66, ClauseSat (model C) c := by
  simp only [block66,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 8) (bitPrefix C (order C 1) 8) (digit C (order C 0) 8) (digit C (order C 1) 8) (orderedPrefix C 0 1 (by decide) 8 (by decide)) (orderedPrefix C 0 1 (by decide) 9 (by decide)))⟩
theorem satBlock67 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block67, ClauseSat (model C) c := by
  simp only [block67,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 5) (bitPrefix C (order C 2) 5) (digit C (order C 1) 5) (digit C (order C 2) 5) (orderedPrefix C 1 2 (by decide) 5 (by decide)) (orderedPrefix C 1 2 (by decide) 6 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide)))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc, satBlock61 C h he hc, satBlock62 C h he hc, satBlock63 C h he hc, satBlock64 C h he hc, satBlock65 C h he hc, satBlock66 C h he hc, satBlock67 C h he hc⟩
end PEqualNP.Outside.L_meta_138067.Graph

namespace PEqualNP.Outside.L_meta_138067.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138067.Graph

theorem PEqualNP.Outside.L_meta_138067 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138067.Graph.ruleOut C small sep
