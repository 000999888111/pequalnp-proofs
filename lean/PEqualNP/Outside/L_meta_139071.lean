import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139071.Graph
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

end PEqualNP.Outside.L_meta_139071.Graph
namespace PEqualNP.Outside.L_meta_139071.Graph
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
end PEqualNP.Outside.L_meta_139071.Graph

namespace PEqualNP.Outside.L_meta_139071.Graph.Counting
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


end PEqualNP.Outside.L_meta_139071.Graph.Counting
namespace PEqualNP.Outside.L_meta_139071.Graph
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
end PEqualNP.Outside.L_meta_139071.Graph
namespace PEqualNP.Outside.L_meta_139071.Graph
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
end PEqualNP.Outside.L_meta_139071.Graph
namespace PEqualNP.Outside.L_meta_139071.Graph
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
end PEqualNP.Outside.L_meta_139071.Graph
namespace PEqualNP.Outside.L_meta_139071.Certificate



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

end PEqualNP.Outside.L_meta_139071.Certificate

namespace PEqualNP.Outside.L_meta_139071.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [139,67], [143,99], [275,4], [277,132], [279,36], [281,136], [283,138], [283,68], [285,140], [287,142], [287,100], [289,144]]
def block1 : List (List Nat) := [[274,276,278,280,282,284,286,288], [131,7], [135,39], [139,71], [143,103], [291,8], [293,132], [295,134], [295,40], [297,136], [299,72], [301,140], [303,142], [303,104], [305,144], [290,292,294,296,298,300,302,304]]
def block2 : List (List Nat) := [[323,12], [325,132], [327,134], [327,44], [329,136], [331,76], [333,140], [335,142], [335,108], [337,144], [322,324,326,328,330,332,334,336], [339,130], [339,14], [341,132], [343,134], [343,46]]
def block3 : List (List Nat) := [[345,136], [347,78], [349,140], [351,142], [351,110], [353,144], [338,340,342,344,346,348,350,352], [131,17], [139,81], [147,149], [151,153], [155,157], [159,161], [355,2], [357,18], [359,34]]
def block4 : List (List Nat) := [[361,50], [363,66], [365,156], [365,82], [367,158], [367,98], [369,160], [369,114], [354,356,358,360,362,364,366,368], [371,4], [373,20], [375,150], [375,36], [377,152], [377,52], [379,154]]
def block5 : List (List Nat) := [[379,68], [381,156], [381,84], [383,158], [383,100], [385,160], [385,116], [370,372,374,376,378,380,382,384], [387,6], [389,22], [391,150], [391,38], [393,152], [393,54], [395,154], [395,70]]
def block6 : List (List Nat) := [[397,156], [397,86], [399,158], [399,102], [401,160], [401,118], [386,388,390,392,394,396,398,400], [147,9], [149,25], [151,41], [153,57], [155,73], [419,146], [419,12], [421,148], [421,28]]
def block7 : List (List Nat) := [[423,150], [423,44], [425,152], [425,60], [427,76], [429,156], [429,92], [431,158], [431,108], [433,160], [433,124], [418,420,422,424,426,428,430,432], [147,15], [149,31], [151,47], [153,63]]
def block8 : List (List Nat) := [[155,79], [159,111], [161,127], [163,165], [171,173], [175,177], [451,2], [453,18], [455,34], [457,50], [459,66], [461,172], [461,82], [463,174], [463,98], [465,176]]
def block9 : List (List Nat) := [[465,114], [450,452,454,456,458,460,462,464], [467,4], [469,20], [471,166], [471,36], [473,168], [473,52], [475,170], [475,68], [477,172], [477,84], [479,174], [479,100], [481,176], [481,116]]
def block10 : List (List Nat) := [[466,468,470,472,474,476,478,480], [167,39], [169,55], [171,71], [173,87], [163,9], [165,25], [167,41], [171,73], [177,121], [483,162], [485,28], [487,166], [489,60], [491,76], [493,172]]
def block11 : List (List Nat) := [[493,92], [495,174], [495,108], [497,176], [497,124], [482,484,486,488,490,492,494,496], [499,162], [501,30], [503,166], [503,46], [505,168], [505,62], [507,78], [509,172], [511,174], [511,110]]
def block12 : List (List Nat) := [[513,176], [513,126], [498,500,502,504,506,508,510,512], [515,16], [517,164], [519,166], [519,48], [521,168], [523,80], [525,172], [527,174], [529,128], [514,516,518,520,522,524,526,528], [179,181], [183,185], [187,189]]
def block13 : List (List Nat) := [[187,67], [189,83], [191,99], [193,115], [179,5], [181,21], [183,37], [185,53], [187,69], [189,85], [191,101], [531,178], [531,6], [533,180], [533,22], [535,182]]
def block14 : List (List Nat) := [[535,38], [537,184], [537,54], [539,186], [539,70], [541,188], [541,86], [543,190], [543,102], [542,191,103], [545,192], [545,118], [530,532,534,536,538,540,542,544], [547,178], [547,8], [549,180]]
def block15 : List (List Nat) := [[549,24], [551,182], [551,40], [553,184], [553,56], [555,186], [557,188], [557,88], [559,190], [561,192], [546,548,550,552,554,556,558,560], [579,12], [581,28], [583,44], [585,184], [587,186]]
def block16 : List (List Nat) := [[589,92], [591,190], [593,192], [578,580,582,584,586,588,590,592], [179,15], [181,31], [183,47], [185,63], [189,95], [191,111], [195,197], [199,201], [203,67], [205,83], [207,99], [209,115]]
def block17 : List (List Nat) := [[195,5], [197,21], [199,37], [201,53], [203,69], [205,85], [207,101], [195,7], [197,23], [199,39], [201,55], [203,71], [205,87], [643,194], [643,12], [645,196]]
def block18 : List (List Nat) := [[645,28], [647,44], [649,200], [649,60], [651,202], [653,204], [653,92], [655,206], [657,208], [642,644,646,648,650,652,654,656], [659,194], [659,14], [661,196], [661,30], [663,198], [663,46]]
def block19 : List (List Nat) := [[665,200], [665,62], [667,202], [669,204], [671,206], [673,208], [658,660,662,664,666,668,670,672], [211,213], [215,217], [219,221], [223,225], [691,2], [693,18], [695,34], [697,50], [699,66]]
def block20 : List (List Nat) := [[701,82], [703,222], [703,98], [705,224], [705,114], [690,692,694,696,698,700,702,704], [707,4], [709,20], [711,214], [711,36], [713,216], [713,52], [715,218], [715,68], [717,84], [719,222]]
def block21 : List (List Nat) := [[719,100], [721,224], [721,116], [706,708,710,712,714,716,718,720], [723,6], [725,22], [727,214], [727,38], [729,216], [729,54], [731,70], [733,220], [733,86], [735,222], [735,102], [737,224]]
def block22 : List (List Nat) := [[737,118], [722,724,726,728,730,732,734,736], [211,9], [213,25], [215,41], [219,73], [211,13], [213,29], [215,45], [217,61], [219,77], [223,109], [225,125], [755,210], [755,14], [757,212]]
def block23 : List (List Nat) := [[757,30], [759,214], [759,46], [761,216], [761,62], [763,78], [765,220], [765,94], [767,222], [767,110], [769,224], [769,126], [754,756,758,760,762,764,766,768], [227,229], [231,233], [235,237]]
def block24 : List (List Nat) := [[235,67], [237,83], [239,99], [241,115], [227,5], [229,21], [231,37], [233,53], [235,69], [237,85], [239,101], [787,226], [787,6], [789,228], [789,22], [791,230]]
def block25 : List (List Nat) := [[791,38], [793,232], [793,54], [795,234], [795,70], [797,236], [797,86], [799,238], [799,102], [801,240], [801,118], [786,788,790,792,794,796,798,800], [803,8], [805,228], [807,40], [809,232]]
def block26 : List (List Nat) := [[811,234], [813,88], [815,238], [817,240], [802,804,806,808,810,812,814,816], [227,13], [229,29], [231,45], [233,61], [237,93], [239,109], [835,226], [835,14], [837,30], [839,230], [839,46]]
def block27 : List (List Nat) := [[841,232], [841,62], [843,234], [845,236], [847,238], [847,110], [849,240], [834,836,838,840,842,844,846,848], [243,245], [255,257], [867,2], [869,18], [871,34], [873,50], [875,66], [877,252]]
def block28 : List (List Nat) := [[877,82], [879,254], [879,98], [881,256], [881,114], [866,868,870,872,874,876,878,880], [251,69], [253,85], [255,101], [257,117], [247,39], [249,55], [253,87], [255,103], [257,119], [899,242]]
def block29 : List (List Nat) := [[901,28], [903,246], [905,248], [907,250], [909,92], [911,254], [913,124], [898,900,902,904,906,908,910,912], [915,14], [917,244], [919,246], [921,248], [923,250], [925,94], [927,254], [929,126]]
def block30 : List (List Nat) := [[914,916,918,920,922,924,926,928], [259,261], [267,269], [271,273], [947,2], [949,18], [951,34], [953,50], [955,66], [957,82], [959,270], [959,98], [961,272], [961,114], [946,948,950,952,954,956,958,960], [963,4]]
def block31 : List (List Nat) := [[965,20], [967,262], [967,36], [969,264], [969,52], [971,266], [971,68], [973,84], [975,270], [975,100], [977,272], [977,116], [962,964,966,968,970,972,974,976], [263,39], [265,55], [267,71]]
def block32 : List (List Nat) := [[979,8], [981,260], [981,24], [983,262], [983,40], [985,264], [985,56], [987,72], [989,268], [991,270], [993,120], [978,980,982,984,986,988,990,992], [995,258], [997,28], [999,262], [1001,60]]
def block33 : List (List Nat) := [[1003,76], [1005,92], [1007,270], [1009,124], [994,996,998,1000,1002,1004,1006,1008], [1011,258], [1013,30], [1015,262], [1017,62], [1019,78], [1021,268], [1023,270], [1025,126], [1010,1012,1014,1016,1018,1020,1022,1024], [263,49], [267,81]]
def block34 : List (List Nat) := [[273,129], [1043,164], [1045,132], [1047,168], [1049,136], [1051,172], [1053,140], [1055,142], [1057,144], [1042,1044,1046,1048,1050,1052,1054,1056], [1059,180], [1061,132], [1063,134], [1063,184], [1065,136], [1067,138]]
def block35 : List (List Nat) := [[1067,188], [1069,140], [1071,142], [1071,192], [1073,144], [1058,1060,1062,1064,1066,1068,1070,1072], [1075,130], [1075,196], [1077,132], [1079,134], [1079,200], [1081,136], [1083,138], [1083,204], [1085,140], [1087,142]]
def block36 : List (List Nat) := [[1087,208], [1089,144], [1074,1076,1078,1080,1082,1084,1086,1088], [1107,130], [1107,228], [1109,132], [1111,134], [1111,232], [1113,136], [1115,138], [1115,236], [1117,140], [1119,142], [1119,240], [1121,144], [1106,1108,1110,1112,1114,1116,1118,1120]]
def block37 : List (List Nat) := [[1139,260], [1141,132], [1143,264], [1145,136], [1147,268], [1149,140], [1151,142], [1153,144], [1138,1140,1142,1144,1146,1148,1150,1152], [1155,146], [1155,164], [1157,148], [1157,162], [1159,150], [1159,168], [1161,166]]
def block38 : List (List Nat) := [[1163,172], [1165,156], [1167,158], [1169,174], [1154,1156,1158,1160,1162,1164,1166,1168], [1171,146], [1171,180], [1173,148], [1173,178], [1175,150], [1177,182], [1179,188], [1181,186], [1183,192], [1185,190], [1170,1172,1174,1176,1178,1180,1182,1184]]
def block39 : List (List Nat) := [[1219,146], [1219,228], [1221,148], [1221,226], [1223,150], [1225,230], [1227,236], [1229,234], [1231,240], [1233,238], [1218,1220,1222,1224,1226,1228,1230,1232], [1283,162], [1285,194], [1287,200], [1289,168], [1291,204]]
def block40 : List (List Nat) := [[1293,202], [1295,208], [1297,206], [1282,1284,1286,1288,1290,1292,1294,1296], [1299,162], [1299,212], [1301,164], [1301,210], [1303,166], [1305,168], [1307,220], [1309,172], [1311,174], [1313,222], [1298,1300,1302,1304,1306,1308,1310,1312], [1347,162]]
def block41 : List (List Nat) := [[1349,258], [1351,264], [1353,168], [1355,268], [1357,172], [1359,272], [1361,176], [1346,1348,1350,1352,1354,1356,1358,1360], [1363,178], [1363,196], [1365,180], [1365,194], [1367,182], [1367,200], [1369,184], [1369,198]]
def block42 : List (List Nat) := [[1368,185,199], [1371,186], [1371,204], [1370,187,205], [1373,188], [1373,202], [1372,189,203], [1375,190], [1375,208], [1377,192], [1377,206], [1362,1364,1366,1368,1370,1372,1374,1376], [1395,178], [1395,228], [1394,179,229], [1397,180]]
def block43 : List (List Nat) := [[1397,226], [1396,181,227], [1399,182], [1399,232], [1398,183,233], [1401,184], [1401,230], [1400,185,231], [1403,186], [1403,236], [1402,187,237], [1405,188], [1405,234], [1404,189,235], [1407,190], [1407,240]]
def block44 : List (List Nat) := [[1409,192], [1409,238], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,178], [1413,242], [1415,182], [1417,246], [1419,186], [1421,250], [1423,190], [1425,192], [1410,1412,1414,1416,1418,1420,1422,1424], [1459,194], [1459,228], [1458,195,229], [1461,196]]
def block45 : List (List Nat) := [[1461,226], [1460,197,227], [1463,198], [1463,232], [1462,199,233], [1465,200], [1465,230], [1467,202], [1467,236], [1469,204], [1469,234], [1471,206], [1471,240], [1473,208], [1473,238], [1458,1460,1462,1464,1466,1468,1470,1472]]
def block46 : List (List Nat) := [[1475,244], [1477,196], [1479,198], [1481,246], [1483,202], [1485,250], [1487,206], [1489,208], [1474,1476,1478,1480,1482,1484,1486,1488], [1507,228], [1509,212], [1511,232], [1513,216], [1515,218], [1517,234], [1519,240]]
def block47 : List (List Nat) := [[1521,238], [1506,1508,1510,1512,1514,1516,1518,1520], [1539,210], [1541,212], [1543,264], [1545,262], [1547,268], [1549,220], [1551,222], [1553,270], [1538,1540,1542,1544,1546,1548,1550,1552], [3,35,67], [35,67,99], [51,67,99], [51,83,99], [51,83,115]]
def block48 : List (List Nat) := [[5,37,69], [53,69,101], [53,85,101], [7,39], [7,55], [23,39], [23,55], [7,71], [23,71], [23,103], [39,71], [39,87], [55,71], [55,87], [39,103], [39,119]]
def block49 : List (List Nat) := [[55,103], [55,119], [71,103], [71,119], [87,103], [87,119], [57,89,105], [3,34], [1603,34], [1602,19,50], [1605,1602,50], [1604,5,36], [1607,1604,36], [1606,21,52], [1609,1606,52], [1608,7,38]]
def block50 : List (List Nat) := [[1611,1608,38], [1610,23,54], [35,66], [1635,66], [1634,51,82], [1637,1634,82], [1636,50,83], [1636,37,68], [1639,1636,37], [1639,1636,68], [1638,1637], [1638,53,84], [1641,1638,84], [1640,1639], [1640,39,70], [1643,1640,70]]
def block51 : List (List Nat) := [[1642,55,86], [67,98], [1667,98], [1666,83,114], [1669,1666,83], [1668,69,100], [1701,134,136], [1766,131,1707], [1767,134,136], [1770,139,1735], [1771,134,136], [1779,1710], [1781,132], [1783,1722], [1785,136], [1787,142]]
def block52 : List (List Nat) := [[1789,144], [139,1702,1778,1780,1782,1784,1786,1788], [1705,142,144], [1791,1714], [1793,132], [1795,1726], [1794,135,1727], [1795,142,144], [1797,136], [1799,138], [1799,1738], [1798,139,1739], [1799,142,144], [1801,140], [143,1704,1790,1792,1794,1796,1798,1800], [1815,1706]]
def block53 : List (List Nat) := [[1817,1708], [1819,1734], [1821,1736], [1823,158], [1825,1748], [153,1700,1814,1816,1818,1820,1822,1824], [1827,1710], [1829,1712], [1831,1722], [1833,1724], [1835,1750], [1837,160], [157,1702,1826,1828,1830,1832,1834,1836], [1839,1714], [1841,1716], [1843,1726]]
def block54 : List (List Nat) := [[1845,1728], [1847,1738], [1849,156], [161,1704,1838,1840,1842,1844,1846,1848], [1864,165,1709], [1865,166,168], [1875,1710], [1877,1712], [1879,1722], [1881,168], [1883,174], [1885,1752], [171,1702,1874,1876,1878,1880,1882,1884], [173,1702,1874,1876,1878,1880,1882,1884], [1887,1714], [1889,1716]]
def block55 : List (List Nat) := [[1891,1726], [1893,1728], [1895,1738], [1897,1740], [175,1704,1886,1888,1890,1892,1894,1896], [177,1704,1886,1888,1890,1892,1894,1896], [1911,178], [1913,1708], [1915,186], [1917,1736], [1919,190], [1921,192], [185,1700,1910,1912,1914,1916,1918,1920], [1703,186,188], [1922,179,1711], [1923,186,188]]
def block56 : List (List Nat) := [[1924,181,1713], [1925,186,188], [1926,183,1723], [1927,186,188], [1705,190,192], [1934,179,1715], [1935,190,192], [1936,181,1717], [1937,190,192], [1939,182], [1938,183,1727], [1939,190,192], [1941,184], [1940,185,1729], [1941,190,192], [1942,187,1739]]
def block57 : List (List Nat) := [[1943,190,192], [1944,189,1741], [1945,190,192], [1964,205,1737], [1965,198,200], [1703,202,204], [1970,195,1711], [1971,202,204], [1974,199,1723], [1975,202,204], [1976,201,1725], [1977,202,204], [1982,195,1715], [1983,206,208], [1984,197,1717], [1985,206,208]]
def block58 : List (List Nat) := [[1986,199,1727], [1987,206,208], [1988,201,1729], [1989,206,208], [1990,203,1739], [1991,206,208], [1992,205,1741], [1993,206,208], [1703,234,236], [2066,227,1711], [2067,234,236], [2068,229,1713], [2069,234,236], [2070,231,1723], [2071,234,236], [1705,238,240]]
def block59 : List (List Nat) := [[2078,227,1715], [2079,238,240], [2080,229,1717], [2081,238,240], [2082,231,1727], [2083,238,240], [2084,233,1729], [2085,238,240], [2086,235,1739], [2087,238,240], [2088,237,1741], [2089,238,240], [1703,250,252], [2118,247,1723], [2119,250,252], [2122,255,1751]]
def block60 : List (List Nat) := [[2123,250,252], [2124,257,1753], [2125,250,252], [2160,273,1749], [2161,262,264], [2175,1714], [2177,1716], [2179,1726], [2181,1728], [2183,1738], [2185,1740], [271,1704,2174,2176,2178,2180,2182,2184], [273,1704,2174,2176,2178,2180,2182,2184]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60
def keys_0 : List Nat := [
1200504524164169989,
1402026942667579403,
1225542681233559580,
1166733505820914521,
1319324769629053659,
1365470997802238830,
1483430308651385687,
1315956478975660610,
1248133041452508313,
1277957013437563738,
1397584785599099757,
1196005811724644883,
1411659214920097872,
1457498389842628891,
1190421723968815243,
1182768251043373697,
1419210302803342508,
1175165245862982579,
1359254349377155585,
1204734687467217000,
1307485421760397751,
1305227929287795214,
1364923776337695336,
1262162184601055585,
1321546737557234385,
1353062936891511369,
1406817297294106945,
1469885158704866208,
1265238628453748813,
1194912680305643591,
1302156501704290800,
1193237239967662217,
1324944775892316280,
1243026009592521115,
1321284576292979288,
1356195936034698293,
1352804825748055222,
1300168936402994373,
1319604593158292181,
1303033095806624276,
1304673428407697942,
1193800062514372700,
1193478376443490328,
1233445685265743927,
1214587617309135117,
1465648526709162204,
1276004344236666981,
1498054444959790001,
1331467715397280938,
1459204440893927980,
1431367824600592941,
1434183536222286809,
1509294463780012396,
1209824946021294819,
1216310289378074659,
1247804963191628005,
1266397634655765189,
1344682533907719256,
1433347077634430038,
1497249044239143595,
1495841541146281173,
1461190287156102355,
1183056443182560016,
1239678897134105475,
1249761009394356311,
1211231288556159064,
1179967500067648816,
1205573971827572979,
1251736203867857034,
1287768229611823473,
1307182922282598688,
1316226200573760052,
1253457484456928295,
1259343107068944851,
1251177786986406640]

def keys_1 : List Nat := [
1262464348217439477,
1338998317559918906,
1263299073549652030,
1244686470686806089,
1260452650445775868,
1203890401133568122,
1265525038632980652,
1484016636242850500,
1461499119180264599,
1284682654659572893,
1351152406406734192,
1348337862814704670,
1350846673504551609,
1408845839074345635,
1210625336816649112,
1266075616898356286,
1533280785625240070,
1535539254582694560,
1515554273660011759,
1508236129367024908,
1517238725188281674,
1406265205941626187,
1197997442368840606,
1198309759791645363,
1311127496515376039,
1224432309966393611,
1286636828794860553,
1253739579033637175,
1236275625545576924,
1494652610141237543,
1491900478601802940,
1464308990384764088,
1462901270074672209,
1303595918859514958,
1443182696220341270,
1232075224187421514,
1372251401621295935,
1388590901180576023,
1285554634207626083,
1403169123000062241,
1229497899306738122,
1401751782651338869,
1462283340207072396,
1445713772037837692,
1395905135997150078,
1362392913995002899,
1306081353282896613,
1450240521839702558,
1351409409968460835,
1503406378242003639,
1330856935312810743,
1330575526605570681,
1505414095754392811,
1333996384759862505,
1272014567587095145,
1272577170217787813,
1444882609866896408,
1181141106360894472,
1185577001864867915,
1231174446883262612,
1171585990172910297,
1184729415020717124,
1416951701020917834,
1161931671298650143,
1254294143229018780,
1339585045427781726,
1419826319021158490,
1424329025248785346,
1216882090721821638,
1317886594881601599,
1216546330143760552,
1230683589533839561,
1424047138039173177,
1425174137390465974,
1432776573571736544]

def keys_2 : List Nat := [
1537203858717959128,
1536665446232958288,
1407155072836621579,
1500025521134183315,
1240213800915993815,
1254848451075302575,
1198848044532683009,
1342384412785516918,
1412786420144669428,
1196270233397011363,
1340124915149955473,
1229807059693392018,
1288353512238764806,
1314809069603054191,
1476415361281544670,
1227288146250024062,
1391952460344488815,
1394781429224145387,
1343808212312728435,
1477260342997209944,
1437572302614533253,
1436436229842228212,
1467406175774847991,
1360137821301900383,
1368021382401614584,
1427426483855426301,
1428271118317052881,
1472755093853357011,
1275679248149116013,
1295382703516565938,
1281595638107427934,
1249259758240457775,
1279897859246137651,
1274830073805796065,
1259951144480330126,
1223593171739214203,
1268130965379367604,
1347166389375811992,
1266952551159272113,
1255685028241060188,
1249549355251753367,
1436714267954577748,
1477823011513938925,
1438914446839677159,
85786075370]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def proof_0 : List Nat := [
1190375543577662303,
1226105004007772990,
1153043908275728517,
1465134923379134724,
1394765755157856256,
1387680779236017173,
1193749051410223318,
1208935042977764163,
1152944677670109329,
1656538800979513543,
1165926942890553344,
1467124150773834834,
1465134909424534622,
1229764190918787912,
1153000480435376269,
1233142161974284561,
1398425617184133120,
1390495529003122981,
1192628236744773676,
1229764178302374733,
1152999930713137293,
1632883014634066180,
1391622252520276110,
1190375543577727193,
1229764191187239761,
1632001471408316557,
1153044267530151666,
1393142613186401107,
1193749051407012714,
1229764203466613590,
1152941364623011981,
1248964065813401799,
1451062399767429120,
1193749051406345987,
1447979178258412378,
1394708527322358810,
1440366640967828501,
1395562902194226305,
1453046965125390581,
1396188810328409134,
1277955923338728493,
1250898579213869394,
1248964051452952926,
1245267704921731940,
1397523264973357386,
1283585754122314053,
1237947430944792866,
1237705469619240960,
1251186591449420650,
1283304619452207104,
1399784477491724585,
1191498900866830597,
1215690442016826222,
1152995793988677769,
1250060760345252063,
1290060362423332864,
1401191852375279365,
1191498900864077869,
1215690429127730035,
1152994694946832521,
1246687939791458527,
1290342181064740864,
1402598953001682689,
1192628236744642775,
1208935042709984120,
1152940539922321553,
1468457923369259268,
1297660874123407360,
1404006602142384457,
1191498900864209919,
1208935030896427901,
1152921717966364817,
1405127630247830399,
1153795410193952818,
1273674281209115521]

def proof_1 : List Nat := [
1152986584589017091,
1396961286570389933,
1171842175627612160,
1406530671979004355,
1406811934187336583,
1152923916384026723,
1253974403650429585,
1196893723969490944,
1407658770305123255,
1162800135548923986,
1263541197350736778,
1152981359492902947,
1280997169729515913,
1409407674983419904,
1152921848825393235,
1159492256308064284,
1204441275835982015,
1161663104297693214,
1545586796705424761,
1170187480906740284,
1547843132170240237,
1180850199905948007,
1172388564135071781,
1163349757685809478,
1565289015153034679,
1314025453589902222,
1211189185759928547,
1230428214150492188,
1612861582272427457,
1338992624362856775,
1565864286663508171,
1152921848828792888,
1314021056835170962,
1217947195467497699,
1161651981585707151,
1613436992526345593,
1293773557943645072,
1176012444453335107,
1314501131636756541,
1548418540716630130,
1339274502379147362,
1410472918611752321,
1176346668556300387,
1245076120756564882,
1180850405622624584,
1244968434591609405,
1185354075347715683,
1245245308662010430,
1152946313197342771,
1398650205469094216,
1172406432055984128,
1411881993376891337,
1167299268411363483,
1245245323895403417,
1274019130846580787,
1340105874315673619,
1152981222037239363,
1420052130684809646,
1176628968487051264,
1413568645925175989,
1158299078541201476,
1273955750582109087,
1152921855439011859,
1414695791161004039,
1154358497586393237,
1274237227404579747,
1152940402517098501,
1423996353922486703,
1205058559375241216,
1416100958659674819,
1180793231639323560,
1538264874231922688,
1170667006208995365,
1217947195500782935,
1209594251438690401]

def proof_2 : List Nat := [
1566423730279764173,
1254065378608009360,
1565856706850968957,
1177989201964544178,
1211189185962128769,
1159496520024068160,
1548963004660584639,
1157806841520279665,
1203030878184506706,
1158000493940580414,
1545584137078382821,
1180793231640580122,
1538842736412364800,
1245539762347692257,
1219635289548813661,
1160899220372959398,
1567553066797207791,
1230140276019621922,
1539954067554530751,
1193188301689319514,
1547270080621838519,
1170750567196889185,
1538264895437559127,
1173764190973469608,
1536854565583725907,
1183896123469406264,
1216817564274241764,
1160335856726650992,
1152928309233291930,
1153785239744630785,
1234268121255133459,
1155752541920661765,
1163370512018079887,
1159696283042148352,
1735890682494701636,
1159972469898031498,
1206130203879473355,
1274917207231148043,
1538842735287580547,
1199740708108095713,
1567553047167616443,
1170950128625758470,
1206684830386955617,
1164759259634069569,
1218507402112893112,
1237768003836932129,
1653402178074965431,
1275097250454495497,
1564160709193576643,
1180887789610553457,
1537980465540203859,
1216829931784011943,
1180793254410929067,
1232016115148787712,
1154348464609505283,
1655372291687530785,
1155750345244643994,
1163370512018079887,
1159696283042148352,
1707738373923377220,
1295079218573201552,
1191766935392450439,
1245627724636467477,
1548418535079896413,
1203124864719704125,
1549525866835461499,
1226741552607138067,
1540516949056956155,
1171230503904997650,
1546425332360652127,
1162226123938684958,
1217944452159479993,
1227043502916006167,
1450738890817541879,
1227524747645886728]

def proof_3 : List Nat := [
1216880717473363630,
1170466619471442354,
1563595923710743989,
1185391595748679697,
1416960635404701896,
1153202981244843381,
1230327334075113749,
1165044788619235332,
1466206264802591841,
1155752541920661765,
1163370512018079887,
1159696283042148352,
1734757360884371524,
1264399545858314441,
1205558084337469367,
1160638366693749241,
1566423730279764106,
1169066392542368073,
1567553047167616091,
1162568555983515910,
1566990047587336399,
1180037592742883351,
1217380514244665570,
1185584904225354123,
1653683723314848851,
1227307177854972003,
1637639491617670902,
1295361524659810336,
1564721962734194871,
1168778043889913916,
1208106153528071604,
1176292930278400113,
1154067264526352483,
1232016115115241757,
1226459663865827329,
1567553047167616761,
1226741552601690122,
1211189166063257339,
1159496520024068160,
1219635289044291775,
1199660441606541456,
1539409274240853435,
1294034686994796769,
1232297865036955685,
1156022402678300699,
1694227643760742587,
1340519566713450999,
1545362173171770745,
1158000288134479945,
1634555085768208611,
1231828302090162238,
1451864795993117731,
1226962072553611528,
1217988063188358842,
1180318517930258829,
1538264895437559225,
1173850846825619473,
1315052537556119748,
1338694990611763435,
1613155563955408963,
1205596841390260550,
1172344033914462245,
1245076252524819372,
1163350037305562723,
1159962994319294546,
1613436996486983749,
1180790093363466385,
1210095767046860800,
1314870432323981359,
1219107729554182331,
1169823682149470408,
1204441276775290201,
1180240452760465471,
1567553047167616441,
1230140276019621922]

def proof_4 : List Nat := [
1539954067554530751,
1158000426143850592,
1563601057773629669,
1157806910592069731,
1207535418678846804,
1152928308455878677,
1177989201959137411,
1211189185962128769,
1159496520024068160,
1548963004660584639,
1215984477454364744,
1565289034782208199,
1163430019332534302,
1219107729520706999,
1314866168646586568,
1547836073894383803,
1166251644615963131,
1545299432289523037,
1158000288134479945,
1564160709225722083,
1157806773153124466,
1208095688538338642,
1286936168467816469,
1230890141875580980,
1154066302421274626,
1604689328112423197,
1156922009166696460,
1280997169142231907,
1172374409065541699,
1163337392250638793,
1186136996786237449,
1193173121407689173,
1154629527202295816,
1171791875233919258,
1194611348956688563,
1282686692943737303,
1265009090606059540,
1282967768941003217,
1295922756005650636,
1287793926031593573,
1185355931393594286,
1303265576683126870,
1230890141875582393,
1154066302421274626,
1377279880760152349,
1181364223953981540,
1217667424050147383,
1155790753634357280,
1163337389230293135,
1160540707972280320,
1304644764582477962,
1246669096279453876,
1305785372470506271,
1275661157642539106,
1302672665287914017,
1186981491657236582,
1605534855039275046,
1341230952625471542,
1374166762250634826,
1180888210295824770,
1232016115148787712,
1154348464609505283,
1397524110929588513,
1157203209282285581,
1252848563336188777,
1199952359444615219,
1163337385338360008,
1159117600058535945,
1375012889481139785,
1200527406190317646,
1193173122481844617,
1154629527202295816,
1172909528803553562,
1200236446617809016,
1399224416106291267]

def proof_5 : List Nat := [
1158576087723487363,
1305785372470506349,
1418389586561257654,
1400914918269902963,
1157433228971675931,
1163945076888654702,
1187272314544185548,
1198244406425141639,
1175467066603925687,
1167584323139215722,
1153503489872101475,
1233142152461037849,
1156409499206160389,
1396961286100669285,
1167019924560187407,
1253411650762125667,
1155457322338168981,
1257920742243616327,
1155183131475021974,
1232297865036955935,
1232302055063330843,
1258488723046871403,
1158576087723487363,
1256805233406554989,
1210367552077094928,
1181385389400850686,
1419223167989846095,
1204162198709563777,
1153202981250475449,
1230327334075113749,
1154911689457651716,
1467332096057062981,
1247338290454302765,
1537702150840988183,
1158273310430888103,
1167855373374230565,
1174878140676476950,
1538264874231935365,
1180251586943546292,
1465646529833468134,
1152941227231473674,
1172063457021813015,
1420135610136178713,
1538826518313088459,
1420621462780818358,
1191766930663114189,
1226695094426693680,
1211189180023105275,
1159497630927425600,
1539954088227872959,
1233238852178882659,
1207535438273778195,
1422012069016522773,
1261859492203319525,
1165945427945664593,
1176850936036037722,
1266080371193663559,
1186463210571165901,
1274521380662440375,
1749432910809274291,
1187288873908637819,
1264391121650000263,
1227241623821168905,
1637639490326071030,
1423435947044221033,
1185034553253438857,
1423996271782006882,
1550430511002568081,
1425405928405738438,
1259889837245866228,
1153202981245325650,
1230327334075113749,
1154911689457651716,
1398087117254477381,
1166773770824069134]

def proof_6 : List Nat := [
1254537481848824167,
1277076234694971444,
1168409574783033693,
1217208231647137811,
1159425486477156405,
1155763263965253710,
1231453027924213903,
1166441787230887942,
1171791879545974855,
1189854859102695706,
1399776439695548499,
1232639468282180094,
1400057640013701489,
1210352984418345013,
1175170674802753790,
1175165110638465176,
1264688035624890529,
1277923958126604471,
1190685537906717014,
1297039377541198500,
1261576343293366663,
1565378143546355816,
1193749051406169522,
1153785239744630785,
1234268121255133459,
1165664638957129771,
1279871330942198873,
1199959231677878340,
1538264874231935176,
1178833214640119905,
1233705375077803095,
1154629527201271827,
1210062644006977818,
1164474829384306735,
1191766937003775323,
1200339540366897830,
1176292937627381827,
1238044125674917964,
1540516949056955487,
1160897294326558743,
1537702130167714031,
1178536764370527178,
1248364684021379253,
1157782653623423090,
1208095703973422418,
1172912070099648569,
1207252911535149437,
1248076609924960389,
1711680014829954959,
1248766145473974611,
1636244786234349235,
1426633866636742998,
1684694700146874207,
1428052521765999567,
1283269160809078959,
1185030818727006332,
1152928308710384332,
1153785239744630785,
1234268121255133459,
1156640396737269767,
1398650204613305191,
1176612889204322386,
1351937037938545333,
1183431234441859091,
1353623757696557077,
1152941227231473674,
1191766911549989143,
1203353565503172776,
1176292941854729067,
1210121192198623318,
1400057645499773809,
1249766354767831127,
1216260660327858398,
1205325413462373331,
1563412375671350266]

def proof_7 : List Nat := [
1153503489872101475,
1233142152461037849,
1297622534829772805,
1467332096057061705,
1161944510973186093,
1546713955911422185,
1315335666066092124,
1317088909412958535,
1155739900332245159,
1163337389230293135,
1159696283042148352,
1548400241739419716,
1344619914226226135,
1547836054030037643,
1177989201961202648,
1247255367184651649,
1344901664230207790,
1319340976451449487,
1431031511265046618,
1545862382306370121,
1157988953682223200,
1243865619341422821,
1185612407094391773,
1334541059593466963,
1298239146859733507,
1214580265226309708,
1432432553549451323,
1354745603254941163,
1239660687947781090,
1211758917668184178,
1345491156037734507,
1316245598625485457,
1434398422225945261,
1214032433174032444,
1435344895632888809,
1209513714689451004,
1230890141875581159,
1154066302421274626,
1397524088850764061,
1157203209282285581,
1252848563336188777,
1255121454879903795,
1193173119160094735,
1152924047547428872,
1191766911549989143,
1203330475339559080,
1219070118139626347,
1265805820995350553,
1255663858228932859,
1232639468284334100,
1400057640047595889,
1172916959702343733,
1197415445910306900,
1169541519687799301,
1198244408136020205,
1274917210326086636,
1735890713266816899,
1436493060719219693,
1635135516139271895,
1437048314123760120,
1667808743057729323,
1438463110795129844,
1766686661372575976,
1230890141875583102,
1154066302421274626,
1193749056254398749,
1197178430793945243,
1193173129393464243,
1158289251795759781,
1232297865036955685,
1438738120513724443,
1421769965786794119,
1344108781000536195,
1229271115587618473,
1198023414438957226]

def proof_8 : List Nat := [
1180887744799020060,
1230890168802635776,
1154066302421274626,
1452709127204655389,
1158289251788976138,
1232297865036955685,
1203591880303484955,
1220195975147066139,
1162565257914347853,
1217667418244083919,
1181366489430392999,
1376150472201486391,
1184166814907928598,
1217102839210287893,
1178551327111454832,
1451022759604760757,
1190370941013009404,
1700421262117351633,
1265366710928077138,
1739258930033668897,
1347538573129290073,
1636237845533742785,
1211899655416705254,
1767678833186470019,
1280164486340985065,
1453274422143791293,
1187052960986783846,
1280449325078102054,
1168423862650839063,
1564725169884701341,
1153503489872101475,
1233142152461037849,
1156409499206160389,
1396961286100669285,
1171811596519247887,
1281560318207869379,
1176612889204322386,
1421177820625064629,
1197459630909517980,
1477532331497300917,
1441230581727220734,
1448259279097173109,
1179694408870449386,
1163913531830194893,
1237755904947015699,
1605816254852333800,
1198240564011905424,
1356437327455032021,
1227860165861134444,
1193173125669282761,
1154629527202295816,
1172909528803553562,
1239338929483526333,
1421769979342828219,
1189861182435799371,
1350241389212463187,
1442056573007220812,
1400914928457499679,
1442607708629701006,
1286376252236841921,
1177441577156927504,
1214292342732358334,
1254269954393022573,
1228967168483623086,
1295922684803010808,
1202747868613558373,
1280729908394201194,
1534953915420795613,
1443735669183411208,
1427993625158776145,
1206468411653420043,
1168146446580368088,
1223026989671174411,
1475844587728715945,
1445734044184900622]

def proof_9 : List Nat := [
1473311651368342857,
1447080739853116435,
1198827287645278372,
1447999862906049558,
1766124123799900743,
1179943104039946270,
1635678855354720482,
1218091692954702406,
1219643323754383489,
1230890141875582391,
1154066302421274626,
1604689328112423197,
1213794663820169430,
1206684823776498745,
1180513892552757307,
1220195980685377729,
1163478952359956587,
1211758917902803142,
1211868458501550330,
1642992976170137731,
1266934818152157417,
1766832751473420325,
1212350184128205383,
1605252411276996647,
1265622065298493528,
1302960105806648907,
1161965198400057497,
1209513597751914727,
1214357202682605683,
1233705375077802519,
1159696283042148352,
1548400241739419716,
1156112081981583385,
1538826538714443963,
1186703381700845595,
1458916232731660827,
1178348742887477312,
1536578710203065727,
1161461824178565232,
1304088619769794742,
1157743689311031443,
1207535416832836948,
1219644612177351058,
1281852180261692475,
1153202981250494701,
1230327334075113749,
1237665332610584580,
1547270081157923048,
1185304943352635429,
1233705375077803351,
1154629527201271827,
1219070118139625754,
1166164778991210589,
1547836054030038365,
1177989201964412969,
1540516949056955777,
1178348742882619415,
1185035079584560511,
1183053691717685346,
1712229495699439857,
1250173932254532030,
1739824697317898273,
1267319991505252663,
1767960376916121281,
1448284766075375824,
1203874761329156274,
1217754553255670100,
1635948475349633151,
1173482723143995738,
1546425331622389107,
1194310833636999185,
1203037605814472888,
1152928332335375736,
1153785239744630785,
1234268121255133459]

def proof_10 : List Nat := [
1155829920687403120,
1163337389230293135,
1159696283042148352,
1548400241739419716,
1156112081981583385,
1538826538714443963,
1162588481051881500,
1206684828809035983,
1158929168937119809,
1537142616928989379,
1160333862536433760,
1204152015040099702,
1563975510188068897,
1153503489872101475,
1233142152461037849,
1213267444501712901,
1457210816042202177,
1212326331774357721,
1605252411276996647,
1159117597704093997,
1159426586023888457,
1228357281970737333,
1547270081157923347,
1234080239354417379,
1193173122447942711,
1154629527202295816,
1219070118139625754,
1174044978592600157,
1172909528803554683,
1177989201961005176,
1206684823945254273,
1162528974100230234,
1208444253874094287,
1219705432256491758,
1176859729630666956,
1180513892554625124,
1220764330485108929,
1267614937407164852,
1738131860184082377,
1267800130329923989,
1639619668422653645,
1211899930705887451,
1204433729679591555,
1160335993058316871,
1180888081646715936,
1232016115148787712,
1154348464609505283,
1452709149283479841,
1163390851037974986,
1163337385070375110,
1177707250532511753,
1606405206873038901,
1203922696920986053,
1374447877673816597,
1187016745368498444,
1233705375077802775,
1160540707972280320,
1304644764582477962,
1246669096279453876,
1206684823676298015,
1214637577993318734,
1205857922128499225,
1180513892552757455,
1306355332649758913,
1181669062329110927,
1168138403381134104,
1632004217183645868,
1230890141875581127,
1154066302421274626,
1655372278667432221,
1158289251788976138,
1232297865036955685,
1156031679824150552,
1655935294807060667,
1274814260153405647]

def proof_11 : List Nat := [
1634555115867785091,
1227071679883882893,
1563412354812643063,
1153313274461159523,
1230327334075113749,
1155756114387783684,
1163337389230293135,
1159696283042148352,
1390252536514072644,
1160059331297136733,
1205558105779290315,
1160602498329194571,
1376706481789010058,
1160913236306473063,
1377842908799021295,
1162592882223747161,
1206684830386954447,
1449129869925028535,
1208656117144716729,
1177693986157920557,
1375576530117328949,
1161757798893645946,
1154902357604160889,
1175747573909336464,
1262420631054209811,
1201070019827552367,
1632298899050562333,
1178536764370526905,
1451022760410210485,
1450255083576570911,
1170679994855329976,
1450521449530355742,
1217102839206224713,
1180513892552757947,
1220764330485108929,
1248193713671893692,
1712229495765936015,
1250085422570476221,
1639615201455458337,
1181689413498564919,
1765145413240070936,
1350948156489617616,
1765708404012068894,
1257917652400689736,
1767678798390239351,
1187570211432780834,
1642703982416327057,
1228651268908023888,
1195442800132096152,
1564759676997427905,
1153202981250487634,
1230327334075113749,
1165044788619235332,
1466206264802591841,
1158003585836880133,
1545584132212867301,
1184741577626239202,
1233705375077803349,
1154629527201271827,
1219070118139625754,
1166164778991210589,
1547836054030038365,
1160812287701135401,
1658241885367800047,
1162568555983515910,
1206684828809035983,
1163432768564490305,
1219662551501164742,
1168981453016174819,
1632298919551083611,
1165965630048137331,
1537980469685564502,
1194420582578938315,
1654528084025688248,
1227099166728744993]

def proof_12 : List Nat := [
1708580413737395898,
1194030876629352474,
1185035079585083572,
1183053691717685346,
1699285495061446897,
1316882814674440599,
1642997505615812277,
1211617905946079636,
1765145421091346565,
1185058878067097832,
1154891831104857526,
1396961286134232645,
1176906595057430541,
1347426428857434809,
1153503489874948178,
1233142152461037849,
1155183131474661381,
1231453023729955103,
1200218784436166662,
1176292941653815363,
1177458280569229398,
1216260662357230270,
1158611136689344967,
1400057648451990381,
1233711905794678988,
1375012901257614047,
1206174910209355824,
1220195975147066075,
1169822650062729549,
1218545375963734214,
1239726367441055955,
1375576539547144906,
1190921110069014774,
1356437340540965082,
1206452129176080632,
1177421648238150360,
1351979088134762869,
1185015442256061217,
1157143630924436818,
1398087117220930409,
1176613301555449868,
1348552260011242165,
1153785239744630785,
1234268121255133459,
1155758871706653185,
1163337389230293135,
1160540707972280320,
1349693611331715210,
1249515595414974595,
1215432600714572481,
1203356179326963818,
1400914923856413547,
1232877856165912592,
1564759677480333415,
1266356819715825726,
1159444085749981507,
1184741577628405921,
1210062644006978901,
1164474829384306735,
1358692701754819931,
1170950128619811394,
1539954067554530657,
1282426177208504415,
1209224425606550873,
1278181515200786533,
1353915815809188178,
1234282755987612709,
1174610818282520583,
1298212971585810569,
1244717749726077259,
1451850963211870727,
1180887949307630632,
1232016115148787712,
1154348464609505283,
1467332096057061665]

def proof_13 : List Nat := [
1317988509608677421,
1217380515016074679,
1158845951931396212,
1193173136372601027,
1152924047547428872,
1172063457021813015,
1156112081981583385,
1219070140000407739,
1226677432246841745,
1211189180023105275,
1171230503904612416,
1206134504383599967,
1295183408641527867,
1734757375648438151,
1178934788120469550,
1208975255713911016,
1227043501459333384,
1204466220317873850,
1764998210285367359,
1152928340390979712,
1248918079128961171,
1766832751439476417,
1767698591772061905,
1699119469668337790,
1152928330724747154,
1153785239744630785,
1234268121255133459,
1158289251788976138,
1232297865036955685,
1166164778985734168,
1538826518313088349,
1159490056865247266,
1538333819596443839,
1185303634935898129,
1639639253474136264,
1218373579881066705,
1152928332352135630,
1153785239744630785,
1234268121255133459,
1165664638957129771,
1216539139899413593,
1216610923751297042,
1537142616389406916,
1158289251788976138,
1232297865036955685,
1166164778985734168,
1538826518313088349,
1226677432246775837,
1211189180023105275,
1171230503904612416,
1564759669157774687,
1180513904212923432,
1220764330485108929,
1239186101415547330,
1712229496638764949,
1248478212325642686,
1636244792106399785,
1217810355433714068,
1642704012365039743,
1280164486334697880,
1466770049223758013,
1166001784448168330,
1218230050103014486,
1227244583456289033,
1637639510693234422,
1170667012298727441,
1243564293146251851,
1297622534828589155,
1247255344061653321,
1279034939262525471,
1245003474018721837,
1190943312533299508,
1318726003926778074,
1152928332347023444,
1153785239744630785]

def proof_14 : List Nat := [
1234268121255133459,
1277357434810536376,
1203030876542001497,
1255192924712030299,
1216539115639869455,
1256037210978668562,
1193173118891929613,
1152924047547428872,
1172063457021813015,
1156114281776721949,
1220195971724783803,
1159419558169677913,
1354745614864588991,
1160336139838017607,
1218232635789272438,
1296758861314847094,
1250342364339675479,
1204718267873730665,
1152928332346905164,
1153785239744630785,
1234268121255133459,
1165383438841319668,
1536322189958239325,
1194029290959347811,
1216539127719232885,
1173545252314566674,
1233705375077803379,
1154629527201271827,
1219070118139625754,
1174044978592600157,
1549525866835461499,
1159472331236766026,
1206134523742757055,
1169038906626068539,
1465361907670013019,
1162226123301159191,
1546707062485024951,
1547341202382622751,
1216534851010386056,
1176887288152596676,
1278473708822274637,
1765708431913383873,
1159407662804574670,
1697598814963507391,
1160952272682430804,
1739258899028422895,
1164759259636388146,
1639615201656885432,
1218373579881066705,
1152928332355503147,
1153785239744630785,
1234268121255133459,
1318443016415625442,
1211758916344795221,
1218060223076110782,
1203030876542003329,
1248073311239008279,
1765145413206493071,
1266935433364697116,
1203874761396557861,
1158003585835290770,
1193173136875753701,
1152924047547428872,
1172063457021813015,
1156114281776721949,
1549525886364332219,
1160336147878506586,
1218232635789272438,
1211868597533274573,
1215143453970466947,
1230890141875582389,
1154066302421274626,
1468457913285628189,
1221677884461404204,
1233705375077803049]

def proof_15 : List Nat := [
1154629527201271827,
1219070118139625754,
1174044978592600157,
1549525866835461499,
1159472331236766026,
1216539133556924607,
1185668466801004562,
1203030876542002259,
1194089629830828123,
1185050129152132469,
1279601807316488290,
1767736212473591705,
1280164486340985065,
1453274427478479037,
1178890186663485486,
1217944426338414824,
1161462030415917089,
1605534848309634423,
1354487619267022848,
1236835965652124375,
1152942266480845304,
1222179063554281935,
1199947755058020390,
1283560471593644622,
1155205267334689058,
1547341414978429520,
1152928311816839282,
1156922146642219015,
1397524098615137123,
1171811459112144965,
1349115412163600835,
1176049939250892884,
1232016115148788407,
1154348464609505283,
1254537481882386721,
1189819397671628850,
1193173119595159635,
1152924047547428872,
1191766911549989143,
1232603872917467304,
1197415447788736881,
1353366815606502086,
1350241384884548351,
1249797139130487127,
1360399833579823326,
1174345150633087689,
1282967762013577677,
1353906802618196328,
1399776448252424705,
1210402735828439243,
1359825336708219134,
1191228284751663163,
1564750881084535261,
1162873325519327453,
1356437327455781058,
1159770569937014805,
1539389880851861572,
1166526518580195339,
1605252422921080903,
1170950128619680265,
1539954067554530657,
1257652333463699498,
1156326899165913151,
1159148667382239607,
1286376252236842569,
1190935138269634922,
1196275869417918682,
1222732321664217554,
1175170675054035165,
1280763720272884123,
1295665266627224285,
1198240557012332856,
1536854564041179861,
1251158406665551986,
1366301054557274869]

def proof_16 : List Nat := [
1206416462477882060,
1454405260122669784,
1152928311811989618,
1153503489878675463,
1233142152461037849,
1161459694491013125,
1354745592684983671,
1215509352305881546,
1216817565096404402,
1158845811289182304,
1193173136338886853,
1152924047547428872,
1172063457021813015,
1160054931450671133,
1205558104201294027,
1155548994493460555,
1549525866835461703,
1159490056865247266,
1548963004660584639,
1184542497390957613,
1537142684874289330,
1282412640749322257,
1605535741948157974,
1180803816873074710,
1232016115148787712,
1154348464609505283,
1563327300887236897,
1179958701995212910,
1208373521382782325,
1155183131479060554,
1231453023729955103,
1161088952259682310,
1205558104738353387,
1177989201964544075,
1548962984796190081,
1454195868739366946,
1207252911537715091,
1239069410670219397,
1711112392723638165,
1255521956812050883,
1635677169262106659,
1217778746403901782,
1765708439764244607,
1178548098911519240,
1546988282112835763,
1255672516195541023,
1766269870239209151,
1218578845360738512,
1154891831105736818,
1396961286134232645,
1172402995430060045,
1279871330908651977,
1176613301553754178,
1348552260011242165,
1153785239744630785,
1234268121255133459,
1167020062030581812,
1252312413978693987,
1283268134460314041,
1255663858228932905,
1158289251788976138,
1232297865036955685,
1232302055063330843,
1255944994407166315,
1354750128070189360,
1349693616936411569,
1177458280569229398,
1183651621378556606,
1246119352074171087,
1283834726863651275,
1174607041044209734,
1399224418356236465,
1157485649502588948,
1181932947801686894,
1258205662808699063]

def proof_17 : List Nat := [
1179123903245578287,
1169558015802528466,
1354745597651087445,
1183983948772626653,
1289477756888150244,
1247510428949041532,
1172909532981395463,
1296584175081009255,
1167845730772095327,
1239726367441146323,
1272572565307957962,
1190922207616733780,
1262420633250599130,
1204718195563598200,
1237110768982917199,
1277644267776291413,
1248090564844523867,
1269180781784260945,
1195167016170008995,
1319002259476091405,
1234581140284690727,
1187262009324363856,
1199947757102145574,
1322121442063430231,
1152928311811712050,
1153785239744630785,
1234268121255133459,
1194311039840903762,
1176850955581433177,
1215509352301449287,
1216817565096404402,
1158845811289182304,
1193173136338886853,
1152924047547428872,
1172063457021813015,
1160054931450671133,
1205558104201294027,
1160897019050963019,
1211189184887623919,
1171230503904612416,
1218578865065403743,
1184542497390948482,
1203874729117003954,
1278271673242825041,
1284659719365005513,
1230890141875581165,
1154066302421274626,
1564171637434110237,
1158003724079800542,
1207530078708564195,
1155829920263065621,
1163337389230293135,
1159696283042148352,
1548400241739419716,
1160899218639663115,
1206684829346009327,
1320131866280849498,
1547270836300419254,
1180513904371520561,
1220764330485108929,
1259455595605995929,
1740946060229752767,
1282824755782750553,
1642992969895622335,
1217810492503576922,
1765708439764244607,
1211562041862013160,
1218533077308352192,
1184542842728165467,
1204162200470660467,
1604689323264192626,
1156640259328872463,
1281560325186962279,
1171529846679687236,
1347989447597445575]

def proof_18 : List Nat := [
1153250740998451283,
1230327334075113749,
1167578063409631236,
1252848563369750885,
1170777096785915953,
1176292953396733271,
1155183131474972730,
1231453023729955103,
1200218784436166662,
1256805224716279875,
1352779600850509877,
1368861748587425903,
1249515595417497907,
1215432600714572481,
1353663816890454122,
1282686699252790017,
1254284245797245326,
1297367236335685806,
1210121192199336115,
1224430182195069809,
1159727417678786844,
1219663238745149508,
1215244509961613814,
1217105382901409205,
1162869131512262674,
1356437327455781058,
1179192343330050069,
1539389880851862909,
1164558393336901643,
1358692701754819931,
1177989201965379593,
1238244255379514753,
1159490056865247266,
1548963004660584639,
1160340402295222384,
1204715790398518648,
1168125488924439032,
1367149761602285621,
1227341468467696209,
1634261925829428978,
1274654079199301793,
1176859729630666956,
1191251374901154085,
1243596791832932829,
1298819627227062580,
1156326904619770330,
1183696010720682119,
1212361861702783146,
1185024843117269368,
1175170675054035124,
1250895350524228050,
1296228139840713469,
1251208709676184075,
1366301054557274869,
1206416462477882060,
1356451968227361496,
1154891831105233078,
1232016115148789317,
1154348464609505283,
1233705375077802273,
1154629527201271827,
1219070118139625754,
1215244509954101716,
1207530079732491701,
1160052044913725461,
1205558104201294027,
1162602086170734633,
1206684828809035983,
1455601045158096961,
1537142684874289330,
1169822650065059857,
1176894913430905030,
1257116519455035414,
1456101665869546935,
1152928309748601037]

def proof_19 : List Nat := [
1156640259328872463,
1281560325186962279,
1171529846679687236,
1347989447597445575,
1153250740998451283,
1230327334075113749,
1167578063409631236,
1252848563369750885,
1276880789238607921,
1250060751437795681,
1155457322337866191,
1605816254852335175,
1284397051915890724,
1272572567171186749,
1296758453796823763,
1255663858228932951,
1152941227231473674,
1191766911549989143,
1232603872917467304,
1197415447788736881,
1276237311969464399,
1350241384884547985,
1249797139130487127,
1292301029214052574,
1174345150631703248,
1282967762013577677,
1355877127455170920,
1399776448252424689,
1210402735828439243,
1265242597707858174,
1183983948772626653,
1289477756888150244,
1247510428949041532,
1172909532981395463,
1299594096567431271,
1176859729630667055,
1191251374899777718,
1353915809969500637,
1190946608500285958,
1196275869417918682,
1212599494911496568,
1197123522637037741,
1241338398574293403,
1250623772529213867,
1247801806392316373,
1270887903461203982,
1300706181225537851,
1235997169795784745,
1175459439178191117,
1163625937634136454,
1321536496675205530,
1456392838079414755,
1154891831105233129,
1396961286134232645,
1153262697013735437,
1230327334075113749,
1167578063409631236,
1252848563369750885,
1213513463701598257,
1456084984787731517,
1155761337956380803,
1163337389230293135,
1160540707972280320,
1255116301170016394,
1238515049746075931,
1265823072100085918,
1210121192199336115,
1224430182195069809,
1284679215849304348,
1564171645957615853,
1247510428953288926,
1261859480623452167,
1166506180920234005,
1264111211852283975,
1246669096282779657]

def proof_20 : List Nat := [
1167845743925170975,
1260274040741720096,
1262420631052501783,
1219645179652296815,
1190671467726881851,
1181353162113319200,
1376148416287449143,
1175494480037974185,
1177140861531337100,
1152928309750112928,
1153785239744630785,
1234268121255133459,
1215509352304251124,
1216817565096404402,
1158845811289182304,
1193173136338886853,
1152924047547428872,
1172063457021813015,
1160054931450671133,
1205558104201294027,
1160897019050963019,
1454403905730744559,
1159490056865247266,
1548963004660584639,
1231465736766710483,
1538270872991867943,
1160335994731271222,
1157168577414366578,
1185032953509138523,
1537417508792927573,
1231185293961502965,
1176861108936102076,
1152928331344343111,
1153785239744630785,
1234268121255133459,
1215509352307200261,
1220195952011699634,
1250046934761546330,
1765708431912970273,
1190371902012268579,
1635677167618072785,
1267624968913940710,
1207252912825268169,
1155183131481428274,
1231453023729955103,
1161088952259682310,
1735890682530054379,
1160535279458218355,
1217662909536034954,
1255778283221123114,
1654809490313533119,
1227380779135807697,
1634261962085795570,
1267898679762403561,
1180883683970318541,
1230890168802635776,
1154066302421274626,
1459462465061409053,
1214075863935733975,
1563327300887237685,
1322385865012297838,
1738694643404943474,
1162922734975144282,
1211758917902803138,
1217778609519587706,
1378410415005456511,
1180519178138587543,
1219663267335082177,
1175721464397156523,
1455523463111463699,
1158289251788976138,
1232297865036955685,
1203591880303484955,
1377842921545437979,
1189525759031767497]

def proof_21 : List Nat := [
1167845754662605032,
1211868597527146528,
1375594420300245123,
1218225280364597456,
1642703988959148168,
1223585818102300774,
1209504933763534902,
1180813782977568988,
1233142152695926784,
1153222289791201283,
1459462478081507605,
1214075863935733975,
1211189164452705333,
1178270676936093706,
1540516968652871039,
1245827969549857225,
1163337408054662191,
1159696283042148352,
1210062646003413060,
1174126342951579677,
1548400260831966587,
1162873325519327453,
1208373521953513666,
1220006214953218066,
1185051044515021875,
1183053691717685346,
1698729623348322545,
1223427213537923378,
1712806259039119299,
1250429706818425177,
1765708439596459701,
1160336010674410551,
1203874731850663282,
1299361271125463154,
1206151365601958024,
1219704402433855896,
1456366665604224059,
1162223927566237975,
1537702130436944055,
1256231480004546620,
1269807907358629888,
1314213475899147907,
1180813778144194733,
1260444961800455226,
1152953324061044835,
1400340707382014334,
1269526707259826176,
1293665802599268419,
1171808777916526850,
1269452152666374471,
1152987134912933955,
1399214730299847070,
1201910452466606080,
1239338933607727803,
1171808777911316605,
1269733621856842010,
1253974394590975619,
1167583011983994930,
1256805224782750053,
1169272068035129918,
1185051089797124335,
1322650919070842978,
1152938070027817074,
1693712589672358491,
1192684108913766400,
1275657861321458209,
1207262599072714928,
1220194043892986518,
1152960065497186497,
1454419499650126063,
1189025071655481344,
1459461021113517409,
1211767092053545125,
1223853209765102658,
1153015996020867281]

def proof_22 : List Nat := [
1517517310939435260,
1243912967260454912,
1460588020750091327,
1211767092050268937,
1220475512729179206,
1152979866556330225,
1566982477104222448,
1329200160618512384,
1461716119478863055,
1220773466673115265,
1220475512456746058,
1153018195881816305,
1163653711290896624,
1423996338275061997,
1196896680956088478,
1421743248774902711,
1167583425561620672,
1252848563369750885,
1157168576526184497,
1398087117220930409,
1163959158881800204,
1257358987095995247,
1168133798440865985,
1217662885879701557,
1155480552640499784,
1257920742243616327,
1157485371551199293,
1185857860748346224,
1172912070100259010,
1256507944292557181,
1207820052788281482,
1196275872907751807,
1227821135161839768,
1423148493421802441,
1224153300636598442,
1425124797121995727,
1212942817840353468,
1172947738980959178,
1224725048042500199,
1219089914936143991,
1163165173778854206,
1262420643904155671,
1187034476049240096,
1154902350084154135,
1175493586332430440,
1177421648237334920,
1208145375035551906,
1547565727933162271,
1604689323264517497,
1156359334510653479,
1396961286100669285,
1192359820799676431,
1279871330942198219,
1206996106095644740,
1421177824954020799,
1197459630909517980,
1253974394590974901,
1167583011983994930,
1423996344427077989,
1188694324076687477,
1306335079463126367,
1155457323226783775,
1167843392311436871,
1203870056550010902,
1424557776747020821,
1227826079827710084,
1286073056250913737,
1319906071942525300,
1303533641242120697,
1210656244194701375,
1302404318515655031,
1169534232978337891,
1399776436711444565,
1169312820464767052,
1426812745307160941]

def proof_23 : List Nat := [
1164499026353573959,
1283530718927979867,
1164205793335836832,
1229494383536488704,
1174603118915747978,
1229217374403817647,
1207538577811435840,
1427940019670671745,
1243307891497104084,
1440946013833798625,
1462860719224320253,
1425966875691201537,
1357298316196290679,
1200779745534328900,
1228089273862430825,
1201631245333528845,
1463201281572401336,
1430757595459773437,
1463423253469975050,
1181945932160230395,
1286352124586520787,
1305775956158746887,
1463704456692863036,
1305206355448935415,
1185046487174037521,
1161667227159818420,
1300484023773073718,
1437287251353141749,
1319572439018971727,
1155482958763937954,
1236586854027711191,
1209310654728615002,
1152957949437035900,
1154067264532926471,
1232016115115241757,
1243912761186013185,
1457210816042202175,
1464833233287074009,
1456652806579901073,
1155457323226783775,
1167843392311436871,
1203870056550010902,
1303533641242120725,
1152965977516986816,
1218808503125885207,
1323504893306302720,
1304094392275300555,
1344680395782860827,
1233423769343976075,
1225297546281427164,
1205308220437880932,
1357848688303337855,
1333986272962322637,
1305557575695651928,
1547284188331013466,
1165698173436428818,
1467900887098901593,
1192664523866509355,
1375576526896837153,
1161944509862154467,
1466770039289266409,
1251734891423670318,
1189531885383290909,
1201107809211543841,
1605252411277214493,
1159117597133471786,
1375012889479497289,
1247228198024990901,
1376770677894386199,
1276496032061055078,
1168413762074054743,
1238245464363618404,
1357309664605626905,
1604689323269526226,
1153785514656141317]

def proof_24 : List Nat := [
1230890146589581587,
1163677958803042719,
1398087117254476651,
1201676667936190478,
1348552260145832639,
1176894501636747347,
1163341030406353593,
1168133798444167177,
1159397929966985269,
1246953319565185185,
1181372744077168830,
1198525336913277367,
1359262802158555191,
1154660457142661309,
1622454477372096794,
1177188619920945629,
1351085881569641149,
1224713019767914536,
1360389044588421239,
1538859984751555038,
1164009323576165753,
1397524098682348399,
1157203209282285581,
1349684482311639913,
1176612889204322386,
1351937037938545333,
1155457323226783775,
1167843392311436871,
1196317375377526892,
1205278679703020233,
1209502716754968853,
1399776445568786515,
1177470300991508566,
1215983929593594560,
1220772300216291383,
1354470381818159825,
1208977082886213819,
1152957949435364732,
1189308537000792109,
1217662898361513055,
1169041927162466336,
1189531893113218139,
1301589978790261025,
1305557564855760219,
1539464037994950902,
1153017784558928662,
1165382889121271815,
1468457927211226205,
1154067264529633473,
1232016115115241757,
1161944509862465537,
1466770039289266409,
1234276710959357998,
1377268825279762439,
1164853885978955848,
1605816254852194488,
1232070194592051236,
1205861413617140505,
1159974538286243887,
1232580585622593605,
1208110253916414054,
1470475445936881766,
1262710176692265046,
1152957949435977918,
1192622743198388231,
1233142152695927329,
1153222289791201283,
1211767096091803925,
1167019924558098557,
1253411650762125667,
1238235432141385854,
1699285465649291801,
1324185096611959125,
1305785397875693463,
1155457323226783775]

def proof_25 : List Nat := [
1605816254852195911,
1203895208576643108,
1303533641242120725,
1181096286964772864,
1205308226175099421,
1324344507252367480,
1181942085229328075,
1187669870373875736,
1233423766957814161,
1358968063820079184,
1211213148356628634,
1259462194581065880,
1255736867945838527,
1167957538640753005,
1670631120955642224,
1177487430711378058,
1153017784556413404,
1165382889121271815,
1468457927211226205,
1156359334510653479,
1396961286100669285,
1192101573912072207,
1280997162196976079,
1172374409065541699,
1217662887389516233,
1169041927162466336,
1189531893113218139,
1201107809211543841,
1605252411277214493,
1159117597133471786,
1375012889479497289,
1209811681316786284,
1285506402425606617,
1324628325872685727,
1377833494734323885,
1181692425641186405,
1224981855208760090,
1168414725034500276,
1202184919802327157,
1198834569392820366,
1375290522222424543,
1604689323269525740,
1189308537000792109,
1378396242618528863,
1178833214640119839,
1464236008651592791,
1175721463605895439,
1163341039919608595,
1168133798444167177,
1159397929966985269,
1225033597907456111,
1376706482326347847,
1163695414603542724,
1203120330413424830,
1467332095922851840,
1220271059300118657,
1540521366699634881,
1325220685185356232,
1217662902522331335,
1169041927162466336,
1189531893113218139,
1301566888492429601,
1204433696174810459,
1187073643102171199,
1539464032321774359,
1185022985431760913,
1671194412390310068,
1324627169200271744,
1261607206210932909,
1613150821160490333,
1211200706909552969,
1172344997379899477,
1229595194494968193,
1547284188330976374,
1165698173436428466]

def proof_26 : List Nat := [
1467900887098901593,
1192618894637273131,
1540521366699635233,
1213513328094351574,
1456084984787731517,
1156359334510653479,
1396961286100669285,
1192359820799676431,
1279871330942198219,
1206996106095644740,
1421177824954020799,
1197459630909517980,
1284378391143162805,
1169823688655188253,
1218507377062573401,
1165945976712949852,
1157743002715747410,
1173281926193099283,
1204715813500653605,
1163165173775814710,
1158839909764255767,
1162242686541713526,
1537702136074530999,
1471363369576263828,
1693149784473659255,
1234554134972228717,
1190940281694228647,
1325578373327597688,
1631760820445004295,
1238245257771184598,
1200507890193289270,
1359841424270086878,
1536854564107986761,
1219926087154016369,
1210358704525657139,
1205563032341094927,
1641894119828455509,
1174373870153831014,
1287194430403113421,
1303079421480514670,
1283530718927979019,
1164311914377642144,
1229494383536488704,
1174603118922089585,
1199415524184907951,
1198838149952704654,
1298480978802606559,
1183638295102201975,
1475506399334215850,
1153017784553959462,
1165382889121271815,
1468457927211226205,
1153785239744630785,
1234268121255133459,
1173203508933038273,
1181372747045928997,
1160540707972313345,
1376706481789010058,
1169041927162466336,
1189531893113218139,
1175770664200597793,
1605252424028304147,
1159117597133471786,
1375012889479497289,
1222218708017058073,
1305812526847910615,
1548192036875034820,
1154891832435904748,
1467332095922853445,
1154405914749825153,
1230327334142230817,
1269752655254753282,
1540521366699636355,
1156359334510653479,
1396961286100669285]

def proof_27 : List Nat := [
1192359820799676431,
1279871330942198219,
1206996106095644740,
1421177824954020799,
1197459630909517980,
1253974394590974901,
1167583011983994930,
1391972037475950949,
1243912761185439967,
1457210816042202175,
1161679322847858905,
1465646529833468134,
1185648606422872121,
1388031454172225764,
1302385894363767055,
1261859467538076163,
1173281926194451128,
1204715813500653605,
1163165173775814710,
1158839907347914775,
1162242686541713526,
1389720391878176951,
1233161045705322644,
1208977104159781395,
1360663113285079100,
1391409357938507887,
1154630081270641308,
1172063454605979930,
1159963258913100390,
1622454480173912267,
1166177974435754517,
1176316721010267485,
1174373870159085585,
1255663872892334541,
1157437475653427313,
1423148485150270320,
1234844260920393781,
1202469626018168863,
1219923546496630954,
1186434564347393075,
1303241169371090999,
1388845778830946433,
1303543673599365243,
1265251744546390543,
1343201769176560760,
1163696312804180119,
1254552052374860066,
1299049144825012311,
1285331647790108854,
1650366708131017783,
1476410611013812304,
1195724215249528519,
1476913225550487721,
1227533706928326427,
1205568943021658213,
1706070310199496789,
1191330275596997140,
1641894146036212189,
1478432010109034615,
1664159573600556829,
1304753909348880596,
1298199566439289357,
1153017804170498585,
1163677958802788359,
1398087117254476651,
1201676667936190478,
1348552260145832639,
1176894501636747347,
1217662891416326841,
1164853885978955848,
1158839901710672056,
1210954349382750342,
1218793043224064711,
1161089985064292559,
1399776445601280069]

def proof_28 : List Nat := [
1157474244602089558,
1224981859235361648,
1182765893240619183,
1355318655072538847,
1203120350008221882,
1219429272415903744,
1300983184502370365,
1613706029332725798,
1288042276509217247,
1614003974615119464,
1152933760181121296,
1538340894134490249,
1157143633239429158,
1398087117220930409,
1163959158881800204,
1280434349648663407,
1192359269817397315,
1349115412298117579,
1176049939250892884,
1350810313431900855,
1196896680956088478,
1421743248774902711,
1167583425561620672,
1252848563369750885,
1154916776712499249,
1257358976325854789,
1187293545727013049,
1203597045656412551,
1252897147838394659,
1424557788289851413,
1179975333786898564,
1270896628585652450,
1167864761954938941,
1197681457427423600,
1207889329773015427,
1188690823577059711,
1198023268090515844,
1229217376936567744,
1177196459011666173,
1215983937109979837,
1182787614198452580,
1355318665005375711,
1174366317221638622,
1202469629507953101,
1174663321639948607,
1287759241722605743,
1157485371555648030,
1185857860748346224,
1207560706543390974,
1186434562399342977,
1256273472315265147,
1176850939275493469,
1191268969417789511,
1204723014114341341,
1168125488918192188,
1367149732309106741,
1195191750685987018,
1425124797055017337,
1194628664165626061,
1425966896225751511,
1186466095663915159,
1227810093203022298,
1183617260179791977,
1154902343909785770,
1360936401613410571,
1197123522637037641,
1212599494912102648,
1357001933084483757,
1235724834241523816,
1358692707190862813,
1305814855160017191,
1368273782830208141,
1241394470699520454,
1480314307879784875,
1228688304310354000]

def proof_29 : List Nat := [
1213744152299868312,
1223019154978869729,
1170122336839549097,
1361242061637784097,
1366586941068960903,
1241637942009172320,
1156913078938182052,
1306902963277087335,
1159996039766564873,
1361843218665255528,
1429350357881214083,
1271996904011629026,
1518868130869433623,
1362068692653326886,
1424357744400863394,
1156922146635645165,
1397524098615137123,
1197454956005077030,
1420614943585719221,
1207030330443927707,
1176288135719232447,
1200838224033599647,
1427376997474939152,
1164240977086828564,
1427940013563408640,
1166217696489328699,
1172345023519793354,
1357384979289625083,
1167872954823832523,
1537777997866369237,
1153017578417246246,
1156640259328872463,
1399214735148237671,
1167583425561292839,
1252848563369750885,
1154916776712499249,
1467900887166006853,
1194937761673891884,
1203597040018760051,
1179968736950571363,
1464522279126900962,
1167864761954938941,
1197681457427423600,
1158578428515446979,
1224981862187860845,
1224724083921866807,
1176850938804547703,
1185303634931863623,
1218556302092464328,
1210627520790229093,
1465646552885268855,
1159139863855403177,
1259329441134470729,
1480277386124685348,
1262420633250599050,
1195710580956606568,
1264688036428804253,
1374164565327663184,
1219685238290538882,
1396961286134231040,
1163677271152029709,
1256231494461059947,
1167020062030581812,
1255105517110628707,
1223598733354209473,
1255663858228646681,
1175169025200029749,
1399776440267030687,
1224715216528801808,
1219089914936143991,
1301272840086073662,
1172909527949451402,
1181968202202665142,
1262139306517356939,
1480559890635579588]

def proof_30 : List Nat := [
1563412375615460073,
1199465964865847533,
1566421993234093505,
1295645193206575165,
1565864286595977419,
1261624860036628536,
1546196342005769652,
1156922146635645165,
1397524098615137123,
1197454956005077030,
1420614943585719221,
1207030330443927707,
1253411650863096767,
1166738174720249907,
1459462466303414631,
1213794663820161347,
1604689341333738553,
1194042348636221650,
1424557776748032180,
1158003586401521796,
1375038614656180453,
1167864761954938941,
1197681457427423600,
1197703450278228163,
1229494396689974205,
1158618009876623595,
1224981862187860845,
1207594793279377463,
1265801424760992129,
1218812832469307451,
1457838969169023949,
1217111548028477660,
1259047882087870517,
1362720899475476746,
1258488724590653477,
1195490887562719241,
1227810093203022202,
1322933971692658793,
1262420633301123143,
1175466789494632551,
1546439832086144148,
1202573461180907698,
1539958348563813761,
1199120855273443456,
1547310509048092095,
1179114831842062448,
1203597056879469949,
1327502307616706915,
1217380515016213853,
1164474839350325358,
1566421998334997851,
1169641024449228861,
1536578710001537109,
1187298220346273913,
1537778016372449671,
1158845812597669905,
1455523459925082309,
1175747573908721890,
1172923821050102547,
1240010120210247852,
1181924563135909911,
1203981185770967140,
1305775979276956181,
1229519533495443841,
1210062645953933380,
1163436894848840426,
1565577574829229495,
1538642438721856856,
1539958324963124668,
1199465964871487616,
1565293844575499713,
1184828508356296721,
1485626373477114050,
1152933760129226106,
1156922146642342146]

def proof_31 : List Nat := [
1397524098615137123,
1172403683077828646,
1279871330908651977,
1192078070960123970,
1347989447597445583,
1201945911969394771,
1420052126977675963,
1196615480840499357,
1422869217434923961,
1167301262146203774,
1253974394456449385,
1202557791782744189,
1306335069799716225,
1194909863912484981,
1246687941100380531,
1283300582250287618,
1255663858228646185,
1175169025200029749,
1260739828217557151,
1262142528314470716,
1423148493421802241,
1224153300636598442,
1350241389783557071,
1253141992417525847,
1215697715943985277,
1262747262361858290,
1283530711898571519,
1243283292540305532,
1287759222662288353,
1164240977086828564,
1427940013563408640,
1220783434249408654,
1265801424760992465,
1268895592083231018,
1260168351242760621,
1179694408870449386,
1381278116450915021,
1209271137273892957,
1547310511799473597,
1180883392852472093,
1545862361941136723,
1180037317463749079,
1156605833653068002,
1234832171895509010,
1243865623065378847,
1183937979852412051,
1257920749759849907,
1251204995839971516,
1163698115986244341,
1212314313780785625,
1172939144702357703,
1254552052374860066,
1377833482282197079,
1174913183310278853,
1564721950319317381,
1175747573908344892,
1264111210644149011,
1363296020207612093,
1429644064691503575,
1235430851699331254,
1236008106997367517,
1229595267235607701,
1210062643489337412,
1230657461184590029,
1168409572351083963,
1238262921306525924,
1358142057990492697,
1195191750685987018,
1375293761853104505,
1206428552122163294,
1353907427753816790,
1260230132201136279,
1195177938540359910,
1190932310603424263,
1227810068792512730]

def proof_32 : List Nat := [
1258209158071767488,
1196005730992312367,
1222732323272626468,
1175170673443492061,
1483402208187830539,
1380152568934495017,
1268660028191707888,
1368273792728723755,
1240771045826540036,
1246969553952596731,
1483987896957026619,
1212063275477790828,
1306890044049388697,
1429073003291451401,
1236293299234550225,
1429913305002656723,
1306331434043236816,
1371397971487170616,
1225542051590267117,
1399214735316121187,
1156922009166696460,
1350810316350485347,
1176331689088757934,
1349115416156652211,
1170140065966608391,
1399776434997932115,
1179774123613343830,
1351085881569641165,
1168418024425783336,
1355881527950876789,
1174128492400144626,
1163375593601937594,
1211017985597944162,
1167872965560275655,
1205277295198900378,
1168125972990943940,
1374742902419301074,
1378396223814352934,
1153785514656141317,
1230890146589581587,
1163677958803042719,
1398087117254476651,
1201676667936190478,
1348552260145832639,
1176894501636747347,
1376148421959156409,
1206174634344280310,
1377545558747202267,
1358414598428319940,
1181372812545978511,
1154660730760458248,
1622454477372096794,
1177188619920945629,
1351085881569641149,
1224713019767914536,
1360389044588421239,
1191817899861209566,
1234268116474540231,
1153503352467869700,
1220773471315824921,
1290123590197121276,
1163351501991479045,
1328862813117050880,
1192891505853884167,
1260742850094973185,
1738131855453884623,
1240578083052597498,
1658202859115554495,
1366285310768415212,
1285282385508196774,
1272319137742807750,
1365749034540041160,
1270610211832087236,
1399214735316119552,
1156922009166696460]

def proof_33 : List Nat := [
1283253985477718883,
1171811596517552268,
1281560318207869379,
1176050490533474477,
1347989447496774327,
1206749130360852565,
1420614943686374331,
1188171094133780637,
1252848563336188267,
1188411885399478323,
1257358972030783855,
1172972408334528629,
1287194430671855997,
1174373870156435551,
1422303995476926925,
1172685226386051130,
1423148489176871376,
1187841994577608757,
1229494384342003888,
1174603118915747978,
1215697710709207215,
1243012124075610468,
1355881526877024383,
1224449205143605442,
1287759239340745681,
1262764989355258275,
1522526885833024255,
1224202780120125829,
1260739833888261071,
1205305474867065373,
1286348827527836362,
1182491360276291797,
1227810069060964506,
1217394465438994808,
1197123522637037645,
1235975112755957972,
1520838174183900123,
1284985706881134906,
1521401199568482733,
1241654090770461216,
1160828930007208356,
1315909955031220839,
1194350278529401045,
1253497348227633699,
1428505867152417749,
1288876675227803945,
1479751701423091879,
1326671014185222568,
1486494712216842404,
1497527692722196563,
1269733639609689282,
1485987717851850371,
1156102196107849757,
1483703138009178299,
1287198058899862132,
1181101732532061829,
1329982395814703429,
1496364289348039889,
1486198060219966145,
1366284298565402770,
1429982523433705622,
1216828782276276984,
1466206246067060972,
1165101827868708908,
1399214735316120673,
1156922009166696460,
1283253985477718883,
1171811596517552268,
1281560318207869379,
1216000973652963445,
1353064377163005989,
1169032034158866637,
1464522279126901851,
1284386263197376558,
1217944430382022717]

def proof_34 : List Nat := [
1227797492025561719,
1353623752126587849,
1251158406666752202,
1352496471858361077,
1186161186442072252,
1156605851087102421,
1265877299670692380,
1210062646003413243,
1257490770736099357,
1680739272729605799,
1174373870153839777,
1400620585036251597,
1211204219489288262,
1224981850863939773,
1486896868641931388,
1185857889589839749,
1487152779990069325,
1288320755479140017,
1368001306185544443,
1681865656459319133,
1183614178423386879,
1490418187305554395,
1216828771777742169,
1165587881546137638,
1467900887098901593,
1154439174372593707,
1230327334142230817,
1220494534330388482,
1207262602574414065,
1290404790319223270,
1310866920348002049,
1185588338972012601,
1218230040018478163,
1161957915545031123,
1167845746241138919,
1196294560783569162,
1161667234189058761,
1190640600554099037,
1257920758081635013,
1289520650072707190,
1270896628585653013,
1330863653076365434,
1483173304398951627,
1169822650061698213,
1163351472966418630,
1210690330713624951,
1353064373941174647,
1159224386446520468,
1154902343909787209,
1182244726508113998,
1356437340540965251,
1181918307096765185,
1168159167484776843,
1257929886782550188,
1181924562599645303,
1270065471212277942,
1265801435129488345,
1370067985910305190,
1359825341673862279,
1228688304310354000,
1168998635972976792,
1331109944451756302,
1497208564053578281,
1159681665659793785,
1192891505853882651,
1260742850094973185,
1500023378647728335,
1250736759062041065,
1310304120515569695,
1240578083052417632,
1658202859115554495,
1324459212833579500,
1309178259938377915,
1366081910313112179,
1307533249578418324]

def proof_35 : List Nat := [
1211199754686612012,
1489054854994788437,
1163633153915707591,
1158098349065241372,
1163351485147140325,
1155473952131818241,
1605816255154161223,
1198239459460608036,
1356437340540965589,
1538079741782241833,
1536391190106834262,
1540521366699634688,
1156118955914162340,
1219070120404553915,
1209310852584681513,
1563878841779295677,
1158845951927656561,
1167561915422098044,
1154891842798641940,
1605252415337006661,
1195988757202112534,
1374447889719889927,
1613749308357423241,
1563412648888206774,
1613150821159347642,
1199178029659975807,
1614030661327934911,
1209610685236191377,
1566423730313765069,
1168777836959740181,
1208106133899122100,
1537510331948662805,
1219352214261023092,
1165382889114699090,
1468457927211226205,
1163677958796423496,
1398087117254476651,
1192106518728028174,
1280997162196976079,
1172374409065541699,
1253974394590974409,
1167583011983994930,
1284378365067256165,
1158064677362020501,
1465361908424458469,
1180240452084727900,
1259047879637829049,
1289537131875504330,
1565856709434909461,
1489029636392341675,
1172386939412828359,
1371097266296173739,
1163358482691966565,
1169278734213500948,
1285506395412418925,
1172685226384843388,
1159477692459078096,
1490135611808903899,
1202469626018168839,
1187569659927986314,
1261859474114310545,
1175170054967742519,
1288320733030391967,
1186443349668524195,
1201371559580234204,
1195711689896084142,
1264154429725827227,
1546426156831150160,
1189308811857363122,
1466206264802591839,
1371382855114035341,
1466770045262258413,
1180036768680980765,
1217380514244665570,
1183959826452009315]

def proof_36 : List Nat := [
1257920749759849907,
1161944648328241198,
1565289014350479591,
1349428913475252287,
1168203639694226585,
1327723446624612608,
1209504915979982442,
1181106044089561250,
1302960132936098333,
1261607680835973317,
1208986292789818717,
1371069363861024805,
1176591887148058213,
1230991025842737339,
1153018058796107099,
1163677958802911490,
1398087117254476651,
1201676667936190478,
1348552260145832639,
1176894501636747347,
1351937053171937977,
1211202906704560487,
1172345272257806421,
1177188619923542111,
1163375688628638397,
1177470300991566178,
1353064396759302848,
1202197218394927113,
1185857857344389344,
1183369801663115370,
1355318655072538645,
1546452730949423238,
1202557791781257394,
1468457932009792897,
1165664638957121665,
1545586817207022681,
1203100673635177224,
1216541469834323323,
1233439085008413873,
1465671764545060999,
1203040337619816494,
1280434349648662528,
1192359269817397315,
1284378366677922251,
1167301262146203774,
1253974394456449385,
1156922146637131901,
1397524098615137123,
1194921681214681126,
1306335083287834995,
1177707247662752169,
1204152018278113333,
1183431234441859215,
1176288125820354581,
1164240977086828564,
1261302704182096128,
1210650058144698427,
1256507944292557175,
1207820052788281482,
1196275872907751807,
1209806736652357784,
1288320734439367129,
1174345972195381384,
1202469629507953101,
1186449946200174669,
1172948218406162906,
1241894743170986104,
1265801424760992143,
1174878133948813334,
1204996651984048517,
1214319544355623131,
1154902350084153879,
1200517715049590888,
1181924561223598134,
1179417470400843876]

def proof_37 : List Nat := [
1154891832431137406,
1399214735316121157,
1156922009166696460,
1283253985477718883,
1171811596517552268,
1281560318207869379,
1176050490533474477,
1347989447496774327,
1206749130360852565,
1420614943686374331,
1185919294320095389,
1423996350131573203,
1189609328541307073,
1204152012842041576,
1159224386444742799,
1375012889479497289,
1205887524585689196,
1170123578050831301,
1161962317689033906,
1425689049692623079,
1194612308864438426,
1425124792726249943,
1180881606731862049,
1219089909600736595,
1327442387236376635,
1282686706264393053,
1209282267158663254,
1354745604597867965,
1491602769568452744,
1400620591897977837,
1198005880853692486,
1202469626018169792,
1168421322876649647,
1187001901238243445,
1219076720042045546,
1288320738667729167,
1198835962155438334,
1355318659636269535,
1243625805295064245,
1427377009826952159,
1212924743475110007,
1172114994750739402,
1285795976955404423,
1210062646003413065,
1235975112755564773,
1565864285018690523,
1235744093663834709,
1181945932163027933,
1234549738134335699,
1177434639726125223,
1175821514938904772,
1434198165080605459,
1181686727228355035,
1227533677379957528,
1328629585739026533,
1161108403293447602,
1494102515312907451,
1225625413412557794,
1268344190589870679,
1428505864233119753,
1546754066173972777,
1400340716122566656,
1156640396734279718,
1398650204613305191,
1176050490533474477,
1347989447496774327,
1161414341684858965,
1605252411277504694,
1183324445701210242,
1353623757696557077,
1205563032343441614,
1350241387869716565,
1177470300991574111,
1215983929593594560,
1220772300216291383]

def proof_38 : List Nat := [
1495770820126909137,
1154891832430321718,
1233142152695928389,
1153222289791201283,
1452709140326699285,
1223869764161638593,
1659891338567413969,
1199206623003824615,
1342407583680058815,
1177707247662752169,
1163345908683890741,
1196097746057326601,
1219674930317430791,
1163109376066302118,
1217944436487942167,
1258247509400850529,
1231453034237386799,
1223644777246593057,
1192049826081522457,
1160535289199227297,
1453308798694789403,
1154656203430817988,
1376419663253033246,
1231741374345830408,
1220216361797804212,
1234843853686370687,
1632869944880386079,
1259365169667109211,
1339059990909523903,
1291244404445327714,
1635403317265745667,
1495210682387018107,
1564160730666775187,
1373135889081619213,
1339874721021526685,
1216830088634196005,
1154891832430322448,
1546452736970118725,
1161369397517779074,
1605252411277504694,
1203870056550010902,
1304088619769795093,
1495794794820088093,
1177421648522903606,
1181106044089561250,
1496608919912206877,
1604689323264516165,
1165382889117978817,
1468457927211226205,
1213251778495508607,
1458336647263564865,
1163973043220091096,
1397524098682348399,
1157203209282285581,
1282128147412202345,
1172092796633116738,
1422869209079370181,
1196897093239419071,
1420052131071251383,
1167019924558098557,
1253411650762125667,
1194893370096808062,
1466770024628216179,
1282127800844837648,
1189531893113218135,
1272583769148166674,
1217944427143112054,
1208097686087102845,
1204152012842042143,
1159224386444742799,
1375012889479497289,
1175721468004257963,
1376706481790776083,
1223012488873869414,
1299606534712209577]

def proof_39 : List Nat := [
1288123434882863205,
1456665325668410984,
1212348400386339106,
1565856727419736263,
1186161186438205548,
1259047903327293909,
1496324212285870282,
1258488716268749303,
1180881606731862049,
1563355660656096595,
1157719911382233129,
1203594837740311892,
1214848134673543406,
1210358694779339834,
1205563032341094927,
1399776434933096533,
1169312820464767052,
1260168357819744621,
1172685226386698773,
1256507954275418576,
1200784347356987432,
1185857859138134288,
1243002370926506061,
1261302704886837375,
1356745611887382670,
1301858608963269119,
1186443349668664021,
1200779747413029338,
1204724792348483689,
1300732915719643215,
1304389274294006283,
1199120305866736132,
1165024931593769329,
1467332096023860321,
1199465964870406189,
1458907018953582017,
1214075863935733975,
1218232656191984693,
1332603215409999904,
1565856721581347053,
1233437026662114064,
1456665327176929415,
1185648606422856139,
1564160709997175012,
1372802601783153861,
1457775215547125965,
1162846937206693944,
1309985988009713858,
1255109161490841615,
1203057929164116462,
1309984552672628827,
1152973397212028943,
1248431900255646254,
1528995232209887232,
1497166441277817747,
1203902422815166822,
1291970152315253960,
1153015311713996981,
1451047762199794158,
1221339168439721984,
1194029297719838069,
1263261070471152175,
1398650190067556589,
1156359059213266958,
1400340703875326821,
1171811459112144965,
1282128147277685187,
1167583425559589003,
1252848563369750885,
1154916776712499249,
1257358968003974725,
1210656244195684361,
1284941383840842103,
1167864761954938941,
1197681457427423600]

def proof_40 : List Nat := [
1174341027211243715,
1202469629507953101,
1158583923505819725,
1224981862187860845,
1207560706539868215,
1265801424760992129,
1191228284751663163,
1286073056485679581,
1186527596844126358,
1159397909314761178,
1182488061301256345,
1261859473946108058,
1181924218716320355,
1498015330274054539,
1565658103928275143,
1152924119924770138,
1188770053212598436,
1540521366532568415,
1216072851657765181,
1537705703883288613,
1177694885354639527,
1564740083201040617,
1157806773153140883,
1208095688538338642,
1564531929427783701,
1152937814113240500,
1189044108733575295,
1563363219731969377,
1157719911382216767,
1498577864554009938,
1163633846820233285,
1546158769510748160,
1188765655350366406,
1540521366532568415,
1242250298787623076,
1547304118069788907,
1164475929125957643,
1565864285555701083,
1173564973299126319,
1216817561624670436,
1163349774495862846,
1163420420511352247,
1185304943368815151,
1536291615697171799,
1162786599056646200,
1263264389021126850,
1613150821153923309,
1193741080976445447,
1163358482720863845,
1289265825691627792,
1499174140501213237,
1152937791761973317,
1161461844345638919,
1163345909523161270,
1183431234441924696,
1219658032777195541,
1499140419504570406,
1225542049236701484,
1399214735316121187,
1156922009166696460,
1283253985477718883,
1171811596517552268,
1281560318207869379,
1176050490533474477,
1347989447496774327,
1206749130360852565,
1420614943686374331,
1188171094133780637,
1252848563336188267,
1188411885399478323,
1302972282205639023,
1202852870364467341,
1548407476780479871,
1194893370101076144,
1351937042401796467]

def proof_41 : List Nat := [
1222201117458248240,
1176288132833186519,
1256228663205998909,
1399776457078661213,
1197724199701762124,
1613706011930239933,
1191251374901408062,
1260168366141645277,
1172685226386313628,
1423148489176871376,
1187841994577608757,
1229494384342003888,
1168410810222510218,
1187001901238243445,
1219076720042045546,
1197681456874520847,
1207577200877769002,
1427940019670671745,
1270892439217443358,
1368839629000938783,
1270627458238771678,
1431885341464745249,
1207861976856588541,
1274263833587863935,
1200501225546089679,
1168998633407246390,
1201340083979514126,
1154918771925934167,
1223010359546651245,
1367149733416149161,
1333094563966718497,
1358692720011264375,
1235430851699912824,
1425709322038723293,
1191537660005527820,
1375012916610654931,
1292341304078717089,
1305775968103449049,
1181744521196437694,
1213744160386179864,
1232018526135664912,
1213458693774749928,
1222458674581328321,
1285506401049568199,
1162213822453542921,
1272572571700138167,
1195191750689796171,
1546707058962121081,
1190108432952664090,
1352496487695368565,
1195456801119551561,
1353907436075700602,
1182488061301346655,
1214292331122835610,
1212599224111878524,
1197123522637037741,
1217394465439797515,
1521401196581122125,
1305814855160738336,
1368273792762274957,
1241052520807248292,
1161389744019714804,
1317312930979332658,
1159997071632244885,
1333426486283112944,
1428505864231605525,
1288876675227803945,
1479751701423091879,
1333707751164027304,
1374467671519731874,
1163621277894918180,
1378396250738552832,
1201070017176768763,
1605252423927436061,
1195988757202112534]

def proof_42 : List Nat := [
1374447890793426951,
1270351409749189244,
1172345831409074279,
1237177014054551788,
1566982488445158741,
1221416615226904741,
1549531864992867701,
1160059331292344349,
1205558104201294027,
1203124864724348969,
1204441256105903483,
1180320853855596768,
1564721961089889721,
1173844249101570108,
1563595904081023172,
1160335993058574392,
1217102819610584434,
1163621265734451218,
1467900887166005248,
1154405365027557420,
1230327334142230817,
1188687861962084354,
1540521366532568415,
1201130348798202156,
1210062646003413789,
1166245043603681309,
1163380278707873117,
1177694889174986752,
1181435143023116521,
1185367475811487798,
1538270854302930263,
1157725958208561198,
1191766909000938834,
1166432789374713930,
1374447877944524871,
1198293197389639817,
1352219886434292437,
1163899040680411846,
1397524098682348399,
1157203209282285581,
1349684482311639913,
1176612889204322386,
1351937037938545333,
1158556848434262217,
1354745603019858797,
1164228883650117648,
1185857860212027648,
1221087999757774954,
1167560698051142351,
1604689323263942710,
1153785514656141317,
1230890146589581587,
1220208390640177392,
1451047778257129665,
1289730583630614772,
1657639703104354057,
1208749555187183793,
1566982488982226301,
1500026412140859557,
1172397440910336659,
1237413137986203672,
1547843153611612397,
1155503642402451456,
1233423773587289671,
1155178117803888748,
1352496473183359118,
1244414832259149872,
1206705493743497455,
1372263848206168689,
1739258923591832219,
1248196596532376332,
1635674472106121103,
1162333263642722583,
1657921423866806455,
1291171437332623390]

def proof_43 : List Nat := [
1217967310175958718,
1161692810623807525,
1545299433426916729,
1170388552787050569,
1566423710719038901,
1373416605310636814,
1208175540570305172,
1219354272658968597,
1548968987617927168,
1202557654700347635,
1537155418009630081,
1199465964871487616,
1547843153611613633,
1215984477454364744,
1547270104731115719,
1170750567196889185,
1538264895437559127,
1160245491437822725,
1210637714964522354,
1216347732685242441,
1216817584273446333,
1173851053084712977,
1207810592635846852,
1152924116854677539,
1153785514656141317,
1230890146589581587,
1221674183659024941,
1219651717362099241,
1375024709246407444,
1167643214069366821,
1225273287631822854,
1176931970174775396,
1231284118759842037,
1176293850727121084,
1163620031065579665,
1302972277910458368,
1221416478140010672,
1400340712801375605,
1156640396734279718,
1398650204613305191,
1171530397660278923,
1280434349547991495,
1201946463250976837,
1347426428890981051,
1207012599039479892,
1421177824954020799,
1197459630909517980,
1253974394590974901,
1167583011983994930,
1284378365067256165,
1310572988994433234,
1425124788699480819,
1272846136237977721,
1547843152505208886,
1198556945372443016,
1172923829250183271,
1201371969180774520,
1303798560831455319,
1161378330126811355,
1217102839206225271,
1263007157775880543,
1424557788289851413,
1191515807832035460,
1357570729931690707,
1233754647244665141,
1360389042844685023,
1251487777425314085,
1272572559989936344,
1334806503970664740,
1259047879637689031,
1182221635372748954,
1262986610904297859,
1204177508943589559,
1195724193183105421,
1252307951927521550]

def proof_44 : List Nat := [
1367149732747014567,
1292331276888084729,
1227533698368954841,
1209564573514699168,
1353938963467579475,
1177160033561399316,
1255663872892334781,
1172973095931990152,
1400620587281838461,
1198005880853692486,
1173495022604211136,
1164185798917869816,
1215983928251760896,
1235967620169138346,
1520838174183900123,
1174603118916841786,
1215697710709207215,
1243012124075610468,
1261302704886837375,
1305548085176176782,
1521964000572224657,
1270630759257739585,
1431885341464745249,
1207861976856588541,
1274263833587863935,
1195490887558078583,
1227810069060964730,
1228087215415468137,
1197123522637037837,
1235755077643391397,
1273706511852602333,
1241638079451157023,
1212632820520178082,
1306617090891391389,
1155488864679440595,
1253497486090720017,
1429350357847409621,
1271996904011629026,
1518305180916012311,
1374171979632353830,
1176008238405456036,
1306335056360529956,
1208750378693251430,
1548968983624889725,
1213512913982279897,
1459462478450930749,
1156640259328872463,
1399214735148237671,
1172093208985268263,
1280997162062459333,
1176878697078894732,
1347426428857434809,
1201664713414111314,
1419489112431911615,
1206748717424275612,
1256231495803863995,
1167020062030581812,
1255105517110628707,
1212063343677550777,
1365473601155322819,
1191790341051043898,
1274263816674537632,
1262142528314405059,
1423148493421802241,
1224153300636598442,
1189268489430639567,
1177458001378873880,
1188130344588210880,
1270593371095372165,
1368839624403658017,
1187856288732467276,
1432448217463910576,
1198892024075055181,
1399776442415411679,
1168420221186670608]

def proof_45 : List Nat := [
1288320742962749557,
1272879395473199298,
1456652799059578934,
1214920426653537046,
1157743002719712306,
1222478193213059603,
1219651703201567687,
1263356111895368064,
1181924568673075207,
1186703385192165573,
1177421656307376667,
1214601359725285476,
1546707061679722680,
1251734890703429658,
1158859355497938973,
1190142518984724614,
1356437335205962101,
1239947235600216253,
1359825347143143447,
1235444324037521781,
1213744163607798493,
1235141409489801665,
1353094618565546199,
1196294560779817014,
1261859473946108617,
1204458296708739175,
1264679584033911183,
1228930198193864784,
1272009684024819863,
1223061075621311103,
1520275356771086505,
1270033310782886420,
1354745607518098393,
1172973095931990152,
1286348833165123965,
1190946604962324693,
1227810069060964570,
1222732321661755497,
1201631245399642333,
1204731390340699352,
1430757581500547151,
1241394470699651420,
1300732929141002667,
1240809665837707797,
1365738103395668731,
1269185247947923771,
1159997071632244882,
1253497486086017520,
1429350357847409621,
1502234707571532251,
1299092369913557041,
1272302363013640615,
1198564571491702034,
1172472334558028145,
1253727000749670438,
1548407476981531157,
1163995719977619699,
1397524098682348399,
1157203209282285581,
1282128147412202345,
1172092796633116738,
1203057936830845381,
1237418356758098037,
1547294336165257453,
1228357285984055474,
1305775956426367507,
1214320091341287680,
1305206340415308311,
1162222826898423902,
1545299432319344823,
1346592438148284489,
1681302635034646549,
1257381090323223171,
1223599283408778919,
1223041005222187399]

def proof_46 : List Nat := [
1682428857734328489,
1157456785191653396,
1224981855208760176,
1174603118915813500,
1682991326784184495,
1298449853275041955,
1751108128810529021,
1275483597510816177,
1680739275650352815,
1301833531186139904,
1503366036198969821,
1192609476960866387,
1549531850363789857,
1202838580676251846,
1499460247299421567,
1161122839821177479,
1205558101787750635,
1237418356758458923,
1547294336165257453,
1228357285984055474,
1305775956426367507,
1214320091341287680,
1305206340415308311,
1162222826898423902,
1545299432319344823,
1502810500282335305,
1497771716945491141,
1174878138524660349,
1264111205006868869,
1257939093062971514,
1264679584033910903,
1228930198193864784,
1168998652868771991,
1193538230656602745,
1309746662786060477,
1244135826469044700,
1310304107867099327,
1503113905802322550,
1504799310492500114,
1306335056360529989,
1208750378693251430,
1548968983624889725,
1213513328094351574,
1456084984787731517,
1187081203352334500,
1168150431823741719,
1263356111895368064,
1181924568673075207,
1186703385192165573,
1177421656307376667,
1214601359725285476,
1546707061679722680,
1158003723458781210,
1209504940104605923,
1199720503894053031,
1219070120404555195,
1375387688475185795,
1708861814693875917,
1158845952132587740,
1176369507900469443,
1163465154832851000,
1225850834100674758,
1192646109810393126,
1546158769510748705,
1154425708191666374,
1230327334142230817,
1213176184935911426,
1458336647263564865,
1220549513538932952,
1207262602574414065,
1199465964866576877,
1658765534358824385,
1335124827189547496,
1375576535655940645,
1187298220346011894]

def proof_47 : List Nat := [
1547843132976185735,
1224982816649621670,
1154918768939024455,
1181358661130350901,
1181924562599645385,
1206147421132263808,
1264679586349155035,
1228407174659690596,
1356437333830173203,
1236850871989981262,
1515265568268595937,
1504584427358089504,
1359825341673862409,
1179407091796930757,
1195724198820700696,
1288325817684426971,
1167843392294621241,
1161403766399660324,
1353623755047818615,
1173564973296415366,
1216817561624670436,
1504865625693769862,
1232580584280563781,
1152935602921034517,
1457775215547126039,
1214865653359490275,
1181086665565832242,
1260742850095366382,
1207810571380211919,
1223379398957896169,
1310304120586786755,
1162906106657862240,
1635674475851572659,
1163459163554799672,
1658202858041077958,
1324459212833579500,
1309178259401765051,
1507105144772285672,
1306932847241175202,
1211199754686612012,
1311727749970853973,
1286061784276402279,
1163635352066421385,
1225823525574640125,
1152935193089794086,
1154930659488325891,
1292852433102319616,
1287750634136666183,
1163635352067011354,
1225823527989977378,
1152927492699168806,
1190959596462825731,
1376713765500760064,
1507301115970978039,
1163635352073044764,
1265319844723847665,
1522510726422544384,
1233711910491259615,
1181952184996197647,
1311673400587010244,
1152948258344816743,
1375094322982122121,
1522224302301679616,
1198240567293641429,
1186471452664010018,
1375849692894708010,
1153022052157337719,
1538299918447047449,
1518561625864507392,
1228357288880767507,
1154930655949763864,
1311954879657336936,
1152971210750234631,
1264193801623204405,
1521660803397128192]

def proof_48 : List Nat := [
1206125162626286299,
1172940381536498961,
1292814577080291508,
1153011068717989959,
1285587622639072026,
1384908221670596608,
1363482871313990599,
1226994091145655093,
1335880265395085787,
1152948808155316487,
1305288942819832374,
1521942072484126720,
1235399660873450205,
1177448722807772434,
1312517821356486988,
1152997874933354631,
1452216205250687543,
1523390130103218176,
1342926400528580951,
1222500455842149689,
1376694126247134445,
1153015864808628471,
1453060697681724188,
1452709140195373056,
1221956481809789572,
1453060691199771051,
1273111321090404630,
1152928046329426108,
1219155419093254571,
1548407456497577984,
1273111321056559711,
1152934366071554236,
1210148288574767531,
1539420873085857792,
1293377530018075891,
1152954306144890965,
1426853421516149235,
1381776742458273792,
1172912077480657277,
1176881168652854047,
1368340509246259996,
1529622161339305984,
1510119791774401437,
1219155397875323535,
1273392809357836488,
1152953205643100243,
1350323013169787308,
1511808011182194688,
1197681736801059773,
1176313339611370748,
1273392822106579002,
1525041415574265939,
1309152978145378859,
1205602061636710971,
1336161737987239977,
1153022327051825339,
1400707243515360503,
1398650204786229248,
1156359059213266958,
1400340703875326821,
1511239157749374992,
1280434349648662989,
1192359269817397315,
1512932817951568331,
1176895071354618560,
1347426428857434809,
1201664713414111314,
1152987496779707071,
1197178293388563707,
1421177824886768563,
1198023406083879103,
1255747557160060161,
1167301262146203774,
1253974394456449385,
1163391055217209469]

def proof_49 : List Nat := [
1614032450788384768,
1377538537168052847,
1378401680134108773,
1164240998239305984,
1283613717292581666,
1512928003581161596,
1152940217847182016,
1198012754195907840,
1381488675162951680,
1210626430874943863,
1163391054329443120,
1513772428964286670,
1152939041597493316,
1185893131070997281,
1380075594681815040,
1174607185896800431,
1202516213528761609,
1378945914649153855,
1152930108097863904,
1229246034367873827,
1380650914411462656,
1243004505759416447,
1198012751340499754,
1379508876349763663,
1152983855675756795,
1409437451504562981,
1528497569786912768,
1515478811599176607,
1185893109547733810,
1312799297841062129,
1152954581006426229,
1427979115365356088,
1528145105274503168,
1198813965258326495,
1202235082154308932,
1515742766250025379,
1152974234559189113,
1355358300657283641,
1531521982139699200,
1516039558553142799,
1215729525800965443,
1380353293058998690,
1152984268022501501,
1431919578157929256,
1385160492613943296,
1224153307631584207,
1229246028400629056,
1380634776357287180,
1152974371985346687,
1260782433570648873,
1524763351810482176,
1261863260580217263,
1207246182292873872,
1377909015930004257,
1518330678124565776,
1302972277680321309,
1519157903790044436,
1262504821107286555,
1520554990280127768,
1265882862042853773,
1521985454993126685,
1359895853330989789,
1221416615223891234,
1548407476883469685,
1381786444105257136,
1261345314519470461,
1382935433819190063,
1355921187209450189,
1523085364341568307,
1249557862307041619,
1523675941536371130,
1368340515653837569,
1335065454797591848,
1310866909009453605,
1383751402963236139]

def proof_50 : List Nat := [
1432482660385772511,
1385204825955570487,
1426853435391419343,
1237176609175629951,
1539420892933895509,
1336825753506287744,
1566453281266918839,
1238262921312342181,
1358142057990492697,
1175476200524570726,
1217686943551971718,
1299017334031868239,
1218507373960495318,
1300699103470784545,
1214021643208286249,
1164839594359419630,
1366612629540488569,
1364616616584836397,
1367175719617229225,
1262993889771855898,
1161108403276292117,
1190705468936769668,
1271448607714960069,
1182525445989965975,
1173519965258018970,
1268613015276941496,
1250623780813959467,
1277925742754115896,
1270599704191930718,
1269185247946663216,
1159997071297486994,
1253446494774661616,
1234862686566122453,
1283564111161798952,
1182246718152053038,
1236587270518313715,
1228093675986379740,
1227860372442886380,
1537705703883292724,
1168777699521171623,
1207530058559038898,
1152927830495289365,
1527879249986155826,
1287839629349179869,
1313738076510883968,
1538299940727600475,
1212098127630561407,
1425164448296047555,
1528754323855315767,
1411688901500961691,
1530161836261496122,
1409437445150462855,
1531612092182369599,
1522590740089415183,
1383820549625607492,
1432482660385772511,
1532916445025587612,
1408875182358294777,
1534383067810600265,
1406060696359805172,
1315897463054812493,
1586767855282979029,
1181417075840684342,
1536291614052790473,
1205840257213022282,
1227810082483164101,
1535795441429434635,
1286093187568342539,
1183634852098691190,
1521401182924128426,
1271771775851860440,
1587330937406489881,
1536661721272341842,
1212125004894471682,
1537135475469992553]

def proof_51 : List Nat := [
1429073006039302169,
1188668828198203689,
1537155417910781279,
1189044661828039227,
1564764294032803169,
1199465835670516366,
1354795218652825025,
1383499071002259641,
1546158769510748879,
1202557654700372779,
1168166240525075841,
1200021767172427877,
1208095708134053305,
1162774585776287765,
1563878830790698419,
1173484914969813054,
1214581570633295219,
1196317582411214983,
1204998090059513908,
1160336130698604674,
1178911141989897560,
1537979291459228015,
1152997531349913837,
1538618708237595993,
1467900887098901591,
1217154699799957547,
1539113162674384896,
1262993902432944149,
1217154699024545117,
1539105178917416978,
1153021926814793749,
1209273469436310877,
1538299940894666752,
1293190266996740395,
1566982488445158749,
1539768945057952397,
1567545508663719349,
1157807256051740787,
1208095709744825682,
1168497117959561251,
1540238016586698752,
1217111557100535861,
1168497117608199521,
1540231078891365008,
1152932247998390325,
1259413955271116129,
1260782433391222784,
1194886931638915886,
1258530427483902323,
1541356975073681559,
1541638470647775388,
288693127897466]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15 ++ proof_16 ++ proof_17 ++ proof_18 ++ proof_19 ++ proof_20 ++ proof_21 ++ proof_22 ++ proof_23 ++ proof_24 ++ proof_25 ++ proof_26 ++ proof_27 ++ proof_28 ++ proof_29 ++ proof_30 ++ proof_31 ++ proof_32 ++ proof_33 ++ proof_34 ++ proof_35 ++ proof_36 ++ proof_37 ++ proof_38 ++ proof_39 ++ proof_40 ++ proof_41 ++ proof_42 ++ proof_43 ++ proof_44 ++ proof_45 ++ proof_46 ++ proof_47 ++ proof_48 ++ proof_49 ++ proof_50 ++ proof_51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 12 keys) 12 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_139071.Certificate

namespace PEqualNP.Outside.L_meta_139071.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_139071.Certificate
def row (j : Fin 9) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[133,72,28,67,7,40,35,22,148] : Array Nat).getD j.val 0).testBit v.val)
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
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1)) else (if n < 4 then (rankedBare C 0 false 2) else (rankedBare C 0 false 3))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (if n < 8 then (rankedBare C 0 false 6) else (rankedBare C 0 false 7))) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (rankedBare C 0 true 3) else (rankedBare C 0 true 5)) else (if n < 16 then (rankedBare C 0 true 6) else (rankedBare C 1 false 0))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6)))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (rankedBare C 1 false 7) else (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1))) else (if n < 28 then (rankedBare C 1 true 2) else (rankedBare C 1 true 3))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (rankedBare C 1 true 6)) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (rankedBare C 2 false 5)) else (if n < 40 then (rankedBare C 2 false 6) else (if n < 41 then (rankedBare C 2 false 7) else (rankedBare C 2 true 0)))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (if n < 44 then (rankedBare C 2 true 2) else (rankedBare C 2 true 3))) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6)))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1)) else (if n < 52 then (rankedBare C 3 false 2) else (rankedBare C 3 false 3))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (rankedBare C 3 false 6)) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (rankedBare C 3 true 3) else (rankedBare C 3 true 5)) else (if n < 64 then (rankedBare C 3 true 6) else (if n < 65 then (rankedBare C 3 true 7) else (rankedSelect C (row 0) 0 false)))) else (if n < 69 then (if n < 67 then (rankedSelect C (row 0) 0 true) else (if n < 68 then (rankedSelect C (row 0) 1 false) else (rankedSelect C (row 0) 1 true))) else (if n < 70 then (rankedSelect C (row 0) 2 false) else (if n < 71 then (rankedSelect C (row 0) 2 true) else (rankedSelect C (row 0) 3 false))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedSelect C (row 0) 3 true) else (if n < 74 then (rankedSelect C (row 1) 0 false) else (rankedSelect C (row 1) 0 true))) else (if n < 76 then (rankedSelect C (row 1) 1 false) else (if n < 77 then (rankedSelect C (row 1) 1 true) else (rankedSelect C (row 1) 2 false)))) else (if n < 81 then (if n < 79 then (rankedSelect C (row 1) 2 true) else (if n < 80 then (rankedSelect C (row 1) 3 false) else (rankedSelect C (row 1) 3 true))) else (if n < 82 then (rankedSelect C (row 2) 0 false) else (if n < 83 then (rankedSelect C (row 2) 0 true) else (rankedSelect C (row 2) 1 false))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedSelect C (row 2) 1 true) else (if n < 86 then (rankedSelect C (row 2) 2 false) else (rankedSelect C (row 2) 2 true))) else (if n < 88 then (rankedSelect C (row 2) 3 false) else (if n < 89 then (rankedSelect C (row 2) 3 true) else (rankedSelect C (row 3) 0 false)))) else (if n < 93 then (if n < 91 then (rankedSelect C (row 3) 0 true) else (if n < 92 then (rankedSelect C (row 3) 1 false) else (rankedSelect C (row 3) 1 true))) else (if n < 94 then (rankedSelect C (row 3) 2 false) else (if n < 95 then (rankedSelect C (row 3) 2 true) else (rankedSelect C (row 3) 3 false))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedSelect C (row 3) 3 true) else (if n < 98 then (rankedSelect C (row 4) 0 false) else (rankedSelect C (row 4) 0 true))) else (if n < 100 then (rankedSelect C (row 4) 1 false) else (if n < 101 then (rankedSelect C (row 4) 1 true) else (rankedSelect C (row 4) 2 false)))) else (if n < 105 then (if n < 103 then (rankedSelect C (row 4) 2 true) else (if n < 104 then (rankedSelect C (row 4) 3 false) else (rankedSelect C (row 4) 3 true))) else (if n < 106 then (rankedSelect C (row 5) 0 false) else (if n < 107 then (rankedSelect C (row 5) 0 true) else (rankedSelect C (row 5) 1 false))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedSelect C (row 5) 1 true) else (if n < 110 then (rankedSelect C (row 5) 2 false) else (rankedSelect C (row 5) 2 true))) else (if n < 112 then (rankedSelect C (row 5) 3 false) else (if n < 113 then (rankedSelect C (row 5) 3 true) else (rankedSelect C (row 6) 0 false)))) else (if n < 117 then (if n < 115 then (rankedSelect C (row 6) 0 true) else (if n < 116 then (rankedSelect C (row 6) 1 false) else (rankedSelect C (row 6) 1 true))) else (if n < 118 then (rankedSelect C (row 6) 2 false) else (if n < 119 then (rankedSelect C (row 6) 2 true) else (rankedSelect C (row 6) 3 false))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (if n < 125 then (rankedSelect C (row 7) 1 true) else (rankedSelect C (row 7) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1))))) else (if n < 141 then (if n < 139 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)) else (if n < 140 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)))) else (if n < 142 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1)) else (if n < 143 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 3)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 3)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 3))))) else (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 3)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 3))))) else (if n < 162 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5)) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)))) else (if n < 178 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 0)) else (if n < 179 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 0)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 0)) else (if n < 182 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 0)))) else (if n < 184 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 0)) else (if n < 185 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 1))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 1)) else (if n < 188 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 1)))) else (if n < 190 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 1)) else (if n < 191 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 1)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 2)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 2)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 2))))) else (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 2)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 2))))) else (if n < 210 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5)) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)) else (if n < 226 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 0)) else (if n < 227 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 0))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 0)) else (if n < 230 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 0)))) else (if n < 232 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 0)) else (if n < 233 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 1))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 1)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 1)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 1)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 1)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 6)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 6)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 6)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 6)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)) else (if n < 266 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 2)))) else (if n < 268 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 2)) else (if n < 269 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 2))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 2)) else (if n < 272 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 2)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 3)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 3)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 3)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 3)))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 294 then (if n < 291 then (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 5))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 5)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 5))))) else (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 5)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 5)))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 5)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 5)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 5)))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 5)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 5)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 5)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 5)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 5)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)) else (if n < 346 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 0)) else (if n < 347 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 0)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 0))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 0)) else (if n < 350 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 0)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 0)))) else (if n < 352 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 0)) else (if n < 353 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 0)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 1))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 1)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 1)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 1)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 1)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 2)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 2)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 2))))) else (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 2)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 2))))) else (if n < 378 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6)) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)) else (if n < 394 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else (if n < 395 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else (if n < 398 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)))) else (if n < 400 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else (if n < 401 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 3))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 3)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 3)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 3)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 3)) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6))))) else (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6)))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 434 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 0))) else (if n < 436 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 0)) else (if n < 437 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 0))))) else (if n < 439 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 0)) else (if n < 440 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 0))))) else (if n < 450 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5)) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6))))) else (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6))))) else (if n < 474 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0)) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)) else (if n < 476 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)))) else (if n < 478 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0)) else (if n < 479 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)) else (if n < 482 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)))) else (if n < 484 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)) else (if n < 485 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)) else (if n < 488 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)) else (if n < 506 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 6)))) else (if n < 508 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 6)) else (if n < 509 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 6))))) else (if n < 511 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 6)) else (if n < 512 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 6))))) else (if n < 522 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 524 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 526 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 527 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 530 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 532 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 533 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 536 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 538 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 539 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 543 then (if n < 541 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 542 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 544 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 554 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false))) else (if n < 556 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 557 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 559 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 560 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false))))) else (if n < 570 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 573 then (if n < 571 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 572 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 574 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 575 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 578 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)))) else (if n < 580 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)) else (if n < 581 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true))))) else (if n < 585 then (if n < 583 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)) else (if n < 584 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)))) else (if n < 586 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else (if n < 587 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)))))) else (if n < 591 then (if n < 589 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else (if n < 590 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)))) else (if n < 592 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 610 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 6) 0 true)) else (if n < 611 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 6) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 6) 1 true)))) else (if n < 615 then (if n < 613 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 6) 1 false)) else (if n < 614 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 6) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 6) 2 false)))) else (if n < 616 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 6) 3 false)))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 642 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 645 then (if n < 643 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else (if n < 644 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)))) else (if n < 646 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else (if n < 647 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true))))))
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 654 then (if n < 651 then (if n < 649 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else (if n < 650 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)))) else (if n < 652 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else (if n < 653 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true))))) else (if n < 655 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else (if n < 656 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 684 then (if n < 678 then (if n < 675 then (if n < 674 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 8) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 8) 0 false))) else (if n < 676 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 8) 1 true)) else (if n < 677 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 8) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 8) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 8) 2 false)) else (if n < 680 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 8) 3 false)))) else (if n < 682 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 683 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 687 then (if n < 685 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 686 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 688 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 698 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false))) else (if n < 700 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 701 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 704 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 706 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 707 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 711 then (if n < 709 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 710 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 712 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 732 then (if n < 730 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 6) 0 true)) else (if n < 731 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 6) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 6) 1 true)))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 6) 1 false)) else (if n < 734 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 6) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 6) 2 false)))) else (if n < 736 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 6) 3 true)) else (if n < 737 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 6) 3 false)) else ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)) else (if n < 740 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)))) else (if n < 742 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true)) else (if n < 743 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then (if n < 750 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)) else (if n < 754 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 6) 0 true)) else (if n < 755 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 6) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 6) 1 true))))) else (if n < 759 then (if n < 757 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 6) 1 false)) else (if n < 758 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 6) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 6) 2 false)))) else (if n < 760 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 6) 3 false)))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 774 then (if n < 771 then (if n < 770 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false))) else (if n < 772 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else (if n < 773 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true))))) else (if n < 775 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else (if n < 776 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 802 then (lessPrefix C 0 1 1) else (if n < 803 then (lessPrefix C 0 1 2) else (lessPrefix C 0 1 3))) else (if n < 805 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 819 then (if n < 818 then (lessPrefix C 1 2 1) else (lessPrefix C 1 2 2)) else (if n < 820 then (lessPrefix C 1 2 3) else (if n < 821 then (lessPrefix C 1 2 4) else (lessPrefix C 1 2 5)))) else (if n < 834 then (lessPrefix C 2 3 1) else (lessPrefix C 2 3 2)))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 852 then (if n < 851 then (rankedTap C 1) else (rankedTap C 2)) else (if n < 858 then (if n < 855 then (if n < 853 then (rankedTap C 3) else (if n < 854 then (rankedWire C 0 false 1) else (rankedWire C 0 true 1))) else (if n < 856 then (rankedWire C 0 false 2) else (if n < 857 then (rankedWire C 0 true 2) else (rankedWire C 0 false 3)))) else (if n < 861 then (rankedWire C 0 true 3) else (if n < 862 then (rankedWire C 1 false 2) else (if n < 863 then (rankedWire C 1 true 2) else (rankedWire C 1 false 3))))))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 870 then (if n < 867 then (rankedWire C 1 true 3) else (if n < 868 then (rankedWire C 2 false 1) else (if n < 869 then (rankedWire C 2 true 1) else (rankedWire C 2 false 3)))) else (if n < 873 then (rankedWire C 2 true 3) else (if n < 875 then (rankedWire C 3 true 1) else (rankedWire C 3 false 2)))) else (if n < 882 then (rankedWire C 3 true 2) else (if n < 885 then ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 1)) else ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 1)))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then (if n < 890 then ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 2))) else (if n < 892 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 2)) else (if n < 893 then ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 2))))) else (if n < 897 then (if n < 895 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 2)) else (if n < 896 then ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 3)))) else (if n < 898 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 3)) else (if n < 899 then ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 3)))))) else (if n < 906 then ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 3)) else (if n < 909 then (if n < 908 then ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 1)) else ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 1))) else (if n < 910 then ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 1)) else (if n < 911 then ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 1)) else ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 1)))))))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 924 then (if n < 918 then (if n < 915 then (if n < 913 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 1)) else (if n < 914 then ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 2)))) else (if n < 916 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 2)) else (if n < 917 then ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 2))))) else (if n < 921 then (if n < 919 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 2)) else (if n < 920 then ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 3)))) else (if n < 922 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 3)) else (if n < 923 then ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 3)))))) else (if n < 930 then ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 3)) else ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 1))))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 948 then (if n < 942 then (if n < 939 then (if n < 938 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 2))) else (if n < 940 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 2)) else (if n < 941 then ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 2) 3 false) && (rankedWire C 3 false 2))))) else (if n < 945 then (if n < 943 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 true 2)) else (if n < 944 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 3)))) else (if n < 946 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 3)) else (if n < 947 then ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 false 3)))))) else (if n < 954 then ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 true 3)) else (if n < 957 then (if n < 956 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 1)) else ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 1))) else (if n < 958 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 1)) else (if n < 959 then ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 1)) else ((rankedSelect C (row 3) 3 false) && (rankedWire C 3 false 1)))))))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 972 then (if n < 966 then (if n < 963 then (if n < 961 then ((rankedSelect C (row 3) 3 true) && (rankedWire C 3 true 1)) else (if n < 962 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 2)))) else ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 2))) else (if n < 969 then (if n < 968 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 3))) else (if n < 970 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 3)) else (if n < 971 then ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 3)))))) else (if n < 978 then ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 3)) else ((rankedSelect C (row 4) 2 true) && (rankedWire C 2 true 1))))
noncomputable def part41 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 996 then (if n < 990 then (if n < 987 then ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 false 2)) else (if n < 988 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 true 2)))) else (if n < 993 then (if n < 992 then ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 4) 0 true) && (rankedWire C 0 true 3))) else (if n < 994 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 false 3)) else (if n < 995 then ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 4) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 4) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part42 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part43 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1044 then (if n < 1038 then (if n < 1035 then (if n < 1034 then ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 true 2))) else ((rankedSelect C (row 6) 1 false) && (rankedWire C 1 false 2))) else (if n < 1041 then (if n < 1040 then ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 true 3))) else (if n < 1042 then ((rankedSelect C (row 6) 1 false) && (rankedWire C 1 false 3)) else (if n < 1043 then ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 6) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part44 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1062 then (if n < 1060 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 2))) else ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 true 2)))
noncomputable def part45 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1086 then ((rankedSelect C (row 8) 3 true) && (rankedWire C 3 true 1)) else (if n < 1089 then (if n < 1088 then ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 true 3))) else (if n < 1091 then (if n < 1090 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 true 3))) else (if n < 1092 then ((rankedSelect C (row 8) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 8) 2 true) && (rankedWire C 2 true 3))))))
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
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 0 1 (by decide)),
    toClause (away C h 0 0 false 2 (by decide)),
    toClause (away C h 0 1 false 2 (by decide)),
    toClause (away C h 0 2 false 2 (by decide)),
    toClause (away C h 0 3 false 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 3 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 6 (by decide)),
    toClause (away C h 0 0 false 7 (by decide)),
    toClause (away C h 0 2 false 7 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (excludeSide C (row 1) 2),
    toClause (excludeSide C (row 1) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 1 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 2 (by decide)),
    toClause (away C h 1 0 false 3 (by decide)),
    toClause (away C h 1 0 true 3 (by decide)),
    toClause (away C h 1 1 false 3 (by decide)),
    toClause (away C h 1 1 true 3 (by decide)),
    toClause (away C h 1 2 false 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 5 (by decide)),
    toClause (away C h 1 0 false 6 (by decide)),
    toClause (away C h 1 0 true 6 (by decide)),
    toClause (away C h 1 1 false 6 (by decide)),
    toClause (away C h 1 1 true 6 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 1 2 false 6 (by decide)),
    toClause (away C h 1 3 false 6 (by decide)),
    toClause (away C h 1 3 true 6 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 2),
    toClause (excludeSide C (row 2) 3),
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
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 2 0 (by decide)),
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
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 2 1 (by decide)),
    toClause (away C h 2 1 false 2 (by decide)),
    toClause (away C h 2 1 true 2 (by decide)),
    toClause (away C h 2 2 false 2 (by decide)),
    toClause (away C h 2 2 true 2 (by decide)),
    toClause (away C h 2 0 false 3 (by decide)),
    toClause (away C h 2 0 true 3 (by decide)),
    toClause (away C h 2 1 false 3 (by decide)),
    toClause (away C h 2 2 false 3 (by decide)),
    toClause (away C h 2 3 true 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 6 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 7 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (excludeSide C (row 3) 2)⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 2 false 0 (by decide)),
    toClause (away C h 3 2 true 0 (by decide)),
    toClause (away C h 3 3 false 0 (by decide)),
    toClause (away C h 3 3 true 0 (by decide)),
    toClause (away C h 3 0 false 1 (by decide)),
    toClause (away C h 3 0 true 1 (by decide)),
    toClause (away C h 3 1 false 1 (by decide)),
    toClause (away C h 3 1 true 1 (by decide)),
    toClause (away C h 3 2 false 1 (by decide)),
    toClause (away C h 3 2 true 1 (by decide)),
    toClause (away C h 3 3 false 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 3 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 5 (by decide)),
    toClause (away C h 3 0 false 6 (by decide)),
    toClause (away C h 3 0 true 6 (by decide)),
    toClause (away C h 3 1 false 6 (by decide)),
    toClause (away C h 3 1 true 6 (by decide)),
    toClause (away C h 3 2 true 6 (by decide)),
    toClause (away C h 3 3 false 6 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (away C h 4 2 false 0 (by decide)),
    toClause (away C h 4 2 true 0 (by decide)),
    toClause (away C h 4 3 false 0 (by decide)),
    toClause (away C h 4 3 true 0 (by decide))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 0 false 1 (by decide)),
    toClause (away C h 4 0 true 1 (by decide)),
    toClause (away C h 4 1 false 1 (by decide)),
    toClause (away C h 4 1 true 1 (by decide)),
    toClause (away C h 4 2 false 1 (by decide)),
    toClause (away C h 4 2 true 1 (by decide)),
    toClause (away C h 4 3 false 1 (by decide)),
    toClause (away C h 4 0 false 2 (by decide)),
    toClause (away C h 4 0 true 2 (by decide)),
    toClause (away C h 4 1 false 2 (by decide)),
    toClause (away C h 4 1 true 2 (by decide)),
    toClause (away C h 4 2 false 2 (by decide)),
    toClause (away C h 4 2 true 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 4 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 4 6 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (excludeSide C (row 5) 2),
    toClause (excludeSide C (row 5) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 1 (by decide)),
    toClause (andRight _ _),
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
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 5 2 (by decide)),
    toClause (away C h 5 0 false 3 (by decide)),
    toClause (away C h 5 0 true 3 (by decide)),
    toClause (away C h 5 1 false 3 (by decide)),
    toClause (away C h 5 2 false 3 (by decide)),
    toClause (away C h 5 0 false 5 (by decide)),
    toClause (away C h 5 0 true 5 (by decide)),
    toClause (away C h 5 1 false 5 (by decide)),
    toClause (away C h 5 1 true 5 (by decide)),
    toClause (away C h 5 2 false 5 (by decide)),
    toClause (away C h 5 3 false 5 (by decide)),
    toClause (away C h 5 3 true 5 (by decide)),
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 6 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2)⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 false 0 (by decide)),
    toClause (away C h 6 2 true 0 (by decide)),
    toClause (away C h 6 3 false 0 (by decide)),
    toClause (away C h 6 3 true 0 (by decide)),
    toClause (away C h 6 0 false 1 (by decide)),
    toClause (away C h 6 0 true 1 (by decide)),
    toClause (away C h 6 1 false 1 (by decide)),
    toClause (away C h 6 1 true 1 (by decide)),
    toClause (away C h 6 2 false 1 (by decide)),
    toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 false 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (covering C h 6 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 3 (by decide)),
    toClause (away C h 6 0 false 5 (by decide)),
    toClause (away C h 6 0 true 5 (by decide)),
    toClause (away C h 6 1 false 5 (by decide)),
    toClause (away C h 6 1 true 5 (by decide)),
    toClause (away C h 6 2 true 5 (by decide)),
    toClause (away C h 6 3 false 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 6 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 0 (by decide)),
    toClause (away C h 7 2 false 1 (by decide)),
    toClause (away C h 7 2 true 1 (by decide)),
    toClause (away C h 7 3 false 1 (by decide)),
    toClause (away C h 7 3 true 1 (by decide)),
    toClause (away C h 7 1 false 2 (by decide)),
    toClause (away C h 7 1 true 2 (by decide)),
    toClause (away C h 7 2 true 2 (by decide)),
    toClause (away C h 7 3 false 2 (by decide)),
    toClause (away C h 7 3 true 2 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 5 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 7 6 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 2),
    toClause (excludeSide C (row 8) 3),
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
    toClause (covering C h 8 0 (by decide)),
    toClause (andRight _ _)⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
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
    toClause (covering C h 8 1 (by decide)),
    toClause (away C h 8 1 false 2 (by decide)),
    toClause (away C h 8 1 true 2 (by decide)),
    toClause (away C h 8 2 false 2 (by decide))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 6 (by decide)),
    toClause (away C h 8 1 false 7 (by decide)),
    toClause (away C h 8 2 false 7 (by decide))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 8 3 true 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 3 (by decide)),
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
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 4 (by decide)),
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
    toClause (separating C h 0 6 (by decide))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 2 (by decide)),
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
    toClause (separating C h 1 3 (by decide))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 4 (by decide)),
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
    toClause (separating C h 2 5 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 2 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _)⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 3 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _)⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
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
    toClause (separating C h 4 6 (by decide))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 4 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (separating C h 5 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 5 8 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 1 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) false (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 1) true (by have eq := mapRemaining (order C) {0,1}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) false (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 2) false (by have eq := mapRemaining (order C) {0,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 0) true (order C 3) false (by have eq := mapRemaining (order C) {0,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) false (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid2 C h he 2 (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid2 C h he 2 (order C 2) true (order C 3) true (by have eq := mapRemaining (order C) {2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 3 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide)))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext4 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext3 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext3 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 4) (bitPrefix C (order C 2) 4) (digit C (order C 1) 4) (digit C (order C 2) 4) (orderedPrefix C 1 2 (by decide) 4 (by decide)) (orderedPrefix C 1 2 (by decide) 5 (by decide)))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 1) 5) (bitPrefix C (order C 2) 5) (digit C (order C 1) 5) (digit C (order C 2) 5) (orderedPrefix C 1 2 (by decide) 5 (by decide)) (orderedPrefix C 1 2 (by decide) 6 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (tapClause C (row 0) 1),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 0 1 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 2 1 false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (sourceClause2 C (row 0) false),
    toClause (tapClause C (row 0) 3),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 1 3 false),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 0) 2 3 false),
    toClause (andLeft _ _),
    toClause (sourceClause3 C (row 0) false),
    toClause (andRight _ _)⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause1 C (row 1) true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause2 C (row 1) true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause3 C (row 1) true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 1 true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause2 C (row 2) false),
    toClause (sourceClause2 C (row 2) true),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (sourceClause3 C (row 2) false),
    toClause (sourceClause3 C (row 2) true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (sourceClause1 C (row 3) true),
    toClause (tapClause C (row 3) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 false)⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 false),
    toClause (tapClause C (row 3) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 false),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 true),
    toClause (andIntro _ _)⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 3) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 2 1 true),
    toClause (tapClause C (row 4) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 3 true)⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 2 3 true),
    toClause (tapClause C (row 6) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 1 2 false),
    toClause (tapClause C (row 6) 3)⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 2 3 true),
    toClause (tapClause C (row 7) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 2 false),
    toClause (andIntro _ _)⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 7) 3 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 3 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 3 1 true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (sourceClause3 C (row 8) false),
    toClause (sourceClause3 C (row 8) true)⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc⟩
end PEqualNP.Outside.L_meta_139071.Graph

namespace PEqualNP.Outside.L_meta_139071.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_139071.Graph

theorem PEqualNP.Outside.L_meta_139071 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_139071.Graph.ruleOut C small sep
