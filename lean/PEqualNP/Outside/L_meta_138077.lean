import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138077.Graph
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

end PEqualNP.Outside.L_meta_138077.Graph
namespace PEqualNP.Outside.L_meta_138077.Graph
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
end PEqualNP.Outside.L_meta_138077.Graph

namespace PEqualNP.Outside.L_meta_138077.Graph.Counting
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


end PEqualNP.Outside.L_meta_138077.Graph.Counting
namespace PEqualNP.Outside.L_meta_138077.Graph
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
end PEqualNP.Outside.L_meta_138077.Graph
namespace PEqualNP.Outside.L_meta_138077.Graph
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
end PEqualNP.Outside.L_meta_138077.Graph
namespace PEqualNP.Outside.L_meta_138077.Graph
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
end PEqualNP.Outside.L_meta_138077.Graph
namespace PEqualNP.Outside.L_meta_138077.Certificate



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

end PEqualNP.Outside.L_meta_138077.Certificate

namespace PEqualNP.Outside.L_meta_138077.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [275,2], [277,132], [279,34], [281,136], [283,66], [285,140], [287,142], [287,98], [289,144], [274,276,278,280,282,284,286,288], [291,4], [293,132]]
def block1 : List (List Nat) := [[295,36], [297,136], [299,138], [299,68], [301,140], [303,142], [303,100], [305,144], [290,292,294,296,298,300,302,304], [131,7], [135,39], [139,71], [143,103], [307,130], [307,8], [309,132]]
def block2 : List (List Nat) := [[311,134], [311,40], [313,136], [315,72], [317,140], [319,142], [319,104], [321,144], [306,308,310,312,314,316,318,320], [131,11], [135,43], [139,75], [143,107], [323,12], [325,132], [327,44]]
def block3 : List (List Nat) := [[329,136], [331,76], [333,140], [335,108], [337,144], [322,324,326,328,330,332,334,336], [339,130], [339,14], [341,132], [343,134], [343,46], [345,136], [347,78], [349,140], [351,110], [353,144]]
def block4 : List (List Nat) := [[338,340,342,344,346,348,350,352], [355,130], [355,16], [357,132], [359,134], [359,48], [361,136], [363,80], [365,140], [367,112], [369,144], [354,356,358,360,362,364,366,368], [147,149], [151,153], [155,157], [159,161]]
def block5 : List (List Nat) := [[371,2], [373,18], [375,34], [377,50], [379,66], [381,82], [383,158], [385,114], [370,372,374,376,378,380,382,384], [387,4], [389,20], [391,36], [393,52], [395,154], [397,84], [399,100]]
def block6 : List (List Nat) := [[401,160], [401,116], [386,388,390,392,394,396,398,400], [149,23], [153,55], [403,146], [403,8], [405,24], [407,150], [407,40], [409,152], [409,56], [411,72], [413,156], [415,104], [417,160]]
def block7 : List (List Nat) := [[402,404,406,408,410,412,414,416], [419,10], [421,148], [421,26], [423,42], [425,152], [425,58], [427,74], [429,156], [429,90], [431,106], [433,160], [433,122], [418,420,422,424,426,428,430,432], [435,146], [437,28]]
def block8 : List (List Nat) := [[439,44], [441,152], [443,76], [445,156], [447,108], [449,160], [434,436,438,440,442,444,446,448], [147,15], [149,31], [151,47], [153,63], [155,79], [159,111], [451,146], [453,32], [455,150]]
def block9 : List (List Nat) := [[455,48], [457,152], [457,64], [459,80], [461,156], [463,112], [465,160], [450,452,454,456,458,460,462,464], [163,165], [167,169], [171,173], [165,19], [169,51], [171,67], [173,83], [175,99]]
def block10 : List (List Nat) := [[177,115], [163,5], [165,21], [167,37], [169,53], [171,69], [173,85], [177,117], [467,162], [467,6], [469,164], [469,22], [471,38], [473,168], [473,54], [475,170]]
def block11 : List (List Nat) := [[477,172], [479,174], [479,102], [481,176], [466,468,470,472,474,476,478,480], [483,162], [483,8], [485,164], [485,24], [484,165,25], [487,166], [487,40], [489,168], [489,56], [491,170], [491,72]]
def block12 : List (List Nat) := [[493,172], [493,88], [495,174], [497,176], [497,120], [482,484,486,488,490,492,494,496], [499,162], [501,26], [503,42], [505,168], [507,170], [509,172], [511,106], [513,122], [498,500,502,504,506,508,510,512], [515,12]]
def block13 : List (List Nat) := [[517,164], [519,166], [521,168], [521,60], [523,170], [525,92], [527,174], [529,176], [514,516,518,520,522,524,526,528], [163,15], [165,31], [167,47], [169,63], [173,95], [177,127], [531,162]]
def block14 : List (List Nat) := [[531,16], [533,164], [533,32], [535,166], [535,48], [537,168], [537,64], [539,170], [539,80], [541,172], [543,174], [545,176], [530,532,534,536,538,540,542,544], [179,181], [183,185], [185,51]]
def block15 : List (List Nat) := [[187,67], [189,83], [191,99], [193,115], [179,5], [181,21], [183,37], [185,53], [187,69], [189,85], [193,117], [547,178], [547,6], [549,180], [549,22], [551,182]]
def block16 : List (List Nat) := [[551,38], [553,184], [553,54], [555,186], [555,70], [557,188], [559,102], [561,192], [546,548,550,552,554,556,558,560], [179,9], [181,25], [183,41], [185,57], [189,89], [193,121], [563,10]]
def block17 : List (List Nat) := [[565,180], [567,182], [569,58], [571,186], [573,188], [575,106], [577,122], [562,564,566,568,570,572,574,576], [595,178], [595,14], [597,180], [597,30], [599,182], [599,46], [601,184], [601,62]]
def block18 : List (List Nat) := [[603,186], [605,188], [607,190], [609,192], [609,126], [594,596,598,600,602,604,606,608], [611,178], [611,16], [613,180], [613,32], [615,182], [615,48], [617,184], [617,64], [619,186], [621,188]]
def block19 : List (List Nat) := [[621,96], [623,190], [625,192], [610,612,614,616,618,620,622,624], [195,197], [199,201], [203,205], [201,51], [203,67], [205,83], [207,99], [209,115], [627,4], [629,20], [631,198], [631,36]]
def block20 : List (List Nat) := [[633,200], [633,52], [635,202], [635,68], [637,204], [637,84], [639,206], [641,208], [641,116], [640,209,117], [626,628,630,632,634,636,638,640], [643,6], [645,196], [647,38], [649,200], [651,70]]
def block21 : List (List Nat) := [[653,204], [655,102], [657,118], [642,644,646,648,650,652,654,656], [195,9], [197,25], [199,41], [201,57], [203,73], [205,89], [209,121], [195,11], [197,27], [199,43], [201,59], [203,75]]
def block22 : List (List Nat) := [[205,91], [209,123], [675,14], [677,196], [679,198], [681,62], [683,78], [685,204], [687,206], [689,126], [674,676,678,680,682,684,686,688], [691,194], [693,32], [695,48], [697,200], [699,80]]
def block23 : List (List Nat) := [[701,204], [703,206], [705,128], [690,692,694,696,698,700,702,704], [211,213], [215,217], [219,221], [223,225], [707,2], [709,18], [711,34], [713,50], [715,66], [717,82], [719,222], [721,114]]
def block24 : List (List Nat) := [[706,708,710,712,714,716,718,720], [723,4], [725,20], [727,36], [729,52], [731,218], [733,84], [735,100], [737,224], [737,116], [722,724,726,728,730,732,734,736], [213,23], [217,55], [739,210], [739,8], [741,24]]
def block25 : List (List Nat) := [[743,214], [743,40], [745,56], [747,72], [749,220], [751,104], [753,224], [738,740,742,744,746,748,750,752], [755,10], [757,212], [757,26], [759,42], [761,216], [761,58], [763,74], [765,220]]
def block26 : List (List Nat) := [[767,106], [769,224], [754,756,758,760,762,764,766,768], [771,210], [771,12], [773,212], [773,28], [775,214], [775,44], [777,216], [777,60], [779,76], [781,220], [783,108], [785,224], [770,772,774,776,778,780,782,784]]
def block27 : List (List Nat) := [[787,210], [789,30], [791,214], [793,62], [795,78], [797,220], [799,110], [801,224], [801,126], [786,788,790,792,794,796,798,800], [211,17], [213,33], [215,49], [219,81], [223,113], [227,229]]
def block28 : List (List Nat) := [[231,233], [235,237], [239,241], [803,2], [805,18], [807,34], [809,50], [811,234], [811,66], [813,236], [813,82], [815,238], [817,240], [817,114], [802,804,806,808,810,812,814,816], [235,69]]
def block29 : List (List Nat) := [[237,85], [239,101], [241,117], [819,6], [821,22], [823,38], [825,54], [827,234], [829,236], [831,102], [833,240], [818,820,822,824,826,828,830,832], [227,9], [229,25], [231,41], [233,57]]
def block30 : List (List Nat) := [[235,73], [237,89], [239,105], [241,121], [835,10], [837,228], [839,42], [841,232], [843,74], [845,236], [847,238], [849,122], [834,836,838,840,842,844,846,848], [227,13], [229,29], [233,61]]
def block31 : List (List Nat) := [[237,93], [239,109], [851,226], [851,14], [853,228], [853,30], [855,230], [855,46], [857,232], [857,62], [859,234], [861,94], [863,110], [865,240], [850,852,854,856,858,860,862,864], [867,226]]
def block32 : List (List Nat) := [[869,32], [871,230], [873,64], [875,234], [877,96], [879,112], [881,240], [866,868,870,872,874,876,878,880], [243,245], [247,249], [251,253], [245,19], [249,51], [251,67], [253,83], [255,99]]
def block33 : List (List Nat) := [[257,115], [243,5], [245,21], [247,37], [249,53], [251,69], [253,85], [257,117], [883,242], [883,6], [885,244], [885,22], [887,38], [889,248], [889,54], [891,250]]
def block34 : List (List Nat) := [[893,252], [895,254], [895,102], [897,256], [882,884,886,888,890,892,894,896], [899,242], [899,8], [901,244], [901,24], [903,246], [903,40], [905,248], [905,56], [907,250], [907,72], [909,252]]
def block35 : List (List Nat) := [[909,88], [911,254], [913,256], [913,120], [898,900,902,904,906,908,910,912], [915,10], [917,244], [919,42], [921,58], [923,250], [925,252], [925,90], [927,106], [929,256], [914,916,918,920,922,924,926,928], [947,242]]
def block36 : List (List Nat) := [[947,14], [949,244], [949,30], [951,246], [951,46], [953,248], [953,62], [955,250], [957,252], [959,254], [961,256], [961,126], [946,948,950,952,954,956,958,960], [243,17], [245,33], [247,49]]
def block37 : List (List Nat) := [[249,65], [251,81], [253,97], [257,129], [259,261], [263,265], [267,269], [271,273], [963,2], [965,18], [967,34], [969,50], [971,66], [973,82], [975,270], [977,114]]
def block38 : List (List Nat) := [[962,964,966,968,970,972,974,976], [979,4], [981,20], [983,36], [985,52], [987,266], [987,68], [989,84], [991,100], [993,272], [993,116], [978,980,982,984,986,988,990,992], [995,258], [995,8], [997,260], [997,24]]
def block39 : List (List Nat) := [[999,262], [1001,56], [1003,72], [1005,268], [1007,104], [1009,272], [1009,120], [994,996,998,1000,1002,1004,1006,1008], [1011,10], [1013,260], [1015,42], [1017,264], [1019,74], [1021,268], [1023,106], [1025,272]]
def block40 : List (List Nat) := [[1025,122], [1010,1012,1014,1016,1018,1020,1022,1024], [259,13], [261,29], [263,45], [267,77], [1027,258], [1029,30], [1031,262], [1033,62], [1035,78], [1037,268], [1039,110], [1041,272], [1041,126], [1026,1028,1030,1032,1034,1036,1038,1040]]
def block41 : List (List Nat) := [[1043,258], [1045,32], [1047,262], [1049,64], [1051,80], [1053,268], [1053,96], [1055,112], [1057,272], [1042,1044,1046,1048,1050,1052,1054,1056], [1059,148], [1061,132], [1063,152], [1065,136], [1067,156], [1069,140]]
def block42 : List (List Nat) := [[1071,160], [1073,144], [1058,1060,1062,1064,1066,1068,1070,1072], [1075,130], [1075,164], [1077,132], [1079,134], [1079,168], [1081,136], [1083,172], [1085,140], [1087,176], [1089,144], [1074,1076,1078,1080,1082,1084,1086,1088], [1091,130], [1091,180]]
def block43 : List (List Nat) := [[1093,132], [1095,134], [1095,184], [1097,136], [1099,188], [1101,140], [1103,192], [1105,144], [1090,1092,1094,1096,1098,1100,1102,1104], [1107,196], [1109,132], [1111,200], [1113,136], [1115,204], [1117,140], [1119,208]]
def block44 : List (List Nat) := [[1121,144], [1106,1108,1110,1112,1114,1116,1118,1120], [1155,130], [1155,244], [1157,132], [1159,134], [1159,248], [1161,136], [1163,252], [1165,140], [1167,256], [1169,144], [1154,1156,1158,1160,1162,1164,1166,1168], [1187,146], [1187,164], [1189,148]]
def block45 : List (List Nat) := [[1189,162], [1191,150], [1193,166], [1195,172], [1197,170], [1199,176], [1201,174], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,146], [1203,180], [1205,148], [1205,178], [1207,150], [1207,184], [1209,152], [1209,182]]
def block46 : List (List Nat) := [[1211,188], [1213,186], [1215,192], [1217,190], [1202,1204,1206,1208,1210,1212,1214,1216], [1299,162], [1299,180], [1301,164], [1301,178], [1300,165,179], [1303,166], [1303,184], [1305,168], [1305,182], [1307,170], [1307,188]]
def block47 : List (List Nat) := [[1309,172], [1309,186], [1311,174], [1313,190], [1298,1300,1302,1304,1306,1308,1310,1312], [1315,162], [1315,196], [1317,164], [1317,194], [1319,166], [1319,200], [1321,168], [1321,198], [1323,170], [1323,204], [1325,172]]
def block48 : List (List Nat) := [[1325,202], [1327,174], [1329,206], [1314,1316,1318,1320,1322,1324,1326,1328], [1331,212], [1333,164], [1335,166], [1337,214], [1339,170], [1341,172], [1343,174], [1345,176], [1330,1332,1334,1336,1338,1340,1342,1344], [1347,162], [1349,226], [1351,166]]
def block49 : List (List Nat) := [[1351,232], [1353,168], [1353,230], [1355,170], [1357,234], [1359,174], [1361,176], [1361,238], [1360,177,239], [1346,1348,1350,1352,1354,1356,1358,1360], [1363,162], [1363,244], [1365,164], [1365,242], [1367,166], [1367,248]]
def block50 : List (List Nat) := [[1366,167,249], [1369,168], [1369,246], [1368,169,247], [1371,170], [1371,252], [1373,172], [1373,250], [1375,174], [1377,254], [1362,1364,1366,1368,1370,1372,1374,1376], [1395,178], [1395,196], [1397,180], [1397,194], [1399,182]]
def block51 : List (List Nat) := [[1399,200], [1401,184], [1401,198], [1403,186], [1403,204], [1405,188], [1405,202], [1407,190], [1409,206], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,212], [1413,180], [1415,182], [1417,214], [1419,186], [1421,188]]
def block52 : List (List Nat) := [[1423,190], [1425,192], [1410,1412,1414,1416,1418,1420,1422,1424], [1427,178], [1427,228], [1429,180], [1429,226], [1431,182], [1433,230], [1435,186], [1437,188], [1437,234], [1439,190], [1441,192], [1441,238], [1426,1428,1430,1432,1434,1436,1438,1440]]
def block53 : List (List Nat) := [[1443,178], [1443,244], [1442,179,245], [1445,180], [1445,242], [1444,181,243], [1447,182], [1447,248], [1446,183,249], [1449,184], [1449,246], [1448,185,247], [1451,186], [1451,252], [1453,188], [1453,250]]
def block54 : List (List Nat) := [[1455,190], [1457,254], [1442,1444,1446,1448,1450,1452,1454,1456], [1507,194], [1507,244], [1509,196], [1509,242], [1511,198], [1511,248], [1513,200], [1513,246], [1515,202], [1517,250], [1519,206], [1521,254], [1506,1508,1510,1512,1514,1516,1518,1520]]
def block55 : List (List Nat) := [[1555,210], [1557,242], [1559,214], [1561,246], [1563,252], [1565,250], [1567,256], [1569,254], [1554,1556,1558,1560,1562,1564,1566,1568], [1571,210], [1573,258], [1575,264], [1577,216], [1579,268], [1581,220], [1583,272]]
def block56 : List (List Nat) := [[1585,224], [1570,1572,1574,1576,1578,1580,1582,1584], [1587,226], [1589,242], [1591,248], [1593,232], [1595,234], [1597,250], [1599,256], [1601,254], [1586,1588,1590,1592,1594,1596,1598,1600], [3,35,67], [19,67,99], [19,83,99], [35,67,99], [51,67,99]]
def block57 : List (List Nat) := [[51,83,99], [21,37,69], [21,53,69], [21,53,101], [5,69,117], [21,69,117], [37,69,117], [53,69,117], [53,85,101], [23,55,119], [3,34], [1635,34], [1634,19,50], [1637,1634,50], [1636,5,36], [1639,1636,36]]
def block58 : List (List Nat) := [[1638,21,52], [1641,1638,52], [1640,7,38], [1643,1640,38], [1645,1642,23], [1645,1642,54], [1644,9,40], [1647,1644,9], [1647,1644,40], [1646,25,56], [1649,1646,56], [1651,1648,42], [1653,1650,27], [1655,1652,13], [1657,1654,60], [1656,15,46]]
def block59 : List (List Nat) := [[35,66], [1667,66], [1666,51,82], [1669,1666,82], [1668,37,68], [1671,1668,68], [1670,53,84], [67,98], [1699,67], [1698,83,114], [1701,1698,114], [1700,69,100], [1703,1700,69], [1702,85,116], [1799,1738], [1801,132]]
def block60 : List (List Nat) := [[1803,1766], [1805,140], [1807,1778], [1809,144], [135,1732,1798,1800,1802,1804,1806,1808], [1811,1742], [1813,132], [1815,1754], [1817,136], [1819,1782], [1821,144], [139,1734,1810,1812,1814,1816,1818,1820], [1823,1746], [1825,132], [1827,1758], [1829,136]]
def block61 : List (List Nat) := [[1831,138], [1831,1770], [1833,140], [143,1736,1822,1824,1826,1828,1830,1832], [1735,170,172], [1906,163,1743], [1907,170,172], [1909,164], [1908,165,1745], [1909,170,172], [1910,167,1755], [1911,170,172], [1912,169,1757], [1913,170,172], [1917,176], [1916,177,1785]]
def block62 : List (List Nat) := [[1917,170,172], [1737,174,176], [1918,163,1747], [1919,174,176], [1920,165,1749], [1921,174,176], [1922,167,1759], [1923,174,176], [1924,169,1761], [1925,174,176], [1926,171,1771], [1927,174,176], [1928,173,1773], [1929,174,176], [1733,182,184], [1942,179,1739]]
def block63 : List (List Nat) := [[1943,182,184], [1735,186,188], [1954,179,1743], [1955,186,188], [1956,181,1745], [1957,186,188], [1958,183,1755], [1959,186,188], [1960,185,1757], [1961,186,188], [1965,192], [1964,193,1785], [1965,186,188], [1737,190,192], [1966,179,1747], [1967,190,192]]
def block64 : List (List Nat) := [[1968,181,1749], [1969,190,192], [1970,183,1759], [1971,190,192], [1972,185,1761], [1973,190,192], [1975,186], [1974,187,1771], [1975,190,192], [1976,189,1773], [1977,190,192], [1994,203,1767], [1995,198,200], [2003,194], [2003,1742], [2005,196]]
def block65 : List (List Nat) := [[2005,1744], [2004,197,1745], [2005,202,204], [2007,198], [2007,1754], [2006,199,1755], [2007,202,204], [2009,200], [2009,1756], [2011,206], [2013,208], [2013,1784], [203,1734,2002,2004,2006,2008,2010,2012], [205,1734,2002,2004,2006,2008,2010,2012], [1737,206,208], [2015,194]]
def block66 : List (List Nat) := [[2015,1746], [2014,195,1747], [2015,206,208], [2017,196], [2017,1748], [2016,197,1749], [2017,206,208], [2019,198], [2019,1758], [2018,199,1759], [2019,206,208], [2021,200], [2021,1760], [2023,202], [2023,1770], [2022,203,1771]]
def block67 : List (List Nat) := [[2023,206,208], [2025,204], [2025,1772], [2024,205,1773], [2025,206,208], [209,1736,2014,2016,2018,2020,2022,2024], [2094,239,1779], [2095,230,232], [2099,1742], [2101,1744], [2103,1754], [2105,1756], [2107,238], [2106,239,1783], [2107,234,236], [2109,240]]
def block68 : List (List Nat) := [[2109,1784], [2108,241,1785], [2109,234,236], [235,1734,2098,2100,2102,2104,2106,2108], [237,1734,2098,2100,2102,2104,2106,2108], [2111,1746], [2113,1748], [2115,1758], [2117,1760], [2119,234], [2119,1770], [2118,235,1771], [2119,238,240], [2121,236], [2121,1772], [2120,237,1773]]
def block69 : List (List Nat) := [[2121,238,240], [239,1736,2110,2112,2114,2116,2118,2120], [241,1736,2110,2112,2114,2116,2118,2120], [1735,250,252], [2147,1742], [2146,243,1743], [2147,250,252], [2149,244], [2149,1744], [2148,245,1745], [2149,250,252], [2151,1754], [2150,247,1755], [2151,250,252], [2153,1756], [2152,249,1757]]
def block70 : List (List Nat) := [[2153,250,252], [2155,254], [2157,256], [2156,257,1785], [2157,250,252], [253,1734,2146,2148,2150,2152,2154,2156], [2159,1746], [2158,243,1747], [2159,254,256], [2161,1748], [2160,245,1749], [2161,254,256], [2163,1758], [2162,247,1759], [2163,254,256], [2165,1760]]
def block71 : List (List Nat) := [[2164,249,1761], [2165,254,256], [2167,250], [2166,251,1771], [2167,254,256], [2169,252], [2168,253,1773], [2169,254,256], [257,1736,2158,2160,2162,2164,2166,2168]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71
def keys_0 : List Nat := [
1453272557541101793,
1419277387660731312,
1171001339951051934,
1194611565564081081,
1423484654909301691,
1411678387315679553,
1424000263789486290,
1424565486283931882,
1383200336982774730,
1520876116464416026,
1361280280086844365,
1429080422158778787,
1431086341403009441,
1252896746260050454,
1432185998538023902,
1251184800399111141,
1483110568181273644,
1230631349863629074,
1215709532136624374,
1383750042180247795,
1364914723638178278,
1328605814374954342,
1290314632810910316,
1290099332826940722,
1382938113930887793,
1404058634080989673,
1404902509104300922,
1247031531037811163,
1500594031760286079,
1316217133091153108,
1496322351240098373,
1157715032265142805,
1227519391076708448,
1479771609383411747,
1480053163300263041,
1343842990776611492,
1247824971029426856,
1254004151383778375,
1234013036425453758,
1537227828474417809,
1487939490815440209,
1366657861686736204,
1489382256783566234,
1293968168957076885,
1384326657832677612,
1299326985018676021,
1342100534623851178,
1508991679726186902,
1197122078806347825,
1172909116571152856,
1575473526807031905,
1348041894086415180,
1349157343310448103,
1367977736170152078,
1536946304294646188,
1536383695202092382,
1348311067770201194,
1308896654754849895,
1313681880367338267,
1345215171507933990,
1492976131717604009,
1192621235408597663,
1172355373959393985,
1156385247152087059,
1165608357467465194,
1478871177711095826,
1538072754225733643,
1538917794559096150,
1196301020747424145,
1464839846660813058,
1549273811144684115,
1548209290183464328,
1560315119414084784,
1491071794425796020,
1282723127978800556]

def keys_1 : List Nat := [
1214075520019517684,
1214297896611837078,
1222742420438675643,
1222533445768200392,
1326964035357790898,
1329168695590241008,
1330856993696961257,
1332312334892724982,
1398129787910390387,
1399303039798666555,
1325796149295285097,
1355350678266774215,
1399823861992424141,
1267862532155827453,
1462879145554321761,
1168476639978512999,
1160526434541334866,
1215414860251160909,
1550461433455792168,
1413367520682300810,
1358151690765399437,
1466520022956327704,
1463183019946103896,
1554675993850201163,
1549047995358061450,
1528781469392262545,
1362963631212901772,
1523995912157889417,
1519773581063611684,
1291728462171660292,
1300427312286236733,
1178544116498900178,
1313410282624839753,
1229513093069812122,
1293689441466602626,
1233189019632947486,
1234331067810443698,
1210076611158557099,
1506822226719974638,
1507666306945459058,
1340711299149120346,
1242181583855030975,
1261040493460529946,
1385196778090262798,
1280182770163086766,
1483959940964357167,
1268638651334275417,
1491848992946147696,
1268976888665358682,
1321025711802500505,
1303818626315977089,
1296234196786046207,
1356228498965897824,
1303560187917243648,
1398454979329491448,
1512734637778428773,
1405465253083829495,
1360700705672237795,
1434217208952460148,
1436154144292242894,
1195463275648193216,
1437220800020579312,
1293165863962473463,
1181138960370339956,
1395341911501308923,
1442336827929641986,
1393090718718989321,
1191836246771544238,
1566509007076664333,
1377311912646280297,
1504006094877475615,
1501991041176503522,
1490164962358801632,
1161090466503213911,
1167002814329971986]

def keys_2 : List Nat := [
1196836207964385340,
1275398925326520475,
1239357900016595148,
1226402216264999073,
1574635503788556548,
1574090273984263643,
1495536969661552092,
1489904171528271039,
1157482429318140555,
1181354051305140371,
1160056992329536656,
1188959166657556633,
1265529504845443073,
1200511534172266748,
1224152132741620401,
1498938452866809996,
1499501471137039566,
1306408938927875262,
1372529179570549397,
1182763704371159870,
1165120312279646896,
1306894709358063734,
1209782476680454216,
1297635112992649417,
1308058895324963599,
1272858851403268521,
1310023377530077746,
1515218499941888557,
1514423700862035208,
1558907811034830083,
1562848050892428723,
1409108831247201458,
1582275717697438768,
1316797887061759480,
1178046943722828477,
1282129516214906939,
1365478831638393689,
1527937653221381425,
1367496512603661622,
1579668084808197273,
1238253643757528557,
1446549952544670348,
1448260579365044958,
1325256419225739546,
1169038216028881948,
1452202180237980706,
1227309791471956048,
1217956522375565652,
1204994723308955109,
1190085347331367096,
1263290901754777914,
1368299764330615214,
1218525519692816543,
1203690771942875368,
1292259522716950758,
1273706501785666030,
1259624716312544629,
1274525030330245852,
1183637891914641489,
1198526986451935999,
1511246506114777427,
1337365561282564907,
1274275170978369975,
1263001662938698502,
1263581582255571770,
1358730089129456420,
1373651913080378131,
1362415735939371619,
1206981007006618343,
1264198820763087142,
1493589518428373386,
1241920382734573863,
1220210534906102075,
1243046347634000642,
1210638110722863423]

def keys_3 : List Nat := [
1460302421149623043,
1201347107409854905,
1258549187731473475,
1460883241555976565]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2 ++ keys_3

def boundaryWords1_0 : List Nat := [
1538073166441947137,
1153016085664351578,
1560596663479443459,
1153021584564995498,
1154328883601813508,
1154610357420615369,
1202180106568016689,
1155454806828023808,
1520617456237888786,
1155736276391027996,
1329125595941978739,
1331983168548856436,
1330533039547613822,
1223384600844173348,
1152938619900583936,
1157425107271626767,
1332222301722781011,
1185305489617977428,
1152933121000292352,
1539951109418127381,
1159676932015616000,
1538825415664550529,
1176858766532935850,
1152937873515851776,
1519122442173018140,
1209823087273443506,
1161928728306118656,
1152939028643841455,
1163617554880180259,
1198804605871269205,
1181366901880651941,
1152933072447115264,
1165024929763799082,
1561907669425153447,
1210386174917476602,
1152922755063275520,
1166432306246012975,
1520249785188942465,
1222258426696958134,
1152932934974652416,
1378949621760553013,
1152924954153676800,
1380408687179472952,
1152977593359844138,
1169247082757894201,
1169528529608717954,
1169810004055041637,
1559657106562000155,
1205006952019525874,
1152921784367185920,
1521939734565359681,
1152934308391170048,
1172624755699822660,
1206125154288488625,
1205375563443732565,
1152929549097668608,
1174032129239208010,
1193177648963856159,
1153047291891934920,
1519688759383339085,
1200891480281972902,
1643951647900041388,
1176283938394808320,
1559658618389938471,
1203123214092337332,
1152926250193739776,
1177691332260556887,
1612857732592797661,
1519126634060521491,
1176864265181593764,
1153041247540461568,
1179380156550778973,
1718411261169599913,
1185303291886569180,
1152929548024025088]

def boundaryWords1_1 : List Nat := [
1181069005436530787,
1537704738438251599,
1163347556609032440,
1462056226430283776,
1204802443544626254,
1182757854520971264,
1210631227817543075,
1718261142741919430,
1717849273296340954,
1200298981456873178,
1152928381638471680,
1237947430911221872,
1185572635644731392,
1460018744377705543,
1222826737893638324,
1152938841427374080,
1186979979678953592,
1223580107537723581,
1176295818206904389,
1329731223408857088,
1152938846259240960,
1189513251663786111,
1189794727166625383,
1694206955792838849,
1693925549535854766,
1455234838011179175,
1191202119663985718,
1481412285716205753,
1202535800911167744,
1546519477825880064,
1549334914960696696,
1152935320560914432,
1193453902143131791,
1525122155645388066,
1193735398515467564,
1211196857830229043,
1152938295027118080,
1481201198916182166,
1152933067582173184,
1195987177437122712,
1210071507679561051,
1158945044305018953,
1200863169216512052,
1206977789904433152,
1648048597356920832,
1152933346318901248,
1200209301315743911,
1547842510524204307,
1164475656679981242,
1152935045616021504,
1152939101063164076,
1153042386319253677,
1202179629696708782,
1210635969461208347,
1172067440989831251,
1163353055442240304,
1655367633845567488,
1152938291537596416,
1152933327216783542,
1153041285397291191,
1152933602161848504,
1153041560275247289,
1205557328411807930,
1225273492883129043,
1641013067447795827,
1718824230167857106,
1645084971372644316,
1152924186932158464,
1208090600764108995,
1352500800832029407,
1163104566149906450,
1152922891160678400,
1210060926291398856,
1407999971050406786,
1210623890137080716]

def boundaryWords1_2 : List Nat := [
1210905354038126701,
1211186854734010236,
1211468329711048812,
1211749804217636728,
1239348753547301047,
1648462946289844232,
1212875686508576768,
1152970642623038151,
1213720100955017431,
1353628075128464081,
1352254307726000178,
1355069753012290246,
1215458362414596816,
1152925090251128832,
1215408950310637789,
1264682394804637933,
1182492804874502228,
1152929823170899968,
1217379276290592996,
1706035639323764013,
1691399009254228154,
1704346926902329514,
1704065520645161146,
1241602202635448503,
1240199779489677384,
1200506993468760378,
1644521884735242303,
1153043311105073152,
1152938826118090991,
1153041424212967664,
1221038449155911921,
1221319925330093701,
1215707191966056847,
1163081477194252513,
1152922885523726336,
1357885190141976823,
1152972094459200218,
1223853202398359800,
1548411370352633207,
1223352581644878026,
1152932934170193920,
1152933327216824583,
1227793849301766409,
1240478570464252085,
1200903578063994920,
1200059084431163564,
1162227019639949019,
1644107810009575424,
1152938836898152448,
1230045651986682129,
1259056468683202941,
1154074003581698098,
1262723415158116352,
1265538852288242056,
1152932094034403328,
1231734500977135895,
1746008590716348183,
1662692066323251434,
1211044374058632910,
1210199880425799888,
1164242562144274155,
1152938837166657536,
1153042247839285538,
1153042111441297700,
1235675151694328101,
1220214296293533763,
1748667863742539464,
1703788375003400262,
1257932080605282490,
1172105444890509330,
1152922610075611136,
1237926949319602476,
1406551349344888185,
1205410614285959192,
1167601707958403260]

def boundaryWords1_3 : List Nat := [
1152935133227200512,
1720513487807779124,
1153060626759567330,
1240178749351072053,
1240741701569456231,
1694782343971295481,
1694500937714565294,
1757269926247010473,
1422314841394102522,
1223438207169855740,
1223156663490445564,
1152928244517832413,
1244119397937549635,
1429633740543771615,
1224151927772676132,
1245245303193628672,
1152947554808234359,
1246089723812254026,
1259344890602930546,
1246371203318800764,
1382909444165853567,
1175168684889473264,
1152935832031932416,
1249467451154780501,
1405428198216992041,
1176069322536124672,
1152924956839227392,
1197700009004953948,
1197985063262748833,
1152924876006617088,
1153043347418087776,
1252563647722271073,
1330857671496548434,
1166456979737018996,
1152933346588114944,
1745832493058027877,
1254252501156374214,
1720118390410003061,
1203119920221521618,
1152922676379439104,
1256222822151197038,
1256504325783410808,
1424570214619628501,
1224564932582834194,
1223157488996581632,
1224565070055343841,
1206537477423104256,
1223720576439288000,
1153018336657802987,
1215716400381292921,
1206537614945943665,
1154671040140411072,
1260444968008798208,
1184176159844205871,
1152922676916387840,
1261570846560784769,
1210087519317033967,
1359539468465340491,
1357885046561055452,
1722372251810882258,
1201749173305606346,
1651834326871967469,
1152934859624742912,
1266074445396324753,
1305227298396439489,
1202498559434293420,
1303265709825552384,
1306081146955735576,
1152924875469979648,
1152939101063188889,
1269170670629515674,
1153036156142805060,
1269733623101641118,
1250621977547886747,
1249209180837904462]

def boundaryWords1_4 : List Nat := [
1248370315173945690,
1157154837595422734,
1202473090061885440,
1153042347321913344,
1275081647862944177,
1523653941908177801,
1170438450139103396,
1152934296816406528,
1276770523694371255,
1277051973632256113,
1277333473657313392,
1401212876794864507,
1404058359068844916,
1622452277211562878,
1425138455972954149,
1279022310331510784,
1185076798413603787,
1424892593826439168,
1427708030958216136,
1152940075225198592,
1280429673638064580,
1695354983371834337,
1695073577114206382,
1708584444722327723,
1167308201946689723,
1614853483629260883,
1214596204185470566,
1191785606267535581,
1152928999041462272,
1284088844527170001,
1329731242568261811,
1152926660901560320,
1286059168944050648,
1419229405608125371,
1422077156698842036,
1304669296248226750,
1205881483043012778,
1152934709234102272,
1326352294289482208,
1152964395998298730,
1289155397499195875,
1270892848795001255,
1168413150559600650,
1152926597013991424,
1290562770703110632,
1272858988825428386,
1291407200398008748,
1707179681171722405,
1706898274915188926,
1305796501828358325,
1293377533003108352,
1293658993606428267,
1199962254176363395,
1183907881137733679,
1223021373733990400,
1152929960611041280,
1299569968262246919,
1272584241276536099,
1205877085835362456,
1302666208308432896,
1303229146399221447,
1436966589747962211,
1152951131744239888,
1305762420324454942,
1322688917434574631,
1205880384806453434,
1321284507455893504,
1324099944585732696,
1152922482569822208,
1309984545812107821,
1594031207300974107,
1213264292699177216,
1152935961787834368,
1592129559331938867,
1153029283025896986]

def boundaryWords1_5 : List Nat := [
1311954870514831924,
1456672037141440025,
1189592632121098374,
1152933746926923776,
1314206666801435196,
1328319860077912599,
1152929208958468096,
1316739943738708549,
1317021417992376373,
1282721601045004741,
1175471054798192796,
1152931545219375104,
1281305300214489675,
1152953398197010890,
1320399119180534348,
1373358605130248393,
1220773408267042924,
1152932021222670336,
1327154515596431978,
1269776226017444245,
1216023655574667368,
1152932231776763904,
1329124842646721137,
1360693193251603181,
1363516064401351396,
1360974736949969646,
1194044555742150866,
1152936085838856192,
1267791201991991929,
1152950098856624538,
1152925243013517948,
1332784015935976062,
1208416124203729307,
1194871388687564827,
1172437287135887360,
1153015262238875898,
1172354756065313413,
1249511814401241170,
1225127337511616646,
1152934708966428672,
1340665315115504282,
1321007970314576823,
1178549826338422814,
1152934159344898048,
1345168914776167082,
1216863534600880743,
1203404630466232329,
1210438824841183477,
1152923088731185152,
1323824369350406835,
1152934295743713280,
1348546616476660406,
1306654739366937137,
1309459671511360036,
1320447081946743342,
1221662227388432398,
1152938288083615744,
1152928446700278461,
1351361363963507391,
1202791297594478795,
1195174030907277439,
1152925910323585024,
1152937726337864423,
1153044172924764904,
1362901838980903657,
1362671695706391393,
1168712222117986360,
1152932506722291712,
1364872164756099822,
1615718249524715927,
1366050151340343305,
1199682028883148826,
1152933207003484160,
1377820013889237790,
1488213177451349167]

def boundaryWords1_6 : List Nat := [
1487395291677065366,
1490210735237268646,
1199728346531890352,
1152927696560521216,
1384012462534890289,
1302441204650754581,
1172345834763714576,
1153029339692925045,
1152924116071121753,
1405967512834380641,
1194923261105202015,
1170107505024434207,
1152926386025451520,
1559470762258355092,
1153015124828595544,
1204437063345943446,
1152926467629879296,
1717659435068449690,
1210180117276837986,
1152934104636368298,
1152929545943339931,
1413285858738336668,
1433615690623812417,
1253701450291216408,
1362407613302399958,
1299315442749112728,
1436139086455701707,
1264999002044752622,
1274542760828076896,
1361281435714519456,
1298752217850659220,
1176629174325620805,
1362365700057228020,
1359575680527401688,
1203883806547108238,
1333076981440315555,
1559939980121317445,
1525376807910982264,
1201427369139634380,
1152932796968902656,
1556556624067539883,
1538077885196829193,
1350897094404042921,
1557682547982979072,
1601972979788202685,
1223400017948049642,
1152927013898162176,
1559089900066919842,
1212974905570656659,
1207575159490215969,
1152937061839953920,
1560497271423587751,
1349209137896202665,
1169845830383829192,
1348312703904165888,
1351128141030728376,
1152930312533753856,
1562186124642981293,
1599440804509126913,
1602265132998813236,
1603100047931868734,
1222836655996535040,
1152924814807875584,
1487133044720211385,
1194661533263593636,
1152933884134690816,
1568097098344535490,
1423520387173966433,
1198031124354302078,
1152932242752593920,
1571756272506795471,
1152995052335817762,
1573445122299934161,
1203061665097057599,
1152933621806235648]

def boundaryWords1_7 : List Nat := [
1574571020359202265,
1529356558965302583,
1527937595655323862,
1530753029904762166,
1159151706269812032,
1152936095472541696,
1577667247552501215,
1706123600253880189,
1172662917636554944,
1152935259128373248,
1579637570156664299,
1579919045424596615,
1582170845500102278,
1582452320225153045,
1583015270178508821,
281476671426581]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5 ++ boundaryWords1_6 ++ boundaryWords1_7

noncomputable def boundary1 := decodeF (unpack 12 boundaryWords1)
def segment0_0 : List Nat := [
1190373069673288627,
1222727303549371311,
1152941105583161481,
1234333072234172665,
1485126988184133632,
1152941163109507346,
1420060583584158643,
1422076939417116957,
1420894825883894053,
1191500618847654845,
1223008778861667257,
1152942480140509325,
1234556891737690362,
1422011587410174246,
1237711310842220837,
1239963602812867519,
1424892373758771200,
1423709850931560761,
1192626587474056135,
1223290254173963203,
1240199779476848785,
1239963586706792762,
1425411082361738182,
1152943854781763905,
1245593789708914912,
1427707810787852288,
1426524875593351501,
1193752556100457425,
1245830654878397389,
1427381957070684494,
1247845716277920073,
1215971905115091922,
1152945229339111557,
1251223976605683960,
1430523247816839168,
1429339900255142241,
1251461529133719969,
1250097997262188544,
1430761581139317721,
1190373069673616352,
1222727304891732956,
1152946603896459401,
1256854163502452985,
1322719018998538240,
1152946662010151266,
1432732455849579488,
1434746407087911277,
1433561199835874341,
1191500618850800618,
1223008791746753510,
1152995257453801613,
1450824232606437626,
1434677974250202150,
1453887198217544741,
1456139478061224940,
1437561840087203840,
1436376224883541049,
1192626587477201908,
1223290267059049456,
1456425336454451345,
1456139461200176186,
1438130233629971443,
1152996632095056961,
1461769664954126560,
1440377277116284928,
1439191249545331789,
1193752556103603198,
1462056226430280698,
1440101108335772750,
1464021603653243977,
1215971918000178175,
1152998006652403845,
1467399851850895608,
1443192714145271808,
1442006274207122529]

def segment0_1 : List Nat := [
1467687100693685085,
1466273884637511680,
1443480732407550982,
1190373069676893197,
1222727318313690121,
1153001580233007241,
1482037238002405625,
1194932471948353536,
1153001651016590466,
1445453806141199373,
1447134411861591181,
1446227573787854601,
1192626587480151062,
1223290279138784275,
1640445453734592657,
1447062885576517382,
1662181717055727369,
1215971929811436568,
1153046385566781573,
1665559885142069496,
1325256416957538304,
1664767699771482251,
1664433929320513536,
1666686128737080350,
1451357549919862784,
1450449973719074597,
1192626587480265765,
1665888211584726050,
1666686111037155106,
1451973910482539556,
1452129404900750377,
1152921719358328899,
1230408092613747752,
1244755602029150208,
1453255519505482099,
1153801113911963859,
1297036706155025452,
1152987688949960707,
1171854013277155840,
1153209800780152867,
1171551148591690194,
1284088848439686192,
1152947279901167651,
1353064799596065234,
1167632077422403584,
1455790992547382055,
1162805152071840189,
1284088871184790581,
1171780673443422243,
1180506148474744832,
1162885623548424527,
1202180747071955135,
1171511704422576283,
1520813356485838109,
1190651454890324094,
1519122395246637092,
1174607656263512165,
1456633576127927575,
1202742576608858274,
1538264208008134903,
1166813216253898918,
1537701305265837337,
1163061338299265101,
1540521299356188927,
1196368641231941667,
1539958396613100833,
1165042178206068891,
1205560646821791149,
1162018658769875015,
1520813376618463403,
1155266969324302403,
1203025997490816276,
1153778367998140453,
1559097135788798197,
1152926109432942594]

def segment0_2 : List Nat := [
1209234024019927041,
1206685653443016113,
1157515335496822985,
1521945873662607535,
1156399054449520700,
1561346578034394461,
1159688655620657218,
1199934788312741211,
1174612054494638246,
1520249739403277591,
1178911280272666666,
1199367489826551209,
1155267107283357785,
1203598499417949458,
1153778230559195282,
1559657062051692787,
1576922397346406402,
1222170671069803892,
1179202523442941965,
1546722248684200120,
1271439993872982017,
1580510997322679793,
1224147799727673596,
1579948116826899839,
1224520265812979790,
1547842444941526397,
1192150232672448812,
1208674259926947192,
1536062207854150281,
1176004996945150019,
1234835052241006887,
1456926584994410721,
1181353159243985134,
1336182538299396398,
1369948818413908037,
1205006679390581377,
1200490776796996070,
1159982927028797481,
1192642810910101807,
1168974870492598281,
1153236589417632030,
1759552447937921122,
1233716849103401427,
1408236836161307119,
1174910297224949792,
1211471532715606219,
1173196021778825239,
1409923766004220161,
1209813263081460364,
1223872991425217420,
1367982478619038459,
1704914857457473223,
1197532483759723577,
1644169722919524047,
1369241840312496894,
1758427060847753321,
1199659067152294658,
1613133572565381282,
1196281777027948545,
1521945853529490721,
1162018658764697648,
1519688712588603563,
1166726355175419971,
1203025996417107225,
1247277405396045965,
1163342771998924851,
1197679670425186433,
1168974865963053077,
1238804982337671454,
1290026572271592057,
1156050925728706738,
1329406933564043895,
1172124414302482468,
1332793382871773391,
1169844024170967300]

def segment0_3 : List Nat := [
1408236868310647035,
1161175336064168014,
1291138728349794939,
1210062648856293546,
1406551288762926373,
1200504387266576527,
1333399962545930281,
1157720598724984842,
1224140859961774164,
1458384327491375492,
1409640573023545465,
1273128930068889856,
1641888416478929089,
1459020395007635570,
1644666019378120673,
1370621870229819860,
1762389769641531103,
1460722312709346371,
1205008058595071048,
1154891830568558758,
1206685631984440931,
1196562152179241114,
1521376787744097567,
1174684895160217632,
1204435707746333975,
1178062112993415217,
1406551281048510628,
1192390059798728873,
1208425297802809545,
1192621708867932814,
1167299764527681545,
1189234320857255994,
1158843406404347495,
1233427267223769447,
1331116132510622601,
1157177102174613555,
1330532978930099539,
1163097691031359595,
1540521311068987647,
1191216327515763155,
1292271363637641855,
1224791975711977532,
1722372186494526347,
1206214490013020189,
1332222234428805611,
1159409723513503754,
1202747319159496820,
1224996760759046240,
1641843829349691889,
1336578362553438637,
1291420286138890349,
1184568548194304202,
1223872991425218259,
1367825387630793096,
1720959107928690877,
1238624246745035516,
1647784096714184617,
1368652081743589534,
1757300991587960539,
1167143081947337472,
1536853408880797017,
1153782560272106567,
1171792632173499145,
1378949566577197056,
1176004996950725383,
1234835052241006887,
1168124663663304705,
1379511953556828969,
1216266500374851652,
1186716096953648803,
1273127756636827743,
1220792299312521409,
1160245568743870469,
1706590646961754927,
1173614801079644932]

def segment0_4 : List Nat := [
1644665999091528493,
1173766738902119173,
1172349149807609631,
1177148902201012618,
1193177585304401703,
1205008058598904169,
1153202980708294822,
1522508735031947362,
1166522397324144656,
1201055946609270971,
1171869870821847099,
1520249719539098899,
1371639794052972552,
1290587370747884017,
1233738019297456517,
1201692000362680815,
1221638857668083902,
1152926111837610180,
1153298985077330003,
1563044293847957602,
1169909993421140003,
1205560648164094203,
1297980281585315911,
1463160416988308963,
1222462183033073781,
1224700097569632435,
1172355304177528867,
1220778142831345841,
1185129017751113800,
1761763665815050159,
1201456909411758192,
1668308127424227039,
1211826398221709368,
1388332583258169582,
1329700124397241158,
1152926132775510648,
1461754736690753588,
1382325411547227553,
1176045814871642209,
1329406933564043559,
1247222356331606079,
1158314553994600499,
1198253201933094957,
1206685641061468123,
1157442628310659851,
1331660111089033391,
1216351997856034864,
1201055928858953379,
1154337340643553298,
1391969283934327601,
1247834235460571209,
1172349123136110826,
1184185776614986829,
1185929808129200430,
1165350109339717655,
1201618394974064844,
1175175415305326662,
1557476875885897415,
1240032310032216221,
1556038993580968039,
1338815596806860958,
1717849238173757670,
1463808144261944076,
1389999399949923145,
1210918615672099021,
1641843815277207809,
1285081911789285490,
1648047837701144715,
1168809380157747742,
1222460136195667747,
1330856848730703832,
1156020273598693443,
1329406933564043895,
1198253201930199041,
1210066295719495643]

def segment0_5 : List Nat := [
1166449553086853149,
1333350197362819259,
1165350109345337682,
1201618394974064844,
1175175415305326662,
1758395446629881543,
1178656335058497694,
1339546732102862803,
1171791463387447481,
1555186588433018880,
1174689018199625989,
1518562126426338583,
1169250563570147329,
1614267856869267045,
1170654773533372498,
1540521279189303587,
1162869958763147332,
1522508755433935039,
1196644617425711120,
1539387476475626783,
1166528858616016974,
1521376808145682619,
1169622743038734368,
1204435714457867547,
1223661403500662926,
1560218706135614839,
1155174750199714097,
1203025985161032980,
1274333088273158918,
1208674258046728149,
1274521668056551564,
1289231617315129305,
1465655959115366736,
1221638874983355205,
1153015307314343939,
1560534795845576024,
1465935021383492362,
1211544867273281547,
1237943321515995154,
1238215983387276965,
1194318806449934987,
1537520251909907551,
1180506121044243794,
1188773356037468196,
1580510997322679649,
1169904494638198800,
1539387497717068027,
1162032820983214158,
1537137413439193259,
1272642377959232270,
1222771833179416038,
1219077952984670221,
1152928310838915310,
1172355304177528867,
1220778142831345841,
1198655623964430340,
1644666021054289843,
1173872361694163107,
1668308127491262239,
1199381234946793547,
1203348691873337527,
1373316412499829830,
1330532971446671419,
1155455124790997074,
1180506125926396531,
1174920466818461764,
1205560634440274123,
1194303069253972000,
1192915764098036011,
1155780303944897174,
1201618394974065276,
1248460751330070598,
1462269270616336245,
1217513899612057757,
1647487292896475053]

def segment0_6 : List Nat := [
1218343479906984038,
1745480310624159451,
1374586566647480419,
1746347476397013047,
1382097800339702877,
1167895135862652995,
1167299751087969059,
1165589195221274678,
1382886932682248997,
1173524979044922001,
1460898295563366947,
1163342744534660162,
1155455124792373259,
1211191499354542707,
1161098230296473736,
1211751014928491131,
1181676002208968803,
1205845545407521866,
1219989584772153361,
1329731223526535333,
1152926127103434931,
1467666535379579427,
1264971717392515307,
1180224578478817380,
1154336237424025637,
1336182538293620799,
1468183585285926981,
1171791463387447478,
1560785139878424576,
1226485774570459446,
1524204751447864693,
1153293348687392783,
1563044293847957602,
1225920353546334276,
1562481411540268337,
1226117024734245117,
1561907604916258095,
1217194354423935054,
1561346578034394413,
1197969252453691560,
1560218705597543723,
1237463091144761483,
1207820811470540996,
1339066971170222083,
1578588588634338787,
1192341756130910514,
1717623013807784724,
1405700150285256658,
1536384317118710662,
1272835965030760515,
1224700099213398925,
1172124414307078271,
1549537097839939791,
1157521796783403043,
1223575869999022255,
1174938885639491596,
1205560647359652043,
1159688655621042344,
1718434443105457499,
1237501713235517579,
1159982941137600708,
1165931274868248839,
1537979287914456405,
1156597585135239601,
1203599311739782242,
1192609477447786662,
1204226931266015241,
1339601472618402000,
1461144530350989497,
1167351703320088837,
1536572950785828183,
1156020273604079794,
1154336237424026231,
1153222978010820617,
1540521279189303394]

def segment0_7 : List Nat := [
1225837749651173843,
1202180735764038961,
1169901198322823296,
1408236854985146619,
1161175336064168014,
1538825349813633659,
1166549061660225696,
1631731195205267643,
1160256278610985358,
1218809821211968303,
1184185776611807317,
1185899571559436590,
1165350109339717655,
1177990439848972492,
1272842833841803289,
1690280560158897037,
1218076573442551906,
1463113971296786343,
1180908133882327198,
1717849238173757632,
1216938991589757355,
1209270684669539217,
1239056772376588428,
1523352416027796777,
1307181069123469514,
1221320132945907956,
1153015307318956072,
1537515578011636501,
1180506121044243794,
1188768954283192356,
1562481411540268385,
1169904494638198800,
1539387496641769723,
1162028417014280240,
1200508940614467755,
1185948154517754167,
1558808581346690471,
1153782698851901477,
1171791463387448086,
1537701329894404096,
1203117715365196034,
1167299751087969571,
1189234320857255994,
1581073879361799783,
1172156431879311560,
1549537089586618575,
1209511100938391811,
1202180748649420207,
1169901198322823296,
1561907626157699323,
1272280846100189196,
1525891540362192363,
1200309013846929456,
1538825349813634427,
1176379933167104160,
1547289253122766245,
1238775027879022685,
1329993935602971257,
1176661272394675298,
1559934481824527779,
1192345045740323213,
1524770981145530567,
1307826819606409765,
1536853394919585257,
1200788881382580427,
1577702501665222853,
1209293679057842691,
1171876146491319778,
1224700099213398016,
1271718170857509285,
1206685653980399087,
1272002669356511485,
1579385234787722733,
1200222152047448318,
1578837766783423867]

def segment0_8 : List Nat := [
1265333656421351563,
1469311064031105218,
1221458608047129217,
1171813458989957289,
1202180726687010816,
1174894076862853407,
1201055958589530315,
1159409723512893629,
1202747319159496820,
1154081562389647432,
1695916247634642633,
1241056985496350868,
1201362374104860385,
1263116696294412628,
1471015200283113197,
1152926111530377464,
1196281777027948545,
1521945853529490721,
1162018658764697648,
1519688712588603563,
1156874537045930051,
1519965445820629171,
1179111391585067057,
1200216814623352233,
1227555877981212936,
1158864854129639449,
1254914609792897383,
1290026572271592819,
1180257773725823154,
1154336243060879397,
1209234024022093833,
1718978750080894385,
1209541888958468355,
1292271362832876975,
1174976402912423996,
1331660129913684171,
1206211193763180615,
1578274748914684395,
1153782560679673858,
1209293697206726901,
1239056772376588428,
1721257380691334441,
1210151362111639910,
1717308454311993538,
1155780322424394382,
1176566574304379516,
1178266141400076545,
1641286026311254269,
1241436386934362342,
1647487271941433443,
1179392258058547515,
1655368459133237209,
1333424275557564522,
1171792907788542258,
1164476285976682496,
1163061338295202058,
1202180728247431423,
1157996026033668143,
1207252775151620211,
1264403257498734900,
1707719845400822570,
1247926939600318857,
1651440793347043562,
1168689133102379172,
1666055503111087907,
1218796477301895401,
1219926311954383166,
1420950970017596340,
1545340781045711448,
1152926128748003922,
1180320858536382526,
1154336243060879397,
1163061338296496137,
1211191513802969343,
1191298931418312865]

def segment0_9 : List Nat := [
1548974186070946431,
1376706137271169818,
1421762547169871025,
1161180834058514510,
1547842444941525627,
1376987337638392360,
1718434443105457325,
1200785588925972619,
1717308451158819013,
1155780322434166993,
1176566574304379516,
1178267241667022873,
1641286038090535165,
1217983808796086534,
1422314805641762727,
1218371930546385210,
1717849233812600539,
1177548092954456155,
1207258478868748024,
1339903297184600270,
1321281627394478689,
1309143296672211417,
1194330901750767630,
1378183074907058975,
1524009453027615851,
1180506121044243746,
1172166332411539492,
1527019572486103247,
1169901198317907984,
1210066310451065083,
1162019760999674280,
1524770999198417067,
1272638806945591845,
1208125856389314020,
1171791463388008618,
1523073353915625472,
1371146337945464899,
1330532971446670673,
1155455124790997074,
1180506125926396531,
1172156431874388004,
1332793384213921999,
1196365343569473571,
1539958396613100833,
1156316453928038555,
1548411305038505309,
1200222152044294173,
1201055946609272187,
1216343191718309912,
1519688710679041699,
1375380676594004226,
1158864848994492596,
1254904850687538281,
1519965434547697011,
1227243406225997933,
1204998636963803189,
1275404431040942385,
1222804975345951673,
1167060616839393293,
1536853398226363737,
1266091075979329582,
1321007905704521759,
1471373272162194076,
1546732282030112966,
1163994963421095020,
1207555072132677733,
1154164234302713966,
1694782307482121929,
1248912310753468527,
1172071934332212949,
1206697587832000642,
1219074000807602241,
1471876703201210530,
1749387080321083359,
1472157833958912163]

def segment0_10 : List Nat := [
1210345458997810899,
1235797000872784108,
1219956611771979848,
1171791809401266355,
1180506134717505536,
1166162854689894435,
1185292365825405136,
1239629061904076869,
1641843827622330609,
1263676343585353859,
1648045063539071047,
1375689919995654256,
1666055503043854409,
1174053778411909206,
1472450034335129743,
1590933153305231997,
1171791463959650483,
1325520918826508288,
1225837749647843329,
1526456668701918513,
1162019760994299982,
1523073353245130923,
1249197560552907069,
1523352422974043433,
1274250760158978251,
1304109266216093653,
1341245788098998747,
1206685664079910433,
1169847329145418398,
1205560650045243643,
1165343451368567220,
1201618394974064844,
1266654782736289862,
1690838562309992989,
1197155758756057350,
1592905202922313635,
1197515158113931468,
1716722170102990543,
1210746471846887530,
1225274733072429233,
1310027499306094997,
1324654165990401567,
1267482933145567791,
1591779479747215575,
1203383600198791729,
1198563617269379254,
1342172126743887939,
1211191499354542695,
1226117024733925635,
1525891520195257647,
1203114969014120480,
1200492084127323427,
1266369735190286678,
1207541622221894951,
1200793351033491856,
1240478502433231045,
1180318242251837480,
1154336243060879397,
1188686350722215945,
1539958404398220641,
1161178630975369276,
1631162974922179195,
1153782706233626638,
1537137390992281843,
1152958140147388979,
1222446721368737110,
1342461444498919789,
1333066187588170345,
1158004422946390063,
1631731194968305779,
1560033418479301006,
1199668134815215778,
1157237706892939283,
1224700099213399379,
1162867757647859912]

def segment0_11 : List Nat := [
1202180749454512319,
1165042178206331008,
1205560646821791149,
1159688655621238855,
1559657060742878555,
1181168508119375872,
1472959450607632632,
1198534130088690305,
1172068537548668995,
1202180747340820687,
1217111750664712452,
1525323896780358957,
1158280941921251506,
1209507617816535209,
1210151362115039635,
1720701478475833538,
1305232940724293801,
1288893855212378085,
1262714269596578079,
1211471537816459239,
1172351596848693271,
1292832164530127025,
1273806419374411780,
1291420286071687049,
1264224176092082308,
1720118355565404332,
1263398788856205703,
1329731224029848690,
1180506121044242594,
1157516436764946500,
1210066307262726319,
1197969252453372132,
1199668156877710635,
1192418785513607187,
1523352422974042313,
1274250760158978251,
1290029849364830165,
1234582859755131312,
1330532971446669795,
1198282063120191595,
1292271351289645019,
1169843747646058525,
1203383615040430331,
1153782573195472980,
1159976592708079861,
1155780322636222800,
1176566574304379516,
1178266141400076545,
1641286026311254269,
1241436386934354187,
1646928513876093027,
1183332907732496699,
1655368459133237207,
1208973852944482410,
1152926111532270200,
1249197560552907069,
1523073352942933289,
1172068537553989699,
1527019570639913167,
1196365343569473571,
1526456668701918497,
1224430100059123867,
1205560646017369469,
1162018658769678504,
1520813375813714091,
1264757718112833676,
1207541622221895031,
1473335896807592106,
1519690480470974646,
1192135861829341494,
1203604939184653684,
1478880877108953102,
1171919037744554169,
1224700099213398016,
1174888578967924771]

def segment0_12 : List Nat := [
1211471563519975627,
1179955266876555287,
1641843818343203009,
1191619167132324203,
1645244708606805135,
1276287398945100244,
1223861341544335329,
1263381541258428723,
1560071931113194611,
1171791471140373924,
1721257350358323200,
1158280941924086277,
1536572951623794857,
1183082689289408609,
1180506131563319301,
1188768954283192356,
1718978750080894305,
1209511100935565448,
1539958396613100975,
1156399054449520700,
1331660111089034589,
1162028417014280240,
1478037495215128747,
1179198183282716777,
1223009671288570040,
1153015445814014125,
1333402492767233364,
1157720598724984842,
1206125088471093332,
1248460751330332762,
1480285044320962421,
1234387692784373964,
1717284350032697053,
1182775446630928478,
1473808986599647196,
1198563617269301430,
1226485774564720707,
1578267924750357877,
1158280941921603885,
1536572951623794857,
1271439993872982017,
1211191520813118961,
1162869958768521638,
1202180748649418943,
1272002669356380288,
1210066308033463789,
1166528858621391272,
1201055948186747067,
1164839596393345048,
1208111239273166247,
1380738332107747498,
1221679704217659347,
1373128739102076931,
1578540898088650213,
1156597593523847268,
1198563617269298293,
1298457752221253699,
1200492084127324119,
1288400649156137000,
1518562126426337769,
1156020273600672034,
1329406933564043895,
1188686350720049153,
1718978750080894305,
1196281777030164616,
1539958396613100833,
1169844024170901659,
1210066308033462523,
1171511704419807261,
1538825349813634333,
1216287118806069307,
1155464471880197795,
1473824078447259764,
1164476275407184054,
1227883391622606963]

def segment0_13 : List Nat := [
1185328724654641463,
1178089674436067336,
1220196705779638436,
1165350109339718438,
1177990439848972492,
1178267241667022873,
1641286026311254269,
1197188600307339603,
1758959015226660771,
1197470281508917511,
1206971537002137295,
1203313847666815067,
1719536619659200249,
1247635087271280830,
1208396637333217304,
1185948018085433663,
1221638873923192231,
1333425442372132901,
1720950724793753765,
1203603836736897091,
1224700099213399171,
1173326117512626199,
1760636179102204161,
1198563617273249956,
1158280941915865155,
1520253862605389993,
1180313845077717007,
1154336243060879397,
1163061338296496137,
1540521300430835967,
1271842142348439620,
1332793384213923311,
1196365343569473571,
1539958396613100833,
1272002669356118171,
1210066308033463789,
1161180834063888808,
1547842444941525627,
1159688655620657218,
1208973873404687707,
1298547911912034605,
1203383968236468183,
1176661272399269916,
1204720000271680931,
1164839596388479038,
1221093929010116007,
1200789086970585487,
1577139704418746565,
1272686159496892929,
1223009671290447336,
1153015445814014125,
1333425445072463188,
1157720598724984842,
1206125088471093332,
1238609127145459802,
1757269877032708009,
1194982021114810572,
1718411221693346958,
1182895498777854089,
1474653411529779164,
1242149073348862005,
1520253842472644774,
1153292247313494031,
1522508735031947362,
1166522397324144656,
1201055946609270971,
1240472937854775355,
1560785158633058553,
1375094596691128420,
1203592707117794724,
1152926111530483726,
1247222356337111047,
1163342771998924851,
1238775033818935425,
1329766405415498361]

def segment0_14 : List Nat := [
1560028333271597415,
1198533644973782436,
1153296782441730086,
1563044293847957602,
1209511100938588287,
1539958396613100975,
1156399054449520700,
1561346578034394461,
1194111066012561440,
1537416347003557203,
1178834246578110466,
1719856176096661750,
1171793059236501474,
1199367489822916608,
1163061338298331280,
1202180728247431423,
1166289854557630542,
1202747319074779344,
1191782713507188832,
1695916244479263807,
1190506186671870380,
1645251504990143546,
1276346432173555831,
1722647984096180193,
1456368369099317640,
1329731244117156025,
1163628689498308675,
1163342762570481829,
1155455124792373259,
1211191499354542707,
1191298931418312865,
1548974186070946431,
1161180834058514510,
1547842444941525627,
1237657224165175356,
1721257380691334521,
1200785724703973515,
1720149279063052483,
1165350109339718777,
1201618394974064844,
1186434414373752902,
1692527068572873787,
1190505358665879856,
1644111792400634942,
1175577561750241418,
1719256471961393109,
1330825993732472919,
1155464468843737716,
1176296366135980843,
1518568998945445285,
1275092983851131072,
1289483207066359077,
1183082689289408609,
1180506131563319301,
1191293433970225220,
1522508735031947903,
1196641321105420304,
1210066293304194335,
1166475940848652516,
1201055946609270971,
1206210092556529824,
1546722267508183531,
1174684550712422442,
1200492084428435622,
1249260097475875297,
1221657222107530537,
1200504590635394170,
1524214701178785833,
1206492049975439797,
1201362348084855276,
1155742095951532803,
1330826004314264188,
1198533644973781620,
1178103982259327014,
1163342752674096405]

def segment0_15 : List Nat := [
1183059600738840587,
1234835062676033541,
1198253201930199041,
1206685641061468123,
1196562152179241114,
1210066293304194335,
1171511704419807261,
1520813356485838109,
1169926761377345725,
1155464471880196347,
1226475742934872180,
1405987101827315061,
1211481013906793596,
1519690495738458153,
1232893871715225910,
1519965425924977543,
1264960092045463854,
1220196706902159460,
1264441602199613491,
1172349123082654506,
1254554726344863891,
1333348547191988366,
1157720598724984842,
1201618395058933844,
1262151183108919366,
1689706752528151021,
1218017748583944422,
1757827617761679271,
1181752695831982262,
1716722165875639374,
1183333997900304478,
1655366640853497815,
1177472572273398016,
1717004650387597277,
1285334591770689894,
1536344577945825481,
1171873934732681362,
1199367489822916608,
1176004996950741038,
1234835052241006887,
1188686350720049153,
1539958396613100897,
1162023055905501244,
1631162974922178731,
1157996026033668143,
1220778142562799731,
1154164301411389512,
1694206919269119689,
1204719778955473067,
1666055476401567443,
1264531218552254490,
1172349123082654506,
1177148902201012618,
1192915764098037543,
1190197011319758923,
1537701306608304295,
1538339706408112178,
1480143210599491544,
1520044179960129444,
1163628689498308675,
1180506142871490725,
1162911326361415748,
1202180747071955135,
1171511704422576283,
1520813356485838109,
1158286434995175464,
1646930090279358631,
1183400450872930381,
1481131588430366679,
1228937342803984551,
1717284360418027217,
1718202355746197591,
1703566447164704722,
1210698258405877628,
1194016852331421940]

def segment0_16 : List Nat := [
1560218701503612243,
1163628689503653937,
1455517023076540581,
1188686350720049153,
1718978750080894305,
1169904494638198800,
1201055947682791675,
1381573281942188056,
1203592727049012644,
1158389449181782067,
1717284359914963113,
1182895773944344726,
1655078859873736668,
1221680773359927434,
1152926119350468790,
1165880692887396544,
1330532971446670677,
1153246066846486635,
1540521279189303394,
1157469018262401092,
1223575869999022255,
1161098230299480076,
1538825349813633659,
1476711394921132080,
1210345434183148161,
1172636641865842705,
1457767086247223485,
1228206374474510415,
1692527071559837559,
1239977195149611303,
1760077084267636839,
1477036849446580406,
1223030724782057432,
1164274444878385359,
1222489892433429849,
1180235713124237379,
1154336237424025637,
1163061338295119935,
1631162954856595711,
1157996026033668143,
1220778142562799731,
1154164301411389512,
1761763662458746569,
1201455256614355342,
1666055476401567455,
1263597177271365688,
1218809821211969607,
1194420034987118677,
1237934606154817835,
1204229877176791115,
1381760661799256696,
1198533669183373491,
1477254553631608870,
1330532971446669781,
1155455124790997074,
1180506125926396531,
1477562280388325412,
1718978750080893823,
1209511100935565448,
1287827323663484335,
1277151819458392124,
1331660111089034107,
1162028417014280240,
1631162959892459691,
1153782716472913962,
1559657052659441907,
1178829848414158850,
1403185885867987190,
1155780322957750445,
1176566574304379516,
1172636641865872036,
1273730280234262717,
1175232452958736950,
1692527071458973383,
1186196922906087728]

def segment0_17 : List Nat := [
1758395449884992651,
1234387553986465996,
1646930115379001053,
1175577561757724763,
1719256475685537749,
1158110651194605906,
1185933587382288499,
1237944611935817933,
1632071499390322341,
1154122104902128293,
1405428161693054665,
1479299645716361353,
1644670951390466117,
1194419206633300117,
1666055474642121003,
1184290778445783608,
1165038260838994222,
1254534731140198720,
1402617923120029838,
1289187504793743843,
1668025867746611619,
1383200482544533946,
1159153057794220463,
1383454672362366089,
1273144719896891541,
1290310507761914343,
1152926111884645516,
1176004996945813696,
1234835052241006887,
1157438230241878017,
1211471558083481775,
1172351181042171927,
1220778142831345841,
1204550791150063918,
1181096385698211711,
1164019908999983288,
1667180165933080815,
1264531218552254490,
1172349123082654506,
1177148902201012618,
1193177585304401703,
1717639633137344873,
1691236094878074834,
1171879445826164422,
1224700099213398016,
1198253201935765704,
1562481411540269019,
1166532153611104316,
1200212073817338043,
1156701422898602034,
1479162924789784825,
1153564583975874677,
1203592708426864036,
1177529747604738254,
1480847170377943005,
1703634476963030359,
1519416029936904060,
1163628689498308675,
1455517022002974885,
1198253201930199041,
1522508735031949275,
1166522397324144656,
1201055946609270971,
1181080410572042299,
1647494963035975928,
1179469833167925398,
1518276592353695705,
1210636247140860042,
1719536640597223161,
1221681527620718672,
1480143620332676438,
1560511387476133796,
1198533644973782434,
1153296782441730086,
1540521279189303394]

def segment0_18 : List Nat := [
1169904494638198800,
1201055947682791675,
1194096225227747352,
1481965775354373459,
1206964701261939320,
1303004019932946594,
1183082689289408609,
1180506131563319301,
1209324332032978980,
1718978750080894385,
1209511100935565448,
1202180735497790895,
1309438841255490207,
1210066309375768093,
1172919079303360541,
1201055935034508715,
1313374555760341468,
1204229895329497699,
1181955838534455358,
1333426978459866391,
1157720598724984842,
1206125088471093332,
1186454210851360858,
1689706752528151611,
1287316808138199270,
1704346891016368749,
1309782989373886693,
1758959018313704987,
1218343480313958604,
1717849238173759195,
1153782716657136781,
1644111763476631795,
1313750721985400893,
1559934492008055397,
1255676845036109941,
1200008050825752641,
1179417066208334388,
1719256450991376345,
1203317692232073303,
1306353202614821057,
1267308037935665630,
1157481533227790866,
1267496326044779178,
1591779502296600791,
1152926109705765426,
1165880692887396544,
1180506142871491925,
1188768954283192356,
1562481411540268385,
1188962327808053402,
1223575868925392223,
1166526655537795115,
1521376808950591675,
1169622743038734368,
1205004136300447003,
1164270184422150455,
1560785158633059673,
1155272743471902820,
1203598499417949458,
1153778230559195282,
1559657062051692787,
1152926110477524994,
1169250563576442887,
1614267856869267045,
1197719530449884304,
1290587449051385877,
1482253961883811907,
1171813931871745177,
1290562774578267283,
1152970642611060803,
1381202953079370217,
1278821496988274688,
1483659214650868683,
1171813931877412886,
1484217556996940952]

def segment0_19 : List Nat := [
1231534047990751515,
1384293937845798044,
1152928244505891102,
1181949318606742326,
1290925540718837760,
1382896320489980011,
1180528111277240326,
1243274975335526416,
1152935731971371106,
1224699892552048961,
1388518535660310528,
1486194963896074719,
1181949298777191090,
1299851453444412577,
1152978633984974951,
1404875713538322954,
1304436682545733632,
1383175396761010607,
1183072999660582212,
1290844252847486117,
1152974222785142891,
1413935002223555050,
1321606931069968384,
1488728513027507199,
1202180037850100237,
1154610363314446623,
1152958827592327343,
1491073568208515078,
1171272013013082112,
1196562152006092063,
1202180037853507965,
1154610377005027588,
1153014908238606511,
1539951060759277574,
1347429512542969856,
1376425761988149855,
1206685080587006525,
1160521349399392926,
1153011734358446271,
1548982637946466331,
1496619840402731008,
1490141652579255695,
1206685080590349115,
1160521353389011723,
1152965417712259263,
1346391091876524177,
1556920494312722432,
1490705704024015551,
1211196789115523452,
1193735399870525699,
1153059701371420879,
1409369056750661777,
1301572388584034304,
1376148685158613951,
1224699891416436756,
1162210203282825343,
1153029339676967167,
1603661634714202145,
1345532925046820864,
1518320095444084057,
1206685083520491520,
1174425959299805217,
1378949566577197867,
1159485521401090112,
1763468770950807668,
1180023300307759275,
1202747350129778881,
1154179420726513976,
1185292367369008841,
1167006798988906501,
1167359332032000246,
1202759686859657529,
1519688720172367909,
1169248360405831734,
1479162926602200677]

def segment0_20 : List Nat := [
1235394018629808210,
1480005680252508227,
1195441545379196991,
1381765706941915219,
1160295792586821869,
1238215983387275502,
1162496329206898799,
1219073968426881195,
1235202152714055739,
1199089538631239751,
1184566898085011484,
1747131433690592979,
1748667695008231718,
1152929580354302131,
1160538852998967302,
1706590621055451327,
1196976671755677808,
1181353162196643845,
1201071387739091054,
1641843817001015411,
1176123333142532273,
1236808711013552423,
1235116873205702950,
1205005734212096234,
1431164470901473459,
1185953469444048516,
1206685083520491520,
1180043089735782430,
1648631132412625089,
1243560091630981330,
1428513681876567001,
1163998329735696398,
1202747333756072037,
1248905923019673963,
1747691272276473557,
1153584030626575019,
1172346098619282858,
1268610270091916467,
1234553928227767254,
1237092624413245742,
1176022658085704123,
1749664895832110261,
1537510630283035612,
1536298487331300696,
1539951063795318784,
1163999016063275038,
1203869442548097125,
1170753729176031388,
1201056063229247779,
1173000442759327785,
1560497431206954411,
1491830022511149102,
1220283394861736759,
1538073166577420360,
1154610357185500440,
1540513926205280431,
1171307607845367829,
1238215983387276575,
1172491645834235976,
1693659912301195441,
1171873992952025092,
1538825368872662291,
1163347349516664832,
1154364849121480946,
1170799635605565604,
1172092349888512291,
1171515003573612585,
1519402509592053021,
1235405081516712230,
1237931627410638558,
1163366521480169060,
1170654773986337212,
1333359475717800460,
1162223304711340194,
1613133600532816127]

def segment0_21 : List Nat := [
1167895135865974860,
1424012572291224355,
1171307607843713471,
1520249738262492447,
1182570465605464244,
1185574206730053027,
1191632635807404104,
1708301048831411343,
1279030197215887407,
1536572942362629073,
1194955217343901869,
1223594061819503754,
1255947188748759191,
1561907623740098285,
1169032448104910921,
1431323992795320371,
1250367441520070893,
1613700027530970057,
1168468948798296109,
1219914352113226542,
1279873660425920962,
1432457222767960337,
1268978599521367221,
1205560145619329092,
1171644277295525947,
1648331916551685405,
1224217557256077415,
1558907940385210547,
1622141802615342502,
1174413590201569310,
1378949566577197867,
1156882152705511580,
1223594081834578101,
1173569028028182679,
1561060386278413101,
1160252637018513463,
1181353158472012014,
1203330884771701180,
1560033438712628004,
1161747353665798960,
1381202961367131567,
1156917336913113140,
1559658549754839221,
1188123282957807679,
1205851537692173739,
1186985682519695403,
1622719815771000901,
1183939690623066556,
1314490825291440228,
1198564503073014013,
1206685083520491520,
1159226310557429793,
1380075397831771779,
1161408575758807093,
1211471553989047729,
1164799597525544978,
1222763332046853543,
1291506769214795789,
1158275590051291187,
1160815110935171117,
1185574192706462997,
1257497504842256456,
1171242496220276449,
1171892822805484193,
1478037494107936019,
1267805568862884524,
1207252808404387961,
1172386235700417005,
1641843846294286513,
1384862591667384645,
1539387502011801697,
1220812844159389739,
1749946227149731461,
1163915384373567543,
1172090120531533925]

def segment0_22 : List Nat := [
1176859728857968674,
1327184499803648235,
1167422349895184455,
1559371518685606054,
1170103861188096132,
1645255221780304114,
1219494806576509092,
1223869563621500991,
1558907940390191908,
1154610376246562998,
1224699894615355567,
1167895135865974860,
1521939687869252387,
1188205864060391454,
1185292367369008555,
1256885208803905541,
1520249738295886003,
1257647858057166871,
1220778175815567479,
1257924935398184120,
1202747350164887479,
1154179554273161669,
1382325415569827529,
1168548402628375311,
1176007473183302444,
1186710392335684795,
1457767115977687229,
1205084194579009701,
1559371530259957165,
1176296573786284109,
1200492085401342132,
1199203599447355524,
1721249050063890131,
1190496152303047094,
1199093330316833842,
1281004377664824121,
1641286022251110587,
1238621224934265171,
1644113448211294121,
1241706867247132940,
1744917498109691599,
1494213431757345553,
1221618581646320833,
1154891832164356278,
1562469730302957155,
1171307607845703710,
1535502775529878815,
1169621657021182779,
1561350289995588891,
1300513830196621417,
1560785072196473080,
1170190709150109739,
1234835052242710770,
1291496460876558591,
1185574196026236979,
1257497504842256456,
1158275610386450145,
1163915393584222253,
1408802054730080357,
1154336782533066799,
1554669656102867761,
1307231857029500956,
1520249740479038341,
1172442316674961504,
1186995530227032241,
1171591427872329955,
1519402498117936413,
1158282175276802125,
1168974856029884585,
1233443621573006526,
1405699920027382665,
1176847432164851859,
1534940088980136171,
1495006317848941375,
1556038980044330389]

def segment0_23 : List Nat := [
1372487802994721984,
1204166722115511490,
1613133572565770881,
1161465741267955745,
1522502575042160049,
1188123272358785089,
1560218706335143339,
1178834176394101260,
1559371532793460137,
1170654780512477245,
1167310560195522851,
1173195674778505270,
1648624469844369665,
1165589185713557844,
1181353161309549349,
1158002348628570222,
1203330896631976051,
1169618207977328668,
1172346098623976731,
1184279858559234195,
1163060240142242086,
1199376353611927674,
1496321547810690333,
1198564503073014010,
1224699918841573376,
1159213941459193886,
1521939687869253251,
1300513556375089219,
1560785072196473080,
1159451024034050540,
1762340259703849076,
1177830190331335027,
1224174132200132627,
1183890693367456319,
1211471553922322735,
1164799597525544978,
1519122376457393575,
1153584304686731313,
1154364823837070756,
1496051203964022847,
1521383588992524461,
1184279858559234195,
1163060240142242086,
1201909628402389112,
1281274665603749147,
1152932647917019380,
1159226310557429793,
1521939687869253251,
1164843440993407006,
1185574204347717031,
1166299612388003912,
1382886906106290384,
1300513556375089219,
1167310542545670392,
1168220729421730163,
1613700027530969897,
1256841090955104596,
1224174140521562291,
1163915393586868349,
1223374091630076005,
1268909744601714809,
1201625060730672772,
1201988107118563448,
1519402498417988891,
1170102886917095426,
1154364820397904114,
1184185225447632978,
1382660337203225102,
1613133600532815872,
1167895135865974860,
1167280659069440803,
1169302648225550577,
1382045920288949861,
1163915384370643054,
1221900055168557633]

def segment0_24 : List Nat := [
1161365756631418278,
1522502571485427121,
1158927106178150465,
1561350289993856351,
1201911140554485912,
1521383590737716507,
1153860281585815595,
1537137414680858867,
1346384081337004047,
1519122397746176179,
1156670152198021212,
1537704672503320825,
1164274511920140307,
1223295955353887946,
1243274974851502262,
1292287723234685026,
1158927106175005167,
1548982659002627423,
1206157322992742896,
1207252774128021995,
1180519042323378275,
1560218704019657803,
1176664505817448904,
1460018678694207666,
1190933272780365926,
1190673313271537721,
1192951912337666241,
1167308156658798645,
1195723089634545722,
1210635915724125531,
1187358009565098672,
1291715821396639917,
1228699509800161292,
1221320139050188833,
1223632416721424421,
1405428133808866679,
1166188287422566469,
1292832162249056464,
1234585745869844495,
1303549932859838947,
1267233608571383859,
1159700016743318040,
1253424977122951849,
1223033884035522757,
1288688312084746417,
1546996051507417977,
1237758248945664442,
1615419114013298886,
1388347642685329577,
1204167131630576847,
1202180037848736385,
1292284548751290395,
1553544305329996319,
1180800791771299863,
1462269241691964495,
1281373531779731505,
1203029847092498676,
1181706927127351310,
1163912293807756358,
1184581875123712678,
1550729652484744915,
1266649285720069319,
1162228672382591517,
1258008929516999136,
1202747341041080247,
1267038235980738691,
1302417367064269345,
1286936246599103302,
1200492084131045915,
1299039535915462788,
1284698484884341273,
1389486242946703766,
1651138124067303446,
1281007400526893745,
1551855957800956091]

def segment0_25 : List Nat := [
1176341741395555533,
1152932647917019386,
1162223304712056838,
1540513924309745919,
1281368446035423253,
1537137394514407668,
1159485108816343082,
1761763634574557300,
1172478451124015200,
1694206919404441777,
1195517890995720196,
1558848095163875581,
1173870707689070676,
1651444889861027615,
1168809586332954710,
1222457646406715102,
1153015582414958643,
1333359475818128596,
1160533354987126946,
1257371127794241727,
1212338774878941511,
1354190762132980419,
1167613386031640598,
1522502560681083687,
1158927106178150465,
1323824310009931103,
1281329964146570057,
1379511953556513012,
1154336782533066799,
1380638472473383729,
1163915384373567543,
1265246662759821413,
1213487349999915222,
1355035461974590161,
1315903287749107930,
1360387257916142031,
1245552409277092113,
1260467629463773569,
1316188060773900619,
1185574189182341585,
1214568176386589198,
1163393947138900697,
1499725549326397637,
1261871230580662277,
1308385646654238761,
1201056071400768091,
1156389021678940184,
1761219101440902493,
1228783480807969208,
1158917217835048993,
1153792665526816966,
1520249739369664755,
1179980980948398773,
1324385428326293697,
1240753861847880374,
1518562126426339205,
1155267244806205517,
1199089539772056852,
1167006798986289180,
1161674873478234358,
1241027505587703822,
1189552285065537249,
1340140105274577563,
1281077454362714713,
1390913556676899136,
1651711453816386083,
1215421943306866909,
1309739294097437069,
1222191428984492585,
1320155720626963162,
1391064319894593813,
1197141526051524662,
1286351165784920416,
1282158658828136595,
1317896843259843795]

def segment0_26 : List Nat := [
1198564503073039184,
1206685083520491520,
1174428158574719009,
1378949566577197867,
1161460243546640404,
1305796457512695217,
1159503264143045181,
1761219101440901236,
1206803422906368456,
1325504904706447425,
1165589193928298976,
1591216736487617317,
1164837256341114941,
1763468776959509927,
1180050795161670002,
1706590650987159745,
1273686434123289054,
1641843846294288265,
1158002348629561749,
1536572942362628211,
1165119280650465755,
1176341747012388269,
1300980848009597001,
1201056075659567172,
1168418778829795369,
1538825355989467950,
1235211910960820660,
1199731292007147591,
1299127897294540819,
1748261238124741145,
1156597723417632768,
1648624434612195575,
1342461444504588380,
1558808593980793449,
1219469653916196948,
1651711485423020095,
1255954339953561991,
1327750253412696317,
1287784721469780525,
1157480424220586594,
1310561997482193303,
1501144697234724375,
1152932647917019302,
1162223304712056838,
1522502556186505471,
1158927106178150465,
1185292367369008479,
1315630816351686661,
1223348536406626323,
1202185269353402489,
1206128555518636237,
1231183438654058670,
1305227251637966173,
1257647858057166871,
1722402105774794871,
1244437926096737105,
1761219120131047677,
1228776887882174904,
1221320139050188833,
1201143405369184293,
1706590621055453299,
1154179694741622853,
1536572937800865481,
1313961689301987395,
1537701324324655639,
1153010840063017366,
1203025977427391832,
1184567722249248818,
1721805826673002195,
1239473074303005032,
1152932647917019724,
1162223304712056838,
1192898107237396735,
1159495416435904542,
1762903347096223860]

def segment0_27 : List Nat := [
1172478451124015200,
1641843846294286513,
1158002348629561749,
1302417372698660979,
1153782704745639978,
1162228664698675443,
1288084813367627837,
1224157011742360085,
1258198726418387065,
1176038623486138091,
1187387278572499794,
1305227232847298733,
1158280957356855481,
1304109262020559017,
1174068830879756344,
1644381899992528670,
1178829505130623326,
1202461262156744105,
1159113967784968274,
1167280672860042883,
1165589185708573198,
1401265188288545360,
1493567540243768666,
1760427410673608022,
1494767793616979086,
1404875693628925640,
1301634781948547092,
1495535033921209279,
1277117604360998924,
1420089307270194043,
1392817764422922420,
1163912295719030918,
1340444800134901773,
1402901680902841271,
1163339810372665344,
1644669561483448562,
1286184445443544279,
1156900324292998066,
1281002728732926038,
1494409289258598587,
1223384120985744214,
1202180037848736385,
1170949028990414881,
1409369076043879713,
1156393693965848596,
1185574197671228765,
1318564239720058976,
1667180164859703478,
1170435011615297744,
1492702299129540793,
1194597463277990003,
1423446533315532911,
1301957494514913623,
1202747335634203839,
1216549143790260228,
1536572943974150265,
1186710392333742147,
1521383592080011453,
1201981378737254498,
1408802064629298459,
1195785623801942332,
1189553814358091099,
1156862640686579828,
1401489954144555187,
1155262708934464079,
1170670580035671320,
1238225200038515123,
1406001803765494661,
1152983630408405029,
1222167789014029656,
1220293120534351885,
1537471861625301062,
1762108557618324828,
1641694024068425656,
1540513921932534576]

def segment0_28 : List Nat := [
1184459140464242709,
1460018699918841555,
1181648996633145580,
1648624437664207946,
1212125327519367266,
1536853402587625541,
1235686418534404333,
1502526580446287936,
1220273350518259960,
1560642568224155718,
1641697323677837432,
1562469750469156864,
1194960715187253421,
1223861331862496394,
1255957977220464723,
1644669588259923693,
1219494806578041069,
1537433111201212479,
1154610357187645690,
1206685084862779567,
1167954234116026375,
1381202946938848035,
1158641096470958144,
1176342705895200097,
1168124659002167369,
1185292367369007913,
1165589185708625925,
1219914349427258149,
1235128348309733552,
1561346578034366535,
1159688655654211650,
1561907622632994139,
1179951074221871116,
1204190390489063617,
1168829449918869667,
1560785139875964707,
1185374081224110183,
1763468770950808647,
1191631944258376050,
1405428145621374095,
1291824532880585077,
1494949986914740145,
1240753861850099811,
1641843846261684101,
1203676268144701455,
1203390830518637699,
1155262708934464079,
1170670580035671320,
1212096746682716473,
1222446721373415493,
1165963086907412530,
1645244676275589284,
1219494806576509092,
1651711485423020095,
1180523444493341023,
1404297302107038795,
1181711874966409532,
1189553810870436930,
1537501883910873467,
1154610357187645690,
1224699894615355567,
1174425959305588758,
1378949566577197867,
1161460243546640404,
1561907625115907505,
1170385469978300428,
1461144531155407033,
1276506681496780823,
1709423512764418161,
1240753861850099811,
1185292367369009029,
1393676274596253701,
1167280659069440083,
1177746897520312496,
1205560145619329043]

def segment0_29 : List Nat := [
1173000442761859117,
1219914349427258795,
1276787193243714779,
1559657060742878933,
1164274511928103103,
1648620451917930664,
1185999559538479117,
1203029847090144679,
1185718298655543310,
1461988068151972931,
1176324679968477535,
1518351771600250136,
1521939687869251584,
1199377865759182970,
1520821274795189533,
1185661937363722342,
1503077340694036660,
1762108555168851287,
1641694024068425656,
1613133572570424112,
1167895135865974860,
1521939687869252387,
1158286573272981555,
1648624434377834665,
1177746897525379181,
1379511988753604627,
1202516970667586129,
1201056075743457348,
1160256004505186345,
1521376806534623470,
1178062112996749604,
1645244675201810596,
1206803279964229646,
1747131416543971393,
1180651742552170598,
1187567077008789692,
1202180037848736385,
1182212426205753371,
1562469750469157006,
1157238118895980564,
1211471551371949395,
1172351181042171927,
1225265524662206641,
1255216286954360837,
1706590636322731905,
1194715665915392162,
1762903379108374639,
1198814639954813516,
1519690495738459871,
1235519224212525149,
1223375827472599107,
1258197889571606853,
1561350308750788331,
1187387278570627248,
1665774069305802925,
1173850505392541974,
1221331196945303250,
1170185280898609236,
1537979297006888357,
1156597585135239285,
1402370471177962173,
1223351972585325436,
1409369069066321920,
1249485085661929477,
1187015302627771265,
1277114302183575779,
1406568131747095419,
1288654431742034362,
1504766122978365688,
1172074106597871698,
1329731223409090810,
1224699894346833920,
1155006385181421595,
1522502557795423843,
1158927106178150465]

def segment0_30 : List Nat := [
1404875709714859359,
1154412525371580520,
1706590621055590514,
1205682602106499184,
1423446550025777409,
1301957494514913623,
1202749122340598975,
1174689018201018372,
1405987093872170263,
1156905241543725212,
1460018695845568693,
1285872045659762985,
1520249731418919867,
1157187680510645471,
1167280667223143763,
1269001689774969073,
1614267856870682926,
1155779616548733038,
1176566574304379516,
1172636641865863425,
1167887786251231421,
1180596008891503018,
1520821276676006987,
1195771470911361295,
1460862166048220507,
1185300343682056200,
1163912294309400760,
1268046907129958535,
1407676012421284727,
1350296148941427356,
1419537204220276980,
1164274511925039141,
1170670581344051368,
1275483999922262029,
1667180150264832953,
1174092883297001945,
1159153056251373350,
1383459895871709270,
1492747566542778517,
1393384505758930145,
1172074106597872868,
1329731223409090810,
1409369064769654784,
1233142493815599181,
1329406933564244867,
1166776111311860009,
1518562114313631001,
1297607476741341516,
1211751014928490617,
1394502833872113891,
1210635902121813087,
1165381592639590551,
1408802068356248189,
1190963919901655155,
1407676015627350073,
1394992804912730252,
1464292011469292631,
1238221906033262794,
1203316953894506520,
1330824825497690180,
1158594917245649524,
1563032630327334241,
1155455125617831967,
1559658552707048051,
1156399054451093801,
1333355441450820957,
1505422115834507279,
1210635902117413681,
1195749476112781463,
1330251451473581403,
1167012230122848267,
1536853397150745945,
1182493007901499394,
1172074124999143668,
1329731223409090810]

def segment0_31 : List Nat := [
1202180048569044992,
1184737936886460443,
1333355427828766683,
1192609822538420238,
1329406951784136713,
1158280957623021853,
1456643313020326057,
1165350109339676683,
1176295954991616204,
1172636641865863425,
1382617184475652285,
1180580477518008746,
1757827599776674891,
1179669461505700371,
1211751014928490673,
1189914092358594698,
1463395239478450051,
1248195773967560818,
1648045077631096797,
1350918468043825254,
1190673335718215810,
1243118774002614387,
1163912322260185095,
1177189038260719751,
1407676027183404778,
1281004377658573501,
1690838562478420155,
1175573851962773808,
1647492928061360085,
1179518074226536606,
1395841727377815513,
1518365656390656085,
1521939687869251584,
1199377864920322073,
1252282743070057757,
1330857671496548434,
1155006385180639860,
1331678535223678563,
1169361750106255417,
1154338088522856037,
1155779341639446539,
1519969568977674741,
1170935913655009442,
1333355439169213729,
1157712434850508867,
1201625060731130493,
1201988107118563448,
1410206422045590811,
1404077049579185010,
1524530618488636316,
1202180037853454586,
1182258626179362849,
1526465003121000590,
1194597465203351557,
1414498020493924463,
1154179834546163807,
1411120454123292361,
1392817764422922420,
1165038260838994054,
1350298637589508505,
1221072755429913474,
1199087407656370461,
1209538797568067283,
1266446427185344586,
1525041281406121255,
1280722829036134486,
1422091458704511681,
1525656786563212156,
1559951524993069960,
1301552318319166754,
1562469750469157823,
1158334893164524020,
1456643334563258537,
1154394514515480619,
1225273427133591666]

def segment0_32 : List Nat := [
1265925120023851146,
1667180164859577281,
1193462846583939205,
1156034222143832228,
1507922135895634322,
1221688138828202899,
1170156569909735427,
1560497424296678821,
1156597585839883104,
1198532961973322264,
1613133572567679608,
1166813216255766609,
1523073341802919193,
1160815125933306153,
1519436376951833877,
1181363123367075917,
1168974856269529125,
1233535842705174539,
1329406933564154761,
1157720598724984842,
1176295956990918740,
1159964643838759169,
1525891521034166445,
1186480613578297770,
1422314787656758331,
1351461077250519158,
1749748044285018929,
1641697615265663038,
1204719291241619697,
1201456223452356700,
1748261250674796255,
1747541689088549729,
1220876303293171826,
1538641901481452964,
1153015124799636908,
1158650991505772574,
1560838279996200289,
1153782698856816642,
1537979295648076019,
1241040078148108328,
1748818490905249505,
1382946842081505573,
1749118925864063155,
1561656866324850090,
1154610357185766748,
1211196792314638511,
1258508645823410209,
1203869461071234433,
1185668607399055443,
1546722269890520131,
1246404393253023759,
1187015300512502000,
1158001319228411999,
1292832164530598097,
1240873713552625668,
1706590636322731909,
1394562899379966380,
1761763664239666271,
1206803279970652501,
1749735489508657217,
1509672074989191863,
1210679059744682073,
1269246194339467652,
1460862157225047421,
1253693465545113715,
1159700001913037289,
1237440084543557989,
1546996042635269491,
1192341612853494620,
1435593591917405033,
1435030916442416138,
1160802825786024936,
1433029994674180274,
1509833912124850265,
1443209427374392325]

def segment0_33 : List Nat := [
1351713365658845781,
1518317122958094596,
1253759519511504585,
1429961607712957398,
1431650876465382104,
1431044632067236574,
1519146574722679516,
1153015123558114646,
1193748502103650310,
1258497098502144207,
1212643337670439238,
1540513933789311687,
1160873114034630677,
1428513681876566194,
1177999376588288186,
1375053846423347364,
1208720969959559659,
1158306094453314261,
1154073041847472324,
1211555714160971952,
1352213829454868575,
1187578388024045695,
1511288700310917449,
1432513786183393681,
1512718083246134524,
1260467640339526641,
1222191428984955097,
1197417313617949402,
1222456411301994714,
1184191482326462682,
1246660443478298867,
1175745170685870159,
1352492562934452726,
1373928169588273951,
1397296428305805912,
1377306071138075659,
1322438512117985881,
1372239594572370941,
1236809990142304859,
1212337738767859728,
1397874219870531967,
1537137403644130051,
1219079669682634752,
1443745023520456767,
1323228583534093005,
1226727953647698137,
1323779916806787678,
1437815975485809657,
1399229986513109711,
1170380799316131868,
1429354550392693750,
1357902924396126934,
1264999002047177096,
1359029088713212872,
1519146574725038476,
1258497098502144000,
1212643337670439238,
1425138399115555527,
1321591749771801022,
1376180381618172927,
1268326591273574428,
1261871230580663251,
1351926450190172249,
1429073677162296085,
1302692928206753990,
1352500748303663123,
1213465087119413544,
1260467639530816209,
1246156662204326105,
1228950675808690334,
1221327558219010396,
1229795167630233825,
1397015228173586781,
1378443171579626511,
1280173424200848640]

def segment0_34 : List Nat := [
1441482919408399329,
1230717402623317249,
1430484087596867978,
1282133503907569941,
1215159086745964810,
1353068707009859936,
1377306075400127259,
1294809848128656643,
1444870789813085165,
1398673496093144324,
1157445584821506310,
1255379156071387742,
1596332914518651091,
1514952418884792924,
1375336025054119459,
1321258258694947425,
1595770088582402307,
1185340764023067912,
1555435485602070758,
1385794713973425474,
1533845820265809311,
1386644499107590229,
1556883316739839309,
1179754756177571874,
1536053618808463537,
1338506162095133501,
1217151473003267474,
1242499703308219659,
1425410042025075678,
1331989909029225160,
1519146574725038476,
1555525005588325718,
1175720988259090594,
1353064793573773951,
1158927106175676627,
1155464471829923167,
1205276196490916049,
1234835062676034259,
1178070986777120782,
1357004469532799140,
1162540379212427796,
1333355440175677611,
1179191252245360655,
1167849440665780408,
1251440292046016647,
1358131818788667441,
1176071247339819330,
1330532977386406183,
1252631203046846661,
1331377332036235623,
1284947150505550285,
1439779210436120651,
1218855581756141801,
1164198785306304822,
1295926675481211074,
1355879739435066359,
1219117468359058131,
1538263500228239529,
1152929276233650419,
1256264065111622996,
1260776590033231909,
1252865603401642001,
1322112852177523040,
1204167133023425392,
1171217388631720098,
1622141824640746783,
1167895135865974860,
1562469750469157667,
1175815467358883860,
1561907623740097151,
1206132026806387224,
1205560165751947755,
1176946590784925864,
1290026585693503723,
1171588670421299251]

def segment0_35 : List Nat := [
1518562125453399325,
1178062112993407053,
1382946830547009700,
1196852701359542413,
1234835062676033541,
1305861717997867022,
1379511953556325781,
1306143329730458478,
1536572939410322839,
1178259958766252608,
1354753775269646421,
1169032448104910921,
1332222239664103475,
1230113617579200711,
1380638483580551545,
1160295792582103386,
1182491703299436782,
1207836548197970030,
1242732585928635103,
1153584043833356673,
1221320134200038818,
1164274511925039141,
1167857824441770152,
1251440292046041323,
1263556291845038129,
1176070146786955483,
1330532977386406183,
1252631203046846661,
1699877235054166375,
1357315906016026735,
1209781445084370635,
1195992337880216279,
1241602151006834761,
1295369149790204319,
1165038260856070278,
1295926675481850025,
1434446167431521271,
1357849108152549760,
1742661779507220713,
1359364926773031643,
1516637713651853067,
1431603601227812948,
1353398213546664670,
1519146574725038456,
1555525005588325718,
1215408959975293090,
1359256348398784909,
1222534692889022809,
1258805040358813881,
1758211870485693388,
1539109936952599829,
1152964671042102678,
1237151729616064735,
1431885404612751679,
1183911175179333827,
1154339602715230511,
1164478129156272191,
1560534792339656891,
1231473296737677603,
1191796736071759639,
1215140463615755532,
1746008554789785837,
1232138510130802846,
1304115653940492051,
1538641888865304822,
1153015124799636908,
1161460243546640404,
1538264208108549553,
1153578187932471388,
1221608618529543586,
1357902909031899139,
1640559738968334728,
1426541032442200303,
1357339826232738508,
1172436071122231926]

def segment0_36 : List Nat := [
1152964671042102678,
1261296589929443409,
1181353162667373551,
1221088961061843267,
1155464471829922191,
1155455125613129937,
1555186564038976115,
1215501524238078075,
1359256348398784909,
1161127847251530073,
1241602135134146762,
1295369149790204319,
1165038260856070278,
1295926675481850025,
1434446167431521271,
1357849108152549760,
1742661779507220713,
1359364926773031643,
1517482138581985035,
1198532961973723218,
1521939665843077752,
1174428158579052608,
1378949566577197867,
1158650991505772574,
1224195169922930017,
1164837118535954741,
1561907623740097959,
1159688655649128984,
1561346578034365787,
1171588670421299251,
1518562125453399325,
1160892139414057037,
1559658552707047602,
1231573630673969689,
1253995348764256023,
1208439631700447409,
1262994998639506135,
1206239512407208018,
1219073988828496363,
1178006250454282532,
1154339613439348900,
1165589193155555391,
1555749602344756005,
1173518453363429649,
1167280661754905389,
1168170153961558290,
1382045931479081769,
1183890693367455770,
1560785139881005359,
1184298761135608532,
1642456403639542058,
1357570581989990861,
1221320131366180615,
1153015307317522937,
1167857823133107544,
1214591534952083691,
1176654342180315865,
1197129366174945350,
1643543282041587619,
1325027171071128162,
1210073659728086811,
1704747451501332434,
1479007387167008124,
1404077072043500408,
1290940596059645300,
1184728185067496314,
1549545524902811611,
1192952463558701432,
1647492899573100597,
1179413762254737866,
1211491560702330841,
1203313844293697623,
1292832164530675905,
1191545223545942115,
1460862146635883663]

def segment0_37 : List Nat := [
1292816222941356181,
1208396610055405702,
1242996180458595138,
1402617938620628999,
1192107212032881138,
1208674249390925176,
1387955930494231097,
1223301671438009965,
1152964671042101430,
1243365064460865600,
1332789608433348706,
1184824871592923511,
1526465003121002459,
1172919079183598104,
1521376808145683883,
1198051715686510626,
1291138728080946475,
1277146321385082923,
1546722269890519931,
1157187680511037489,
1518562125621699923,
1174628550727053602,
1537701324593833239,
1160814075447427080,
1154339602765504690,
1176379933166153844,
1224195157373523365,
1239977195145253135,
1641317115431274599,
1202759686853452313,
1403185911135612965,
1183364164270715053,
1201625060734990295,
1281569659393134712,
1525900252435492915,
1269246194345267539,
1703215905935394173,
1169290828308992229,
1643543275968165477,
1175552136132927498,
1209781476372363221,
1240253997144315152,
1545307192639690105,
1203318999489445987,
1719536614592128761,
1193310418145267915,
1208674581512652072,
1359011631397875852,
1356196477719175522,
1259053036785894102,
1256264065111621745,
1222470710424609014,
1518581689954439386,
1264435914617958639,
1199933463819137271,
1159113976950670682,
1539951068123788931,
1212643337674559508,
1202180049710428871,
1182209129549918235,
1439779210470629518,
1218574106778439833,
1538263499338232123,
1153015445810286605,
1157732902830757204,
1518005820167958826,
1253995348764255508,
1181371577640456333,
1613700028067713061,
1197679670425186433,
1168974867573006357,
1214632218597429632,
1154338094494630617,
1208091907191550138,
1259056411926430405]

def segment0_38 : List Nat := [
1244145583764852950,
1262995000250880983,
1282970163133960231,
1359819019482243181,
1261311297173975363,
1240194840883778543,
1295913750968689146,
1215717047998161911,
1213488106266489050,
1207255111613935730,
1185141801704296466,
1648045093553285039,
1168805810251051120,
1668308127424227107,
1203322500563419211,
1539199321139126457,
1159113964633161890,
1332789608433350275,
1167895135865974860,
1206685083520492323,
1181360237165998225,
1613700028067713061,
1177734389820313734,
1380638485123354643,
1187586288919957577,
1264682348952220289,
1250080746289745937,
1209781453404021725,
1168458635136660755,
1202749105747546928,
1154061767187107970,
1706590650080179913,
1184567581780898074,
1667180165061523155,
1174157954672357450,
1176015168804451620,
1223301934217076903,
1152964671042102694,
1158663360609792022,
1381202956468180321,
1190975809095102516,
1163343034596843577,
1190751646242779193,
1158275581360730117,
1173524772872671277,
1200492086290621229,
1159776617205436456,
1536572951690790235,
1181086113651110066,
1221041014475588951,
1518938138298241027,
1206125088471093332,
1186434414373949661,
1690838555432465467,
1231868847303979087,
1408802064629299259,
1186201321703330673,
1643543276135957643,
1232140703597007553,
1219914349427259155,
1184006289106554919,
1236808706048799023,
1185099888359682660,
1359592186673685350,
1431078997512332144,
1398439716877058780,
1429961613317587938,
1352272045810721496,
1429379151192425416,
1354190750207091414,
1278226457456046292,
1426264440757281735,
1214068721000976599,
1215423946625389262,
1259053036786999746]

def segment0_39 : List Nat := [
1360387258722300017,
1280220705479652629,
1450491218174768097,
1268667252948705526,
1216624394480088026,
1519970446421828043,
1174629648225493005,
1294807111158575842,
1244772168929223661,
1320698672907994396,
1433311624507630567,
1401763262932001651,
1210068835389235458,
1202180037848756403,
1182209129549918235,
1207255111613935758,
1189914092354998290,
1722364794386196355,
1232698977828073604,
1666055503043856107,
1224225315970248790,
1203365466407846932,
1333125553326465209,
1622141802614571640,
1174357515948142599,
1378949566577197867,
1211818160601206925,
1167280646050435379,
1193003584693096506,
1429073677160935477,
1261011814941806790,
1358131828721198057,
1205343133521432710,
1158275586997654227,
1208145919979835760,
1380638487876051653,
1173536047731871960,
1429633683854025517,
1178297614688153797,
1332222234633404501,
1521440218474729671,
1331377344707945325,
1218510193269973021,
1185322960875548987,
1160295792581480453,
1181353161360040174,
1521942697248985311,
1431885415250146161,
1522285881024835883,
1397894968219967823,
1295645145324224778,
1448539242158383996,
1435031878481413152,
1152990240764429332,
1321034029796848212,
1226153531987669988,
1176656122393666420,
1203336879103820820,
1330857673155223737,
1155006385180639860,
1259623071489529443,
1212901175042994503,
1351938824880341707,
1167895135865974860,
1424012572291224355,
1192679786401280447,
1239348701523423241,
1169250558905831525,
1167849464036595301,
1208720969959559327,
1168974861936054997,
1214632218597429632,
1154338094494630617,
1155504466703495578,
1158275582972211827]

def segment0_40 : List Nat := [
1208145919979835760,
1425694540237537989,
1230094648839671862,
1381765693520052601,
1293685179665928406,
1429633677580369967,
1221644761101594821,
1332222239664103815,
1155804223727587527,
1173479695375782522,
1218513084688413058,
1439779226040004923,
1154378429841805641,
1260467639530816305,
1279359707729682649,
1215423932934697934,
1250893358311596058,
1216270075063427233,
1215697365735248249,
1229795167563473001,
1316207860993560925,
1360387260031160785,
1221110960368710211,
1431885415250145679,
1402377540946096427,
1436966537689579967,
1230681247034905297,
1240194839993082250,
1222456411305124251,
1227825392901923034,
1252006130835116446,
1228672771241549905,
1317052011078013431,
1282158656914850253,
1294854651665036002,
1449375695110513645,
1360954746577073017,
1156034222261674114,
1403503719404351962,
1280751421215773107,
1403726233254585060,
1227554021837357497,
1404348556701258262,
1275706046645928375,
1355585427000541793,
1745832493058027876,
1163899033632253638,
1238216011608891493,
1325204670627557987,
1205006698601566347,
1200785036396884050,
1329731223414268154,
1613133600532815872,
1174413590201569310,
1378949566577197867,
1181394390367449201,
1613700028067713061,
1170697515402547334,
1379511953554506019,
1156073599513301046,
1399302480290194039,
1165119143416606791,
1333355440209184173,
1176296366139584527,
1560785072201811365,
1181168095802515993,
1171242464796119288,
1523655466167701773,
1280469681395204969,
1524258825794114854,
1641317115297194237,
1242831941683024190,
1718411226088015581,
1172636641865844008,
1690838537178304701]

def segment0_41 : List Nat := [
1361920733969264797,
1643543276135958589,
1232153894871724311,
1220218521779549971,
1246427272893886490,
1655405398519206128,
1161222612698575311,
1331940280429355643,
1220293325602664492,
1431046969099985658,
1262183564915032796,
1168711053555369576,
1352272040172528594,
1426541032442200436,
1262746652340896460,
1522870485547935016,
1258497098502144000,
1212643337670439238,
1425138399115555527,
1326376824375882174,
1527027869289652991,
1260743051829244285,
1203592710088466449,
1326923971697938697,
1373358538241139093,
1327206136000450783,
1431885404612751775,
1325774563441504451,
1362671641501274353,
1283584671117578987,
1355879743963304279,
1214027830933656000,
1197417313416778446,
1250893358311530714,
1216270075063427233,
1251175039464006019,
1274851647409799569,
1229542018247946749,
1369418449128178401,
1252572867358429894,
1263841628668051504,
1207530333389299958,
1430484078957260843,
1293111027999285525,
1366603762543507051,
1282171798694032111,
1175180913988460810,
1328285714937139660,
1250621916027748765,
1353384268930142833,
1248088715829224205,
1270586990805262963,
1155264223814041614,
1525604483487281392,
1207836616433350264,
1329998066539705006,
1366041430730433267,
1526247830684980525,
1366885993149858643,
1526453652746232560,
1168464478424428602,
1331687329337479762,
1271174552060769901,
1290090805258024240,
1617165138548428948,
1527566844029485411,
1393111195681580659,
1407434066179347765,
1170153673210422104,
1355415697293874487,
1530189920282579714,
1359029085808817573,
1394438512153694604,
1622141802617382186,
1193747402245681159]

def segment0_42 : List Nat := [
1192898102403666127,
1289770786919592322,
1363227087741751723,
1168968122596176510,
1614267883712651315,
1256224266836463758,
1262432118983386069,
1214632218600051146,
1168974862003061465,
1205343133521432710,
1158275582972211923,
1236286823114494320,
1353628022667059573,
1213224019446698258,
1429633678217122509,
1158296402576371909,
1166185210414719145,
1179669483880390717,
1225273427670147249,
1232429597797945348,
1648045095834437607,
1168804158987219227,
1666055503111087907,
1431032735665999947,
1176015189994685148,
1525125593831940263,
1152932661427553708,
1161478110376898582,
1540513946337932721,
1212643337674551317,
1202180049710428871,
1182212426205819025,
1167280646050435214,
1193003584693096506,
1357004469531439157,
1205276196123545819,
1352500732431270611,
1208421350476910808,
1538263499338232535,
1163989397802397711,
1559744942384623717,
1156597585844797442,
1537704670541504761,
1163429812112879970,
1252865600029978866,
1214050987515179395,
1202749105748406992,
1154065068557406226,
1722364793648068297,
1232699802798977172,
1667180164658382571,
1174157404715249750,
1561154253275210367,
1536389814274409818,
1539951063795318784,
1163436066109853726,
1537416347036931413,
1178834246578110466,
1558814215991513334,
1561119184950468793,
1560028628418471258,
1159113964633161890,
1332789608433350275,
1167895135865974860,
1211196792046117667,
1157153389169078305,
1538263499338233171,
1168968122595484287,
1154338115364823091,
1165589185707847689,
1381765690767401765,
1215453000687382539,
1359256348398784909,
1161127847251530073,
1382325401347674314]

def segment0_43 : List Nat := [
1179669461501935671,
1225273427670147249,
1232429597797945348,
1648045095834437607,
1168804158987219227,
1666055503111087907,
1199933463823913035,
1559951503652528362,
1159113964633161890,
1381202960830199427,
1181405659886940212,
1613700028067713061,
1177711300982100102,
1380638485123354643,
1158289802789048393,
1394770792415396009,
1198051715691753543,
1539387496641770795,
1191010995566620687,
1203397762160386105,
1530959039169179732,
1219646263994191956,
1252919546529960026,
1641286050100852013,
1234047668947497240,
1422314788196127629,
1228504344354664566,
1643554049358567131,
1232071911646785815,
1531248341432772371,
1438406544946069767,
1278529720417239482,
1440911568752583104,
1323779916806787678,
1437815969848742905,
1404859486045946750,
1447913075220742172,
1446808330545496520,
1262183564920775108,
1329174471905132723,
1257678862825570690,
1426541032441545672,
1333076972232557356,
1332789581005144696,
1244708122305999176,
1353064793573773683,
1167613936169398483,
1425138400725521191,
1192676210438320574,
1239348701523423241,
1181374055819964916,
1357567366905741349,
1215435822848241675,
1359256348398784909,
1161127847251530073,
1174058654803529930,
1269755270486503887,
1261311996446348267,
1279078438072553687,
1355035456421798865,
1246156662204719159,
1219914339495813278,
1260456015385649602,
1184754087993749615,
1282970163133960231,
1265816957947228269,
1296224232041878389,
1283284219766833503,
1207836548201050848,
1242732585928635103,
1280178926554902913,
1441482919408399329,
1222191428986344161,
1240194844288725722,
1282133503907569941]

def segment0_44 : List Nat := [
1164198785306304778,
1252006130835116446,
1174629648225493073,
1295642995810545858,
1282721539794890983,
1360681589458448800,
1440348841816589339,
1295941250423313272,
1189564040944948215,
1286341403508531618,
1275424296774516883,
1361244195848467017,
1277113200959451286,
1261076630106830144,
1218555205333639224,
1358823692141638361,
1660471288842274535,
1176096885596811998,
1329731223409090810,
1613133600532815872,
1161455846238064704,
1540513946337932721,
1167613936172134421,
1199708692778537767,
1158289802785869925,
1172098659630874793,
1171598566222442537,
1538825349813642525,
1165041079113855035,
1560218705160357293,
1157187680511037489,
1260182252944635219,
1249804766757572822,
1259056400819262413,
1250367441514303704,
1613700027530970057,
1165636603957694760,
1154338104091804453,
1155481378449666111,
1428513693922730611,
1181988676965209409,
1640767416458138903,
1178062112996029141,
1158866223367307428,
1222002389252001806,
1429073688972255621,
1357653113716355188,
1221608638662059783,
1163338351001939971,
1447124504242578773,
1240477266477408256,
1263556289831030837,
1361562156439277787,
1176657916669198793,
1215140463616118809,
1641286050100850925,
1231868847301374050,
1463113967773730875,
1180912257839460510,
1185300090845237440,
1160295997898682724,
1382725023806223151,
1690123383098998963,
1536389814274073944,
1539951063795318784,
1182487720288538863,
1560522651271882147,
1181085908818288640,
1718135573945831672,
1757585018604839115,
1314000678061523596,
1457596620999213612,
1308897814610035196,
1204244241444742490,
1154748551230652578]

def segment0_45 : List Nat := [
1192898101329899695,
1388555596413989554,
1337380325505122783,
1195236828748877843,
1286116832709993527,
1390243896589185066,
1293470449585418791,
1197406989389214534,
1307509267990640335,
1178610702385108297,
1644188398845450195,
1248198313484570704,
1187578415923163344,
1534333363912642765,
1288357501176431105,
1189914092358594698,
1463395216561760131,
1190150008490094706,
1644666003856451295,
1292940119456096959,
1154913850261545094,
1207530333386354928,
1306946415528030251,
1343800250668168525,
1294596887241093591,
1536046892738716190,
1293752596744008248,
1536575622909031308,
1160333587740131386,
1537430145376761173,
1335692707324493943,
1538586569733641560,
1558870302141670747,
1717574273117029746,
1291526376284373900,
1561656866861916648,
1161365761995531146,
1718975472483825073,
1258537230140371469,
1560218705732273537,
1178879267649843451,
1203592728357643689,
1247617016798482697,
1719262110648959461,
1224987417493963090,
1289731415307334129,
1233144629083775178,
1207836616195477512,
1192142534178476333,
1705876213543441759,
1690107459579561890,
1547649067998590662,
1290879038237352506,
1152932640216555994,
1158927106173182273,
1167308166959404383,
1165589199482687542,
1757269861765575461,
1186283234016022732,
1210635915992630411,
1269183659985392526,
1314269288143922557,
1186428917353992719,
1291715820861850683,
1164192117587563062,
1561907608910959961,
1164805786477907980,
1536572950550091175,
1234271692153303330,
1718411207633921757,
1176661272394675089,
1221082364829242787,
1241665496289923620,
1222258596885411535,
1181148651054927885]

def segment0_46 : List Nat := [
1536853392403027287,
1210916620576227465,
1719536640597194489,
1223334301131427920,
1152964671042101430,
1175833334182715713,
1521939687869252223,
1164837943267168276,
1333355439068485031,
1156388472057311247,
1201056063229625693,
1206152928281997353,
1520813362128470507,
1539424798555615256,
1547842463765635643,
1158280951820365895,
1538263497123975337,
1187267109817118731,
1210635903912345773,
1281556889885200535,
1296254947920404531,
1175289355170984055,
1692527071493174983,
1180545443870986767,
1703788339176604747,
1165441441203892381,
1757827595752759933,
1168176473291788606,
1646928533018354473,
1155592701199011974,
1209781453404021363,
1181988676965209439,
1463147703902262551,
1160815999760547848,
1718186000654016690,
1256906443994632197,
1221608618648139170,
1152938203495624804,
1199933483800221012,
1152964671042101430,
1162223304712056838,
1200492083723796735,
1244418062666797096,
1538834167381872893,
1187642364530020473,
1382617203098055297,
1157714413317767521,
1207255111613935700,
1172636641866551483,
1694206916214931645,
1257778563784568946,
1561917381906884727,
1168805811777826948,
1665774096853853987,
1199095703459930186,
1410233569275887859,
1329731223409090727,
1613133574210588672,
1186997167414833233,
1333355427828764741,
1540274434735231077,
1167308136660004946,
1155848749133058092,
1540794641073857138,
1329731223409090642,
1206685083520491520,
1333436644418646049,
1199990636477387002,
1160892147685224525,
1559658552707047602,
1167287999910916212,
1561350289994569047,
1187642364535353496,
1382617203098055297,
1154345377737458017]

def segment0_47 : List Nat := [
1202749105244278898,
1159976043068264578,
1219646264262811821,
1180919543513255940,
1708301078594266191,
1231320469488480427,
1561917377309189469,
1181752148325864119,
1651439418755974214,
1185436334388371993,
1749461642393862328,
1204178758363939362,
1175720988259090594,
1536572939410322047,
1333446402471202865,
1172351597302534394,
1236619286753423512,
1519688693466079867,
1160892147685486643,
1154339602765504690,
1540837109782958163,
1206128524445327442,
1205088731804782767,
1222201261923943853,
1156020274943451146,
1559470762258355091,
1153015124828595544,
1161460243546640404,
1561907625115907505,
1164473730258554892,
1561346597898518715,
1163435172269735936,
1364872372322472178,
1330824823823409220,
1170385467137327732,
1333355435545538745,
1154372591003304112,
1207255110053335154,
1180581851569049670,
1172442661731591243,
1536303002750911908,
1560785139875962880,
1181162888435307006,
1176013931853690211,
1155006385180639542,
1380075397831771747,
1211750395583541301,
1158275577334174003,
1173524772872671277,
1185322945271665453,
1218842793054810345,
1182215462965178686,
1203400362058244122,
1330824823819968679,
1155006385180639860,
1521939687869253219,
1158407725930508369,
1520253862605389993,
1168968123685757347,
1154338115364823091,
1227796669402656777,
1204998646492344631,
1187618176504000615,
1518562126426337921,
1176358902569848846,
1201056063230514597,
1171588670416465961,
1199089538631238941,
1541092541889930132,
1331940287643242699,
1159964151746707500,
1224140861638729901,
1248460751337124107,
1706035589042022261,
1228504756741877917]

def segment0_48 : List Nat := [
1463113967605937883,
1183441547571294366,
1206971537002137559,
1203443584452079707,
1411603020554610425,
1330824823819968679,
1171307607839736436,
1204998638961046815,
1158358796894040167,
1203400380210663593,
1162496335150141468,
1520813356754309291,
1210123940778856514,
1159113957165047987,
1381202960830199427,
1154665537099427892,
1211196792314638511,
1211750395580833896,
1158275577334174003,
1173524772872671277,
1240478502433391405,
1218808299701702809,
1220209350230061374,
1154384955509501978,
1207255111613935730,
1185129017750917138,
1722364794453501871,
1232699803317383280,
1667180165933082347,
1203357409908781142,
1152964671042101330,
1175833334189142038,
1380075397831770751,
1199658864718524469,
1613700028067713061,
1170697515402547334,
1379511953554506019,
1156073599513301046,
1204998640855491191,
1156906205533466739,
1172113567093571765,
1176859728857968674,
1331660111092469995,
1159964151748476938,
1219646264262811821,
1218017748583215183,
1746008554789787559,
1197515157505630310,
1663817763292329679,
1253134501244121369,
1382325411039432943,
1615976567452102711,
1270044788412768670,
1356723362043130256,
1154074354769101188,
1170121105306812599,
1252865600029978866,
1326874762647650387,
1273144718587863445,
1205304104684130457,
1164476278797054675,
1208374620426171749,
1264682332645704407,
1261879400701219015,
1190690693678453094,
1207530333386953118,
1273717157500743723,
1331687191266898418,
1268139742967255094,
1290308929076236809,
1194613269997248932,
1210160226441265794,
1263309750772712148,
1154143221582046586,
1353387219606061860]

def segment0_49 : List Nat := [
1204457550761869688,
1244989872175842594,
1354190756429193591,
1174362191049814228,
1378949566577197867,
1258565818016534908,
1173479715593749889,
1227796669401379049,
1547289253120303415,
1154378429841805641,
1355035456421798705,
1214293912763686967,
1198262894228250846,
1251163490765656103,
1274851647409799569,
1237133034731925746,
1239068934802944319,
1220476052280189846,
1615718184077819915,
1265320527272751588,
1201618394979661173,
1269261729251708998,
1546433096202122621,
1192341751903052082,
1262183551883433322,
1525127775104370280,
1352261038650107174,
1381505036167840116,
1153011805071065804,
1193748502103650310,
1192898102403666127,
1179669484635365437,
1211751014928490673,
1198639816633225403,
1760636183749175219,
1199205107735851171,
1668308127491262163,
1176660580391579722,
1377565898694906610,
1367459593748083088,
1357948000883196628,
1326310090864607624,
1378443162989572863,
1205326501095936621,
1357567356906320595,
1208962310330675444,
1358415149208257245,
1222456411302551939,
1166456632434942170,
1207261369834205517,
1213466594148884519,
1353665743907041991,
1366603783011771165,
1331712140359332558,
1214063425608265782,
1330584521070695299,
1545868429404639989,
1356730978448523618,
1263309750774366596,
1154143221582046586,
1353387219606061860,
1547012597418738040,
1245245319013351464,
1257371129808712059,
1212361587800453333,
1380075397831770819,
1260254805296820277,
1548982659002627375,
1213465087119159562,
1260467636844647121,
1246145660477825241,
1219914339495813278,
1163906662970036572,
1265816955127722085,
1207836548200002245]

def segment0_50 : List Nat := [
1239068933191021279,
1220476052280189846,
1615718184077819915,
1542854854310834805,
1206125088471093332,
1193268984075702627,
1208674601610556712,
1210156378581926285,
1357948000883196628,
1525125593029058952,
1558902728511612246,
1257678862821639538,
1354513394457936680,
1153011824850596220,
1158650991505772574,
1202180060916831585,
1162224406203461659,
1204998638288666879,
1211564580956442717,
1173479692608102441,
1331961240339394946,
1559934482618163963,
1167012227372253301,
1199086584767448409,
1260728557736239141,
1375053848943964177,
1543704777770545450,
1207255111613935730,
1154065068557406226,
1722364794453501641,
1232699803319070868,
1667180164658382571,
1174157404715249750,
1757104826998220142,
1210743067226187884,
1152934104469783978,
1184828164339863582,
1560785139875964891,
1201715906536772094,
1221042643879146631,
1241602958599983374,
1478037505852114639,
1194999541510516827,
1224988543143998606,
1176019633729630414,
1159113964633161890,
1522502574505227907,
1158594917251018817,
1718975471141606753,
1167895135865974860,
1537701305269187363,
1156399054453895426,
1559095671442584925,
1270948924363321706,
1167280646050701494,
1155455125249478714,
1614267861130539635,
1208145919975960664,
1380638477876626117,
1173495089749332184,
1260182243180897069,
1170393226786861067,
1333355439035150521,
1171870697150296079,
1205560145619330323,
1198047318227464277,
1521376807608223019,
1155273017578205352,
1167857823133390104,
1214591534952083691,
1158843433047859929,
1208680285985673932,
1331660111094403797,
1157720598724984842,
1206125088471093332]

def segment0_51 : List Nat := [
1175175415305523421,
1691398972563076807,
1231868987059106023,
1760077067657373755,
1218344442806022458,
1663817793776510683,
1185953468573905004,
1538264187841597688,
1163347349516664832,
1643554064926011634,
1178660183182495824,
1220218521930606547,
1158044060998238546,
1544735029475897459,
1329731223408681210,
1206685083520491520,
1158613613407105057,
1203357431711749473,
1270942336738742300,
1407112925596680374,
1318799809096421438,
1536572939410322615,
1411691360250540287,
1172438889726685351,
1252338249436856821,
1200216809407451772,
1165314237687333196,
1189553797479862476,
1297603975906541684,
1207255111613935737,
1172630873322819771,
1154913823921381565,
1216881821279686921,
1494949983055528849,
1249603148851130530,
1481412233121043329,
1302165715423785108,
1422314787656758459,
1259694737737691254,
1648047205033112435,
1153782707028897848,
1537137405522292979,
1274894177770438858,
1545579994598809848,
1152964671042101330,
1162223304712056838,
1540513924309745919,
1161747353671430165,
1204998638961046959,
1187632469954433117,
1203357431510397569,
1544833835807625244,
1172351597302534394,
1294040182002397336,
1331963861461042456,
1157714413315850349,
1202749106636795988,
1159976043068264578,
1537701305634807981,
1194715249973694468,
1539405788002863215,
1258314026196848825,
1668308127491262187,
1199203386242752587,
1559657060742877427,
1167094621844897792,
1545298519655928054,
1559508955699200168,
1172462469592287190,
1288686042380943563,
1718975456379719680,
1187013741422874777,
1290029849364988155,
1206495827818615265,
1199129741978321380]

def segment0_52 : List Nat := [
1242831942077874293,
1718411226088015581,
1758793508767355068,
1641130263070820258,
1462043449305641029,
1288686042380944732,
1409369087788126208,
1196081665682051092,
1164476287523848265,
1185303841075654940,
1155464471880197191,
1176358902576246942,
1716722151514559909,
1273124515467288678,
1292832190166151289,
1545435955911528675,
1647487266421026984,
1205976859239870515,
1643819364838471636,
1238219765676347749,
1407388787788669829,
1167012303142748160,
1718222641657073910,
1703634754256856482,
1561703047150483142,
1161747353665798327,
1204998669645321647,
1153501574272290909,
1203592723576837540,
1153885849554722877,
1717284359713829109,
1205976446871810228,
1655078861215979484,
1198528975506243721,
1180528111279096440,
1170979816227614727,
1540513943922152737,
1154748551236284437,
1224699894615355567,
1157232896983839010,
1204178754583639379,
1185293672334987326,
1519690497619448903,
1187267110169440267,
1210635903912345773,
1264107632769093783,
1539405773607162349,
1201981378737254498,
1332224112806565147,
1241930068087263503,
1538834162550006717,
1190751646248513661,
1331377337555521541,
1162496331723087901,
1223580041955414187,
1217791940425969743,
1708930548162914169,
1217513763246862567,
1760077080945088429,
1218371245197136190,
1203401560219371227,
1176654807164473935,
1200216812994725283,
1211191158056316947,
1421197073319147229,
1185953460705398878,
1538264187841597688,
1163347349516664832,
1221883109336707314,
1178673511387689275,
1655078875409663955,
1210918615672099021,
1463395236288938241,
1249602870430134801,
1481412233121043329]

def segment0_53 : List Nat := [
1198876831760445588,
1667180137531369183,
1259661141290807616,
1199954770262434548,
1152932707257983210,
1245357653436674070,
1257371129808712059,
1167895135865974860,
1249499308246385443,
1176029326106316901,
1158275577334173991,
1168146790683398189,
1381765683520545577,
1270579082712043793,
1261871218534375763,
1154355342009839679,
1382045921630790449,
1250891152174473547,
1181353159178051745,
1221062578048405853,
1174905145899225487,
1230635747020222797,
1201618394974904716,
1175289078846771421,
1746008554052040391,
1232136580247646390,
1546448016633853715,
1519970512240377925,
1622141802614571640,
1171307607846432775,
1203869448185124127,
1169250558911000743,
1154337540862887525,
1177984116887859209,
1201056080122676501,
1169544678736637993,
1519402496001582363,
1158282175276802125,
1167849437159379113,
1189275138781311126,
1158843412108920423,
1179669474099876085,
1458894290986791089,
1155810611081752605,
1176566573767815804,
1176014764226605081,
1156862164819477784,
1198528993843376309,
1193543306786263078,
1382617181394002995,
1157714413317767521,
1201618396534665300,
1186491727227216735,
1456360671976674363,
1203337482512011283,
1152964671046778962,
1187914494048866368,
1519126568109236386,
1546794266427871246,
1185574185943102080,
1202517244404772882,
1205560145619329092,
1316459924654305365,
1521376806534623285,
1155200314867470581,
1334196683813111062,
1176007197143277620,
1155006385180639395,
1613700028067714659,
1176959511014035557,
1263556291608060139,
1221909549741592735,
1223295013379854979,
1161365776798213538,
1540513946337932721]

def segment0_54 : List Nat := [
1172919079188951061,
1538825349813642667,
1192985303348596779,
1560785140950724793,
1153020735570407524,
1221611436028187986,
1172387261270589443,
1330913059632980218,
1193747402238984820,
1332789583385362639,
1155455125109219452,
1537138011681219187,
1181362091169362064,
1538263514606034981,
1334195042531110923,
1211751014659911794,
1204550791147548810,
1722364793648068479,
1190196257549951109,
1666055475277821663,
1174037969442582584,
1651138133946865446,
1161098233735782410,
1357339826231890846,
1429920931722985862,
1436662239910724312,
1269503701453693920,
1387168065538352094,
1265540089842623326,
1428794756871110879,
1198806676146766548,
1274274203518271488,
1547596655743989112,
1367730618684154383,
1269738639032234470,
1268651575596274667,
1221367020328374976,
1369418449665417441,
1176897528448094828,
1385797806907236587,
1271176958684344354,
1343013816473477135,
1268326590770917794,
1261871230580663251,
1159993930617081894,
1264682327682342997,
1407161377930203335,
1358415149208257373,
1230957837456646531,
1189549882718777498,
1269470432046678314,
1215159086745964701,
1255379156070330688,
1174629648225493203,
1270044586044674671,
1363789223300698459,
1549854903628714610,
1365478343605895987,
1294837890184786548,
1249214615736067053,
1283535113034818163,
1164243935345700910,
1298728500735406273,
1208946642206970007,
1288930498161046011,
1267533509911044519,
1550417581388567162,
1266117890304135847,
1330542258527617657,
1194905394480107732,
1290013366739366577,
1343577315679429029,
1289447322414645736,
1385235736954437687,
1552674887937201546]

def segment0_55 : List Nat := [
1392800318719841084,
1553750553971836302,
1202791230440280292,
1554903873016157586,
1297697855740752401,
1398931482880271055,
1226986124033486892,
1321030726463665560,
1357296951955375007,
1210087875130851718,
1265535553788306158,
1326310092996038879,
1367730618684154623,
1221371268084043929,
1364914781049770209,
1326593287673221392,
1357004469532717797,
1270579082712076533,
1356440694675726675,
1208962310330659091,
1358415149208257245,
1222456411302535555,
1157445584821506266,
1220490693739606349,
1250621912369250315,
1330021845863158385,
1249214615064625907,
1364318431350776435,
1214043150558699734,
1331147471026352750]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24 ++ segment0_25 ++ segment0_26 ++ segment0_27 ++ segment0_28 ++ segment0_29 ++ segment0_30 ++ segment0_31 ++ segment0_32 ++ segment0_33 ++ segment0_34 ++ segment0_35 ++ segment0_36 ++ segment0_37 ++ segment0_38 ++ segment0_39 ++ segment0_40 ++ segment0_41 ++ segment0_42 ++ segment0_43 ++ segment0_44 ++ segment0_45 ++ segment0_46 ++ segment0_47 ++ segment0_48 ++ segment0_49 ++ segment0_50 ++ segment0_51 ++ segment0_52 ++ segment0_53 ++ segment0_54 ++ segment0_55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 12 keys) 12 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1432213954142832048,
1265540089842623326,
1523999397754302703,
1560033418610496006,
1158927106172780707,
1562469750469158239,
1283054140990361980,
1182491714743849069,
1327206136004145537,
1431885404612751775,
1325774563441504451,
1387453671518671089,
1326660094074654985,
1158864852788617957,
1221932698847498607,
1561346578034364805,
1198051715686510626,
1561907604647925035,
1170654773856555020,
1537138011681218851,
1249221773536416178,
1167883887964226857,
1214591534957404160,
1221611448494727897,
1153583755228557315,
1222170674156918184,
1251440292046016647,
1362671633850871857,
1221621672549716352,
1429633684021727623,
1252857025345778018,
1641286050033390893,
1299408273603174543,
1160565339827835076,
1215133262451528437,
1746008526234689773,
1234955385941946677,
1200584808360670939,
1560033418610496854,
1158927106172781908,
1562469750469158239,
1162591366967701545,
1561907623706591403,
1152938502381752332,
1221611456278414674,
1170108177075290114,
1429354544953116084,
1357902934294684374,
1373103123027767688,
1359592176743277550,
1251496996606706062,
1203883806547378608,
1558825602052547878,
1563032607259243942,
1259911622883471391,
1350897047948481841,
1289723503731545500,
1363227087741751723,
1557415145445634686,
1364914771921416893,
1413287580500103440,
1266961351245730789,
1208720969959559639,
1219073971816714965,
1172919079189853598,
1525323896780367275,
1271240844952982943,
1154337543833657359,
1163644152776044730,
1264682348182184101,
1222191428985016519,
1196287692256064218,
1236809990141747447,
1175180913988460560,
1220481071201505740]

def segment1_1 : List Nat := [
1221346247048609803,
1270044586044674671,
1349771481942790491,
1170142272417313252,
1249214629328590245,
1283535113037709314,
1165038263271280686,
1288877837633810950,
1268096110362034599,
1330882484529697514,
1361819037125439890,
1330532788860428918,
1164243932191609044,
1346026745639817858,
1208416056043516131,
1559400310048059561,
1348083058462053043,
1290372076809630216,
1169346512552522152,
1413581155622109539,
1169909589430927880,
1561357722638353834,
1225360449753235584,
1210161348452017582,
1274542760828732400,
1203883803846181280,
1223294999124403542,
1282962946587780514,
1182491714743849069,
1327206136004145537,
1431885404612751775,
1325774563441504451,
1387453671518671089,
1188399103274299477,
1199367491986649093,
1227242467763769390,
1358131818788667445,
1167089286134993218,
1163348246270103798,
1176111809845989726,
1357567356973302055,
1563618171863003460,
1201618394979975863,
1203885862930010333,
1746008551098480499,
1234950503939862837,
1663817790455387867,
1172437152934506852,
1153015262238875898,
1161460243546640404,
1205560167161263537,
1159688655654793287,
1539387496641770843,
1153021080677748786,
1221611456194159954,
1185110119878172733,
1523999397754220783,
1424362479835959814,
1258805040359359172,
1198901300552319948,
1258497098502144000,
1212643337670439238,
1425138399115555527,
1245593506059923902,
1427953355275989377,
1279353113376448842,
1215423932934697934,
1260456015385649602,
1265816957947228271,
1296222035853841132,
1432457232166429023,
1185110213061972503,
1298816137731723467,
1379293655651557445,
1353387229603906244]

def segment1_2 : List Nat := [
1259931212529320312,
1381202933400090022,
1154384062122717236,
1382045919236285233,
1537428764427776026,
1558825602052547878,
1425414857589670852,
1381545987338437416,
1152932730142966476,
1162224406203396102,
1199367489487012095,
1564736309574324270,
1211751014659911794,
1204550791144149179,
1761763664203982719,
1201456907549487288,
1668308127424227039,
1333166233720336440,
1330826198209503301,
1155006385180639860,
1521939687869253219,
1167613936169119825,
1718975461545169703,
1162581608718118953,
1219073987217436843,
1176577711243628593,
1158275577334175139,
1208145919979835760,
1425694540237537989,
1230094648839671862,
1381765693520052601,
1164769640332447958,
1154337540862887335,
1163637552149114889,
1519126588241928357,
1366291028679798928,
1524204750374228487,
1200017023738146867,
1163348246221926580,
1366604374105813074,
1331940287643242699,
1159964151746707500,
1219646264262811821,
1203942900582305882,
1691398969642776435,
1361920733969273127,
1643544932047345725,
1232136580633530638,
1717284364074989331,
1253264518125023511,
1382608878847500527,
1362065246408081740,
1719536614289831673,
1190495667001487498,
1200219638076924982,
1722202448805474511,
1524043958799484284,
1547563802552993672,
1152932798061290794,
1258565818016534908,
1523653896794768769,
1249260097478275216,
1522789469043316009,
1262991698243010679,
1722935273753061101,
1192185344868962703,
1208674237915714936,
1176019633729949836,
1159113964633161910,
1202180065278850691,
1174331126857855003,
1378949566577197867,
1347510805843808320,
1274274210803057247,
1176577711243628593]

def segment1_3 : List Nat := [
1167280668834964899,
1165654199027970136,
1257932023780885285,
1213775694542967130,
1426820302772445897,
1229813448707330121,
1546722269890519421,
1271152129463382709,
1154337548129767439,
1165880692887924799,
1487132997823337813,
1164473730257334416,
1520813373702389947,
1171540300180664480,
1333166255993685277,
1157996026033668143,
1202747319194239091,
1389941097111490656,
1382886905068408869,
1377613236410192688,
1693084589720880303,
1339953456218657080,
1709423542562378337,
1267911938206658697,
1199972086010161273,
1366399592969723959,
1519688710679040519,
1160333794387063042,
1518276607940657390,
1199934767039996443,
1648047812568469684,
1291984105890836590,
1721249051406161621,
1224507205824454767,
1720686665704957309,
1289723505118061005,
1170670580041232811,
1248664308258050361,
1210382772147009509,
1262984485321752968,
1224159828215460013,
1377331486236791599,
1480285021572076715,
1194902242243862661,
1161411592049620098,
1288884172676575426,
1487696139172868519,
1312809612709880608,
1156034224594514050,
1290310094824313353,
1422111241556420030,
1560033430427321280,
1161431664744727474,
1420649999041164721,
1153549608565772380,
1221042644955411876,
1204155589565607939,
1622141802614571640,
1162222204854087687,
1192898113142980863,
1283897048524763249,
1167280669639131315,
1164858150485381178,
1157172494156154279,
1193465240608256555,
1421762557908849715,
1202465866803499051,
1163366526541742896,
1183891586150236492,
1185875269979213924,
1205571687925092447,
1458894298333409537,
1280561544809975812,
1405428163270748039,
1252430814486729105]

def segment1_4 : List Nat := [
1210345452823347836,
1160083655872561169,
1167887786251231405,
1241928968291201143,
1757827609137763261,
1281956281149976885,
1190678133515769449,
1219070807432134806,
1154950668198973503,
1566750406031937971,
1648047812568469750,
1168745203011268899,
1401775791700100899,
1177145131874279499,
1201084953544029930,
1217791800337322064,
1647487292862588793,
1182895911152201819,
1329731223744225926,
1224699894346833920,
1158927106173362280,
1562469750469158239,
1187914081464119338,
1537138011681218722,
1567070358963171793,
1172351597302534394,
1202560814571434136,
1185009999577137968,
1205569490193436980,
1641843824785453313,
1201185875383808183,
1331963884127864947,
1157828287686062264,
1668308127424225364,
1174045117016363033,
1561917381906884386,
1201346678975488056,
1538264206632235255,
1153578050493517916,
1221042644953146788,
1719263132018032643,
1704760101991965280,
1320158745160606298,
1718975458259447808,
1156878923595456596,
1321063250050085045,
1205880041217282128,
1647198026434615256,
1210160022497808673,
1703634476963031004,
1560034125937923782,
1161747353665799508,
1223580072557352367,
1153578334414344284,
1203592708292494756,
1179500072441598271,
1568954473085470681,
1329731223744172199,
1422892301877055488,
1184828164339863582,
1176046848197511131,
1203880226993131642,
1716722165674108787,
1242447797820575895,
1421762579013757033,
1235969473967280248,
1322688881615898533,
1175289355174400262,
1422314797017847495,
1205038150344036527,
1457767092154701229,
1271182169424425002,
1320447029115269135,
1163660640984780926,
1455517023076540581]

def segment1_5 : List Nat := [
1293661537278005267,
1456643341844267055,
1183386166094163979,
1202470602016315351,
1210632614084825157,
1324441068686636793,
1155874588144178627,
1559191329337102970,
1396132995853673925,
1221649449745224633,
1170211397683851267,
1560497441961477541,
1179392798369874108,
1545311244201891548,
1525690878102316326,
1527027862061860214,
1258852927889666429,
1547288653704930687,
1299384427223326863,
1414986393491927236,
1406311125485119453,
1250593325757016172,
1408802069158519695,
1216657446350422354,
1409923761977483385,
1194922989620621449,
1221613772492190850,
1330826197994192899,
1171307607839736436,
1332789614742017311,
1195429871929061723,
1408802069158519037,
1414508182940471471,
1206128532229637419,
1187351271046631837,
1521383610066022573,
1166809921230630954,
1154337540862887193,
1165880692889301001,
1519126587438212437,
1186992828019552290,
1641286050033389819,
1239959605262045479,
1643544932147578983,
1174606578771112027,
1537701324593833239,
1156874526593720328,
1644113893646176435,
1238307586170106218,
1222201422314275717,
1234833268420874253,
1479162906269128411,
1414831154752090123,
1164473595616346310,
1415036766384918960,
1331660111089485789,
1159409723513503754,
1225265523454779508,
1209859647833968867,
1221072759351235458,
1200029461874950324,
1175720988259090614,
1331678525664150143,
1165320494011196038,
1457767084905177725,
1155455125109219452,
1455517002943849075,
1195145295429275667,
1458612479591494711,
1159407526016974858,
1558825341668315252,
1539204976324814166,
1540513921932543398,
1161747353671430165,
1560785091020662191]

def segment1_6 : List Nat := [
1194116082170142720,
1246934357046972660,
1170935913655009462,
1332789602997769505,
1162223304712056838,
1198528987334553855,
1163660640984780926,
1523653896088772773,
1223661403505774681,
1176046869755897207,
1202192615526289530,
1521383592080011469,
1201992507065553251,
1561917382444307739,
1346667220040142892,
1408802083622401403,
1188200093653184630,
1331678525664150955,
1225631591368914375,
1518276597067756839,
1227524674457125031,
1559095691842068505,
1192341623409234223,
1721819610464555209,
1156597599952204060,
1407686114684899577,
1155779616553070765,
1185574185943102080,
1179955266876575970,
1409923761976934593,
1291820543878402052,
1761763649842091953,
1194981474796646584,
1720118351202272386,
1273972515172913590,
1722085008472029155,
1209793337783497203,
1569849168259289994,
1330819327687153062,
1158286779783053940,
1203337501889450153,
1187918479359619156,
1537138011681218722,
1166154481434887072,
1569505709004439760,
1152964671042121843,
1182209129549852678,
1200492092061978766,
1199658863293591702,
1198528982635556901,
1163660640984780926,
1202749121871020197,
1154122104901013522,
1694206919269119689,
1190496700744601647,
1648045088922371130,
1168809380150952055,
1668025867374270243,
1155857889293226001,
1304919988302361210,
1152964671041773735,
1154336807061168252,
1560036095617073969,
1240477266757239428,
1176007205084345802,
1332789581005144696,
1164479229278924913,
1204172905542459579,
1170416315337429158,
1198528990420611257,
1176608489913471102,
1203869441558220978,
1185662219905184661,
1200216801770853443,
1157720598724984842]

def segment1_7 : List Nat := [
1206125088471093332,
1175289078846836826,
1462269270616336071,
1220047586685776103,
1647487292862589029,
1220314630619193446,
1718411226054506193,
1175577424546234467,
1719256471961286613,
1172442657106735191,
1159113964633161810,
1563032634689353347,
1158594917251608607,
1718975471141606753,
1201633795284623694,
1223580054003061895,
1224791975716900907,
1561346578034365323,
1305012206836559906,
1524204751447863463,
1177694808209126134,
1379511969426898963,
1250337483882516676,
1353628019981509577,
1173536047730495762,
1260182243180897069,
1199708409193205968,
1204998646492344357,
1188398486313930845,
1199367497623572485,
1153583641634623534,
1221042643879146916,
1153779892324765961,
1331660122800451829,
1152965210367406226,
1176566574304380248,
1172636641866186792,
1689706727664361661,
1218073688451870799,
1760077080979208103,
1218344442804367542,
1719594639835588315,
1183458861105623131,
1415826450757781463,
1330819360421844387,
1154909353464038004,
1622141816084321891,
1154666087241117748,
1204172905877975215,
1198533715304071191,
1748261244668360627,
1204443589850570876,
1747131427550103423,
1173524772869582905,
1379511953554506541,
1154336782533066799,
1219914349427258161,
1259467555958952008,
1694782293757278137,
1185303841079070724,
1221608617455993927,
1276860112359346190,
1200216809421620949,
1241098628022669503,
1748818464547940065,
1219776764317716831,
1330819326048625400,
1155006385180639860,
1353064793573774947,
1167613936169398483,
1563032620730897191,
1165042179230068767,
1219073988324541869,
1172919079191998756,
1538825349813642667]

def segment1_8 : List Nat := [
1169059518660375068,
1379511953554505779,
1213775694541902020,
1354753782516585161,
1208374620425249102,
1560785139875963607,
1205276195987005564,
1537138011681219283,
1570428543845765630,
1185574185943102080,
1412459095248023570,
1355879738394300437,
1208733747926732805,
1355035462243037909,
1160255113385926711,
1359819014481801454,
1153501375210599334,
1221042641682425252,
1260743257010631010,
1252865619121618961,
1186185861013217429,
1572043931092021500,
1280175419275059314,
1357947995246052052,
1164207316451795336,
1159113960573444434,
1259623088199333507,
1212901175042994503,
1351938824880341707,
1167895135865974860,
1158275577334174499,
1236286823113838637,
1353628019981508981,
1213213019783794962,
1240478508137910989,
1154378429841805641,
1355035456421798705,
1214293912763686967,
1198262894228250846,
1259053036786348414,
1182491703299436657,
1570662334334570845,
1360387260031161391,
1207836548198625859,
1263841617359581919,
1230911105244438774,
1155187670449615002,
1252006130835116446,
1282721559910228049,
1317326743647991245,
1190683481288085963,
1298728225840751056,
1281043498989985943,
1289467801907716731,
1452231524444573849,
1571829000107020930,
1176007205078779346,
1622141802614571640,
1158645493780590599,
1202180048569046369,
1182209129549918235,
1539387476475875470,
1187918616524927010,
1537138011681218722,
1366936427287966236,
1222446721368806822,
1194110447139524658,
1280469664346984692,
1168968123685757262,
1614267883712651315,
1208654995772363063,
1171242467229389525,
1214677300853641957,
1357567357006758617,
1211495173174292491]

def segment1_9 : List Nat := [
1248370246706413609,
1155504466699505790,
1264682332578722419,
1155786629091676177,
1173479695375782522,
1179669486397272297,
1211751014928490673,
1198652326587174916,
1644670967245547443,
1173872359831892131,
1668308127491262239,
1176007205084541003,
1622141802614571640,
1158645493780590599,
1380075397831771489,
1175859174487240757,
1539387476475875967,
1187918616524927010,
1537138011681218722,
1366936427287966236,
1222446721368806822,
1194110447139524658,
1205560146693279988,
1165589185705488441,
1381765690767401765,
1156020274757067086,
1154337543094084215,
1572339218332987401,
1206125088471093332,
1203885862930010333,
1704346887290943347,
1220057490897744152,
1643544932080937061,
1242831941681393896,
1716722166815364829,
1175577424552882455,
1220218521880225749,
1246427272893886490,
1719536641270247664,
1161098368203403452,
1572882867741180539,
1152964671041773637,
1158663360609792022,
1202180060916831585,
1174331126857855003,
1378949566577197867,
1391373631730348527,
1537701305267635745,
1177694808209191484,
1380638485123354643,
1170385465714593865,
1198528982403416249,
1383824788367757350,
1205560145619329557,
1286920844140785749,
1327184499884261915,
1309515943709536548,
1222735363272836637,
1166999726333063181,
1304120391255672153,
1153782699544354816,
1591216732965490931,
1166194833994699323,
1559154081937846480,
1179955266876551186,
1203352740030611649,
1154084863426629637,
1695916247533450953,
1259454494612591070,
1761219123421046713,
1313511300730933618,
1644670946960962147,
1257468918720491683,
1747131402232637153,
1212176457183539493]

def segment1_10 : List Nat := [
1651711485423020101,
1255954339953561991,
1327750253412696317,
1287784446591873581,
1166479170443891302,
1310843748058214764,
1416139254335211027,
1154610365005791314,
1192898101329899695,
1170385465719500913,
1198528990420611257,
1572956045713231910,
1220498327574609989,
1179669672740986885,
1211751014928490673,
1154122104902782999,
1695354946847471305,
1258047119730995299,
1331963881544034231,
1165427283883536568,
1666055473801007308,
1172636641872982072,
1457767112704831677,
1190479311430529122,
1201084942554391606,
1185584149294723527,
1641286050033389748,
1236091248074789094,
1644113922704078757,
1179500758998773942,
1716722170069321689,
1559193183160463468,
1705886001898807499,
1521166250047989624,
1170935924931192086,
1718975470068045089,
1156878923595456596,
1460018704934695093,
1181769736129687719,
1206971525241013326,
1211309492055736429,
1718411226222261981,
1210160042630578364,
1691236111386855382,
1561703045813413574,
1161365776793040220,
1540513946337932721,
1179111391589953557,
1718186552659535273,
1179474093625982978,
1200505004662970076,
1194110928842346499,
1718140119363355987,
1757667364629689762,
1641130790037661612,
1457569522837275962,
1152995331674374760,
1347182060392788081,
1162228686915457583,
1313656028628062447,
1306991017404465765,
1177548094324486714,
1207258478868748024,
1348357591226642570,
1456360679679058481,
1195151969038524895,
1163912292365672616,
1574022851282497555,
1529356512648860199,
1575225391728181944,
1417273859020541974,
1757114997415960779,
1327007488469780584,
1529654215104250410,
1520627624371922346]

def segment1_11 : List Nat := [
1530192265851880522,
1527939910026372380,
1540513921931355412,
1171307607845367829,
1204998669645321503,
1344399738531836007,
1559193190657811049,
1156597723703174624,
1538264213176447223,
1194033712736342110,
1199649878351807827,
1183676427900981267,
1518276592353695001,
1210636247140860042,
1719536640597223161,
1209882944596693072,
1332789581005144696,
1416113733705068550,
1722948674218815570,
1180519042321469484,
1457767084905178187,
1156020274757067086,
1461144509948879479,
1155455125109219452,
1455517002943849075,
1155875280421105693,
1185574185943102080,
1191778315863265349,
1693084589720880191,
1291764467376869688,
1456360702259898289,
1198876831758758072,
1720118324509632223,
1241161924155752564,
1721805826506548961,
1172446843410190774,
1204443248250044619,
1195805415124762787,
1561917378383013211,
1287260592852283566,
1539405760992178797,
1186506983404196776,
1537138011681219643,
1193543306791048105,
1205560145619330099,
1203960506508882041,
1691398969642776435,
1275682745379967238,
1703788339142750827,
1242578229357367525,
1760077084166957161,
1178656334068641974,
1580546555491305427,
1192898098127913592,
1154623480341196833,
1198528982770061487,
1193454246965170214,
1528192060539376691,
1246977234096705582,
1330532971446952118,
1186710392328758183,
1224145053795676349,
1416472039375745143,
1309739304835179837,
1201973674906145245,
1332224112806565147,
1188200093653184630,
1172446841646491051,
1159439409706676521,
1207252775151620212,
1154179165051686984,
1695354946847471305,
1258047119734527461,
1762903378975311799,
1173871533184856248]

def segment1_12 : List Nat := [
1668025896600307487,
1408622418377351710,
1205588595484418119,
1416983197405655414,
1641286050033390907,
1217984768905810150,
1757827617627731879,
1204297496361603390,
1716722165875640015,
1198624301725347948,
1522502547074666565,
1171511704305135681,
1520813356485846301,
1185871193250443385,
1205004156398880167,
1227320441670635613,
1520253862605389993,
1155266969324302403,
1203025998836741396,
1172447182084325459,
1171307607839735861,
1560223840264746271,
1227320441665458318,
1520253862605389993,
1186992828019552290,
1521376806534623483,
1177984116885956071,
1518276597034181909,
1176577774964056707,
1331209804722528434,
1167579190266982400,
1579088388626339304,
1237955287462420531,
1579644443100214763,
1331106322873827412,
1522502575042158592,
1158927106178150465,
1562469750469158239,
1195429865137390508,
1538834167381872893,
1201998003058757752,
1539405754548069659,
1240463800899063973,
1537704693995098361,
1182013003290873998,
1538263499339236631,
1157232896987205741,
1536853394650596691,
1156878785015652380,
1559658553780744373,
1331199481069842537,
1522502575042158592,
1158927106178150465,
1562469750469158239,
1192902569320726833,
1520253843816018105,
1179188220652785704,
1560223859020809641,
1187267090812781484,
1224145053527015597,
1201992507065487525,
1538834167415674139,
1163628711734063229,
1537138030740344997,
1200021421650157576,
1203306491604967604,
1170190641801408515,
1152964685939615141,
1158586145280857582,
1581069625018220544,
1291127101134471333,
1158586119794415090,
1581044966017192407,
1153010796943741093,
1167381390984697330]

def segment1_13 : List Nat := [
1622141804257480704,
1613740503940280777,
1613133573426982912,
1296755218869870650,
1167944434322010132,
1189344341773145589,
1172448143928215032,
1268890577981035143,
1181076562042925358,
1197679693661630593,
1622526769121010605,
1201721751707856918,
1583586604129898496,
1186704152596578493,
1201721747663083004,
1583578240908259493,
1153011071771664573,
1174596460782965383,
1163343022499721382,
1197788659290689678,
1519788608785056686,
1584793548645062140,
1521939687774614803,
1200314853950099520,
1585556056115437568,
1166803404467470518,
1200314853810722306,
1585548544438190344,
1153034092930556086,
1197677408866752002,
1586505557064287749,
290367256162341]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 12 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_138077.Certificate

namespace PEqualNP.Outside.L_meta_138077.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138077.Certificate
def row (j : Fin 9) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[20,68,67,11,25,132,42,131,36] : Array Nat).getD j.val 0).testBit v.val)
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
  obtain ⟨g,t⟩ := hasTap C _ ((h.2 0).2 0 (by decide))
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
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1)) else (if n < 4 then (rankedBare C 0 false 2) else (if n < 5 then (rankedBare C 0 false 3) else (rankedBare C 0 false 4)))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (if n < 8 then (rankedBare C 0 false 6) else (rankedBare C 0 false 7))) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (rankedBare C 0 true 3) else (if n < 14 then (rankedBare C 0 true 4) else (rankedBare C 0 true 5))) else (if n < 16 then (rankedBare C 0 true 6) else (if n < 17 then (rankedBare C 0 true 7) else (rankedBare C 1 false 0)))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 22 then (rankedBare C 1 false 4) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6))))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (rankedBare C 1 false 7) else (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1))) else (if n < 28 then (rankedBare C 1 true 2) else (if n < 29 then (rankedBare C 1 true 3) else (rankedBare C 1 true 4)))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (if n < 32 then (rankedBare C 1 true 6) else (rankedBare C 1 true 7))) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (if n < 38 then (rankedBare C 2 false 4) else (rankedBare C 2 false 5))) else (if n < 40 then (rankedBare C 2 false 6) else (if n < 41 then (rankedBare C 2 false 7) else (rankedBare C 2 true 0)))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (rankedBare C 2 true 3)) else (if n < 46 then (rankedBare C 2 true 4) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6))))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (rankedBare C 2 true 7) else (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1))) else (if n < 52 then (rankedBare C 3 false 2) else (if n < 53 then (rankedBare C 3 false 3) else (rankedBare C 3 false 4)))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (if n < 56 then (rankedBare C 3 false 6) else (rankedBare C 3 false 7))) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (rankedBare C 3 true 3) else (rankedBare C 3 true 4)) else (if n < 64 then (rankedBare C 3 true 6) else (if n < 65 then (rankedBare C 3 true 7) else (rankedSelect C (row 0) 0 false)))) else (if n < 69 then (if n < 67 then (rankedSelect C (row 0) 0 true) else (if n < 68 then (rankedSelect C (row 0) 1 false) else (rankedSelect C (row 0) 1 true))) else (if n < 70 then (rankedSelect C (row 0) 2 false) else (if n < 71 then (rankedSelect C (row 0) 2 true) else (rankedSelect C (row 0) 3 false))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedSelect C (row 0) 3 true) else (if n < 74 then (rankedSelect C (row 1) 0 false) else (rankedSelect C (row 1) 0 true))) else (if n < 76 then (rankedSelect C (row 1) 1 false) else (if n < 77 then (rankedSelect C (row 1) 1 true) else (rankedSelect C (row 1) 2 false)))) else (if n < 81 then (if n < 79 then (rankedSelect C (row 1) 2 true) else (if n < 80 then (rankedSelect C (row 1) 3 false) else (rankedSelect C (row 1) 3 true))) else (if n < 82 then (rankedSelect C (row 2) 0 false) else (if n < 83 then (rankedSelect C (row 2) 0 true) else (rankedSelect C (row 2) 1 false))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedSelect C (row 2) 1 true) else (if n < 86 then (rankedSelect C (row 2) 2 false) else (rankedSelect C (row 2) 2 true))) else (if n < 88 then (rankedSelect C (row 2) 3 false) else (if n < 89 then (rankedSelect C (row 2) 3 true) else (rankedSelect C (row 3) 0 false)))) else (if n < 93 then (if n < 91 then (rankedSelect C (row 3) 0 true) else (if n < 92 then (rankedSelect C (row 3) 1 false) else (rankedSelect C (row 3) 1 true))) else (if n < 94 then (rankedSelect C (row 3) 2 false) else (if n < 95 then (rankedSelect C (row 3) 2 true) else (rankedSelect C (row 3) 3 false))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedSelect C (row 3) 3 true) else (if n < 98 then (rankedSelect C (row 4) 0 false) else (rankedSelect C (row 4) 0 true))) else (if n < 100 then (rankedSelect C (row 4) 1 false) else (if n < 101 then (rankedSelect C (row 4) 1 true) else (rankedSelect C (row 4) 2 false)))) else (if n < 105 then (if n < 103 then (rankedSelect C (row 4) 2 true) else (if n < 104 then (rankedSelect C (row 4) 3 false) else (rankedSelect C (row 4) 3 true))) else (if n < 106 then (rankedSelect C (row 5) 0 false) else (if n < 107 then (rankedSelect C (row 5) 0 true) else (rankedSelect C (row 5) 1 false))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedSelect C (row 5) 1 true) else (if n < 110 then (rankedSelect C (row 5) 2 false) else (rankedSelect C (row 5) 2 true))) else (if n < 112 then (rankedSelect C (row 5) 3 false) else (if n < 113 then (rankedSelect C (row 5) 3 true) else (rankedSelect C (row 6) 0 false)))) else (if n < 117 then (if n < 115 then (rankedSelect C (row 6) 0 true) else (if n < 116 then (rankedSelect C (row 6) 1 false) else (rankedSelect C (row 6) 1 true))) else (if n < 118 then (rankedSelect C (row 6) 2 false) else (if n < 119 then (rankedSelect C (row 6) 2 true) else (rankedSelect C (row 6) 3 false))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (if n < 125 then (rankedSelect C (row 7) 1 true) else (rankedSelect C (row 7) 2 false)))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 0))))) else (if n < 141 then (if n < 139 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 0)) else (if n < 140 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 0)))) else (if n < 142 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 0)) else (if n < 143 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 0)) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1))))) else (if n < 153 then (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)))) else (if n < 154 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 3)) else (if n < 155 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 3)) else (if n < 158 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 3)))) else (if n < 160 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 3)) else (if n < 161 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5))))) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)))) else (if n < 178 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 7)) else (if n < 179 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 7)) else (if n < 182 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 7)))) else (if n < 184 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 7)) else (if n < 185 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 0))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 0)) else (if n < 188 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 0)))) else (if n < 190 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 0)) else (if n < 191 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 0)) else (if n < 194 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 1)))) else (if n < 196 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 1)) else (if n < 197 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 1))))) else (if n < 201 then (if n < 199 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 1)) else (if n < 200 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 1)))) else (if n < 202 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 3)) else (if n < 203 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 3)) else (if n < 206 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 3)))) else (if n < 208 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 3)) else (if n < 209 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 4))))) else (if n < 213 then (if n < 211 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 4)) else (if n < 212 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 4)))) else (if n < 214 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 4)) else (if n < 215 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 4)) else (if n < 218 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 5)))) else (if n < 220 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 5)) else (if n < 221 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 5))))) else (if n < 225 then (if n < 223 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 5)) else (if n < 224 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 5)))) else (if n < 226 then ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 7)) else (if n < 227 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 7)) else (if n < 230 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 7)))) else (if n < 232 then ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 7)) else (if n < 233 then ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 2))))) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 2)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 2)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 2)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 2)) else (if n < 242 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 3)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 3)))) else (if n < 244 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 3)) else (if n < 245 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 3)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 3))))) else (if n < 249 then (if n < 247 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 3)) else (if n < 248 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 3)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 3)))) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 4)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 4)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 4)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 4)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 5))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 5)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 5)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 5)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 5)) else (if n < 266 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 7)))) else (if n < 268 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 7)) else (if n < 269 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 7))))) else (if n < 273 then (if n < 271 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 7)) else (if n < 272 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 7)))) else (if n < 274 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 2)) else (if n < 275 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 2)) else (if n < 278 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 2)))) else (if n < 280 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 2)) else (if n < 281 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4))))) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)) else (if n < 298 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6)) else (if n < 299 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)) else (if n < 302 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)))) else (if n < 304 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)) else (if n < 305 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 7))))) else (if n < 309 then (if n < 307 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 7)) else (if n < 308 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 7)))) else (if n < 310 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 7)) else (if n < 311 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 7)) else (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 2)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 2)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 2)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 2)))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)))) else (if n < 346 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 7)) else (if n < 347 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 7)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 7)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 7)) else (if n < 350 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 7)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 7)))) else (if n < 352 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 7)) else (if n < 353 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 7)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 0))))) else (if n < 357 then (if n < 355 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 0)) else (if n < 356 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 0)))) else (if n < 358 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 0)) else (if n < 359 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 0)) else (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 1)))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 1)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 1))))) else (if n < 369 then (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 1)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 1)))) else (if n < 370 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 3)) else (if n < 371 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 3)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 3)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 3)) else (if n < 374 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 3)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 3)))) else (if n < 376 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 3)) else (if n < 377 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 3)) else ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 4))))) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 4)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 4)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 4)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 4)) else (if n < 386 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)))) else (if n < 388 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5)) else (if n < 389 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5))))) else (if n < 393 then (if n < 391 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)) else (if n < 392 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)))) else (if n < 394 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 6)) else (if n < 395 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 6)) else (if n < 398 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 6)))) else (if n < 400 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 6)) else (if n < 401 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0))))) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 6))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 6)) else (if n < 428 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 6)))) else (if n < 430 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 6)) else (if n < 431 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 6)) else (if n < 434 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 7)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 7)))) else (if n < 436 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 7)) else (if n < 437 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 7)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 7))))) else (if n < 441 then (if n < 439 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 7)) else (if n < 440 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 7)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 7)))) else (if n < 442 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 2)) else (if n < 443 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 2)) else (if n < 446 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 2)))) else (if n < 448 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 2)) else (if n < 449 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 3))))) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 3)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 3)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 3)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 3)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 4)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 4)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 4))))) else (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 4)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 4))))) else (if n < 474 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)) else (if n < 476 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)))) else (if n < 478 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6)) else (if n < 479 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6)) else (if n < 482 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 0)))) else (if n < 484 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 0)) else (if n < 485 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 0))))) else (if n < 489 then (if n < 487 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 0)) else (if n < 488 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 0)))) else (if n < 490 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 1)) else (if n < 491 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 1)) else (if n < 494 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 1)))) else (if n < 496 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 1)) else (if n < 497 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 3))))) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 3)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 3)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 3)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 3)) else (if n < 506 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 4)))) else (if n < 508 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 4)) else (if n < 509 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 4))))) else (if n < 513 then (if n < 511 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 4)) else (if n < 512 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 4)))) else (if n < 514 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 6)) else (if n < 515 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 6)) else (if n < 518 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 6)))) else (if n < 520 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 6)) else (if n < 521 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 7))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 7)) else (if n < 524 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 7)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 7)))) else (if n < 526 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 7)) else (if n < 527 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 7)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 7)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 7)) else (if n < 530 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)))) else (if n < 532 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true)) else (if n < 533 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true))))) else (if n < 537 then (if n < 535 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)) else (if n < 536 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)))) else (if n < 538 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 539 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)) else (if n < 542 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)))) else (if n < 544 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)) else (if n < 545 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)) else (if n < 548 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)))) else (if n < 550 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true)) else (if n < 551 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)) else (if n < 554 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)))) else (if n < 556 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 557 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 559 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 560 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 578 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 7) 0 false))) else (if n < 580 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 581 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 583 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 584 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 7) 3 false))))) else (if n < 594 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 596 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 598 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 599 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 602 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 604 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 605 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 607 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 608 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 650 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false))) else (if n < 652 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 653 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 656 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 658 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 659 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 662 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 664 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 665 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 668 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 670 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 671 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 684 then (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 674 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 6) 0 false)))) else (if n < 676 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 677 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 681 then (if n < 679 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 680 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 6) 3 false)))) else (if n < 682 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 683 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 7) 1 true)))))) else (if n < 687 then (if n < 685 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 686 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 688 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 698 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false))) else (if n < 700 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)) else (if n < 701 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)) else (if n < 704 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)))) else (if n < 706 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 5) 0 true)) else (if n < 707 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 5) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 5) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 5) 1 false)) else (if n < 710 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 5) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 5) 2 false)))) else (if n < 712 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 5) 3 true)) else (if n < 713 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 5) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 6) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 6) 0 false)) else (if n < 716 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 6) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 6) 1 false)))) else (if n < 718 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 6) 2 true)) else (if n < 719 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 6) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 6) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 726 then (if n < 723 then (if n < 721 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 6) 3 false)) else (if n < 722 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 724 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 725 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 727 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 728 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then (if n < 754 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 755 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)))) else (if n < 759 then (if n < 757 then ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 758 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 760 then ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then (if n < 778 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 779 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)))) else (if n < 786 then (if n < 783 then (if n < 781 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 782 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 784 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 785 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 788 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 790 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 791 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 794 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 7) 0 true)) else ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 7) 0 false)))) else (if n < 796 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 7) 1 true)) else (if n < 797 then ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 7) 1 false)) else ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 7) 2 true))))) else (if n < 799 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 7) 2 false)) else (if n < 800 then ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 7) 3 true)) else ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 7) 3 false)))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 822 then (if n < 819 then (if n < 818 then (lessPrefix C 0 1 1) else (lessPrefix C 0 1 2)) else (if n < 820 then (lessPrefix C 0 1 3) else (if n < 821 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))) else (if n < 825 then (if n < 823 then (lessPrefix C 0 1 6) else (if n < 824 then (lessPrefix C 0 1 7) else (lessPrefix C 0 1 8))) else (if n < 826 then (lessPrefix C 0 1 9) else (if n < 827 then (lessPrefix C 0 1 10) else (lessPrefix C 0 1 11))))) else (if n < 834 then (if n < 831 then (lessPrefix C 0 1 12) else (lessPrefix C 1 2 1)) else (if n < 835 then (lessPrefix C 1 2 2) else (lessPrefix C 1 2 3))))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 850 then (lessPrefix C 2 3 1) else (if n < 851 then (lessPrefix C 2 3 2) else (lessPrefix C 2 3 3)))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 870 then (if n < 867 then (rankedTap C 1) else (if n < 868 then (rankedTap C 2) else (if n < 869 then (rankedTap C 3) else (rankedWire C 0 false 1)))) else (if n < 873 then (if n < 872 then (rankedWire C 0 false 2) else (rankedWire C 0 true 2)) else (if n < 874 then (rankedWire C 0 false 3) else (rankedWire C 0 true 3)))) else (if n < 882 then (if n < 879 then (if n < 878 then (rankedWire C 1 false 2) else (rankedWire C 1 true 2)) else (if n < 880 then (rankedWire C 1 false 3) else (rankedWire C 1 true 3))) else (if n < 885 then (rankedWire C 2 false 1) else (if n < 886 then (rankedWire C 2 false 3) else (rankedWire C 2 true 3)))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then (rankedWire C 3 false 1) else (if n < 892 then (rankedWire C 3 false 2) else (rankedWire C 3 true 2))) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 1))) else (if n < 906 then (if n < 903 then (if n < 901 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 1)) else (if n < 902 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 1)) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 1)))) else (if n < 904 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 1)) else (if n < 905 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 1)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 2))))) else (if n < 909 then (if n < 907 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 2)) else (if n < 908 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 2)))) else (if n < 910 then ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 2)) else (if n < 911 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 915 then (if n < 913 then ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 3)) else (if n < 914 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 3)))) else (if n < 916 then ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 3))))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 954 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 2)) else (if n < 957 then (if n < 955 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 2)) else (if n < 956 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 2)))) else (if n < 959 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 3)))))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 972 then (if n < 966 then (if n < 963 then (if n < 961 then ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 3)) else (if n < 962 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 3)))) else (if n < 964 then ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 true 3)))) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 1))) else (if n < 978 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 2)) else (if n < 981 then (if n < 979 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 2)) else (if n < 980 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 2)))) else (if n < 983 then ((rankedSelect C (row 3) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 3))))))
noncomputable def part41 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 996 then (if n < 987 then (if n < 985 then ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 3)) else (if n < 986 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 3)))) else (if n < 988 then ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 3)))) else (if n < 1002 then (if n < 999 then ((rankedSelect C (row 4) 2 false) && (rankedWire C 2 false 1)) else ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 false 2))) else (if n < 1005 then (if n < 1003 then ((rankedSelect C (row 4) 0 true) && (rankedWire C 0 true 2)) else (if n < 1004 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 true 2)))) else (if n < 1006 then ((rankedSelect C (row 4) 3 false) && (rankedWire C 3 false 2)) else (if n < 1007 then ((rankedSelect C (row 4) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 4) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part42 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1011 then (if n < 1009 then ((rankedSelect C (row 4) 0 true) && (rankedWire C 0 true 3)) else (if n < 1010 then ((rankedSelect C (row 4) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 4) 1 true) && (rankedWire C 1 true 3)))) else (if n < 1012 then ((rankedSelect C (row 4) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 4) 2 true) && (rankedWire C 2 true 3))))
noncomputable def part43 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1050 then (if n < 1048 then ((rankedSelect C (row 6) 3 false) && (rankedWire C 3 false 1)) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 2))) else (if n < 1053 then (if n < 1051 then ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 true 2)) else (if n < 1052 then ((rankedSelect C (row 6) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 true 2)))) else (if n < 1054 then ((rankedSelect C (row 6) 3 false) && (rankedWire C 3 false 2)) else (if n < 1055 then ((rankedSelect C (row 6) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 6) 0 false) && (rankedWire C 0 false 3))))))
noncomputable def part44 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1068 then (if n < 1059 then (if n < 1057 then ((rankedSelect C (row 6) 0 true) && (rankedWire C 0 true 3)) else (if n < 1058 then ((rankedSelect C (row 6) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 6) 1 true) && (rankedWire C 1 true 3)))) else (if n < 1060 then ((rankedSelect C (row 6) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 6) 2 true) && (rankedWire C 2 true 3)))) else (if n < 1074 then ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 2)) else (if n < 1077 then (if n < 1075 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 2)) else (if n < 1076 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 2)))) else (if n < 1078 then ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 2)) else (if n < 1079 then ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 true 2)) else ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 3)))))))
noncomputable def part45 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1083 then (if n < 1081 then ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 3)) else (if n < 1082 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 3)))) else (if n < 1084 then ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 7) 2 true) && (rankedWire C 2 true 3))))
noncomputable def part46 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else if n < 624 then part25 C n else if n < 648 then part26 C n else if n < 672 then part27 C n else if n < 696 then part28 C n else if n < 720 then part29 C n else if n < 744 then part30 C n else if n < 768 then part31 C n else if n < 792 then part32 C n else if n < 816 then part33 C n else if n < 840 then part34 C n else if n < 864 then part35 C n else if n < 888 then part36 C n else if n < 912 then part37 C n else if n < 936 then part38 C n else if n < 960 then part39 C n else if n < 984 then part40 C n else if n < 1008 then part41 C n else if n < 1032 then part42 C n else if n < 1056 then part43 C n else if n < 1080 then part44 C n else if n < 1104 then part45 C n else part46 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (firstOff C 0 hc),
    toClause (firstOff C 1 hc),
    toClause (firstOff C 2 hc),
    toClause (firstOff C 3 hc),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 0 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 1 (by decide)),
    toClause (away C h 0 0 false 2 (by decide)),
    toClause (away C h 0 1 false 2 (by decide)),
    toClause (away C h 0 2 false 2 (by decide)),
    toClause (away C h 0 3 false 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 3 (by decide)),
    toClause (away C h 0 0 false 4 (by decide)),
    toClause (away C h 0 1 false 4 (by decide)),
    toClause (away C h 0 2 false 4 (by decide)),
    toClause (away C h 0 3 false 4 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 5 (by decide)),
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
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 0 6 (by decide)),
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
    toClause (covering C h 0 7 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (excludeSide C (row 1) 2),
    toClause (excludeSide C (row 1) 3)⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 1 (by decide)),
    toClause (away C h 1 0 true 2 (by decide)),
    toClause (away C h 1 1 true 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 1 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 1 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 1 5 (by decide)),
    toClause (away C h 1 0 false 6 (by decide)),
    toClause (away C h 1 0 true 6 (by decide)),
    toClause (away C h 1 1 false 6 (by decide)),
    toClause (away C h 1 1 true 6 (by decide)),
    toClause (away C h 1 2 false 6 (by decide)),
    toClause (away C h 1 3 false 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 1 7 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 1),
    toClause (excludeSide C (row 2) 2),
    toClause (away C h 2 0 true 0 (by decide)),
    toClause (away C h 2 1 true 0 (by decide)),
    toClause (away C h 2 2 false 0 (by decide)),
    toClause (away C h 2 2 true 0 (by decide)),
    toClause (away C h 2 3 false 0 (by decide))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 3 true 0 (by decide)),
    toClause (away C h 2 0 false 1 (by decide)),
    toClause (away C h 2 0 true 1 (by decide)),
    toClause (away C h 2 1 false 1 (by decide)),
    toClause (away C h 2 1 true 1 (by decide)),
    toClause (away C h 2 2 false 1 (by decide)),
    toClause (away C h 2 2 true 1 (by decide)),
    toClause (away C h 2 3 true 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 2 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 4 (by decide)),
    toClause (andRight _ _)⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 2 5 (by decide)),
    toClause (away C h 2 0 false 6 (by decide)),
    toClause (away C h 2 0 true 6 (by decide)),
    toClause (away C h 2 1 false 6 (by decide)),
    toClause (away C h 2 1 true 6 (by decide)),
    toClause (away C h 2 2 true 6 (by decide)),
    toClause (away C h 2 3 true 6 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 2 7 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (away C h 3 1 true 0 (by decide))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (away C h 3 3 true 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 2 (by decide)),
    toClause (away C h 3 0 false 3 (by decide)),
    toClause (away C h 3 0 true 3 (by decide)),
    toClause (away C h 3 1 false 3 (by decide)),
    toClause (away C h 3 1 true 3 (by decide)),
    toClause (away C h 3 2 true 3 (by decide)),
    toClause (away C h 3 3 true 3 (by decide)),
    toClause (andRight _ _)⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 4 (by decide)),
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
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 7 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (excludeSide C (row 4) 2),
    toClause (away C h 4 1 true 0 (by decide)),
    toClause (away C h 4 2 false 0 (by decide)),
    toClause (away C h 4 2 true 0 (by decide)),
    toClause (away C h 4 3 false 0 (by decide)),
    toClause (away C h 4 3 true 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (covering C h 4 1 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 2 (by decide)),
    toClause (away C h 4 0 false 3 (by decide)),
    toClause (away C h 4 0 true 3 (by decide)),
    toClause (away C h 4 1 false 3 (by decide)),
    toClause (away C h 4 1 true 3 (by decide)),
    toClause (away C h 4 2 false 3 (by decide)),
    toClause (away C h 4 2 true 3 (by decide)),
    toClause (away C h 4 3 true 3 (by decide)),
    toClause (away C h 4 0 false 4 (by decide)),
    toClause (away C h 4 0 true 4 (by decide)),
    toClause (away C h 4 1 false 4 (by decide)),
    toClause (away C h 4 1 true 4 (by decide)),
    toClause (away C h 4 2 false 4 (by decide))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 4 2 true 4 (by decide)),
    toClause (away C h 4 3 true 4 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 7 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 1),
    toClause (excludeSide C (row 5) 2),
    toClause (excludeSide C (row 5) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 5 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 1 (by decide)),
    toClause (away C h 5 0 true 2 (by decide)),
    toClause (away C h 5 1 true 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 5 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 5 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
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
    toClause (covering C h 5 5 (by decide))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 6 (by decide)),
    toClause (away C h 5 0 false 7 (by decide)),
    toClause (away C h 5 0 true 7 (by decide)),
    toClause (away C h 5 1 false 7 (by decide)),
    toClause (away C h 5 2 false 7 (by decide)),
    toClause (away C h 5 3 false 7 (by decide)),
    toClause (excludeSide C (row 6) 0)⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 0 (by decide)),
    toClause (away C h 6 2 false 1 (by decide))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 true 1 (by decide)),
    toClause (away C h 6 3 false 1 (by decide)),
    toClause (away C h 6 3 true 1 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 2 (by decide)),
    toClause (away C h 6 0 false 3 (by decide)),
    toClause (away C h 6 0 true 3 (by decide)),
    toClause (away C h 6 1 false 3 (by decide)),
    toClause (away C h 6 1 true 3 (by decide))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 false 3 (by decide)),
    toClause (away C h 6 2 true 3 (by decide)),
    toClause (away C h 6 3 false 3 (by decide)),
    toClause (away C h 6 3 true 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 4 (by decide)),
    toClause (away C h 6 0 false 5 (by decide)),
    toClause (away C h 6 0 true 5 (by decide)),
    toClause (away C h 6 1 true 5 (by decide))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 2 true 5 (by decide)),
    toClause (away C h 6 3 false 5 (by decide)),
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 6 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 7 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 1),
    toClause (excludeSide C (row 7) 2),
    toClause (away C h 7 0 true 0 (by decide)),
    toClause (away C h 7 1 true 0 (by decide)),
    toClause (away C h 7 2 false 0 (by decide)),
    toClause (away C h 7 2 true 0 (by decide)),
    toClause (away C h 7 3 false 0 (by decide))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 7 3 true 0 (by decide)),
    toClause (away C h 7 0 false 1 (by decide)),
    toClause (away C h 7 0 true 1 (by decide)),
    toClause (away C h 7 1 false 1 (by decide)),
    toClause (away C h 7 1 true 1 (by decide)),
    toClause (away C h 7 2 false 1 (by decide)),
    toClause (away C h 7 2 true 1 (by decide)),
    toClause (away C h 7 3 true 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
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
    toClause (andLeft _ _)⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 7 4 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 6 (by decide)),
    toClause (away C h 7 0 false 7 (by decide)),
    toClause (away C h 7 0 true 7 (by decide)),
    toClause (away C h 7 1 false 7 (by decide))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 7 1 true 7 (by decide)),
    toClause (away C h 7 2 false 7 (by decide)),
    toClause (away C h 7 2 true 7 (by decide)),
    toClause (away C h 7 3 true 7 (by decide)),
    toClause (excludeSide C (row 8) 0),
    toClause (excludeSide C (row 8) 1),
    toClause (excludeSide C (row 8) 2),
    toClause (excludeSide C (row 8) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 8 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (covering C h 8 4 (by decide)),
    toClause (away C h 8 0 false 5 (by decide)),
    toClause (away C h 8 0 true 5 (by decide)),
    toClause (away C h 8 1 false 5 (by decide)),
    toClause (away C h 8 2 false 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 8 6 (by decide))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 8 7 (by decide)),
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
    toClause (separating C h 0 1 (by decide)),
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
    toClause (separating C h 0 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (separating C h 0 4 (by decide)),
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
    toClause (separating C h 0 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 2 (by decide)),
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
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 3 (by decide)),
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
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 4 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 2 5 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (separating C h 2 6 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 7 (by decide)),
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 4 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 3 5 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 6 (by decide))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 7 (by decide)),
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
    toClause (separating C h 4 7 (by decide))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 5 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (separating C h 5 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 6 7 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) true (order C 3) false (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {0,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) false (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) false (order C 3) true (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 2 (order C 0) true (order C 1) true (order C 3) true (by have eq := mapRemaining (order C) {0,1,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide)))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 6) (bitPrefix C (order C 1) 6) (digit C (order C 0) 6) (digit C (order C 1) 6) (orderedPrefix C 0 1 (by decide) 6 (by decide)) (orderedPrefix C 0 1 (by decide) 7 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 7) (bitPrefix C (order C 1) 7) (digit C (order C 0) 7) (digit C (order C 1) 7) (orderedPrefix C 0 1 (by decide) 7 (by decide)) (orderedPrefix C 0 1 (by decide) 8 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 8) (bitPrefix C (order C 1) 8) (digit C (order C 0) 8) (digit C (order C 1) 8) (orderedPrefix C 0 1 (by decide) 8 (by decide)) (orderedPrefix C 0 1 (by decide) 9 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 9) (bitPrefix C (order C 1) 9) (digit C (order C 0) 9) (digit C (order C 1) 9) (orderedPrefix C 0 1 (by decide) 9 (by decide)) (orderedPrefix C 0 1 (by decide) 10 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 0) 10) (bitPrefix C (order C 1) 10) (digit C (order C 0) 10) (digit C (order C 1) 10) (orderedPrefix C 0 1 (by decide) 10 (by decide)) (orderedPrefix C 0 1 (by decide) 11 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 11) (bitPrefix C (order C 1) 11) (digit C (order C 0) 11) (digit C (order C 1) 11) (orderedPrefix C 0 1 (by decide) 11 (by decide)) (orderedPrefix C 0 1 (by decide) 12 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 12) (bitPrefix C (order C 1) 12) (digit C (order C 0) 12) (digit C (order C 1) 12) (orderedPrefix C 0 1 (by decide) 12 (by decide)) (orderedPrefix C 0 1 (by decide) 13 (by decide)))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext1 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 3) (bitPrefix C (order C 3) 3) (digit C (order C 2) 3) (digit C (order C 3) 3) (orderedPrefix C 2 3 (by decide) 3 (by decide)) (orderedPrefix C 2 3 (by decide) 4 (by decide))),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause1 C (row 0) false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause2 C (row 0) false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock61 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block61, ClauseSat (model C) c := by
  simp only [block61,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause3 C (row 0) false),
    toClause (tapClause C (row 2) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 2 false),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 2 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _)⟩
theorem satBlock62 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block62, ClauseSat (model C) c := by
  simp only [block62,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 2) 3 2 true),
    toClause (tapClause C (row 2) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 2 3 true),
    toClause (tapClause C (row 3) 1),
    toClause (andIntro _ _)⟩
theorem satBlock63 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block63, ClauseSat (model C) c := by
  simp only [block63,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 3) 0 1 false),
    toClause (tapClause C (row 3) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 3 2 true),
    toClause (tapClause C (row 3) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 false)⟩
theorem satBlock64 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block64, ClauseSat (model C) c := by
  simp only [block64,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 2 1 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock65 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block65, ClauseSat (model C) c := by
  simp only [block65,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause2 C (row 4) false),
    toClause (sourceClause2 C (row 4) true),
    toClause (tapClause C (row 4) 3),
    toClause (andLeft _ _)⟩
theorem satBlock66 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block66, ClauseSat (model C) c := by
  simp only [block66,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 0 3 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 1 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _)⟩
theorem satBlock67 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block67, ClauseSat (model C) c := by
  simp only [block67,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 4) 2 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 4) 2 3 true),
    toClause (sourceClause3 C (row 4) true),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 3 1 false),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 3 2 false),
    toClause (andLeft _ _)⟩
theorem satBlock68 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block68, ClauseSat (model C) c := by
  simp only [block68,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 3 2 true),
    toClause (sourceClause2 C (row 6) false),
    toClause (sourceClause2 C (row 6) true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 6) 2 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _)⟩
theorem satBlock69 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block69, ClauseSat (model C) c := by
  simp only [block69,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 6) 2 3 true),
    toClause (sourceClause3 C (row 6) false),
    toClause (sourceClause3 C (row 6) true),
    toClause (tapClause C (row 7) 2),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 2 true),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 2 false),
    toClause (andRight _ _),
    toClause (andIntro _ _)⟩
theorem satBlock70 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block70, ClauseSat (model C) c := by
  simp only [block70,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 7) 1 2 true),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 3 2 true),
    toClause (sourceClause2 C (row 7) true),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 3 false),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 0 3 true),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 3 false),
    toClause (andRight _ _)⟩
theorem satBlock71 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block71, ClauseSat (model C) c := by
  simp only [block71,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 7) 1 3 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 2 3 false),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 7) 2 3 true),
    toClause (sourceClause3 C (row 7) true)⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc, satBlock61 C h he hc, satBlock62 C h he hc, satBlock63 C h he hc, satBlock64 C h he hc, satBlock65 C h he hc, satBlock66 C h he hc, satBlock67 C h he hc, satBlock68 C h he hc, satBlock69 C h he hc, satBlock70 C h he hc, satBlock71 C h he hc⟩
end PEqualNP.Outside.L_meta_138077.Graph

namespace PEqualNP.Outside.L_meta_138077.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138077.Graph

theorem PEqualNP.Outside.L_meta_138077 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138077.Graph.ruleOut C small sep
