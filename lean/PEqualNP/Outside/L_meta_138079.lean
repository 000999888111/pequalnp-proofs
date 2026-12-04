import Mathlib.Data.Fin.Tuple.Sort
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138079.Graph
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

end PEqualNP.Outside.L_meta_138079.Graph
namespace PEqualNP.Outside.L_meta_138079.Graph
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
end PEqualNP.Outside.L_meta_138079.Graph

namespace PEqualNP.Outside.L_meta_138079.Graph.Counting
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


end PEqualNP.Outside.L_meta_138079.Graph.Counting
namespace PEqualNP.Outside.L_meta_138079.Graph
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
end PEqualNP.Outside.L_meta_138079.Graph
namespace PEqualNP.Outside.L_meta_138079.Graph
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
end PEqualNP.Outside.L_meta_138079.Graph
namespace PEqualNP.Outside.L_meta_138079.Graph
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
end PEqualNP.Outside.L_meta_138079.Graph
namespace PEqualNP.Outside.L_meta_138079.Certificate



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

end PEqualNP.Outside.L_meta_138079.Certificate

namespace PEqualNP.Outside.L_meta_138079.Certificate
def block0 : List (List Nat) := [[133], [137], [141], [145], [275,2], [277,132], [279,34], [281,136], [283,66], [285,140], [287,142], [287,98], [289,144], [274,276,278,280,282,284,286,288], [291,4], [293,132]]
def block1 : List (List Nat) := [[295,36], [297,136], [299,138], [299,68], [301,140], [303,142], [303,100], [305,144], [290,292,294,296,298,300,302,304], [307,6], [309,132], [311,38], [313,136], [315,70], [317,140], [319,102]]
def block2 : List (List Nat) := [[321,144], [306,308,310,312,314,316,318,320], [323,8], [325,132], [327,40], [329,136], [331,72], [333,140], [335,104], [337,144], [322,324,326,328,330,332,334,336], [131,11], [135,43], [139,75], [143,107], [339,130]]
def block3 : List (List Nat) := [[339,12], [341,132], [343,44], [345,136], [347,138], [347,76], [349,140], [351,108], [353,144], [338,340,342,344,346,348,350,352], [355,14], [357,132], [359,134], [359,46], [361,136], [363,78]]
def block4 : List (List Nat) := [[365,140], [367,110], [369,144], [354,356,358,360,362,364,366,368], [147,149], [151,153], [155,67], [157,83], [159,99], [161,115], [371,4], [373,20], [375,150], [375,36], [377,152], [377,52]]
def block5 : List (List Nat) := [[379,154], [379,68], [381,156], [381,84], [383,158], [385,160], [385,116], [384,161,117], [370,372,374,376,378,380,382,384], [163,165], [167,169], [171,173], [171,67], [173,83], [175,99], [177,115]]
def block6 : List (List Nat) := [[163,5], [165,21], [167,37], [169,53], [171,69], [173,85], [177,117], [467,162], [467,6], [469,164], [469,22], [471,166], [471,38], [473,168], [473,54], [475,170]]
def block7 : List (List Nat) := [[477,172], [477,86], [479,174], [481,176], [481,118], [466,468,470,472,474,476,478,480], [499,162], [501,26], [503,42], [505,168], [507,170], [509,172], [511,106], [513,176], [498,500,502,504,506,508,510,512], [163,13]]
def block8 : List (List Nat) := [[165,29], [167,45], [169,61], [173,93], [177,125], [515,162], [515,14], [517,164], [517,30], [519,166], [521,62], [523,170], [525,172], [527,174], [529,176], [529,126]]
def block9 : List (List Nat) := [[514,516,518,520,522,524,526,528], [179,181], [183,185], [187,67], [189,83], [191,99], [193,115], [179,5], [181,21], [183,37], [185,53], [187,69], [189,85], [193,117], [179,7], [181,23]]
def block10 : List (List Nat) := [[183,39], [185,55], [189,87], [193,119], [563,178], [565,26], [567,182], [569,58], [571,186], [573,188], [575,106], [577,192], [562,564,566,568,570,572,574,576], [579,178], [579,12], [581,180]]
def block11 : List (List Nat) := [[581,28], [583,44], [585,184], [585,60], [587,186], [589,188], [591,190], [593,192], [593,124], [578,580,582,584,586,588,590,592], [595,178], [595,14], [597,180], [597,30], [599,182], [599,46]]
def block12 : List (List Nat) := [[601,184], [601,62], [603,186], [605,188], [605,94], [607,190], [609,192], [594,596,598,600,602,604,606,608], [195,197], [199,201], [203,205], [207,209], [627,2], [629,18], [631,34], [633,50]]
def block13 : List (List Nat) := [[635,66], [637,82], [639,206], [641,114], [626,628,630,632,634,636,638,640], [643,4], [645,20], [647,36], [649,52], [651,202], [653,84], [655,100], [657,208], [657,116], [642,644,646,648,650,652,654,656], [659,194]]
def block14 : List (List Nat) := [[661,22], [663,198], [665,54], [667,70], [669,204], [669,86], [671,102], [673,208], [673,118], [658,660,662,664,666,668,670,672], [195,9], [199,41], [203,73], [675,10], [677,26], [679,42]]
def block15 : List (List Nat) := [[681,200], [683,74], [685,204], [687,106], [689,208], [674,676,678,680,682,684,686,688], [195,13], [199,45], [201,61], [203,77], [207,109], [691,194], [693,30], [695,198], [695,46], [697,62]]
def block16 : List (List Nat) := [[699,78], [701,204], [703,110], [705,208], [705,126], [690,692,694,696,698,700,702,704], [211,213], [223,225], [723,2], [725,18], [727,34], [729,50], [731,218], [731,66], [733,220], [733,82]]
def block17 : List (List Nat) := [[735,222], [737,224], [737,114], [722,724,726,728,730,732,734,736], [217,53], [219,69], [221,85], [223,101], [225,117], [211,7], [215,39], [217,55], [219,71], [221,87], [223,103], [213,27]]
def block18 : List (List Nat) := [[217,59], [221,91], [755,210], [757,28], [759,44], [761,216], [763,218], [765,220], [765,92], [767,108], [769,224], [754,756,758,760,762,764,766,768], [227,229], [231,233], [235,237], [239,241]]
def block19 : List (List Nat) := [[803,2], [805,18], [807,34], [809,50], [811,66], [813,82], [815,238], [817,114], [802,804,806,808,810,812,814,816], [819,4], [821,20], [823,36], [825,52], [827,234], [829,84], [831,100]]
def block20 : List (List Nat) := [[833,240], [833,116], [818,820,822,824,826,828,830,832], [835,226], [835,6], [837,228], [837,22], [839,230], [841,54], [843,70], [845,236], [845,86], [847,102], [849,240], [849,118], [834,836,838,840,842,844,846,848]]
def block21 : List (List Nat) := [[227,9], [231,41], [239,105], [851,10], [853,228], [855,230], [857,58], [859,74], [861,236], [863,106], [865,240], [850,852,854,856,858,860,862,864], [867,226], [867,12], [869,28], [871,230]]
def block22 : List (List Nat) := [[873,60], [875,76], [877,236], [877,92], [879,108], [881,240], [866,868,870,872,874,876,878,880], [227,15], [229,31], [231,47], [233,63], [235,79], [239,111], [243,245], [251,253], [255,257]]
def block23 : List (List Nat) := [[899,2], [901,18], [903,34], [905,50], [907,250], [907,66], [909,82], [911,254], [913,114], [898,900,902,904,906,908,910,912], [915,4], [917,20], [919,36], [921,52], [923,250], [923,68]]
def block24 : List (List Nat) := [[925,252], [925,84], [927,254], [927,100], [929,256], [929,116], [914,916,918,920,922,924,926,928], [243,7], [247,39], [251,71], [255,103], [243,9], [251,73], [947,242], [949,28], [951,246]]
def block25 : List (List Nat) := [[953,60], [955,76], [957,252], [959,108], [961,256], [946,948,950,952,954,956,958,960], [963,242], [965,30], [967,246], [969,62], [971,78], [973,252], [975,110], [977,256], [962,964,966,968,970,972,974,976], [259,261]]
def block26 : List (List Nat) := [[263,265], [267,67], [269,83], [271,99], [273,115], [259,5], [261,21], [263,37], [265,53], [267,69], [269,85], [273,117], [995,258], [995,6], [997,260], [997,22]]
def block27 : List (List Nat) := [[999,262], [999,38], [1001,264], [1001,54], [1003,266], [1005,268], [1005,86], [1007,270], [1009,272], [994,996,998,1000,1002,1004,1006,1008], [1027,10], [1029,260], [1031,262], [1033,264], [1035,266], [1037,90]]
def block28 : List (List Nat) := [[1039,106], [1041,272], [1026,1028,1030,1032,1034,1036,1038,1040], [1043,258], [1043,12], [1045,260], [1045,28], [1047,262], [1047,44], [1049,264], [1049,60], [1051,266], [1053,268], [1055,270], [1057,272], [1057,124]]
def block29 : List (List Nat) := [[1042,1044,1046,1048,1050,1052,1054,1056], [259,15], [261,31], [263,47], [265,63], [269,95], [273,127], [1075,148], [1077,132], [1079,152], [1081,136], [1083,156], [1085,140], [1087,160], [1089,144], [1074,1076,1078,1080,1082,1084,1086,1088]]
def block30 : List (List Nat) := [[1091,164], [1093,132], [1095,168], [1097,136], [1099,172], [1101,140], [1103,176], [1105,144], [1090,1092,1094,1096,1098,1100,1102,1104], [1107,180], [1109,132], [1111,134], [1111,184], [1113,136], [1115,188], [1117,140]]
def block31 : List (List Nat) := [[1119,192], [1121,144], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,196], [1125,132], [1127,200], [1129,136], [1131,204], [1133,140], [1135,208], [1137,144], [1122,1124,1126,1128,1130,1132,1134,1136], [1155,228], [1157,132], [1159,232], [1161,136]]
def block32 : List (List Nat) := [[1163,236], [1165,140], [1167,240], [1169,144], [1154,1156,1158,1160,1162,1164,1166,1168], [1187,260], [1189,132], [1191,264], [1193,136], [1195,268], [1197,140], [1199,272], [1201,144], [1186,1188,1190,1192,1194,1196,1198,1200], [1203,146], [1203,164]]
def block33 : List (List Nat) := [[1205,148], [1205,162], [1207,150], [1207,168], [1209,152], [1209,166], [1211,154], [1211,172], [1213,156], [1213,170], [1215,158], [1217,174], [1202,1204,1206,1208,1210,1212,1214,1216], [1219,146], [1219,180], [1221,148]]
def block34 : List (List Nat) := [[1221,178], [1223,150], [1223,184], [1225,152], [1225,182], [1227,154], [1227,188], [1229,156], [1229,186], [1231,158], [1233,190], [1218,1220,1222,1224,1226,1228,1230,1232], [1299,146], [1299,260], [1301,148], [1301,258]]
def block35 : List (List Nat) := [[1303,150], [1303,264], [1305,152], [1305,262], [1307,154], [1307,268], [1309,156], [1309,266], [1311,158], [1313,270], [1298,1300,1302,1304,1306,1308,1310,1312], [1315,162], [1315,180], [1317,164], [1317,178], [1319,166]]
def block36 : List (List Nat) := [[1319,184], [1318,167,185], [1321,168], [1321,182], [1323,170], [1323,188], [1325,172], [1325,186], [1327,174], [1329,190], [1314,1316,1318,1320,1322,1324,1326,1328], [1331,162], [1333,194], [1335,166], [1335,200], [1337,168]]
def block37 : List (List Nat) := [[1337,198], [1339,170], [1341,172], [1343,174], [1345,176], [1330,1332,1334,1336,1338,1340,1342,1344], [1347,162], [1347,212], [1349,164], [1349,210], [1351,166], [1351,216], [1353,168], [1353,214], [1355,170], [1357,172]]
def block38 : List (List Nat) := [[1357,218], [1359,174], [1361,176], [1361,222], [1346,1348,1350,1352,1354,1356,1358,1360], [1395,162], [1395,260], [1394,163,261], [1397,164], [1397,258], [1399,166], [1399,264], [1401,168], [1401,262], [1403,170], [1403,268]]
def block39 : List (List Nat) := [[1405,172], [1405,266], [1407,174], [1409,270], [1394,1396,1398,1400,1402,1404,1406,1408], [1411,178], [1411,196], [1413,180], [1413,194], [1415,182], [1415,200], [1417,184], [1417,198], [1419,186], [1421,188], [1423,190]]
def block40 : List (List Nat) := [[1425,192], [1410,1412,1414,1416,1418,1420,1422,1424], [1427,178], [1427,212], [1429,180], [1429,210], [1431,182], [1433,184], [1433,214], [1435,186], [1437,188], [1437,218], [1439,190], [1441,192], [1441,222], [1426,1428,1430,1432,1434,1436,1438,1440]]
def block41 : List (List Nat) := [[1459,178], [1461,242], [1463,182], [1465,246], [1467,186], [1469,188], [1471,190], [1473,192], [1458,1460,1462,1464,1466,1468,1470,1472], [1475,178], [1475,260], [1477,180], [1477,258], [1479,182], [1479,264], [1481,184]]
def block42 : List (List Nat) := [[1481,262], [1483,186], [1483,268], [1485,188], [1485,266], [1487,190], [1489,270], [1474,1476,1478,1480,1482,1484,1486,1488], [1523,194], [1525,242], [1527,198], [1529,246], [1531,252], [1533,204], [1535,256], [1537,208]]
def block43 : List (List Nat) := [[1522,1524,1526,1528,1530,1532,1534,1536], [1571,244], [1573,212], [1575,214], [1577,246], [1579,218], [1581,220], [1583,256], [1585,224], [1570,1572,1574,1576,1578,1580,1582,1584], [1587,210], [1587,260], [1589,212], [1589,258], [1591,214], [1591,264]]
def block44 : List (List Nat) := [[1593,216], [1593,262], [1595,218], [1595,268], [1597,266], [1599,222], [1599,272], [1601,270], [1586,1588,1590,1592,1594,1596,1598,1600], [1619,226], [1621,258], [1623,230], [1625,262], [1627,268], [1629,266], [1631,272]]
def block45 : List (List Nat) := [[1633,270], [1618,1620,1622,1624,1626,1628,1630,1632], [3,35,67], [19,35,67], [19,51,67], [19,51,83], [35,67,99], [51,67,99], [51,83,99], [5,37,69], [21,37,69], [53,85,101], [3,34], [1651,34], [1650,19,50], [1653,1650,50]]
def block46 : List (List Nat) := [[1652,5,36], [1655,1652,36], [1654,21,52], [1657,1654,52], [1656,7,38], [1659,1656,38], [1658,23,54], [35,66], [1683,66], [1682,51,82], [1685,1682,82], [1684,37,68], [1687,1684,68], [1686,53,84], [67,98], [1715,67]]
def block47 : List (List Nat) := [[1714,83,114], [1717,1714,114], [1716,69,100], [1746,1748,1750,1752], [1747,130,132], [1827,1758], [1829,132], [1831,1770], [1833,136], [1835,1798], [1837,144], [139,1750,1826,1828,1830,1832,1834,1836], [1839,1762], [1841,132], [1843,1774], [1845,136]]
def block48 : List (List Nat) := [[1847,1786], [1849,140], [143,1752,1838,1840,1842,1844,1846,1848], [1875,1758], [1877,148], [1877,1760], [1879,1770], [1881,152], [1881,1772], [1883,158], [1885,160], [1885,1800], [155,1750,1874,1876,1878,1880,1882,1884], [157,1750,1874,1876,1878,1880,1882,1884], [1753,158,160], [1887,1762]]
def block49 : List (List Nat) := [[1889,1764], [1891,1774], [1890,151,1775], [1891,158,160], [1893,1776], [1895,154], [1895,1786], [1894,155,1787], [1895,158,160], [1897,156], [1896,157,1789], [1897,158,160], [161,1752,1886,1888,1890,1892,1894,1896], [1751,170,172], [1922,163,1759], [1923,170,172]]
def block50 : List (List Nat) := [[1924,165,1761], [1925,170,172], [1926,167,1771], [1927,170,172], [1928,169,1773], [1929,170,172], [1933,176], [1932,177,1801], [1933,170,172], [1934,163,1763], [1935,174,176], [1936,165,1765], [1937,174,176], [1938,167,1775], [1939,174,176], [1940,169,1777]]
def block51 : List (List Nat) := [[1941,174,176], [1943,170], [1942,171,1787], [1943,174,176], [1944,173,1789], [1945,174,176], [1751,186,188], [1970,179,1759], [1971,186,188], [1972,181,1761], [1973,186,188], [1974,183,1771], [1975,186,188], [1976,185,1773], [1977,186,188], [1981,192]]
def block52 : List (List Nat) := [[1980,193,1801], [1981,186,188], [1753,190,192], [1982,179,1763], [1983,190,192], [1984,181,1765], [1985,190,192], [1986,183,1775], [1987,190,192], [1988,185,1777], [1989,190,192], [1991,186], [1990,187,1787], [1991,190,192], [1992,189,1789], [1993,190,192]]
def block53 : List (List Nat) := [[1747,210,212], [1751,218,220], [2067,1758], [2069,212], [2069,1760], [2071,214], [2071,1770], [2073,1772], [2075,222], [2074,223,1799], [2075,218,220], [2077,224], [2077,1800], [219,1750,2066,2068,2070,2072,2074,2076], [221,1750,2066,2068,2070,2072,2074,2076], [2079,1762]]
def block54 : List (List Nat) := [[2079,222,224], [2081,1764], [2083,1774], [2083,222,224], [2085,216], [2085,1776], [2087,218], [2087,1786], [2086,219,1787], [2087,222,224], [2089,220], [2089,1788], [223,1752,2078,2080,2082,2084,2086,2088], [225,1752,2078,2080,2082,2084,2086,2088], [2163,1758], [2165,1760]]
def block55 : List (List Nat) := [[2167,1770], [2169,1772], [2171,1798], [2173,256], [253,1750,2162,2164,2166,2168,2170,2172], [2175,1762], [2177,1764], [2179,1774], [2181,1776], [2183,1786], [2185,252], [257,1752,2174,2176,2178,2180,2182,2184], [1749,262,264], [1751,266,268], [2211,258], [2211,1758]]
def block56 : List (List Nat) := [[2210,259,1759], [2211,266,268], [2213,260], [2213,1760], [2212,261,1761], [2213,266,268], [2215,262], [2215,1770], [2214,263,1771], [2215,266,268], [2217,264], [2217,1772], [2216,265,1773], [2217,266,268], [2219,270], [2221,272]]
def block57 : List (List Nat) := [[2220,273,1801], [2221,266,268], [267,1750,2210,2212,2214,2216,2218,2220], [269,1750,2210,2212,2214,2216,2218,2220], [1753,270,272], [2222,259,1763], [2223,270,272], [2224,261,1765], [2225,270,272], [2226,263,1775], [2227,270,272], [2228,265,1777], [2229,270,272], [2230,267,1787], [2231,270,272], [2232,269,1789]]
def block58 : List (List Nat) := [[2233,270,272]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58
def keys_0 : List Nat := [
1421749628445954291,
1419235673912861594,
1429650385875993605,
1183626756201165732,
1410815050571453290,
1265009090790785156,
1269479579103855469,
1414440154920776605,
1367462558033297790,
1417813599690187584,
1400362005389889843,
1417562148715381061,
1411623755835405539,
1293970376316440939,
1430179306717773996,
1153552899229184001,
1212878837067976741,
1161366390570049658,
1170376184324833315,
1228923196089733335,
1339857449481629712,
1309178200007545593,
1447151648770789909,
1464286299770769830,
1443175613719737424,
1225852187083871310,
1475284651868074502,
1327760288187094134,
1362694048732758638,
1176006783634866194,
1257638518671089870,
1226126509190889479,
1503404386365083756,
1504287920449504447,
1477226671530423307,
1389697425818117251,
1477508074832020005,
1340161138703335974,
1289776628581385038,
1306081224117256737,
1421473309128291054,
1219982659309016008,
1190425094326767856,
1221055976766693540,
1279067790779757191,
1506789643618726548,
1472722523268936218,
1505695914157760986,
1502584502630585569,
1235733020331742438,
1362977439162528000,
1363789359813710292,
1422339380439639090,
1440602897217295303,
1154625954023281157,
1158286916723015693,
1317101960291823739,
1494689174388839691,
1389417467569529659,
1386040317505938624,
1422031654152598244,
1199435192117232582,
1198588074021089473,
1207537411811688611,
1285526939784806870,
1254276210516845630,
1343790338051883428,
1513517144344813929,
1512452894888015104,
1363538269820666889,
1360973785110856289,
1375047808841045044,
1238793510645850869,
1425736595685463245,
1229271395716620784]

def keys_1 : List Nat := [
1163685040846078225,
1293693288712618069,
1181375701348290680,
1317323032240201933,
1453609777789035237,
1452765490215826471,
1337081199419765806,
1462056226484687944,
1172065859066220746,
1246658655432806616,
1342126222989295636,
1473318308600067207,
1444899920679912072,
1493586030511620571,
1493858640259314904,
1456687037919847612,
1332584053667206307,
1333424970130309760,
1517461017123161221,
1409695006066590440,
1404059386539082417,
1198018320624427185,
1195153830032569193,
1196329676453507993,
1498020355284501425,
1399577987345859484,
1416706041356780354,
1325248109805515219,
1191828829010097030,
1420612331087905650,
1313442106251596712,
1345209339361636930,
1314245914750120593,
1348032806250635758,
1347742955802944082,
1316498331713692304,
1369697034801865160,
1315372924133929644,
1314527458429522692,
1161934754044539375,
1176286276165578803,
1200774245928988700,
1300739443396718761,
1299887256089944907,
1353372378748466198,
1451076218591662791,
1319323810190377670,
1221609035244298973,
1186422595260806170,
1267228315925090357,
1382609212077269109,
1487928348930954294,
1445699402821739681,
1276242256250516089,
1241330159216689658,
1281869487236260301,
1289469724293452146,
1288062427541156324,
1170940646422102116,
1211471324829212738,
1157157445227950289,
1509637045407929588,
1499223020907984114,
1500064215351465167,
1356196005207622467,
1450491075870319315,
1355055459461894606,
1474726164049511134,
1378719493637923963,
1423203400220656655,
1428833793389016001,
1423711993051849898,
1217380992347185351,
1291438341648367863,
1297635039761437352]

def keys_2 : List Nat := [
1430749335431864356,
1253753255604606164,
1180250637231084464,
1399219134436635547,
1171221311696077750,
1188127118329094848,
1277363960845213862,
1302415309640925608,
1489595885918814991,
1190929973823386795,
1203601916216320220,
1247511325459345586,
1215142735788605775,
1242169014597874090,
1230909182594098331,
1204166790768206075,
1309442625577148597,
1230629975507509547,
1231509311610167571,
1360736362876334382,
1376444460602192275,
1376154462746911124,
1518293973500498384,
1226748578245935367,
1290584077165232436,
1470502665729634670,
1471347031640798313,
1349720422549803706,
1466795605017486008,
1467127295390528653,
1223089056847618335,
1258218934462111992,
1467349744416252942,
1379235153096008847,
1245830996928103203,
314949550547262]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
1153484454897340417,
1522779830163292537,
1525685243071325476,
1258474895756690734,
1618031896950734884,
1185060298306879524,
1152926249388109824,
1257067864466599944,
1259907978028867956,
1356991549918413182,
1156299216558010368,
1356759003425669843,
1359574452419789526,
1215459458486895328,
1569042974862536704,
1571858411998193096,
1152926249119711232,
1157988055566372881,
1215691730084122803,
1172361626435715173,
1152939719680675840,
1159395431018926102,
1204433074613003555,
1158946141551722681,
1153012695788683316,
1525314822945837083,
1205366904068243626,
1152932846055317504,
1523626247964807199,
1152947824720085170,
1162773131615703074,
1411036669591326887,
1153023828562018324,
1358682530086973480,
1165024940802613248,
1570351918726817229,
1152940128340017338,
1166150829923094574,
1680690384474550445,
1152934630848988894,
1167276729040531506,
1206123848618632487,
1200305577570336853,
1168402632654675968,
1228642121633058989,
1648446451031736405,
1153043307077804032,
1169810004603097147,
1547645652682884466,
1170091501814277500,
1176296916711899311,
1152934036365377536,
1171498882773119041,
1524191603094226375,
1204814675041059000,
1152932798039093248,
1173469179836764232,
1152941640655044899,
1174313603442045003,
1237947430911230242,
1152928381638332416,
1152940200841547854,
1175720980339216463,
1524755652558873975,
1226769723459371190,
1152923993926619136,
1177409829544398934,
1645790373580263687,
1214570777979568298,
1167621495577378885,
1152929549366185984,
1180224579311439966,
1682945620268951343,
1152933898893012992,
1181913457179717734]

def boundaryWords1_1 : List Nat := [
1193179573109319475,
1153048391672063704,
1182757853280579689,
1204438847048597667,
1172082351975432231,
1167562945392467968,
1152927210957897728,
1152940200843473009,
1153042661398732914,
1490418110581829747,
1227327039002902800,
1152927292562309120,
1187542927363764345,
1545587755772760289,
1152939532615159808,
1152939925898408066,
1153042386520776835,
1191483576518127748,
1227312745670509745,
1489084422875033600,
1489293722507740334,
1152931265138131212,
1193453904412717199,
1468464986543801645,
1194579819900776448,
1152997717006353497,
1195424229114589334,
1467902448907289687,
1464871785110438080,
1467687238199772246,
1205915425028703328,
1196831619513167872,
1152996892506850381,
1463399330319978654,
1201410725990367408,
1460930189084725248,
1463745626218210376,
1202742600231710720,
1695898966749234243,
1461148904892055722,
1200623269841993896,
1205411711717213933,
1205130168037802172,
1153018333419800301,
1176015853000847544,
1199659819761270852,
1207260331324424261,
1228458712838963315,
1152934448783495168,
1213438625238446294,
1229779016656302257,
1200904676719984755,
1200904539297808556,
1200060183103930540,
1199497095728334571,
1202031401327658721,
1200061007787983024,
1168415345204004591,
1152936910135373824,
1152925105775939813,
1152934426997125365,
1153043209878462710,
1152924116071186679,
1545393852863762684,
1176862068876248436,
1152923088192552960,
1226667978075009285,
1738689004371380261,
1652401260390778596,
1680525872682016768,
1683349722333800276,
1152925149575569408,
1152934701942190355,
1153043484756418836,
1153044309457264919]

def boundaryWords1_2 : List Nat := [
1153044309188632866,
1213459240447521064,
1206538575726772263,
1197515021253345472,
1214426472245100704,
1152932531349442560,
1152936901502726454,
1152934701942182199,
1153042797259456824,
1242149075350565178,
1242430550154340247,
1244119427043080374,
1239115947329151058,
1244963823907619736,
1739095377500274911,
1245526806984026148,
1246371198257407637,
1246652701464025024,
1698161486800834825,
1780915404832178350,
1226972925543907598,
1153037165442105391,
1256504326042587502,
1554330247603381655,
1557218138923820436,
1556300641164985758,
1167852397716832470,
1172064373898252288,
1152936795145052160,
1266637424700764563,
1548421747000133657,
1228453218619490476,
1261011492616634368,
1261011492650192896,
1271703952816754688,
1699293502741610977,
1286651324322742446,
1200624098602909866,
1284683824147465969,
1287499261899801046,
1170672645981602272,
1206977790207524864,
1153042485599760384,
1153043622228935106,
1281837044293390793,
1557432725819745697,
1207063732820115644,
1152940213234675712,
1289718347755074012,
1781488593987674715,
1781207187730792718,
1740956334786859277,
1212129458337611996,
1152933760616869888,
1199953393809568257,
1627523637152526712,
1627805180848586805,
1359278190505510548,
1153020400809017564,
1302666195880235538,
1436403571075195347,
1433901992641658880,
1436717429773214696,
1152939525872390144,
1324377080101990942,
1320721419222384832,
1323536857159795286,
1205880384655458912,
1737946906511966208,
1740784639779416096,
1152923024306114560,
1309140117320725034,
1206161644330844633,
1434722486515355716,
1204754211900751926]

def boundaryWords1_3 : List Nat := [
1152921933619789824,
1167562946432955041,
1152921989185941504,
1737599525782368932,
1651274544742138080,
1734569069286371328,
1737406115223791636,
1152924675755589632,
1546449109249241903,
1385419841683800442,
1204191127528276965,
1152925775300984832,
1152925079177741141,
1393864087693513559,
1215216191311685671,
1177161153470529623,
1152927431348244480,
1517713076018795791,
1738197179069489757,
1739323147696341214,
1167929426010046686,
68719890517]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3

noncomputable def boundary1 := decodeF (unpack 12 boundaryWords1)
def segment0_0 : List Nat := [
1192628855219998875,
1232297453092934504,
1153048582827708557,
1471893690779226394,
1263882777339731968,
1399503278382776637,
1192628855220392870,
1232297453898167149,
1152996080174424205,
1241050331258343706,
1415598133316976640,
1400910378086433961,
1191501718362821493,
1227230903175160690,
1152996892493688969,
1477785973760233736,
1481201336422261892,
1402388132132816016,
1191501718362624147,
1469939587903955831,
1152999588962411624,
1455273060952626040,
1458677701912257588,
1403790284420023360,
1191501718359479166,
1227230903445029756,
1248646229730513033,
1152945699736101206,
1405147081853997950,
1193754823843123593,
1232578941555417985,
1152945768390729873,
1256848733137080603,
1323275715479711744,
1406540427695228049,
1193754823846400145,
1232578942096647046,
1152996351613104273,
1670016821795295515,
1310328210148405248,
1407947802578780449,
1193754823843189645,
1232578928136758155,
1244141531698872465,
1246956967232307526,
1346075879011831808,
1409354627387753529,
1236821256092917835,
1409928583329087790,
1262478153989300525,
1254840191195431266,
1256848718055268716,
1232297454164513685,
1152942745572696205,
1465087439680327922,
1311455140645904384,
1412169101907853589,
1190374306630276018,
1221038467850191770,
1152943845336002693,
1456117280307433714,
1259101138575106048,
1413576476791408421,
1190374306627605412,
1232297453627741087,
1153001572968038541,
1470790537941930266,
1173533089319649280,
1414983851674960165,
1490210597731180682,
1415619380972094640,
1323841088267117737,
1416391226558514309,
1190374306627211421,
1227230904516617129]

def segment0_1 : List Nat := [
1152946043956666505,
1248928333077958898,
1268390843598708736,
1417798876689072457,
1191501718365623219,
1227230929212638126,
1152998266715697289,
1233180440434102554,
1181978369480302592,
1672650923734565007,
1672307944873205760,
1490982313414333364,
1280494954993528832,
1280150546497404931,
1152964595648528450,
1230365622097949125,
1205341408708022272,
1421730321124033315,
1153797059462901771,
1280429684140590012,
1158271950506414083,
1423766266570358784,
1171846230024728627,
1291241315723719616,
1423418957551313860,
1152922818535235634,
1424376840813949891,
1158303339150201016,
1291407205312009157,
1152964733037207571,
1406548822947082732,
1426018752790446080,
1180508457506385987,
1310266017444258761,
1233180429211861281,
1425971276757963314,
1232617681389895747,
1312255523645108715,
1180545017646313758,
1188387365245916107,
1152983700200013875,
1358117466148122750,
1218290632830214144,
1427363113706979961,
1188387351756551122,
1545586658998124595,
1175254031007757264,
1228081784663716011,
1170110102294212723,
1548401818932256943,
1200024517332177092,
1163101429465638515,
1175457577409605681,
1280715221988017527,
1310567360872054789,
1232054598192271635,
1427926063661535795,
1523626181976031411,
1280152814698508310,
1626677636424220707,
1312349800084107829,
1180545044001349918,
1170104604965356201,
1172410557169602735,
1200221878378643848,
1524190457126098225,
1170463732967743816,
1525322659863388349,
1333927300698394767,
1210128270052057088,
1429048807974241171,
1154360078134030408,
1280711157774881750,
1152946999654182917,
1546209752265019846]

def segment0_2 : List Nat := [
1204439671682379813,
1177229989772431442,
1199931217819283719,
1170098213287522354,
1206688813700255919,
1171882517252477096,
1228081808001499407,
1160533081340039210,
1570351853143979307,
1188680097823117340,
1226400288877957378,
1153585819602268182,
1203026205528352036,
1163342126345044066,
1170098213282119747,
1548970356839714991,
1209026355976204369,
1572051493371262415,
1164761803311812804,
1201059178035496397,
1179752543720812659,
1525877797774602427,
1186716576478031921,
1524190458333692087,
1170750706280075347,
1546209757919258055,
1221331058353971259,
1225837338958090500,
1153585954373652567,
1203598707455485218,
1195210852400832611,
1152926129084007797,
1312817230535204991,
1198803921427260691,
1190364411610223161,
1521974458282385567,
1171863969246933053,
1228081805050237199,
1314781368576758334,
1520848884187444413,
1345251867794059946,
1518872941920441623,
1275091824679658156,
1635443712303903709,
1457243114265300992,
1184173063932170927,
1457806186085904541,
1198025544743252657,
1456364111477811028,
1152926113158612824,
1346369110875050669,
1163342132283470901,
1190364411606822915,
1260741020809375903,
1179406197703946411,
1205563856471257355,
1239642256466768561,
1259882563668485981,
1168126926540882608,
1206123784411771053,
1221753339858743385,
1651430554144876471,
1227641498413379631,
1359011793883910319,
1155786076145582806,
1214570721389359833,
1158038291514541018,
1432708537124962527,
1257759409099202738,
1523995138459837332,
1173191209737257027,
1356991486113386787,
1263590854823350282,
1241050321830584641,
1228137518979043724]

def segment0_3 : List Nat := [
1410485073434690437,
1162862404922527945,
1617648167896391778,
1154049948617494726,
1235961723396376183,
1190407637988569583,
1521974458550857887,
1175812171302105149,
1527013314216083647,
1179470390705057859,
1201059176426758411,
1160815656096149531,
1196561897648751917,
1201701005974155840,
1496650027144181427,
1162222687164203010,
1204995956501033128,
1348005038798360845,
1412166217954759879,
1189795211726262500,
1194056797659099443,
1315624287629689329,
1681317948775314709,
1431318410164265454,
1408800824993316947,
1154336783422063582,
1636226012126704353,
1183384238523961519,
1181074230025171243,
1156349713361793042,
1172946226347025114,
1265251879786623373,
1409363904368504934,
1317646630412481096,
1767992093002383610,
1256005121183699443,
1229770497387282688,
1245540036230647930,
1778648103826806965,
1240315297592930613,
1649169683663071169,
1246211703590334815,
1765177513021769445,
1350103739780330170,
1227520224168499329,
1171791671106674871,
1235398694187335680,
1156067826019946505,
1242176153085055699,
1227815089375252875,
1405985940606858121,
1178539375193567435,
1240474860267156377,
1177754318938395326,
1235961723396374565,
1292254025039093795,
1202183829616919431,
1201635299680841809,
1409926793686701747,
1157430810843500718,
1172355319159907037,
1174052676799410674,
1215691663041937710,
1209829615324753933,
1241613405096534234,
1317028432111198606,
1413888955477197055,
1275661784140259601,
1413320185744158973,
1181086600608219340,
1216261762723463284,
1245538936853106773,
1778648103826806965,
1246789222057275701,
1649169683663071121]

def segment0_4 : List Nat := [
1240582204056121695,
1765177513021769445,
1350103739780330170,
1226763966343796865,
1257349202003112102,
1194375088292892817,
1520286637434160217,
1167078345144045651,
1258474827652891943,
1212605128298078243,
1571488473356243327,
1179482479075061827,
1205563878516367627,
1163065258162303019,
1225550778723492219,
1209499429812973597,
1411036622933287173,
1431964571565248512,
1682424248160698518,
1432781796437431264,
1203869649951666354,
1180582127285072184,
1568942487409014213,
1159413572104314943,
1185078115190792377,
1186993243087835207,
1259882564287033729,
1195992949239160984,
1204439477335044284,
1180798730975961307,
1206688794372460544,
1187280213727309891,
1202748969634320609,
1230189070964854861,
1655941440990406595,
1181471635319746835,
1670560614768338743,
1163681326269841511,
1188387352800215154,
1234835675547996211,
1155504876066517003,
1242176153085055701,
1227815089375252875,
1405985940606858121,
1162794504126279883,
1357563708867780706,
1157430810843492525,
1163342138423923421,
1202297619793211466,
1237932106551050309,
1156596004049797196,
1214296943111488223,
1293117696304771654,
1409926796573467547,
1154161001137385639,
1407127440136160887,
1222278220879597659,
1242457902703718407,
1229500231520248207,
1407956609478722447,
1293394707673104588,
1568382220771213564,
1152926130930222372,
1200502802603188259,
1527013296732181807,
1209235124057338055,
1570914735720097233,
1179752543715766351,
1525877797774602427,
1162228395070361869,
1522779786257372457,
1180799899665178638,
1185022237481177266,
1152926111550226484,
1156037727927554121]

def segment0_5 : List Nat := [
1356991493427995347,
1193456308213653539,
1176295776197464791,
1177741948898627600,
1636226001757577253,
1174052676795912367,
1215691663041937710,
1209829615324753933,
1163906384066379994,
1181132778717532864,
1569594929733919425,
1180508457506452774,
1175812171302105149,
1571488492449071295,
1179482479075061827,
1201059179377369355,
1165037780746809371,
1569227346718868939,
1153585747309269074,
1203598685712561442,
1171791739876605969,
1463961942895915008,
1197188463838154907,
1546710516712547397,
1162798898645979224,
1682968781393514594,
1208384101952254164,
1549533220356502911,
1175254580579053662,
1196561900566425771,
1176296779811368996,
1546210583895344585,
1221331058353971259,
1225837338958090500,
1177484803482669352,
1411036625651385637,
1153206630122737664,
1185050062060523897,
1186992143727202375,
1463399293222338945,
1165598600107376648,
1228642055815913556,
1190714676859359283,
1695898927406356355,
1198093225949810973,
1648618621876335686,
1166162376377938165,
1681817415383746387,
1169094775348842675,
1215424003347796674,
1178817206995153039,
1779782018277024017,
1240050037693452365,
1649169683629340711,
1180069754085290335,
1433840640458118959,
1199658928323371267,
1173207838961434691,
1358117461953655075,
1182764587237068809,
1635662990332723235,
1154379251135623340,
1235961708598887137,
1183325546678538414,
1181074230025171243,
1156349713361793042,
1192915144213832410,
1183141101818318871,
1227513752221712423,
1175530144578433089,
1526450415229719927,
1200222427479011525,
1229205852448912689,
1179476981454803144,
1548401843258958091]

def segment0_6 : List Nat := [
1160617744333975631,
1570351853143979307,
1216834263481241628,
1203593759686714819,
1163348379816776136,
1185902614928290709,
1228641851523338340,
1547271542554103977,
1159209887479242754,
1434117001957367970,
1171791738550297970,
1234835675547996160,
1155504876066517003,
1162780414700565205,
1201453057409118352,
1360368918337749075,
1201918424041803864,
1237089945505167029,
1157994927411617867,
1358399074570653919,
1159405193143361738,
1163906406529913017,
1171235589090992464,
1202183840890947015,
1208948151757041861,
1572051493371262415,
1164761803311812804,
1201059178035496397,
1165037780747137139,
1546150778794567115,
1156958362544132164,
1226120600691623362,
1236241744359268451,
1414149814710587413,
1187280213726675044,
1779782017740001505,
1236662995429199949,
1655941438305859519,
1181477128968745258,
1351931422101079863,
1152926111597555826,
1155474915429855304,
1356428680913527509,
1183141101818318871,
1163342148188446759,
1182764587235307594,
1635662990332723235,
1201453194864889861,
1172355316206075987,
1252021450950488172,
1215691663041937550,
1209829615324753933,
1198528033367945434,
1351091227412414707,
1158852824429006965,
1172125645100175447,
1167874122215216581,
1199658930771231004,
1154974363817082947,
1229778949851853171,
1186991041820684405,
1569790689863102849,
1171235589090992464,
1524190454844265927,
1153768473639743568,
1197685167238558071,
1200502802604355796,
1206688815042549039,
1171882517252477096,
1549533240791695631,
1185674651033972830,
1547838802540950909,
1165037780746809371,
1196561899257447883,
1216897900262961188]

def segment0_7 : List Nat := [
1489012133492372931,
1180524471482335246,
1158863816625451188,
1152947687483191313,
1258756667701588341,
1162221796943151105,
1522779784948696361,
1172635885906640955,
1199658933116063908,
1194093888172720195,
1465087442935166045,
1158569014282629127,
1524190459675808009,
1153768473639743568,
1197685167238558071,
1208384101952254164,
1571488473356244351,
1208192926699548739,
1570914735720097153,
1185302879290249332,
1570351853143979387,
1159421474357489835,
1569790705399324857,
1210634939859935939,
1467902386646782145,
1236255899430962152,
1568664741571194901,
1180888820046319616,
1464524546064322738,
1167289650252193944,
1258756651998171221,
1293952086043738113,
1199089402886964516,
1183894953811976251,
1556086878959707114,
1152926111597716808,
1265610527729848909,
1524755607848415415,
1162865977232355378,
1526450415229718626,
1281850170724905550,
1201059176760640927,
1179752543720616395,
1525877796970401979,
1153577029616152598,
1203026203382871332,
1256516734547731140,
1554620954965659861,
1261071668213485937,
1188387352797143154,
1234835675547996211,
1173753196981989383,
1162780414700564775,
1202016007362539664,
1176295759788660405,
1183325546674507792,
1181074230025171243,
1281649106054148114,
1555737419399628193,
1294312584749682770,
1618213275265824071,
1190383446370250756,
1202183823845834911,
1175814377393287337,
1527013317671690431,
1160614451570454607,
1556859608520586539,
1163065258161655836,
1158834134710227323,
1232886030361251877,
1213459178098556966,
1257160235337203757,
1206123782801155481,
1435058188882072553,
1532680041786364066]

def segment0_8 : List Nat := [
1153576959420289111,
1203598686285493538,
1295078668918141296,
1353357069454910869,
1152926111597871157,
1265612860333437171,
1226691060412260535,
1167096890640076820,
1180508480977831207,
1208463268600541245,
1527013296732181887,
1209235124057338055,
1228081806659306961,
1175254580584042538,
1525314777759821995,
1160904715660931167,
1200509264315495725,
1156958431146184773,
1203593758344721860,
1161096580003676230,
1523062632905568419,
1199664151002001410,
1173489176482414659,
1358117461987201317,
1353349627183443979,
1163342130456100917,
1182764587235307594,
1229205839698001955,
1201948796899766445,
1359243763440600757,
1174052676795912367,
1181074227341951278,
1156349713361793042,
1185902596490830554,
1353677005074731029,
1152926111597868012,
1191227596483014782,
1227513752221713585,
1182764587238977673,
1618213275265822755,
1153879660338237528,
1260740991884218743,
1209524020211986603,
1167888626555949317,
1152922948120055809,
1198243856856822133,
1185880535911698647,
1489012116462535855,
1168421047478075437,
1171791738198123503,
1525314757090144256,
1167086307219583071,
1202183819063604519,
1176015035077685417,
1527013296732181801,
1161737663755202582,
1496073657833820338,
1318231507232051769,
1499456992182817977,
1316260632303759930,
1498888356197823697,
1344971769115160747,
1497206172026148027,
1345534234077110765,
1436115157916622994,
1171791737392414836,
1414418636378034176,
1199654186728215241,
1173207838961434691,
1358117461953655075,
1182764587237068809,
1635662990332723235,
1154379251135623340,
1235961708598887137,
1183325546678538414]

def segment0_9 : List Nat := [
1181074230025171243,
1156349713361793042,
1192915144213832410,
1247587876586877328,
1202183839548645638,
1200222427478683817,
1201059159009932593,
1160815656096149531,
1216261762723464493,
1217391439182041173,
1740381044731074739,
1251841203326677289,
1672812758179407611,
1180076080169672807,
1203326006578181858,
1153574958636609558,
1152926111597023826,
1188770326458151916,
1524190437933909365,
1170098213287850064,
1229205851106726063,
1185590951588401348,
1547838802540950909,
1172354896105279859,
1523391044694263241,
1183895023504531515,
1199654196756992162,
1435807508298989635,
1199657500211601525,
1188469886045651011,
1228081789243781171,
1177717209817109074,
1180508463797645349,
1208767008653586538,
1158834156151522933,
1212605128299204608,
1259602997282517375,
1186991041816240843,
1176568501402370433,
1213590705584263223,
1226691058365583633,
1192128373565984788,
1226129276425249963,
1222574811258949918,
1681817413606148263,
1230621587016495199,
1201620389298763699,
1239626518987894873,
1524755586910586717,
1170220884264382514,
1206688813700255919,
1160893720280895656,
1195211973688649005,
1161657751358816258,
1648055055496769714,
1199666142746321161,
1154895336251064387,
1463961956821533043,
1197188463838154907,
1162780414700565573,
1177804899181080743,
1258474854798082085,
1212723605742940293,
1259602997282517375,
1247508849138643038,
1488167620883595526,
1159702811307627090,
1185058792635629589,
1213450791538004039,
1683523007764992273,
1155255701040591006,
1176568497644560764,
1197694512366538806,
1645790337123771467,
1222527945969012913]

def segment0_10 : List Nat := [
1486760347402623143,
1170953776109891832,
1681253913729296215,
1190931965663650800,
1680690334059398879,
1203153247528050848,
1436942086623695016,
1171857175116653862,
1467339105444106240,
1234062510286803091,
1524752219419844774,
1200502802603188259,
1527013296732181807,
1179752543715766351,
1205043600673587387,
1161723578745503746,
1203869662178803890,
1171788237182541973,
1462836124023627776,
1210698987859120284,
1202757300226977985,
1239626862465183902,
1200493114919356253,
1162869405655527602,
1682968781393514594,
1175817669330006077,
1229205852448911551,
1179476981454803144,
1548401843258958091,
1179758042750300239,
1196836985973682363,
1168414517701722157,
1462273433579761933,
1214121903857889496,
1466776654814123909,
1198093362314031380,
1199095525128643650,
1214575726275424320,
1545586678322783969,
1171589442275987512,
1651989079610454200,
1227641635733270591,
1225832486601422674,
1172157806263611669,
1546427601244272069,
1176302071601463310,
1185294705626267910,
1154895336251064387,
1198243861336367475,
1182764587235676281,
1618213275265822755,
1153879660338237528,
1260740991884218743,
1153229024869855403,
1257630746051445113,
1171783972900777984,
1569227466375217152,
1172355997333155958,
1199666164079535561,
1162306455698313250,
1202183819063604521,
1175817669334724777,
1571488492449071295,
1208192926699548739,
1570914735720097153,
1185302879290249332,
1205563875798398331,
1159205007876993067,
1523342734801691939,
1188681059241771067,
1226400289179898114,
1156963519323459682,
1233986299023806778,
1547271523226755238,
1208384101951086627]

def segment0_11 : List Nat := [
1549533220356502911,
1175254580579053662,
1205019893763092651,
1172433920098079052,
1198589949696763337,
1177505829864755229,
1568413022077302053,
1209515705692602611,
1554976924588524117,
1167285387073435032,
1154911828020711497,
1235961708598886771,
1193456308213653539,
1167861285061841623,
1154446873751662907,
1359243763440599777,
1174052676795912367,
1215691663041937710,
1200026858157241037,
1618762893674440307,
1163361711110049816,
1258474833356788629,
1175747300837421189,
1229205851644666047,
1295647667483054675,
1556859608520586813,
1158858524404068523,
1259882561099153793,
1237088295834509596,
1228642055983902935,
1256332165793959987,
1557432683861964183,
1355681488009634300,
1320705883052671186,
1173469179031531637,
1356428673565360421,
1162822950566334474,
1357563708867780706,
1241589769678041261,
1359243763440599155,
1173753196983488517,
1172355332715503911,
1174334357378347116,
1359806509583769700,
1252015680646914060,
1202183820205490318,
1178835826567278673,
1207252020042899729,
1240017738945728605,
1698716636004128807,
1215248631904317791,
1670560614835443439,
1523946619894181990,
1167285387073433762,
1162863495278440558,
1617648167896391778,
1154049948617494726,
1158834129275692663,
1233994205927919653,
1547271523226755238,
1200502802608197665,
1206688815042549039,
1171882517252477096,
1549533240791695631,
1185674651033972830,
1547838802540950909,
1165037780746809371,
1205043600673588683,
1172441769993977858,
1203869646609053129,
1320782091043557813,
1163637085639688309,
1156963791444602987,
1225837340552738242,
1321058068949324285]

def segment0_12 : List Nat := [
1226699651638605368,
1225583211901386870,
1167285387073433762,
1159408074567606870,
1545586681074413751,
1199930232677998627,
1163342153792644723,
1159680551454994436,
1185312788948602901,
1167569817558475040,
1548970337511921017,
1171882517247815761,
1549533240791695631,
1185674651033972830,
1547838802540950909,
1296294179458756703,
1568664741571196469,
1158569148068356155,
1601342847033094407,
1157718812944769038,
1555179278703083701,
1232958814303162468,
1438076206730125350,
1188387352797126835,
1234835675547996211,
1155504876066517003,
1490982303709557461,
1216834263476871767,
1523946638074582467,
1170667004190490690,
1180508480910845383,
1201666637053440106,
1185312774454224563,
1154379251135623340,
1235961708598887137,
1183325546678538414,
1181074230025171243,
1156349713361793042,
1737009641449890522,
1154161001137385639,
1257911671272343159,
1234012205162778661,
1547271523226755238,
1212605128299212803,
1548970337511919999,
1171882517247815761,
1549533240791695631,
1185674651033972830,
1547838802540950909,
1201155637330554975,
1203869649981292699,
1158933979429556820,
1569505447797735809,
1176286543780233224,
1213459173132652806,
1168414517702463508,
1735887932943970573,
1178054624735096950,
1489293686080378583,
1203739631414816897,
1490138033415239609,
1172746595652726914,
1734757911261302948,
1257751214624444819,
1737576883066464009,
1171791462552007120,
1235398690161025024,
1155785938741375048,
1257349214166356697,
1295360160609013896,
1226400290474128787,
1321325116627563217,
1204433008980141350,
1182764587239960943,
1635662990332723235]

def segment0_13 : List Nat := [
1201343108625944890,
1360368918337749075,
1201918424041803864,
1237089945505167029,
1157994927411617867,
1358399074570653919,
1265902864741277898,
1617648191486597147,
1159790634855780550,
1411036607129059349,
1190383446365016065,
1206688797862740127,
1320417739857850826,
1602471887668373057,
1201152343325519967,
1201059160821743771,
1155237146493718549,
1176568495665693052,
1168414517702258987,
1600797536308900109,
1178071258760311246,
1489293680545953495,
1282552624893800577,
1648044955342161309,
1266196287919309169,
1736446828802447379,
1356288635402277232,
1601064611855795765,
1257648208187785679,
1490418046307746065,
1198555500087242889,
1173207838961434691,
1358117461953655075,
1182764587237068809,
1635662990332723235,
1201343108625944890,
1360368918337749075,
1201918424041803864,
1237089945505167029,
1157994927411617867,
1358399074570653919,
1233996061971685578,
1229205830436638886,
1178825190953460311,
1202748970171343121,
1240050037693452365,
1649169686380529703,
1180065083157360991,
1671686927059146543,
1599911742106730599,
1173207838961434691,
1358117461953655075,
1196906713998774281,
1463961955143889993,
1175183522810507390,
1259037640436719787,
1162798898645979224,
1617648167896391778,
1159790634855780550,
1197685171852148757,
1163065258157797588,
1259882551972024699,
1210917239185031213,
1200493114919356301,
1161095420047552690,
1462273448713322661,
1215421046719832224,
1694207128079496969,
1179803677304418439,
1709409906240729275,
1233160359432466526,
1411036630248429733,
1232924240064753979,
1556300576047935526,
1172715257995555278]

def segment0_14 : List Nat := [
1635662990332724597,
1154379251135623340,
1636226001757577953,
1174052676795912367,
1215691663041937710,
1209829615324753933,
1547271555205632218,
1200502802608197665,
1206688815042549039,
1208109224149848232,
1547838823244187009,
1200863304429514779,
1523905685326877987,
1282694114367996501,
1227513777571451142,
1283622034336747923,
1648347586136094740,
1185642563131949299,
1235398689305145602,
1155785938741375048,
1167285399236678361,
1196626063604002823,
1460584461514687565,
1241413851088179268,
1180508459436847157,
1208767008653586538,
1618762866562008693,
1296536759110291480,
1569227327561580706,
1193528877155766301,
1176295776197464791,
1173801299224678416,
1172355332715503911,
1174334357378347116,
1359806509583769700,
1265807954505736204,
1259037645804144667,
1203035664624017696,
1197685171885716551,
1208948151752847572,
1572051493371262415,
1179763676523049054,
1196561901908308155,
1158844231475245092,
1259882561099153793,
1237088295834509596,
1206123782801154263,
1190714676867068366,
1697026820178024323,
1198093088593776820,
1202471987696923726,
1283368186334491026,
1203306696693221405,
1276308907302457594,
1736169567018870805,
1203990253066223685,
1173469179031278585,
1356428673565360421,
1296523564503896074,
1162780414700564642,
1241422504102031504,
1176295749354500149,
1177741948898627600,
1636226001757577253,
1174052676795912367,
1215691663041937710,
1209829615324753933,
1199666144333922522,
1178835826567213117,
1202748970171343121,
1247077569567494221,
1655941441057048463,
1181472458040815951,
1671686926924908343,
1188387352798117991]

def segment0_15 : List Nat := [
1235398694187335731,
1156067826019946505,
1463961942895915731,
1197188463838154907,
1635662980736267333,
1162784881148407903,
1259602999161249890,
1171876743407775787,
1202183820624072975,
1185575008866005125,
1549533240723940733,
1208474264225517768,
1357563714706687359,
1177804899181080743,
1258474831981355045,
1162503066086764548,
1461148859676967081,
1159702811307626810,
1411036602801827861,
1201948796894269440,
1359243763440600757,
1174052676795912367,
1215691663041937710,
1156441803972276237,
1198555501425369818,
1202473686037843997,
1569227347927000131,
1181095459629257721,
1259882549845402529,
1165605817714630940,
1568112698184609876,
1168414517707092211,
1735887932943970573,
1190714676864311355,
1697026820178024323,
1186271139572912501,
1648045284259397896,
1197516396835139604,
1569791683512049840,
1156985921791431059,
1203593769771660740,
1276328563607421392,
1171808090715206071,
1266637405852447172,
1152940969419583555,
1408241239459115412,
1252633741354418176,
1291130329154717331,
1171808090718056488,
1266637408805045245,
1152971464358486083,
1407115263786234295,
1205591341981724672,
1440872818328732455,
1162803296643150850,
1276489047086215733,
1152964870506442787,
1233473049307787703,
1230928766973251584,
1310848156490109490,
1234306191679750429,
1441996333421552182,
1192341608658888307,
1442297446565675150,
1233473032128176639,
1192328003143406135,
1152940128327454862,
1206686524817940991,
1169815571133362176,
1170098221268074671,
1180541167977754738,
1283807377354965125,
1152992924397494379,
1395921769260822993,
1500051071188144128]

def segment0_16 : List Nat := [
1443692516334371503,
1183071281673925816,
1165306421284680714,
1153018333407260943,
1436403505644498988,
1163688751646556160,
1209235123665372625,
1229204246961500928,
1165306430983980045,
1153031536757498127,
1522550729411194924,
1163938409505538048,
1208948151197631951,
1206686523698909210,
1166432324177924264,
1153019303011041471,
1558000297409507376,
1306356843639144448,
1445668606611292751,
1206686523699491292,
1166432313674945553,
1153014906627367103,
1548969382402256956,
1367700452510253056,
1313937218200405185,
1202183748701975270,
1169810011247494163,
1153013803575754927,
1526440534221713468,
1368542953295036416,
1313654644618036511,
1197683859925757984,
1185009683543757012,
1153005011590656159,
1499461878161207410,
1447384121491267584,
1545301219009573127,
1197683859929907315,
1166450927206068284,
1192900599759364287,
1204176270466166791,
1490982321091474817,
1236532838995964001,
1670560613426964415,
1247797335784132609,
1490418079225501879,
1241879764193276205,
1646367894764025751,
1187109518177628390,
1227513748445815169,
1154073174375067935,
1671686916053440119,
1153048362489040920,
1196570977962971509,
1242161927431041313,
1547838806030434571,
1169554641773908084,
1176568497644561784,
1168414517702066228,
1645790308031738125,
1222527945969012913,
1707727687408277671,
1222808802453016755,
1682379882322024171,
1166279953483841889,
1648618623839803219,
1261011492650188856,
1618201730931367936,
1153229299681538055,
1227801822758523257,
1158275233653018678,
1627229386744975429,
1153768478735839336,
1257630773465334135,
1547858865759014936]

def segment0_17 : List Nat := [
1626668217107218484,
1161954198911668254,
1228384704797872511,
1168408333016277107,
1627229381510361173,
1263285741905498157,
1618762872232357925,
1152922948120035336,
1569031979746546264,
1159958403793167654,
1572040378566157615,
1168414517707468839,
1525885678804742413,
1211559218018824399,
1569505454357226957,
1159408074613284946,
1185302260356899863,
1204528254141071618,
1257349229735699839,
1164001352638525472,
1527003557625173455,
1267508279157329991,
1259037663119902075,
1172152169509892206,
1546710518021486021,
1189046509888499762,
1227513748445815046,
1154073174368531478,
1523626204052330103,
1152922948124553315,
1260166564538581365,
1158274203835146248,
1201054759553884427,
1165115982387925034,
1569505454407661003,
1176015098243874818,
1227524682811535542,
1152929413655589236,
1165319529808130162,
1192900574962761999,
1196294971118268423,
1461710292769158225,
1213286550029488285,
1652554807804543153,
1203035664630886502,
1258474827652731975,
1210777193640169687,
1713358901070696641,
1172982028194902332,
1686332420364886177,
1236827506702930228,
1672531420574516963,
1234278429485932645,
1228097110601195691,
1174902666327207972,
1201620387839004828,
1197689014741684279,
1645790337191216203,
1230760955524698329,
1651428687495169971,
1202581982722052470,
1682379884334416036,
1227633392115593263,
1567821473580812116,
1568468889776194852,
1527003557625171968,
1168223339871539238,
1206123784411771053,
1192992865762070671,
1523905686265464107,
1170667073636687886,
1198524041829380278,
1618201702694920307,
1154988520823591094,
1572040362694934899]

def segment0_18 : List Nat := [
1160331045172473895,
1523062634214516017,
1172088262052417607,
1259037662984533445,
1447722225482846616,
1200493112754114726,
1162323909640941571,
1158834151890306345,
1186161184229253179,
1569791653244387592,
1180878031372890624,
1260166564539090371,
1158274203835146248,
1201054759553884427,
1165115982387925034,
1568942504454239691,
1171511361076879362,
1546428267903414456,
1204149973794891128,
1228076652664944001,
1185387679740243983,
1172074801087624571,
1170488613981388853,
1627229381778944083,
1198561828589363713,
1468464917824675955,
1194656288408457362,
1527003557625173077,
1195437492395389282,
1546150799225406559,
1448003145720541206,
1200509264315494452,
1171575202926072140,
1547271542554105127,
1223673360963563638,
1525322660134096965,
1194937282432708761,
1523626182241751220,
1321897475260035171,
1627523571318845525,
1245361029190594606,
1670276108674081283,
1686155527128293539,
1549532253742645632,
1191315695243620535,
1257349204385776817,
1267859715360550944,
1226458566584440189,
1189031877572788283,
1227513748445815046,
1154073174375067935,
1671686916053440119,
1181995480578609176,
1228366356630472502,
1238214264635760741,
1259603001073651867,
1228368416373579784,
1198928238518227116,
1686155539610544310,
1192900572028077916,
1180250897445761031,
1257911671273457499,
1153887911423397974,
1672531420641649015,
1234278429485932645,
1259602999162163371,
1178105340382163078,
1775845250280945367,
1203426405264113672,
1648618622078125805,
1169094428087402574,
1681253915708098393,
1523911368091218185,
1526440516693386532,
1194093888178163738]

def segment0_19 : List Nat := [
1465087442935166045,
1192967576084009011,
1525885678536320299,
1153560529526206634,
1204155603988612392,
1176919170903408790,
1198928238522556677,
1467747038845937846,
1683350544816859030,
1463961936677585280,
1197188463838154907,
1571477500016616517,
1161954198905479308,
1158852851674780031,
1177421166782402560,
1201620404734199077,
1197689014741684279,
1570926163554792523,
1448481778015953056,
1203659249432211719,
1156963517170659345,
1163344328136062406,
1181657722092712211,
1655642784650393395,
1231183304012181807,
1694207099590033595,
1221721728229085361,
1259882578615179191,
1222004716543537287,
1196836990638597867,
1171065165416050735,
1322669157715773271,
1670298356566966535,
1152947924669139122,
1192354321444319239,
1652559311379193998,
1155299956128968707,
1196271155892613498,
1259650347491631205,
1712021274027517218,
1192900572034262744,
1163145932394655769,
1655938111131517082,
1181362228537569286,
1525314776450844471,
1181722661981724775,
1322951291449976558,
1258846674363073826,
1699682419651790638,
1152947924669703896,
1192354321444319239,
1527003557625172110,
1357298038918853333,
1652589547931840662,
1176129104404770936,
1655642784650392873,
1160534184184951073,
1358116922297795883,
1712057139588768123,
1192328026117269208,
1571477500016615566,
1238213097220055076,
1205557742048196347,
1165126977740566629,
1568942513161926091,
1230339631211274342,
1225549952211117085,
1206686526361509888,
1154903856359993388,
1192900578452308339,
1153305166105874470,
1697598539817640313,
1180064260429587034,
1523630030297618223,
1217532593081225431]

def segment0_20 : List Nat := [
1207260282721097907,
1195560776295543085,
1463399294195450975,
1357955757962301511,
1683523033099036515,
1188770326458667129,
1524190458333693301,
1236255968859726339,
1176919176774680597,
1176302011014434861,
1203598704773547465,
1358218125518778385,
1195192647728267643,
1186820491080515587,
1569227355409768631,
1231294282819919975,
1570351854487064763,
1167630633965244458,
1197683859925246067,
1196382244819365948,
1461710292769158225,
1154901589962805405,
1202757287878459763,
1247226764467958094,
1199366899482625763,
1197527801687978160,
1646367894764024911,
1153229438619906278,
1163339448788832633,
1153887910316642338,
1461148863938183543,
1197958944399765606,
1257911701891085386,
1168243888029876383,
1260166565711769685,
1185306451507654692,
1196626063602483458,
1460584461514687565,
1358773114605482338,
1202757308113737281,
1359036987793805527,
1198561846788740433,
1352843713973997597,
1214074074477749573,
1450177296245362957,
1533829875973101113,
1198066845887000754,
1201126502436566090,
1282124223405707318,
1627229408641160523,
1158284580239983106,
1601924692764913931,
1296003297637028347,
1212080731299018290,
1198526294778855792,
1164512213260566786,
1358117461953655511,
1204528254144040969,
1235398694187337087,
1259163539943379319,
1360368907970279205,
1156349584361771260,
1181351717929800414,
1267218831614603340,
1548421681176077691,
1159209819610796083,
1546150799225406755,
1169619170067181648,
1163341993016296824,
1171237651581276180,
1172069229726578119,
1158284580240269667,
1737005311601959179,
1230760815971103457,
1651430760975251379]

def segment0_21 : List Nat := [
1259444877162361188,
1203324590229010210,
1321907853527765023,
1152939236950102433,
1156067826019946505,
1358682473558610643,
1204170086400798792,
1670016830234391937,
1184009446300488056,
1185306473434015091,
1188770326460108805,
1228642055815914869,
1266934061407653939,
1359278145325852029,
1158003310132584460,
1199719198469963877,
1173762267045580849,
1547271542554104103,
1183416872911151179,
1227239009673424964,
1157156479901216858,
1737005312877084843,
1213855550302679777,
1659318308459329415,
1253534177512304858,
1647780588982609703,
1180878031372890389,
1478875173106828739,
1239055322388217972,
1161365755821113396,
1380647487375378037,
1205894259986804922,
1331111118337110827,
1219111215174217961,
1358117461987201659,
1164230463425687563,
1408241245147620059,
1228418719097065738,
1333927316011398019,
1263844710979678417,
1239924490576113981,
1323856883832394333,
1245554952518603909,
1231516865182060955,
1420114179893896001,
1451907932197638752,
1158834156151522233,
1163380405025591457,
1335047029621662613,
1206183567373725780,
1413294049523643017,
1219394477193678989,
1360368921358692993,
1219686945776668862,
1408800824993317501,
1156343051349844159,
1219925758471901918,
1229497954214928623,
1182502494607126782,
1231741439055417599,
1400942882282799207,
1452152432271880803,
1413865315441722303,
1265287129440252145,
1412455468034588991,
1232072738876203264,
1218801152356782330,
1235129591149138533,
1219654440002408519,
1264732852769304988,
1421803377010303291,
1265008824705135207,
1163632210333827382,
1360948492516606569,
1397033717775642851]

def segment0_22 : List Nat := [
1454159526004204589,
1155505635671322866,
1269474348285203173,
1229776011019284807,
1227806633087357444,
1298737847742345385,
1152929347251028020,
1362186812707107558,
1185860407953387647,
1298480018254582176,
1154913270541672509,
1214037662698254467,
1645790337224611717,
1203426544112927464,
1681253885226182381,
1284104865852002361,
1206124537191007367,
1237499448340303930,
1648055061098494125,
1166272534873674100,
1681817415518242643,
1199366941933015205,
1196561744052068522,
1176568984754663687,
1618201702694330882,
1205331447438790840,
1381210643520795427,
1218548677504094439,
1331674274415420023,
1156067826019946505,
1358682473558610643,
1454718964401189117,
1161112877862949381,
1324343965989098080,
1618762866561999721,
1190132622924271640,
1348597810220847749,
1240786161580077218,
1335611757624307719,
1224473119506534523,
1360368916795146893,
1362065454028492990,
1387409343964651647,
1165881191307154481,
1381771932230131795,
1328612261721788653,
1382055275787400326,
1284139284053876974,
1210921777757946088,
1328296297988218893,
1184186121787158591,
1327161456160329983,
1400942889665377127,
1220817388684702322,
1335897845597475471,
1212326610342224082,
1210650195685167338,
1329466454848106817,
1396721314804744893,
1330251577103688309,
1185578255056896194,
1239070921709437620,
1161365755821113396,
1380647487375378037,
1205894259986804922,
1331111118337110827,
1219111215174217961,
1358117461987201659,
1164230463425687563,
1383463883692298971,
1324103444011946263,
1163342003269145445,
1198240419375706116,
1166174272675660597,
1198858484660794089]

def segment0_23 : List Nat := [
1385146823777964679,
1219394477193678989,
1382899629644862081,
1157468882520428708,
1382055280499950301,
1284139284053876974,
1210921777757946088,
1328296297988218893,
1184186121787158591,
1157995548889649510,
1349141669985300581,
1363513107484709474,
1337304190495900353,
1212075921674334401,
1218801152356782906,
1248637090607190309,
1399254304314101997,
1329748069346693747,
1347182477619667643,
1261021237811921643,
1681623343847621687,
1199462476119000914,
1203597654769706378,
1682945551547704630,
1194093888178221575,
1465087442935166045,
1455880603656843895,
1530415269796205957,
1202874864125923534,
1648614017536989065,
1169094565683974323,
1659585015510095705,
1299864711047352542,
1467902404097180993,
1331171446039462411,
1208423548994543810,
1364124718391324695,
1450164794536994183,
1200509058173018277,
1527374898418184347,
1270087604619969554,
1552378219683078173,
1364327423117734525,
1206124538849465369,
1196084837124984890,
1707727683516044379,
1231042290944955007,
1651430748343240415,
1170938939397451823,
1529297669714351959,
1165881191393956593,
1226975814529180732,
1225553182026522803,
1618201709119668224,
1204246641743704071,
1197683863128835457,
1175441502588956716,
1546150797985281399,
1169625085948407918,
1170127008974456184,
1154049948578713601,
1257911671272343159,
1165593726711984131,
1172068956190572925,
1158282379807862799,
1154913272504402187,
1300450068600664195,
1527596867968533815,
1328915048273752287,
1450476706019381941,
1457483143937994981,
1198313402288918644,
1236931274941919529,
1646352461034030819,
1477801355266744923]

def segment0_24 : List Nat := [
1176568990055678788,
1204826494119968882,
1378958706301702949,
1155510514050298043,
1356428680913527509,
1242480781812396073,
1407674653129044871,
1210122708188680459,
1482007341406426003,
1154126923136815710,
1384023524674471543,
1176621961501560869,
1385146828340966295,
1229258194111025271,
1382899629644862353,
1199089392032231486,
1408800824993317677,
1156355145189348083,
1219925758471901918,
1234848182141050893,
1181932670356103409,
1270635296065589568,
1413865320273556305,
1255999557237731521,
1385434281929393057,
1235128281704931609,
1390229584243671111,
1326367683226677863,
1218255726340117638,
1477801353470235142,
1176568990055678788,
1204826494119968882,
1378958706301702949,
1155510514050298043,
1356428680913527509,
1242480781812396073,
1407674653129044871,
1210122708188680459,
1482007341406426003,
1154126923136815710,
1384023524674471543,
1176621961501560869,
1385146828340966295,
1229258194111025271,
1382899629644862353,
1228970119966937252,
1359524975803626381,
1156597037764501777,
1220776975624372446,
1243000579958394898,
1391922498552811777,
1207309882098250339,
1414436923511239487,
1232072738877317324,
1172926297967243514,
1326086551826780500,
1388822288280466571,
1284104655294980712,
1261019252616356072,
1198524027032514823,
1204246641742184706,
1618201709119669633,
1164001352638476295,
1259037671138137551,
1159790634849161302,
1258474833289674773,
1155199487296491937,
1205557738709877114,
1164761802053824555,
1546710497452160461,
1183979755290472855,
1546990550024553843,
1158561587545145396,
1154913294734332169,
1284743543003558358]

def segment0_25 : List Nat := [
1446535984971642163,
1365718666776956996,
1388590625126936805,
1156963519322141289,
1168418024576013768,
1230621604383592792,
1645806349668009907,
1166272671188381973,
1176054504899188563,
1334209876121538606,
1778098076021265440,
1214583225038041335,
1651430761008940769,
1171065441418039352,
1240184387803961175,
1413067610143679380,
1155786076145582194,
1357556642304013017,
1242774081203187752,
1406548821907907467,
1263604052184805644,
1241050321830584641,
1154391624920551820,
1408800824993317601,
1156643218611101708,
1181351718467731678,
1220493165292056856,
1414436914653098911,
1232037557659345100,
1459186346531279098,
1167569613833138560,
1618201702694920354,
1204176270466166791,
1526440540295099777,
1164001352642400282,
1467339105444107727,
1180300789735067795,
1618762866562000731,
1163361711110049816,
1569227466373940117,
1240804851950514179,
1203869648773722119,
1175530144576909461,
1259037654998431095,
1186443209711374753,
1523062634214515613,
1188770326457561311,
1547858889332589941,
1163150812027265032,
1200212875248304282,
1157156479901413395,
1525877797808152747,
1458975720618111019,
1524468633399816357,
1159398110926692434,
1465650516872483001,
1216917617069822021,
1206124537189773572,
1196005662556606510,
1707727683516044379,
1202862908698751220,
1467621011058972553,
1203427231748976917,
1206975106322130669,
1169094703257563183,
1659881471214847833,
1176054612868055205,
1410851562142868890,
1413067627656065942,
1356991481197831490,
1164511663021199370,
1407115273634480855,
1228137518981493055,
1410485073434690437,
1240835099362718224]

def segment0_26 : List Nat := [
1203869648773722119,
1154391624925139381,
1408800824993317601,
1229814613547376963,
1215409843428217742,
1183054106819813648,
1225282565548613815,
1256321302282932933,
1414436924852995479,
1178258933794054348,
1534933580929634523,
1294877535168438641,
1459473046538305748,
1227805493746282661,
1697986970972233914,
1203323601365894872,
1184165244509037878,
1649746242086600861,
1302113904594653625,
1203323616949413735,
1152939236949967014,
1166450927212122142,
1192900574962761919,
1193832067609661622,
1466213274189636705,
1157739502891258004,
1528726626094370997,
1366375676849189366,
1176875549101240791,
1183976327099306103,
1284406831105262963,
1188740509871845599,
1411602781261096309,
1163337522263584772,
1185574051461202837,
1176865639588561017,
1450476704404721857,
1247899038302023909,
1558559331694770359,
1271558745515389229,
1699293456858202593,
1233838350175637837,
1685219783484810991,
1277741296025546854,
1655642784650393439,
1242161927431041313,
1547838822406729995,
1185671219607613864,
1200212897595372925,
1366691105356059049,
1201619839844868178,
1195738488180682905,
1204723211015820374,
1272833628016825080,
1172067441277223384,
1155570440215724768,
1356428680913527509,
1173237937541574697,
1237089949262844195,
1156415002151604240,
1215409843412173534,
1174039068830494794,
1546519735104225582,
1549532253737985394,
1154336785977307319,
1172360550026834657,
1169258942497628354,
1547858820613099789,
1523443867627049019,
1153022956605171142,
1160060565546930214,
1228076651355677999,
1164755204911640582,
1570351872236176845,
1153586159626137627]

def segment0_27 : List Nat := [
1204155588452570408,
1198524027034451991,
1164001352636956930,
1527003557625173455,
1215780790900043886,
1568664730497732723,
1250121013406429264,
1227513752220861816,
1161748866082223170,
1172387626809177381,
1165882342557163714,
1525322661474050221,
1211277880497852624,
1524468636134204875,
1159407937392443461,
1348894613985108622,
1249248904490468808,
1335380526838080310,
1204712904650474296,
1378958706301702949,
1217997958880063675,
1330548237170279029,
1155498420210184426,
1356428680913527509,
1242480781812396073,
1407674653129044871,
1163679337031422219,
1333927325607294417,
1250374728279077073,
1246680783839932769,
1186439367562138010,
1336742133054886813,
1229245276439916767,
1382899629644862353,
1219686945779372100,
1408800824993317501,
1206704533615689922,
1359524972851028782,
1154628702889894161,
1219925743841923259,
1229497954214928623,
1570351874920587518,
1234843300290064766,
1182502492426141937,
1157995548889649510,
1425182784348225637,
1460349430373576767,
1247241815722501071,
1244164556598285036,
1337304191299682655,
1460637500689346753,
1335897856384492497,
1216879687103652050,
1218801152356782340,
1235395811929465113,
1210650195619041357,
1328860758393811265,
1250617252097843893,
1329735972855001500,
1426871989787980475,
1251503872998187357,
1207835517409075212,
1269218165716456164,
1244710877243330883,
1286061924316636235,
1777830757380691031,
1295979811197141994,
1433909559067780508,
1152989820123842168,
1194375088292892817,
1296830827736941657,
1257729092132729366,
1207269680143524113,
1195459497657569754,
1465369198294037599]

def segment0_28 : List Nat := [
1367136608784507982,
1204433006816526379,
1256291620112790607,
1433307354723845527,
1335318814128186449,
1554620958810382549,
1237180935124968531,
1683231718101164247,
1645631526436964182,
1199953393809569640,
1682945551543812472,
1165332723680096263,
1202183751904461071,
1214590294360739889,
1196561496201725665,
1155303536722423844,
1197965817883480448,
1179111941727129692,
1646352467578097841,
1214979114704564521,
1649182396766267283,
1278018375052579127,
1684658072562939749,
1199136665805140391,
1525684143358002364,
1520048596744709306,
1153010842649920694,
1367778240463302681,
1522550739815089345,
1335964981477372670,
1523062631028724943,
1153567136964300887,
1204717456075969830,
1293671569012917332,
1519730355217957015,
1281081825183953489,
1194628869320430788,
1694608419441394098,
1710362249020811148,
1557154512467809690,
1257648409608766554,
1293122162718832248,
1157775653207016418,
1464524567004008629,
1162560313565933588,
1435273556476125353,
1258345776896708981,
1682379883030083309,
1200849166406111356,
1225553182026576058,
1257349229735698432,
1193887877635239968,
1466213274189636705,
1187548774898421908,
1412166222518932281,
1176567946093945484,
1384586553850475415,
1154070980428222722,
1411036601223579255,
1183940173439193220,
1547271523226756467,
1158569148068356441,
1170683796203581703,
1240808297471906259,
1176047400386048007,
1231025523875631166,
1645806347956188895,
1241159310725845172,
1524752238414665115,
1157796267964461826,
1525322677414203573,
1337580978575291023,
1228642281302062267,
1370230977452946179,
1494403860854232349]

def segment0_29 : List Nat := [
1371476454764331783,
1466776641829913085,
1153073736925393045,
1258474854832554357,
1371653744388182017,
1433042607285838323,
1211037775866868491,
1651428701504378765,
1466895228616970459,
1172344588135876773,
1158858867532607592,
1207252020848083060,
1467124478252864269,
1651771941616978088,
1201130557036789910,
1257648409615433893,
1154891835820703911,
1229204253378216307,
1166725805381513264,
1172344315083501605,
1158858867532607592,
1229770498125566068,
1245538936853106773,
1711106822519445685,
1242000848011727181,
1649182396766267287,
1234389753662427447,
1684095260149139195,
1373164892029587897,
1167570522974431079,
1618201702694920354,
1165332723680096263,
1202183751904461071,
1162503072192606318,
1546447253772910761,
1336729000890892406,
1226950809566917577,
1166815553408569930,
1158834156151521317,
1190101833900839073,
1165605623568683653,
1162293136166580530,
1335047029621663017,
1178598882097459203,
1259037650435429273,
1165593726713827451,
1203869665452888445,
1189878503936389432,
1206124537191129395,
1184183713534758958,
1498336334484922525,
1370029767361540752,
1498907393104299291,
1371147981276221880,
1205352750242980004,
1155199350847328262,
1197965817883480448,
1179111941727129692,
1646352467578097841,
1246788947564851501,
1653125248180930449,
1240581379808276758,
1685784176748254949,
1277181650428916494,
1468485359235659617,
1569552315140808786,
1249299761465934644,
1335380526838080310,
1163617558050718520,
1185306476319765969,
1207629149899722757,
1228076634195157060,
1164743868144136198,
1163634483593917901,
1170667005605077006]

def segment0_30 : List Nat := [
1152939236949967970,
1164001352643727390,
1527003557625173455,
1159209819610370465,
1385146837669004579,
1336506481589653693,
1200493112754114726,
1198865080419275010,
1618762879749202567,
1239149124345040929,
1619341209409519959,
1190139217919304025,
1227239021131469445,
1176288264165814292,
1425715642553415113,
1180878031372891232,
1206124537193043395,
1192909437812789294,
1525885700548658475,
1153586022187839695,
1204717438860784934,
1152939236950675479,
1228641865584554094,
1547271524838588585,
1176079630463365238,
1411890806080435092,
1155786076145582338,
1357556642304013017,
1160331045169377320,
1235398694187337009,
1259163539943379319,
1411602781261096741,
1189795212827979850,
1523072784329150771,
1177421166781538529,
1360368907970278693,
1156303880509575184,
1228076632733229790,
1156592430587031558,
1525314776450842846,
1174404312580116498,
1236806204681167151,
1212885163890077803,
1176573595771744567,
1223871685200629814,
1645790337123770589,
1191063225056784631,
1659318313325397727,
1253252427674694011,
1523923616110454571,
1161365758236901555,
1527003557625173621,
1194375088292892817,
1572040374875669593,
1161954198910988327,
1203869675214475647,
1178626096456085653,
1198535919041254297,
1172152308034326557,
1227513748445816261,
1171331108895682563,
1411036601223579079,
1170378607002341376,
1228642261974311101,
1211559218013393007,
1525885694340863437,
1153510637995602127,
1200211571490759976,
1172419627855876119,
1567816601108579785,
1176864748500418711,
1259319602018603125,
1158274203834228772,
1201054759553884427,
1233262207962870007]

def segment0_31 : List Nat := [
1710544425980086437,
1233545054308044977,
1659881469236041441,
1168813228280434867,
1683510388379023189,
1176080245920731193,
1225605273525313797,
1358117461987201024,
1164230463425687563,
1408241245147620059,
1228418719097065738,
1527003557625172867,
1240804713721581864,
1203869648773722119,
1161095415266947242,
1185306473467834533,
1157475750576197903,
1172075149853254365,
1178316791817822220,
1205557742048194779,
1229497954214785039,
1525314776450842878,
1469390088173523264,
1200211571490760829,
1212878219280281707,
1413026594897084727,
1168126927782789619,
1206123784411771053,
1202874725287448828,
1775845242495670153,
1191063225055801588,
1648618622111397599,
1469704485439713525,
1762392312430094451,
1471137437224236136,
1225545625014789229,
1527003557625171968,
1194375088292892817,
1257349220609377369,
1157835979614580768,
1523072799865393333,
1216279281630023771,
1523630030297616546,
1471360345101004880,
1545321353866379527,
1152922952682979571,
1206124537193087349,
1184183713534758958,
1466776639916007581,
1153510637994954895,
1200211571490759976,
1153778643026202744,
1467620992569926007,
1158840520723398807,
1196271131263271297,
1154628702886445160,
1645813603632214203,
1238906823231820061,
1695898931165087677,
1249306828855972126,
1651988968814630665,
1187953251534065720,
1682379884334417757,
1199972082438967461,
1329985139158033032,
1218830015058645224,
1356991491851858547,
1164511663021199370,
1252305960588968663,
1258518811742916955,
1667765175007545133,
1166737354380202242,
1198535923571765285,
1215713726188016061,
1360368916795146355]

def segment0_32 : List Nat := [
1207578021736206573,
1359524972851028036,
1220205775323770970,
1211774380036640974,
1334761280531517695,
1337304181636350609,
1373321639891411293,
1336179378757980298,
1168126930049351936,
1695338631844053165,
1248180376039862406,
1648045295483594779,
1259726352138924371,
1262722752273860387,
1161365758236901555,
1462836124023629429,
1160033492051202204,
1257349224299865391,
1163746954125504544,
1449921266852197841,
1216279281628909757,
1523630030297616546,
1172133486249914544,
1523072784329151941,
1162494197258413165,
1258474827787804841,
1203114829450539012,
1158834145954038855,
1337876196673212548,
1201619839844868178,
1192901742120980538,
1462273455323677995,
1332885929187266703,
1463117930450707485,
1171510950353854466,
1185860469893693624,
1158905134630793239,
1259319620373049729,
1158274203834228772,
1201054759553884427,
1233262207958102653,
1709409936138651813,
1231022911368229080,
1651428698954094303,
1169094428094140638,
1683510388446201689,
1233544295172358309,
1447116824806043909,
1176355956428931086,
1375006640053350662,
1338752452814012500,
1384318552406246196,
1391095392526492294,
1342096756311647038,
1387166965488214672,
1333927300660797492,
1250374728279077073,
1255686333827232097,
1268069309428961666,
1244429121264132429,
1187587528857325659,
1386273960702763833,
1212075921674719351,
1209797126277350202,
1235410857367609555,
1210650195619041357,
1235117632031478100,
1246118040145608775,
1262191870560817938,
1390229591459176811,
1239077180702810461,
1208979074394959916,
1278504916289991444,
1388822285144113987,
1472411414710461077]

def segment0_33 : List Nat := [
1243866303919181833,
1201389495951585694,
1198813610461259562,
1668891006262013952,
1178104927343497593,
1667202361250576087,
1523911163325645178,
1381210629981872180,
1205049560162005179,
1331674277401559849,
1218267065105199338,
1358682471915221625,
1155785938743160873,
1405985937653011161,
1242774217770422539,
1618201717844992907,
1163637689754464328,
1185306476319765969,
1229826643786797327,
1225282568116568974,
1157475750576263534,
1215409855104336605,
1249513541397279000,
1238213646924981071,
1220520514321379521,
1332237362042684319,
1224711783892639982,
1211774382202175597,
1206446909718925974,
1382055274709926705,
1260170692654981312,
1256247699373752655,
1284991618533757219,
1205557738710246209,
1164761802053824555,
1214570712128353741,
1216354737256608134,
1523630030297616546,
1172085104797864381,
1227513748445816261,
1176585676137886037,
1384586553850475415,
1235776784963170308,
1158834133385130343,
1252946826404962949,
1334481950941008010,
1172355650361184417,
1168418021875658936,
1249806420252643775,
1176619633476739913,
1222461015087697975,
1651430765605759143,
1253252427674579283,
1304640230794553131,
1152939235104940114,
1156067826019946505,
1358682473558610643,
1161467940430483494,
1235398694187337333,
1259163539943379319,
1546710516712548133,
1178637090377380230,
1185306454090716057,
1157526604045225989,
1359524963287835357,
1154628702887063642,
1215409845658775739,
1158089965899141162,
1227027493891129445,
1156958432421253203,
1204154303084074438,
1186701183667945715,
1240474859965939749,
1154110559123304522,
1236806217012237943]

def segment0_34 : List Nat := [
1222173838128156900,
1413026584629620743,
1167288617794879607,
1694207096940118205,
1248195771802415193,
1651430554144897051,
1253533628142481747,
1279048300923078439,
1681660460156657937,
1259907703091414742,
1161954198904897912,
1185860430665748863,
1187850859077210484,
1196561471052482397,
1696831795144781860,
1286916331227824602,
1152953689785066940,
1159496523409387940,
1168418046035742903,
1249198113715753492,
1567567001283088577,
1339639752640242090,
1473554561210646534,
1225545624797081669,
1571477502768046080,
1160049707651502118,
1682945568439100719,
1286929913619099655,
1176039500533089727,
1167086171693240382,
1525885678536287527,
1177421166781538529,
1568103901487981861,
1169349105174728772,
1227513772706165005,
1172444983066390593,
1524755586909040824,
1225835895938228226,
1564752191454945303,
1177160865842163936,
1158834156151521317,
1153834736810414080,
1260168833487270263,
1288625230494749323,
1563630612050306493,
1371941278674554881,
1205557742048195555,
1222514757459423247,
1645813638026676391,
1238906960214733283,
1286651288771839933,
1222860137043603590,
1651989106085832427,
1168813228280377479,
1680690347312912213,
1303579963052593600,
1222472075336688614,
1187948178773348836,
1259602997282494301,
1176854849440448520,
1567566996181471425,
1272930183159878053,
1154655919542239698,
1167569615244607969,
1163731147520213250,
1526440541636687313,
1161954198910341146,
1235398694187336063,
1169823129435959340,
1462836124023627951,
1155529892423831708,
1356428680913527509,
1192378235957899305,
1197120705190277262,
1211205311299833934]

def segment0_35 : List Nat := [
1525885678536287691,
1211481288788455583,
1524190457058878925,
1153304342473421190,
1199366871347761529,
1215765400320626775,
1568664730497732723,
1173768863880466518,
1618762872232358183,
1156863597798518849,
1204717648223405512,
1153575234365517847,
1172421552504481058,
1155193853357568104,
1185574050081321344,
1187280213726609484,
1202748969634320609,
1174748119931154450,
1737599494491805401,
1247009947070001453,
1359806538441803663,
1198079482775318929,
1358962041772373062,
1179954650237055078,
1672531393413924655,
1231183304018862181,
1695898902509899963,
1223129103112614022,
1651988976263722933,
1222848318031130759,
1734757941478242027,
1376554967464235446,
1299984235833103140,
1299329476620298172,
1322968426832298584,
1361775941657108998,
1612648491964813839,
1474095792234569953,
1202757858409013765,
1305517313764364630,
1321280863982223969,
1374726960688718968,
1608708179579556067,
1172422187209290874,
1163899033027297446,
1229204271933842895,
1161954198912610401,
1202183751904461183,
1188968388208586832,
1226121720773318009,
1236279134381011471,
1203332332291883029,
1304738016867922019,
1570926141844480082,
1176385842131816506,
1227235390021232073,
1170690241422684587,
1322133667165860022,
1377282830899499128,
1260168833487271513,
1165981173520175544,
1323251257722720429,
1153243881079337603,
1228076631777481081,
1378113237258317830,
1778098080920852061,
1289588949302210988,
1708851384399630939,
1211037499613295212,
1648618622112196493,
1169086458111111413,
1681817415383746393,
1378401728893104175,
1779258478206162527,
1379068030959325261]

def segment0_36 : List Nat := [
1684658072663607013,
1199494414065505060,
1686353013154922651,
1186987948602032136,
1202748969634320544,
1230460101001490706,
1685219783484962543,
1199701677342847419,
1572040356270186548,
1161954198910988327,
1206686528240271743,
1194093888173436988,
1465087442935166045,
1196907263722590362,
1192900590364644425,
1377832318335823969,
1259037664293040723,
1202472439708786913,
1546710519363421251,
1170378597205045891,
1228642261974311101,
1196089227956834415,
1462273440561103963,
1377640450480984685,
1260168862680974939,
1189052076564443932,
1568942509524112761,
1171229886100480345,
1163344329445421320,
1236242434204864535,
1258474827554025493,
1328040251687792790,
1321007701693563401,
1155199350847329404,
1197965817883480448,
1179111941727129692,
1780351863769665713,
1247899038302016290,
1710602410923751607,
1197531376463393042,
1697598569282266191,
1379068030960103740,
1652558504680589029,
1278017552328712352,
1203597271310767973,
1203150702175990183,
1684095259241742504,
1181480639366652007,
1201073588139009786,
1327454343586885910,
1694207125595296267,
1223050219796394073,
1611499250385897397,
1191042469105537828,
1651430554178922207,
1166280090812010620,
1681817415383746387,
1225545626444894373,
1257349208428642304,
1196906714002575390,
1463961955143889993,
1180326763870097446,
1200493114921473883,
1161095415266046130,
1335611770777829541,
1159790634849161265,
1176047612215181333,
1198033026253770798,
1259037642499679310,
1184190859388088323,
1185860474185769117,
1182220878282756117,
1697026793669718084,
1190768689787474142,
1680690345266411395]

def segment0_37 : List Nat := [
1171057608974954712,
1205557740739749719,
1158288015684767924,
1645813637892395275,
1211570214220177444,
1203332349539075533,
1186237051672735843,
1545321355174745463,
1172361149146759182,
1651989106085978296,
1199494138063835192,
1161365758236902183,
1462836124023629429,
1154966942470410396,
1572040362694934899,
1306454767322329127,
1199366871347761743,
1476900103624339632,
1259037664326468163,
1180799834633310397,
1163339448787817923,
1153769026242646050,
1461148863938183543,
1190077645046706722,
1176047607651238533,
1169258942498066494,
1318747858077675789,
1211262350164545744,
1463117930450707915,
1179107280529588382,
1261290823703068789,
1182205485589700616,
1205557742048194628,
1273545151977533455,
1708288754657150679,
1211037499619045592,
1648045295483594637,
1166279953490153694,
1227310163640698707,
1176405773581840404,
1568942513816049097,
1168696611312058533,
1203885658364540640,
1307491212200284966,
1163617558050657411,
1526440541636687313,
1246374783832231962,
1200509286023958793,
1172355997332836385,
1198535934845658569,
1172152308034326557,
1205557742048196037,
1160904853083041807,
1525314779101705517,
1180877824733224974,
1167840849624211634,
1160331045166383362,
1571477500016616753,
1154336785977593924,
1199366871347761889,
1257352307923898455,
1227535191137898681,
1162311953546375234,
1172422673809282345,
1192896589552407129,
1201619861588739371,
1211277880492871738,
1567816604396299723,
1157718812939468970,
1225545690730525480,
1167839682752853124,
1152962404020949250,
1252874690125427496,
1480330985004498944,
1312817233252058387]

def segment0_38 : List Nat := [
1226411418702467897,
1255096941068579974,
1153030582634418437,
1775905492196938091,
1199726000994693120,
1216834266193724867,
1226411418702664863,
1255096938421510929,
1153017370378797317,
1203616691306647915,
1153011940601259462,
1180596421294567590,
1680411323909297605,
1226974990170941272,
1490982297486721093,
1191501787417948455,
1258474827652883623,
1170391301582729222,
1197120708325646525,
1222527945969193209,
1260168868116220071,
1222809627086688506,
1229490769941989099,
1228387729653723200,
1257750486576342868,
1191202107748819207,
1682945571458020529,
1177210199800320020,
1489293660074815525,
1191917682392985847,
1229490768164390062,
1279146064199643200,
1196836992718455164,
1176059357005529353,
1152978143248016180,
1205331447438790840,
1381210643520795427,
1156067826019946505,
1358682473558610643,
1261595248247099777,
1383463878894563689,
1178873074153279504,
1387409334871093365,
1206733871500169406,
1219925755518042926,
1157995687150739469,
1386840479271133285,
1262190561383063941,
1481706340283658318,
1496404147334578326,
1367686932003574968,
1500024770218935489,
1314781367502697098,
1498888338982069437,
1291772721999082049,
1194659604909028532,
1659940614475162181,
1619144261923225785,
1271141002677342678,
1286095728276275679,
1288728581782614022,
1697026793669719485,
1288906567225037272,
1565055230587823547,
1272846757799006629,
1154655916136063442,
1176569115451756790,
1334247750655819858,
1411359939801539476,
1165306404455200118,
1545587691381543183,
1205049697564749938,
1380084674827363113,
1155786076148904124,
1357556642304013017]

def segment0_39 : List Nat := [
1218266927633117224,
1329422405949362809,
1249794604076085483,
1386273963587908425,
1184880942252101996,
1646352461034030819,
1157507500858880229,
1381771941354853085,
1278273871527170077,
1261290819438370829,
1181126250285568290,
1197973338138358689,
1154385026491035719,
1382055271824540385,
1207008547157434380,
1210921777488777454,
1259889628720075043,
1181932670356103273,
1270585539573911910,
1247241810084275025,
1207291190416371952,
1341828130550412095,
1375029387206464150,
1176708923848889490,
1410796852374884434,
1546486617369436518,
1165306404455200806,
1206686528022204687,
1156067826019946505,
1358682473558610643,
1255435366944706683,
1649169691144814865,
1157545570777297156,
1388538394330542813,
1380638544097792447,
1207252020042899572,
1240315437660377314,
1653133405581264833,
1226401729477497163,
1483114089752324133,
1198806670240301244,
1188219470494040116,
1549532277343221107,
1480147928949518380,
1192900576355244197,
1368334466376602249,
1518637442103502113,
1205049697564749938,
1380084674827363113,
1155786076148904124,
1357556642304013017,
1273980833663660072,
1253434671788204387,
1157169536520368337,
1199366892167835819,
1185590950330060870,
1546990549922547069,
1154049948578242688,
1257911671272343159,
1158641645975130199,
1203616712042483977,
1202754121236312153,
1682379882556503945,
1166271708344627334,
1359243763442149203,
1337721047624110244,
1496650008051651771,
1163380405025591457,
1253991225562059669,
1198672821464691382,
1411602791495512887,
1292545943703097931,
1214570731223114957,
1187625609149444403,
1708288765395006265]

def segment0_40 : List Nat := [
1168805122503569652,
1176850661696612181,
1372772227945320589,
1779782051967166637,
1481274092734484557,
1652559340774520998,
1255781524166291569,
1671686931019233321,
1181926006990237792,
1655642774233745206,
1481976274850768016,
1497213026829935897,
1275091687295427015,
1520561793441996949,
1217790909023363648,
1382899619209703584,
1156355145188904965,
1215409846783574750,
1157995687150817571,
1256247711487578213,
1212056132696404161,
1218801150276944698,
1359018090525634881,
1384913378835907372,
1380647487375376384,
1205894259986804922,
1358117461987201835,
1164230463425687563,
1252874676839387867,
1211774314086830466,
1185859919967736627,
1231503669450707134,
1359524975803626305,
1238505153469800640,
1256247699204808815,
1212056132696404161,
1218801150276944698,
1740784194439782721,
1338752440094509090,
1384318552406246196,
1198945298097463942,
1167858302088904756,
1197683883328917762,
1156067826019946505,
1358682473558610643,
1255435366944706683,
1649169691144814865,
1174721454550413572,
1490418079225501401,
1172636092179795984,
1168176753865217397,
1217675681030627843,
1185296040996716704,
1156631325643239750,
1199658190187315935,
1161365754781249605,
1548969395907712629,
1191220725161660598,
1225545710646228145,
1155466806313087024,
1356428680913527509,
1161134513543016489,
1524190456957989029,
1172721168332533775,
1548401822824215925,
1189046509888827472,
1569227466373939462,
1244402456931811760,
1163341999711712069,
1198240419375706116,
1334481941814051637,
1235678383299973157,
1384586562977173863,
1167621358006857891,
1740380881555923112]

def segment0_41 : List Nat := [
1202799271118082049,
1645790337123772297,
1169086458111119539,
1176321754843510617,
1483142023936659620,
1386273951172473020,
1289800739904885100,
1646352467544135865,
1233786876302389360,
1228366379951265519,
1290142690427678983,
1207277202645112573,
1226789243942867254,
1216261760092383265,
1271754594825474141,
1653131756313823125,
1244825631503278093,
1167569405828817562,
1548969396142825472,
1165419997386190973,
1490982300689826063,
1169827733728538919,
1358117461987201199,
1164230463425687563,
1547838802540688091,
1178350805322870803,
1199366903644238043,
1187638929031057495,
1524190458333692729,
1167576210051924027,
1227513748445814952,
1198865080419283285,
1618762879749202567,
1235776784961269897,
1411036601223577959,
1274575115940024452,
1339007182205628596,
1168132992799101253,
1386273951138898005,
1255428767777738916,
1490418045101551889,
1174748119939387878,
1711670673711498969,
1184850158866309258,
1228366379985712867,
1226810820667781383,
1740947843580852257,
1179114141370499882,
1699293446387146929,
1156702800947568652,
1381220148250169566,
1681660297619030099,
1258218713988683478,
1154891835753144506,
1682945557968060787,
1184183713534824510,
1776977193441661085,
1258314165091029070,
1681253890525267693,
1199375459175206969,
1198806670491960472,
1188219470494040116,
1462836124023629171,
1218017337253597340,
1330548237170279029,
1155498420210184426,
1356428680913527509,
1250362081160294441,
1333927306381865313,
1340479841380225053,
1547271523226755238,
1166731922392965371,
1158834156151521317,
1225586374876811264,
1461148841927712813]

def segment0_42 : List Nat := [
1157169399114264739,
1228076632196014251,
1278252845145895002,
1335611758162075661,
1213795624950403073,
1697026823063889799,
1214358781084659801,
1202471987696924395,
1166279953490276709,
1185860469723588435,
1219400245456179422,
1337870499413316225,
1219636791417884796,
1332518907281474173,
1156594839529054220,
1181351716034965726,
1251201286780875076,
1191818860019695962,
1225386618396651813,
1336460811775132299,
1248065823441002835,
1196558048451084508,
1197683859924856999,
1172915988468527164,
1686332393923633313,
1214978977281446190,
1649184939554568083,
1180070028946370781,
1381486294722832175,
1167569407473012852,
1257349229735698432,
1155786076147150880,
1357556642304013017,
1218266927633117224,
1329422405949362809,
1250356037419512043,
1176287094492213601,
1168164931635105808,
1336742125538299989,
1159790634849161265,
1334481941814050837,
1198825501725217026,
1156611265762701959,
1153247581696242014,
1337870499413315961,
1483665185646813192,
1333363194839715955,
1156624526326226956,
1181351717662290142,
1244164412362117375,
1250335840552354143,
1235398901302599937,
1167569405828879515,
1229204270357139456,
1167851705288355888,
1358117461987201282,
1164230463425687563,
1546146860203365083,
1167569817558475418,
1227239030812292473,
1484079499918028890,
1359243763440083116,
1187280213726675756,
1202748969634320609,
1184567168542134601,
1711670648781023407,
1245941497685709977,
1359524991724885745,
1215250433374572875,
1738125883233818351,
1255802880733863949,
1381783098170046505,
1188105877568761925,
1527003557625173363,
1199748537263132710]

def segment0_43 : List Nat := [
1523630030297617859,
1154628702891888710,
1570914734109159611,
1160623240688881692,
1200493114920903979,
1223668000625954849,
1226950802300953974,
1200784708659351635,
1523905686130795811,
1170667073636687886,
1548118089281925302,
1258852034587091316,
1548969396142825472,
1161954198910611581,
1487052594358026623,
1267211135972593722,
1260168850902136187,
1177146359260086331,
1258474831477817381,
1191791439811080329,
1229490740397167790,
1198897997573374044,
1169820931518890036,
1545587691599610031,
1173002230237384733,
1229778950906798241,
1238057174842216569,
1490418074326984409,
1247341936852545765,
1198898015453447907,
1204528254141071412,
1618201726098593151,
1161110325358252845,
1259037662984298661,
1207578296427426972,
1228642261974310994,
1382138555892486549,
1158551027629404532,
1177242015022211200,
1257635919490465829,
1258831006423016518,
1462836124023627776,
1154966942470410396,
1201619843099525491,
1174952078163431535,
1261008463908700541,
1179106649253281950,
1161365754781249641,
1462836124023629429,
1153278092610146460,
1460022801594438009,
1485369498528928557,
1163339448784848246,
1154073174368489506,
1158834146756994679,
1207533373637480448,
1215987431904400096,
1197402593153454294,
1461992027057210447,
1527886061102579871,
1172434951176725064,
1306417665878787378,
1201619839542686287,
1154702516034261198,
1710544396082208955,
1307261815950201379,
1207269680143524427,
1300173679272137226,
1208697677666211128,
1203950331042644514,
1167562947825054068,
1526440521017544704,
1485978911762485274,
1487052594358027285,
1299104815927210109]

def segment0_44 : List Nat := [
1228642263551259967,
1166271708261920897,
1260168833487271763,
1332866136840786220,
1201619839542686749,
1154702516034244785,
1645806319669862587,
1332638127461462260,
1524190457261770125,
1160613353087266896,
1552378224376399147,
1159125157135102589,
1259037661878633763,
1161768248078446609,
1550138712835867941,
1176093162447654968,
1163344327901057206,
1298565773870731287,
1258474856778510397,
1171033298481484582,
1682379870413920087,
1300995424807621056,
1547276763187860513,
1191836667829384354,
1156380797768283302,
1261019166833410185,
1550701722280263875,
1487353714184508025,
1261063658784933641,
1179111941726486549,
1531541243759657137,
1487687069917012602,
1488521456347783368,
1176309509880824070,
1167839684681028982,
1571477500016615682,
1193831242003132582,
1466213274189636705,
1161954198909440148,
1228076660650545535,
1189665192507658298,
1197120735269811935,
1157295986596892750,
1694775749803958443,
1243569436129734662,
1710544426047063767,
1164845365338681497,
1547276767918896589,
1170750364746276878,
1199088215580217526,
1221895587390181496,
1648614017907255019,
1171012252973101059,
1681253915741624151,
1176860074304725144,
1261290843966627957,
1199390851868250236,
1176309498583859355,
1167839679245209766,
1571477500016615682,
1169265401681162406,
1648044959267819789,
1165881104825397295,
1205557769865629869,
1203707333621567550,
1546710516712548281,
1153305028717228075,
1464524546069131641,
1158569028648456290,
1523372285585789193,
1172354549459746830,
1651989106085703864,
1279714506426372152,
1152925079177351277,
1159679466690531358]

def segment0_45 : List Nat := [
1666910156589385334,
1410765164079047584,
1173187718365946042,
1243301983801348387,
1264407111208784266,
1670016821980082485,
1186824196067594616,
1235961723396374565,
1158009429518610539,
1413865302421241957,
1174054056068575308,
1191789452076835114,
1232033226550436237,
1176573595771257755,
1221616590157238323,
1651430559447328695,
1253252427674579283,
1738440122503243563,
1523995965192505380,
1527003535361916997,
1166443231803797529,
1225545695277269183,
1154701270788517903,
1198809163585667259,
1176093162445352982,
1257911671272689846,
1178391086720709425,
1259037674561548507,
1172921624908210181,
1229778951175196833,
1489132587551453414,
1778648107753482089,
1227070577822331155,
1738125879105947683,
1255685994649387559,
1341591861395252988,
1204452482868707551,
1411893468490081172,
1242176153085054976,
1167860919335883147,
1163344340434333954,
1212878356504735828,
1181932670356103479,
1265293727303345324,
1241332027141632319,
1189236593635500162,
1176850661410750732,
1210405967372071193,
1523353942032335668,
1161365754780864678,
1526440538985834101,
1156067826019946505,
1358682473558610643,
1157155656173219954,
1205557759764967595,
1159125157136224284,
1524468633433220387,
1186701183667626066,
1619341236823408677,
1162231277915500790,
1257911671272689832,
1163386450390364593,
1214570713738982293,
1181095459632549979,
1359806509586441121,
1172914062060552204,
1646367895033045153,
1272681484930077094,
1739814796445054705,
1185936422905975046,
1152925079177945269,
1160049707652173854,
1206686528240272687,
1155472509912150076,
1356428680913527509]

def segment0_46 : List Nat := [
1185059886563422249,
1525314757089882271,
1182567430938669062,
1524190456924168355,
1153574958631956497,
1163906384736363816,
1217211530098135160,
1239343324826920569,
1162231554172874836,
1257911671272689832,
1163386450390364593,
1713394428371211157,
1178679150186967130,
1229770501765731225,
1179111941726933114,
1778648103826804913,
1240315297587400930,
1649169686414911425,
1246211703586021388,
1670560613662365413,
1226964679432204548,
1738688967372077091,
1290424784986984709,
1413294037109031132,
1172914067394252845,
1686332397412913313,
1239079237172015708,
1176092892733202806,
1154891830316320038,
1197683866349994355,
1167858302089687088,
1411036607129059586,
1178626093969191017,
1413294042006950809,
1155181143861481517,
1207260265306157434,
1238057174841757911,
1778648107753481945,
1180064256711910101,
1167562947825455593,
1527003557625171968,
1188123607216640030,
1257911671272691059,
1175530144572715441,
1525314757089883511,
1158360582941552646,
1523062613544964363,
1161659529957969921,
1204155607511213349,
1186701183667568673,
1411602785858572325,
1217211530099519491,
1239343324826920569,
1383475967884219566,
1228642055815913556,
1178105340375060531,
1708288781901633239,
1189524604057473203,
1682379882355467999,
1168812953115775046,
1226980370735413077,
1185692864064712832,
1161365754780864678,
1571477500016617077,
1155550645170483366,
1356428680913527509,
1185059886563422249,
1206686526629724319,
1194093888173830188,
1465087442935166045,
1180518498757644388,
1158839988113724869,
1157430815216848896,
1411036624342811357,
1158371440870535174]

def segment0_47 : List Nat := [
1214570734173724939,
1183102619288236339,
1204995956467531815,
1172419627861897220,
1568942510058653129,
1189812869588349174,
1215736470875226419,
1223622232800465024,
1199088223498847604,
1383746382464491525,
1202757284154078500,
1161665992909918413,
1698161447492837554,
1384149010688110743,
1780351869673183177,
1230403679256727863,
1653125245228459759,
1226962345318813958,
1739814801712891939,
1255803366625235766,
1226962168059351864,
1258774378352953046,
1228642057241972736,
1203738941342863411,
1651989106051786681,
1279714506426363951,
1199654346997187383,
1568108502688415813,
1165408727526600743,
1197683864252928271,
1205331447438790840,
1381210643520795427,
1273980833664020689,
1253434671788204387,
1154711854779159017,
1228076653939437755,
1176385632740364330,
1253991225562059014,
1176621961497956438,
1523372282901373847,
1158889727123464223,
1257911671272690049,
1199133772432617905,
1384023546990125869,
1282130270202974245,
1198809165432329547,
1153266271753876047,
1386273963587907961,
1255404579008925815,
1779782017741500689,
1285648983920578637,
1670560613426206113,
1172917226936099419,
1535779644723945587,
1206979965744242879,
1184186119437230318,
1212056475840803009,
1218801155041678138,
1645585182608384388,
1152925079177945204,
1199748537263132710,
1568666782755886531,
1152922949549977650,
1570351853143613813,
1157245678386196499,
1204513826322518187,
1156952596365996095,
1226673654973429192,
1168126939593670725,
1694775778378743981,
1185655137678262328,
1161365754780864678,
1260728625934661237,
1199659476966830194,
1568666782755886531]

def segment0_48 : List Nat := [
1274825801887469677,
1411036623000510547,
1153266271749124102,
1645585183681892729,
1186422868847345986,
1568998082706854813,
1186701183667626047,
1240474862716284965,
1154073174371561556,
1259319620406630007,
1189795211726262500,
1185031870425018675,
1210634939860197407,
1646367923856367809,
1358253038342254866,
1491261053262276398,
1713752733985403063,
1568531706624206786,
1193735377393247314,
1466213274189636705,
1164001352641499284,
1545587711799879119,
1158371440870535174,
1214570734173724939,
1230339836699898163,
1569790705399326447,
1156938710336549127,
1227235368379192774,
1245826320486617910,
1547276778120599281,
1223714665750745349,
1199088240746849652,
1167562947825512759,
1206686528240271360,
1155472509912150076,
1356428680913527509,
1163667788333412393,
1568108527636084177,
1183683852041392264,
1205557743826501653,
1164761802053824555,
1740380881555924429,
1274890811356966992,
1203902091513364563,
1491074451952185493,
1216261762723463284,
1185866241790447701,
1781488562665198767,
1184567168542126309,
1467902392552794287,
1384149150764642578,
1649169686347438025,
1156723551461302284,
1569227327564095710,
1177511532646515120,
1204717646361473188,
1233723033926914359,
1738688965459580655,
1226529620615655561,
1489012145119324197,
1290018237424058733,
1167562946432955040,
1225545718463324160,
1163708882348077081,
1568108527636084177,
1189250263115935763,
1680690345266391203,
1165881104818397379,
1651428701537927341,
1174887343618093120,
1697026822628934013,
1154645345707774169,
1645806319669862587,
1166790403257258289,
1619341236823408677]

def segment0_49 : List Nat := [
1183693056051417122,
1525314760478818325,
1241125084024779531,
1570914753470121371,
1182575135925579866,
1523062619184861347,
1159398110927491073,
1524191534492115129,
1153552841703198789,
1199089382368343332,
1180524276072796177,
1491818363452921285,
1167562946432839861,
1225545718463324160,
1180315905974005785,
1433608766852523867,
1287197655442387420,
1228642263551260087,
1166271708261920897,
1201054759202338643,
1214415475586027566,
1197120735336990443,
1336314345438040142,
1206124538950083565,
1223144912215437634,
1566441401351882677,
1217211530098135089,
1524752219419846265,
1152922949546110979,
1565878509145010549,
1182545310771236892,
1259037661608370339,
1223291833678508049,
1563630626240853729,
1153613441959547432,
1168418024576001318,
1169034377337688245,
1683231703858046809,
1187893061469934016,
1207269694103201544,
1287534859612153011,
1154656465875801537,
1289172100238504318,
1244996763134068153,
1152925079178838099,
1161954198905954357,
1571477500016615807,
1207904990838665382,
1547271523226755238,
1183628046922567729,
1205557743826501653,
1164761802053824555,
1259037642415207885,
1169258942498066494,
1709409905704104205,
1189364065243066690,
1648044928565307555,
1163183453577388040,
1569227327561924762,
1156963654592844980,
1204717646361474504,
1186257394528718868,
1545877852241761655,
1168695374478918082,
1196558038065854176,
1197683859924874968,
1167858302089621564,
1198243857323049218,
1217679513275273430,
1778648106947954535,
1184850157761442095,
1671686927059146467,
1229568530634174560,
1368602281947177532,
1312254358613918464]

def segment0_50 : List Nat := [
1602226632942117426,
1603613176261223994,
1492732534077994165,
1443205297094755343,
1493616121174266317,
1444612826409714705,
1335323494603113170,
1215210834726682651,
1494965498375525566,
1366899327448646397,
1386279117598729409,
1566218461091922764,
1207073562765223022,
1167562956046291116,
1526440538985832448,
1286995892487713188,
1473042277594105279,
1224212003598800067,
1567567017389421187,
1157235790818693592,
1205557759764967595,
1159125157136224284,
1200493114918974755,
1161659529961836577,
1204717457919452453,
1287283412227026967,
1284971202222241207,
1308958912486650362,
1163339468435640793,
1190077646473031843,
1529852240521233029,
1178352870217200099,
1597454492144570587,
1206152376114950612,
1531541227921101449,
1308668709847261610,
1222472077951864870,
1497178951427911979,
1596328730146260521,
1287825210981585266,
1471072502327743924,
1498305740594422240,
1212900967529103564,
1499243704878936447,
1597736572408567333,
1224431287648436480,
1227243838810079316,
1160814655179587739,
1172351278820053254,
1160049707645403188,
1380084674961589551,
1204768497485361338,
1406548821807252261,
1242492881121874186,
1329422406016480135,
1217985727550681321,
1357556642438349429,
1155504876066517003,
1234835675547996885,
1306334510665429040,
1225545722322358863,
1210117209639629053,
1646385289621214099,
1500944580754625746,
1442081311869362306,
1501778345756079318,
1163339448785318921,
1244990279343304778,
1185329347255402579,
1156631119604355077,
1238213646924980446,
1386836699498324043,
1332237362751438923,
1220237871062454508,
1368869988178325710]

def segment0_51 : List Nat := [
1502309961287143782,
1409926796573467313,
1243010956468478225,
1181932695223279873,
1220814083120755031,
1216299638128050831,
1199136260097250115,
1382055274777142061,
1270594611148939456,
1319882011372790609,
1214415475586019343,
1697026822325405419,
1160561266221077317,
1525877776031180075,
1162582020296683625,
1203306715831996585,
1171589425379037215,
1312603237781696696,
1225881322426429664,
1311477417567866903,
1231516865183101596,
1165605619207643969,
1198572622978511394,
1411602791495512887,
1190132622924271725,
1318184989594112645,
1503657674009720029,
1214570736054678539,
1178588174530884320,
1385146823777964953,
1288632928332666079,
1317340651167892925,
1168969715548082357,
1344691729029437273,
1504561211517399882,
1659873196342821136,
1166279611587612796,
1228365700255983326,
1192654354403119159,
1335897847174230845,
1210367007538782418,
1218801152356783002,
1232025202444132646,
1219654442150260986,
1235115165512266157,
1390796664885620807,
1254017702779187561,
1387696385541690187,
1335317709717611750,
1391135581390119125,
1172351252496326845,
1160049707645403188,
1380084674961589551,
1204768497485361338,
1357556642438349605,
1155504876066517003,
1329422406016479957,
1217985727550681321,
1383463883692298869,
1250617585309397195,
1252874676839387477,
1268069309428961666,
1244429121264132429,
1219636783291568149,
1332518905738871421,
1244126891763097839,
1342399659734622559,
1156349850668617744,
1181932672386126558,
1158046265341768217,
1337304189688877157,
1206457621871718640,
1219925756860953393,
1238512924944142716,
1220776977520566383]

def segment0_52 : List Nat := [
1160533080263692706,
1525877776031180075,
1207899491547099241,
1524752219419844774,
1153574958631956497,
1168418024576001318,
1225881322428928538,
1339007195862552599,
1234606495861706852,
1249488450534515345,
1198858484658098225,
1158839984959341191,
1163380405025591457,
1335611767925355413,
1167282719666966651,
1341314589868896341,
1186473997649891582,
1385434277366203293,
1212326610342617292,
1174615216815706346,
1235117632030806549,
1246118040145608775,
1254016868177850756,
1253716283817841483,
1261011061692219742,
1338458941710586051,
1254297999592681833,
1216565501554668354,
1269452772785426905,
1507045549312430407,
1160814655179587739,
1172351278820053254,
1160353447799685172,
1206686545956934961,
1156067826019946505,
1358682473558610643,
1227856182332911934,
1405985940606858121,
1218548677504094439,
1331674274415420023,
1342958835687813665,
1225545722322358867,
1340785788632953308,
1324377036094825041,
1213731850859208899,
1681817413606025095,
1160561266225893582,
1525877776031180075,
1162582020296683625,
1203306715831996585,
1171589425379037215,
1564752177795264696,
1249752679927083853,
1388538394330542921,
1158872278907957788,
1408800814089400705,
1234593026138820624,
1618762866561847953,
1306609938602627300,
1565878496799113799,
1309439940079497701,
1409926793686700147,
1229814613548732652,
1215409853494649742,
1342368324156121360,
1225282565548613857,
1220865908374573414,
1472452873059312271,
1288632928331092814,
1709409913222071741,
1203908616777663721,
1169867728628659949,
1389683274644033593,
1528748470316429513,
1390488457679631179]

def segment0_53 : List Nat := [
1659873197231653040,
1199494414062858857,
1774990166163912530,
1366003904056180865,
1221352978118435650,
1260545352919048438,
1507331785076109559,
1226669875543752896,
1167562946993021109,
1526440538985832448,
1161954198905679920,
1229204278544306559,
1155786076146298940,
1357556642304013017,
1207826855582609448,
1695338631004221606,
1211034474787025114,
1205557759764969357,
1159125157136224284,
1524752219419845923,
1153574958631956497,
1261290816836740390,
1166764150110892359,
1158839975832203301,
1239349373533900800,
1259037644025837607,
1240299221949370799,
1649747614462908353,
1507160034944110853,
1259882551871422619,
1168408401517592654,
1215144794939142413,
1203739631414816897,
1648044957222471609,
1169094428094025909,
1197978698088748889,
1257638099881590908,
1360368909010460945,
1156432455092858992,
1652554804851315422,
1227092295636869133,
1192052388732889123,
1152926275618365663,
1258882339821330485,
1228076659745724201,
1223871685200818266,
1737005345559548125,
1259724152813514882,
1510983681732658979,
1645515156472090796,
1160239854874022004,
1287776902894949681,
1205331447438790840,
1381210643520795427,
1156067826019946505,
1358682473558610643,
1227856182332911934,
1405985940606858121,
1218548677504094439,
1331674274415420023,
1224154809747255368,
1410485072092271235,
1268068209246212442,
1244429121264132429,
1160533080260333984,
1525877776031180075,
1207899491547099241,
1524752219419844774,
1153574958631956497,
1168418024576001318,
1308297276647838040,
1261290827793322453,
1157487574768759111,
1381771941354853085,
1234606495861706852]

def segment0_54 : List Nat := [
1249488450534515345,
1198522994278634026,
1411602791495512887,
1198240420796198986,
1411036611693003573,
1178567828393800104,
1385146823777964953,
1213852388211675608,
1651428698752923527,
1507424331644620856,
1185305216420561088,
1206460104377767148,
1409926793686700849,
1206715530462367980,
1409082506145219374,
1206967320755822830,
1224434844113621230,
1259898975877390575,
1181932670356103273,
1224711992045998400,
1247241829583081581,
1207291190416371952,
1391354385745101631,
1244225040092755182,
1191789451807076703,
1192654354403120368,
1335897847174230845,
1210367008998400210,
1218801152356783002,
1235410857366839590,
1210650195619041357,
1275660475850215764,
1250617237095727357,
1270964888030982556,
1583946706885972813,
1254275729264521575,
1216565498432840514,
1309716473375121878,
1581694965793034249,
1510218068529525149,
1208740829202085366,
1207022982187352478,
1167562946986594388,
1526440538985832448,
1166457798533836832,
1380647487375376575,
1205894259986804922,
1358117461987201835,
1164230463425687563,
1331111118337110747,
1219111215174217961,
1333927316011397755,
1250617585309003985,
1252874676839387477,
1330556754258727298,
1245554952518604175,
1158858386378609051,
1257911671272690049,
1153768472980381891,
1259319601951592823,
1192673043836149796,
1201054767373083453,
1160815654602977307,
1523062613544965421,
1157797358194036770,
1523905683446165683,
1364040313190711362,
1389665600444171655,
1382381134280749315,
1359243763441235331,
1181124873966571757,
1337870506930566049,
1198544026748506370,
1411602791495512887,
1163380405025591457]

def segment0_55 : List Nat := [
1412166235439219605,
1330870385522544829,
1185329364370371985,
1219400245452148926,
1382055264243737217,
1332546386770386956,
1215409846783575437,
1238506463803793647,
1181351715968368751,
1270585539573477656,
1247241810084275025,
1207291190416371952,
1251741500754457407,
1212075921674707148,
1209797115003376442,
1235117224613552339,
1219654440002408519,
1253993774305308993,
1390796659211223883,
1262438503587164548,
1165889557264458086,
1382620967000093056,
1551533653854950789,
1278472963312853352,
1155493056835588322,
1269755823263084958,
1645515156472091908,
1160239854874022004,
1379521527506113841,
1205612510115434681,
1356991494804456231,
1164511663021199370,
1329985151421285079,
1218830015058645224,
1410485069005369971,
1173243987690533117,
1252305953240682787,
1157202955491168603,
1205557759764967595,
1159125157136224284,
1200493114918974755,
1161659529961836577,
1204717457919452453,
1225881322426429664,
1261290827793322007,
1219681445732495687,
1414418643559268989,
1225587202163216663,
1249488462515822637,
1198858484658098225,
1235961723396375175,
1190132622924271725,
1214570724644246149,
1206183567373087559,
1161112880075485833,
1168132994442941253,
1336742120709333077,
1511302717475377293,
1186463484426388221,
1343504672979628237,
1360368919747748689,
1206686391189639404,
1332518907298235182,
1156597037761720749,
1389103821255274718,
1342370730212685050,
1181932670356103393,
1388294048875729151,
1337304191299683073,
1249488244898525377,
1368869992238695247,
1212075921674707148,
1223309563957392186,
1252861205237506305,
1174615213812629642]

def segment0_56 : List Nat := [
1253976189149565268,
1395359151430157131,
1254311547681165731,
1216565503902208834,
1360940467369304534,
1156074770059108581,
1513261371862897919,
1366899332280750931,
1386279117598729474,
1203943384067429637,
1200797817096373974,
1196268657329610938,
1461710292769158225,
1180242307866448029,
1260728625934661467,
1166789029279731746,
1201620392721002533,
1197689014741684279,
1695338660566459467,
1223161131154681985,
1651428687696496565,
1223412094698647682,
1681817386846119649,
1168813365602365487,
1683510387138226005,
1163065397172875429,
1391894315982446971,
1167562946986594388,
1526440538985832448,
1205331447438790840,
1381210643520795427,
1156067826019946505,
1358682473558610643,
1218548677504094439,
1331674274415420023,
1211793965611299019,
1248928323247383347,
1268630335622795673,
1525314757089882437,
1182567430938669062,
1199659773100908707,
1157797358194036770,
1523905683446165683,
1304358825407250498,
1159413241526715033,
1158877910194737477,
1359243763441234305,
1181124873966571757,
1337870506930566049,
1166737354380202242,
1335047029621661733,
1198240420798754900,
1411036611693003573,
1187587528857325659,
1386273960702763833,
1343211797233651831,
1253720540683489399,
1206460104378553603,
1333363194839716657,
1156355145186074918,
1217971715587367646,
1220209279983608000,
1182502504640188622,
1224704706472202258,
1413865306313969773,
1249524530744455409,
1251741497802462031,
1212075921674707148,
1209797115003376442,
1235117224613552339,
1210650195685167175,
1338154792342442324,
1250617250048012955,
1254310571212919570,
1216565503902208834]

def segment0_57 : List Nat := [
1261008523483988318,
1338458943254024387,
1269497648332956063,
1514930832293834792,
1167562946993021109,
1527003557625171968,
1158928344886026293,
1200493114918973825,
1183693056056463412,
1201054762674421781,
1160815654602977307,
1198809145835337005,
1157732486475821078,
1523905683446165683,
1168408415006588994,
1775271546097709325,
1189648839292457140,
1648616148210243295,
1168813365602365487,
1199453115986487125,
1514712851967914160,
1515187931987292425,
1167562946993022407,
1526440544421666816,
1155786076151025690,
1357556642304013017,
1244990279345090600,
1414418642216484947,
1154049947957092547,
1200493139933939319,
1152922949549985825,
1201054771801379189,
1160815654602977307,
1214570713738982701,
1178626093969191017,
1204154286020236185,
1159398110927028289,
1524191534492115129,
1341600173869183107,
1359806508828848351,
1154379457227076096,
1226962139353535752,
1227806633088206550,
1384868774791872888,
1648321344205330260,
1185597204890722523,
1257349202003050565,
1204731524039569440,
1378958706301702949,
1155510514050298043,
1356428680913527509,
1261339605252010025,
1254560502875087213,
1158888763877118339,
1359243763441234305,
1207866373073719460,
1384586543615905958,
1198240420796526595,
1259037645804143413,
1165644849374007419,
1259319600140960125,
1309432175068549197,
1360368919747747955,
1207015140435878079,
1184186121467252974,
1207271401233731602,
1385434272534909759,
1243291056028836228,
1167562946993022217,
1571477500016615424,
1207904990838665382,
1547271523226755238,
1154635986832019565,
1228076653939437755,
1153214730871820330]

def segment0_58 : List Nat := [
1568666782759149945,
1176385632740340999,
1227513750911996166,
1235771288287637845,
1545877822096351591,
1185631152074544392,
1618201702694076485,
1199748537263132710,
1527003557625173443,
1154049947957092547,
1200493139933939319,
1183665431682125857,
1411036607129059349,
1154701270788517903,
1525877797774602427,
1182578426290155539,
1412166233691873443,
1244990279343640577,
1205860957265367123,
1391957327347011635,
1568666785726931125,
1176302006617432358,
1204154304492004809,
1159398110927028289,
1154908739653685433,
1153505553642844226,
1203026182679049508,
4608]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24 ++ segment0_25 ++ segment0_26 ++ segment0_27 ++ segment0_28 ++ segment0_29 ++ segment0_30 ++ segment0_31 ++ segment0_32 ++ segment0_33 ++ segment0_34 ++ segment0_35 ++ segment0_36 ++ segment0_37 ++ segment0_38 ++ segment0_39 ++ segment0_40 ++ segment0_41 ++ segment0_42 ++ segment0_43 ++ segment0_44 ++ segment0_45 ++ segment0_46 ++ segment0_47 ++ segment0_48 ++ segment0_49 ++ segment0_50 ++ segment0_51 ++ segment0_52 ++ segment0_53 ++ segment0_54 ++ segment0_55 ++ segment0_56 ++ segment0_57 ++ segment0_58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 12 keys) 12 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1739095377594663763,
1153064882832017438,
1156067826019946505,
1358682473558610643,
1156442767504560644,
1393020556836889310,
1288172327434870965,
1646116265506129856,
1525064018998166512,
1557262936808015258,
1160331045166383266,
1436403510393062705,
1159212850283959097,
1203306701506295075,
1161768524314669315,
1284971225778464037,
1171589425382166790,
1204433006816526520,
1256291620118008257,
1214904514739459479,
1516619975367161098,
1432744404264330221,
1237082946217861673,
1556300575982362839,
1226756808985104889,
1618201702694076485,
1167858302089687088,
1572040359205388546,
1193836740249186343,
1466213274189636705,
1160331045170925716,
1185631153685280049,
1215260725217005661,
1229770530388735727,
1226226152894034032,
1207252024339093535,
1285632908915904822,
1216261776917231009,
1286461110105280738,
1618762866561848305,
1308870255873331428,
1411602802802823641,
1163361711110049901,
1286651258471510933,
1165037779253637147,
1525877796970403275,
1286724167673098259,
1740380881555923947,
1159125157136683537,
1259037654998431011,
1393088319496949843,
1568666798290194613,
1171229886100824078,
1204995956501033224,
1222185724208820896,
1524191553013768199,
1153561010608746627,
1203026183919867172,
1186424938165522483,
1167562951600911261,
1206686528240271360,
1188123607210586172,
1487052594358027635,
1156067826019946505,
1358682473558610643,
1159999278440378909,
1198809163652769071,
1154625405547851798,
1740380880750309563,
1160612382756942309,
1200493114918974763,
1392834461629059105,
1216261762723463284,
1185866241790447701,
1646352467645850799]

def segment1_1 : List Nat := [
1305531592039133296,
1698161451452789345,
1215248628801155292,
1739251989198423791,
1248922682663134477,
1488167639909359663,
1191860987995976475,
1228366353124320426,
1169253603323302199,
1738688965661061203,
1255710242753598735,
1215409855104337961,
1279425819328004422,
1524191544459497657,
1393391569585127967,
1517714245641433268,
1152925080822174077,
1185100980578086937,
1206686526629724319,
1196626063603593260,
1460584461514687565,
1157835979614068789,
1200493134228877491,
1263068999487615154,
1523062613544964165,
1184171000213389390,
1228642055815913555,
1207542841321705523,
1525885694072451808,
1154472442670002318,
1523905665109467250,
1210636041770897479,
1204717440388133057,
1197515021244289332,
1699849132242224207,
1237781885967159727,
1778648111847380935,
1215202381381177793,
1649169683461748463,
1226960696437264645,
1738125883166713891,
1234390520214741543,
1228097110601195691,
1213840428881170649,
1775271576095901575,
1203990181249421531,
1681253913695102701,
1166280090811985984,
1199940285737506643,
1173582771705086004,
1257349206885302565,
1166450927206920224,
1225545693666721983,
1236039157110333580,
1237089945506051235,
1174052401347448881,
1215691663041937710,
1159790634854912457,
1200493118391058453,
1153856708521333290,
1198809147714732407,
1155199508285984769,
1229770497386959232,
1179111941726933114,
1490418058791854257,
1184600020812140621,
1740381027686033583,
1274380384024524049,
1713358901104306117,
1242000848005763493,
1176015813854304151,
1170499329898508509,
1228642261974311101,
1193017809189417062,
1525885699744384299]

def segment1_2 : List Nat := [
1191887786077761675,
1205576432136361126,
1272285038973595965,
1435273572075672027,
1303860688473583636,
1152926180552725336,
1194375088292892817,
1490982316091720793,
1164001352641818919,
1568666804464281039,
1165598600110354581,
1228642054306197588,
1211237405576384563,
1570926158722676171,
1210631708941332633,
1467902384768118977,
1191841332567142517,
1227240316114396326,
1170672501698293783,
1309985528531465671,
1618201702694076583,
1165332723680096263,
1202183751904461071,
1193745136745455669,
1466213274189636705,
1236039157114294420,
1320445511582471331,
1153229026010354055,
1258474827652731257,
1152922948125290500,
1321020755178238325,
1155199500906999957,
1229770497386959232,
1179111941726933114,
1646352450296697009,
1305531592039133296,
1713358886574584417,
1207648804429967580,
1670560613627973714,
1181650438744428606,
1466776648690333491,
1181432599363834400,
1487886228803651322,
1191496223317274902,
1204433016011510024,
1391371987024343467,
1524474191961780825,
1526440516689020196,
1167006738962124826,
1523062613544965415,
1192902840541761598,
1518839134000051499,
1152925081057887528,
1161954198911791458,
1527003557625172351,
1281364598058594321,
1199966177443446805,
1182199650393944114,
1523062613544964475,
1245251015064129537,
1258474827654137493,
1168126926541799432,
1525885678804742317,
1199454279842312334,
1713209987666421790,
1216382871262529430,
1197124900197484584,
1225545690731212969,
1226789243606904929,
1655694603164219425,
1242161927431041313,
1645790337157665035,
1189367501670617265,
1651988968646752419,
1168804983050514677]

def segment1_3 : List Nat := [
1681817415450859349,
1261097372876091439,
1257349202003050677,
1169820931520458784,
1229204250157056175,
1167921253345595528,
1548969396142825730,
1152922955371982973,
1546710497387274613,
1153229026010354055,
1547858889332588921,
1162222687164204308,
1258474827653021864,
1165598600107376648,
1201620387822497876,
1223866187575775287,
1489293666132173021,
1216542683456246248,
1202757284154077408,
1239634561458770125,
1699293463433111389,
1230179175478399309,
1490418075266373571,
1272701134993846609,
1487886239961003761,
1227092707976818801,
1738125852682000419,
1172642826535195925,
1394431112579122549,
1229204246952624309,
1173199729845858352,
1192900576942526755,
1175450988259057717,
1237089945506051447,
1281300001247965288,
1257911673923112981,
1158858889246167071,
1216261762723463284,
1174607242722021461,
1778648111847380697,
1230188391869321442,
1713358901104306115,
1184861704228000166,
1649747586024482531,
1170515825324650592,
1228642261974311101,
1267061879806788441,
1200211571490760061,
1230329667841901358,
1199088240965621487,
1181775099314991178,
1237932136515786547,
1181357350484926567,
1201073589294540538,
1265811323687252246,
1694775781916629019,
1221733961771610201,
1214904516852848567,
1222004716543545563,
1735323360063661803,
1266216776593674643,
1167560767880407059,
1572040384506634240,
1394528398643884071,
1172370172095635637,
1263272273156010070,
1569227349336340116,
1169260042277691720,
1570363144915452173,
1161365754782588942,
1260728625934661237,
1194375088292892817,
1490982316091720793,
1164001352641818919,
1259037664293316047]

def segment1_4 : List Nat := [
1394453081051386247,
1568666798290194613,
1153768494019892056,
1158834156151521655,
1158858867532582912,
1216261762723463284,
1216617245959786581,
1176015803049931489,
1211486786275758142,
1570363138707658189,
1191841332567126155,
1227240316114396326,
1170672501698293783,
1394709496521373127,
1257352302600126649,
1167591875940094812,
1290844247644557581,
1153012160127090740,
1569845388570760027,
1396965054166183936,
1162221806858274089,
1200549874426680159,
1395271483029577780,
1153023155208937737,
1172389870896714589,
1547327275361755136,
1164001352642670717,
1569845412279748047,
1160049034549538982,
1527003557527958831,
1157156479901413395,
1570914754662215851,
1160623240688881692,
1568379535056201003,
1159126325245128733,
1523342714400216355,
1343761543838400543,
1152934507151016005,
1322091547243860646,
1206179923716388133,
1397241809311236238,
1153037250117566653,
1519984872813515430,
1167591880855425323,
1173866591264330120,
1237932102945607975,
1176062171197887769,
1626668245363826688,
1397523262274429256,
1152940004759232594,
1548483732934304613,
1523370408252170240,
1193184329342125357,
1228698128011998491,
1398086234207809942,
1153017458958594317,
1395649507346593051,
1545587710561219959,
1169625357034713271,
1545950525890643230,
1521653726837870662,
1153022956599890084,
1396498723480843551,
1571002029792691657,
1156964478225281063,
1198892154489025827,
1522779627029946390,
1153011961567782340,
1397051638041163043,
1525966305843320105,
1153575392528986978,
1203677572685837608,
1523433214953295889,
69240304936]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 12 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_138079.Certificate

namespace PEqualNP.Outside.L_meta_138079.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138079.Certificate
def row (j : Fin 9) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[144,129,35,7,40,22,72,12,67] : Array Nat).getD j.val 0).testBit v.val)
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
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 2 then (rankedBare C 0 false 0) else (rankedBare C 0 false 1)) else (if n < 4 then (rankedBare C 0 false 2) else (if n < 5 then (rankedBare C 0 false 3) else (rankedBare C 0 false 4)))) else (if n < 9 then (if n < 7 then (rankedBare C 0 false 5) else (rankedBare C 0 false 6)) else (if n < 10 then (rankedBare C 0 true 0) else (if n < 11 then (rankedBare C 0 true 1) else (rankedBare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 14 then (rankedBare C 0 true 4) else (rankedBare C 0 true 5)) else (if n < 16 then (rankedBare C 0 true 6) else (rankedBare C 1 false 0))) else (if n < 21 then (if n < 19 then (rankedBare C 1 false 1) else (if n < 20 then (rankedBare C 1 false 2) else (rankedBare C 1 false 3))) else (if n < 22 then (rankedBare C 1 false 4) else (if n < 23 then (rankedBare C 1 false 5) else (rankedBare C 1 false 6))))))
noncomputable def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 26 then (rankedBare C 1 true 0) else (rankedBare C 1 true 1)) else (if n < 28 then (rankedBare C 1 true 2) else (rankedBare C 1 true 4))) else (if n < 33 then (if n < 31 then (rankedBare C 1 true 5) else (rankedBare C 1 true 6)) else (if n < 34 then (rankedBare C 2 false 0) else (if n < 35 then (rankedBare C 2 false 1) else (rankedBare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (rankedBare C 2 false 3) else (if n < 38 then (rankedBare C 2 false 4) else (rankedBare C 2 false 5))) else (if n < 40 then (rankedBare C 2 false 6) else (rankedBare C 2 true 0))) else (if n < 45 then (if n < 43 then (rankedBare C 2 true 1) else (rankedBare C 2 true 2)) else (if n < 46 then (rankedBare C 2 true 4) else (if n < 47 then (rankedBare C 2 true 5) else (rankedBare C 2 true 6))))))
noncomputable def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 50 then (rankedBare C 3 false 0) else (rankedBare C 3 false 1)) else (if n < 52 then (rankedBare C 3 false 2) else (if n < 53 then (rankedBare C 3 false 3) else (rankedBare C 3 false 4)))) else (if n < 57 then (if n < 55 then (rankedBare C 3 false 5) else (rankedBare C 3 false 6)) else (if n < 58 then (rankedBare C 3 true 0) else (if n < 59 then (rankedBare C 3 true 1) else (rankedBare C 3 true 2))))) else (if n < 66 then (if n < 63 then (rankedBare C 3 true 5) else (if n < 64 then (rankedBare C 3 true 6) else (rankedSelect C (row 0) 0 false))) else (if n < 69 then (if n < 67 then (rankedSelect C (row 0) 0 true) else (if n < 68 then (rankedSelect C (row 0) 1 false) else (rankedSelect C (row 0) 1 true))) else (if n < 70 then (rankedSelect C (row 0) 2 false) else (if n < 71 then (rankedSelect C (row 0) 2 true) else (rankedSelect C (row 0) 3 false))))))
noncomputable def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (rankedSelect C (row 0) 3 true) else (if n < 74 then (rankedSelect C (row 1) 0 false) else (rankedSelect C (row 1) 0 true))) else (if n < 76 then (rankedSelect C (row 1) 1 false) else (if n < 77 then (rankedSelect C (row 1) 1 true) else (rankedSelect C (row 1) 2 false)))) else (if n < 81 then (if n < 79 then (rankedSelect C (row 1) 2 true) else (if n < 80 then (rankedSelect C (row 1) 3 false) else (rankedSelect C (row 1) 3 true))) else (if n < 82 then (rankedSelect C (row 2) 0 false) else (if n < 83 then (rankedSelect C (row 2) 0 true) else (rankedSelect C (row 2) 1 false))))) else (if n < 90 then (if n < 87 then (if n < 85 then (rankedSelect C (row 2) 1 true) else (if n < 86 then (rankedSelect C (row 2) 2 false) else (rankedSelect C (row 2) 2 true))) else (if n < 88 then (rankedSelect C (row 2) 3 false) else (if n < 89 then (rankedSelect C (row 2) 3 true) else (rankedSelect C (row 3) 0 false)))) else (if n < 93 then (if n < 91 then (rankedSelect C (row 3) 0 true) else (if n < 92 then (rankedSelect C (row 3) 1 false) else (rankedSelect C (row 3) 1 true))) else (if n < 94 then (rankedSelect C (row 3) 2 false) else (if n < 95 then (rankedSelect C (row 3) 2 true) else (rankedSelect C (row 3) 3 false))))))
noncomputable def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (rankedSelect C (row 3) 3 true) else (if n < 98 then (rankedSelect C (row 4) 0 false) else (rankedSelect C (row 4) 0 true))) else (if n < 100 then (rankedSelect C (row 4) 1 false) else (if n < 101 then (rankedSelect C (row 4) 1 true) else (rankedSelect C (row 4) 2 false)))) else (if n < 105 then (if n < 103 then (rankedSelect C (row 4) 2 true) else (if n < 104 then (rankedSelect C (row 4) 3 false) else (rankedSelect C (row 4) 3 true))) else (if n < 106 then (rankedSelect C (row 5) 0 false) else (if n < 107 then (rankedSelect C (row 5) 0 true) else (rankedSelect C (row 5) 1 false))))) else (if n < 114 then (if n < 111 then (if n < 109 then (rankedSelect C (row 5) 1 true) else (if n < 110 then (rankedSelect C (row 5) 2 false) else (rankedSelect C (row 5) 2 true))) else (if n < 112 then (rankedSelect C (row 5) 3 false) else (if n < 113 then (rankedSelect C (row 5) 3 true) else (rankedSelect C (row 6) 0 false)))) else (if n < 117 then (if n < 115 then (rankedSelect C (row 6) 0 true) else (if n < 116 then (rankedSelect C (row 6) 1 false) else (rankedSelect C (row 6) 1 true))) else (if n < 118 then (rankedSelect C (row 6) 2 false) else (if n < 119 then (rankedSelect C (row 6) 2 true) else (rankedSelect C (row 6) 3 false))))))
noncomputable def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then (rankedSelect C (row 6) 3 true) else (if n < 122 then (rankedSelect C (row 7) 0 false) else (rankedSelect C (row 7) 0 true))) else (if n < 124 then (rankedSelect C (row 7) 1 false) else (rankedSelect C (row 7) 2 false))) else (if n < 129 then (if n < 127 then (rankedSelect C (row 7) 2 true) else (if n < 128 then (rankedSelect C (row 7) 3 false) else (rankedSelect C (row 7) 3 true))) else (if n < 130 then (rankedSelect C (row 8) 0 false) else (if n < 131 then (rankedSelect C (row 8) 0 true) else (rankedSelect C (row 8) 1 false))))) else (if n < 138 then (if n < 135 then (if n < 133 then (rankedSelect C (row 8) 1 true) else (if n < 134 then (rankedSelect C (row 8) 2 false) else (rankedSelect C (row 8) 2 true))) else (if n < 136 then (rankedSelect C (row 8) 3 false) else (if n < 137 then (rankedSelect C (row 8) 3 true) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 0))))) else (if n < 141 then (if n < 139 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 0)) else (if n < 140 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 0)))) else (if n < 142 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 0)) else (if n < 143 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 0)) else (if n < 146 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 1)))) else (if n < 148 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 1)) else (if n < 149 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 1))))) else (if n < 153 then (if n < 151 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 1)) else (if n < 152 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 1)))) else (if n < 154 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 2)) else (if n < 155 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 2)) else (if n < 158 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 2)))) else (if n < 160 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 2)) else (if n < 161 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 3))))) else (if n < 165 then (if n < 163 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 3)) else (if n < 164 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 3)) else ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 3)))) else (if n < 166 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 3)) else (if n < 167 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 3)) else ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 3)))))))
noncomputable def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 3)) else (if n < 170 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 5)))) else (if n < 172 then ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 5)) else (if n < 173 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 5))))) else (if n < 177 then (if n < 175 then ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 5)) else (if n < 176 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 5)))) else (if n < 178 then ((rankedSelect C (row 0) 0 false) && (rankedBare C 0 false 6)) else (if n < 179 then ((rankedSelect C (row 0) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 0) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((rankedSelect C (row 0) 1 true) && (rankedBare C 1 true 6)) else (if n < 182 then ((rankedSelect C (row 0) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 0) 2 true) && (rankedBare C 2 true 6)))) else (if n < 184 then ((rankedSelect C (row 0) 3 false) && (rankedBare C 3 false 6)) else (if n < 185 then ((rankedSelect C (row 0) 3 true) && (rankedBare C 3 true 6)) else ((rankedSelect C (row 1) 0 false) && (rankedBare C 0 false 1))))) else (if n < 189 then (if n < 187 then ((rankedSelect C (row 1) 0 true) && (rankedBare C 0 true 1)) else (if n < 188 then ((rankedSelect C (row 1) 1 false) && (rankedBare C 1 false 1)) else ((rankedSelect C (row 1) 1 true) && (rankedBare C 1 true 1)))) else (if n < 190 then ((rankedSelect C (row 1) 2 false) && (rankedBare C 2 false 1)) else (if n < 191 then ((rankedSelect C (row 1) 2 true) && (rankedBare C 2 true 1)) else ((rankedSelect C (row 1) 3 false) && (rankedBare C 3 false 1)))))))
noncomputable def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  ((rankedSelect C (row 1) 3 true) && (rankedBare C 3 true 1))
noncomputable def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 234 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 2)) else (if n < 237 then (if n < 235 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 2)) else (if n < 236 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 2)))) else (if n < 238 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 2)) else (if n < 239 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 2))))))
noncomputable def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 2)) else (if n < 250 then ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 4)) else (if n < 251 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 4))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 4)) else (if n < 254 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 4)))) else (if n < 256 then ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 4)) else (if n < 257 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 2) 0 false) && (rankedBare C 0 false 6))))) else (if n < 261 then (if n < 259 then ((rankedSelect C (row 2) 0 true) && (rankedBare C 0 true 6)) else (if n < 260 then ((rankedSelect C (row 2) 1 false) && (rankedBare C 1 false 6)) else ((rankedSelect C (row 2) 1 true) && (rankedBare C 1 true 6)))) else (if n < 262 then ((rankedSelect C (row 2) 2 false) && (rankedBare C 2 false 6)) else (if n < 263 then ((rankedSelect C (row 2) 2 true) && (rankedBare C 2 true 6)) else ((rankedSelect C (row 2) 3 false) && (rankedBare C 3 false 6)))))))
noncomputable def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then ((rankedSelect C (row 2) 3 true) && (rankedBare C 3 true 6)) else (if n < 282 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 4)) else (if n < 285 then (if n < 283 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 4)) else (if n < 284 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 4)))) else (if n < 286 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 4)) else (if n < 287 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 4)) else (if n < 290 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 5)))) else (if n < 292 then ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 5)) else (if n < 293 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 5))))) else (if n < 297 then (if n < 295 then ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 5)) else (if n < 296 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 5)))) else (if n < 298 then ((rankedSelect C (row 3) 0 false) && (rankedBare C 0 false 6)) else (if n < 299 then ((rankedSelect C (row 3) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 3) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 303 then (if n < 301 then ((rankedSelect C (row 3) 1 true) && (rankedBare C 1 true 6)) else (if n < 302 then ((rankedSelect C (row 3) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 3) 2 true) && (rankedBare C 2 true 6)))) else (if n < 304 then ((rankedSelect C (row 3) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 3) 3 true) && (rankedBare C 3 true 6)))))
noncomputable def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 314 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 0))) else (if n < 316 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 0)) else (if n < 317 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 0))))) else (if n < 321 then (if n < 319 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 0)) else (if n < 320 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 0)))) else (if n < 322 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 1)) else (if n < 323 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 1)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 1)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 1)) else (if n < 326 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 1)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 1)))) else (if n < 328 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 1)) else (if n < 329 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 1)) else ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 2))))) else (if n < 333 then (if n < 331 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 2)) else (if n < 332 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 2)))) else (if n < 334 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 2)) else (if n < 335 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 2)) else (if n < 338 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 4)) else ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 4)))) else (if n < 340 then ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 4)) else (if n < 341 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 4)) else ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 4))))) else (if n < 345 then (if n < 343 then ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 4)) else (if n < 344 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 4)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 4)))) else (if n < 346 then ((rankedSelect C (row 4) 0 false) && (rankedBare C 0 false 6)) else (if n < 347 then ((rankedSelect C (row 4) 0 true) && (rankedBare C 0 true 6)) else ((rankedSelect C (row 4) 1 false) && (rankedBare C 1 false 6)))))) else (if n < 351 then (if n < 349 then ((rankedSelect C (row 4) 1 true) && (rankedBare C 1 true 6)) else (if n < 350 then ((rankedSelect C (row 4) 2 false) && (rankedBare C 2 false 6)) else ((rankedSelect C (row 4) 2 true) && (rankedBare C 2 true 6)))) else (if n < 352 then ((rankedSelect C (row 4) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 4) 3 true) && (rankedBare C 3 true 6)))))
noncomputable def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 362 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 0)) else ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 0))) else (if n < 364 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 0)) else (if n < 365 then ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 0)) else ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 0))))) else (if n < 367 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 0)) else (if n < 368 then ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 0)) else ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 0))))) else (if n < 378 then ((rankedSelect C (row 5) 0 false) && (rankedBare C 0 false 5)) else (if n < 381 then (if n < 379 then ((rankedSelect C (row 5) 0 true) && (rankedBare C 0 true 5)) else (if n < 380 then ((rankedSelect C (row 5) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 5) 1 true) && (rankedBare C 1 true 5)))) else (if n < 382 then ((rankedSelect C (row 5) 2 false) && (rankedBare C 2 false 5)) else (if n < 383 then ((rankedSelect C (row 5) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 5) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then ((rankedSelect C (row 5) 3 true) && (rankedBare C 3 true 5)) else (if n < 402 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 0)) else (if n < 405 then (if n < 403 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 0)) else (if n < 404 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 0)))) else (if n < 406 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 0)) else (if n < 407 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 0)) else (if n < 410 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 1)))) else (if n < 412 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 1)) else (if n < 413 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 1))))) else (if n < 417 then (if n < 415 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 1)) else (if n < 416 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 1)))) else (if n < 418 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 2)) else (if n < 419 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 2)) else ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 2)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 2)) else (if n < 422 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 2)) else ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 2)))) else (if n < 424 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 2)) else (if n < 425 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 2)) else ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 4))))) else (if n < 429 then (if n < 427 then ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 4)) else (if n < 428 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 4)) else ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 4)))) else (if n < 430 then ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 4)) else (if n < 431 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 4)) else ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 4)))))))
noncomputable def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 4)) else (if n < 434 then ((rankedSelect C (row 6) 0 false) && (rankedBare C 0 false 5)) else ((rankedSelect C (row 6) 0 true) && (rankedBare C 0 true 5)))) else (if n < 436 then ((rankedSelect C (row 6) 1 false) && (rankedBare C 1 false 5)) else (if n < 437 then ((rankedSelect C (row 6) 1 true) && (rankedBare C 1 true 5)) else ((rankedSelect C (row 6) 2 false) && (rankedBare C 2 false 5))))) else (if n < 439 then ((rankedSelect C (row 6) 2 true) && (rankedBare C 2 true 5)) else (if n < 440 then ((rankedSelect C (row 6) 3 false) && (rankedBare C 3 false 5)) else ((rankedSelect C (row 6) 3 true) && (rankedBare C 3 true 5))))) else (if n < 450 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 0)) else (if n < 453 then (if n < 451 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 0)) else (if n < 452 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 0)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 0)))) else (if n < 454 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 0)) else (if n < 455 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 0)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 0)))))))
noncomputable def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 0)) else (if n < 458 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 1)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 1)))) else (if n < 460 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 1)) else (if n < 461 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 1)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 1))))) else (if n < 463 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 1)) else (if n < 464 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 1)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 1))))) else (if n < 474 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 5)) else (if n < 477 then (if n < 475 then ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 5)) else (if n < 476 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 5)))) else (if n < 478 then ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 5)) else (if n < 479 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 5)) else (if n < 482 then ((rankedSelect C (row 7) 0 false) && (rankedBare C 0 false 6)) else ((rankedSelect C (row 7) 0 true) && (rankedBare C 0 true 6)))) else (if n < 484 then ((rankedSelect C (row 7) 1 false) && (rankedBare C 1 false 6)) else (if n < 485 then ((rankedSelect C (row 7) 1 true) && (rankedBare C 1 true 6)) else ((rankedSelect C (row 7) 2 false) && (rankedBare C 2 false 6))))) else (if n < 487 then ((rankedSelect C (row 7) 2 true) && (rankedBare C 2 true 6)) else (if n < 488 then ((rankedSelect C (row 7) 3 false) && (rankedBare C 3 false 6)) else ((rankedSelect C (row 7) 3 true) && (rankedBare C 3 true 6))))) else (if n < 498 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 2)) else (if n < 501 then (if n < 499 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 2)) else (if n < 500 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 2)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 2)))) else (if n < 502 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 2)) else (if n < 503 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 2)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 2)))))))
noncomputable def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 2)) else (if n < 514 then ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 4)) else (if n < 515 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 4)) else ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 4))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 4)) else (if n < 518 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 4)) else ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 4)))) else (if n < 520 then ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 4)) else (if n < 521 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 4)) else ((rankedSelect C (row 8) 0 false) && (rankedBare C 0 false 5))))) else (if n < 525 then (if n < 523 then ((rankedSelect C (row 8) 0 true) && (rankedBare C 0 true 5)) else (if n < 524 then ((rankedSelect C (row 8) 1 false) && (rankedBare C 1 false 5)) else ((rankedSelect C (row 8) 1 true) && (rankedBare C 1 true 5)))) else (if n < 526 then ((rankedSelect C (row 8) 2 false) && (rankedBare C 2 false 5)) else (if n < 527 then ((rankedSelect C (row 8) 2 true) && (rankedBare C 2 true 5)) else ((rankedSelect C (row 8) 3 false) && (rankedBare C 3 false 5)))))))
noncomputable def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then ((rankedSelect C (row 8) 3 true) && (rankedBare C 3 true 5)) else (if n < 538 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 1) 0 true)) else (if n < 539 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 1) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 1) 1 true))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 1) 1 false)) else (if n < 542 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 1) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 1) 2 false)))) else (if n < 544 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 1) 3 true)) else (if n < 545 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 1) 3 false)) else ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 2) 0 true))))) else (if n < 549 then (if n < 547 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 2) 0 false)) else (if n < 548 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 2) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 2) 1 false)))) else (if n < 550 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 2) 2 true)) else (if n < 551 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 2) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 2) 3 true)))))))
noncomputable def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 2) 3 false)) else (if n < 554 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 3) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 3) 0 false)))) else (if n < 556 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 3) 1 true)) else (if n < 557 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 3) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 3) 2 true))))) else (if n < 561 then (if n < 559 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 3) 2 false)) else (if n < 560 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 3) 3 false)))) else (if n < 562 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 563 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 567 then (if n < 565 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 566 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 568 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 4) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 4) 3 false)))))
noncomputable def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 578 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 6) 0 true)) else ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 6) 0 false))) else (if n < 580 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 6) 1 true)) else (if n < 581 then ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 6) 1 false)) else ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 6) 2 true))))) else (if n < 583 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 6) 2 false)) else (if n < 584 then ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 6) 3 true)) else ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 6) 3 false))))) else (if n < 594 then ((rankedSelect C (row 0) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 597 then (if n < 595 then ((rankedSelect C (row 0) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 596 then ((rankedSelect C (row 0) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 0) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 598 then ((rankedSelect C (row 0) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 599 then ((rankedSelect C (row 0) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 0) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 612 then (if n < 606 then (if n < 603 then (if n < 601 then ((rankedSelect C (row 0) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 602 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 2) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 2) 0 false)))) else (if n < 604 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 2) 1 true)) else (if n < 605 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 2) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 2) 2 true))))) else (if n < 609 then (if n < 607 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 2) 2 false)) else (if n < 608 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 2) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 2) 3 false)))) else (if n < 610 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 3) 0 true)) else (if n < 611 then ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 3) 0 false)) else ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 3) 1 true)))))) else (if n < 615 then (if n < 613 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 3) 1 false)) else (if n < 614 then ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 3) 2 true)) else ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 3) 2 false)))) else (if n < 616 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 3) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 3) 3 false)))))
noncomputable def part26 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part27 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 660 then (if n < 654 then (if n < 651 then (if n < 650 then ((rankedSelect C (row 1) 0 false) && (rankedSelect C (row 8) 0 true)) else ((rankedSelect C (row 1) 0 true) && (rankedSelect C (row 8) 0 false))) else (if n < 652 then ((rankedSelect C (row 1) 1 false) && (rankedSelect C (row 8) 1 true)) else (if n < 653 then ((rankedSelect C (row 1) 1 true) && (rankedSelect C (row 8) 1 false)) else ((rankedSelect C (row 1) 2 false) && (rankedSelect C (row 8) 2 true))))) else (if n < 657 then (if n < 655 then ((rankedSelect C (row 1) 2 true) && (rankedSelect C (row 8) 2 false)) else (if n < 656 then ((rankedSelect C (row 1) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 1) 3 true) && (rankedSelect C (row 8) 3 false)))) else (if n < 658 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 3) 0 true)) else (if n < 659 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 3) 0 false)) else ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 3) 1 true)))))) else (if n < 666 then (if n < 663 then (if n < 661 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 3) 1 false)) else (if n < 662 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 3) 2 true)) else ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 3) 2 false)))) else (if n < 664 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 3) 3 true)) else (if n < 665 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 3) 3 false)) else ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 4) 0 true))))) else (if n < 669 then (if n < 667 then ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 4) 0 false)) else (if n < 668 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 4) 1 true)) else ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 4) 1 false)))) else (if n < 670 then ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 4) 2 true)) else (if n < 671 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 4) 2 false)) else ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 4) 3 true)))))))
noncomputable def part28 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 678 then (if n < 675 then (if n < 673 then ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 4) 3 false)) else (if n < 674 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 5) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 5) 0 false)))) else (if n < 676 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 5) 1 true)) else (if n < 677 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 5) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 5) 2 true))))) else (if n < 679 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 5) 2 false)) else (if n < 680 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 5) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 5) 3 false)))))
noncomputable def part29 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 708 then (if n < 702 then (if n < 699 then (if n < 698 then ((rankedSelect C (row 2) 0 false) && (rankedSelect C (row 8) 0 true)) else ((rankedSelect C (row 2) 0 true) && (rankedSelect C (row 8) 0 false))) else (if n < 700 then ((rankedSelect C (row 2) 1 false) && (rankedSelect C (row 8) 1 true)) else (if n < 701 then ((rankedSelect C (row 2) 1 true) && (rankedSelect C (row 8) 1 false)) else ((rankedSelect C (row 2) 2 false) && (rankedSelect C (row 8) 2 true))))) else (if n < 705 then (if n < 703 then ((rankedSelect C (row 2) 2 true) && (rankedSelect C (row 8) 2 false)) else (if n < 704 then ((rankedSelect C (row 2) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 2) 3 true) && (rankedSelect C (row 8) 3 false)))) else (if n < 706 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 4) 0 true)) else (if n < 707 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 4) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 4) 1 true)))))) else (if n < 714 then (if n < 711 then (if n < 709 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 4) 1 false)) else (if n < 710 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 4) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 4) 2 false)))) else (if n < 712 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 4) 3 true)) else (if n < 713 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 4) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 5) 0 true))))) else (if n < 717 then (if n < 715 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 5) 0 false)) else (if n < 716 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 5) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 5) 1 false)))) else (if n < 718 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 5) 2 true)) else (if n < 719 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 5) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 5) 3 true)))))))
noncomputable def part30 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 732 then (if n < 726 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 5) 3 false)) else (if n < 730 then ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 731 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 7) 0 false)) else ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 7) 1 true))))) else (if n < 738 then (if n < 735 then (if n < 733 then ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 7) 1 false)) else (if n < 734 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 7) 2 true)) else ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 7) 2 false)))) else (if n < 736 then ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 7) 3 true)) else (if n < 737 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 7) 3 false)) else ((rankedSelect C (row 3) 0 false) && (rankedSelect C (row 8) 0 true))))) else (if n < 741 then (if n < 739 then ((rankedSelect C (row 3) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 740 then ((rankedSelect C (row 3) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 3) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 742 then ((rankedSelect C (row 3) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 743 then ((rankedSelect C (row 3) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 3) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part31 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 756 then ((rankedSelect C (row 3) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 762 then ((rankedSelect C (row 4) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 765 then (if n < 763 then ((rankedSelect C (row 4) 0 true) && (rankedSelect C (row 7) 0 false)) else (if n < 764 then ((rankedSelect C (row 4) 1 false) && (rankedSelect C (row 7) 1 true)) else ((rankedSelect C (row 4) 1 true) && (rankedSelect C (row 7) 1 false)))) else (if n < 766 then ((rankedSelect C (row 4) 2 false) && (rankedSelect C (row 7) 2 true)) else (if n < 767 then ((rankedSelect C (row 4) 2 true) && (rankedSelect C (row 7) 2 false)) else ((rankedSelect C (row 4) 3 false) && (rankedSelect C (row 7) 3 true)))))))
noncomputable def part32 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 780 then ((rankedSelect C (row 4) 3 true) && (rankedSelect C (row 7) 3 false)) else (if n < 786 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 7) 0 true)) else (if n < 789 then (if n < 787 then ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 7) 0 false)) else (if n < 788 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 7) 1 true)) else ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 7) 1 false)))) else (if n < 790 then ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 7) 2 true)) else (if n < 791 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 7) 2 false)) else ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 7) 3 true)))))))
noncomputable def part33 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 804 then (if n < 798 then (if n < 795 then (if n < 793 then ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 7) 3 false)) else (if n < 794 then ((rankedSelect C (row 5) 0 false) && (rankedSelect C (row 8) 0 true)) else ((rankedSelect C (row 5) 0 true) && (rankedSelect C (row 8) 0 false)))) else (if n < 796 then ((rankedSelect C (row 5) 1 false) && (rankedSelect C (row 8) 1 true)) else (if n < 797 then ((rankedSelect C (row 5) 1 true) && (rankedSelect C (row 8) 1 false)) else ((rankedSelect C (row 5) 2 false) && (rankedSelect C (row 8) 2 true))))) else (if n < 799 then ((rankedSelect C (row 5) 2 true) && (rankedSelect C (row 8) 2 false)) else (if n < 800 then ((rankedSelect C (row 5) 3 false) && (rankedSelect C (row 8) 3 true)) else ((rankedSelect C (row 5) 3 true) && (rankedSelect C (row 8) 3 false))))) else (if n < 810 then ((rankedSelect C (row 6) 0 false) && (rankedSelect C (row 8) 0 true)) else (if n < 813 then (if n < 811 then ((rankedSelect C (row 6) 0 true) && (rankedSelect C (row 8) 0 false)) else (if n < 812 then ((rankedSelect C (row 6) 1 false) && (rankedSelect C (row 8) 1 true)) else ((rankedSelect C (row 6) 1 true) && (rankedSelect C (row 8) 1 false)))) else (if n < 814 then ((rankedSelect C (row 6) 2 false) && (rankedSelect C (row 8) 2 true)) else (if n < 815 then ((rankedSelect C (row 6) 2 true) && (rankedSelect C (row 8) 2 false)) else ((rankedSelect C (row 6) 3 false) && (rankedSelect C (row 8) 3 true)))))))
noncomputable def part34 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 828 then (if n < 822 then ((rankedSelect C (row 6) 3 true) && (rankedSelect C (row 8) 3 false)) else (if n < 826 then (lessPrefix C 0 1 1) else (if n < 827 then (lessPrefix C 0 1 2) else (lessPrefix C 0 1 3)))) else (if n < 829 then (lessPrefix C 0 1 4) else (lessPrefix C 0 1 5)))
noncomputable def part35 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 852 then (if n < 843 then (if n < 842 then (lessPrefix C 1 2 1) else (lessPrefix C 1 2 2)) else (lessPrefix C 1 2 3)) else (if n < 858 then (lessPrefix C 2 3 1) else (lessPrefix C 2 3 2)))
noncomputable def part36 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 876 then (if n < 874 then (rankedTap C 0) else (if n < 875 then (rankedTap C 1) else (rankedTap C 2))) else (if n < 882 then (if n < 879 then (rankedTap C 3) else (if n < 880 then (rankedWire C 0 false 2) else (if n < 881 then (rankedWire C 0 true 2) else (rankedWire C 0 false 3)))) else (if n < 885 then (rankedWire C 0 true 3) else (if n < 886 then (rankedWire C 1 false 2) else (if n < 887 then (rankedWire C 1 true 2) else (rankedWire C 1 false 3))))))
noncomputable def part37 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 900 then (if n < 894 then (if n < 891 then (rankedWire C 1 true 3) else (rankedWire C 2 false 3)) else (if n < 897 then (rankedWire C 2 true 3) else (rankedWire C 3 false 2))) else (rankedWire C 3 true 2))
noncomputable def part38 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 924 then (if n < 918 then (if n < 915 then (if n < 914 then ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 2))) else (if n < 916 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 2)) else (if n < 917 then ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 0) 3 false) && (rankedWire C 3 false 2))))) else (if n < 921 then (if n < 919 then ((rankedSelect C (row 0) 3 true) && (rankedWire C 3 true 2)) else (if n < 920 then ((rankedSelect C (row 0) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 0) 0 true) && (rankedWire C 0 true 3)))) else (if n < 922 then ((rankedSelect C (row 0) 1 false) && (rankedWire C 1 false 3)) else (if n < 923 then ((rankedSelect C (row 0) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 0) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 0) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part39 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 948 then (if n < 942 then (if n < 939 then (if n < 938 then ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 2))) else (if n < 940 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 2)) else (if n < 941 then ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 1) 3 false) && (rankedWire C 3 false 2))))) else (if n < 945 then (if n < 943 then ((rankedSelect C (row 1) 3 true) && (rankedWire C 3 true 2)) else (if n < 944 then ((rankedSelect C (row 1) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 1) 0 true) && (rankedWire C 0 true 3)))) else (if n < 946 then ((rankedSelect C (row 1) 1 false) && (rankedWire C 1 false 3)) else (if n < 947 then ((rankedSelect C (row 1) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 1) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 1) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part40 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 972 then (if n < 966 then (if n < 963 then (if n < 962 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 2))) else (if n < 964 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 2)))) else (if n < 969 then (if n < 967 then ((rankedSelect C (row 2) 3 true) && (rankedWire C 3 true 2)) else (if n < 968 then ((rankedSelect C (row 2) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 2) 0 true) && (rankedWire C 0 true 3)))) else (if n < 970 then ((rankedSelect C (row 2) 1 false) && (rankedWire C 1 false 3)) else (if n < 971 then ((rankedSelect C (row 2) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 2) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 2) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part41 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 996 then (if n < 990 then (if n < 987 then (if n < 986 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 2))) else (if n < 988 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 2)) else ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 2)))) else (if n < 993 then (if n < 991 then ((rankedSelect C (row 3) 3 true) && (rankedWire C 3 true 2)) else (if n < 992 then ((rankedSelect C (row 3) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 3) 0 true) && (rankedWire C 0 true 3)))) else (if n < 994 then ((rankedSelect C (row 3) 1 false) && (rankedWire C 1 false 3)) else (if n < 995 then ((rankedSelect C (row 3) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 3) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 3) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part42 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part43 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1044 then (if n < 1038 then (if n < 1035 then (if n < 1034 then ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 true 2))) else (if n < 1036 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 false 2)) else (if n < 1037 then ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 5) 3 false) && (rankedWire C 3 false 2))))) else (if n < 1041 then (if n < 1039 then ((rankedSelect C (row 5) 3 true) && (rankedWire C 3 true 2)) else (if n < 1040 then ((rankedSelect C (row 5) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 5) 0 true) && (rankedWire C 0 true 3)))) else (if n < 1042 then ((rankedSelect C (row 5) 1 false) && (rankedWire C 1 false 3)) else (if n < 1043 then ((rankedSelect C (row 5) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 5) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 5) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part44 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  false
noncomputable def part45 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1092 then (if n < 1086 then (if n < 1083 then (if n < 1082 then ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 2))) else (if n < 1084 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 2)) else (if n < 1085 then ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 7) 3 false) && (rankedWire C 3 false 2))))) else (if n < 1089 then (if n < 1087 then ((rankedSelect C (row 7) 3 true) && (rankedWire C 3 true 2)) else (if n < 1088 then ((rankedSelect C (row 7) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 7) 0 true) && (rankedWire C 0 true 3)))) else (if n < 1090 then ((rankedSelect C (row 7) 1 false) && (rankedWire C 1 false 3)) else (if n < 1091 then ((rankedSelect C (row 7) 1 true) && (rankedWire C 1 true 3)) else ((rankedSelect C (row 7) 2 false) && (rankedWire C 2 false 3)))))) else ((rankedSelect C (row 7) 2 true) && (rankedWire C 2 true 3)))
noncomputable def part46 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 1110 then (if n < 1107 then (if n < 1106 then ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 false 2)) else ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 true 2))) else (if n < 1108 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 false 2)) else (if n < 1109 then ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 true 2)) else ((rankedSelect C (row 8) 3 false) && (rankedWire C 3 false 2))))) else (if n < 1113 then (if n < 1111 then ((rankedSelect C (row 8) 3 true) && (rankedWire C 3 true 2)) else (if n < 1112 then ((rankedSelect C (row 8) 0 false) && (rankedWire C 0 false 3)) else ((rankedSelect C (row 8) 0 true) && (rankedWire C 0 true 3)))) else (if n < 1115 then (if n < 1114 then ((rankedSelect C (row 8) 1 false) && (rankedWire C 1 false 3)) else ((rankedSelect C (row 8) 1 true) && (rankedWire C 1 true 3))) else (if n < 1116 then ((rankedSelect C (row 8) 2 false) && (rankedWire C 2 false 3)) else ((rankedSelect C (row 8) 2 true) && (rankedWire C 2 true 3))))))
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
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (covering C h 0 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 3 (by decide)),
    toClause (away C h 0 0 false 4 (by decide)),
    toClause (away C h 0 1 false 4 (by decide)),
    toClause (away C h 0 2 false 4 (by decide)),
    toClause (away C h 0 3 false 4 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 5 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 0 6 (by decide)),
    toClause (excludeSide C (row 1) 0),
    toClause (excludeSide C (row 1) 1),
    toClause (away C h 1 2 false 0 (by decide)),
    toClause (away C h 1 2 true 0 (by decide)),
    toClause (away C h 1 3 false 0 (by decide)),
    toClause (away C h 1 3 true 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (covering C h 1 1 (by decide)),
    toClause (excludeSide C (row 2) 0),
    toClause (excludeSide C (row 2) 1),
    toClause (excludeSide C (row 2) 2),
    toClause (away C h 2 2 false 0 (by decide)),
    toClause (away C h 2 2 true 0 (by decide)),
    toClause (away C h 2 3 false 0 (by decide)),
    toClause (away C h 2 3 true 0 (by decide))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 0 false 1 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 2 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 2 4 (by decide)),
    toClause (away C h 2 0 false 5 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 2 0 true 5 (by decide)),
    toClause (away C h 2 1 false 5 (by decide)),
    toClause (away C h 2 1 true 5 (by decide)),
    toClause (away C h 2 2 true 5 (by decide)),
    toClause (away C h 2 3 true 5 (by decide)),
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
    toClause (andRight _ _)⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 2 6 (by decide)),
    toClause (excludeSide C (row 3) 0),
    toClause (excludeSide C (row 3) 1),
    toClause (away C h 3 2 false 0 (by decide)),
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
    toClause (away C h 3 0 false 2 (by decide)),
    toClause (away C h 3 0 true 2 (by decide))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 3 1 false 2 (by decide)),
    toClause (away C h 3 1 true 2 (by decide)),
    toClause (away C h 3 2 true 2 (by decide)),
    toClause (away C h 3 3 true 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 3 5 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (covering C h 3 6 (by decide)),
    toClause (excludeSide C (row 4) 0),
    toClause (excludeSide C (row 4) 1),
    toClause (excludeSide C (row 4) 2),
    toClause (excludeSide C (row 4) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 1 (by decide)),
    toClause (andLeft _ _)⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 2 (by decide)),
    toClause (away C h 4 0 false 3 (by decide)),
    toClause (away C h 4 1 false 3 (by decide)),
    toClause (away C h 4 2 false 3 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 4 4 (by decide)),
    toClause (away C h 4 0 false 5 (by decide)),
    toClause (away C h 4 1 false 5 (by decide)),
    toClause (away C h 4 1 true 5 (by decide)),
    toClause (away C h 4 2 false 5 (by decide)),
    toClause (away C h 4 3 false 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 4 6 (by decide)),
    toClause (excludeSide C (row 5) 0),
    toClause (excludeSide C (row 5) 3),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 5 0 (by decide)),
    toClause (away C h 5 1 true 1 (by decide)),
    toClause (away C h 5 2 false 1 (by decide)),
    toClause (away C h 5 2 true 1 (by decide)),
    toClause (away C h 5 3 false 1 (by decide)),
    toClause (away C h 5 3 true 1 (by decide)),
    toClause (away C h 5 0 false 2 (by decide)),
    toClause (away C h 5 1 false 2 (by decide)),
    toClause (away C h 5 1 true 2 (by decide)),
    toClause (away C h 5 2 false 2 (by decide)),
    toClause (away C h 5 2 true 2 (by decide)),
    toClause (away C h 5 3 false 2 (by decide)),
    toClause (away C h 5 0 true 4 (by decide))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 5 1 true 4 (by decide)),
    toClause (away C h 5 2 true 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 5 5 (by decide)),
    toClause (excludeSide C (row 6) 0),
    toClause (excludeSide C (row 6) 1),
    toClause (excludeSide C (row 6) 2),
    toClause (excludeSide C (row 6) 3)⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 6 2 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (away C h 6 0 false 3 (by decide)),
    toClause (away C h 6 1 false 3 (by decide)),
    toClause (away C h 6 3 false 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 4 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 6 5 (by decide)),
    toClause (away C h 6 0 false 6 (by decide)),
    toClause (away C h 6 0 true 6 (by decide)),
    toClause (away C h 6 1 false 6 (by decide)),
    toClause (away C h 6 1 true 6 (by decide)),
    toClause (away C h 6 2 false 6 (by decide)),
    toClause (away C h 6 3 false 6 (by decide)),
    toClause (excludeSide C (row 7) 0),
    toClause (excludeSide C (row 7) 2),
    toClause (excludeSide C (row 7) 3)⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 0 (by decide)),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (covering C h 7 1 (by decide)),
    toClause (away C h 7 0 false 2 (by decide)),
    toClause (away C h 7 1 false 2 (by decide)),
    toClause (away C h 7 2 false 2 (by decide)),
    toClause (away C h 7 3 false 2 (by decide)),
    toClause (away C h 7 0 false 3 (by decide)),
    toClause (away C h 7 2 false 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 7 5 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 7 6 (by decide)),
    toClause (excludeSide C (row 8) 0)⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (excludeSide C (row 8) 1),
    toClause (away C h 8 2 false 0 (by decide)),
    toClause (away C h 8 2 true 0 (by decide)),
    toClause (away C h 8 3 false 0 (by decide)),
    toClause (away C h 8 3 true 0 (by decide)),
    toClause (away C h 8 0 false 1 (by decide)),
    toClause (away C h 8 0 true 1 (by decide)),
    toClause (away C h 8 1 false 1 (by decide)),
    toClause (away C h 8 1 true 1 (by decide)),
    toClause (away C h 8 2 false 1 (by decide)),
    toClause (away C h 8 2 true 1 (by decide)),
    toClause (away C h 8 3 true 1 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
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
    toClause (covering C h 8 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (covering C h 8 4 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (covering C h 8 5 (by decide)),
    toClause (away C h 8 0 false 6 (by decide)),
    toClause (away C h 8 0 true 6 (by decide)),
    toClause (away C h 8 1 false 6 (by decide)),
    toClause (away C h 8 1 true 6 (by decide)),
    toClause (away C h 8 2 true 6 (by decide)),
    toClause (away C h 8 3 true 6 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 1 (by decide))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 2 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 3 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 4 (by decide)),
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
    toClause (separating C h 0 6 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 0 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (separating C h 1 2 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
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
    toClause (separating C h 1 3 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 1 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 3 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 2 4 (by decide)),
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
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 5 (by decide)),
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
    toClause (andRight _ _)⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 2 8 (by decide)),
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
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (separating C h 3 4 (by decide)),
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
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (separating C h 3 5 (by decide))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (separating C h 3 7 (by decide)),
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
    toClause (separating C h 3 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _)⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (separating C h 4 7 (by decide)),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (separating C h 5 7 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (separating C h 5 8 (by decide)),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (separating C h 6 8 (by decide)),
    toClause (forbid3 C h he 0 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 1) true (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 0) true (order C 1) true (order C 2) true (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) false (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) false (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 0 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) false (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 0) true (order C 1) false (order C 2) false (by have eq := mapRemaining (order C) {0,1,2}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (forbid3 C h he 1 (order C 1) true (order C 2) true (order C 3) false (by have eq := mapRemaining (order C) {1,2,3}; simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding] at eq; rw [eq]; decide +kernel)),
    toClause (lexZero0 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 0) 0) (bitPrefix C (order C 1) 0) (digit C (order C 0) 0) (digit C (order C 1) 0) rfl (orderedPrefix C 0 1 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 1) (bitPrefix C (order C 1) 1) (digit C (order C 0) 1) (digit C (order C 1) 1) (orderedPrefix C 0 1 (by decide) 1 (by decide)) (orderedPrefix C 0 1 (by decide) 2 (by decide)))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 2) (bitPrefix C (order C 1) 2) (digit C (order C 0) 2) (digit C (order C 1) 2) (orderedPrefix C 0 1 (by decide) 2 (by decide)) (orderedPrefix C 0 1 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 3) (bitPrefix C (order C 1) 3) (digit C (order C 0) 3) (digit C (order C 1) 3) (orderedPrefix C 0 1 (by decide) 3 (by decide)) (orderedPrefix C 0 1 (by decide) 4 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 0) 4) (bitPrefix C (order C 1) 4) (digit C (order C 0) 4) (digit C (order C 1) 4) (orderedPrefix C 0 1 (by decide) 4 (by decide)) (orderedPrefix C 0 1 (by decide) 5 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 0) 5) (bitPrefix C (order C 1) 5) (digit C (order C 0) 5) (digit C (order C 1) 5) (orderedPrefix C 0 1 (by decide) 5 (by decide)) (orderedPrefix C 0 1 (by decide) 6 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexZero2 (bitPrefix C (order C 1) 0) (bitPrefix C (order C 2) 0) (digit C (order C 1) 0) (digit C (order C 2) 0) rfl (orderedPrefix C 1 2 (by decide) 1 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 1) (bitPrefix C (order C 2) 1) (digit C (order C 1) 1) (digit C (order C 2) 1) (orderedPrefix C 1 2 (by decide) 1 (by decide)) (orderedPrefix C 1 2 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 1) 2) (bitPrefix C (order C 2) 2) (digit C (order C 1) 2) (digit C (order C 2) 2) (orderedPrefix C 1 2 (by decide) 2 (by decide)) (orderedPrefix C 1 2 (by decide) 3 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 1) 3) (bitPrefix C (order C 2) 3) (digit C (order C 1) 3) (digit C (order C 2) 3) (orderedPrefix C 1 2 (by decide) 3 (by decide)) (orderedPrefix C 1 2 (by decide) 4 (by decide))),
    toClause (lexZero0 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide))),
    toClause (lexZero1 (bitPrefix C (order C 2) 0) (bitPrefix C (order C 3) 0) (digit C (order C 2) 0) (digit C (order C 3) 0) rfl (orderedPrefix C 2 3 (by decide) 1 (by decide)))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (lexNext0 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext2 (bitPrefix C (order C 2) 1) (bitPrefix C (order C 3) 1) (digit C (order C 2) 1) (digit C (order C 3) 1) (orderedPrefix C 2 3 (by decide) 1 (by decide)) (orderedPrefix C 2 3 (by decide) 2 (by decide))),
    toClause (lexNext0 (bitPrefix C (order C 2) 2) (bitPrefix C (order C 3) 2) (digit C (order C 2) 2) (digit C (order C 3) 2) (orderedPrefix C 2 3 (by decide) 2 (by decide)) (orderedPrefix C 2 3 (by decide) 3 (by decide))),
    toClause (anyTap C h),
    toClause (tapClause C (row 0) 0),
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
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause3 C (row 0) false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause2 C (row 1) false),
    toClause (sourceClause2 C (row 1) true),
    toClause (tapClause C (row 1) 3),
    toClause (andRight _ _)⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 1 3 false),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 2 3 false),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 1) 2 3 true),
    toClause (sourceClause3 C (row 1) true),
    toClause (tapClause C (row 2) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 2 false)⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 2 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 3 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 1 3 false),
    toClause (andIntro _ _)⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 2) 1 3 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 2) 2 3 true),
    toClause (tapClause C (row 3) 2),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 2 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 2 true),
    toClause (andLeft _ _)⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 3) 3 2 true),
    toClause (tapClause C (row 3) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 1 3 true),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 3) 2 3 true)⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (tapClause C (row 5) 0),
    toClause (tapClause C (row 5) 2),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 3 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause2 C (row 5) false),
    toClause (sourceClause2 C (row 5) true),
    toClause (andRight _ _)⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (followClause C (row 5) 0 3 false),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (followClause C (row 5) 1 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 5) 2 3 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (sourceClause3 C (row 5) false),
    toClause (sourceClause3 C (row 5) true),
    toClause (andRight _ _),
    toClause (andRight _ _)⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause2 C (row 7) true),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andRight _ _),
    toClause (andLeft _ _),
    toClause (sourceClause3 C (row 7) true),
    toClause (tapClause C (row 8) 1),
    toClause (tapClause C (row 8) 2),
    toClause (andLeft _ _),
    toClause (andRight _ _)⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 8) 0 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 0 2 true),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 1 2 false),
    toClause (andLeft _ _),
    toClause (andRight _ _),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 1 2 true),
    toClause (andLeft _ _),
    toClause (andLeft _ _)⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨toClause (andIntro _ _),
    toClause (followClause C (row 8) 3 2 true),
    toClause (sourceClause2 C (row 8) false),
    toClause (sourceClause2 C (row 8) true),
    toClause (tapClause C (row 8) 3),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 0 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 0 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 1 3 false),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 1 3 true),
    toClause (andIntro _ _),
    toClause (followClause C (row 8) 2 3 false),
    toClause (andIntro _ _)⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact toClause (followClause C (row 8) 2 3 true)
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F,List.forall_mem_append,and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc⟩
end PEqualNP.Outside.L_meta_138079.Graph

namespace PEqualNP.Outside.L_meta_138079.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138079.Graph

theorem PEqualNP.Outside.L_meta_138079 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138079.Graph.ruleOut C small sep
