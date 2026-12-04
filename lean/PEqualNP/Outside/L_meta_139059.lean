import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139059.Graph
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

end PEqualNP.Outside.L_meta_139059.Graph
namespace PEqualNP.Outside.L_meta_139059.Graph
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
end PEqualNP.Outside.L_meta_139059.Graph

namespace PEqualNP.Outside.L_meta_139059.Graph.Counting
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


end PEqualNP.Outside.L_meta_139059.Graph.Counting
namespace PEqualNP.Outside.L_meta_139059.Graph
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
end PEqualNP.Outside.L_meta_139059.Graph

namespace PEqualNP.Outside.L_meta_139059.Certificate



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

end PEqualNP.Outside.L_meta_139059.Certificate

namespace PEqualNP.Outside.L_meta_139059.Certificate
def block0 : List (List Nat) := [[163,160], [162,161], [163,164,166], [162,165], [167], [171,164], [171,146], [170,165,147], [173,166], [169,158,170,172], [168,159], [168,171], [169,174,176], [168,175], [177], [181,174]]
def block1 : List (List Nat) := [[181,136], [183,176], [185,164], [185,144], [187,166], [179,156,180,182,184,186], [178,189], [191], [195,188], [195,130], [197,190], [199,174], [199,134], [201,176], [203,142], [205,166]]
def block2 : List (List Nat) := [[193,154,194,196,198,200,202,204], [192,207], [209], [211,164], [211,98], [213,166], [215,174], [215,66], [217,176], [219,188], [219,34], [221,190], [223,206], [223,2], [225,208], [210,212,214,216,218,220,222,224]]
def block3 : List (List Nat) := [[227,164], [227,100], [229,166], [231,174], [231,68], [233,176], [235,188], [235,36], [237,190], [239,4], [241,208], [226,228,230,232,234,236,238,240], [243,164], [243,102], [245,166], [247,174]]
def block4 : List (List Nat) := [[247,70], [249,176], [251,188], [251,38], [253,190], [255,206], [255,6], [257,208], [242,244,246,248,250,252,254,256], [259,164], [259,104], [261,166], [263,174], [263,72], [262,175,73], [265,176]]
def block5 : List (List Nat) := [[267,188], [267,40], [269,190], [271,206], [271,8], [273,208], [258,260,262,264,266,268,270,272], [275,164], [275,106], [274,165,107], [277,166], [279,174], [279,74], [281,176], [283,188], [283,42]]
def block6 : List (List Nat) := [[285,190], [287,206], [287,10], [289,208], [274,276,278,280,282,284,286,288], [165,109], [175,77], [189,45], [207,13], [165,113], [175,81], [189,49], [207,17], [307,160], [306,161], [307,308,310]]
def block7 : List (List Nat) := [[306,311], [309,311], [315,146], [314,309,147], [317,310], [313,158,314,316], [312,315], [313,318,320], [312,319], [312,321], [319,321], [324,319,137], [326,321,141], [328,309,145], [330,311,151], [322,157]]
def block8 : List (List Nat) := [[322,325], [322,327], [322,329], [322,331], [323,332,334], [333,335], [339,332], [338,333,131], [341,132], [340,335,133], [343,134], [342,319,135], [345,320], [347,142], [349,148], [348,311,149]]
def block9 : List (List Nat) := [[337,154,338,340,342,344,346,348], [336,339], [336,341], [336,343], [336,349], [337,350,352], [336,353], [351,353], [309,99], [319,67], [333,35], [335,51], [351,3], [353,19], [309,101], [311,117]]
def block10 : List (List Nat) := [[319,69], [321,85], [333,37], [335,53], [351,5], [353,21], [355,308], [355,102], [357,310], [357,118], [359,318], [359,70], [361,320], [361,86], [363,332], [363,38]]
def block11 : List (List Nat) := [[365,54], [367,350], [367,6], [369,352], [369,22], [354,356,358,360,362,364,366,368], [371,308], [371,104], [373,120], [375,318], [375,72], [377,320], [377,88], [379,332], [379,40], [381,334]]
def block12 : List (List Nat) := [[381,56], [383,350], [383,8], [385,352], [385,24], [370,372,374,376,378,380,382,384], [309,107], [319,75], [321,91], [333,43], [351,11], [353,27], [387,108], [389,124], [391,76], [393,320]]
def block13 : List (List Nat) := [[395,332], [395,44], [397,334], [399,350], [399,12], [401,352], [386,388,390,392,394,396,398,400], [403,308], [405,126], [407,318], [409,94], [411,46], [413,334], [415,350], [417,352], [402,404,406,408,410,412,414,416]]
def block14 : List (List Nat) := [[419,112], [421,128], [423,80], [425,320], [427,332], [427,48], [429,334], [431,16], [433,352], [433,32], [418,420,422,424,426,428,430,432], [434,161], [435,436,438], [437,439], [442,437,147], [444,439,153]]
def block15 : List (List Nat) := [[440,159], [440,443], [440,445], [441,446,448], [447,449], [453,446], [452,447,137], [455,140], [454,449,141], [457,436], [456,437,145], [459,150], [458,439,151], [451,156,452,454,456,458], [450,157], [450,453]]
def block16 : List (List Nat) := [[450,455], [450,457], [450,459], [451,460,462], [450,463], [461,463], [470,447,135], [474,437,143], [476,439,149], [464,155], [464,471], [464,475], [464,477], [465,478,480], [437,99], [439,115]]
def block17 : List (List Nat) := [[447,67], [449,83], [461,35], [463,51], [479,3], [481,19], [483,436], [483,100], [485,116], [487,446], [487,68], [489,448], [489,84], [491,460], [491,36], [493,462]]
def block18 : List (List Nat) := [[493,52], [495,478], [495,4], [497,480], [497,20], [482,484,486,488,490,492,494,496], [437,103], [447,71], [449,87], [461,39], [463,55], [479,7], [481,23], [499,436], [499,104], [501,120]]
def block19 : List (List Nat) := [[503,446], [503,72], [505,448], [505,88], [507,460], [507,40], [509,462], [509,56], [511,478], [511,8], [513,480], [513,24], [498,500,502,504,506,508,510,512], [437,107], [439,123], [447,75]]
def block20 : List (List Nat) := [[449,91], [461,43], [463,59], [479,11], [481,27], [515,436], [515,108], [517,438], [517,124], [519,76], [521,448], [523,460], [523,44], [525,462], [525,60], [527,478]]
def block21 : List (List Nat) := [[529,480], [514,516,518,520,522,524,526,528], [547,112], [549,438], [551,80], [553,448], [555,460], [557,462], [559,478], [561,32], [546,548,550,552,554,556,558,560], [563,160], [562,161], [563,564,566], [562,565], [562,567]]
def block22 : List (List Nat) := [[565,567], [570,565,147], [568,159], [568,571], [569,574,576], [575,577], [581,574], [580,575,137], [583,140], [582,577,141], [585,144], [587,566], [579,156,580,582,584,586], [578,581], [578,583], [579,588,590]]
def block23 : List (List Nat) := [[578,589], [589,591], [595,588], [597,132], [599,134], [601,576], [603,564], [605,148], [593,154,594,596,598,600,602,604], [592,609], [607,609], [611,564], [611,98], [613,114], [615,574], [615,66]]
def block24 : List (List Nat) := [[617,576], [617,82], [619,588], [619,34], [621,590], [621,50], [623,606], [623,2], [625,608], [625,18], [610,612,614,616,618,620,622,624], [565,101], [567,117], [575,69], [577,85], [589,37]]
def block25 : List (List Nat) := [[591,53], [607,5], [609,21], [627,564], [627,102], [629,118], [631,574], [631,70], [633,86], [635,588], [635,38], [637,54], [639,606], [639,6], [641,22], [626,628,630,632,634,636,638,640]]
def block26 : List (List Nat) := [[565,105], [567,121], [575,73], [577,89], [589,41], [591,57], [607,9], [609,25], [643,564], [643,106], [645,566], [645,122], [647,574], [647,74], [649,576], [649,90]]
def block27 : List (List Nat) := [[651,588], [651,42], [653,590], [653,58], [655,606], [655,10], [657,26], [642,644,646,648,650,652,654,656], [659,564], [659,108], [661,566], [661,124], [663,76], [665,576], [665,92], [667,588]]
def block28 : List (List Nat) := [[667,44], [669,590], [669,60], [671,606], [671,12], [673,608], [673,28], [658,660,662,664,666,668,670,672], [565,111], [567,127], [575,79], [577,95], [589,47], [607,15], [609,31], [675,564]]
def block29 : List (List Nat) := [[675,112], [677,566], [679,80], [681,576], [683,48], [685,590], [687,606], [689,608], [689,32], [674,676,678,680,682,684,686,688], [690,161], [691,692,694], [693,695], [703,705], [709,702], [708,703,137]]
def block30 : List (List Nat) := [[711,140], [713,144], [712,693,145], [715,694], [707,156,708,710,712,714], [706,709], [706,713], [707,716,718], [706,717], [717,719], [735,737], [739,692], [739,98], [741,114], [743,702], [743,66]]
def block31 : List (List Nat) := [[745,704], [745,82], [747,716], [747,34], [749,718], [749,50], [751,734], [751,2], [753,736], [753,18], [738,740,742,744,746,748,750,752], [693,101], [695,117], [703,69], [717,37], [719,53]]
def block32 : List (List Nat) := [[735,5], [737,21], [755,692], [755,102], [757,118], [759,702], [759,70], [761,86], [763,716], [763,38], [765,54], [767,734], [767,6], [769,736], [769,22], [754,756,758,760,762,764,766,768]]
def block33 : List (List Nat) := [[693,105], [695,121], [703,73], [717,41], [719,57], [735,9], [737,25], [771,692], [771,106], [773,122], [775,702], [775,74], [777,704], [777,90], [779,716], [779,42]]
def block34 : List (List Nat) := [[781,718], [781,58], [783,734], [783,10], [785,736], [785,26], [770,772,774,776,778,780,782,784], [695,125], [719,61], [737,29], [787,692], [787,110], [789,694], [789,126], [791,78], [793,704]]
def block35 : List (List Nat) := [[795,716], [795,46], [797,718], [799,734], [799,14], [801,736], [801,30], [786,788,790,792,794,796,798,800], [803,112], [805,694], [805,128], [807,80], [809,704], [811,48], [813,718], [815,734]]
def block36 : List (List Nat) := [[817,736], [802,804,806,808,810,812,814,816], [819,160], [818,161], [819,820,822], [818,821], [818,823], [821,823], [826,821,147], [828,823,153], [824,827], [824,829], [825,830,832], [831,833], [837,136], [836,831,137]]
def block37 : List (List Nat) := [[839,832], [841,144], [840,821,145], [843,822], [835,156,836,838,840,842], [834,157], [834,837], [834,841], [835,844,846], [834,847], [845,847], [854,831,135], [848,855], [849,862,864], [821,99], [831,67]]
def block38 : List (List Nat) := [[833,83], [845,35], [847,51], [863,3], [865,19], [867,820], [867,100], [869,822], [869,116], [871,830], [871,68], [873,832], [873,84], [875,844], [875,36], [877,846]]
def block39 : List (List Nat) := [[877,52], [879,862], [879,4], [881,864], [881,20], [866,868,870,872,874,876,878,880], [883,820], [883,102], [885,822], [885,118], [887,830], [887,70], [889,86], [891,844], [891,38], [893,54]]
def block40 : List (List Nat) := [[895,862], [895,6], [897,864], [897,22], [882,884,886,888,890,892,894,896], [899,820], [899,104], [901,120], [903,830], [903,72], [905,832], [905,88], [907,844], [907,40], [909,846], [909,56]]
def block41 : List (List Nat) := [[911,862], [911,8], [913,24], [898,900,902,904,906,908,910,912], [821,107], [831,75], [833,91], [845,43], [863,11], [865,27], [915,108], [917,124], [919,76], [921,832], [921,92], [923,844]]
def block42 : List (List Nat) := [[923,44], [925,846], [927,862], [927,12], [929,864], [914,916,918,920,922,924,926,928], [823,129], [865,33], [947,160], [946,161], [947,948,950], [946,951], [954,949,147], [952,159], [952,955], [953,958,960]]
def block43 : List (List Nat) := [[959,961], [964,959,137], [968,949,145], [970,951,151], [962,157], [962,965], [962,969], [962,971], [963,972,974], [973,975], [978,973,131], [980,975,133], [976,979], [976,981], [977,990,992], [991,993]]
def block44 : List (List Nat) := [[995,948], [995,98], [997,114], [999,958], [999,66], [1001,960], [1001,82], [1003,972], [1003,34], [1005,50], [1007,990], [1007,2], [1009,18], [994,996,998,1000,1002,1004,1006,1008], [1011,948], [1011,100]]
def block45 : List (List Nat) := [[1013,116], [1015,958], [1015,68], [1017,960], [1017,84], [1019,972], [1019,36], [1021,974], [1021,52], [1023,990], [1023,4], [1025,992], [1025,20], [1010,1012,1014,1016,1018,1020,1022,1024], [949,103], [959,71]]
def block46 : List (List Nat) := [[961,87], [973,39], [975,55], [991,7], [993,23], [949,105], [959,73], [961,89], [973,41], [975,57], [991,9], [993,25], [1027,948], [1027,106], [1029,950], [1029,122]]
def block47 : List (List Nat) := [[1031,958], [1031,74], [1033,960], [1033,90], [1035,972], [1035,42], [1037,974], [1037,58], [1039,990], [1039,10], [1041,992], [1041,26], [1026,1028,1030,1032,1034,1036,1038,1040], [951,125], [961,93], [975,61]]
def block48 : List (List Nat) := [[993,29], [1075,160], [1074,161], [1075,1076,1078], [1074,1077], [1074,1079], [1077,1079], [1083,1076], [1082,1077,147], [1085,1078], [1085,152], [1081,158,1082,1084], [1080,159], [1080,1083], [1081,1086,1088], [1080,1087]]
def block49 : List (List Nat) := [[1080,1089], [1087,1089], [1093,1086], [1093,136], [1092,1087,137], [1095,1088], [1095,140], [1097,1076], [1096,1077,145], [1099,1078], [1099,150], [1091,156,1092,1094,1096,1098], [1090,1093], [1090,1097], [1091,1100,1102], [1090,1101]]
def block50 : List (List Nat) := [[1090,1103], [1101,1103], [1114,1077,143], [1104,1115], [1105,1118,1120], [1119,1121], [1123,1076], [1123,98], [1125,1078], [1125,114], [1127,1086], [1127,66], [1129,1088], [1129,82], [1131,1100], [1131,34]]
def block51 : List (List Nat) := [[1133,1102], [1133,50], [1135,1118], [1135,2], [1137,1120], [1137,18], [1122,1124,1126,1128,1130,1132,1134,1136], [1139,1076], [1139,100], [1141,1078], [1141,116], [1143,1086], [1143,68], [1145,1088], [1145,84], [1147,1100]]
def block52 : List (List Nat) := [[1147,36], [1149,1102], [1149,52], [1151,1118], [1151,4], [1153,20], [1138,1140,1142,1144,1146,1148,1150,1152], [1077,103], [1079,119], [1087,71], [1089,87], [1101,39], [1103,55], [1119,7], [1121,23], [1077,105]]
def block53 : List (List Nat) := [[1079,121], [1087,73], [1089,89], [1101,41], [1103,57], [1119,9], [1121,25], [1077,107], [1079,123], [1087,75], [1089,91], [1101,43], [1103,59], [1119,11], [1121,27], [1155,1076]]
def block54 : List (List Nat) := [[1155,108], [1157,1078], [1157,124], [1159,76], [1161,1088], [1161,92], [1163,1100], [1163,44], [1165,1102], [1167,1118], [1167,12], [1169,1120], [1169,28], [1154,1156,1158,1160,1162,1164,1166,1168], [3,35], [3,51]]
def block55 : List (List Nat) := [[19,35], [3,67], [3,83], [19,67], [3,99], [3,115], [19,99], [35,67], [35,83], [51,67], [35,99], [35,115], [51,99], [67,99], [67,115], [83,99]]
def block56 : List (List Nat) := [[5,37], [5,53], [21,37], [5,69], [5,85], [21,69], [5,101], [5,117], [21,101], [37,69], [37,85], [53,69], [37,101], [37,117], [53,101], [69,101]]
def block57 : List (List Nat) := [[69,117], [85,101], [7,39], [7,55], [23,39], [7,71], [7,87], [23,71], [7,103], [7,119], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119]]
def block58 : List (List Nat) := [[55,103], [71,103], [71,119], [87,103], [9,41], [9,57], [25,41], [9,73], [9,89], [25,73], [9,105], [9,121], [25,105], [41,73], [41,89], [57,73]]
def block59 : List (List Nat) := [[41,105], [41,121], [57,105], [73,105], [73,121], [89,105], [11,43], [11,59], [27,43], [11,75], [11,91], [27,75], [11,107], [11,123], [27,107], [43,75]]
def block60 : List (List Nat) := [[43,91], [59,75], [43,107], [43,123], [59,107], [75,107], [75,123], [91,107]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60
def keys_0 : List Nat := [
37365846959869958,
39062294390882999,
42274112586161298,
37264892314698383,
51848029338209129,
51286723687805570,
44900751479880324,
36953618804470537,
42352079951917932,
36683590672311255,
48034064163056486,
51271283888543821,
36191494025001220,
48614580221688676,
37930320172675075,
51569268828199787,
36176298485260744,
50067458014352250,
50461957515676522,
51738922825998357,
39302223829913634,
55807596133286282,
56692121318772859,
49423001068028667,
55441346506579098,
55511691875118031,
54981183453844429,
48933244877550296,
55335341051233356,
47401255028177628,
42143036781732921,
40006514966301064,
43755092777513160,
36794899265675874,
42485495024013555,
47412728800763966,
36874176480507960,
42397515731087594,
39654041878188157,
50280744207100716,
47595747491847194,
49109251520774880,
49018164551133923,
51992739006135176,
46627113689435018,
48334662528088671,
46731617943872094,
53978415052953762,
44333163510778167,
53679819779068920,
45924327326980501,
38726467673100601,
55351301106709485,
45836967788798510,
40202278330192302,
40271290527099233,
38954031532093558,
37877816591331623,
38211250796270699,
40235486283282602,
39969558672923237,
37841659846195272,
45582935008561304,
44446402847258693,
48382199183292849,
47874845402315508,
49266525032526503,
56234499269532322,
56304947328986238,
45005187158654088,
49195924581857991,
53841195923403702,
54650516921101344,
42511762316035057,
52151240542186404]

def keys_1 : List Nat := [
48718419186217883,
56122254773707123,
44020367266746649,
40482046339895860,
40185055009751318,
40516431458263753,
39917478763597922,
37736039997092057,
46166890980728927,
43796632614390044,
42188630871032076,
50140747114216470,
38070479890059405,
40904516988269377,
42435474800605459,
44952443658771360,
52078551370914068,
54791864332389005,
50355892219636531,
39343150759752498,
53436584126669018,
54668125028807713,
46962592594760668,
45512816246219698,
43035075374573965,
47243457513233088,
41803768140314868,
44001933247154879,
38618603679166807,
43209072169984832,
48946186660852283,
47431319953609260,
44478407874798414,
55966131932650243,
43828752698669445,
49087003941890344,
47680522417177646,
52396473473137574,
55879649005222635,
50162197335706642,
44570777384202865,
53661927467096548,
43353859420015610,
44674784967011260,
44657799902131136,
51887063751842093,
38551181019018116,
41821524176900367,
48311349130294077,
41664311454529822,
39408947434823997,
42380069766875467,
36821486098550876,
36926568140079377,
40680221574084942,
49365379856151632,
39531172322212073,
44864786332805413,
46183931553270875,
46008001313905582,
46747096238275713,
52591824099355647,
42649894776560556,
46569738509193816,
55266441225847791,
49934814742180927,
53626698264889909,
49121320420876803,
43318372058686425,
44215007488010561,
46411404077222661,
44299892140059144,
41572002881362513,
40538162875894348,
42083348018031178]

def keys_2 : List Nat := [
49224922077608957,
40061223651645553,
37965983847692557,
38849537129957664,
45324309681453078,
48244522208295121,
49825263887151878,
49965403368030735,
46942782590354201,
54396792817324577,
55090484926956138,
37354121925493688,
37612706555193458,
53342772543850652,
43296320013892162,
44387818201635853,
39992314660055359,
38405254698293686,
39952999213006950,
42802476493161144,
44230048123443569,
39743721167931496,
45886249525860820,
47855583877921527,
45903151862692352,
38334096653709885,
37527483452659803,
44509451353473153,
45498497986099692,
47185671853527818,
51795736296419684,
41977843701854545,
39835110434656925,
39039397995608208,
39935895491115205,
42732958670983355,
43418864750958837,
38827158801805737,
39199017217632394,
38477693557516764,
45479160849107340,
50722561189687731,
46995391117195765,
11226000205]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
40286123222108161,
36030997108084982,
36099165788829699,
38878774107910395,
38844946970575013,
36029674211522560,
36187126727473160,
38984370173915383,
37895931017822383,
36029262406377472,
36275088127928333,
36031107774284049,
40620503605987344,
40640184227762176,
40816192030003464,
36029555051370496,
36398233094215700,
54922993809314075,
54967223478911137,
36030626775696438,
39916893473523737,
36521379171981312,
39865749900533970,
36538971354231004,
41113196483846383,
36591748167825408,
36031176569258265,
40956998271406114,
36031272120279322,
36662115759093795,
40022541078696155,
42576268662669412,
42752277849293174,
44829167992177024,
45005177711739382,
37580147963986432,
36029280190285824,
36785261380323370,
39160584092234085,
36986446065696957,
36029639717646336,
42365060685434927,
36031959650754922,
36890814639220784,
51668679909331223,
51587866018447446,
51763877299078006,
37191728351937408,
36029004792309760,
36996367479203894,
42520794705838343,
38112277303394326,
55847258297585664,
56023266101515368,
37084329192577024,
40041757018161381,
36030859601989862,
37137104899889214,
36030369245429947,
39232121721952321,
51809554836869304,
36918138998095894,
37242658791497728,
39283952732652033,
37481054608556176,
36029417604136960,
37330619109570633,
55820650564239859,
36030231856808050,
37400987681904717,
56031791156437223,
38166720405307410,
36029674681436160,
37541725531809874,
49487566667399543]

def boundaryWords1_1 : List Nat := [
38422889468264502,
36029676896045056,
37629690565056602,
51633856314415123,
36139839493505094,
36029538408525824,
47152472893132895,
36034297254371962,
37735239300933728,
47095123854537345,
43878700571164790,
44442251824202176,
36032750515595264,
37840792682870886,
54976474742079995,
44442114406219883,
36029399820357632,
37928753600637035,
55856126994104579,
54122378006888514,
54298389644329990,
37861571698885648,
36028852312702976,
38034306607630449,
47587851094848615,
47363680056115226,
47539690056991366,
38073657213321872,
44582758986790912,
44758766789284328,
36028970902470656,
38175043877591161,
41413062510733477,
37844546503049377,
36029142206244864,
47447216685807742,
54967636236173402,
36029126637002752,
38386150114748549,
54976741030457365,
53136674531573863,
38201905016472526,
36029699067236352,
38491703505766539,
47517705686960137,
37489249703952442,
36029101211154432,
38597256412149904,
49417713319866751,
49334967099981910,
49510977436631798,
36822069513552640,
36029813806641152,
38702810086758551,
43964187185934845,
41430920985473484,
54976912829296948,
36636647214809193,
36029286683305984,
38825954973337758,
54941771406493705,
37876604294135968,
36030181819092992,
36032561239922851,
36031151843956900,
38949099941329061,
36153376840524265,
42189215345147975,
39019469372475392,
36434886176946623,
38809814834348103,
44140280844476586,
36390545668440103,
56128870780600320,
56304878584321144]

def boundaryWords1_2 : List Nat := [
36029831590545408,
39177798423447730,
36751622835222583,
37876466939068521,
36030206854934528,
39265759432435895,
55153092387160575,
36259274334142539,
36029407135389696,
39353720858054844,
36716524363424371,
36715090644303943,
51341458573492224,
51517466376622952,
36029136107866112,
39459273530308802,
52954163622863883,
37840853137359005,
36029144420986880,
51939885100830919,
36036634857989002,
39564826703952072,
38880466327153714,
38915316541030561,
55389574142099622,
40850113416922190,
36028867345281024,
39687972198619343,
55082929801408879,
46695289049842740,
36029171004512256,
39775932927514836,
44703582985097957,
49053354965336116,
49229364953826022,
36714953310208752,
36029126100305920,
36034761337444570,
39899078372993243,
47201733533344099,
37559653143413324,
36029274092140544,
39987040750647520,
41501908204102781,
54967774090362997,
36029392136642560,
40075000054573285,
54168325105828745,
36750154929274954,
36029281868400640,
40162962073958634,
46392621824582131,
36648484484415525,
36029024724021248,
40250921699965167,
44527893052793319,
41626196986822756,
36028954796597248,
40356475285158133,
43929810266796801,
38598726100451415,
36029667509520384,
40444437008718074,
46814971727821263,
46800455799406706,
46976465091379814,
38076956318630512,
36029675822643200,
40549989006338304,
36435633501312099,
37841540592173159,
36030206787985408,
40637950439821573,
40655545935176627,
51916808760054789]

def boundaryWords1_3 : List Nat := [
37913816326996040,
36029786703286272,
36038147425028363,
40761095510825228,
39883805047059471,
36933275318485180,
36029544373190656,
40849059612457233,
47729962971689591,
47645293142868544,
47821302539797142,
37371499446796960,
36029666972708864,
40954609610602775,
46885589580132983,
36350826259677266,
36034855872026624,
41042570214795548,
51389232157074289,
38122328491556948,
36029874750160896,
41130535529199905,
55206779478554663,
54984997181850697,
37918214490947729,
36029527319195648,
41236086018496807,
49722186798736130,
41253679564092172,
54168900631403327,
46132270750237630,
36029166500012032,
36036067645331757,
41359230050636078,
49137604142056335,
36914841469845586,
36029641932775424,
41482377114024245,
43772030349669119,
38215907343859871,
36032690147411968,
36029975715782970,
41587927840389435,
51495051563000699,
37234885299012446,
36029523376601088,
41675888959121728,
53799670883001333,
53981575601173492,
44528597429388286,
36193441654243764,
36032630173085696,
41799034085603655,
51284048408095423,
52715012636016740,
36035844469577728,
41886995413313868,
51847041311202111,
37805927046316852,
36029389880330240,
41992548578830674,
36030335913949506,
36031667450288468,
49630494590466389,
37829686834757754,
36029711860285440,
42115693433616729,
41889975679245377,
37211314644320291,
36038044105238528,
42203654632257886,
39110453233799819,
36929977127534673,
36029527185104896,
42361984217262437]

def boundaryWords1_4 : List Nat := [
51636167008187127,
36808584213824318,
36033867887108096,
42467537636931949,
42417913059304083,
46430839986192716,
36029566091495424,
42555498319526258,
56210229867778659,
37232549067489316,
36037090341533696,
36029977864315256,
42731420191402361,
46042032233461831,
55717743148794430,
37313242959183881,
36029428644186112,
42836977604759938,
41468115401419087,
37055854180040803,
36029372625072128,
42924934262970759,
55840974349375823,
39011587627094234,
36029768374439936,
42995303071631755,
49103201454086155,
36633349694947394,
36029114935441408,
43083263674481040,
56527155505006911,
44072293206328398,
38583419710253056,
36029454716022784,
56445684825723287,
36038834955510922,
43224001137867160,
46024723515122683,
50651477035010613,
38158080344589121,
38448268346986496,
36029561695967232,
43435107515681188,
37035176576043049,
40780939588010057,
45002317263528040,
36029424122808320,
36032551530119594,
43558254584752555,
44459139216397059,
37774179042328587,
36035105315977216,
43646213876218288,
47485038165678529,
37348444725051980,
39011132350767104,
36029401498757120,
43751771384052150,
46992508495866207,
36033644439914496,
43839727733344699,
48962919234171917,
36404565599322117,
36030206721269760,
44015652387133893,
46922268600799853,
38042872309612578,
36029230731907072,
53629559997665739,
36037459894559722,
44138794863004108,
52780526684765005,
52798127460952233,
51425945539445694,
53489189655674916]

def boundaryWords1_5 : List Nat := [
36029308452380672,
44297125190121941,
51848218132298677,
43931530233380968,
36031667656118272,
44402682141854171,
56211131810957353,
37352052677936204,
36036050594756608,
44490638818294240,
36930138855872961,
55839413007024195,
50440954919998562,
50423371323257652,
37911257453428897,
36030206922668032,
44631380556104168,
36030253258361272,
44666563895890410,
44684153162672968,
47274438739302435,
37777477845647966,
44966503997470720,
44864405863637630,
44754523965591590,
55965013007004741,
44037109228504142,
36029716256233472,
44842482405497332,
51215165722646571,
38087127853957131,
36029040360937472,
44983220445886972,
45937578628942386,
56387345730089524,
46730629311627388,
36029505593153536,
45123960754203140,
52112504649835415,
52291900704338836,
52376396032181150,
37936615087145824,
36029866018099200,
45264695049980428,
51356109371208695,
55196027090633534,
36038070076735488,
45370248250894865,
47187708796465191,
36034950680586240,
45440619557378582,
42208258525674561,
37629782690627595,
36029785143562240,
45528580428872219,
39358367336308921,
38305260808175665,
36032922340358144,
45616542928488992,
55319234892588099,
46378321872684106,
36034005334824960,
45686907339434532,
48224906412978797,
38093055101763689,
36029114868649984,
45827644953328172,
45845238845993425,
48999039907453392,
55179070710743069,
36029428107689984,
46073938691430970,
44636306618647297,
37599460385096128,
36035947708680192]

def boundaryWords1_6 : List Nat := [
46232265105762883,
46129444117129301,
36029426497103872,
46390594697628236,
44688329283154158,
36031435111354862,
46425783125670478,
53749213607090639,
36029410927872000,
46496148130765394,
36030252161570899,
42541118662978132,
36029717976098816,
46566521151191638,
53063187072699330,
43510638638828469,
38002723563503936,
36028943917307904,
46672069643827804,
43581050332400607,
38284215741055310,
43456309056700416,
43632316858061224,
36029084116125696,
46777622780906082,
51497585593746289,
36437551627632644,
36038267947397120,
46865583958735463,
40783987242859597,
39107893869490248,
36038276289875968,
46953545183943276,
37072087526308557,
48385171438698603,
36035105450592256,
47076690032614003,
36122203967936603,
37242840920621125,
36030575942039552,
47305388835879552,
39584120220995777,
36029914529665024,
47410941985708676,
48999804412035441,
38267877870010393,
36031676045090816,
47534086890351245,
39218609100219537,
41661675148935342,
36029726356441088,
47639642821421715,
50003799281541906,
47657235351401244,
49985087089048127,
37407784949514944,
36029451495325696,
47762785389460121,
36966929545916679,
50514221280002149,
36029565555243008,
47885930732731041,
45340861643289103,
45110783079612896,
45286790194545158,
54967913420947984,
36032647496284160,
48061856301959848,
55825916195349219,
53137020460991542,
36038147604588544,
55108021665254070,
36030206486886400,
48290550723574456,
51392771210144737]

def boundaryWords1_7 : List Nat := [
36876892782986048,
36036067783467008,
48378513099426493,
48648433136884193,
48666423412654117,
38513154037516288,
36032741687824384,
36030095941325507,
48519252064946885,
45921713019748915,
37304688760062517,
36030300484223014,
48607210264230601,
49809646265200895,
46131997633937418,
36030567750729728,
48976648314493649,
43089594404823429,
42857884014346592,
43033890332098950,
41908000461422992,
36029882661545984,
49099794154035942,
53820905201164683,
48983529618408372,
36037047690424320,
49275713363143408,
52026605303884751,
41625804022481742,
41573018878607680,
38617503975856128,
36032647429355520,
49662741872493318,
54120230062118955,
54292582856930312,
42406054877409636,
38915731265421676,
36029548375595008,
49856259819684624,
40928276685799698,
42259493249827098,
36031925275611494,
49909031943113492,
53539808183518209,
36812846616544180,
36038147462184960,
49996993327676185,
55369438480456002,
55019994689307702,
38687889967081472,
37912579415797760,
36029762461300736,
50120138243529504,
47523383633675047,
48666973583704654,
36033669883305984,
50250210203996965,
36035809821418282,
50225694245489446,
50091894336764466,
37350954558816990,
36031822292410368,
50348836796054317,
50021585722176173,
46167749348556846,
47962108781496320,
48138116582953640,
36034005402488832,
50454391950748467,
48051312423985435,
36243334083117104,
36035930453821440,
50665499257416509,
47629203039216379,
36403467694113332]

def boundaryWords1_8 : List Nat := [
36029441446123520,
50911786861484877,
50199457497981699,
45991656641527936,
36038259110879232,
54465410410761238,
41684908171702917,
38430727527727195,
36033858916900864,
54570964118541341,
46329288236237513,
38496715426234512,
36030002594121728,
46272432114375714,
48475569294299720,
48595736867512476,
36033730080481280,
54711701543988261,
50129269142258353,
36579390519246878,
36029761924976640,
54817252181126187,
46364592868539061,
37970702250279478,
36034761434691584,
54957992115219504,
42001799448299871,
44125699656646988,
36029726894176256,
55045950231743544,
53225657094310224,
55477465499239390,
44200882834965598,
44424260042621399,
36037227840663552,
55169099543512127,
44306478900894800,
55635855301425599,
42072288451132469,
53154399576391814,
53189601132544131,
38353899333091461,
36032561581012992,
55327425705991240,
42048246641906001,
55345018756059480,
55362610107627996,
42107550132642141,
41872800427802944,
38512053989832704,
36035947642650624,
55485755167476817,
41702989983842801,
53189541070111047,
36037167899914240,
55644084950383704,
46716840314985313,
41485446005391365,
36031469774379008,
55855191362739300,
50200196230990433,
36103422524523190,
36034967870072832,
56031112833137775,
50428980549190451,
50479013105238839,
36033644575563776,
56119073617316981,
43726434976531049,
43738895195570615,
36029761388275712,
56294995678805118,
52346657677701679,
44125974853320716,
36036050797467648]

def boundaryWords1_9 : List Nat := [
56400550338579589,
45644086334353965,
45814813599805988,
45907977715155502,
39091689121382432,
36030292378812416,
56611655421312145,
38994343088158888,
38932972925092011,
38599966934958227,
36031469787068416,
56734801294126232,
36031512755630393,
56769985703953562,
42389712304474424,
55002498628321600,
36029716324757504,
17595727895722]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5 ++ boundaryWords1_6 ++ boundaryWords1_7 ++ boundaryWords1_8 ++ boundaryWords1_9

noncomputable def boundary1 := decodeF (unpack 11 boundaryWords1)
def boundaryWords2_0 : List Nat := [
40286123222108161,
36030997108084982,
36099165788829699,
38878774107910395,
38844946970575013,
36029674211522560,
36222311099561992,
42450048004608275,
38144162956050486,
36292680954703872,
36031073418739981,
40567735637780497,
40745788909302020,
44913014180708622,
36734778057162840,
36030184503160832,
36038061483726871,
39846516139403288,
36503786969157632,
39760144464085217,
39936153021235414,
36031279635890400,
40972476175935519,
36626932506363904,
40992199831757074,
36644524739064092,
39881795000357151,
44829167992176674,
45005177711739382,
37018331886125568,
36029537267568640,
36802853700577323,
51739005704071346,
37754643920453686,
42329859124459520,
42505866926838120,
36029539482177536,
51658272618025011,
36036497351893882,
37013959665248310,
51598371294589297,
55812052282769526,
55988064541164646,
36030403600974960,
39178356667037760,
39302524934922396,
36028989759950848,
37225065882019907,
36455416409882847,
36030034745634816,
37295434760407111,
44807933510435319,
38043970219016296,
36028956406872064,
37471356784326736,
51563461800612485,
55389917261332582,
36029097746552832,
37664870616512604,
44948902926889599,
38131536125493708,
36029720659443712,
37928753406097514,
55856126994104579,
54122378006888514,
54298389644329990,
36142038596453392,
36029574446024704,
38069490710513779,
47469286936289922,
38210230841275020,
55997010511346101,
36029572835440640,
38368562278242432,
54976741030050893]

def boundaryWords2_1 : List Nat := [
53136674531573863,
37876191880807374,
36029699335673856,
38509295691647116,
36645743301350029,
36651782625034323,
36029269495021568,
38702810086758551,
43964187185934845,
54976912829608396,
37031629591412841,
36029836439123968,
38878731598710945,
43682798107953586,
44140280845021620,
38147599617753127,
36029007007158272,
39195390939084979,
37033106401871913,
38916141086670953,
36029168320100352,
39371312402004152,
36435057975638055,
36723251090554919,
36029273555210240,
39476869562652867,
36153634538712002,
51869479054868583,
52045489781883782,
55389574142100368,
38052199930004558,
36028850098307072,
39758340642990291,
36153797747284003,
41450240670171175,
36033850564339712,
39951854871853278,
51951701074230351,
37339475977699416,
36029281868400640,
40215739127273707,
44176135231165457,
37828586954031159,
36029681879224320,
40602765822703875,
54133415611801843,
37303192232394874,
36029786703286272,
40796279882914060,
36717288866552655,
36755137309442167,
36029681946398720,
41165719947317539,
41306453442669640,
50720857936451611,
50703274341987148,
36177361208606877,
41587928912723968,
54309887229453179,
52715012636016650,
36035844469577728,
42080512459413838,
47554642405708803,
54966829709262858,
36029435388555264,
42417913059588450,
37841403664925004,
36029648719323136,
43136040361286028,
44054312779663810,
55155214101285301,
46378596280827975,
36037167965659136,
40940865216494015,
36029836573990912]

def boundaryWords2_2 : List Nat := [
55917609878985187,
36029716189097984,
44666563895890410,
44719337534761800,
36508072419728181,
36776561512284267,
36029578884392960,
47222807318313491,
38915506933072506,
36029169931460608,
36029159323159081,
46425779152251459,
37212575905208783,
53083891325468771,
38587819904647168,
36029716524933120,
44971838052608632,
37860738702746106,
38193008520200234,
36030206654826496,
50718273155160884,
44972877434476587,
44790583939641850,
37355469468328194,
36988107291099243,
36979106465710122,
37911535284125738,
36036050730438656]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1 ++ boundaryWords2_2

noncomputable def boundary2 := decodeF (unpack 11 boundaryWords2)
def segment0_0 : List Nat := [
39392752844663662,
43910097362682713,
36031245277909183,
40135193084164544,
51587677569093632,
51177311759761605,
42256431608843407,
40041757015732401,
36030859601989862,
51248077386238815,
39145654786083701,
42256431924865890,
36030905228925105,
40057918070274123,
51622939208079360,
51335433711255757,
38967336333912087,
37348211756757863,
36031176566849703,
40620498677479499,
36458517787465728,
51423481711034585,
40499360790188033,
51459252388102400,
36581706401804537,
51511442641256729,
39392752844695566,
42256431990209393,
36030369243041969,
39429590187608418,
36030533016621210,
51617204143532916,
36030283784108237,
40831579203123275,
37056781139032064,
51687640004559089,
39709884639807514,
44877667811519355,
36031004633981137,
39916888629086711,
39079925408202752,
38052997925705733,
41395127269664980,
49207973100393193,
38075874582599762,
36645238571483615,
41430448891976077,
48962910999485155,
44896129028074105,
36684458359464053,
40239783188842661,
44562014299193831,
39797743988730069,
48982111226671856,
36399377274675319,
37068806413091054,
36683127122032869,
37367753224628861,
45775384452688107,
51763791374581767,
36716739408769024,
37630434410084495,
51739000851121015,
37549464761387057,
49545096094785892,
47677953585963772,
39585531890488058,
42510418711319382,
51552701825942176,
42262910315766420,
36433417311916402,
39916885793358037,
40821285747886106,
47270994205823871,
37490795510634578]

def segment0_1 : List Nat := [
37771145910491171,
42328706702022701,
47836581293574350,
38582679666819710,
49417706268866943,
36755514467272753,
51615906530629993,
42347467199721566,
46129060342612670,
51792025108476146,
41679327133802631,
40850768073046101,
39447180252809881,
48819934947709569,
42699336685232461,
40869912512878954,
46411305166502556,
51586594655472344,
42578761417724786,
47607635198317170,
38986491887616003,
51776143611103405,
38304538268211284,
36927118324107347,
43013195875969330,
49103193145250539,
47206201188128896,
36347546876424943,
45782575953414545,
44456451636203527,
48857497297947129,
39605534715204059,
38569419980049283,
41962905705652575,
47394682980440795,
36543766686065009,
36943808156731898,
42415287756761473,
39836363340109827,
40356486576347771,
36187728022696443,
43893956202873000,
40321488695441594,
42450042195845239,
37549396016228405,
47306216133077757,
36774172039555169,
43929802039372133,
41486182752569442,
39020938143221919,
47293517212193015,
42297028412424552,
41977894508163700,
40027997432676506,
36452839236567043,
39987263144249561,
43967727400067108,
38843590415229092,
47468581986865660,
48222313952063615,
42438315065315515,
47060715349588093,
51917591363037402,
47625183405787539,
37490795510634578,
37771145910491171,
42328706702022701,
47836581293574350,
38969707759796862,
42450041156944239,
37685572257703989,
46374893591949946,
42486257628641931,
43302143944581711,
51973065764379265]

def segment0_2 : List Nat := [
38391639748903323,
37298177673884555,
47694788897300557,
52043391190221709,
52643648491786334,
40293684454597342,
36433417311033781,
39916885793358037,
37121720167368730,
37788325628737723,
36100576405465336,
48169012378478754,
41501042148749529,
38163752806249109,
40905036797028364,
49314782763147829,
40412301689989338,
47625183405787507,
36926574379145775,
39881786557372631,
36505598707308628,
36259085440200926,
39759328842119728,
49137595900496613,
40274949000239234,
49103196618523487,
43017284751390836,
42204894371355371,
47223887873145467,
36474159433751264,
47362298708290094,
45054176204196193,
45815835610352269,
42525864517992913,
45835352510466693,
41998829323995291,
47341804068715230,
40514821670654155,
40919754987534428,
37279467659681911,
39380770439215325,
42309570852489239,
37881397973604452,
47165450685006183,
37727639117187113,
39337417534081665,
42398697555847316,
44176126869541531,
38707182210021598,
44000742243865027,
43137391154579859,
39195941038860433,
37296603010527886,
56421621443446861,
36707266116696287,
37577068574249464,
42961443726637424,
40025574664749650,
47554437924782083,
48222312671027593,
36118149535703491,
48239641044048032,
39867238144272748,
41483690236432693,
38162635099842837,
42204892895674477,
40445424096279444,
46885581338446437,
37476692524112002,
36645239075342403,
42538756612512198,
46451250674567779,
40977562474871347,
43089587296542738,
52181828513729157]

def segment0_3 : List Nat := [
42069223309883733,
48907560963175138,
46679990055258247,
52306701177764763,
47715732780417958,
49898314347889430,
36028825550230164,
36470465786980375,
37208178802348253,
36644824526796851,
39741135236800731,
39285122465722395,
38053000740894733,
40955322618292475,
46957436007092841,
42543224930384241,
47872738896704099,
45938936992985340,
36300651522488926,
47611322691910371,
42890492237880093,
47293193737937558,
36697766622654832,
40024440588206880,
36277432730255363,
40620496127031565,
36227783077652566,
47201693783562605,
40902691698464829,
38878766206687797,
44988049389846533,
49915388893614646,
39852229231225080,
47659903989015222,
43987228498827452,
42275905556894451,
38567734107400313,
38052999465351519,
40955322618292475,
46957436007092841,
37494232818260050,
37771147589070883,
38601371247909234,
42379931023502073,
36843449631617171,
46129059805739366,
45798517360947442,
46182134399148105,
47677083561282197,
47729956903260951,
44033585346793489,
48646803520280764,
52429829328431252,
42984087574358683,
52482707817694118,
44196358551345306,
40976326799360252,
36979388881815570,
40569903523627046,
36028823741769970,
36083060340951040,
43893955909464315,
36065004616726698,
49525502498758911,
37740745616754743,
42309571389467253,
36188623468998657,
47694787511468200,
40357217446935191,
43827703564145089,
39038326275373366,
51580351982057642,
38052997925706610,
45071894153472456,
53712869807887337]

def segment0_4 : List Nat := [
37479045408684273,
36645240686559299,
45951640705915545,
51796158695724003,
44093442625600231,
52674947877473264,
40785287676686374,
36083525325656322,
40444462563852288,
39301544952705025,
39010056013695031,
52531754291954613,
38622923574827963,
36986910769762475,
47154757866672794,
40784085447324536,
47647795356111732,
36089427538449300,
39846508442466304,
36259428282329113,
40690856298049809,
37647340634908688,
39811555386364543,
37508421989242963,
39934495134148707,
43048191696204134,
46814963620381343,
38321082368956545,
51212926355122227,
42528278914529552,
46780803565105767,
37690133504583733,
46374895931724410,
41012463861915963,
47801091182452777,
36335812031830035,
37295899001803014,
46004228233445385,
52200451181421503,
46029406969119181,
47735696321767517,
45147322981351941,
36366495668765536,
45938567650933393,
36662701191586415,
36452839236567043,
39987263144249561,
36030764361943098,
39248709015433473,
42563016177178981,
40163617849263227,
38370610874689709,
51529957301907477,
43245862995888537,
37208182150413439,
36644824526796851,
39741135236800731,
39285122465722395,
51212928645431309,
37862499434592572,
51354788662811119,
37392116926593263,
40005151255816423,
38158310675128771,
37530524423561325,
40392117226940634,
52130116385942197,
36122420249369135,
51389227833655456,
42600519223429285,
51459886437280765,
38180430396254432,
41483691847178546,
48924875357008089,
56102392353742969]

def segment0_5 : List Nat := [
40483786699286848,
52165309078987621,
39113108830300670,
44509248541559922,
49144219341361343,
50459279077544884,
47798872071944326,
51563454229656375,
52622515142924395,
36189904322790261,
46058670967425969,
36156798995485441,
39406827125340162,
44140272753882061,
38351713828223165,
47095115361416269,
40944636580059236,
51668672355254903,
37182281350367325,
40426854808748929,
36785648187072662,
47765898539423922,
39938240509227955,
44984520885537871,
38413751095793816,
44071889685562307,
43144331036781105,
39195941038860433,
36188295289729678,
43895193153454248,
43161811920222583,
52921266281577607,
47833921169320504,
56579959950447753,
37234688796917798,
47042119345276952,
36028822941061756,
39776389490155844,
47131813877324269,
43263335428467065,
44669629007898741,
38370610874689709,
44456452651464725,
39001937287280744,
38124363199107519,
37721831541831772,
44614800059337345,
37668721016422494,
47218307535188054,
36028797031620646,
40444464149741825,
40504797556086790,
40374135991149171,
41060213776183297,
43312446786611319,
38984284984420920,
38832373678057645,
40375527978343350,
54158713140843449,
56338997301224456,
39776130214927494,
36488092336965656,
54238380103825633,
37481348514081146,
36645237396969539,
36821296147257379,
39655863471888595,
38290623635155129,
55820646156746867,
37268850722642049,
55961310957147241,
37937337243494857,
53679476672093287,
37409536883235072,
55978829852597361]

def segment0_6 : List Nat := [
49109396388540874,
36226799715072990,
41773893704158136,
56509593455334415,
40049283233243245,
56438030374705210,
52908554584900104,
52153171565718346,
56338995144856580,
52941313078728780,
43158093363694317,
51212927605154951,
47872453293963830,
39340036583365135,
38638601690310911,
52271291785769005,
43087397499474873,
52376389660513121,
49248468007412387,
53187641592518716,
38410910143249123,
53008472154121155,
42631994567616707,
50761660735393929,
36987042598112188,
37066736008241190,
40549989843325157,
36294990561314829,
49452761347031305,
36089227713435864,
40233570023074043,
42661636632696908,
40075516157436005,
36187788420674004,
56244143152414888,
42594918146468159,
49384352962460669,
40256343064574179,
53818049531011555,
40480626836183368,
53852432295504741,
44178198315116650,
53958744103164779,
41034882780014725,
44773139985255281,
38289386514938266,
37490061280956531,
37190319932131398,
51776143611104365,
37479184114350396,
44456455293853763,
38755886852700264,
55787021385507947,
37549396016228405,
54976732869817085,
40567779664869572,
37281110384617559,
36073905605945467,
49525502498758911,
37724253568370753,
51668674511409793,
37638509193054301,
45095259268465527,
38158861366431745,
52130114695077997,
40611991068672005,
52743620255593394,
37419636849096805,
47095115789432953,
40645552091146389,
52165310757045253,
37686906676587006,
51545537769675378,
41840164545339580,
50512913240841012]

def segment0_7 : List Nat := [
52907427758610539,
46165171328840523,
44192338259651083,
44632796996103161,
41683663592868158,
44579616698268662,
45272926049775791,
55136386835688254,
43330199865150007,
55191207811136321,
40077259190319367,
52236151689184263,
52944863079975590,
36169595769358603,
38773531200387454,
51986606739675193,
39521808262392040,
36452534601255824,
36081882975093201,
40444462563852288,
38545090288923586,
40374136123789319,
36048476584802306,
36665294219004867,
40919753136537603,
37843277311051895,
37647339167652094,
46146254195532415,
37665618573637905,
47306213004014201,
39904524362836021,
42697300854233676,
38969707760134186,
42346471911471471,
36753246564063312,
42397565034977641,
44352781377233262,
36964414268066173,
43277646836263136,
56102392320285811,
36521421905844595,
56314082265147631,
42769894829455770,
38161029503123481,
36865449267038260,
42643781597886837,
42503477563359706,
36081883251061495,
40761216469067776,
37966179524429839,
40586096099111283,
37717845244719576,
37843278435060353,
39924255417407742,
51668673974429783,
40927044393121981,
47095118976630903,
41734154651449559,
47131813877323844,
38307853005723776,
36927119934238803,
40821285749745730,
37208181680763775,
38755886853994604,
55787021385507947,
37690133504583733,
46374895931724410,
44121555975430459,
51986603098282831,
40656173054847733,
40778834383057799,
42749777250631687,
51951692992017503,
37039291895085435,
55737005606581360]

def segment0_8 : List Nat := [
54982137459294385,
39776130214926372,
36488092336965656,
40269013032491233,
37120947387893760,
36701355305466043,
39813238766057661,
37843275742187527,
38669772413966342,
55398928471906492,
37791976307055103,
36118248089321979,
41730684251240476,
40022532913088580,
37296931026186300,
38984366445865037,
39785803420903800,
44527888745867757,
43267871641672092,
53852432295503989,
42314147603654762,
53958744103164395,
43233906035566725,
56280927114083329,
36926574378875399,
39881786557372631,
36505598707308628,
36259085440200926,
37862499435182640,
54924524961077743,
38826857191291407,
44807929774715040,
39587248274215113,
56352574131128484,
39938240509227767,
44984520885537871,
39610019746814104,
44000741396069443,
42811213020981809,
38582167714640965,
37560863661869125,
55155087127464072,
41750579157793143,
53889371774452199,
41685716359397494,
55173167416945656,
42507680071156391,
46042024034549849,
43321937770825746,
45990351496589877,
44210206957306428,
45054174676672537,
39004531107960870,
39073688314835262,
42734181319576075,
38832372595540537,
49435503791561465,
36662582782179475,
37051111152025603,
40831576556175601,
36312548391806990,
41042828951873797,
49454014517528607,
37279465886106677,
36064042422876168,
40303750199970047,
38634056090898433,
36435053258070061,
37443877347231799,
37561219284124003,
37637322607118377,
51598363204301687,
36521421904226346,
37227849794609391,
37086278247983481]

def segment0_9 : List Nat := [
37384014550442214,
39531085190445572,
42627869746630975,
41806568752261496,
51318580436589411,
38376075898779875,
42204894966898709,
38283750039877777,
37490061280956531,
37190319932131398,
51776143611104365,
46134263688264246,
55856118685143951,
37516256512907347,
42450044125184099,
36838934115510316,
36469782224146794,
39195743447001616,
37314401363316793,
41573189016373387,
52091984910852940,
39496751262718076,
42732239758771083,
40658780519418085,
40796340669756295,
36335141785786946,
52305994113392898,
36100102573858997,
38843593574596770,
36423952282783765,
38158134120295478,
36863370032572703,
51828284741142901,
40416296487850021,
40866734529913140,
39396404761897539,
37351066312928102,
46164292975331743,
52358787864005529,
45219342010306594,
55999183845100639,
40641574956402766,
39111778214560014,
36277432730255870,
40620496127031565,
49471452399769673,
44878277600381001,
43383372159991827,
44842585412147289,
36701707011344402,
36081884366785478,
41642414049992704,
39969903537273065,
56069836401003645,
42565299601648027,
40233570023074939,
43251498221611141,
42767851286987903,
43426854027184511,
38161025183066153,
38220047592458292,
42591087738681723,
44370723176956079,
53043602389023808,
37066736008241256,
36985347376271589,
44336681742924026,
44948896270868518,
37367856270157997,
37808846500667627,
44263916024829988,
55820642456699054,
38325479534663809,
37208182610858035,
37774538504878188]

def segment0_10 : List Nat := [
55926891022031359,
37322674170697812,
37321326033334771,
43454958910027847,
37595850230216974,
36346496414841214,
44842590067743225,
46183886574813241,
41908581578187872,
40269012071880740,
36259703051200571,
40690856298049809,
37138711318112272,
40233570023073975,
45167947974486149,
42767851286987775,
37370193031133300,
37227853083623659,
40023092415932827,
41642413987185215,
36670801874757952,
42627872523528419,
36188623305388092,
53147643467972776,
39357680862640343,
40514822072764487,
36136471883667556,
39337417534081267,
49496073903116331,
53182838212120630,
38407616834037911,
38795591098866627,
38439823918115190,
37033097984055321,
38474738615634058,
45054174190215177,
37702348286187644,
42661388283318653,
36154201701595207,
38915471390574863,
36399607336734724,
38158134656676914,
36684011510933551,
41449331303199090,
43136772754743530,
39283948409225361,
45248648964976961,
53078847092079550,
36082467664851206,
40761216469067776,
37966179524429839,
36664985841260915,
41193093193738575,
37245548877181013,
42382438405749053,
56102392320133499,
38370610874689709,
56280929865658389,
49472517710739600,
42626598045780041,
43383372159991827,
55401040954857561,
36946829262956591,
42714150355263873,
39972317717323951,
51545167459258420,
45969405535846403,
47112212086637428,
36034245706355326,
39372060618897686,
47165452287412247,
37321342052468832,
36028825457365094,
45342648718329856,
40514824320507911]

def segment0_11 : List Nat := [
41906674538354942,
47201727413704740,
42770994146769012,
37035168158785561,
37226106798078532,
44983565439676929,
47995787138021649,
40356484428601383,
39023309056258056,
44879582654341143,
36702703565670496,
43916678907752952,
36193716205170781,
41904587171139958,
42699337893754916,
38283887386491024,
37490061280956531,
37190319932131398,
55856118685144173,
37516256512907347,
37595854907375715,
38774218088970622,
55999185345919033,
37034824787798063,
55737003391659120,
37831577132122164,
36028797032849512,
44807926476665089,
39904138405945678,
51563454229656187,
36064043740666110,
37321344337240319,
49524263095089237,
39115754360027145,
36083721065445883,
47117715680651302,
42541101615055127,
40831575478245634,
36312548391806990,
37808485589217541,
41623843556792732,
56139388967093369,
41960620815968679,
36118248793788533,
39090018337650716,
42204896099619969,
36981996648134801,
40796339605862663,
43382674463150097,
55401040954857561,
44405984919799847,
56226131430419579,
42819828448915929,
39180453949346130,
39248709015433216,
53129754547203018,
38588031168309577,
37156286353483863,
36028823015473834,
36030867436939323,
40761216469068033,
36541212454832143,
40972468780855585,
36227783076653088,
40233570023074157,
37383989459231054,
40022532913002727,
38634058318041148,
39160577697214509,
38932239090653424,
46392615276870121,
42470399334930652,
38089979184499051,
38122448105711733,
42767851286987249]

def segment0_12 : List Nat := [
37331607166351527,
55890976706923621,
37481088947427458,
44456455293853763,
37774675892271777,
55926891022031359,
37920808496207956,
42556445027354883,
39486117405471695,
37561533504948231,
41113550266935765,
40514823473322023,
37720816797087836,
42379931023501953,
36172618735532311,
45095259285231863,
36100575599235073,
54922985890392226,
40629617620259076,
38158130634501046,
36773072308791583,
44842586871003493,
36843415271385844,
41449073882292578,
53201132872489224,
36753684524955720,
46232344012638629,
45054174190215743,
37704410218387475,
40796341701525885,
36188624135925777,
46024715248222376,
46149253395921568,
42661388283318361,
39955067298623526,
37352309705361854,
47958695951075799,
41907500496884233,
38108910703454594,
36786826316952042,
53218793820682821,
45323270655904269,
45216044129734690,
55999183845313631,
37550126216218702,
36028823017140262,
36312342413649979,
40761216435517701,
36541178028001293,
40972468780855585,
39196286721239072,
44456452701634617,
37278469965477987,
44948911689144823,
38460925614803081,
54976906356887641,
38476370258974739,
40567728183982089,
36118149535703221,
54993367058131104,
36701603696461903,
37841850572689906,
45342648718301190,
40444462555467783,
39020069975994369,
51809547794364439,
40113233945417848,
52060212748061581,
40663385303177413,
51880872269785991,
41172760488841414,
42732237099126891,
36946881247115408,
36664986327755137,
36718149374732711]

def segment0_13 : List Nat := [
42538225247549817,
40610919453663481,
38230289570868146,
37014982065170953,
37947386177344373,
36229982063467016,
40233570023074157,
41924163941837136,
40145884901613669,
46074322418524841,
44527885209394075,
38932239091439944,
44598248279173609,
41960483399088500,
44562015918221429,
38129836081850501,
38052999465351665,
37260963550013514,
55961310957147241,
41595893054175504,
55856118685143919,
38755886852700264,
55787021385507947,
36911507461359665,
50633405313938294,
43330199865651442,
40937430593475393,
42822251294018112,
51459886437279797,
41208408120971382,
36786827927941580,
45091203868948940,
52358787864005533,
45219342010306594,
55999183845100639,
43773009842112590,
39073688314554537,
47447492862532232,
53253669583673491,
36028823015618598,
36277364019701776,
40549989977450765,
36732974842200746,
45019256500494845,
39182119355959456,
36469780617834537,
36346221451806788,
40726078419161593,
36152020214233142,
38915471390574863,
36399607336734724,
38158134656676914,
40149646501193740,
43773010305370548,
38200532216735816,
36156490100424807,
36083660956891138,
40356483738538235,
37753432581212406,
47252948946078142,
39353722841850482,
53271538578047047,
40831575478245430,
36312548391806990,
36664985832653061,
38074946132535531,
47235476939282911,
41852025922863786,
37033097984055861,
38738621406300298,
45054172613336117,
37825493589006524,
44913007725199867,
36154201701595207,
38915471390574863]

def segment0_14 : List Nat := [
36399607336734724,
38158134656676914,
40149646501193740,
40303750199630260,
36064043741190232,
36719447620378879,
36047896550299651,
36028825016981750,
37862499433318400,
40233570023074287,
41908856854456453,
37245544565475364,
38087951774820645,
44632795377007077,
40427311497943280,
36153170980098511,
36173771132057778,
40303750836916471,
41203047204868214,
42011617902205388,
53286759525516015,
36086134832822339,
45370252569340886,
36037449563944963,
46992504033122835,
53383153558001664,
40926074247786957,
36666291391054568,
41113187895370805,
36594160874612766,
39952430976258325,
36435281414907929,
40269015222493397,
37370022314059835,
38844917090762987,
37843421214118049,
40866737315207275,
39236993797347860,
44178970056810539,
43524949616941076,
39723389216164333,
43559094648328226,
38197635493396959,
46306389269715527,
44737823760980019,
40310339679054212,
43735568102331121,
40693389843720498,
49066428435204211,
48050600357603445,
40022532912825012,
42274057542398012,
44632796417624149,
41222753006156206,
48983251691485968,
36662725964655042,
37858711884559413,
40620495015868470,
36259806189209615,
39248709015433489,
38657635066820852,
49559292717912821,
41750097894836289,
49525499848110567,
37577794718005359,
40586095494869875,
40092935672844305,
39340038559217673,
40520965595435051,
49452764870988749,
36809424867416184,
51668674511410045,
42352002702225555,
37245470246650558,
41236729727158554]

def segment0_15 : List Nat := [
49704540794153027,
44457850928843436,
49103193765944071,
43457055046921178,
53186203758969340,
38413219292150531,
55223618716902339,
41136625375570115,
38582164243014729,
37156286353483863,
40787938761653221,
39107893869490438,
38984362309795840,
53436808084453545,
55191276530151510,
41491661528615010,
39020942069164191,
43725095981849262,
55804288611615846,
39987262217604202,
36452907964889155,
55997002814634201,
36824226744965549,
43910942891180243,
36926713485504539,
36930135001280578,
37068136434065465,
41113187894464794,
36594160874612766,
36228908451819797,
36611804612835376,
42365945826356192,
36759329508631566,
36486194565701994,
39916885818611937,
36540800167233560,
40972468780855585,
36205638434990112,
41007557648953619,
40189461644040355,
54098919352768547,
38395816509028879,
53148185962643559,
37603960682469570,
43773010016824427,
36507634744334381,
37190319767126230,
37401152372885616,
55134886450625649,
40077396602411192,
36205012136823815,
38967751092140567,
42503120936776047,
44226944927039597,
54184571558845408,
42300533113410564,
42435466634570086,
41042828951873536,
37843171728214047,
37068137308377195,
38394973252511972,
40937430731358311,
37948802159622374,
53484248526558224,
38966892119652887,
46373399097882991,
44688329283154158,
36031435111354862,
38370525105850426,
44773136633290773,
39864626841853988,
41483691004078389,
38088088753217654,
44517063846450146,
54296015994251750]

def segment0_16 : List Nat := [
49367920639943678,
36759328988811622,
37912045689090086,
36381010870966282,
54273852699908379,
43527047851829388,
38844917090763245,
40734733994922106,
49313835672416899,
49618856043243775,
47485032046582779,
37544843422455939,
54202488806464253,
43664444304410750,
47587842549624859,
37951973149935853,
52884665169845254,
40030481316704554,
53890599607416901,
36523425099364429,
37811056911714308,
41465239266634232,
53852434502314751,
41682486427642229,
36384157111276544,
42365945827498434,
49331551973962488,
40149579124421102,
39002340476406837,
41042828951873536,
38986663821101087,
41007557648953517,
38862514030743752,
40866734529526194,
41749392856406077,
44528590672298471,
40639010490396834,
37620634863438853,
45462067433572697,
41078048321376267,
39039448973113654,
38599378205769898,
40717615695526072,
42365948142119993,
49331551973962488,
40149579124421102,
39002340476406837,
41042828951873536,
37843171728214047,
53148185626955883,
36225429469681858,
41007557648953709,
36873868195787747,
36205012136823063,
38000180859165208,
43687312139760649,
38984284985470008,
38832599163300013,
40375527978343086,
54263153724236551,
54978658080682344,
37840793709007882,
54325611116279915,
43664176383578349,
39623514034053195,
41113187894464635,
36594160874612766,
36791909944860949,
36383037532953158,
49768578991329563,
36699551786182692,
36310272729788520,
40761216435517701,
37121720167467021,
37912046456666299]

def segment0_17 : List Nat := [
40639007180757002,
55032095273143301,
37913248305199238,
36732648785217795,
40101483393214719,
39340038559217673,
36091032680894507,
42450040937113851,
53572425660979276,
49385012944128071,
36066163239139336,
38124725889101830,
37859132830579002,
42309571389467119,
38606182249658957,
44147369054391033,
38689582569478244,
37071804291957198,
40049292594805321,
55223619789536269,
41131880411441526,
38582168251534409,
37560863661869125,
52902929221093512,
42106958674788618,
46497114118174811,
36031976863516709,
40101348378568959,
36472202459506697,
36715658532882484,
42591086648940921,
41942633752537425,
36121508271910981,
41659165541837093,
53890596930800629,
44200361025603993,
42714149784710137,
42593553437679937,
55839413003620404,
55997001923515490,
46286453487112237,
37495624673617939,
37402379116714568,
55961315478484081,
38870794297999365,
43735566554124722,
55776902175363337,
42576321655820670,
55997001921958262,
37613082470148442,
42699336844601363,
37270017127163978,
55943642841427049,
42907771536568793,
42757623908547342,
42611471633089642,
36486197598196602,
39916885818611937,
46427608724195352,
36434877616567279,
42723166784453200,
51774757511077991,
38025298278352961,
51598366408361063,
36644827072731618,
37190320282196187,
41236524192438865,
36366390521809727,
42370618798053940,
53783259700413303,
53611018951016906,
46485238859271104,
36030252161570899,
41239925244651688,
50689781437236031]

def segment0_18 : List Nat := [
41489464661231714,
39020940996067487,
44147411526130665,
40006987937125090,
56055339273102133,
55914378604008546,
39987262217604218,
36452907964889155,
49243450209515737,
37068806415415421,
41042828951873765,
39232954425722911,
41007557615509547,
36504293532424227,
37190322661105878,
37190046138341857,
56031785708524653,
41395129220040947,
49084042045436649,
38022746434908217,
48433710831909950,
37392751989512376,
49704544619849959,
44374152412969008,
41060446693876857,
43927774594867228,
36964241387799263,
37900296464300554,
56281161777218677,
49567084427378983,
54047061083255520,
37858711087640582,
40620495015868470,
36259806189209615,
39319069463150865,
37209406328649791,
39846508476025055,
37971608480426007,
42626600667431283,
36330089424107574,
38161531917080842,
36715658532857903,
42802235428379001,
40102307586795898,
53148186080339977,
49768614644898483,
37284564267433013,
37882498143205384,
51633850371586407,
45055607415478498,
49174741697733325,
44043096321685687,
46393026297288892,
36087029093095555,
49487559599974651,
36190262066931765,
40514825394288808,
39676969718380636,
38916141338331503,
40551380418768902,
52727810619871255,
37173663523252347,
49559294168906625,
36897351689046112,
42379931023502201,
40611991069281258,
54993364374064050,
37809370882224389,
38054175262916727,
36774172039555169,
49630489711067493,
37692126495451348,
42256829178485362,
43985310624485426,
50457225546095284]

def segment0_19 : List Nat := [
40678014954187029,
40022532904720491,
36827070022064138,
44147413590055123,
38689582569478244,
43953905268244942,
46343997439769161,
52971234301232207,
53718316465134244,
38792449339912771,
53753518780467953,
38693886794629703,
37246604872551154,
38422082400420025,
38021657497041313,
36650453002087527,
53851562824723444,
43989176202353095,
42137120944558131,
55073181142299016,
39987262217604202,
36452907964889155,
55997002814634201,
36505600540371112,
36930130542696662,
42873147486763304,
55961312618534931,
37041318708586570,
37471962134848616,
49736968843674383,
43787796322882369,
53903825141615372,
55104680229165885,
36100474721870518,
38843593189738658,
40855801125509603,
40992185807545352,
42329841955008872,
36538971941721098,
40972468780855585,
36609846648809504,
36205015287144734,
42065934143412709,
54325608347679747,
37004890421821486,
54117425445230614,
49262296800703608,
40994022828237540,
42300536427889000,
49370152337109748,
49154579910332774,
36029261037163530,
37108475038759252,
42450042623275371,
41395197258668512,
49084041642869481,
37383989422846490,
40855803888527591,
46515150689357834,
38878766814478773,
38176418127878466,
41483689952174386,
43928694518980636,
56102392051737311,
39117300352678197,
36382138609998976,
43773552655532602,
38984284985480249,
43866065029673133,
48221642954746281,
38709544495723580,
36120533204799492,
42152262566744224,
52750135496647685,
38429464681763078]

def segment0_20 : List Nat := [
54940586668454967,
55073184950519829,
42576321655820670,
48167406099206518,
54078681463406627,
40928277171145165,
49018258696143334,
54299367746257924,
49296348206834020,
40149582395159286,
36979106291667690,
44178970090254336,
54029839967508500,
37858711087641192,
40831575478597686,
36312548391806990,
39319072610089221,
37526392212404287,
42556446671618423,
37303105410832491,
38984366445865037,
44033585346793489,
37598092678060220,
40102051098708387,
48646805130835977,
36718096517795883,
56211124835688825,
39644910749768191,
53679697409980799,
46502566634215618,
44669627959238693,
47948010744818445,
56068242959236227,
43702074361395982,
37842475835982583,
41553766839679214,
37561649771953119,
37861434131454294,
42309571389467119,
43726609280170252,
42379931560481919,
37938429679380828,
37775521823819842,
42873147485166049,
55032543120644115,
41438954779728056,
53712873768198883,
44057199887477042,
53783258676567013,
36877003568134469,
56458156884570391,
44476895024368090,
53642990858371155,
48158387881396336,
44948896272618430,
36736453644902822,
53186203772678200,
38412650855692874,
53080766964077507,
42627216225216886,
39266309766297737,
36100403003466267,
38843593717364898,
37954472468552009,
53484252469668880,
45001063929211167,
54169833248681093,
53874413243946082,
43455031919322214,
39987262917859328,
36452907964889155,
55997002814634201,
39531214264457278,
41679328367059013,
48297707848944216]

def segment0_21 : List Nat := [
39811555386803049,
39555989084264911,
38880458406427698,
46602673142964426,
41413057352507811,
49865921809988111,
43616209007202510,
46399109757681671,
39864126390866943,
36785553223835917,
41889967295750322,
38527600993278042,
56031784358761293,
37199605345241158,
41925541561397298,
46679243431307963,
50828027315788205,
41976305785908227,
41483689529450805,
37155702892243031,
51318584194498744,
46045805270040645,
38302839622015843,
49877560834468446,
51251262105444384,
43231571402074721,
36104417896168449,
42292485493533027,
53818049019412533,
37779272418453877,
36670829022884584,
54011259712692385,
42010141826724216,
40057915440222959,
38863157927598488,
36368057769382322,
46302936376912301,
49277801761347635,
41418424295731362,
38054176047287021,
41664662584142049,
48208459782861813,
36670801872890104,
36099407279677667,
43734631266298211,
53993627282473311,
36688505342785681,
36451460322992512,
51653750902768645,
54975895350559480,
37858712891404559,
41113187894767670,
36594160874612766,
40866734529526037,
40731451540625612,
42274710691787395,
39553721064724568,
36169595308276786,
37704427137779868,
47553476720664957,
36859933370861726,
44948911689251189,
46399109758441596,
49524661088295935,
36348694936864925,
51704468777212409,
37316213928056893,
51739000322568691,
39019529473058827,
38124367125839895,
37175442487900271,
49559294168906625,
36774172040346124,
51615907063120229,
42368495782670382]

def segment0_22 : List Nat := [
48381596742947646,
39530218809088332,
40937432199778373,
37389779328055645,
37779274196148455,
37604212529633536,
47484316791772236,
36609846648821780,
36205013676351774,
38038422603202675,
44496662193969178,
55142821099733030,
42610606991329316,
43453163822461430,
37841944310710272,
36154029701830910,
44983563552350216,
38813853447026852,
36752063023046777,
36346221531486310,
40444464149742073,
38022186053638217,
37632654040388711,
38602831577659926,
47165453377833721,
40937631139973161,
40497221900190327,
41064277804593154,
47095117408049271,
45569259808489510,
44724594057347552,
44830372550357062,
44790034193170938,
40499419887436412,
47201691602268787,
36174955926771715,
36134368380455159,
40797302839769326,
47095117408049239,
37686860714330205,
36416651760038528,
43491496495698532,
43387898851250822,
36032423109333636,
46637033758028562,
46708662730766767,
39978915373283537,
41925495307016244,
38055586034903180,
36487174921845392,
37779352712839868,
56164035909731466,
56124641547408512,
43688437945799614,
40806076811612802,
48158465746534575,
47376453318632423,
39710778680426503,
56281161651712655,
46831096509528661,
56421619891061159,
43576010486398985,
37495626284362165,
44104050949560811,
50493724723319793,
44077044536920578,
38302836656196589,
44089637133560264,
52780522070911970,
47833955103015374,
56190950285792393,
46848361686524380,
56527148101444687,
38501737811794083,
47570263605371533]

def segment0_23 : List Nat := [
54981689310501899,
39107893869490248,
40269012772476928,
37209406328743995,
39846508476025055,
46872036089702423,
37032891686861070,
44689367332022312,
44842585814266495,
41715428636051687,
37595853414312671,
37281063811139602,
51704468777212407,
37546011703072829,
47235478541394685,
46831096507885579,
54924523522247079,
37850062931572870,
38844917116409963,
37443757185407318,
56389472230596963,
39570350862276618,
50423364552296610,
42943462945136842,
43405090367830129,
39019529472455150,
55155209534603287,
39678067987429620,
42520789878180207,
40718138011551989,
49347361907960896,
42105703532013610,
38089977960116315,
41944831987706279,
36121508271910981,
48379380610804005,
49417707451577037,
40482721228376113,
47485031368651621,
41026962455214452,
40233574838137713,
41630612391164515,
56069839613740153,
38621267284662308,
42327198476112630,
42368015635271740,
39341979075056446,
41236729727158554,
36821718048473155,
36931557660248748,
43510633165775063,
36821300154751766,
39864128605100243,
37613082469535779,
49066431488487443,
39801043031656691,
48666028997475052,
12952117567]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 11 keys) 11 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
55067375336307306,
49971157532672169,
43933740398311564,
55913302010479080,
42435466810748999,
40331040513851561,
37844057854136439,
36996565533661264,
42486907443425649,
38026104917588137,
55332094154636391,
40762969317038288,
39160575644735676,
37613082470148442,
50895414345623571,
37410651518167276,
55943645983028337,
46883605584179696,
44177006367634498,
38709983152077191,
38793357153704387,
49983346290080241,
55349694814179659,
50015876012946202,
41506806309458994,
38863768004133023,
43700382995892658,
40289887396165970,
42362381011194215,
40855129251035382,
47398916174652044,
44830509989187862,
36033076912964090,
36576603044120605,
41007558630113561,
36610261625624926,
36205013634668830,
38038422603202675,
44496662193969178,
36917376487260198,
47434240727788164,
44975346135118470,
50353185064514206,
36030302347309560,
36470465786980375,
39987263152724189,
42948978602637751,
37947388049551473,
39741040983578989,
37774641997125699,
40762967784331309,
50302923465351356,
41435329139402900,
49103195427541731,
40955322668628337,
36363824773302889,
39659256585357593,
49066430515632243,
42186432384753753,
50232563444939403,
44003753581504584,
46902935800091245,
45410485349601494,
48682907023932108,
50143478416698145,
37893655789706029,
38041359789119986,
47323971750664849,
54347109260069405,
50390929518435109,
40872973750807570,
54434570251104928,
40924976556327073,
55243300034706216,
44830510669620276]

def segment1_1 : List Nat := [
44794019931845114,
36452839236567215,
39952430959479001,
38757020689958938,
39811555386628130,
36505598707309035,
39160576291137754,
42122952481597676,
55213243723073869,
36196430467189279,
38880462239738024,
36422853709107322,
38193804821812278,
40779121127860305,
41925539950953295,
41996422787766572,
44037511525787971,
46903423702555417,
55349691520699463,
37550729866820380,
47083185340392555,
47294276598174322,
51759359017583360,
47819929870803390,
50353185064481422,
44790034193171198,
41113187894261814,
36594160874612766,
36787069519055125,
38338966906787860,
51704468240515835,
36809424866334781,
42450042086337405,
37672506980026514,
49364938275244665,
36843449631879218,
50633406757419366,
40992526098886929,
46182134381699777,
42170866743200452,
47729957104822919,
36121597056453654,
45974483367440547,
43774903778093060,
37068137309352579,
36632541159551009,
44459133377943562,
48365309307965554,
50247941234962913,
47819929870790727,
54293834738430606,
44864408632423214,
36030300485029926,
36470517506967578,
39776131125133533,
42160268637464744,
42415289384905733,
43154294094653451,
36153368955079815,
46443569439701161,
38124363535082431,
37175442487900271,
49559294168906625,
42054182115739744,
42274713963250419,
38655436216572158,
51598364202062581,
38765035159507565,
55438261216514082,
44808150318192851,
56527148101444619,
36505598707546163,
36821717490362586,
40357217918278422,
55191278678725057]

def segment1_2 : List Nat := [
44165263516354658,
38828622350488505,
41818087235627469,
38878766207185923,
40628484745527301,
56387337663871926,
48273201765319062,
54255242431075297,
38897245076181220,
50481691008979218,
39011123955114423,
39319073146005504,
37331607740594239,
55332094154636389,
40762969317038288,
39160575644735676,
38527600993278042,
56031784500421453,
44764245344340038,
55209580006872142,
41310431450134798,
50828027852276547,
41521469569952045,
38583874989984197,
46919949608073922,
55279322231080011,
41538984954052695,
47360518649958841,
44934740868849829,
36538972504044024,
40972468780855585,
38898754380146720,
40937431981383739,
48468929413396829,
37613176136733320,
50003830705963544,
49756425783116444,
47329597973615244,
49615499332981524,
38913918306896530,
47553476989882975,
50232418880649539,
47447211353330463,
46994278506311975,
48433712949973694,
47662189678590612,
47729957699629849,
49158341399216787,
50283261016920800,
39011206426128475,
55189651874725888,
49408145248357401,
41576873231657273,
40375332888727723,
36697918717162536,
36028797753077864,
40057915440222465,
48538860252289395,
40783983428441141,
36732974741340167,
46708664295422461,
44689779837958690,
44842585814266495,
37823553152460847,
53467843299369467,
47012636069493004,
49524661289841455,
46541220937398654,
42661386538773647,
37281063811139602,
51704468240515575,
37967055886473219,
51738999206857075,
36190262066931765,
55856166148309160]

def segment1_3 : List Nat := [
37630299225598447,
42345296399219575,
39477743729489928,
37561533504948231,
36071669848975483,
51809547786287359,
36896320686622775,
42379931023502201,
36100575599235073,
54922985890392226,
38887991200813217,
38193804632861110,
37017026221549665,
47376456045210485,
36911447352250462,
41449073882293106,
40674002881585482,
40866735032705131,
37604210826025387,
55438261216515148,
46815238101162610,
49771627462073469,
43666549344719289,
37636647089459227,
46995378772920714,
40093253710265022,
42274057542398012,
42207417203671125,
38589465557715262,
42784519119796607,
46745465378611374,
49685902529868848,
55384156579070736,
49862391769600770,
49615500008038986,
49650702847644087,
49791507202417081,
55997001921559326,
37331607742535769,
55082925921926245,
36192962664892767,
55244833803747496,
54509957009182755,
55417129876508808,
37032060390705230,
49771629953442924,
41224075841998914,
44177006367634186,
41312605458031025,
46428933369152323,
54540746128194188,
50828028977308354,
41521469569952045,
50021580005796293,
41536398848223890,
46329282638703039,
54589767430307938,
46241347469902407,
54681449291719714,
46182134399148734,
50373226061498650,
48139233731586729,
54716925730161299,
37295748154472478,
36030300484223014,
36559045213554688,
40902108609837341,
37068806414629204,
56068242767493349,
36154264189524176,
44983563552350216,
50406827796195423,
47274432896862895,
36859933370861726,
44948911689251189]

def segment1_4 : List Nat := [
43599751975524476,
50091888963332879,
38800659077855614,
44913007171549273,
38337694426445909,
51704468240515835,
37967055886473219,
49487560170424691,
36227783077914668,
40163614279092589,
44605524756650355,
37281544804877368,
36877003569367566,
47413942528440599,
37881397974382683,
40374138875781479,
44377194142839278,
36435624940938361,
37985283987388674,
42486908483277695,
40342052518234177,
49417707417961217,
36755514467272753,
38916141338331497,
36117730260488196,
54922988052629664,
38887991200813217,
38193804632861110,
38655436215523593,
51598364202062581,
39763881309514069,
49294570642666213,
39343704528064558,
41449074419704372,
54786941204930890,
48264532204234863,
50420057230235912,
49883032540242597,
54876174564136996,
47342867311514389,
43793300315445675,
55399597853988906,
42984971296467126,
47587842885394443,
42962583775906234,
40990079673692937,
50454812747490099,
37190813735813803,
42872458923055585,
49207973235560467,
41400883004004749,
48383136119567081,
41607504593037639,
36099407279678583,
43734631266363896,
56244147715264863,
36689604242045073,
42228213027795328,
51376626690265697,
51304126735942510,
47258232343749684,
49511408090468852,
44790034193171598,
40549988832737334,
36089227713411511,
51738998636407035,
36190262066931765,
55261313110345896,
37883596207438632,
37827444459192679,
40567779664869572,
51774758844618839,
37175442486589442,
51668672867056513,
40587251973572649]

def segment1_5 : List Nat := [
38843590415229092,
36419553821036565,
38123136579081270,
37017026220497161,
42256828587301749,
41836865033834546,
55913336374303540,
37612386472106354,
37209286308554771,
40959979000850574,
51426068376816233,
45676840556388604,
50548466757794382,
39107893869490248,
40444462563852288,
36965469563607101,
44878278015605373,
38790838977327720,
48961833004691545,
38808715572214364,
37032894199570553,
43726609279076370,
49807175581281407,
37832126063278704,
47274432250536443,
36738250598283473,
56068242767493629,
40163967175304241,
36401652009960013,
41922910717225513,
56102394837463141,
42578409684674813,
51529957260258151,
41050123159210158,
51284044621149033,
39275092426381844,
49666856080734283,
44721458673039465,
36435624940937318,
39672569972046082,
42379929916127599,
36100575599235073,
54922985890392226,
38422356949053462,
49630487496446075,
39884526793795665,
40866734529855796,
41289223274764715,
37633985534660635,
42969972973537722,
49753240979733257,
44244847747560037,
40922487109800649,
42258788850024806,
39617604499493894,
54241000268771451,
42210727129831444,
43034697787461866,
39796894125732334,
55847254880524674,
37068806413091206,
39952430976258277,
36435281414907929,
42248077633120469,
36524825878997430,
37788325809086703,
39781886511393436,
44513284485204461,
48962800323914092,
43001633890462085,
49021477890463789,
36929358086068558,
37621826435747875,
56031782914779155,
42529771428726854]

def segment1_6 : List Nat := [
44446370673068388,
54984447712164184,
36033248132551686,
37437057228159051,
40866734529526115,
44423353989216425,
54309381591892043,
54960852075369161,
45238763613696339,
47960158014306977,
38844917090763273,
38158861127192777,
38194390411358317,
47393538415012102,
53502882071388512,
47888821163068471,
53225650455142929,
55082468283419706,
53296053610471895,
55178677773573182,
39535131612022919,
47289542541753410,
53155366205393090,
43831037861583042,
38377938228839374,
47906456352090863,
42142693394100740,
55346301797852232,
44654588078402358,
47432727503270544,
41957366426768004,
37808487908464757,
40256515534170229,
44685168900020707,
46412157121843340,
54151946199739194,
42718193005884038,
55137211746341370,
39110556749877498,
40549989532981248,
37316213929621617,
45164914335171059,
39548677375408791,
55015293088707634,
38835233554126951,
42274711278727328,
40728272969083567,
38880462298960515,
39623530811854970,
37597663055235195,
37455173685262870,
47447212426494597,
36753315216738322,
44860401288202601,
39955181563785253,
37279295261329854,
42137144432679389,
37244368600203331,
36875343697229929,
39811557157366039,
40236297621359247,
40497221833222631,
40217509818806274,
53465351128150495,
47252724162689719,
42309570290467008,
48575456498186508,
55399597853988906,
42980573379979446,
44669088563433483,
55403421704674380,
42187498188796273,
38370610874689974,
36686770913654805,
37367816657262681]

def segment1_7 : List Nat := [
55915578963014459,
40434493296878644,
40549988832725884,
36048579648551023,
37823252223498482,
40567779665186820,
38843591568906327,
36405869585107009,
54993364374064178,
47024935923462306,
51565535686673205,
36770057985349682,
42329844814127464,
36538971941721094,
40972468780855585,
48574456704575520,
37613057035275272,
37920672231477282,
44088820618850469,
55226100036723142,
42752212141429226,
42541208971235708,
36118149535367590,
43665192173641888,
46602673143255162,
50474491856462243,
38882881447766280,
41483692401433014,
39988149249948354,
43440317454833781,
49953615851235445,
37597663261672512,
36717654266743488,
43510632100784505,
40131489765765157,
37244368730841406,
38126451458878049,
47323344240095729,
54292545661051154,
54156481088741730,
52080656982504070,
42186063663075690,
37331032270592651,
42889983326550348,
47587846291832843,
38059664546756952,
37613179586640520,
48187007991723088,
43033546592096563,
38777062605656558,
55804254435107138,
44834598169188746,
42718193005883764,
42788599230091770,
36032148620394858,
37965509706504254,
44913007683324275,
36684020209928231,
41625115506964854,
43066849571506647,
41467686194395457,
47553234022124093,
40093255463303561,
50508746950553753,
38562665006041439,
43140206790670503,
44528590380954037,
46799475980677175,
42363406004685281,
54292907738100068,
55911043931534334,
49652881519780916,
42718195220214270,
55242713298916236,
52885411933750374]

def segment1_8 : List Nat := [
39110556749877822,
38984366344628224,
42934580979816656,
41889967231801562,
37621757749991630,
37490164410511379,
37199605345241158,
41713986505029682,
42225207456971858,
44109668209181135,
44776006032968083,
50931701425402311,
46673419459762476,
55419648716132781,
40046525803518419,
55209582536188941,
36926574918850854,
36895453488900311,
42397555535731386,
39160577160327835,
41263101712017756,
47413505448502279,
42211378643834990,
37384015595122769,
38163147815402135,
42842608694730861,
36399607337752941,
41413057888920626,
36420654787301563,
49630486515172406,
36205642646825041,
54098921131628819,
41289224428198315,
37633980963248155,
40204890065373298,
49809640422818833,
38254286334347658,
54220056955533961,
39447833737449587,
36685740503829452,
37370881350990932,
53999949482606827,
46145064565795179,
47729958412677697,
44165125784062333,
52727743905592249,
40629045126345213,
38230286078753718,
41681567992490304,
53487017262619648,
38923470456807930,
39187170594795972,
36030253300307016,
37138711317919819,
39287982096011447,
38827501057018057,
55017595329494067,
46910211663722809,
36707011430253639,
38227821008629864,
42450040492393583,
50544506592516157,
36471896175018056,
43421922080065588,
44948913106706473,
36735757624396197,
42768365249184253,
41276210106333367,
54168896064830087,
36243107494480288,
55785917387493877,
39134325536606751,
49668095682370437,
39502266895202606,
55856165939018635]

def segment1_9 : List Nat := [
36810507341826225,
37283177282161533,
37883596207739272,
39338439723729255,
39654316532895779,
37490159721304179,
37334579737684110,
55890981127615589,
37199349488508985,
50931702453979186,
38709983152339296,
44037511525788099,
39476920492894520,
38124725889101927,
36135098598226234,
44737823953289459,
36055315273218637,
36259085440930046,
43051510078147162,
38923469346495135,
36770731518543913,
45007325169335389,
44796253347762684,
39001937286267644,
37844056453501375,
39958444694026484,
49313838466050551,
38619177855461525,
37542981029851896,
40359532830060790,
40997301838917990,
42577389708534410,
44933709464072702,
47187175205241210,
36979669937410938,
36541178027442345,
40972468780855585,
40837022747240480,
44807926476665463,
36227783077914668,
40514825394289005,
36049542580533340,
37823252223498482,
40567779665186820,
51809546917652567,
36896320686622775,
42379931023502201,
36418866143924245,
38123136033938486,
40674002632693896,
51598365343025259,
36212167729752145,
47042315634104595,
39336635486933042,
47517700536816180,
42738492225208734,
37528629015077440,
36352956576221759,
44860402412108281,
40131608414236709,
37244367568562494,
42575487021224274,
41060447097101159,
41640790409193858,
51215157515305837,
39396456432683134,
36383083906405232,
38036351190359130,
47535074551325329,
40858643239992411,
42265348741081732,
54156479762739556,
52080656982504070,
36380642268418410,
37068136605346075]

def segment1_10 : List Nat := [
48630412042574091,
40014458914939709,
49373454201273460,
37049147015550070,
37561646037719281,
43726197373782162,
49347362254550143,
37372289993619652,
40216257505237227,
39089871870230703,
48998106687997972,
38621456419518773,
42329857669278815,
46800577582273002,
51864964427764860,
52005769940038390,
42792035271037834,
37861497121141694,
46992499906267190,
41555844575443215,
44457502897103839,
37437057488877672,
54240998683504995,
41263461159676252,
46854161723642887,
37549449342064750,
38878767048841981,
38184269394542597,
38193808655036722,
36207077203650641,
37635073672126570,
44561516665559538,
44528590133936139,
38039881626175600,
47517701463566993,
38726029335881956,
47323972605536566,
43777503516666081,
44562017058771508,
43312830788518349,
40022536516170296,
45230277635735933,
44632794915223637,
40130989160384830,
44598244906776894,
40163273454598221,
46923041783706189,
38110001789634679,
36945422825103852,
44650507274486472,
46800577582273386,
44834132987634812,
42753396135698804,
51975118830691214,
45043835084722682,
47188790910775680,
36979669937410938,
37543159852433577,
37287439278164733,
37632770176432136,
47484317798015863,
44302683399534889,
36143955213048707,
40804793379403972,
54309381910724695,
39583840633309225,
38862866703397027,
48502164414519500,
47517699802303027,
43774876620794566,
51405821376306277,
56229886256431714,
42577389707940172,
52040969815044996,
44938229447385596]

def segment1_11 : List Nat := [
42788598334075258,
51691291814261694,
36029261312381178,
55750651363927136,
41421648381028662,
36399612027836438,
39107893869491307,
39952430976258048,
36435281414907929,
38984363114780885,
38142015431202877,
49452762916111227,
42784412814951225,
37035168158786623,
45797401918720424,
38161028966628031,
39147020871272500,
42697305476367249,
40117976079259750,
44983564911180685,
39251457871739182,
49384352727519743,
36863370034428201,
54982678776144245,
38765035159508068,
55438261216514082,
37613082470148442,
37209286308554771,
40187812015970795,
46814967958284749,
36931299672557849,
46780801852991703,
36508004934965726,
39160576291137754,
50248987165979749,
50285443435557534,
42942526869791386,
37947388049551473,
50103243112749421,
47694787511468839,
50195742779181703,
50179823729902385,
41505933021716755,
54976204600205436,
50281735163274028,
40148616665944730,
42542252539798172,
37348211706827250,
40761216469067943,
37051385850120207,
54924523778201841,
39583811012722847,
47625183405787300,
39619965246199911,
49630488704485499,
43546588300284412,
38984364281322243,
47047099000406451,
47694787511468811,
36981996648380487,
36169595769358599,
38814677370849437,
37032894199570553,
43596675588016146,
42591089560093455,
45639757884008460,
37334409082389151,
40708552257566904,
49842462570812480,
38252088492480857,
47394340293130889,
41786373729284719,
46182137024008261,
40856008222259277,
42802235429221017]

def segment1_12 : List Nat := [
43737181592481829,
40005147463573509,
40907786418331684,
48239641452030517,
47464793217544701,
49915391132678271,
50039156656794728,
51441426194326284,
50002715423101836,
40152877742183306,
42542252539798172,
36030301340668802,
36559045213370443,
40902108609837341,
36470517506967578,
39776131125133533,
46831096507717652,
54924523522247079,
38835233554126951,
38880458888466592,
39589447197102202,
43405085997025444,
42784412814951529,
36190769065569343,
37228373013154208,
55171384187652609,
39643021856204840,
51880870617135487,
42507025091635247,
51951694602342489,
39516362163079207,
43876829118933894,
44423002340324152,
50686653098547275,
36873815489907088,
51392763522029847,
36616822552611416,
39658964387944734,
46620135020056610,
50476220219893777,
41591632600607107,
50493726523509615,
39988149250273433,
51318581712056437,
49881407380357727,
56001154484736032,
44967606604841125,
50352034013278878,
40924976555999608,
50322896426349030,
40148618343698812,
44653314865128092,
37049144544563570,
38878766478514417,
36944965103831870,
41413058425301377,
38588924037951525,
36120520856715614,
55910020362283089,
40005147611765231,
46514599046107146,
44528589061022133,
37862698982009045,
40549988832737334,
36294990561314829,
49243450410828041,
36540405249178039,
40972468780855585,
37068806413658144,
51739000322568421,
42206789694122037,
38984364433432657,
44301411143915627,
36707016860988291,
39055676386851031]

def segment1_13 : List Nat := [
37561215878556109,
39380770439248161,
40514825394288663,
39676969718380636,
42309571389466991,
37792234516228152,
42345297472575995,
38599377930402228,
42379932097153785,
37583396226439174,
47061281001341811,
37004072697682009,
47186798862379377,
36845682829021185,
46374895395051882,
42474788337606806,
46428934482032972,
47499255694305515,
36895452888866863,
38534165041338915,
48682905950771235,
50336856861272612,
40163616381164205,
36366304660904399,
50021580935670027,
50088624499513706,
41007560334615339,
43020431184915189,
39881789007606507,
55946839241517529,
49211386434458381,
39697227829570338,
55840970469801019,
46470292486361196,
38056514695020643,
42133450417372270,
55032541552050623,
41434848136681656,
49066431598324451,
40306920431757563,
44879584776735473,
44616043188926789,
47413940447183288,
36155791023566865,
37633397149859848,
38814677370849437,
37032894199570553,
38250713626134833,
42661388283318921,
36243107495901808,
47837846706751989,
39797897278356273,
48383135582773990,
40990387561689806,
40093255840932545,
40854909160606404,
38898059205376665,
39566778221238758,
40216253893249185,
36633971266788037,
46010490010263562,
56055779023760070,
37527185880230709,
50600930048289586,
51495046608964453,
39394817852786973,
51233685757993840,
40994732723384928,
36030300484088894,
36277364019701776,
40549989977450765,
36470517506967578,
39776131125133533,
36576603044120605,
46992501067809049]

def segment1_14 : List Nat := [
40854360771660084,
51354786809191065,
37104076455663736,
36469778928349547,
36346221451806788,
45019976083724793,
39199746031700147,
37314403124723769,
36372300560316487,
40796340669755659,
36100575272112145,
54922985890392226,
36240942967140374,
43701002267865589,
37579959153408123,
42768366229795699,
36946812276041823,
42661387755053441,
40412429775775791,
51284040242090292,
41349446429857989,
52091987083934607,
39519790126876901,
37913672626629506,
36821297862842378,
43773010305370323,
39852229231225381,
51318580436873910,
40628484747143696,
47659903988857782,
36775271160068197,
47629196818274661,
36229982062844624,
47694787511468397,
39672569973700719,
37260319793351023,
46953742834989225,
51809548125803626,
40356767494539319,
38053669338009687,
38527463847925850,
42379932097153869,
36931368396204283,
51426068376815831,
36506861433499698,
41625194427269338,
43330199865385229,
39160575691105089,
42404670303942704,
41060447046767259,
36628703887389011,
36929357394743306,
41648119582058681,
47836583844260717,
40469587847510332,
46377684011901546,
45041074465606465,
45724456568183457,
36030253233287202,
36653827304396927,
48716135155423451,
42259540611184714,
40796280964456722,
53465352142669911,
37876587137366284,
54168317686022503,
36153918158512843,
56058498212418678,
37068806413091580,
49385011736293605,
36523422884780108,
36964241253275652,
50622590026500414,
36706629941591159,
40620495015868470]

def segment1_15 : List Nat := [
36259806189209615,
38984364197787921,
38025966047674870,
44140822153739367,
42520890080975142,
46885581338471015,
39658157231872090,
56139142140516467,
39635273052051587,
42732236185117055,
38442148089186464,
36751615859990553,
36715657358465148,
40656006925031801,
39215198967986183,
38843590415229092,
37427839760437269,
42538225247549561,
40251790168006905,
48224898774016483,
45710461669576891,
56102393863186549,
48700025674635490,
37244610980000355,
37387579644982390,
44737824473706727,
43035547521852020,
46923042051926037,
40466229073250423,
46412896133165676,
37358040843919573,
37885307950228102,
36294921849667753,
40831576606535945,
39198681311758475,
37314402587965497,
36943806017026133,
42697300854020481,
38741232238905482,
40656006925032501,
39215198967986183,
38843590415229092,
37427839760437269,
42538225247549561,
37454821221572857,
47344354587204229,
42889983325502249,
47587842886029323,
38057473811446104,
36979106037978233,
36294921849667759,
40831576606535945,
36087029092059136,
37862698037405947,
38460925614803081,
36188322812432473,
37823552934639799,
44983563552399867,
38742314704849056,
40656006925032501,
39215198967986183,
38843590415229092,
37427839760437269,
44790034187968633,
37437057182572778,
51986602997592419,
40663368647600360,
51951696313944967,
41894709565335728,
40866734529913652,
37809389163593737,
47095116762009719,
36966569557993803,
47484318141930109,
38492210555574292]

def segment1_16 : List Nat := [
47131813879200397,
48713412201691434,
47270995244879879,
39002477789949953,
43910938277269951,
37683210864560224,
36706633581259384,
40620495015868470,
36259806189209615,
39952430976258321,
36435281414907929,
39319073146005717,
38146414014216255,
42415285591874427,
39635273050702326,
42732236185117055,
38442148089186464,
36751615859990553,
36715657358465148,
40726078419161465,
36330192083892278,
38878766206134530,
36425050790100997,
42591086648130614,
39866540321640485,
40022534515032165,
41349446429857989,
52091987083934607,
39519790126876901,
37774661715127170,
39324490937047085,
38091810161478322,
38431135881963637,
56068240954263675,
43774213582166143,
51739000322568835,
41096789747263499,
55261313110346871,
39655649243632167,
37490159721304179,
40187812015904979,
56031787285107149,
41202746768181318,
39338439602133483,
41289226226339883,
55399598056411163,
38035090009250187,
55926326653807249,
46959119949920600,
51633852472477767,
37199349486696456,
37070747521898546,
42911320380176654,
47517699106369871,
38707045923952940,
44737823819602371,
41331271205671027,
41643609665683613,
40164208336331185,
40080395064191013,
37559901643710528,
36403707126421640,
38122999732107577,
44632795377183217,
47539653257205878,
49439591913259498,
47332758508511458,
37862499944497916,
40093255463303663,
43030798938650941,
44773136042371093,
36707267861498021,
40620495015868470,
36259806189209615,
55997002999136529]

def segment1_17 : List Nat := [
37225280993182198,
44913005963792897,
39182188545067147,
37033099938443305,
37278469965473832,
40726078419161591,
36330192083892278,
38878766206134530,
36425050790100997,
44842585814105142,
38196382096396326,
40303751256506471,
39639915843927162,
42626598528285055,
36718148380788788,
42538225247549817,
40251790168006905,
51284040770200035,
41349446429857989,
52091987083934607,
39519790126876901,
37913672626629506,
39324490937178122,
38091810161478322,
37897735350462717,
52673242381452405,
45195400895639813,
47376453318493077,
42945592917473381,
37947386976526449,
38272789531892232,
47344354587204707,
42206789694384214,
37384016133089361,
37103363516316164,
49452761305061739,
43611674223178878,
47413943845548103,
36056090144126984,
39658920582582526,
39283715239508206,
44737824811120653,
39240033277892907,
36225707634923981,
38042273929419252,
44669090551483025,
44445795299187841,
47447210841523051,
47239959693894787,
36964412716992533,
38122999731845319,
51497580697805297,
41050104753252565,
51335641606466409,
41753389332115574,
50686653098443198,
46171577490737623,
36631666720252825,
37330782372731086,
55943646016599141,
42228523313762370,
45837587080813007,
45146364612248069,
43844950439508832,
40831575478597686,
36312548391806990,
49243450394018053,
36559045214304695,
40902108609837341,
37297401757141050,
38984364365226061,
37549396016228405,
36469778928349949,
41859964663605797,
37033097984055861]

def segment1_18 : List Nat := [
38738621406300298,
42802235360697397,
43988308464764996,
46783810545998579,
38215614767340352,
44948912636729723,
37707863918663877,
44913007725199741,
40658780519418085,
42626599039941511,
36159769018906678,
45019977652529423,
36100575272112145,
54922985890392226,
36421752953082116,
48239642134719542,
41078794127390821,
49347362246701181,
36863370034128952,
47659905565352309,
36687422496123133,
50457252112445810,
41169461537513721,
37841849167564907,
36669564566149130,
51563454229655779,
39353781212755080,
36435049750915143,
37649468578592879,
51633850942274175,
38599377930402228,
51809549975390969,
36051837448095989,
49435309238227194,
41571951161008348,
46428934482033484,
45652109953149163,
36645746854748203,
42420097202420332,
51425937933361821,
48328166100752746,
46922263144721261,
37935189923672615,
50650450797758530,
46478720369924633,
51356101094260819,
40308964911950036,
49137598174120689,
39795921626810648,
41060448271327974,
48682512420303386,
37245466806653134,
44842594673494324,
47729955349621599,
37091880060909967,
36099409100445934,
50683819628626432,
51529956127729685,
39117106357446847,
55997002999136256,
36135235645190588,
40514821669812467,
36048510952552634,
55398927884622074,
44763996928301145,
55785913573198957,
37613082469536295,
55820642322507795,
37041249955579982,
54122433405410441,
40549988832492546,
38546567002798258,
37279441025503239,
36083721065445384,
54238380103696422]

def segment1_19 : List Nat := [
43672715384486081,
54344298552635419,
36194299748055366,
38935839149019178,
36028797250670866,
47376453318631681,
38546567002798258,
37279441025503239,
36083721065445384,
44948896270868518,
38812735324977402,
44842587852710009,
36777652187855057,
38967336333835326,
36030403597154367,
41042828951873793,
43842107169359903,
54963396998826038,
36213542181099623,
54133407537848595,
40717597461004297,
54202487657909312,
36135235647076545,
40514821669812467,
36048510952552634,
53147643467012346,
38675915783149703,
38792446011857084,
39609468859873502,
38582168268117059,
37560863661869125,
54168896064436360,
40429240323300489,
43964180528980431,
39955695521376568,
44913005964263927,
39566201472520392,
37877300091834530,
38689572628961353,
41060446882537981,
37774539811213346,
40796339606002175,
42767222976295334,
45054173083664409,
55139322882402316,
37121720166908079,
36982589764008123,
36135235647338718,
40514821669812467,
36048510952552634,
55398927884622074,
39433513302366411,
52971235902358479,
39449971967453379,
39160576290894859,
38018157190867387,
37912050203339879,
36205965642678707,
55171384666142995,
42099158622259269,
54133407776637019,
42627035383744624,
36777654661761983,
40198241257576747,
56489450050040849,
39248708231329897,
43841935236257854,
37842325816668214,
36064042120878086,
40374135989588223,
38351292007436289,
55329920767122509,
39425618114633878,
52971235902358479,
47121264640583875]

def segment1_20 : List Nat := [
39213730592787518,
41149360398254144,
38878766206868533,
36425050790100997,
44842585814105142,
38706769979930874,
43720054571571651,
37278470904977642,
44984518922412535,
38474875962181769,
44913007742033929,
40859063429363895,
39248708231329834,
36541178027825214,
40972468780855585,
56490940424562720,
44176126868578409,
38546567002798258,
37279441025503239,
36083721065445384,
43964180528980006,
36786876556659091,
53147647397464242,
39935611760416903,
55223620368344143,
43374069913102721,
39266309766297737,
40149124049567813,
37349792209230323,
36979403741771824,
44948896446822663,
36629388205222039,
45019256501133322,
38790838977327526,
56506258309126233,
39248708231329899,
36189334306936894,
55032545801384104,
39169681763971516,
36153171701149799,
36170145173338114,
36697326907033847,
41139903444183172,
39160576290894921,
38412100948621505,
55260364149234627,
37156252069153185,
54978081663887544,
47098063661160656,
43895485165167718,
37999905352843362,
52728931011441673,
39274599755553097,
54238380347043915,
44561241269627323,
54309883004545035,
36028797753878637,
39248709015433473,
39301409342308361,
55434885221087303,
36177910503258290,
40303750836916471,
36083721067063739,
53147644096458790,
39443210302548100,
55223619789536267,
41131880411449942,
55139327307156553,
43365383618544103,
39213734342111369,
41149360398254144,
55082925193083957,
41826301134252380,
37190810857325571,
43632470092806491]

def segment1_21 : List Nat := [
37921163942527067,
41289226310424586,
54344298552645659,
40658145158134086,
47135188044343296,
47535591797031093,
39111252098070974,
43857320519279758,
36030784827848879,
40940858589411773,
42248872471160832,
44949540448502007,
39009057646115653,
50735865271721105,
42433256999915689,
41361574497091626,
40690856298049799,
36487667646998544,
39916885818611937,
36435281414896062,
41042828951873749,
36594160874600895,
40549989500987669,
38441357542930785,
37033097984055321,
38738621406300298,
42802235360697397,
38218071442196548,
44948912636729723,
37707863918663877,
44913007725199741,
40658780519418085,
42626599039941511,
39637523061569838,
40567729190975871,
56648230649536693,
41580412287330451,
37814867853414421,
42309568721746039,
36243107496077488,
42538227449868789,
40416296488112166,
37774660104311092,
38195312296417572,
40866734965614695,
37438259282439319,
41060446609922403,
36627223549693080,
41686009022564362,
42892766887962970,
42389705220132939,
48715916364175726,
40514823183757319,
39373459855290423,
42397232015611943,
36591747149291794,
41042828918323477,
36383039207049245,
36205012136823067,
38957957089745286,
38124724311957575,
37876725016623418,
42309569703215463,
48610311181203724,
44829238678866758,
37598092170596862,
36345672873691556,
45054174685182457,
44829238680260646,
36029158232985765,
43894918083029024,
41113189089341719,
36277348047816717,
40620496127031565,
36629388204759060]

def segment1_22 : List Nat := [
45019256501133322,
37454821506308486,
40586094420576901,
36330157774031686,
37595850230216974,
36350671146076584,
47553476284267001,
53629557955420601,
36031017393267696,
41361574499154511,
40690856298049799,
36736453644396560,
36188466937790520,
44088346130999753,
53134338614660074,
36704516703338515,
36029159323505716,
43894918083029024,
41113189089341719,
36488317051078656,
39916885818611937,
36435281414896062,
41060446882537685,
38969709399396386,
40586092769001839,
50790797197137981,
40286115701198855,
36100041961971971,
37561533504948386,
38193247383562709,
42520786786855349,
37884526848591913,
43665193246435687,
37809370882486294,
38054175254411383,
44055137463511082,
41449073001198565,
36505598707308931,
36363821790599386,
40181129336232077,
53642994708797901,
37792392851438232,
40858303719707131,
36591747148657766,
40940857804781845,
36488676469434398,
39916885818611937,
36435281414896062,
41060446882537685,
40821286837964834,
42450043160060799,
40919754682341503,
37561215878555767,
39380770439248161,
51633851436482583,
37602086860081201,
51686275857648747,
36511037268597218,
50824126277120218,
36770796718755878,
40377100296781824,
50790797197137981,
56840371354732551,
36029158025015570,
43894952438597661,
40902108609837335,
41361574497433675,
40690856298049799,
45742819088279568,
40586094420576361,
39620034008705077,
47376454001952891,
56805814618312738,
37841947737867316,
40499299653845151]

def segment1_23 : List Nat := [
38915651376925299,
39054714049999689,
44948897017291213,
41012437475119634,
40778834399762473,
43488649064497159,
46708663205032009,
37282180220700828,
47553476275757559,
44972870695118888,
44790583939641850,
40377099220148482,
41361574497617920,
40690856298049799,
36083660956903440,
36134368380455163,
38953489775130862,
40726074075263047,
38790838977327121,
46708663004250201,
44688473588746258,
36680202487558783,
41361574497091688,
40690856298049799,
37914348253358096,
36188467030206723,
46498475617794133,
50911950737016873,
37827499744759846,
47223990491788402,
40377100296781824,
37966024863595338,
40586094420576627,
36052943875069955,
36667510220656894,
50863382299004062,
37316634540716538,
55141187095081555,
39987262217343030,
43876810475632707,
39776131125133527,
37542629277919243,
47235478541394685,
41102040786557427,
40859222614969463,
50878012828373002,
36508064212555851,
41165811867572846,
54976467448644405,
44464311321825284,
54202490535301895,
40048758554659258,
49809640951391245,
38270590945098054,
54134150533682275,
36407046656294917,
52709016761259058,
44282195797454870,
38193804632860775,
37014965403764815,
44842588549327733,
50900809715787882,
40022532912825012,
39353781212754766,
55398928090589255,
37637374406080702,
55926327668214647,
36910220820875329,
50879308784262010,
40859227073351715,
50806234823086118,
37841944249519156,
47217754711068678,
37868181666345460,
50843385010848508]

def segment1_24 : List Nat := [
56126341577298151,
47164970022084925,
40233570987565061,
36768132851111996,
55141187406407680,
40081659017713848,
42450043945303047,
36967754540206632,
49738491588745853,
44579510012122272,
36508064212555940,
40673230658329198,
38878770035374389,
43813417124383114,
54273856818866961,
41770578597144964,
56068242791629839,
37947719710419292,
41413058468621314,
38729666405441865,
38193804566505782,
42028738426423375,
56102393930081029,
40397606938480935,
27780800651365]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20 ++ segment1_21 ++ segment1_22 ++ segment1_23 ++ segment1_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 11 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
36257495613813584,
40761216427718929,
36488435896698895,
39916885818611937,
36435281414896062,
47235476326734037,
37912065185933356,
37281549046675715,
39811448416483419,
44140272753881095,
38351851552422109,
51774757108315213,
37795617951709276,
51563456939264507,
37182004702451966,
51686274755498881,
41014636896739548,
40726074048671785,
36506105396254755,
37753217831942354,
38774218087015176,
44842585588664377,
48740036653344808,
37893659346014482,
37921366202228863,
37138662164529194,
40377100003307703,
39424556339300352,
40514821669813199,
36048476584491186,
53147643467012346,
38675951082412167,
38792446011857084,
46567753699934272,
55434889499659189,
41139903444183172,
54134150273768521,
50885494717835707,
36508064212555851,
38007979043215845,
54309883004546057,
36028797195747437,
39319069421930753,
50948528209770559,
36153172624396342,
39424974437644510,
40514823775370191,
36083721065437190,
53147644096458790,
36794719091452076,
44948898376333490,
39468645768632472,
55329918108342429,
37244068866408512,
54978081739251856,
40146742964758932,
54993367058131443,
56932617647540303,
37864587453812843,
38844311869114505,
45054172613335113,
39252488101021714,
36029032508240383,
37355513670881584,
56970662594052096,
39723518140613709,
36770280173198163,
41376823512480518,
36031662467166250,
37917373872820528,
47157272208048128,
45652084837581645,
36770280172968660,
41376821959893387,
36034445648568362]

def segment2_1 : List Nat := [
54352768659413841,
57475707736590336,
40075647619433479,
37355512418024627,
56963503157324125,
36037641178893389,
47386074628217683,
57316038435051520,
37791980578669051,
41897234174532789,
48747948684958062,
36034325380092011,
54106470106749651,
51090655070820352,
41577596768486267,
50899623067016366,
48765542464847017,
36037727095537675,
41088012162980564,
57509148284592128,
37999907113534473,
37637004574608564,
57033868341239934,
40972468747305247,
57053907599800767,
57086928394184979,
50439224767283388,
39346410147386198,
36257495879694379,
40761216427718929,
57106477940754447,
39952430976258955,
36452858191079449,
55932887542839513,
37126773701572733,
39248708979306683,
39178013644270199,
37595687227334697,
38483362884765856,
40726077731342345,
40663316801808616,
52057877376138119,
39215198967986183,
38843590415229092,
37427839760437269,
51828284673327225,
36821297863958861,
36627232906598611,
38509458837706958,
55820642255542355,
37938451443845198,
36908978004937831,
44638549850093838,
38583873722477385,
40591401196830784,
57263485139728384,
37313932129468915,
47561978210675897,
57180150190841008,
47456470759217809,
36277348047816717,
40690856257562893,
36736453644396560,
36188466971832376,
38054226317043852,
46376722970479242,
37851195779399699,
40549988832489722,
51090831473883489,
39952430976258939,
36452858191079449,
55932887542839513,
37126773701572733,
39248708979306683,
36229982061963895]

def segment2_2 : List Nat := [
36153630465995117,
42714576122329345,
55785914701699143,
39672569973700719,
42520789878180207,
37632787089180721,
40286116137618295,
36118149535703299,
43665193246435488,
37809370882486294,
42309568696961143,
36847701565614136,
41449075215798626,
36821297419362634,
36627232906598611,
39741461830342746,
55890981127614531,
37199605345237100,
50720852899557426,
44650318064667113,
57245566865899665,
41361574497091705,
40591402035343623,
44387327430641679,
40726073939652649,
44852858940061703,
57350630093991936,
40591400907157542,
57302058571635895,
47235476924781053,
57333814028392451,
51710787768660694,
39811448521353260,
37279466225446919,
39372198342998237,
51598366458738711,
37584546050062427,
57368551949994867,
38544946524848135,
36985011358088382,
48800728179144882,
36030992557148214,
40314143596625085,
57456131595169792,
43830515718947853,
40314143588734153,
36030992557259105,
36037684153551105,
57500125330697410,
54106473321868293,
37955275375807687,
40437366200022220,
57596821188794371,
57614414450660362,
19241615385548]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → False :=
  checkLast_sound boundary2 11 segment2 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked2 a (checked1 a (checked0 a ha))
end PEqualNP.Outside.L_meta_139059.Certificate

namespace PEqualNP.Outside.L_meta_139059.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_139059.Certificate

def row (j : Fin 12) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[160,19,21,74,42,145,44,28,26,76,69,67] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) := C.size ≤ 4 ∧ ∀ j : Fin 12,
    eval3 C (row j) = false ∧ ∀ v : V, v ∉ row j → eval3 C (insert v (row j)) = true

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

theorem singleOff (x : Bool) (eq : x = false) : ((x == false) || false) = true := by simp [eq]

theorem andLeft (x y : Bool) : (((x && y) == false) || ((x == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andRight (x y : Bool) : (((x && y) == false) || ((y == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andIntro (x y : Bool) : (((x && y) == true) || ((x == false) || ((y == false) || false))) = true := by
  cases x <;> cases y <;> rfl

theorem rowDiffFour : ∀ i j, i ≠ j → ∃ v ∈ row i, v ∉ row j := by decide +kernel

theorem splitEdge (C : AndCountCircuit 8) (U : Finset V) (j : Fin 4) (w i : Nat) :
    (reach C U j && wire C w i (pick C U j)) =
      ((selected C U j false && wire C w i false) || (selected C U j true && wire C w i true)) := by
  cases eq : pick C U j <;> simp [selected,eq]
theorem reachForm0 (C : AndCountCircuit 8) (U : Finset V) : reach C U 0 = ((tap C 0) || ((selected C U 1 false && wire C 1 0 false) || ((selected C U 1 true && wire C 1 0 true) || ((selected C U 2 false && wire C 2 0 false) || ((selected C U 2 true && wire C 2 0 true) || ((selected C U 3 false && wire C 3 0 false) || ((selected C U 3 true && wire C 3 0 true) || false))))))) := by
  change ((tap C 0) || (reach C U 1 && wire C 1 0 (pick C U 1)) || (reach C U 2 && wire C 2 0 (pick C U 2)) || (reach C U 3 && wire C 3 0 (pick C U 3))) = _
  rw [splitEdge C U 1 1 0, splitEdge C U 2 2 0, splitEdge C U 3 3 0]
  simp [Bool.or_assoc]
theorem reachForm1 (C : AndCountCircuit 8) (U : Finset V) : reach C U 1 = ((tap C 1) || ((selected C U 2 false && wire C 2 1 false) || ((selected C U 2 true && wire C 2 1 true) || ((selected C U 3 false && wire C 3 1 false) || ((selected C U 3 true && wire C 3 1 true) || false))))) := by
  change ((tap C 1) || (reach C U 2 && wire C 2 1 (pick C U 2)) || (reach C U 3 && wire C 3 1 (pick C U 3))) = _
  rw [splitEdge C U 2 2 1, splitEdge C U 3 3 1]
  simp [Bool.or_assoc]
theorem reachForm2 (C : AndCountCircuit 8) (U : Finset V) : reach C U 2 = ((tap C 2) || ((selected C U 3 false && wire C 3 2 false) || ((selected C U 3 true && wire C 3 2 true) || false))) := by
  change ((tap C 2) || (reach C U 3 && wire C 3 2 (pick C U 3))) = _
  rw [splitEdge C U 3 3 2]
  simp [Bool.or_assoc]
theorem reachForm3 (C : AndCountCircuit 8) (U : Finset V) : reach C U 3 = ((tap C 3) || false) := by
  change ((tap C 3)) = _
  simp [Bool.or_assoc]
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
set_option maxHeartbeats 3000000 in
theorem fact0 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == false) || (((tap C 3) == true) || false)) = true := by
  rw [reachForm3]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact1 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == true) || (((tap C 3) == false) || false)) = true := by
  rw [reachForm3]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact2 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == false) || (((selected C U 3 false) == true) || (((selected C U 3 true) == true) || false))) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact3 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == true) || (((selected C U 3 false) == false) || false)) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact4 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((tap C 2) == true) || ((((selected C U 3 false) && (wire C 3 2 false)) == true) || ((((selected C U 3 true) && (wire C 3 2 true)) == true) || false)))) = true := by
  rw [reachForm2]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact5 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((tap C 2) == false) || false)) = true := by
  rw [reachForm2]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact6 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || ((((selected C U 3 false) && (wire C 3 2 false)) == false) || false)) = true := by
  rw [reachForm2]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact7 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((selected C U 2 false) == true) || (((selected C U 2 true) == true) || false))) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact8 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 false) == false) || false)) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact9 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((tap C 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == true) || ((((selected C U 3 false) && (wire C 3 1 false)) == true) || ((((selected C U 3 true) && (wire C 3 1 true)) == true) || false)))))) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || ((((selected C U 3 false) && (wire C 3 0 false)) == true) || ((((selected C U 3 true) && (wire C 3 0 true)) == true) || false)))))))) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

theorem fact13 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 3 false) && (bare C 3 false v)) == true) || ((((selected C U 3 true) && (bare C 3 true v)) == true) || ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all

theorem fact14 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 3 false) == false) || (((bare C 3 false v) == false) || false)) = true := by
  cases eq : selected C U 3 false <;> simp [eq]
  exact noSelectedVar C small U off 3 false v mem eq

theorem fact15 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact16 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact17 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

set_option maxHeartbeats 3000000 in
theorem fact18 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == true) || (((selected C U 3 true) == false) || false)) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 3 false) == false) || (((selected C U 3 true) == false) || false)) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact24 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact25 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 3 false) && (wire C 3 1 false)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact26 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 3 true) && (wire C 3 1 true)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact27 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact28 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact29 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact30 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact31 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact32 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 3 true) && (wire C 3 0 true)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact33 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact34 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact35 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

theorem fact36 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact37 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

theorem fact38 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 3 true) == false) || (((bare C 3 true v) == false) || false)) = true := by
  cases eq : selected C U 3 true <;> simp [eq]
  exact noSelectedVar C small U off 3 true v mem eq

theorem fact39 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

set_option maxHeartbeats 3000000 in
theorem fact40 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || ((((selected C U 3 true) && (wire C 3 2 true)) == false) || false)) = true := by
  rw [reachForm2]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact41 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact42 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact43 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 3 false) && (wire C 3 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (bare C 3 false 0) else (bare C 3 false 1))) else (if n < 52 then (bare C 3 false 2) else (if n < 53 then (bare C 3 false 3) else (bare C 3 false 4)))) else (if n < 57 then (if n < 55 then (bare C 3 false 5) else (if n < 56 then (bare C 3 false 6) else (bare C 3 false 7))) else (if n < 58 then (bare C 3 true 0) else (if n < 59 then (bare C 3 true 1) else (bare C 3 true 2))))) else (if n < 66 then (if n < 63 then (if n < 61 then (bare C 3 true 3) else (if n < 62 then (bare C 3 true 4) else (bare C 3 true 5))) else (if n < 64 then (bare C 3 true 6) else (if n < 65 then (bare C 3 true 7) else (wire C 1 0 false)))) else (if n < 69 then (if n < 67 then (wire C 1 0 true) else (if n < 68 then (wire C 2 0 false) else (wire C 2 1 false))) else (if n < 70 then (wire C 2 0 true) else (if n < 71 then (wire C 2 1 true) else (wire C 3 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (wire C 3 1 false) else (if n < 74 then (wire C 3 2 false) else (wire C 3 0 true))) else (if n < 76 then (wire C 3 1 true) else (if n < 77 then (wire C 3 2 true) else (tap C 0)))) else (if n < 81 then (if n < 79 then (tap C 1) else (if n < 80 then (tap C 2) else (tap C 3))) else (if n < 82 then (reach C (row 0) 3) else (if n < 83 then (selected C (row 0) 3 false) else (selected C (row 0) 3 true))))) else (if n < 90 then (if n < 87 then (if n < 85 then (reach C (row 0) 2) else (if n < 86 then ((selected C (row 0) 3 false) && (wire C 3 2 false)) else ((selected C (row 0) 3 true) && (wire C 3 2 true)))) else (if n < 88 then (selected C (row 0) 2 false) else (if n < 89 then (selected C (row 0) 2 true) else (reach C (row 0) 1)))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 2 false) && (wire C 2 1 false)) else (if n < 92 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else ((selected C (row 0) 3 false) && (wire C 3 1 false)))) else (if n < 94 then ((selected C (row 0) 3 true) && (wire C 3 1 true)) else (if n < 95 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (reach C (row 0) 0) else (if n < 98 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 100 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 101 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else ((selected C (row 0) 3 false) && (wire C 3 0 false))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 3 true) && (wire C 3 0 true)) else (if n < 104 then (selected C (row 0) 0 false) else (selected C (row 0) 0 true))) else (if n < 106 then ((selected C (row 0) 3 false) && (bare C 3 false 0)) else (if n < 107 then ((selected C (row 0) 3 true) && (bare C 3 true 0)) else ((selected C (row 0) 2 false) && (bare C 2 false 0)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 0) 2 true) && (bare C 2 true 0)) else (if n < 110 then ((selected C (row 0) 1 false) && (bare C 1 false 0)) else ((selected C (row 0) 1 true) && (bare C 1 true 0)))) else (if n < 112 then ((selected C (row 0) 0 false) && (bare C 0 false 0)) else (if n < 113 then ((selected C (row 0) 0 true) && (bare C 0 true 0)) else ((selected C (row 0) 3 false) && (bare C 3 false 1))))) else (if n < 117 then (if n < 115 then ((selected C (row 0) 3 true) && (bare C 3 true 1)) else (if n < 116 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 118 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 119 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 122 then ((selected C (row 0) 3 false) && (bare C 3 false 2)) else ((selected C (row 0) 3 true) && (bare C 3 true 2)))) else (if n < 124 then ((selected C (row 0) 2 false) && (bare C 2 false 2)) else (if n < 125 then ((selected C (row 0) 2 true) && (bare C 2 true 2)) else ((selected C (row 0) 1 false) && (bare C 1 false 2))))) else (if n < 129 then (if n < 127 then ((selected C (row 0) 1 true) && (bare C 1 true 2)) else (if n < 128 then ((selected C (row 0) 0 false) && (bare C 0 false 2)) else ((selected C (row 0) 0 true) && (bare C 0 true 2)))) else (if n < 130 then ((selected C (row 0) 3 false) && (bare C 3 false 3)) else (if n < 131 then ((selected C (row 0) 3 true) && (bare C 3 true 3)) else ((selected C (row 0) 2 false) && (bare C 2 false 3)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 0) 2 true) && (bare C 2 true 3)) else (if n < 134 then ((selected C (row 0) 1 false) && (bare C 1 false 3)) else ((selected C (row 0) 1 true) && (bare C 1 true 3)))) else (if n < 136 then ((selected C (row 0) 0 false) && (bare C 0 false 3)) else (if n < 137 then ((selected C (row 0) 0 true) && (bare C 0 true 3)) else ((selected C (row 0) 3 false) && (bare C 3 false 4))))) else (if n < 141 then (if n < 139 then ((selected C (row 0) 3 true) && (bare C 3 true 4)) else (if n < 140 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 142 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 143 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 146 then ((selected C (row 0) 3 false) && (bare C 3 false 6)) else ((selected C (row 0) 3 true) && (bare C 3 true 6)))) else (if n < 148 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else (if n < 149 then ((selected C (row 0) 2 true) && (bare C 2 true 6)) else ((selected C (row 0) 1 false) && (bare C 1 false 6))))) else (if n < 153 then (if n < 151 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else (if n < 152 then ((selected C (row 0) 0 false) && (bare C 0 false 6)) else ((selected C (row 0) 0 true) && (bare C 0 true 6)))) else (if n < 154 then (reach C (row 1) 3) else (if n < 155 then (selected C (row 1) 3 false) else (selected C (row 1) 3 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 1) 2) else (if n < 158 then ((selected C (row 1) 3 false) && (wire C 3 2 false)) else ((selected C (row 1) 3 true) && (wire C 3 2 true)))) else (if n < 160 then (selected C (row 1) 2 false) else (if n < 161 then (selected C (row 1) 2 true) else (reach C (row 1) 1)))) else (if n < 165 then (if n < 163 then ((selected C (row 1) 2 false) && (wire C 2 1 false)) else (if n < 164 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else ((selected C (row 1) 3 false) && (wire C 3 1 false)))) else (if n < 166 then ((selected C (row 1) 3 true) && (wire C 3 1 true)) else (if n < 167 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then (reach C (row 1) 0) else (if n < 170 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))) else (if n < 172 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 173 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else ((selected C (row 1) 3 false) && (wire C 3 0 false))))) else (if n < 177 then (if n < 175 then ((selected C (row 1) 3 true) && (wire C 3 0 true)) else (if n < 176 then (selected C (row 1) 0 false) else (selected C (row 1) 0 true))) else (if n < 178 then ((selected C (row 1) 3 false) && (bare C 3 false 2)) else (if n < 179 then ((selected C (row 1) 3 true) && (bare C 3 true 2)) else ((selected C (row 1) 2 false) && (bare C 2 false 2)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 1) 2 true) && (bare C 2 true 2)) else (if n < 182 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else ((selected C (row 1) 1 true) && (bare C 1 true 2)))) else (if n < 184 then ((selected C (row 1) 0 false) && (bare C 0 false 2)) else (if n < 185 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else ((selected C (row 1) 3 false) && (bare C 3 false 3))))) else (if n < 189 then (if n < 187 then ((selected C (row 1) 3 true) && (bare C 3 true 3)) else (if n < 188 then ((selected C (row 1) 2 false) && (bare C 2 false 3)) else ((selected C (row 1) 2 true) && (bare C 2 true 3)))) else (if n < 190 then ((selected C (row 1) 1 false) && (bare C 1 false 3)) else (if n < 191 then ((selected C (row 1) 1 true) && (bare C 1 true 3)) else ((selected C (row 1) 0 false) && (bare C 0 false 3)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 1) 0 true) && (bare C 0 true 3)) else (if n < 194 then ((selected C (row 1) 3 false) && (bare C 3 false 5)) else ((selected C (row 1) 3 true) && (bare C 3 true 5)))) else (if n < 196 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else (if n < 197 then ((selected C (row 1) 2 true) && (bare C 2 true 5)) else ((selected C (row 1) 1 false) && (bare C 1 false 5))))) else (if n < 201 then (if n < 199 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else (if n < 200 then ((selected C (row 1) 0 false) && (bare C 0 false 5)) else ((selected C (row 1) 0 true) && (bare C 0 true 5)))) else (if n < 202 then ((selected C (row 1) 3 false) && (bare C 3 false 6)) else (if n < 203 then ((selected C (row 1) 3 true) && (bare C 3 true 6)) else ((selected C (row 1) 2 false) && (bare C 2 false 6)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 1) 2 true) && (bare C 2 true 6)) else (if n < 206 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else ((selected C (row 1) 1 true) && (bare C 1 true 6)))) else (if n < 208 then ((selected C (row 1) 0 false) && (bare C 0 false 6)) else (if n < 209 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else ((selected C (row 1) 3 false) && (bare C 3 false 7))))) else (if n < 213 then (if n < 211 then ((selected C (row 1) 3 true) && (bare C 3 true 7)) else (if n < 212 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))) else (if n < 214 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 215 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 218 then (reach C (row 2) 3) else (selected C (row 2) 3 false))) else (if n < 220 then (selected C (row 2) 3 true) else (if n < 221 then (reach C (row 2) 2) else ((selected C (row 2) 3 false) && (wire C 3 2 false))))) else (if n < 225 then (if n < 223 then ((selected C (row 2) 3 true) && (wire C 3 2 true)) else (if n < 224 then (selected C (row 2) 2 false) else (selected C (row 2) 2 true))) else (if n < 226 then (reach C (row 2) 1) else (if n < 227 then ((selected C (row 2) 2 false) && (wire C 2 1 false)) else ((selected C (row 2) 2 true) && (wire C 2 1 true)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 2) 3 false) && (wire C 3 1 false)) else (if n < 230 then ((selected C (row 2) 3 true) && (wire C 3 1 true)) else (selected C (row 2) 1 false))) else (if n < 232 then (selected C (row 2) 1 true) else (if n < 233 then (reach C (row 2) 0) else ((selected C (row 2) 1 false) && (wire C 1 0 false))))) else (if n < 237 then (if n < 235 then ((selected C (row 2) 1 true) && (wire C 1 0 true)) else (if n < 236 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else ((selected C (row 2) 2 true) && (wire C 2 0 true)))) else (if n < 238 then ((selected C (row 2) 3 false) && (wire C 3 0 false)) else (if n < 239 then ((selected C (row 2) 3 true) && (wire C 3 0 true)) else (selected C (row 2) 0 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 2) 0 true) else (if n < 242 then ((selected C (row 2) 3 false) && (bare C 3 false 1)) else ((selected C (row 2) 3 true) && (bare C 3 true 1)))) else (if n < 244 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else (if n < 245 then ((selected C (row 2) 2 true) && (bare C 2 true 1)) else ((selected C (row 2) 1 false) && (bare C 1 false 1))))) else (if n < 249 then (if n < 247 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else (if n < 248 then ((selected C (row 2) 0 false) && (bare C 0 false 1)) else ((selected C (row 2) 0 true) && (bare C 0 true 1)))) else (if n < 250 then ((selected C (row 2) 3 false) && (bare C 3 false 3)) else (if n < 251 then ((selected C (row 2) 3 true) && (bare C 3 true 3)) else ((selected C (row 2) 2 false) && (bare C 2 false 3)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((selected C (row 2) 2 true) && (bare C 2 true 3)) else (if n < 254 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else ((selected C (row 2) 1 true) && (bare C 1 true 3)))) else (if n < 256 then ((selected C (row 2) 0 false) && (bare C 0 false 3)) else (if n < 257 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else ((selected C (row 2) 3 false) && (bare C 3 false 5))))) else (if n < 261 then (if n < 259 then ((selected C (row 2) 3 true) && (bare C 3 true 5)) else (if n < 260 then ((selected C (row 2) 2 false) && (bare C 2 false 5)) else ((selected C (row 2) 2 true) && (bare C 2 true 5)))) else (if n < 262 then ((selected C (row 2) 1 false) && (bare C 1 false 5)) else (if n < 263 then ((selected C (row 2) 1 true) && (bare C 1 true 5)) else ((selected C (row 2) 0 false) && (bare C 0 false 5)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 2) 0 true) && (bare C 0 true 5)) else (if n < 266 then ((selected C (row 2) 3 false) && (bare C 3 false 6)) else ((selected C (row 2) 3 true) && (bare C 3 true 6)))) else (if n < 268 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else (if n < 269 then ((selected C (row 2) 2 true) && (bare C 2 true 6)) else ((selected C (row 2) 1 false) && (bare C 1 false 6))))) else (if n < 273 then (if n < 271 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else (if n < 272 then ((selected C (row 2) 0 false) && (bare C 0 false 6)) else ((selected C (row 2) 0 true) && (bare C 0 true 6)))) else (if n < 274 then ((selected C (row 2) 3 false) && (bare C 3 false 7)) else (if n < 275 then ((selected C (row 2) 3 true) && (bare C 3 true 7)) else ((selected C (row 2) 2 false) && (bare C 2 false 7)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 2) 2 true) && (bare C 2 true 7)) else (if n < 278 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else ((selected C (row 2) 1 true) && (bare C 1 true 7)))) else (if n < 280 then ((selected C (row 2) 0 false) && (bare C 0 false 7)) else (if n < 281 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (reach C (row 3) 3)))) else (if n < 285 then (if n < 283 then (selected C (row 3) 3 false) else (if n < 284 then (selected C (row 3) 3 true) else (reach C (row 3) 2))) else (if n < 286 then ((selected C (row 3) 3 false) && (wire C 3 2 false)) else (if n < 287 then ((selected C (row 3) 3 true) && (wire C 3 2 true)) else (selected C (row 3) 2 false))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then (selected C (row 3) 2 true) else (if n < 290 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false)))) else (if n < 292 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 293 then ((selected C (row 3) 3 false) && (wire C 3 1 false)) else ((selected C (row 3) 3 true) && (wire C 3 1 true))))) else (if n < 297 then (if n < 295 then (selected C (row 3) 1 false) else (if n < 296 then (selected C (row 3) 1 true) else (reach C (row 3) 0))) else (if n < 298 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else (if n < 299 then ((selected C (row 3) 1 true) && (wire C 1 0 true)) else ((selected C (row 3) 2 false) && (wire C 2 0 false)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (if n < 302 then ((selected C (row 3) 3 false) && (wire C 3 0 false)) else ((selected C (row 3) 3 true) && (wire C 3 0 true)))) else (if n < 304 then (selected C (row 3) 0 false) else (if n < 305 then (selected C (row 3) 0 true) else ((selected C (row 3) 3 false) && (bare C 3 false 0))))) else (if n < 309 then (if n < 307 then ((selected C (row 3) 3 true) && (bare C 3 true 0)) else (if n < 308 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0)))) else (if n < 310 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 311 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 314 then ((selected C (row 3) 3 false) && (bare C 3 false 2)) else ((selected C (row 3) 3 true) && (bare C 3 true 2)))) else (if n < 316 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else (if n < 317 then ((selected C (row 3) 2 true) && (bare C 2 true 2)) else ((selected C (row 3) 1 false) && (bare C 1 false 2))))) else (if n < 321 then (if n < 319 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else (if n < 320 then ((selected C (row 3) 0 false) && (bare C 0 false 2)) else ((selected C (row 3) 0 true) && (bare C 0 true 2)))) else (if n < 322 then ((selected C (row 3) 3 false) && (bare C 3 false 4)) else (if n < 323 then ((selected C (row 3) 3 true) && (bare C 3 true 4)) else ((selected C (row 3) 2 false) && (bare C 2 false 4)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((selected C (row 3) 2 true) && (bare C 2 true 4)) else (if n < 326 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else ((selected C (row 3) 1 true) && (bare C 1 true 4)))) else (if n < 328 then ((selected C (row 3) 0 false) && (bare C 0 false 4)) else (if n < 329 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else ((selected C (row 3) 3 false) && (bare C 3 false 5))))) else (if n < 333 then (if n < 331 then ((selected C (row 3) 3 true) && (bare C 3 true 5)) else (if n < 332 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))) else (if n < 334 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 335 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))))))
def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 338 then ((selected C (row 3) 3 false) && (bare C 3 false 7)) else ((selected C (row 3) 3 true) && (bare C 3 true 7)))) else (if n < 340 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else (if n < 341 then ((selected C (row 3) 2 true) && (bare C 2 true 7)) else ((selected C (row 3) 1 false) && (bare C 1 false 7))))) else (if n < 345 then (if n < 343 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else (if n < 344 then ((selected C (row 3) 0 false) && (bare C 0 false 7)) else ((selected C (row 3) 0 true) && (bare C 0 true 7)))) else (if n < 346 then (reach C (row 4) 3) else (if n < 347 then (selected C (row 4) 3 false) else (selected C (row 4) 3 true))))) else (if n < 354 then (if n < 351 then (if n < 349 then (reach C (row 4) 2) else (if n < 350 then ((selected C (row 4) 3 false) && (wire C 3 2 false)) else ((selected C (row 4) 3 true) && (wire C 3 2 true)))) else (if n < 352 then (selected C (row 4) 2 false) else (if n < 353 then (selected C (row 4) 2 true) else (reach C (row 4) 1)))) else (if n < 357 then (if n < 355 then ((selected C (row 4) 2 false) && (wire C 2 1 false)) else (if n < 356 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else ((selected C (row 4) 3 false) && (wire C 3 1 false)))) else (if n < 358 then ((selected C (row 4) 3 true) && (wire C 3 1 true)) else (if n < 359 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true))))))
def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then (reach C (row 4) 0) else (if n < 362 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 364 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 365 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else ((selected C (row 4) 3 false) && (wire C 3 0 false))))) else (if n < 369 then (if n < 367 then ((selected C (row 4) 3 true) && (wire C 3 0 true)) else (if n < 368 then (selected C (row 4) 0 false) else (selected C (row 4) 0 true))) else (if n < 370 then ((selected C (row 4) 3 false) && (bare C 3 false 0)) else (if n < 371 then ((selected C (row 4) 3 true) && (bare C 3 true 0)) else ((selected C (row 4) 2 false) && (bare C 2 false 0)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((selected C (row 4) 2 true) && (bare C 2 true 0)) else (if n < 374 then ((selected C (row 4) 1 false) && (bare C 1 false 0)) else ((selected C (row 4) 1 true) && (bare C 1 true 0)))) else (if n < 376 then ((selected C (row 4) 0 false) && (bare C 0 false 0)) else (if n < 377 then ((selected C (row 4) 0 true) && (bare C 0 true 0)) else ((selected C (row 4) 3 false) && (bare C 3 false 2))))) else (if n < 381 then (if n < 379 then ((selected C (row 4) 3 true) && (bare C 3 true 2)) else (if n < 380 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 382 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 383 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2)))))))
def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 386 then ((selected C (row 4) 3 false) && (bare C 3 false 4)) else ((selected C (row 4) 3 true) && (bare C 3 true 4)))) else (if n < 388 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else (if n < 389 then ((selected C (row 4) 2 true) && (bare C 2 true 4)) else ((selected C (row 4) 1 false) && (bare C 1 false 4))))) else (if n < 393 then (if n < 391 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else (if n < 392 then ((selected C (row 4) 0 false) && (bare C 0 false 4)) else ((selected C (row 4) 0 true) && (bare C 0 true 4)))) else (if n < 394 then ((selected C (row 4) 3 false) && (bare C 3 false 6)) else (if n < 395 then ((selected C (row 4) 3 true) && (bare C 3 true 6)) else ((selected C (row 4) 2 false) && (bare C 2 false 6)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((selected C (row 4) 2 true) && (bare C 2 true 6)) else (if n < 398 then ((selected C (row 4) 1 false) && (bare C 1 false 6)) else ((selected C (row 4) 1 true) && (bare C 1 true 6)))) else (if n < 400 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else (if n < 401 then ((selected C (row 4) 0 true) && (bare C 0 true 6)) else ((selected C (row 4) 3 false) && (bare C 3 false 7))))) else (if n < 405 then (if n < 403 then ((selected C (row 4) 3 true) && (bare C 3 true 7)) else (if n < 404 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 406 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 407 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7)))))))
def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 410 then (reach C (row 5) 3) else (selected C (row 5) 3 false))) else (if n < 412 then (selected C (row 5) 3 true) else (if n < 413 then (reach C (row 5) 2) else ((selected C (row 5) 3 false) && (wire C 3 2 false))))) else (if n < 417 then (if n < 415 then ((selected C (row 5) 3 true) && (wire C 3 2 true)) else (if n < 416 then (selected C (row 5) 2 false) else (selected C (row 5) 2 true))) else (if n < 418 then (reach C (row 5) 1) else (if n < 419 then ((selected C (row 5) 2 false) && (wire C 2 1 false)) else ((selected C (row 5) 2 true) && (wire C 2 1 true)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((selected C (row 5) 3 false) && (wire C 3 1 false)) else (if n < 422 then ((selected C (row 5) 3 true) && (wire C 3 1 true)) else (selected C (row 5) 1 false))) else (if n < 424 then (selected C (row 5) 1 true) else (if n < 425 then (reach C (row 5) 0) else ((selected C (row 5) 1 false) && (wire C 1 0 false))))) else (if n < 429 then (if n < 427 then ((selected C (row 5) 1 true) && (wire C 1 0 true)) else (if n < 428 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else ((selected C (row 5) 2 true) && (wire C 2 0 true)))) else (if n < 430 then ((selected C (row 5) 3 false) && (wire C 3 0 false)) else (if n < 431 then ((selected C (row 5) 3 true) && (wire C 3 0 true)) else (selected C (row 5) 0 false))))))
def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then (selected C (row 5) 0 true) else (if n < 434 then ((selected C (row 5) 3 false) && (bare C 3 false 1)) else ((selected C (row 5) 3 true) && (bare C 3 true 1)))) else (if n < 436 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else (if n < 437 then ((selected C (row 5) 2 true) && (bare C 2 true 1)) else ((selected C (row 5) 1 false) && (bare C 1 false 1))))) else (if n < 441 then (if n < 439 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else (if n < 440 then ((selected C (row 5) 0 false) && (bare C 0 false 1)) else ((selected C (row 5) 0 true) && (bare C 0 true 1)))) else (if n < 442 then ((selected C (row 5) 3 false) && (bare C 3 false 2)) else (if n < 443 then ((selected C (row 5) 3 true) && (bare C 3 true 2)) else ((selected C (row 5) 2 false) && (bare C 2 false 2)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((selected C (row 5) 2 true) && (bare C 2 true 2)) else (if n < 446 then ((selected C (row 5) 1 false) && (bare C 1 false 2)) else ((selected C (row 5) 1 true) && (bare C 1 true 2)))) else (if n < 448 then ((selected C (row 5) 0 false) && (bare C 0 false 2)) else (if n < 449 then ((selected C (row 5) 0 true) && (bare C 0 true 2)) else ((selected C (row 5) 3 false) && (bare C 3 false 3))))) else (if n < 453 then (if n < 451 then ((selected C (row 5) 3 true) && (bare C 3 true 3)) else (if n < 452 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else ((selected C (row 5) 2 true) && (bare C 2 true 3)))) else (if n < 454 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else (if n < 455 then ((selected C (row 5) 1 true) && (bare C 1 true 3)) else ((selected C (row 5) 0 false) && (bare C 0 false 3)))))))
def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else (if n < 458 then ((selected C (row 5) 3 false) && (bare C 3 false 5)) else ((selected C (row 5) 3 true) && (bare C 3 true 5)))) else (if n < 460 then ((selected C (row 5) 2 false) && (bare C 2 false 5)) else (if n < 461 then ((selected C (row 5) 2 true) && (bare C 2 true 5)) else ((selected C (row 5) 1 false) && (bare C 1 false 5))))) else (if n < 465 then (if n < 463 then ((selected C (row 5) 1 true) && (bare C 1 true 5)) else (if n < 464 then ((selected C (row 5) 0 false) && (bare C 0 false 5)) else ((selected C (row 5) 0 true) && (bare C 0 true 5)))) else (if n < 466 then ((selected C (row 5) 3 false) && (bare C 3 false 6)) else (if n < 467 then ((selected C (row 5) 3 true) && (bare C 3 true 6)) else ((selected C (row 5) 2 false) && (bare C 2 false 6)))))) else (if n < 474 then (if n < 471 then (if n < 469 then ((selected C (row 5) 2 true) && (bare C 2 true 6)) else (if n < 470 then ((selected C (row 5) 1 false) && (bare C 1 false 6)) else ((selected C (row 5) 1 true) && (bare C 1 true 6)))) else (if n < 472 then ((selected C (row 5) 0 false) && (bare C 0 false 6)) else (if n < 473 then ((selected C (row 5) 0 true) && (bare C 0 true 6)) else (reach C (row 6) 3)))) else (if n < 477 then (if n < 475 then (selected C (row 6) 3 false) else (if n < 476 then (selected C (row 6) 3 true) else (reach C (row 6) 2))) else (if n < 478 then ((selected C (row 6) 3 false) && (wire C 3 2 false)) else (if n < 479 then ((selected C (row 6) 3 true) && (wire C 3 2 true)) else (selected C (row 6) 2 false))))))
def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then (selected C (row 6) 2 true) else (if n < 482 then (reach C (row 6) 1) else ((selected C (row 6) 2 false) && (wire C 2 1 false)))) else (if n < 484 then ((selected C (row 6) 2 true) && (wire C 2 1 true)) else (if n < 485 then ((selected C (row 6) 3 false) && (wire C 3 1 false)) else ((selected C (row 6) 3 true) && (wire C 3 1 true))))) else (if n < 489 then (if n < 487 then (selected C (row 6) 1 false) else (if n < 488 then (selected C (row 6) 1 true) else (reach C (row 6) 0))) else (if n < 490 then ((selected C (row 6) 1 false) && (wire C 1 0 false)) else (if n < 491 then ((selected C (row 6) 1 true) && (wire C 1 0 true)) else ((selected C (row 6) 2 false) && (wire C 2 0 false)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((selected C (row 6) 2 true) && (wire C 2 0 true)) else (if n < 494 then ((selected C (row 6) 3 false) && (wire C 3 0 false)) else ((selected C (row 6) 3 true) && (wire C 3 0 true)))) else (if n < 496 then (selected C (row 6) 0 false) else (if n < 497 then (selected C (row 6) 0 true) else ((selected C (row 6) 3 false) && (bare C 3 false 0))))) else (if n < 501 then (if n < 499 then ((selected C (row 6) 3 true) && (bare C 3 true 0)) else (if n < 500 then ((selected C (row 6) 2 false) && (bare C 2 false 0)) else ((selected C (row 6) 2 true) && (bare C 2 true 0)))) else (if n < 502 then ((selected C (row 6) 1 false) && (bare C 1 false 0)) else (if n < 503 then ((selected C (row 6) 1 true) && (bare C 1 true 0)) else ((selected C (row 6) 0 false) && (bare C 0 false 0)))))))
def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((selected C (row 6) 0 true) && (bare C 0 true 0)) else (if n < 506 then ((selected C (row 6) 3 false) && (bare C 3 false 1)) else ((selected C (row 6) 3 true) && (bare C 3 true 1)))) else (if n < 508 then ((selected C (row 6) 2 false) && (bare C 2 false 1)) else (if n < 509 then ((selected C (row 6) 2 true) && (bare C 2 true 1)) else ((selected C (row 6) 1 false) && (bare C 1 false 1))))) else (if n < 513 then (if n < 511 then ((selected C (row 6) 1 true) && (bare C 1 true 1)) else (if n < 512 then ((selected C (row 6) 0 false) && (bare C 0 false 1)) else ((selected C (row 6) 0 true) && (bare C 0 true 1)))) else (if n < 514 then ((selected C (row 6) 3 false) && (bare C 3 false 4)) else (if n < 515 then ((selected C (row 6) 3 true) && (bare C 3 true 4)) else ((selected C (row 6) 2 false) && (bare C 2 false 4)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((selected C (row 6) 2 true) && (bare C 2 true 4)) else (if n < 518 then ((selected C (row 6) 1 false) && (bare C 1 false 4)) else ((selected C (row 6) 1 true) && (bare C 1 true 4)))) else (if n < 520 then ((selected C (row 6) 0 false) && (bare C 0 false 4)) else (if n < 521 then ((selected C (row 6) 0 true) && (bare C 0 true 4)) else ((selected C (row 6) 3 false) && (bare C 3 false 6))))) else (if n < 525 then (if n < 523 then ((selected C (row 6) 3 true) && (bare C 3 true 6)) else (if n < 524 then ((selected C (row 6) 2 false) && (bare C 2 false 6)) else ((selected C (row 6) 2 true) && (bare C 2 true 6)))) else (if n < 526 then ((selected C (row 6) 1 false) && (bare C 1 false 6)) else (if n < 527 then ((selected C (row 6) 1 true) && (bare C 1 true 6)) else ((selected C (row 6) 0 false) && (bare C 0 false 6)))))))
def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((selected C (row 6) 0 true) && (bare C 0 true 6)) else (if n < 530 then ((selected C (row 6) 3 false) && (bare C 3 false 7)) else ((selected C (row 6) 3 true) && (bare C 3 true 7)))) else (if n < 532 then ((selected C (row 6) 2 false) && (bare C 2 false 7)) else (if n < 533 then ((selected C (row 6) 2 true) && (bare C 2 true 7)) else ((selected C (row 6) 1 false) && (bare C 1 false 7))))) else (if n < 537 then (if n < 535 then ((selected C (row 6) 1 true) && (bare C 1 true 7)) else (if n < 536 then ((selected C (row 6) 0 false) && (bare C 0 false 7)) else ((selected C (row 6) 0 true) && (bare C 0 true 7)))) else (if n < 538 then (reach C (row 7) 3) else (if n < 539 then (selected C (row 7) 3 false) else (selected C (row 7) 3 true))))) else (if n < 546 then (if n < 543 then (if n < 541 then (reach C (row 7) 2) else (if n < 542 then ((selected C (row 7) 3 false) && (wire C 3 2 false)) else ((selected C (row 7) 3 true) && (wire C 3 2 true)))) else (if n < 544 then (selected C (row 7) 2 false) else (if n < 545 then (selected C (row 7) 2 true) else (reach C (row 7) 1)))) else (if n < 549 then (if n < 547 then ((selected C (row 7) 2 false) && (wire C 2 1 false)) else (if n < 548 then ((selected C (row 7) 2 true) && (wire C 2 1 true)) else ((selected C (row 7) 3 false) && (wire C 3 1 false)))) else (if n < 550 then ((selected C (row 7) 3 true) && (wire C 3 1 true)) else (if n < 551 then (selected C (row 7) 1 false) else (selected C (row 7) 1 true))))))
def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then (reach C (row 7) 0) else (if n < 554 then ((selected C (row 7) 1 false) && (wire C 1 0 false)) else ((selected C (row 7) 1 true) && (wire C 1 0 true)))) else (if n < 556 then ((selected C (row 7) 2 false) && (wire C 2 0 false)) else (if n < 557 then ((selected C (row 7) 2 true) && (wire C 2 0 true)) else ((selected C (row 7) 3 false) && (wire C 3 0 false))))) else (if n < 561 then (if n < 559 then ((selected C (row 7) 3 true) && (wire C 3 0 true)) else (if n < 560 then (selected C (row 7) 0 false) else (selected C (row 7) 0 true))) else (if n < 562 then ((selected C (row 7) 3 false) && (bare C 3 false 0)) else (if n < 563 then ((selected C (row 7) 3 true) && (bare C 3 true 0)) else ((selected C (row 7) 2 false) && (bare C 2 false 0)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((selected C (row 7) 2 true) && (bare C 2 true 0)) else (if n < 566 then ((selected C (row 7) 1 false) && (bare C 1 false 0)) else ((selected C (row 7) 1 true) && (bare C 1 true 0)))) else (if n < 568 then ((selected C (row 7) 0 false) && (bare C 0 false 0)) else (if n < 569 then ((selected C (row 7) 0 true) && (bare C 0 true 0)) else ((selected C (row 7) 3 false) && (bare C 3 false 1))))) else (if n < 573 then (if n < 571 then ((selected C (row 7) 3 true) && (bare C 3 true 1)) else (if n < 572 then ((selected C (row 7) 2 false) && (bare C 2 false 1)) else ((selected C (row 7) 2 true) && (bare C 2 true 1)))) else (if n < 574 then ((selected C (row 7) 1 false) && (bare C 1 false 1)) else (if n < 575 then ((selected C (row 7) 1 true) && (bare C 1 true 1)) else ((selected C (row 7) 0 false) && (bare C 0 false 1)))))))
def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 588 then (if n < 582 then (if n < 579 then (if n < 577 then ((selected C (row 7) 0 true) && (bare C 0 true 1)) else (if n < 578 then ((selected C (row 7) 3 false) && (bare C 3 false 5)) else ((selected C (row 7) 3 true) && (bare C 3 true 5)))) else (if n < 580 then ((selected C (row 7) 2 false) && (bare C 2 false 5)) else (if n < 581 then ((selected C (row 7) 2 true) && (bare C 2 true 5)) else ((selected C (row 7) 1 false) && (bare C 1 false 5))))) else (if n < 585 then (if n < 583 then ((selected C (row 7) 1 true) && (bare C 1 true 5)) else (if n < 584 then ((selected C (row 7) 0 false) && (bare C 0 false 5)) else ((selected C (row 7) 0 true) && (bare C 0 true 5)))) else (if n < 586 then ((selected C (row 7) 3 false) && (bare C 3 false 6)) else (if n < 587 then ((selected C (row 7) 3 true) && (bare C 3 true 6)) else ((selected C (row 7) 2 false) && (bare C 2 false 6)))))) else (if n < 594 then (if n < 591 then (if n < 589 then ((selected C (row 7) 2 true) && (bare C 2 true 6)) else (if n < 590 then ((selected C (row 7) 1 false) && (bare C 1 false 6)) else ((selected C (row 7) 1 true) && (bare C 1 true 6)))) else (if n < 592 then ((selected C (row 7) 0 false) && (bare C 0 false 6)) else (if n < 593 then ((selected C (row 7) 0 true) && (bare C 0 true 6)) else ((selected C (row 7) 3 false) && (bare C 3 false 7))))) else (if n < 597 then (if n < 595 then ((selected C (row 7) 3 true) && (bare C 3 true 7)) else (if n < 596 then ((selected C (row 7) 2 false) && (bare C 2 false 7)) else ((selected C (row 7) 2 true) && (bare C 2 true 7)))) else (if n < 598 then ((selected C (row 7) 1 false) && (bare C 1 false 7)) else (if n < 599 then ((selected C (row 7) 1 true) && (bare C 1 true 7)) else ((selected C (row 7) 0 false) && (bare C 0 false 7)))))))
def part25 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  ((selected C (row 7) 0 true) && (bare C 0 true 7))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else if n < 600 then part24 C n else part25 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact0 C (row 0)),
    toClause (fact1 C (row 0)),
    toClause (fact2 C (row 0)),
    toClause (fact3 C (row 0)),
    toClause (singleOff _ (hc 3)),
    toClause (andLeft (selected C (row 0) 3 false) (wire C 3 2 false)),
    toClause (andRight (selected C (row 0) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 0) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 0) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 0)),
    toClause (fact5 C (row 0)),
    toClause (fact6 C (row 0)),
    toClause (fact7 C (row 0)),
    toClause (fact8 C (row 0)),
    toClause (singleOff _ (hc 2)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 1 false))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 0) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 0) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 0) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 0)),
    toClause (fact10 C (row 0)),
    toClause (singleOff _ (hc 1)),
    toClause (andLeft (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 0) 3 false) (wire C 3 0 false)),
    toClause (andLeft (selected C (row 0) 3 true) (wire C 3 0 true))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (singleOff _ (hc 0)),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 0)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 0)),
    toClause (fact13 C (row 0) 0 h.1 (h.2 0).1 ((h.2 0).2 0 (by decide)))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (fact13 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 2))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 2)),
    toClause (fact13 C (row 0) 2 h.1 (h.2 0).1 ((h.2 0).2 2 (by decide))),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 3)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 3)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andIntro (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 3))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 3)),
    toClause (fact13 C (row 0) 3 h.1 (h.2 0).1 ((h.2 0).2 3 (by decide))),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 4)),
    toClause (andIntro (selected C (row 0) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact13 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (fact14 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 7 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 7 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 7 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 7 h.1 (h.2 0).1 (by decide)),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (andRight (selected C (row 1) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 1) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 1) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 1) 3 true) (wire C 3 1 true)),
    toClause (fact22 C (row 1))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact23 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (fact26 C (row 1)),
    toClause (fact27 C (row 1)),
    toClause (fact28 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 3 false) (wire C 3 0 false)),
    toClause (andRight (selected C (row 1) 3 true) (wire C 3 0 true)),
    toClause (andIntro (selected C (row 1) 3 true) (wire C 3 0 true))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 1)),
    toClause (fact29 C (row 1)),
    toClause (fact30 C (row 1)),
    toClause (fact31 C (row 1)),
    toClause (fact32 C (row 1)),
    toClause (fact33 C (row 1)),
    toClause (fact34 C (row 1)),
    toClause (fact35 C (row 1)),
    toClause (fact14 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact36 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact38 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact39 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact36 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 1) 3 true) (bare C 3 true 2)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (fact13 C (row 1) 2 h.1 (h.2 1).1 ((h.2 1).2 2 (by decide))),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 3)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 3))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (fact13 C (row 1) 3 h.1 (h.2 1).1 ((h.2 1).2 3 (by decide))),
    toClause (fact14 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact39 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact13 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 6)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 6)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact13 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide)))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 7)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 7)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact13 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (andIntro (selected C (row 2) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 2) 3 true) (wire C 3 2 true))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 2)),
    toClause (fact6 C (row 2)),
    toClause (fact40 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 2) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 2) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 2) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 2) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (fact23 C (row 2))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact27 C (row 2)),
    toClause (fact41 C (row 2)),
    toClause (fact28 C (row 2)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 2) 3 false) (wire C 3 0 false)),
    toClause (andIntro (selected C (row 2) 3 true) (wire C 3 0 true)),
    toClause (fact42 C (row 2)),
    toClause (fact31 C (row 2)),
    toClause (fact43 C (row 2)),
    toClause (fact32 C (row 2)),
    toClause (fact33 C (row 2)),
    toClause (fact14 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact38 C (row 2) 0 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact39 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact36 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact37 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact13 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact14 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact39 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact36 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact37 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 3))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (fact13 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (fact14 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact38 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 4 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact39 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact36 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact37 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 5)),
    toClause (andLeft (selected C (row 2) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 5))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 5)),
    toClause (fact13 C (row 2) 5 h.1 (h.2 2).1 ((h.2 2).2 5 (by decide))),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 7)),
    toClause (andLeft (selected C (row 2) 3 true) (bare C 3 true 7)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact13 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact18 C (row 3))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact19 C (row 3)),
    toClause (andIntro (selected C (row 3) 3 false) (wire C 3 2 false)),
    toClause (fact5 C (row 3)),
    toClause (fact6 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 3) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 3)),
    toClause (fact23 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (fact27 C (row 3))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact10 C (row 3)),
    toClause (fact28 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andLeft (selected C (row 3) 3 false) (wire C 3 0 false)),
    toClause (andRight (selected C (row 3) 3 true) (wire C 3 0 true)),
    toClause (fact11 C (row 3)),
    toClause (fact34 C (row 3)),
    toClause (fact35 C (row 3)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact13 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact14 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact38 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact39 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 1 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact36 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact37 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact13 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide)))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact38 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact39 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact36 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact37 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 4)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact13 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 5)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 5))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (fact13 C (row 3) 5 h.1 (h.2 3).1 ((h.2 3).2 5 (by decide))),
    toClause (fact14 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact38 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact39 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact37 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 7))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 7)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 7)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (fact13 C (row 3) 7 h.1 (h.2 3).1 ((h.2 3).2 7 (by decide))),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 4) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 4) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (fact25 C (row 4)),
    toClause (fact27 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact28 C (row 4)),
    toClause (fact35 C (row 4)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 0))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (fact13 C (row 4) 0 h.1 (h.2 4).1 ((h.2 4).2 0 (by decide))),
    toClause (fact14 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact38 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact36 C (row 4) 1 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact37 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact13 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide)))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact38 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact36 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact37 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact13 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (fact38 C (row 4) 5 h.1 (h.2 4).1 (by decide)),
    toClause (fact36 C (row 4) 5 h.1 (h.2 4).1 (by decide)),
    toClause (fact37 C (row 4) 5 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 6)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 6)),
    toClause (andLeft (selected C (row 4) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 6))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (fact13 C (row 4) 6 h.1 (h.2 4).1 ((h.2 4).2 6 (by decide))),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 7)),
    toClause (andLeft (selected C (row 4) 3 true) (bare C 3 true 7)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 7)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 7))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (fact13 C (row 4) 7 h.1 (h.2 4).1 ((h.2 4).2 7 (by decide))),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact18 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (andIntro (selected C (row 5) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 5) 3 true) (wire C 3 2 true)),
    toClause (fact6 C (row 5)),
    toClause (fact40 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact21 C (row 5)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 5) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 5) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 5) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 5)),
    toClause (fact22 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (fact25 C (row 5)),
    toClause (fact27 C (row 5)),
    toClause (fact41 C (row 5)),
    toClause (fact28 C (row 5)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (fact31 C (row 5)),
    toClause (fact33 C (row 5)),
    toClause (fact14 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 0 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact39 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact16 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact36 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact37 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 5) 3 true) (bare C 3 true 1)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 1))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (fact13 C (row 5) 1 h.1 (h.2 5).1 ((h.2 5).2 1 (by decide))),
    toClause (andLeft (selected C (row 5) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 5) 3 true) (bare C 3 true 2)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 2))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 2)),
    toClause (fact13 C (row 5) 2 h.1 (h.2 5).1 ((h.2 5).2 2 (by decide))),
    toClause (andLeft (selected C (row 5) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 3)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 3))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (fact13 C (row 5) 3 h.1 (h.2 5).1 ((h.2 5).2 3 (by decide))),
    toClause (fact14 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact39 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact16 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact37 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 5))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 5)),
    toClause (fact13 C (row 5) 5 h.1 (h.2 5).1 ((h.2 5).2 5 (by decide))),
    toClause (fact38 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact37 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact0 C (row 6)),
    toClause (fact1 C (row 6)),
    toClause (fact2 C (row 6)),
    toClause (fact18 C (row 6)),
    toClause (andIntro (selected C (row 6) 3 false) (wire C 3 2 false)),
    toClause (fact5 C (row 6)),
    toClause (fact6 C (row 6)),
    toClause (fact7 C (row 6))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact21 C (row 6)),
    toClause (andIntro (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 6) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 6) 3 true) (wire C 3 1 true)),
    toClause (fact22 C (row 6)),
    toClause (fact23 C (row 6)),
    toClause (fact25 C (row 6)),
    toClause (fact26 C (row 6)),
    toClause (fact27 C (row 6)),
    toClause (fact28 C (row 6)),
    toClause (andIntro (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 6) 1 true) (wire C 1 0 true)),
    toClause (fact29 C (row 6)),
    toClause (fact30 C (row 6)),
    toClause (fact33 C (row 6)),
    toClause (fact35 C (row 6))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 0)),
    toClause (fact13 C (row 6) 0 h.1 (h.2 6).1 ((h.2 6).2 0 (by decide))),
    toClause (andLeft (selected C (row 6) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 1))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 1)),
    toClause (fact13 C (row 6) 1 h.1 (h.2 6).1 ((h.2 6).2 1 (by decide))),
    toClause (fact14 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact15 C (row 6) 2 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact39 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact16 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact36 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact17 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact37 C (row 6) 2 h.1 (h.2 6).1 (by decide)),
    toClause (fact14 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact15 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact39 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact16 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact36 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact17 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact37 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (andLeft (selected C (row 6) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 6) 3 true) (bare C 3 true 4)),
    toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 4))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (fact13 C (row 6) 4 h.1 (h.2 6).1 ((h.2 6).2 4 (by decide))),
    toClause (fact38 C (row 6) 5 h.1 (h.2 6).1 (by decide)),
    toClause (fact39 C (row 6) 5 h.1 (h.2 6).1 (by decide)),
    toClause (fact36 C (row 6) 5 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact37 C (row 6) 5 h.1 (h.2 6).1 (by decide)),
    toClause (fact0 C (row 7)),
    toClause (fact1 C (row 7)),
    toClause (fact2 C (row 7)),
    toClause (fact3 C (row 7)),
    toClause (fact18 C (row 7)),
    toClause (fact19 C (row 7)),
    toClause (andLeft (selected C (row 7) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 7) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 7) 3 true) (wire C 3 2 true)),
    toClause (andRight (selected C (row 7) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 7)),
    toClause (fact5 C (row 7)),
    toClause (fact6 C (row 7)),
    toClause (fact7 C (row 7)),
    toClause (fact8 C (row 7))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact20 C (row 7)),
    toClause (fact21 C (row 7)),
    toClause (andLeft (selected C (row 7) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 7) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 7) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 7) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 7) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 7) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 7) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 7) 3 true) (wire C 3 1 true)),
    toClause (andRight (selected C (row 7) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 7)),
    toClause (fact23 C (row 7)),
    toClause (fact25 C (row 7)),
    toClause (fact27 C (row 7)),
    toClause (fact10 C (row 7))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact41 C (row 7)),
    toClause (fact28 C (row 7)),
    toClause (andIntro (selected C (row 7) 3 false) (wire C 3 0 false)),
    toClause (fact43 C (row 7)),
    toClause (fact33 C (row 7)),
    toClause (fact35 C (row 7)),
    toClause (andLeft (selected C (row 7) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 0)),
    toClause (andLeft (selected C (row 7) 3 true) (bare C 3 true 0)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 7) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 0))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 7) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 7) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 0)),
    toClause (fact13 C (row 7) 0 h.1 (h.2 7).1 ((h.2 7).2 0 (by decide))),
    toClause (andLeft (selected C (row 7) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 7) 3 true) (bare C 3 true 1)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 7) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 1))⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 7) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 1)),
    toClause (fact13 C (row 7) 1 h.1 (h.2 7).1 ((h.2 7).2 1 (by decide))),
    toClause (fact14 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact38 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact15 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact39 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact16 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact36 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact17 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact37 C (row 7) 2 h.1 (h.2 7).1 (by decide)),
    toClause (fact14 C (row 7) 3 h.1 (h.2 7).1 (by decide))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact38 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact15 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact39 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact16 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact36 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact17 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact37 C (row 7) 3 h.1 (h.2 7).1 (by decide)),
    toClause (fact14 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact38 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact15 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact39 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact16 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact36 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact17 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact37 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (andLeft (selected C (row 7) 3 false) (bare C 3 false 5))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 5)),
    toClause (andLeft (selected C (row 7) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 7) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 7) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 5)),
    toClause (fact13 C (row 7) 5 h.1 (h.2 7).1 ((h.2 7).2 5 (by decide))),
    toClause (forbid2 C h he 0 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 1 true (by decide +kernel))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 0 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 2 true 3 false (by decide +kernel))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 1 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 2 false 3 false (by decide +kernel))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 1 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 2 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 3 true (by decide +kernel))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 2 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 3 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 3 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 3 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 3 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 3 1 true 2 false (by decide +kernel))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 3 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 3 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 3 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 1 false 2 false (by decide +kernel))⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 4 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 4 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 4 2 true 3 false (by decide +kernel))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h he hc, satBlock1 C h he hc, satBlock2 C h he hc, satBlock3 C h he hc, satBlock4 C h he hc, satBlock5 C h he hc, satBlock6 C h he hc, satBlock7 C h he hc, satBlock8 C h he hc, satBlock9 C h he hc, satBlock10 C h he hc, satBlock11 C h he hc, satBlock12 C h he hc, satBlock13 C h he hc, satBlock14 C h he hc, satBlock15 C h he hc, satBlock16 C h he hc, satBlock17 C h he hc, satBlock18 C h he hc, satBlock19 C h he hc, satBlock20 C h he hc, satBlock21 C h he hc, satBlock22 C h he hc, satBlock23 C h he hc, satBlock24 C h he hc, satBlock25 C h he hc, satBlock26 C h he hc, satBlock27 C h he hc, satBlock28 C h he hc, satBlock29 C h he hc, satBlock30 C h he hc, satBlock31 C h he hc, satBlock32 C h he hc, satBlock33 C h he hc, satBlock34 C h he hc, satBlock35 C h he hc, satBlock36 C h he hc, satBlock37 C h he hc, satBlock38 C h he hc, satBlock39 C h he hc, satBlock40 C h he hc, satBlock41 C h he hc, satBlock42 C h he hc, satBlock43 C h he hc, satBlock44 C h he hc, satBlock45 C h he hc, satBlock46 C h he hc, satBlock47 C h he hc, satBlock48 C h he hc, satBlock49 C h he hc, satBlock50 C h he hc, satBlock51 C h he hc, satBlock52 C h he hc, satBlock53 C h he hc, satBlock54 C h he hc, satBlock55 C h he hc, satBlock56 C h he hc, satBlock57 C h he hc, satBlock58 C h he hc, satBlock59 C h he hc, satBlock60 C h he hc⟩
end PEqualNP.Outside.L_meta_139059.Graph

namespace PEqualNP.Outside.L_meta_139059.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 12, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 12, v ∈ row j := by decide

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
end PEqualNP.Outside.L_meta_139059.Graph

theorem PEqualNP.Outside.L_meta_139059 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_139059.Graph.ruleOut C small sep
