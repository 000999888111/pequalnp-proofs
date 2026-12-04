import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139065.Graph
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

end PEqualNP.Outside.L_meta_139065.Graph
namespace PEqualNP.Outside.L_meta_139065.Graph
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
end PEqualNP.Outside.L_meta_139065.Graph

namespace PEqualNP.Outside.L_meta_139065.Graph.Counting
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


end PEqualNP.Outside.L_meta_139065.Graph.Counting
namespace PEqualNP.Outside.L_meta_139065.Graph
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
end PEqualNP.Outside.L_meta_139065.Graph

namespace PEqualNP.Outside.L_meta_139065.Certificate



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

end PEqualNP.Outside.L_meta_139065.Certificate

namespace PEqualNP.Outside.L_meta_139065.Certificate
def block0 : List (List Nat) := [[163,160], [162,161], [163,164,166], [162,165], [167], [171,164], [171,146], [170,165,147], [173,166], [169,158,170,172], [168,159], [168,171], [169,174,176], [168,175], [177], [181,174]]
def block1 : List (List Nat) := [[181,136], [180,175,137], [183,176], [185,164], [185,144], [184,165,145], [187,166], [179,156,180,182,184,186], [178,157], [178,181], [178,185], [179,188,190], [178,189], [191], [195,188], [195,130]]
def block2 : List (List Nat) := [[197,190], [199,174], [199,134], [198,175,135], [201,176], [203,142], [202,165,143], [205,166], [193,154,194,196,198,200,202,204], [192,155], [192,199], [192,203], [193,206,208], [192,207], [209], [211,164]]
def block3 : List (List Nat) := [[211,98], [213,166], [215,174], [215,66], [217,176], [219,188], [219,34], [221,190], [223,206], [223,2], [225,208], [210,212,214,216,218,220,222,224], [165,101], [175,69], [189,37], [207,5]]
def block4 : List (List Nat) := [[227,164], [227,102], [229,166], [231,174], [231,70], [233,176], [235,188], [235,38], [237,190], [239,206], [239,6], [241,208], [226,228,230,232,234,236,238,240], [165,105], [175,73], [189,41]]
def block5 : List (List Nat) := [[207,9], [243,164], [243,106], [245,166], [247,174], [247,74], [249,176], [251,188], [251,42], [253,190], [255,206], [255,10], [257,208], [242,244,246,248,250,252,254,256], [259,164], [259,108]]
def block6 : List (List Nat) := [[261,166], [263,174], [263,76], [265,176], [267,188], [267,44], [269,190], [271,206], [271,12], [273,208], [258,260,262,264,266,268,270,272], [165,111], [175,79], [189,47], [207,15], [291,160]]
def block7 : List (List Nat) := [[290,161], [291,292,294], [290,293], [290,295], [293,295], [299,292], [299,146], [298,293,147], [301,294], [301,152], [300,295,153], [297,158,298,300], [296,159], [296,299], [296,301], [297,302,304]]
def block8 : List (List Nat) := [[296,303], [296,305], [303,305], [309,302], [309,136], [311,304], [311,140], [310,305,141], [313,292], [313,144], [315,294], [315,150], [314,295,151], [307,156,308,310,312,314], [306,157], [306,311]]
def block9 : List (List Nat) := [[306,315], [307,316,318], [306,317], [306,319], [317,319], [323,316], [325,318], [327,134], [329,304], [331,292], [331,142], [333,294], [333,148], [321,154,322,324,326,328,330,332], [320,335], [320,337]]
def block10 : List (List Nat) := [[335,337], [339,292], [339,98], [338,293,99], [341,294], [341,114], [343,302], [343,66], [345,304], [345,82], [347,316], [347,34], [349,318], [349,50], [351,334], [351,2]]
def block11 : List (List Nat) := [[353,336], [353,18], [338,340,342,344,346,348,350,352], [355,292], [355,100], [357,294], [357,116], [356,295,117], [359,302], [359,68], [361,304], [361,84], [363,316], [363,36], [365,318], [365,52]]
def block12 : List (List Nat) := [[367,334], [367,4], [369,336], [369,20], [354,356,358,360,362,364,366,368], [293,103], [295,119], [303,71], [305,87], [317,39], [319,55], [335,7], [337,23], [293,105], [295,121], [303,73]]
def block13 : List (List Nat) := [[305,89], [317,41], [319,57], [335,9], [337,25], [371,292], [371,106], [370,293,107], [373,122], [375,302], [375,74], [377,304], [377,90], [379,316], [379,42], [381,318]]
def block14 : List (List Nat) := [[381,58], [383,334], [383,10], [385,336], [385,26], [370,372,374,376,378,380,382,384], [293,109], [295,125], [303,77], [305,93], [317,45], [319,61], [335,13], [337,29], [387,292], [387,110]]
def block15 : List (List Nat) := [[389,294], [389,126], [391,302], [391,78], [393,304], [393,94], [395,316], [395,46], [397,318], [397,62], [399,334], [399,14], [401,336], [401,30], [386,388,390,392,394,396,398,400], [419,160]]
def block16 : List (List Nat) := [[418,161], [419,420,422], [418,421], [418,423], [421,423], [427,146], [426,421,147], [429,422], [425,158,426,428], [424,159], [424,427], [425,430,432], [424,431], [424,433], [431,433], [445,447]]
def block17 : List (List Nat) := [[463,465], [467,420], [467,98], [469,114], [471,430], [471,66], [473,82], [475,444], [475,34], [477,50], [479,462], [479,2], [481,18], [466,468,470,472,474,476,478,480], [483,100], [485,422]]
def block18 : List (List Nat) := [[485,116], [487,430], [487,68], [489,432], [489,84], [491,444], [491,36], [493,446], [493,52], [495,4], [497,464], [497,20], [482,484,486,488,490,492,494,496], [421,103], [431,71], [445,39]]
def block19 : List (List Nat) := [[463,7], [431,73], [433,89], [465,25], [499,420], [499,106], [501,122], [503,430], [503,74], [505,90], [507,444], [507,42], [509,58], [511,462], [511,10], [513,464]]
def block20 : List (List Nat) := [[513,26], [498,500,502,504,506,508,510,512], [515,420], [515,108], [517,422], [517,124], [519,430], [519,76], [521,432], [521,92], [523,444], [523,44], [525,446], [525,60], [527,462], [527,12]]
def block21 : List (List Nat) := [[529,464], [529,28], [514,516,518,520,522,524,526,528], [423,127], [433,95], [445,47], [447,63], [465,31], [547,160], [546,161], [547,548,550], [546,549], [546,551], [549,551], [554,549,147], [552,159]]
def block22 : List (List Nat) := [[552,555], [553,558,560], [559,561], [565,136], [567,560], [566,561,141], [569,144], [571,550], [570,551,151], [563,156,564,566,568,570], [562,567], [562,571], [563,572,574], [562,575], [573,575], [591,593]]
def block23 : List (List Nat) := [[595,548], [595,98], [597,114], [599,66], [601,560], [601,82], [603,34], [605,574], [605,50], [607,590], [607,2], [609,18], [594,596,598,600,602,604,606,608], [549,101], [551,117], [561,85]]
def block24 : List (List Nat) := [[573,37], [575,53], [591,5], [611,548], [611,102], [613,550], [613,118], [615,558], [615,70], [617,560], [617,86], [619,572], [619,38], [621,574], [621,54], [623,590]]
def block25 : List (List Nat) := [[623,6], [625,22], [610,612,614,616,618,620,622,624], [561,89], [575,57], [627,548], [627,106], [629,550], [629,122], [631,558], [631,74], [633,560], [633,90], [635,572], [635,42], [637,58]]
def block26 : List (List Nat) := [[639,10], [641,592], [641,26], [626,628,630,632,634,636,638,640], [549,109], [559,77], [573,45], [591,13], [593,29], [643,110], [645,550], [645,126], [647,78], [649,560], [649,94], [651,572]]
def block27 : List (List Nat) := [[651,46], [653,574], [655,14], [657,592], [642,644,646,648,650,652,654,656], [675,160], [674,161], [675,676,678], [674,677], [674,679], [677,679], [683,676], [682,677,147], [685,152], [684,679,153], [681,158,682,684]]
def block28 : List (List Nat) := [[680,159], [680,683], [680,685], [681,686,688], [680,687], [680,689], [687,689], [693,136], [692,687,137], [695,688], [694,689,141], [697,144], [696,677,145], [699,678], [698,679,151], [691,156,692,694,696,698]]
def block29 : List (List Nat) := [[690,157], [690,693], [690,695], [690,697], [690,699], [691,700,702], [690,703], [701,703], [710,687,135], [704,155], [704,711], [705,718,720], [719,721], [723,676], [723,98], [725,678]]
def block30 : List (List Nat) := [[725,114], [727,686], [727,66], [729,688], [729,82], [731,700], [731,34], [733,702], [733,50], [735,718], [735,2], [737,18], [722,724,726,728,730,732,734,736], [679,117], [687,69], [689,85]]
def block31 : List (List Nat) := [[701,37], [703,53], [719,5], [721,21], [739,676], [739,102], [741,118], [743,686], [743,70], [745,688], [745,86], [747,700], [747,38], [749,702], [749,54], [751,718]]
def block32 : List (List Nat) := [[751,6], [753,22], [738,740,742,744,746,748,750,752], [679,121], [689,89], [677,107], [687,75], [689,91], [701,43], [703,59], [719,11], [721,27], [755,108], [757,124], [759,76], [761,688]]
def block33 : List (List Nat) := [[761,92], [763,700], [763,44], [765,702], [765,60], [767,718], [769,28], [754,756,758,760,762,764,766,768], [771,676], [771,110], [773,678], [773,126], [775,78], [777,688], [777,94], [779,700]]
def block34 : List (List Nat) := [[779,46], [781,702], [783,718], [783,14], [785,720], [770,772,774,776,778,780,782,784], [803,160], [802,161], [803,804,806], [802,805], [802,807], [805,807], [811,804], [811,146], [810,805,147], [813,806]]
def block35 : List (List Nat) := [[812,807,153], [809,158,810,812], [808,159], [808,811], [808,813], [809,814,816], [808,815], [815,817], [821,814], [820,815,137], [823,816], [822,817,141], [825,804], [824,805,145], [827,150], [826,807,151]]
def block36 : List (List Nat) := [[819,156,820,822,824,826], [818,157], [818,821], [818,823], [818,825], [818,827], [819,828,830], [818,829], [818,831], [829,831], [834,829,131], [838,815,135], [842,805,143], [832,155], [832,835], [832,839]]
def block37 : List (List Nat) := [[832,843], [833,846,848], [847,849], [805,99], [807,115], [815,67], [817,83], [829,35], [831,51], [847,3], [849,19], [851,100], [853,806], [853,116], [855,814], [855,68]]
def block38 : List (List Nat) := [[857,816], [857,84], [859,828], [859,36], [861,830], [861,52], [863,846], [863,4], [865,848], [865,20], [850,852,854,856,858,860,862,864], [805,103], [807,119], [815,71], [817,87], [829,39]]
def block39 : List (List Nat) := [[831,55], [847,7], [849,23], [867,104], [869,120], [871,814], [871,72], [873,816], [873,88], [875,828], [875,40], [877,830], [877,56], [879,846], [879,8], [881,848]]
def block40 : List (List Nat) := [[881,24], [866,868,870,872,874,876,878,880], [883,804], [883,106], [885,122], [887,814], [887,74], [889,816], [889,90], [891,828], [891,42], [893,830], [893,58], [895,846], [895,10], [897,848]]
def block41 : List (List Nat) := [[897,26], [882,884,886,888,890,892,894,896], [807,125], [817,93], [831,61], [849,29], [931,160], [930,161], [931,932,934], [930,933], [930,935], [933,935], [939,932], [938,933,147], [941,934], [937,158,938,940]]
def block42 : List (List Nat) := [[936,159], [936,939], [937,942,944], [936,945], [943,945], [948,943,137], [952,933,145], [954,935,151], [946,157], [946,949], [946,953], [946,955], [947,956,958], [957,959], [963,956], [962,957,131]]
def block43 : List (List Nat) := [[965,958], [967,134], [966,943,135], [969,944], [971,142], [970,933,143], [973,934], [961,154,962,964,966,968,970,972], [960,963], [960,967], [960,971], [961,974,976], [960,977], [933,99], [943,67], [945,83]]
def block44 : List (List Nat) := [[957,35], [959,51], [975,3], [977,19], [935,117], [943,69], [945,85], [957,37], [959,53], [975,5], [977,21], [979,932], [979,102], [981,934], [981,118], [983,942]]
def block45 : List (List Nat) := [[983,70], [985,944], [985,86], [987,956], [987,38], [989,54], [991,974], [991,6], [993,22], [978,980,982,984,986,988,990,992], [995,104], [997,934], [997,120], [999,72], [1001,944], [1001,88]]
def block46 : List (List Nat) := [[1003,956], [1003,40], [1005,958], [1005,56], [1007,974], [1007,8], [1009,976], [1009,24], [994,996,998,1000,1002,1004,1006,1008], [1011,932], [1011,106], [1013,934], [1013,122], [1015,942], [1015,74], [1017,944]]
def block47 : List (List Nat) := [[1017,90], [1019,956], [1019,42], [1021,58], [1023,974], [1023,10], [1025,976], [1025,26], [1010,1012,1014,1016,1018,1020,1022,1024], [933,109], [959,61], [1059,160], [1058,161], [1059,1060,1062], [1058,1061], [1058,1063]]
def block48 : List (List Nat) := [[1061,1063], [1067,1060], [1067,146], [1066,1061,147], [1069,1062], [1069,152], [1068,1063,153], [1065,158,1066,1068], [1064,159], [1064,1067], [1064,1069], [1065,1070,1072], [1064,1071], [1064,1073], [1071,1073], [1077,1070]]
def block49 : List (List Nat) := [[1077,136], [1076,1071,137], [1079,1072], [1079,140], [1081,1060], [1081,144], [1080,1061,145], [1083,1062], [1083,150], [1082,1063,151], [1075,156,1076,1078,1080,1082], [1074,1077], [1074,1081], [1074,1083], [1075,1084,1086], [1074,1085]]
def block50 : List (List Nat) := [[1074,1087], [1085,1087], [1100,1063,149], [1088,1101], [1089,1102,1104], [1103,1105], [1061,99], [1063,115], [1071,67], [1073,83], [1085,35], [1087,51], [1103,3], [1105,19], [1107,100], [1109,1062]]
def block51 : List (List Nat) := [[1109,116], [1111,1070], [1111,68], [1113,1072], [1113,84], [1115,1084], [1115,36], [1117,1086], [1117,52], [1119,1102], [1119,4], [1121,1104], [1121,20], [1106,1108,1110,1112,1114,1116,1118,1120], [1123,1060], [1123,102]]
def block52 : List (List Nat) := [[1125,1062], [1125,118], [1124,1063,119], [1127,1070], [1127,70], [1129,1072], [1129,86], [1131,1084], [1131,38], [1133,1086], [1133,54], [1135,1102], [1135,6], [1137,1104], [1137,22], [1122,1124,1126,1128,1130,1132,1134,1136]]
def block53 : List (List Nat) := [[1139,104], [1141,120], [1143,72], [1145,1072], [1145,88], [1147,1084], [1147,40], [1149,1086], [1149,56], [1151,1102], [1153,1104], [1153,24], [1138,1140,1142,1144,1146,1148,1150,1152], [1061,107], [1063,123], [1071,75]]
def block54 : List (List Nat) := [[1073,91], [1085,43], [1087,59], [1103,11], [1105,27], [1155,108], [1157,124], [1159,1070], [1159,76], [1161,92], [1163,1084], [1163,44], [1165,1086], [1165,60], [1167,1102], [1169,28]]
def block55 : List (List Nat) := [[1154,1156,1158,1160,1162,1164,1166,1168], [3,35], [3,51], [19,35], [3,67], [3,83], [19,67], [19,83], [3,99], [3,115], [19,99], [35,67], [35,83], [51,67], [51,83], [35,99]]
def block56 : List (List Nat) := [[35,115], [51,99], [67,99], [67,115], [83,99], [83,115], [5,37], [5,53], [21,37], [21,53], [5,85], [21,69], [21,85], [5,101], [5,117], [21,101]]
def block57 : List (List Nat) := [[21,117], [37,85], [53,69], [53,85], [37,101], [37,117], [53,101], [53,117], [69,101], [69,117], [85,101], [85,117], [7,39], [7,55], [23,39], [7,71]]
def block58 : List (List Nat) := [[7,87], [23,71], [7,103], [7,119], [23,103], [39,71], [39,87], [55,71], [39,103], [39,119], [55,103], [71,103], [71,119], [87,103], [25,41], [25,57]]
def block59 : List (List Nat) := [[25,89], [57,89], [11,43], [11,59], [27,43], [27,59], [11,75], [11,91], [27,75], [27,91], [11,107], [11,123], [27,107], [43,75], [43,91], [59,75]]
def block60 : List (List Nat) := [[59,91], [43,107], [43,123], [59,107], [75,107], [75,123], [91,107]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60
def keys_0 : List Nat := [
37418683500677133,
52467906520615449,
36416624131981662,
48263400132579874,
43144110056446318,
39109638558353936,
48369384465963810,
52607253112253185,
49493419631309746,
52688616648661598,
36275967773122831,
52837499491431349,
46971334344866348,
52864975028215839,
36523718708615386,
39143198469006271,
40083289117940066,
53040655963664387,
52204378060265667,
53183613509726395,
42681413396755139,
39565488184800209,
40340480965654609,
53590730349865225,
48610229915801846,
41677531017104357,
48804789946165282,
47326968582382417,
57287436561020089,
49434663647972072,
51502614383696644,
49652711404450670,
42998077673990384,
36612844288157776,
41324690907810012,
44983666586745873,
38092958465142794,
36399469944180762,
40303795967696984,
37790704679796753,
43283625495593088,
46251871819959277,
36997081958949173,
39072966927344216,
36160670173036574,
37701139369847306,
39638503575447843,
38185653959903686,
40586576397181196,
45688909804085743,
38619848812827499,
52168720165254036,
55389629374945855,
55424846055725812,
45764750990875046,
55647788802959790,
43743127840588273,
50543744206027191,
39587341531158643,
41205203722840374,
46306518191274121,
43861611091584092,
41501686716246510,
47061583276614183,
45144301466136895,
43932105680464319,
44338599328735745,
43667657237719764,
52095473118409045,
45853091870915126,
46906415991804956,
55143278829509697,
55812091120067687,
50284844865641541,
45798545492628008]

def keys_1 : List Nat := [
45889383921052703,
47784056156287537,
49048837592426989,
39288334598641787,
45160724074635789,
55987957206860012,
53380847009239671,
46939613227839803,
40992769770639620,
47716358712645871,
44687807424336305,
42506365915822944,
38527620501813750,
44588852091144890,
44563408851799208,
56463593717381872,
56564406335685774,
41439591947059565,
40117787801428608,
57202527009406092,
50034858316629168,
38479952903714937,
47042925070608794,
54978304813503508,
52364114635176439,
42614408912433965,
45039683755490099,
41080212701071860,
38387292692267658,
44289832394307765,
49318381786794450,
44265378537992855,
53451292313184723,
57656615533908597,
47117272100958920,
47542076144982669,
50724100664378180,
57532239362788551,
56337972812448072,
51905963453629319,
54440122323321682,
51960164581540887,
46874185508503856,
46642163615136549,
42240488627433768,
44104282173407969,
37986752599291970,
45566142441568902,
48502447916666969,
43965169895319850,
53815932423912537,
41188213621248216,
44951430490696064,
41360321885415818,
38421947704873136,
38335323627192657,
49720010561729125,
39883353110963245,
47949369128575771,
45393642028197082,
46523665148476637,
41786574884357025,
56692129482973671,
56617715525524458,
46854042946632857,
44126985614091418,
54995271570301715,
46926023560567065,
47150171696032368,
44479317913246237,
41907467873874252,
43295917869740374,
42487492491583860,
39165456012564733,
45587515969155791]

def keys_2 : List Nat := [
45602065440463187,
41049478291984615,
42752340060750052,
51758686863940028,
56990945418492553,
45415657040017866,
47804413528996355,
49791610175943578,
43037593400016072,
47679216692908953,
57167359794492052,
46605783811804005,
36859212320256749,
42080683534958745,
36346367086004269,
36539400985075777,
51686772568115324,
47411245791600795,
45178023126835461,
42648244446518306,
48100629299794339,
46801281109807649,
45130256647358884,
46430804578504902,
51039986226215499,
49157656625101861,
36776646371531499,
40427200697366779,
56931341291677993,
42293275080690019,
43806041194178920,
57950930482513977,
39376278005215921,
38005386802297148,
39495997950268231,
44497494663135931,
38791717659730399,
40290384945172691,
55755765903350139,
49962883374773032,
38553972352944219,
40515775375264544,
38741285032606487,
4907618]

def keys : List Nat := keys_0 ++ keys_1 ++ keys_2

def boundaryWords1_0 : List Nat := [
39936135824576513,
36029639717556224,
36099166074025987,
40303741177565399,
40358553575227498,
42731480031949050,
42294656121176122,
42470665366487398,
36681331437994352,
36029657501421568,
36239903269025803,
38896435013691554,
36628812598870176,
36029390458484736,
36327864534779920,
55679423449440625,
36206909392420916,
36029385794428928,
36415825263679509,
36118536162115761,
40147345186275328,
36769825011269870,
36029382640324608,
36521378388072475,
55486003892203759,
55671250498008148,
42661308858041438,
37825150040670298,
36031513028001792,
36626931689113633,
55890675711445295,
36946726170394710,
39126517120313344,
36714893210103808,
42626210383241573,
36671693678182702,
36029523241822208,
36855629839271982,
41605932312110163,
36032001270087719,
36925998593411122,
41975402578905890,
42153851323330900,
40093047262478686,
37896755836092486,
36029798102974464,
37066736217925689,
36785776415089495,
41221009008754763,
36029166432415744,
51658272618025023,
36036497351893882,
37172289992693824,
51035498652791903,
37916976592453748,
36029424818331648,
37260250831116357,
51668860298408293,
41643427678388314,
36029677902645248,
42681909079267402,
36029227979659264,
37383395589482572,
51000417357822127,
36030231869390948,
37453764567410768,
38932212090960079,
41168902557794415,
36029434247159808,
37541725695447125,
36786008343237505,
41626247876313195,
36028834998568960,
37647278449645659,
51130249212765010]

def boundaryWords1_1 : List Nat := [
37664873946739548,
39002683914680488,
42538721899532446,
42717076288942452,
38932332350800254,
37843309439221865,
36028954729189376,
48842147789967459,
36035122290942682,
37805608107866212,
39882361936638295,
37755743671156924,
36029365393506304,
37893568882989161,
44737848236176477,
38114339101605892,
36029407068123136,
37999122210015343,
36786231681722421,
36770924896190555,
36029383177377792,
46870860410327156,
36034159748276842,
38104676239620213,
51141507033357391,
36421194324377636,
36029779312625664,
38192636364593274,
55785887098974821,
36785493471396900,
36029021972328448,
38280597279053951,
42204762422294833,
38333377103007744,
48115771292799871,
37635604975976523,
48138116569249792,
36035913222209536,
44617960547881097,
36033059699515882,
38474111877429386,
55856393282032345,
36208009415753798,
47962108784308224,
36029716188395520,
38579665321547920,
36278515619857119,
42893084090210304,
43069091892449672,
36029126033055744,
38685221736118422,
41131836642107875,
54721225477324961,
36029716456853504,
38773182532106395,
36716240894666773,
39794238459740247,
36029375963265024,
38878731770878113,
42908741921907173,
37053516774113358,
36029229590456320,
38966692818663590,
38897766453461861,
38880182857445540,
37841127902019745,
36028972446078976,
39072245223717036,
36118252598428025,
36030438430474293,
39142617364805808,
53516958955555005,
53699963118367716,
37525670433096686,
37304016513794165]

def boundaryWords1_2 : List Nat := [
36029169326729216,
44899573030686902,
36033197205611002,
40780973272993975,
36029263480471552,
39300943985199289,
39318537042993443,
48679193692823811,
37865832633597963,
36029389947138048,
39406498010972351,
37209131341486897,
50179813129846883,
39654978595324710,
36029132056176640,
39529642224380102,
44914568958433983,
36857254103744602,
36029108316426240,
39635195472697547,
40727680219441469,
37196127048564780,
36029265628004352,
39723156596406481,
55917661420463202,
39740753041388652,
46779443758381111,
51306254282260582,
51482264816272230,
37510742022292336,
36030172629481472,
39846301694376152,
40164833345473442,
52432712560017596,
41590909439050662,
36029372691834880,
39969447176911070,
36224243800912857,
37338239006146651,
36036067857995776,
53911172480471268,
36037597400654842,
40074999979006181,
53992403245560055,
48349263867936826,
41626523362394814,
36029562802884608,
40180553020049643,
48890720831943279,
37265533850091554,
36029735624996864,
40286107455879408,
42522401023670343,
38095115398414672,
36031315086649344,
40374068205676790,
36769799137206571,
42715942392410122,
40077010219288576,
36037167839438848,
40514804839860478,
55751836598163515,
39355250267653200,
39196731288064000,
41380198507086008,
36029297907474432,
40637949924301061,
43085522775814885,
37524314328662352,
36031332266559488,
40725911192025354,
42874459492793149,
41168628460028198,
56023162995372032,
36038456836699246]

def boundaryWords1_3 : List Nat := [
40813872353294607,
48750292581642479,
52890745287213732,
36029256308400128,
40919424959179029,
47993880121136115,
50637708543918239,
36029531127597056,
47152472893133082,
36034297254371962,
41024978174884123,
54063235845943691,
36422294532259866,
49088558711502848,
49264566514176744,
36037932570181632,
41130531014834465,
41185807201567081,
36740001882439789,
36028970902827008,
41236084458998055,
36365599764585253,
38129200485367907,
42541157620209664,
41306454426890616,
36224905225903013,
50655025952718907,
36038113185335296,
41429598384290098,
41361875090598578,
37034293108670541,
36032630198218752,
41517560928131383,
41221180551795411,
36210209164623991,
36029435321374720,
41605520351668540,
49032154105227943,
36490601830547558,
36029726892621824,
41693482205135169,
41977730451271951,
44845265366227237,
39372928026554368,
52890327199660032,
50391016431828992,
36030166208235520,
41869403083520331,
53254407604777949,
53277541699420262,
53453552195912662,
36424356322083808,
36029132123570176,
41992548266006865,
53782233315693559,
37703775565120464,
36029694546194432,
42080509380479319,
36506749571794009,
36491701455421547,
36029460789254144,
42168470397442396,
38987290751789351,
38810915096756383,
36929022164820266,
36651646066884675,
36028875197321216,
42291615666084195,
51460210786801731,
41975807807062072,
42344395177636184,
42361984960122951,
53289841085061203,
52855681543307382,
36034787098189824]

def boundaryWords1_4 : List Nat := [
36030045400449389,
42485129901623662,
47554839974101997,
37617532739256334,
36029710182617088,
42573092103252339,
49243732784104425,
37266633932144646,
36035707030714368,
42661051663362424,
40799526432303439,
38122878633246732,
36038018511659008,
36031409626368381,
42766604951425406,
51460442715019323,
37667491865953086,
36037932557799424,
42854565877455235,
44705086224064907,
55160824964055092,
36031530082779136,
42960118551804297,
51495721576219505,
41203830544662536,
42537991931717632,
36032062763548914,
55002417000978830,
41960791102051384,
48666576756408349,
36029453038290944,
43136040338057619,
55154990763010226,
48103283234963507,
36031409806950400,
43259188420729242,
36436313833996497,
36038267955376128,
43382330891078047,
56140264852546683,
56093666216771656,
56269677023970422,
43597759520965760,
36032518269251584,
47434085375938983,
36034434760467082,
43505478496709032,
47203494469464711,
46149227817992764,
36029126570502144,
43611029683218862,
44423980614062553,
37969462627926066,
36029889715736576,
43698990639688115,
46781376493777285,
36349589963407908,
44301146504673280,
44477154306478552,
36032793281413120,
43804543562004921,
40307503568857109,
54685612829048996,
37897856983499814,
36029408712978432,
43910096888015295,
45216387073843714,
43927690768577036,
39216848163758601,
37003507378684040,
36029133893804032,
44015649802959301,
36402141346261311,
39038505854173253,
38616266420668416]

def boundaryWords1_5 : List Nat := [
54783429019848704,
50215428110156844,
36029101681565696,
53853650033027533,
36028887210031104,
44209164763388368,
49350084765282925,
49334968437964924,
49510977436631798,
36527985850843904,
36029727899559936,
44314717061224918,
45303933513575101,
41379495030030798,
36029376500781056,
44455454417451483,
53396407813617671,
37278041814073382,
51552801738661888,
48050103277060990,
38620666614722560,
36037038781184000,
44648972104313320,
56176067699442529,
45885998134984792,
36029254698231808,
44754521692064239,
44389354587689431,
37841266716704802,
36032406885472256,
44842482455243252,
47591175398261233,
37530053407408720,
36029564414050304,
36030249947447801,
44948038893664762,
44565370939016049,
41168766905614758,
41448531639136256,
45018405405311286,
45036000830940211,
45233916958077677,
43633098901946812,
36038001302706176,
45123961660467716,
45128406790233137,
46413540491264422,
36028853320171520,
45211918490675721,
50230183693283711,
36825369621299325,
36033713058899968,
42048281001409038,
48400630705363928,
39214513915953205,
36030386904532992,
36029974574375442,
36030043251917331,
36036909870172692,
36038009918933525,
45475803870718488,
55824627704078507,
54703196823618598,
36030206654341120,
45581357591231006,
53959907524572151,
55143783183941674,
36030292427870208,
45686907351620132,
43897228644970893,
36772026240729151,
36029778776637440,
45774868499569193,
46641652617581143,
37807027480690722]

def boundaryWords1_6 : List Nat := [
36029695150614528,
45862831329978926,
46747248684073345,
46518844675588114,
46694852608574038,
45710042208404064,
36033592783116288,
45968382625921588,
45638992503075335,
45674016043696289,
48120575448580646,
41643335273676937,
36030035283529728,
46091530911046203,
44671482400727787,
38599826979422652,
36032432328275968,
36035930139236929,
46214673095273026,
46888157972366297,
36752802092941872,
36029056400109568,
46302633799879239,
55473187709794767,
38676930282651675,
36029867024865280,
46390594987379276,
49491887405761273,
37938676965048380,
36038268022849536,
46478556011764305,
40155079938113638,
46496152448873572,
46513741714256297,
46531332722736058,
42543059818109874,
54910375195531557,
50971841174437971,
36029681879934976,
46777626657651295,
56317844568196081,
45902817755398168,
36028981506693120,
46971136949545581,
43440458873250019,
52433126575571047,
36032784901576704,
47094285062408820,
49580191932117767,
49757388359086852,
47064517919146766,
52609082829308452,
36035810068516864,
47217429214947963,
45340535224885771,
37805790874042832,
36029664960182272,
47305391181501056,
41575850361612594,
48155777315111062,
48261296075833485,
36031392476571648,
47410944864344710,
55579281994146923,
38606424363762734,
36029839250313216,
47534087364745869,
36368674962619170,
38061032274395203,
41977979740657664,
42088140580234110,
47639640052249462,
55016443709881394,
55125547243536524,
36029178177697792]

def boundaryWords1_7 : List Nat := [
47727600861350552,
55051671029619749,
38705397665629220,
36029117251248128,
47815562241354397,
41470554944930871,
37497068771606664,
36035766846296064,
47921118725358243,
52536082916531240,
50284291690896293,
54787899908201253,
48859341801167909,
37023832132813488,
38089618311438336,
36029145428619264,
48149813694376623,
39289321441961989,
38849347911155876,
36034632412940288,
48343330090980026,
56318652022241287,
39338424473224272,
36029503915827200,
48519249544161989,
43406030415399330,
49774410353947044,
37031769362399934,
36034692831924224,
48677579452400331,
54700299756839923,
41344998901284971,
36034624238299136,
48818316861094614,
42787427828080946,
54929058303816062,
37806066133632059,
36029314618548224,
48976646264421085,
50654234403681247,
38797799889829939,
36028911168460800,
49064609185999588,
45674429094560351,
36032767713556480,
36031529944193768,
49152568467231465,
56336596395418769,
56516087946425476,
39729581361759374,
42088914102161447,
36653846751084886,
36037992767778816,
49258125427032815,
48068320495495848,
49458120371784359,
38829599903187644,
36028842449020928,
49398858531244791,
41590705553932767,
39689742053795840,
36030129265700864,
49539596736135935,
39518655515875520,
39589032849848495,
41788064695351461,
41625907147833478,
41694805123147776,
41872238840525124,
36031693170683904,
49697926977125127,
50408295987835631,
36178187838816349,
36030038505189376,
49838667520400143]

def boundaryWords1_8 : List Nat := [
45095524520503301,
36934239555420580,
36029578952095744,
49996992985750296,
52396359038600099,
47962530198324133,
36034606916003840,
50542350872185656,
55070646195810791,
51077254322895911,
50373372801975086,
50279828319504384,
50391660781110060,
36035723917924352,
50788644496681796,
40803512162134085,
55842911825908049,
46800458389603176,
36036238488310628,
50876606001957707,
56531012386894805,
55108720362782780,
51484650616041472,
56408009370670222,
36036239553152136,
51105304949308247,
42087879182293027,
41978138892874033,
39795501549548586,
55706486418105428,
36038300854768600,
36031838212932444,
51210856521263966,
47453547466449547,
37375762520604766,
36038293524785152,
51351592826215270,
52907211038581497,
41908018211717181,
36031409740802048,
51492329785813870,
41665855695909195,
36750295098720591,
36037013205131264,
51615476787549045,
51668251047180986,
55810059176082088,
36792914650840103,
42224170835882866,
36029296653545816,
51756211365641084,
55898063056741419,
50180005073781808,
36030088979689472,
51932136627354503,
50531822685446963,
50654933984215866,
36035792671102976,
52072871360545679,
45659565395868584,
45726785467318432,
36033515185018880,
52160832293641108,
43390216346352034,
38916144177873317,
36036952836587520,
52248797071381401,
52266385314774068,
52283977500556212,
49600318150622114,
48666716401566372,
36029607733688320,
52371937943784352,
50145718866078642,
56023214324712229]

def boundaryWords1_9 : List Nat := [
54791722590483566,
55741619258957982,
48123880193299550,
37250762685808709,
37049874690195456,
43497186801164453,
43438771202425259,
45709408751059091,
36029967622080512,
55221872598568002,
45942577971692087,
46061224522260636,
36033738590791680,
55327425207897159,
43550100798910893,
38812017749917842,
43497341420659114,
43649860330586543,
36029578818521088,
55608900393204824,
44394663167146831,
37316733542859196,
36032492668643328,
55749637949197408,
56181487946614809,
46096368283943984,
46008398767981118,
36033704231120896,
36030096411317351,
55890375522200680,
55978336585878070,
48687345540647487,
36190009102958597,
36031383833135104,
36030112516891770,
56224627237678203,
50429100808128945,
52802281233449781,
38445930745434112,
38587682399721472,
36034632426469376,
56453327861701768,
48265347825240751,
38779118564672176,
36034795713966772,
56541288896763020,
48300575145870005,
36472600892801168,
36036824101326848,
56646843024428179,
53050525509084099,
38535233192067206,
36037030226214912,
52995928530750617,
36037150505845702,
56910725953488026,
36936203349694483,
38052616365670483,
36037984124219392,
36030115739690151,
57016275608890536,
48019332098499243,
57051462212341918,
41862092752784040,
36509984413974820,
48701341503422464,
55460041089976320,
36030131414077440,
57209792000033971,
55390552541260864,
41897354433178663,
41572969209659540,
38687752461862912,
38409646400458752,
36035921508169728]

def boundaryWords1_10 : List Nat := [
57491267476253888,
50253780243521849,
50232671313330989,
54703388675276953,
55055180864946321,
36029195425835008,
57755149733850319,
50306711420477827,
52432785566073636,
36036823967256576,
52573509923982556,
36036918435571712,
57966253439986910,
8590141477]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5 ++ boundaryWords1_6 ++ boundaryWords1_7 ++ boundaryWords1_8 ++ boundaryWords1_9 ++ boundaryWords1_10

noncomputable def boundary1 := decodeF (unpack 11 boundaryWords1)
def boundaryWords2_0 : List Nat := [
39936135824576513,
36029639717556224,
36099166074025987,
40303741177565399,
40358553575227498,
42731480031949050,
42294656121176122,
42470665366487398,
36681331437994352,
36029657501421568,
36239903269025803,
38896435013691554,
36628812598870176,
36029390458484736,
36327864534779920,
55679423449440625,
36206909392420916,
36029385794428928,
36415825263679509,
36118536162115761,
40147345186275328,
36769825011269870,
36029382640324608,
36521378388072475,
55486003892203759,
55671250498008148,
42661308858041438,
37825150040670298,
36031513028001792,
36626931689113633,
55890675711445295,
36946726170394710,
39126517120313344,
36714893210103808,
42626210383241573,
36671693678182702,
36029523241822208,
36855629839271982,
41605932312110163,
36032001270087719,
36925998593411122,
41975402578905890,
42153851323330900,
40093047262478686,
37896755836092486,
36029798102974464,
37049144031881273,
36029656704602197,
37084328468592699,
41183831516141611,
51587866068779303,
51763877299078006,
39723319565484928,
36038267820443648,
37207473972226114,
39108013692508837,
39338284358303817,
36031323957243904,
37313026979514439,
36785896674243683,
37348212558520692,
51739271991759197,
37420083277987898,
36029659581935616,
39671075315202127,
37982947353034767,
36031306836121600,
37524133143885908,
51809726635510434,
37911530657808410,
36028834998568960,
37789433206577242,
36029441310382080,
51095047652413532,
36036222339703642]

def boundaryWords2_1 : List Nat := [
37682463241486429,
37700055406538921,
42681874728591730,
37717648490623356,
41184140753848485,
36351787560599655,
48806946228344832,
48982954031370968,
36029408175398912,
37823201262876773,
41993432851669211,
37192828081668194,
36029090532378624,
37911165483018346,
55820934031876591,
37278177696940150,
36029522168215552,
38016714532825200,
42697214782527531,
37229249450475562,
46835658848968704,
47011666651730536,
36031392685205504,
38139859392690294,
48784171283296881,
37967262300242034,
36029813202606080,
38227824722778236,
42802870977910811,
37901154184593434,
36029545622798336,
51598998360488065,
36028886672480256,
38386150264895621,
48010235356568241,
51704603017052846,
44547555987555132,
44723565228933606,
37477618919932400,
36029403041652736,
38526887479998605,
38544482468438691,
42415997503887371,
36035111229063484,
38614848427030674,
42963487211397506,
38667626604163468,
44527119960798319,
38863630690680932,
36037924181297152,
38755586304792730,
36399572957885543,
37559652870783093,
36030635613417472,
38861139254802591,
44562398820208811,
37404346878525556,
36029297370406912,
38949100113553573,
51317841210994919,
38915316394229880,
38862531250356390,
36029681946152960,
39054653104261291,
42662537216402527,
36961226558800176,
36035792946429952,
39212982865356977,
44791269037267645,
44969976151388660,
40569152977502718,
39265760384143622,
46884764946379373,
41168215795040342,
37930978689155366]

def boundaryWords2_2 : List Nat := [
36028894524334080,
39371312805386429,
41237724765759541,
37495967242518831,
36029647703902208,
36035723880110274,
39494458534262979,
55118019684284423,
37072775554269227,
36029572231610368,
39600010983499977,
40727680219502619,
37196127048564780,
36029837638797312,
39758340758288595,
51265459789705827,
51447063255921508,
44633214242489198,
38846047358812244,
36029419147935744,
39863894253834457,
52409003422376171,
36646421907977124,
38058831422423107,
36697901430667264,
42723470337610104,
36029539885187072,
40004631446706401,
40376042657043319,
48349263867936942,
41626523362394814,
36028851172106240,
40215737441638637,
45688960151859815,
41960242350653549,
36031684785182720,
40338883092494580,
41326158142843170,
41168284770369830,
42608360675590144,
40409252938363250,
40514805425459287,
39162413748213819,
38774716722315453,
42944750927855796,
37054616688394544,
36029813739761664,
40673135544797447,
41132807304685589,
38122603281383719,
36029135504037888,
40761096298834188,
55839917787914579,
55873114053248098,
39091685363287140,
36030567548485632,
40849058831964433,
38932010646975581,
36969421784219748,
36029247307425792,
40972201965732119,
40657972900309937,
36422294532259916,
49088558711502848,
49264566514176744,
36037932570181632,
41130531014834465,
41185807201567081,
36384911170469997,
36029556595439616,
41253676691040552,
56033680942110739,
42717041929195898,
36029303871860736,
41429598384290098]

def boundaryWords2_3 : List Nat := [
41361875090598578,
37034293108670541,
36032613077071872,
41535151663388984,
36963897298893095,
38092916681343061,
36029676292534272,
41658296663279935,
41238841457336835,
39655116566954289,
41746259585409024,
41781444695378600,
41799038061634483,
41816629651796777,
42611109278317352,
42643546465603626,
36029406934358016,
41904587386317132,
53383149075211218,
41922183506621404,
36436303516054497,
36775323878031399,
36029614879582208,
42080509380479319,
36506749571794009,
37911944069382251,
36029871998822400,
42203654987792734,
36031375249568041,
42238838973765984,
39673420367076157,
37770725574049801,
36029785143189504,
42344392045586789,
42361984960122951,
36770769799419987,
42714739818973194,
36034787098189824,
36030045400449389,
42590683017890158,
49103003885515503,
50180501083783238,
36029832597585920,
42678643398965625,
37281097813352719,
54914414058406007,
41379416983201792,
36030184436789248,
42784196908931455,
41397720889029485,
54738380553977949,
36030175851059200,
42872158716451204,
41644080211534317,
36458578868961335,
36028869426042880,
43048080484510092,
49525439688927569,
37372324600611534,
41309004748328960,
55661772832506021,
40289288990700630,
42716924757091412,
36935337469018212,
36034692764186624,
43224002386905496,
47906083645508264,
36034813040054272,
41960928539216283,
43597759520964633,
36032518269251584,
43698990667872690,
46781376493777285,
37334941373039140,
36030206788360192]

def boundaryWords2_4 : List Nat := [
36037923977632188,
43927688851585470,
39216848163758601,
36718716691415176,
36029452031764480,
44033241925679558,
38988201284741141,
38932969921970347,
38817512615313555,
51038874497016874,
36652746027303718,
36031323781890048,
44244348423350738,
49440574315930354,
44261943310545660,
49314926161879809,
44160915846725740,
36031409664477184,
44385085673011674,
53396407813545007,
37278041814073382,
36032406885472256,
44895259143277047,
44565370937461425,
41168766905614758,
41448531639136256,
45018405405311286,
45036000830940211,
45233916958077677,
43633098901946812,
36038001302706176,
45123961660467716,
45128406790233137,
37524177967645094,
36031667664605184,
45264694882200076,
36719410581463659,
50163776343425362,
36029255235172352,
36036909870172692,
36038009918933525,
45475803870718488,
55824627704078507,
54703196823618598,
36030206654341120,
45722092259617314,
38936283720012283,
41943080999321701,
36029804353527808,
46003567182549558,
46021161000182307,
46056343640308404,
51426864660775225,
48349746330338108,
36032613010499584,
46179490141645375,
46214676221649715,
44178995681264601,
36513280373555207,
36034710087034880,
46460963596528206,
43510587099158563,
36667252498334126,
55847291568976988,
51026857337467990,
36029656367043684,
36029717371654744,
46654477740116569,
55663129618620709,
36029656367046694,
47006321799010926,
49844057544664019,
37407647367955152,
49651783677751296,
49827791479788296]

def boundaryWords2_5 : List Nat := [
36033506934241280,
47252615668349560,
37529621801150485,
48226111686967397,
36030086831673344,
36030011091038851,
47375759934067332,
51146033929482549,
54861982221730620,
36030055626065920,
47534087364745869,
36368674962619170,
38061032274395203,
36029178177697792,
47833154492918427,
43035005455188004,
44581951684440558,
45075615082889574,
37791331691209092,
36029966547484672,
47885930762963617,
52500881364048680,
54808802054112171,
38622866712111104,
38621766663614464,
38623966760613888,
36034709953003520,
51406515407444649,
51308607401845884,
56248077119603834,
55629553162256440,
55662262311999783,
36029657606997080,
48132221187644078,
55776905602965508,
36706886743179300,
48149813623170148,
42051260291196933,
50158227253809498,
55802741260656640,
48255366739601466,
47909501193756857,
47979683882467488,
36034615233073152,
48554433981725372,
41242225892782861,
47962942217388191,
36030000915722240,
42646638808371927,
48835910028751232,
36967444943854642,
36142865847418981,
36029238592604160,
49047015352013538,
41435989047063141,
41418405450477884,
36716699298300061,
42048283687698770,
36029102219028480,
49328494171210479,
41717618641795496,
51062122058088764,
51097350895738919,
45176771326247762,
44588135900787804,
42964329580122470,
45110527194317162,
42820103880581634,
39654448410132580,
38757238336127184,
36030507222824960,
49557188938957568,
49574780839753926,
49592373059332298,
41752888913178951]

def boundaryWords2_6 : List Nat := [
38740754281005374,
41837037280174402,
41960115741393228,
36031667598014464,
49856255641619210,
52906463714943491,
36207316344766515,
37052048760029560,
37630196072842019,
36029303939973120,
50014585597270810,
48789969491012514,
54738588562096806,
50356184338661527,
36035801206358016,
50320610598406977,
36035723917924352,
50788644496681796,
53293981433538629,
37489252702880678,
55847287999092736,
54785250332586360,
55741619258957982,
51158081656841310,
51175670688164136,
47941327066943663,
42301257873531988,
37791281310254168,
48018666756458496,
55877251683758118,
55521851191571048,
45076442401219044,
55594368477892866,
42718194070929896,
41379651343351908,
36031323858235392,
51509921334319983,
48175007482411328,
47979890833621691,
36205083377008791,
36032062746771702,
51756214225552249,
55898063056741419,
55767869178250288,
55875000096493956,
46800493821309544,
36700651715837962,
51879358264104036,
50585283000345401,
50391094134833302,
50455733042167808,
51949728855343926,
50479772833807154,
38835098111443758,
36030166746300416,
52108055735770001,
45641990390495778,
38847149810647589,
36032432316393472,
52196017760441238,
52678907757142275,
54984810841506741,
38448130841956352,
38447030793459712,
36036832510402560,
52319164133022621,
49705888446313231,
36404430161051742,
36030149608409088,
56805172115477410,
54791637809467403,
55663034752250102,
42371537422196774,
56910722274760762,
36936203349694483]

def boundaryWords2_7 : List Nat := [
38052616365670483,
36037984124219392,
36030115739690151,
57016275608890536,
48019332098499243,
57051462212341918,
41862092752784040,
36509984413974820,
48701341503422464,
55460041089976320,
36030131414077440,
57209792000033971,
55390552541260864,
41897354433178663,
41572969209659540,
38687752461862912,
38409646400458752,
36035921508169728,
57491267476253888,
50253780243521849,
50232671313330989,
54703388675276953,
55055180864946321,
36029195425835008,
57755149733850319,
50306711420477827,
52432785566073636,
36036823967256576,
52573509923982556,
36036918435571712,
57966253439986910,
8590141477]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1 ++ boundaryWords2_2 ++ boundaryWords2_3 ++ boundaryWords2_4 ++ boundaryWords2_5 ++ boundaryWords2_6 ++ boundaryWords2_7

noncomputable def boundary2 := decodeF (unpack 11 boundaryWords2)
def segment0_0 : List Nat := [
38967362103634852,
39020826565208995,
52503098293035008,
52461419290951863,
38967362103663529,
39196731288062887,
52514251226480824,
36030493189034171,
39572930661054638,
52643895925843968,
52584478932992205,
39513716949387872,
52619924626997450,
52749492111114441,
52672439863214293,
39142794337897399,
39089838319584179,
36030733753360575,
39723160069114266,
52741374692741334,
39924848664623317,
40065649372236729,
52925499709747200,
52848447383929065,
39390399202552769,
43241594309972925,
40076941232828625,
40065645370896618,
52954519839394752,
36030905614997745,
40417579034294350,
53101507511363584,
53024490145186045,
39709085775956939,
40428957669010375,
53077733890064638,
40558330722013433,
37400988627143628,
36031077455653031,
40769508696492053,
53277515330187264,
53200567614308625,
40780973272993974,
40699128373479424,
53289080691649491,
40409251356620948,
37770768465164403,
36592460986226790,
42063801876564313,
36770667030485243,
53182854905151523,
39479746452453853,
37280677138649127,
48326621832330013,
53396400696287351,
39960300679522635,
53289836601828313,
50075884094947379,
38442457063125328,
36717769903271959,
36487081152887264,
40022481918075115,
51552801738659863,
41324414641374078,
37631610409111611,
37355866013555487,
51668855428680573,
37620529340590382,
55564700026397556,
50772787825988438,
51236146639995034,
53559294400046064,
36088879662437234,
39740757279588352,
36769515681486889]

def segment0_1 : List Nat := [
39934263239403555,
38335025196199989,
53182858143073359,
38834605723220449,
51215504484275023,
37128249580177478,
50350343951162230,
50109565854642718,
51110518514184327,
46733446386956988,
36679777412253890,
36792640267700400,
53692876433335387,
40884696789152018,
51018125897927517,
36803849912238108,
39582782753968212,
51800196505719622,
47947404634194784,
50991659795321828,
40011907406495747,
40514959126240127,
36107851349055554,
51706322055381235,
40059520770103839,
38985074858791086,
38351592923211790,
38197867420578479,
39187341819689018,
53992398400936935,
38369334977603886,
38828345458438833,
44562467930855908,
53656669032611987,
53874905793143642,
38745158524785526,
53769146015417440,
51553664923313236,
36028826356192226,
36751889127381032,
36644885209552963,
36963089845245965,
55434104313931982,
44499014512736320,
50930748622365695,
37355626356799714,
51686379457295229,
42404281401200867,
38341820782574524,
50145127332444646,
39517276751827139,
37208066248504280,
55573882509316169,
43285368348293299,
51106245708923824,
36528697236441132,
36943737208835164,
52451825728551023,
56056285239681701,
36028826356192226,
37198585843759591,
40303736828504171,
37164585675028611,
53746297119054943,
50075050423515295,
36472157978585424,
43355540828096927,
56317840211514449,
46820514804206057,
52940166328294209,
50174248620329215,
53116851912569667,
44527569219123904,
36774584799760395,
37076056902330548]

def segment0_2 : List Nat := [
38195531092295755,
36073835797338416,
53887772972746999,
41350374230837318,
39336713159453557,
39125339624280320,
53675721729749033,
41400453317120806,
55680173672447039,
42416110458628640,
39286487372227257,
36276584558469377,
55573879229388869,
36531198278711475,
37506923402959960,
50233809819582954,
53712092109004857,
52451824327655601,
56056285239681701,
36028826356192226,
37198585843759591,
40303736828504171,
37164585675028611,
53746297119054943,
43337243168503967,
55471740109669201,
46820514804206057,
54067689664715585,
48440918568471142,
38760868712750209,
48403313709423396,
38550528006853579,
39195754661042792,
37348722329660093,
41377879552088176,
40374088963525723,
37268970245175521,
51600480094645113,
40534011839762437,
36751588630479026,
50216715633219702,
55154126128295994,
45608541625882855,
48293669497312381,
40551579501496684,
37242778846038196,
39187341818087491,
55591553213469671,
44649689922126243,
37038487664902232,
39151248370256284,
53976024337273818,
47402146891555452,
53941821778112902,
45006293866369658,
44758922029203838,
53841608554873102,
47363560393905138,
47326160826081668,
36085718566506882,
39740757279588352,
36769515681486889,
39934263239403555,
42485258482249781,
36116948601571983,
37164172174129258,
54029739190787167,
39532880570841340,
53922226135335417,
40976514204545118,
41341976465316470,
45568559170810276,
37386033733634990,
46694483303958949,
40657965959091121]

def segment0_3 : List Nat := [
43282354597218850,
39342193605194729,
39547587153438728,
55644455885490223,
45655116998465764,
47502528933565067,
43470826590826728,
43897220294615614,
41473416926177772,
53763245655230957,
38869524171137160,
37525661930442868,
36530939012253745,
42753395630625762,
44758922029203710,
53841608554873102,
42860099962904834,
42824897123029988,
36028824812688354,
42528999255267394,
40444642893767283,
46922717584939121,
40356522010671739,
37647913798955237,
37313602415259816,
39588320438810700,
38197867420577819,
39187341818935410,
47414585162273767,
38899596136548636,
53992397327571453,
53378998084544715,
48010229656594522,
37670739276790038,
53534397140248746,
44657576949076026,
44900691886186996,
42612589391229304,
42753395632821248,
40782950007308944,
53805602585706896,
42860099756626546,
42824897123029988,
36028824812688354,
36751889127381032,
36644885209552963,
36963089845245965,
47554831447130318,
37893611782437009,
55715007585065455,
40470817424701635,
44984621472953327,
37691233796352259,
47184658865432954,
41485089244172515,
52850038833760700,
42538293258745927,
52903880556368319,
41467076879870184,
53711300375427565,
36276586412519606,
37419232857823301,
39187341818935410,
47414585162273767,
40573149066838162,
45884639256998192,
43544381327853801,
44636070298228821,
38429993719744556,
38070877673920996,
36891269867285098,
40251166872865889,
40602765403172934,
49173840626908267,
38634459298486419]

def segment0_4 : List Nat := [
36434595121518599,
41051101249898730,
49243726815673073,
36047239777581291,
39811143069419731,
36030678269237290,
36293367868532958,
38140848232758056,
44283219860863701,
50267087356733519,
41993426221220435,
48472735193667834,
42098378066981465,
44742076802709710,
36928156019669463,
43616228716505252,
48890713705959901,
37862466668124714,
56280955425659227,
39468885705193621,
53466755011961807,
42595966217828404,
55856388816036583,
36557973954695191,
37810375902648422,
37718600701921375,
50196590225486117,
36240653973305841,
51000410793881760,
45818600877103150,
47344285120711795,
44792892880329515,
46955120214913523,
39678876365318643,
49137915967947885,
38694915292448991,
41202490608593186,
39688995227906758,
46813855569774713,
37919589167212805,
56104706703725669,
53433013669472691,
49014289599798021,
43708628919554381,
52430068778623524,
40220472689893499,
52481674717565037,
39306350846621983,
47062268373901571,
38711513843734805,
42186501703793749,
42646354782744876,
43085515801587725,
43716749690435961,
48995073912830433,
37758039101469110,
46415172341039838,
50352832621474417,
36223920408984145,
53502247024167412,
49844051709504129,
41098637132429330,
36776209908615679,
38219548995217588,
37630648336373787,
41383516558317905,
54063232067636315,
43772580452612098,
53887771899187703,
42507060235716637,
42592430436379257,
37227213175630317,
36679777369194684,
39565230979762352,
42980145665352171]

def segment0_5 : List Nat := [
39512552246630947,
49774406322981567,
45608541625882855,
48293669497312381,
40551579501496684,
37242778846038196,
36363727477557315,
56140260450868311,
50408281446300276,
37598822671561392,
44657568263620652,
56298599222404217,
46900976715604017,
53782224966140881,
37355246873176430,
49194094656475516,
36503786068857206,
49278161338517743,
37617995603212660,
37912475299368971,
38498088377375329,
42555963512973695,
37688854618810571,
37612345758421368,
51658252174649477,
36089184437133558,
40444645612355584,
36738712666872057,
37491098977417315,
39653363043190922,
48925278353218263,
38832234832140330,
40303736341861199,
37121694419884158,
50952227866579840,
47024078247590075,
48713608061979359,
37789016753512533,
55644453825681446,
36706826557544468,
42274105017332069,
36503846792943642,
37842862649868527,
38933483498182686,
55573879212503214,
37305098539612538,
55962522154865763,
40605849664190563,
56033122692910187,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
37164447128778883,
36963888797334623,
36330999655401488,
55591549928488029,
38272214495756577,
55890671613761623,
41240414294063258,
38832087813671205,
53569667184810980,
55732212800487571,
55600812539192404,
36083080194114479,
53604928781948928,
36742027957905422,
37207826556258403,
36257796261853187,
39653243541782747,
37164172173509213,
53746297119054943,
44621078405478559,
53782228220718033,
53587132712618598]

def segment0_6 : List Nat := [
38553073615846219,
48345073590746089,
39343009347862727,
36785613944465416,
55661921370055771,
40849502745092273,
55530564090371006,
55600812539191938,
47366758722715910,
36028823524419842,
36280647089813580,
37770771694655557,
36082149275113473,
39881597578727639,
37437941651795968,
38054040055805967,
50263805029165607,
37491097366377043,
45760239564409539,
36928156019669591,
45777866286361196,
55434104963023451,
36820612804704320,
42186502776650081,
50334114570760752,
46467955605357134,
39236220567976313,
36679777412059402,
45661300742781128,
47502531953222283,
44689084949569553,
37796558196255726,
53629086090146904,
36703110261379716,
36196635943895043,
36153214617309539,
40269116158212123,
40075198329843815,
38072093765890213,
39740757279588711,
36769515681486889,
39934263239403555,
36204761921777717,
42028411547797871,
36592460986226790,
36928156019669337,
36225292209678410,
38843650331019426,
38515085220780464,
42309534345716390,
40524429396191287,
36366622050585680,
40655997450135993,
42414933832460373,
36929099537279011,
41907165681695070,
38183694783643890,
36081900170891354,
51668855973996544,
38635679081810288,
37262314760396807,
39726377477961827,
37842865498331191,
40621381365733693,
42731473031367397,
41561463638350643,
53992395691266679,
45586826917570635,
47205156064494587,
36505804786358296,
40075198329843951,
37912604420960421,
46813859151563877,
39749159215110216,
53430317037812323]

def segment0_7 : List Nat := [
39114433814030519,
53396403967763319,
40145566697740435,
47024939664569457,
38659507988166891,
54029739190787183,
40011907408525789,
47100425409026943,
48651099021486382,
36223533675843690,
38493893574056280,
42802865068689791,
41032683384736089,
47043920806474753,
37480033062457406,
50176129533980964,
45828582166831822,
40586774854973991,
42716372451732017,
37596503396841776,
36635393366640824,
46831391291972713,
45925278720897357,
54853762888743470,
42696898407139945,
40657967033310257,
43806622038018391,
37884605031360676,
53727407980353877,
36030945534663478,
36345554210470607,
38917713296369919,
48696562586701828,
54662728052139045,
36697661111239037,
36454265543196675,
38125514447618299,
41606405770651909,
49209630974710499,
43561474035644515,
42731471471157995,
50491695669861171,
36224235590350971,
36101356272179547,
36697662086457587,
53763876725981187,
37350392862435386,
36066171900090750,
53779356706676983,
36700427244512352,
36706826556801027,
42274105017332069,
36345551112982819,
40374084466497791,
36118845320288342,
36679777410752762,
41386142482520084,
36153214617310299,
40269116158212123,
40075198329843815,
36363641318371493,
42345389512399959,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
48722375564490883,
55609279557695573,
36319858480873479,
47147539853510676,
36081901521543284,
36770169992792064,
37068926504425533,
37911900696088651,
37227213175101444]

def segment0_8 : List Nat := [
42414932506984636,
38072093765677296,
39740757279588711,
36769515681486889,
39934263239403555,
36204761921777717,
42028411547797871,
36592460986226790,
36928156019669337,
36700281232877642,
55452765545007461,
40655706902274097,
42379706510698581,
41309613958295603,
53816551514018126,
36697798724501523,
39344676410490883,
37911899836848995,
38228052723603510,
41360080088039809,
38491797811083303,
42592426686843263,
36137588662392944,
41588195682611581,
47150194290718791,
42520451196704884,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
36064625884133394,
40426887498965239,
36380958601371716,
42274101880136043,
36155043350751410,
38159239470000484,
50480014371268774,
54029739190787045,
48633522430150940,
53816880787876853,
42405913874655462,
53711301659014076,
50462078516492447,
51563783348648751,
37267853402703957,
51686378920106873,
42773743782191239,
53675718298927981,
38634459299010852,
37842863358269447,
38933483498182686,
53604928781949102,
41877831025932666,
53430312516359123,
38447406783347698,
53746297194835991,
43337106900056541,
51531863529833297,
39150105263049043,
52639363121794024,
39959957357116215,
53834953868426201,
36081900238086309,
37911899836848128,
38228052723603510,
41360080088039809,
38491797811083303,
42592426686843263,
36137588662392944,
41588195682611581,
47150194290718791,
44774630422272116,
36751889127381032,
36644885209552963,
36963089845245965]

def segment0_9 : List Nat := [
44737839665033422,
36064625884133394,
40426887498965239,
39565144275411012,
45056322152817131,
41099669099346365,
44914562470734335,
41486721959848099,
44704400904262076,
39164355703421752,
44544585347016789,
43682490686976507,
42485216744341893,
36190210967164948,
42291676894493027,
43875987196817477,
45270143023028741,
40114679380535500,
42980141655540109,
37439533596293684,
38054038981609487,
45742613215488429,
37491097366376915,
44739892773570990,
36928156019669463,
44757519495522735,
38878827103076827,
36240857074190431,
45638985535703200,
41641641669370422,
42239225321462275,
43737181198420405,
44161748492181982,
43751879939361007,
45306091269534161,
43895872048630396,
37651127701344776,
36697798726363520,
41149558004121603,
42555962346876970,
40254229318785148,
42626203064145990,
41960654248106045,
37630649586571387,
37685735298156573,
41641315577952634,
37068926505150551,
40303733623492683,
36171149700747269,
42345389763895333,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
38756584939788297,
42520451465187349,
37245715902842895,
41132799408709926,
38985659561875623,
36028822948270905,
37102282365810766,
37348718848020491,
36100085247358978,
39336713159452915,
41960481946150920,
42555963462801531,
38213466615634032,
42767808479881243,
36717495440257264,
37770768540737911,
36082149275113473,
39881597578727639,
36417594861219840,
42731472980824069,
37280556778246238]

def segment0_10 : List Nat := [
37796718758246719,
47252794776037931,
42520451792320597,
39794908517320719,
41220760874230051,
36155009218058748,
37789437593297910,
56318643432069158,
36241294869334271,
37876795424546976,
36196635946228268,
48362465801083235,
40098631549834041,
48225673840122547,
45608284765612338,
36222839736716413,
36064625884133394,
40303733036462327,
36171149700747269,
39162406680698917,
41386675982690501,
36153214617310299,
40269116158212123,
40075198329843815,
43382958132129957,
55573879212504183,
41611886231533946,
49209630974710499,
43561336919652451,
49278161338518251,
36047239777843572,
39811143069419731,
36030678269237290,
36116947791882462,
43303845103368202,
42379709723575423,
37005885018654764,
36399567214338164,
36316079382964335,
38582792262588785,
37244248525578247,
38159238992234790,
46013369194660289,
49105920672471727,
44884058710393322,
38940995271365297,
41148123170549860,
40514959125375018,
37543846741170235,
40426887498965099,
40515122321809476,
38088612148917345,
42541102596010705,
36032011257512312,
36576897358490240,
53938451466140027,
41436215216997461,
49752045075678266,
36035515641246474,
50560939356926104,
41575844619608215,
47100089429666516,
48139239603004168,
44984433589733945,
37788199482206518,
36961663915661350,
47150194072201371,
36081900414217208,
55750058571323392,
36345551112982819,
40374084466497791,
36118845320288342,
36679777410752762,
37796771791087794,
38967362103285798]

def segment0_11 : List Nat := [
36717495440257264,
36222835228219767,
38228052723628172,
42661300647723393,
41960550808377430,
41418243805960315,
41394915441240261,
55087383897437247,
40098631551150260,
48260892571949747,
48546436694206770,
49740124011463437,
36503846792943642,
40022481381591279,
37367298499489815,
37242781366984783,
36735141453936659,
37207826556258403,
36257796261853187,
39653243541782747,
40415980651837520,
48750622039851123,
39659049985415418,
48925278353218263,
37164172174612716,
36405341444994143,
36803587613067313,
54713008915539033,
38985660285129089,
38915352876458146,
50305547454609489,
49829815511745283,
37759018635561057,
37934124838255326,
38967362103285798,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
38072093765677296,
36222835228219751,
36346375851628603,
40303733623492863,
36171149700747269,
37796770289328165,
48836091520035371,
38897758221103157,
36295815283312656,
41149962079519081,
44968162668128500,
48871154458437987,
42541102914068523,
37066968443912570,
42802862769799243,
37685701034883155,
52954218811194365,
51271089887957830,
40691053191233539,
37842247995836535,
39952602487494988,
53326554763324377,
38639959138756874,
36434595121518599,
36047239778339150,
39811143069419731,
36030678269237290,
39411694514055390,
38834469227886787,
50405757053553487,
48350828918225696,
39446907466457287,
43946400795980159,
53430316301279287,
37057932711353049,
51792722081485002]

def segment0_12 : List Nat := [
47946164596351856,
50930744398191458,
38246331862218978,
42767806911945587,
36102352855889938,
50615004331991283,
36576877994563719,
51739264999764347,
36118914123520730,
37330636696398070,
38351592923414620,
50375202622061231,
37267878165854383,
48010229656594522,
37670739276790038,
54079754907625642,
52449764223721491,
37189881312252581,
40303736291324011,
40621380890341484,
49032145947413221,
37952746233706652,
36153216748726343,
41042768185227291,
50930747548869361,
43337930233346274,
51531863529833297,
46837557238696548,
38760868712750017,
48404380203498174,
38550528006853579,
39512552363154024,
49209734137901759,
36123167240468482,
36767877928442106,
44968977983602868,
45040533362438524,
42577386806215182,
45074361011413380,
36698227801594242,
41486869376920003,
42981036140886523,
36047239777081375,
39811143069419731,
36030678269237290,
36293367868532958,
39532880569596049,
44861630760284665,
36613034592530471,
43649830262249777,
45058048532433154,
45250943868244489,
43998575759847656,
40500495768474627,
42787634641109520,
45075614680195572,
37189881311269541,
42555963991777387,
36855956634048516,
42731473031199037,
36451381914101923,
39091805517523195,
37367246653378562,
42908736213491791,
38392068971877376,
48048418283106985,
38844811541041245,
38932233968659460,
55609278043527268,
36225412095756501,
52391386137256098,
37458456564011092,
37876794220857455,
38677134177933500,
36698229290584547]

def segment0_13 : List Nat := [
38634425046677613,
37842244882978823,
39848311532230686,
55644453980881084,
41611886231533833,
49137913744909027,
46095351850416501,
42415990243424747,
42579559643658377,
39740757279589103,
36769515681486889,
39934263239403555,
37893611782041653,
38054038847115759,
37422610196637816,
44249092578720085,
38457232706934886,
42098378066981593,
37844840118401230,
48925278353217879,
40183551123974575,
42134180922884827,
45942810169473155,
52479581173178919,
54061243446634651,
47922328265404485,
41186477284860122,
44705079164475889,
38037390121691153,
37948394362149351,
38424392367298626,
45091517668319716,
44950561074157572,
38159242691396006,
48678671522982236,
45127791959945339,
44704949636704691,
36371865539277301,
37739372657444909,
44441625807657697,
47009191408627810,
41959419723090382,
39322531970181496,
43085515801587723,
47221836606372563,
42767807934403089,
39512552380561696,
49209734137901759,
36123167240468482,
36767877928442106,
42541101493117108,
36222835052237180,
37232187313746650,
37788741877277780,
37973498265600003,
51000413410915161,
36944201035886700,
40233561441476839,
36435367339178153,
36679777411057898,
37912184241707051,
37560661944976485,
40717999948384290,
36434597723253565,
38659507989219562,
50930749091742831,
36370393192921629,
55134817687233623,
37023281148174353,
51247502981345301,
39677767257907409,
54152617597122614,
42545483739799610,
36028823822386038,
38410864306499692]

def segment0_14 : List Nat := [
42696503147461499,
36142039076337823,
36792377230383485,
37525046374957118,
37516165698469914,
36398232938684581,
51106250020184241,
37392904595654671,
36698229290584915,
38634425046677613,
37842244882978823,
39848311532230686,
55644453980881084,
41611886231533833,
49137913744909027,
47382879190595957,
42415990243425115,
42579559643658377,
39740757279589103,
36769515681486889,
39934263239403555,
36204761921777717,
55715007585065327,
54120979657029791,
51035491558043765,
36275675218487351,
36962806465966255,
36312394670360612,
42450249201308017,
42178064978471188,
42326860470565023,
44060368801804379,
50355967371747475,
54133727254639239,
41237720652333867,
45078200645665599,
41309459625468968,
44076065988633408,
41203007970806828,
37093452853883714,
38198815443523877,
39607597267654738,
37057995154747765,
42749107841136838,
40514962221693035,
36123167240460292,
36767877928442106,
37789433316647092,
37931802576289795,
42415990243424294,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
37826129494776057,
42098376430834003,
37331057926387815,
42379706485653853,
36900298494772231,
36961663996198932,
36821451063568838,
42344608088267105,
36154949013022758,
41941851695571312,
42717023352015087,
50596046547452282,
37893658967650674,
36082432927850868,
40303734143692800,
36576877992816748,
40444642055047547,
36706826557040818,
55679415082408293,
36890995627616291,
55503743654855777]

def segment0_15 : List Nat := [
36944201036535817,
40233561441476839,
36435367339178153,
36679777411057898,
36735603209066539,
37207826556258403,
36257796261853187,
39653243541782747,
38336525938731030,
40514963772671055,
40059520768800908,
37242778425495726,
36366132445239498,
42362045739560023,
42065529386745884,
37634119626198064,
37685701034883111,
37524631560868574,
36698227801593956,
36137605851113519,
36785889648990589,
54191604144777518,
37631610409111562,
37267870258280450,
51369350792637305,
53524020386804710,
53571934536866658,
37946672170084518,
36153214600585287,
36557448072886299,
39337992992635107,
40699342981515440,
53254403130083447,
45537039504029852,
51426859548169175,
39467804503619721,
53466755011961807,
43337106899761311,
51531863529833297,
39150139622787411,
52884468373650412,
41860033205615042,
54239574164425693,
38144276199121071,
50735864564883621,
44562390721073236,
42855021792667686,
36400493609687533,
40957778865391909,
37982229653939121,
42028634802493561,
44527115005453283,
43963199796221961,
44671476004028861,
38547874271324207,
39740757279588715,
36769515681486889,
39934263239403555,
38579793180389429,
44737839665033615,
43576833719629834,
44249090976020949,
43594151031904358,
44318970110607833,
43611468344244327,
44389347461583325,
37208066248857704,
42344606888779849,
39185281056716914,
42362045764801511,
45636743152484488,
37668169229748656,
41201717186754981,
45163988485276521,
36820612933241326]

def segment0_16 : List Nat := [
42186502239529313,
47009191408103862,
36260726666918350,
48751393192708535,
42996559043093007,
48891417590784447,
37526679791216700,
38088611794524514,
36644980118988838,
42520451196926317,
38547202829791340,
39740757279588715,
36769515681486889,
39934263239403555,
36204761921777717,
41397163812843887,
36155044500551796,
37789433206133772,
40586693710970883,
42731473576729213,
54219842450561033,
47170949561014568,
37507915086893067,
43861194028835490,
36576877993777462,
44846718629861755,
37313940213181131,
36223533675843627,
42133930463254872,
47957513002506331,
41539541916186764,
45056321674013311,
43772580453419353,
42661302913061367,
40973243402668231,
44791261999329906,
44792214275039862,
41219007755809188,
40343307755010622,
45128399832242477,
42169921798765579,
41274275655465119,
38195988380555720,
37353442423506944,
50491695670220824,
38195985977681968,
42889751678294219,
36034202018211963,
51598992769014150,
44141389462384640,
48625860424500213,
37928753124465290,
49066849350469670,
38779527333361833,
37278781656445015,
36503846793984373,
49278161338517743,
41330084574361972,
37914442595823627,
36066171901405695,
49155025548615927,
36457024833703941,
36082993647165482,
37072319969767424,
37918355046476331,
47484514380808195,
36698228821708965,
47466973663717423,
36785889682141243,
38720496569145368,
40374085221388363,
36082432857892869,
38195986677526528,
48942384209320586,
38937101277886549]

def segment0_17 : List Nat := [
42820764516554919,
55539841471613987,
44092953045047948,
41220760865780565,
44968145404504133,
41605923881574755,
36047239777048719,
39811143069419731,
36030678269237290,
36116947791882462,
37419568604084234,
37491097366376789,
40447382496397344,
42134180393537587,
40524428664846361,
36366622050585680,
36647555966281784,
42502783080962413,
40236216717308204,
37400987543217166,
39142794854150311,
38968112158300997,
41149962079518883,
40341949496506632,
42278387980935469,
37929262644812022,
42415990243424294,
36751889127381032,
36644885209552963,
36963089845245965,
42485215217627342,
54274994976500446,
36402133490233412,
36311723845724349,
38828954018191729,
38072043279429639,
36028825200881966,
36750377470998606,
39881597847158851,
36030609499797507,
36116947791882462,
36855956634302474,
38937101286537533,
39794908516915367,
41220760874230051,
54292553029851644,
36967436441086052,
36311004816223046,
42344608088267121,
39952172364548111,
38289521788450816,
54324698686685535,
36086512790469367,
46144306541962257,
36035111227002883,
36363594094352959,
54396954959937746,
39881597714198563,
36722099230259203,
39726063588913496,
38280600960541652,
36363590655093087,
39479588690790445,
37278778628143111,
41913102866503899,
42151319973192673,
42925363756134791,
53430312566978615,
36037268091615235,
36627047024871642,
50404260182639051,
36679711279452474,
36909043310934239,
42210795643834936,
39863894478428227]

def segment0_18 : List Nat := [
46169018712789005,
50516143275182899,
54466623567416342,
41540040229562513,
51407263568120317,
55880278024082538,
55774688392188774,
36472157904769640,
40145567847516553,
39655547334802545,
49011909109768569,
46993182198354511,
43952411992875220,
55962524528785463,
41834820704350323,
56000386855325703,
45745311001553003,
38834965442537641,
54519645231733786,
53235462621692051,
39726060803990114,
51301737387600852,
36029656704658530,
37139020451084416,
37948391182919699,
49034157896505530,
55539004279722597,
36701466883958849,
55679415082408293,
36648759997425940,
55644453982046573,
36384859242551414,
55750058570168683,
36314542423869610,
55715922103517553,
36208971343394904,
53362069219098991,
37459066507856299,
37876794220857455,
37392904596691132,
42274102400299859,
37208066248491100,
42344606888779849,
36370393192151154,
42908736985414743,
37633878408249351,
41379308731687768,
42069928765653538,
37560409397464112,
39389722023479529,
41470318917441619,
41210597895485540,
42098377731568489,
38615186896271514,
42175690237813355,
37861099706175539,
36755060146976802,
40110760629725388,
40727675300028813,
37807480415631363,
42980141655539900,
42120489326428815,
40780251722731597,
37439070238306625,
43049326473654287,
42257162266400914,
42309534345433088,
46182623839627579,
36400493601267749,
36204764010874896,
41397163812843887,
36155044500551796,
37049874688203823,
42591094730596517,
44144199785490561]

def segment0_19 : List Nat := [
55644453982047221,
39169818988915208,
36400496730290293,
36328320771754033,
37242782758302813,
42072468959180819,
51668852090610736,
37584340398098461,
51035493663748959,
37056454168602900,
50389238512016215,
36317892003330530,
42414933891109233,
36190193460144163,
42362045630302563,
36717495163912481,
53927286915252599,
40080440313350571,
47237248067984381,
36241294867818502,
47886656405760160,
38536004379158594,
36785999867199499,
38198460469631129,
42767811320077411,
44164075509512505,
47308353415932927,
38025519917959253,
51706323667212667,
41980377469803039,
38057542509939703,
40979777880559710,
51317836857416306,
42610783205107791,
52430884285166372,
41219377068587068,
41574316685342819,
41874652121540875,
41993425146350547,
36790917610253131,
51548029438300512,
37052085284029304,
51598991334408192,
36142021262112896,
42679270522478973,
37122227104909397,
50596288043039610,
36926300632050055,
36205081317818714,
42717041928933746,
42767808429391872,
38018870216751122,
42785004945680763,
39582642462674946,
41190987112551455,
51618432518164820,
37773189396418902,
36822257872077458,
41200990078236690,
40289286407558002,
42090182862685048,
42617966152139638,
37053954882548054,
41714277358239909,
47098237123037685,
36241294868282084,
41167305698490528,
37719872452651298,
46779439878652007,
48926800214763787,
46608953325525625,
38901796220692555,
50138161321357821,
41098671412181073,
51774922901015039]

def segment0_20 : List Nat := [
38219548993868172,
42679270723672091,
42102509176838790,
47132167414917761,
37123859820437535,
41641316912253818,
41482762095507503,
46095181631732156,
39640512944957672,
36647547386784011,
45778262299900330,
46957532821910107,
41219334144168991,
37209122831680293,
45762509517959361,
38124818851621463,
37916427068549671,
45675682605401189,
42120489326428815,
40780251722731597,
37436276563407169,
43049327271546895,
40641386350082566,
47024935596251472,
40203419816003818,
36998171167707206,
39715297168685575,
53236859249179469,
36037250949759316,
42387997836163337,
39732867479825440,
55882456462726254,
42907345132030260,
36999737883902270,
41263409539920065,
54642253691783287,
41976760772023408,
40014273728991630,
44899537890484612,
42055016198718566,
38935873040517428,
39952173806911488,
36820608864987459,
42098376430713185,
36909780761382923,
42838012865973026,
39884458094685216,
41641314395308348,
36084984754346204,
39336996493066455,
38600650392697032,
44214162998569360,
49086580690782834,
40233561442367950,
39723757602287639,
55962522423644215,
56033673230887019,
42717041929195898,
55459651537436672,
38439160884801770,
36134583678527726,
45197206915641438,
44933866716828713,
41555665642663022,
44863446391439858,
42896768845395048,
37717647572329432,
53254403725082727,
36592460738533406,
39740757280166233,
40604784134273869,
36724629122913387,
36031421463739448,
54661645248096522,
54928465824480318]

def segment0_21 : List Nat := [
49106931373701512,
38797164575588659,
50954078213749582,
55016435752798349,
41632244948916809,
46976499435281548,
43037423672353596,
56403883913909390,
46868934976881716,
45215312781508994,
38124823222833277,
46356210702821498,
41435982121616521,
50913138153652370,
38516580925583671,
49144246929779086,
56477329832832145,
50964945374065225,
50426483282303802,
38059030476970508,
54783639531950700,
50234970988851239,
55988353527739504,
46769671577539326,
54967666326905058,
37527485617375624,
44210239460868206,
55820925941664501,
36627679202715770,
49421504371209321,
46220249666783659,
42838015098061417,
39483987655780399,
37278778628143111,
38127619673651227,
46850028219769457,
39548850046193687,
55969860459501615,
47666546195255505,
56532820831251506,
43998531388306471,
49491881419454525,
43527983915552883,
47520128238115391,
44232392484313750,
36525392211716864,
47049083040400023,
44902887663047154,
42934181443154296,
42895299954969078,
36030214601615529,
36592460739312356,
51634572698259801,
36619037337368703,
42063777398602031,
46205199215864452,
46608953090333657,
36225583856740515,
50138160394428578,
44174932980600983,
42874452333844795,
41131416138358969,
46779436120469613,
46414674151020616,
48679185146791043,
37612463388260469,
55997211297478731,
38018870218619471,
40374086279442811,
37437942243258373,
47554833057875983,
37826107862649130,
54699813505677410,
44279834406328616,
50209757109551155]

def segment0_22 : List Nat := [
45780101704567449,
46571269232222811,
45723114977597661,
46483370611530325,
47556414269367013,
45850874535316008,
54788588780546394,
55927793803907111,
48308607604973777,
40233561710039047,
37777724978706484,
50158261613793626,
50193042287886336,
39424528979368232,
42169107084307238,
37421500508379357,
53342411648570091,
36679709337764818,
38034986260654303,
36258072452209232,
45264695594064091,
53342447287832615,
39004599666869027,
53254400470603879,
49171972474739538,
42048281001531749,
50982457289212707,
56014399026184538,
55847254575240302,
37297384455144552,
36980557930204259,
36504396808338106,
51035130252337391,
39733175636988253,
51379152432604292,
39952172336223078,
41447620128403847,
37210488807761977,
36091584422046052,
39336996493066455,
49188105105772557,
56495831683507261,
44940479331795156,
54844009479621456,
46910475502002187,
55809873369374954,
42645539288420964,
51379149018969222,
39009351138784360,
38280600465694805,
36363591284261215,
46378922984278061,
46888151734377209,
37111395557734587,
49525431413690411,
36461036418857109,
40374085741676795,
39443862978267434,
51495713024706766,
46654539524420177,
37279912634058775,
39253536274610411,
46761020928518765,
47552616180294068,
49314918658593320,
42120489327663694,
49384703304192077,
39884458094685013,
36822197910774076,
47677118554528036,
36243142789673723,
37685754638006648,
36472159313424768,
44251917282503054,
49473233741062913]

def segment0_23 : List Nat := [
54817769582621055,
46910475502003246,
55809873369374954,
40289288017580644,
42090186142368632,
42617967705604982,
37049874664599894,
36820608863961954,
36231495303573857,
47604817876220034,
46908211617764401,
55809873369374954,
40289288017580644,
42090186142368632,
42617967705604982,
37049874664599894,
42019332439484416,
42274326195703887,
39811143706896451,
37049874690193408,
38088611794722981,
38868466461222967,
36963890206159333,
42861962297796625,
36684665825860077,
39572205664917547,
36400493601268203,
41190738538727473,
36121226262905329,
37900982224615595,
52655819551953391,
36241294869056066,
37876795961348256,
37392904596691132,
42274102400299859,
37208066248491100,
42344606888779849,
36370393192151154,
42908736985414743,
38424426728143272,
55591552009034216,
46710967090381089,
41359517355260720,
42784961941649535,
37702977079552093,
42696949297150434,
42063776208397359,
41210597895551015,
44881279242623849,
36599366979176942,
55856518059747673,
39532880571153238,
37920364474544633,
43842914715408388,
51563782258526707,
41520076167918640,
38230810079690871,
37916427068021004,
49350079819363429,
36486531067947594,
55927795414767851,
54907025125218661,
36707045841400663,
55522300839273576,
55495363030864988,
40163188821991424,
36531059732691591,
54890567235177560,
39679522366405105,
55769029537582189,
41086860262453763,
55988098867343629,
40602770107220006,
37828294812423275,
39670854063448273]

def segment0_24 : List Nat := [
36030773685533030,
36504671816268106,
54923003351331055,
55805034224627723,
55671194956943730,
55489023650759770,
55890667486050304,
38090304175831073,
37631610274835535,
36542226475743381,
54859785250099577,
38201777751003405,
54731760575859748,
51623050358804995,
42048281060746110,
37630648021799250,
36769790842094226,
42715942392410122,
42767808429391872,
38018870216751122,
37893604114442619,
38228603414042968,
51106109494192513,
42547562376956248,
40077113597972818,
55741619258958038,
55492652746851422,
51598990705240064,
37351432361965601,
36719403588399997,
36048407948892517,
36627043927982291,
42334453822515552,
36231541382469703,
38210589903550594,
37630648336373787,
39994744407021654,
51563783356822391,
36030635613415486,
42344696047400997,
39740757782849635,
55988098892404736,
38817523998733414,
55706486418105428,
40770289881056338,
54677575251792994,
45097905138262473,
36030773685565688,
36504674202827549,
17790706708719]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 11 keys) 11 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
42653135969213274,
38817520838451238,
55706486418105428,
55433983250567548,
38650677362251837,
42626581340064879,
42054585847874611,
54783383020737636,
55522778367373470,
42406739083190628,
53905606646137952,
37789398847554520,
53853642377209856,
40077963471001757,
50138161321358333,
36196635945275476,
37773490208663907,
36048407949314905,
42662530141194451,
36153814927161702,
36627047740889446,
54966211695484953,
53958348111981231,
49249249796638854,
47922328815239853,
40903919924369474,
55890667486299123,
44158577480325978,
54045146492185599,
38210452618039320,
41975816449631288,
40077113597972633,
42441940601577686,
55700026810913882,
37055057813815662,
54995089285447841,
36646413593164118,
36048270455412928,
37049874193055955,
39142794337656997,
36188501133561867,
52655820903526755,
46179669858331144,
38088612017461285,
36213458376510018,
42520455802083695,
36788379251312689,
55679416390458459,
51150011299997734,
39002186434328872,
40059392590526734,
39040969920407799,
47431104369826248,
41203005509006379,
41520076167627418,
42556203838496887,
55685741583476843,
51027029140353886,
36036102055990372,
41931860783282285,
36153630717857815,
47382879191398919,
36943741277391707,
47393529829386629,
55944950545994859,
40937481651806299,
37225164694229822,
40289285596855386,
42301257873531988,
37791281310254168,
55573880487641088,
36576877994489914,
40444642055047547,
36627679202203791,
42626203064011881]

def segment1_1 : List Nat := [
37392904595650676,
55433984737299283,
37155479549532250,
42661301301810271,
36417595452682245,
51211611028869125,
40524425306761969,
36508802647952464,
36647831179733048,
42502783215268205,
40236216717308425,
41394753442773852,
55776888423096997,
42716923684897124,
36858834009981028,
36785889673804093,
37193102687565857,
40303734143692907,
55046542897528924,
42646861618067467,
38351738792726530,
48010229656595119,
37670739276790038,
43084638629865642,
36030215617071272,
42187532922059101,
55138833713217834,
55526755821516839,
42293561284305748,
37791281310254168,
37278778560749568,
36945643803169628,
40145566272936167,
36669555510470664,
44722760578165128,
42899715941233006,
42864482838323558,
36029657631596900,
41183488153591825,
55134814554063345,
39785926316124549,
44527112882780649,
39567944644761609,
44685322310662635,
37281674635636823,
37141820870633789,
45679325815265667,
43066930467656077,
43033374381630185,
47435044968541025,
47364695892947598,
45282289572614900,
46148533452729023,
44302049291299239,
49458114513793725,
44849081252872614,
51357286308682320,
49310899248646568,
39020269303615647,
36231623225941051,
44584148694551645,
42895045708727432,
47360245148365174,
46804873137889764,
42859809771852930,
37788962110218596,
36118244226009088,
44687305101768810,
46919625506456127,
39321860622784944,
36785789631441615,
43048861874411610,
56563959544982271,
36067237450733592,
56033673933285623]

def segment1_2 : List Nat := [
39451354506719237,
36293367298283726,
44473107834829245,
47554833057875991,
38127619674047058,
46831387491869297,
45921184063965678,
49384702524183086,
51263951591455584,
36034613114913092,
37670739276790038,
42363359002044586,
37896784231551018,
36102352855368060,
42646861618067699,
38351738792726530,
55152657190628015,
47393677405146205,
46875276258591206,
37899102159876486,
46804873137889764,
42859809771852930,
37788962110218596,
42555963462483968,
36190227723163652,
36231622772689251,
36345636991281325,
42520452647637247,
37313671092851048,
41588195132969338,
37227806157426693,
36679778153183420,
36229758623371271,
42330016916366426,
55594370564854130,
36873222369304936,
42274105017332085,
37612463388260469,
55715003340619851,
36067237450733592,
55732287488190711,
36900298492997637,
36508803428388884,
36416280613431737,
42414933966841861,
37685615055824931,
41909064057239934,
36123261532799218,
46800508870480492,
39670568509968642,
41677942871456500,
36434596733137167,
40995162692268214,
45865803710699596,
48018666756457010,
55877251683758118,
55521851191571048,
45076442401219044,
55594368477892866,
42718194070929896,
41714277358239844,
46919625540002293,
36983063306279281,
55503743126348147,
51284271784990870,
45020879058407435,
38210590376982841,
37630648336373787,
42102509175296073,
44881447206523521,
42507060236237114,
40426887805205113,
37283289426284725,
39336712300028223,
37564232430903606]

def segment1_3 : List Nat := [
45234966048958829,
43526909526616072,
44668288466199103,
44196083719432501,
42485215219133037,
36161555176323178,
55732287987532144,
40518792287781106,
36542389305531472,
40154846892816823,
45303927143904369,
40765546528209045,
37261445847688294,
37052057078186429,
44461973894799525,
36404547133045476,
37753708226113713,
39412776971606370,
36930030236233795,
37735403517044900,
48854686405180129,
36909780761382923,
50209760205159202,
37759059457448157,
37911730697306834,
45759363273168950,
46641646566335063,
45727257046747695,
45675682605400661,
55121861739100717,
44389347999185467,
44740993954548149,
44230520075020759,
41296850192245605,
38089174058193829,
38868466461222967,
56387990499381733,
41258119142549969,
46813859755022455,
40752791389547160,
56352840419447076,
39305368779069908,
55785440854343939,
37086278223861971,
42309801774438695,
36803583589050613,
44633209245496409,
38901796219602959,
37982227052638717,
36611883122563504,
37668169221142831,
48733576732817524,
55890669709148551,
46361950817372608,
39090147333803145,
38034985151768590,
47414588181879271,
51356908849806398,
55688608942268840,
36794573785322344,
36786957742024740,
44302049290348552,
40444645889315517,
41746344893470833,
49458114513793203,
37621568953022651,
38794232353718347,
43049670603549199,
40374088912644863,
45353834663102493,
56033673417336977,
55195941783841856,
55839910061806137,
38483302755104848,
54908470977853510]

def segment1_4 : List Nat := [
44473107834829245,
55016512658247703,
38127619674047058,
55066955128093297,
46325500557326676,
45850067098859670,
42120514933477971,
46012933503885389,
55230102519658896,
46153684460718643,
44232366718708301,
36525392479990528,
36224220812968437,
55805593985822790,
40163184078480482,
36627679709444148,
55433987975568489,
38650677362251837,
42626581340064879,
36667872224968973,
44722757925118472,
42330975967916398,
42858982595830152,
36029657631596900,
39779102400416037,
44527112882780649,
39567944644761609,
44685322310662635,
37281674635636823,
43860498341308733,
48892079664921125,
43017604357423629,
47220863930499519,
55262055834462672,
45005330251442218,
42894200698532238,
37896938851086822,
42858984354464260,
42822647138132324,
39094142302683236,
36398714180372671,
37882017485814035,
44811116292119614,
45708666137192691,
37331333320229371,
39591621491521668,
54982018135765019,
39530424284743998,
43597046896503289,
47820039177210277,
48364957498097700,
40094130958625170,
38794235944252083,
47331186348243587,
55016435752278157,
55688676476312137,
44722757859045386,
42330975967916398,
55032790798582441,
37509600291853223,
36029657632203260,
36101356272724016,
42274101888317683,
36310452619288593,
37348717956835697,
36576276509347913,
41641315301075260,
36172670198734916,
46531505404524581,
55880192092200996,
55521269157901414,
37788741886223188,
51106250020184064,
38111985331771438,
55732290583616347]

def segment1_5 : List Nat := [
51298986511991039,
55997208302044239,
37639445244733716,
50951171355399008,
41992875241786438,
38562072229128250,
40163184879170271,
39058029945654008,
37753708730040697,
39412776971606370,
36930030236233795,
37735403517044900,
48854686405180129,
36909780761382923,
50209760205159202,
37759059457448157,
37911730697306834,
41296850192144438,
38089174058193829,
45219245623257143,
38124820538191997,
47736717446424683,
37948837604123705,
37296319581133119,
41219008250311779,
44177046054381835,
42379705386649915,
37457036879849635,
42274101997586543,
37366395922890844,
47994267910520911,
37053327586572313,
42908737991646039,
41430208435810684,
55856385660919885,
40393703659944388,
36134582928046167,
37436214946777122,
42485217139767311,
39044474316224618,
45024779492953183,
55292336159095255,
39353789053054045,
36311810957158841,
39217510247864689,
45353834662709776,
41540040221063313,
46023884386441725,
42450693772310847,
37052055958542343,
44461973894799525,
49400378920728720,
42662530275348785,
40180855058141286,
48820086081192667,
41242381198137813,
37492035338569747,
36241294868531338,
50193044179357856,
38140848115364033,
47923454275687125,
36102352855586882,
44389347999185139,
44740993954548149,
44230520075020759,
55313468874367845,
52444878889992621,
36997373294883034,
44562393807850581,
41258119141255690,
41168022165215351,
37722072033749282,
40022485659435111,
37246000461068348,
37524623721998693]

def segment1_6 : List Nat := [
38158405353596934,
39116853720699267,
40059392590432292,
39040969920407799,
42328844124375441,
38618765743079495,
36505556705966270,
36224222758197254,
38073163109845026,
36116948569198951,
36349435952789584,
42485216981440767,
39044474316224618,
45303926597389407,
55401500729921541,
44603270517367217,
36174012015983156,
36961664000913445,
37058738837924294,
49439175635671895,
55809732922487901,
38773181608805474,
36943741457600599,
37576953067926257,
42336339131128212,
42301133914084442,
36029657606997080,
37492164732803162,
45151137938023163,
55629569509732742,
42928045158257162,
42858982595830868,
36029657631596900,
36296881183311916,
44527116011794793,
37896721288337417,
55732290600655343,
36644979031973937,
42502783681438061,
44827777275232392,
36542390613801424,
51404636351789495,
45303927143903631,
38601759182850629,
37124221709832588,
37052056533627429,
48960290712395941,
43245898209929264,
37841618040545489,
39477195571664926,
37278779533481991,
39848311532238900,
55644453980881084,
36576877993519110,
37560657415129467,
41927463148931256,
46990750180947991,
41486869376920003,
42981036871770619,
49401636154202255,
42662530275348785,
42257273120770924,
37209125817901091,
38914355585530062,
48995071437652701,
36228573706754407,
50138160394428578,
39923594433210663,
48731200197738611,
43840647023894800,
40303734143693299,
39871909241622744,
55539004279856038,
45216084929456193,
38124820538191997]

def segment1_7 : List Nat := [
41135797115758699,
40586773093021805,
37089577518962760,
42309801774438695,
36803583589116781,
42379708624761945,
38158405353859235,
42274103943653763,
37366395922890844,
47994267910520911,
37053327586572313,
42908737991646039,
40990456196723068,
55685816538505479,
42999693357111700,
48115763013392758,
41629022618179786,
44914560750332417,
43438802778173621,
36105722069518769,
49469683149469718,
42450246710200513,
49523716325169917,
38410340320784587,
49575159090412289,
46113613548319047,
39253493308152332,
41752881661755446,
49630438146837252,
42522393974419793,
36722301485611015,
50989512849040212,
55890667486109696,
39361059143917585,
37052056170778693,
48960290712395941,
37033072130762800,
51106250020184149,
36225583856437263,
52391386137256098,
36194437052305458,
37753708649931107,
41219377068587068,
36365595088345893,
39406936793356642,
41326149901170755,
37297384455874629,
52461774771194979,
38920195763800161,
48854689105998557,
40304721675917533,
55820928483049589,
37762357721212993,
37911730697306834,
51425146900551684,
36153627278145574,
36577273532528749,
40093039674317179,
36453019625281609,
36679777411057915,
36663623579523115,
41257121874389161,
39444284659200005,
42345388283302094,
37580061938821142,
55559598549138271,
39353902474338323,
42450247120617525,
41186246186991623,
36031839366452317,
41696496529635365,
36363590604687459,
42980244789594157,
38088036487039317,
36469195169015846]

def segment1_8 : List Nat := [
42520451196502375,
37879129101576365,
42169105818364990,
36593619578296477,
42116132265732441,
36383356077811720,
42432414206802283,
42541152898035799,
36698177832961126,
55927792818971748,
39978921881983002,
42661305026652251,
36671608846516817,
55845227919283058,
36962060623627126,
51724122939662374,
42591094730596732,
37173294601578625,
37244282851111765,
37017043330578490,
42520454736728085,
36212132362070189,
42274103943653743,
36159321570760724,
41623863112685932,
41361952699183383,
51704596015414077,
38315878202300489,
51791929868575615,
55450794106998813,
55001209693613138,
39390399204355124,
37884215454441489,
39353793406868542,
41765388632844690,
52834454951730099,
46321525432897933,
51650971164185683,
41186524898505830,
42369341693440053,
37717647299437436,
40295598369454183,
41184760510455812,
51090616385352797,
37796014448173416,
51598991242297344,
37138917220358466,
41219008778823699,
37981976418494859,
37244284931541109,
39019649271773242,
51211609510865761,
37331058573832297,
42274103943653725,
37788763481012257,
55890668693829975,
38808929362686832,
54874103857728303,
49212964372289756,
42134183656870965,
39389609063006259,
54910370570371889,
45377198438992705,
54769049528495017,
47892899672947016,
39020271987137451,
47946724215656608,
52461775841735461,
42608597068270233,
51158862304359283,
38410864463311127,
37894034150300539,
38316014575835278,
55609436424809343,
42651139925102628]

def segment1_9 : List Nat := [
51090616356514136,
36029657608085864,
38565276057008256,
37916310008761055,
41695568297957502,
36363590604687459,
41502999315941473,
42031126721716947,
37173294599872529,
37244282851111765,
37017043330578490,
42520454736728085,
36212132362070189,
36929481985968495,
37386393543436452,
42414933840776019,
37632812716316790,
50632709361548124,
39888608089991239,
51704596015413595,
37841161855610931,
50367787424309314,
37489937792178396,
48890715962701898,
39588320440133752,
51809721095335963,
47981519466578018,
49663884042318512,
36031839365867826,
39356786947631215,
36398715468040261,
36204762555451408,
41645584780886383,
36155078013048975,
36706896275147861,
36029656704603236,
37597088175437884,
51106245708466515,
36142021262133263,
38843650544785789,
55523483120898264,
41379420393212073,
42259524675103013,
41256941888151552,
40780141064270704,
39108961106059438,
36030215646466358,
45319028239296915,
38584217236441273,
44985910752291487,
55802745236040213,
36398233345665082,
44845257577558193,
36293410193872905,
41418663366003049,
36701466882451567,
44597171164932453,
41183488154220569,
36118245555601905,
45285439427278954,
49173839628729023,
37966849845450778,
51739265453173593,
36225583856740515,
47886652638519458,
37703379505608785,
44527115005452393,
41131416138364988,
41574314025658477,
41607470036822283,
41403942160693987,
39057618253756888,
41351173680664953,
55574326015508670,
38987729161787465]

def segment1_10 : List Nat := [
39817500904863796,
39090148806108007,
37366551523323927,
36134582928046159,
42242198038071638,
44178987152474121,
42961143456234584,
45303926597389167,
49083730594572549,
39338923478422015,
39547587153438728,
44668288466198575,
36155336534219044,
41623861569274220,
42538396774428981,
51460202461997501,
38600668684998966,
36561554762117520,
46267665781668251,
51530891927284177,
49686777040996978,
42547466499119822,
38726217146519606,
47957510720247883,
47450464514455992,
51317834709837945,
46134203121476082,
45128401623959975,
43914565943225097,
51406515407444648,
51308607401845884,
56140256260605050,
41210737248123095,
51282842005627753,
38527532062111861,
40374088980293739,
43407508412798980,
55456627381251200,
42239073070772418,
51495716748699657,
40012191098466787,
51532687622525774,
51449416904691881,
41274450378989873,
36398233618736250,
41359513911083185,
41659062035396647,
38843650544785704,
36663018059534420,
36228152527296686,
38721037147812087,
38828345458901099,
42191878880586479,
38708533038180652,
55681888913912560,
37789433208184870,
44461975459168256,
36619037337368703,
42063777398602031,
36241294867220713,
41187887181772960,
42626907040723129,
42556206061270133,
37981976418408694,
44562393807849589,
37049737308481574,
42344608600134487,
41190738536474680,
36118245555601905,
36208971343394904,
36929481985968495,
43374060311079343,
41993313577915515,
39783294681917497,
42731472955668969]

def segment1_11 : List Nat := [
37384297687617586,
42274102400299859,
38108893473888276,
44685322310663003,
41467514472554587,
41606133362244030,
41363053463324980,
51460203786337085,
46060427958020777,
40444642055048043,
40780190875732849,
40376035036178647,
40374678359021725,
44353596136947722,
42309828766546059,
43620607410221155,
48488078553552897,
36363591697490725,
39920803727880385,
55682955876348019,
41396565449197579,
41274450378695796,
36030215954355180,
37208968283916309,
37596507222153289,
42028634803751283,
37348984246889443,
36101287485593742,
39654454856788211,
39151267276147041,
36757653071008752,
42299132668398280,
43213981478112109,
47906083645508264,
48085896167731200,
38511873700997444,
49739570217276070,
42610422126561386,
36101356271960444,
40356517912461555,
39008576617994299,
53560408124412906,
56198067770856292,
41359512858601852,
36224855029037095,
47886652638519458,
49738952814386269,
37349525412819050,
41400272106795255,
38932010646975581,
36224226776055908,
41131828723081378,
39690497933519381,
53571939323328633,
40359661997336742,
52902065885710635,
42881486501669138,
41993317403921469,
36616228496467974,
36671720702288175,
37813830063351816,
53681345586667739,
40780190875732748,
39723156436740311,
42310049255311392,
55680772115342434,
37789433208184870,
40444642055022592,
38529009159657562,
40497256243142763,
38579793180389570,
51495713024706959,
38090338846095443,
56280955695037519,
37210832828004428]

def segment1_12 : List Nat := [
51353442694533193,
36225687992502954,
41131828723081378,
42153403979737621,
38159243090743421,
41525024416573815,
42556204987437175,
37173294599872529,
42309535888902997,
38041650865514685,
36398715468040679,
39075414959392938,
44737843263881221,
44196512620312586,
55119664916941421,
37036869411920289,
42379708624760917,
37457357655762950,
37876794220857455,
37390843608537644,
42414933840776019,
37632812716316790,
50632709361548124,
42298737577543988,
51426860891196269,
55736869035623080,
51530891357460505,
43407414286092899,
54897253199105144,
42697037652867895,
56458372043576367,
46558883591960730,
36156050077085798,
48519860006730332,
47024938112473510,
38052991153158381,
45673061815261794,
46409124088648546,
36706895779617897,
36029656704603236,
38282512543643822,
47414583853474143,
43192055866428074,
38878826952835417,
45407923895336972,
38230810805258533,
36190313904581073,
42379705386649955,
37878608324304913,
42169105818364990,
44690193485003027,
41993317098232383,
37461753634482182,
48679187800490095,
38527532059940925,
40444645092391019,
36118845320574978,
36293367868821758,
36169848452315503,
48364959110060221,
37807146772851090,
48186984214239451,
45301229376346438,
41557906764628149,
47345482217929828,
38443474589229751,
47781668475669010,
52482606517218357,
45906020124408934,
37956026569939589,
37143592103745537,
42239226137280531,
42274324635324419,
42028412520579187,
37773018017738803]

def segment1_13 : List Nat := [
55769137049868359,
41086860261833104,
54996588322911271,
47327804144247444,
49421504203414193,
42538268201995105,
42995304269631868,
37893604131715314,
36671822984531970,
42540862370301962,
42334136921923882,
42154025294725984,
42721491449200978,
42591094730596513,
38282512545065089,
50138163477483871,
36194437052043348,
51141499965972835,
37566704931004423,
41606133362243902,
36577136413894959,
36785891821500795,
37491542785241417,
48115763944747082,
43207328689871050,
51809720931201704,
37261032285771902,
50350343413953401,
37842639030196382,
39740757280237911,
36822317996742719,
42010578503362913,
39011592008079952,
38932010646975581,
39091357897195620,
53853642377210047,
43192055866428074,
41187887270510937,
36189696116365394,
42379705386649955,
37984161440571409,
42309537432209525,
36475946307561661,
51247498324459879,
37576953066915856,
55134814545662815,
40869646378834325,
41993315541873599,
37356982261958766,
38878827245482877,
37514530192162828,
36232009831490210,
36169848486623694,
52867975158345917,
37226947289651525,
53958347053283579,
51582989244406086,
38673135080481467,
39869729856109139,
37772994663443364,
36052231719704642,
42614970399631571,
36082209580822528,
36505524090708034,
41030888294545881,
37630832668636161,
55794546816041187,
42505798173769942,
50158416207470958,
38282512543252834,
37823822916999519,
36053307072125592,
36363593100691667,
36821434160828416,
36627043802360161]

def segment1_14 : List Nat := [
39899395810568271,
42063803118035011,
37562289536851975,
51616085065521470,
42541136702623786,
36453199992848764,
40286150560729339,
38721312033755219,
37058799057692945,
42591094730596517,
37596520321886668,
42379705386649939,
36225583857002755,
50138160394428578,
36337193291814921,
36118244222609460,
37982123168147512,
42485216660574325,
36700383980783632,
42556203646101861,
39057618253744810,
39108220561873273,
40059392590526734,
55794546051330295,
51620964135360734,
37348717891936298,
37313946084104304,
47132166341708154,
36579542224324976,
41641316912253244,
47765920802791849,
51633239357405221,
37228245225068837,
55594216012723292,
36679708322816360,
40444642055022815,
38529009159657562,
40497256243142763,
36204761921777858,
37560409716394351,
36717495165601826,
42344611217185143,
37720181162317833,
42309800558202983,
38739806152503894,
39811143070307374,
36171149839093760,
55644455348248613,
38756582521217428,
42520451330832405,
42297490796144675,
37228243992525914,
37791281310778460,
40303733036576768,
48047343980951571,
55978813087850613,
39005056015555674,
37789433208184870,
39952173076883456,
36241294867757184,
42731472658151584,
36805954234394681,
55681615304772697,
51633658804924452,
38230810805258533,
39694476249410122,
53571939323328633,
38176067229001894,
36785786259485285,
36064626014148632,
40303733036577015,
37437942243258373,
36190161688295439,
36717495165090186,
42661300647952759]

def segment1_15 : List Nat := [
38096850792470641,
55997212975594575,
43054256200284224,
56458367698993919,
41201665199033190,
55890667486051177,
37368749926598840,
37313604840407119,
38624391866300631,
45638987813405291,
37705579833292881,
55503745743970409,
45934194354496172,
36399568287930919,
39868603236100657,
37948394404154276,
44271457852922155,
39740761709900531,
41077917888884888,
42239225723391013,
39937191822170235,
36154781723027526,
40268987182922208,
46990752047485031,
39746083392555127,
46831387374703203,
38795565769078787,
45903314293882963,
37808571471259994,
49384704923621564,
39547587155737440,
53675719592159279,
36931592851282605,
41589813217354074,
39618085545439506,
46154036648036397,
43476865487723158,
47572899238679181,
47697503709094355,
53560411049387119,
41396565466239844,
36030215952353650,
42556263523256341,
37313602855707625,
42028634803746995,
56196146603068387,
51545451580670562,
39005056015555452,
37789433208184870,
37596503774111744,
37208968285899242,
37242782910058569,
37604097679636505,
55609278400153939,
36225583856437263,
41131828723081378,
36196912961112159,
36785789631441251,
43295289574053978,
40374085204624511,
39443862976436228,
36190158961291470,
51641719368415242,
41202490108522789,
43671271111903440,
55636238044740581,
42872466810462512,
36402025101825087,
51572569412971182,
42309535402066923,
42475767419855983,
36474717926365240,
36161849079326755,
41589160977176938,
36105069480985261]

def segment1_16 : List Nat := [
36671758347707476,
55802745231385704,
55573878923272276,
39044474316961850,
41183673077378143,
42614670242107428,
36706887165251881,
37789400196883556,
37841617557694464,
36562911893854280,
39090147078355171,
36492612332562446,
47886656405760235,
42364098155626825,
37330636343667369,
43212225671166840,
54876320606200106,
46114944190986953,
55856518008971410,
37181457403455804,
54699935039339349,
40621383509684667,
39670568526904037,
49682387521928304,
40075197474425583,
41060763742734621,
56088175718077164,
49127072924246309,
42540458501190248,
41984611150127273,
36029656687824980,
44124406846687253,
47272896305042037,
38615441132056612,
42731474113796715,
37091217520791768,
37948836811047207,
42978632142100802,
55785442985285973,
42522126150277306,
36363593423516275,
38210593635371053,
37630648336373787,
41558251032793161,
47167815601818231,
40975159968522271,
37471631341675130,
39391198926987689,
39794877417194289,
44192138293017002,
52622294916592237,
45377198439365082,
38828776825869225,
37672939098299041,
50196322783133866,
39870817875339940,
38089170639997862,
37003694739499130,
56054606045097045,
51165606012690456,
51130352887616490,
50983052100597848,
51389305075767296,
39819699114100803,
51070614592582503,
42949974398277973,
51476561665397617,
40469297107005617,
36124415143105486,
37637099433429481,
51165606011675407,
51125428204295146,
37859106656272746,
43664846016741476,
53641765760349157]

def segment1_17 : List Nat := [
39178425668946214,
37242781768793063,
37967021376976954,
53535952815029081,
36194437052438716,
51035490552732003,
40289002586162290,
41911237302303089,
49723069966601331,
53763244661580783,
46627678217470458,
51215500819256143,
37340420285073578,
42608362019016999,
37050597060559190,
39142794337656997,
44146397419382832,
54029572827589621,
36276582425032834,
41993316178448453,
40082361844672569,
42731475187162109,
39830083644755979,
51000409208322978,
41982576118183938,
36504851370720247,
37313946084104304,
54063231018379642,
38254149487020102,
41588198337981299,
37286587735461950,
50596286878064959,
41168851036922218,
50650510579409771,
40945256711133536,
39881601111030621,
36700361391565074,
36122671746357364,
37584916124313755,
37772995456226143,
44087830709444699,
39793524912290598,
36084606012987613,
50367787285248066,
36594704671668697,
52659188694120530,
41807085039077703,
39020271450263711,
36671926093257380,
55802741259997489,
51721027390351418,
55890667486050315,
36614639921350998,
42063777398602031,
40834007772088553,
37524623881063517,
36241294867818502,
41131830879101088,
56091268359084052,
41202490108522789,
37067376437838232,
51776896354273323,
55802741259997489,
36398233345665082,
39952173135917233,
36276582424705168,
55681618542630981,
36803583589128281,
38878827245483097,
36843827545571340,
41359514100434003,
56119171713054759,
48364957498097700,
48097218883758864,
39882354097530997]

def segment1_18 : List Nat := [
39043341790730308,
55539008490540127,
45319028239296915,
38443475254960313,
47789690061097490,
54928487313075253,
40377298167355589,
37330636343666934,
42142504741865605,
48859336092688491,
43177077568027293,
47941494648892119,
40822997414138264,
38057543226340051,
36052617411107138,
39793524912290003,
37753398201092193,
56138074631633628,
39005056011360549,
39054654614741030,
41240413847355769,
39936858077206600,
55626591606347846,
36706887165251888,
41151388845261924,
39056173525106788,
37242778844995961,
38096592038967315,
37348984246889551,
37492204522108992,
41202490085194103,
38756582448374444,
55521184376260629,
51747734283169944,
37262161718008875,
42714713490552931,
41333872571863337,
44077613488327801,
54911659588719657,
46558626061695130,
55847287968211633,
36706886740943970,
37172289531454564,
46642791140408149,
55663129618620709,
36029656367046694,
36665233947068437,
42344606846709934,
36190227723147290,
37841618052702563,
36559629496959480,
41344906089873635,
38476095372277859,
40215935231444071,
36417595777435682,
38075410604380165,
36310727727818907,
49873909096454513,
42540862369976622,
38298192386838866,
51774921155619701,
37791288415479883,
37773491616954711,
38212040568951113,
37630648336373787,
37524296305956950,
51668855428680577,
37122544991180926,
50596288132797306,
42274325189070927,
39811143706896451,
45251569291354112,
42292613210984940,
36666552846660712,
37516195894845508]

def segment1_19 : List Nat := [
39568993207451748,
44597172397711851,
36296881181767705,
42274102400299369,
48154065666537482,
44755691071618146,
44827777274425416,
36542390975295952,
49368101150423479,
56246060696123921,
45146845521584202,
36207255487721734,
36706887190417444,
47225093843231844,
36029656449409532,
44125507512150064,
53853645154028149,
43875987196455595,
46813855535972869,
41542839789681102,
51141500587278975,
38615441132443668,
42626580786188907,
39992460445727160,
36769794804585335,
37542507172649084,
45056321644546155,
41032683384736089,
47167813999541249,
43848464649144390,
51563782258526707,
39215697244428565,
51686377834203642,
46235005413740771,
43842390691569705,
42404281400287657,
51424469599828924,
47202129531590884,
46147965182251531,
41473022294096175,
46957532485505517,
40856590975953175,
43656066601876461,
36415864287808001,
40235659836235983,
38444280209504577,
47024936581443607,
40220977640202426,
42960157504545317,
55875841382105962,
39110796983870566,
38932233985274972,
37181815580000356,
55644455860243285,
36384859242551414,
42908733663240555,
36282570358540355,
51070618963056709,
36805937097291890,
44633209245496409,
36241294867777551,
37982227209267360,
39337030337697913,
51000413410915171,
36207768344926358,
51211611565937007,
36531019026987179,
36381062074614880,
48519704612776558,
44705079164475814,
36153035060865300,
51229229526040944,
44827777275013555,
41924235895982544,
46619561746811294]

def segment1_20 : List Nat := [
51530890443707215,
39765893131831877,
37017019115410284,
42301546507661544,
40080278752342534,
42925243228568233,
55802741285163352,
38298189438462010,
42204754767588213,
36627679709452314,
38159240824996969,
38176067229001894,
51141502197568101,
38624444470220820,
37524623881063019,
40592844332722406,
42731473576729213,
36909780761382923,
38092950152084258,
39588320438801533,
37912475366184987,
41947477059141766,
37598826017846139,
37267750288283781,
50350343413953401,
37842639030196382,
39740757280237911,
36822317996742719,
36627043802360161,
46443775723129008,
53675721797214323,
56262740469897499,
46432273830031364,
41677942870354093,
42450248186999055,
36433615442864404,
37823460315216098,
38057233531124209,
37948392001610338,
39637480844564666,
42135168102064172,
41449923560529971,
53712091588796473,
42864203423023887,
46875274151170674,
36209978496987398,
55802742186938760,
42591094731182138,
36350946650073548,
47237246918891775,
37491070183663622,
36769793193922935,
37999354304778245,
39336713696462939,
36579593759754585,
47184656940286268,
41007773072881735,
43014890143435147,
39235515878758605,
39655547318731022,
49011959504331129,
46993180184578639,
43262072800968850,
56033125217843223,
39750490389680243,
56387062287317094,
36679711817562163,
39740757280119007,
36030643867621534,
52868461986080986,
40534011979360608,
52906458611122354,
49002374170778176,
52804049369823389,
43928938933931137]

def segment1_21 : List Nat := [
56508309964548277,
55802741259997220,
36398233345665082,
39952176046672049,
40570204703094912,
42101598889271689,
38879410082115620,
51353438205909383,
37058687306704910,
55681615925580631,
36491511644510468,
37524623881062635,
39783294684022828,
51739264915896809,
36241294867818502,
50138163624460448,
38689909587120212,
42838012865972514,
36845485839042655,
44527114938117203,
36792640268622025,
51774920268717147,
39285920860023387,
38159238736494886,
49881312786589818,
37278693873545518,
36949433560230195,
55856387271911655,
40396119230396698,
55890669709148247,
45934194354496644,
52479581173178919,
37981710708648624,
47922328265404469,
37581161855000794,
44774635027651423,
42864194728167594,
37948393314099693,
38422185978845250,
55521183248079332,
42522401040767162,
39740760568099443,
38709734706852347,
38266724168104998,
36829560515565789,
42028412697418081,
38351604992383099,
36785767938675375,
41947477059141766,
37630828784630651,
37127149300959526,
37208834108128118,
36031743798982659,
36751589264009434,
41014903087134920,
42169105819904395,
37280557566709811,
43014887932584255,
41678208785471693,
43049324854280398,
43262072800968850,
56033125156407319,
44447604062499027,
36682340185946119,
48097038130954598,
36402022584496245,
36204765118171152,
41645584780886383,
36155078013048975,
42082383075914418,
39952172336093522,
36047241106618496,
39793524912290003,
42204221269542957,
42169106086697011]

def segment1_22 : List Nat := [
36232335733729359,
49369999304200916,
46801574600782086,
54963972329281914,
40714592355410612,
42723482962465144,
42591097813499904,
40393643651455002,
46884759481790551,
43563536451320181,
48679187699243755,
43054533546498138,
55769138299312895,
41078630891200635,
36438605648819239,
40172266918623729,
49278163863452271,
43019330833836215,
46761021444518966,
43704800338084509,
47983838836736548,
56424403285797102,
49314918658593467,
43173544600186978,
48159777578797742,
46378977287895416,
48194980687137529,
45851280434528350,
36542392418625872,
42544676684169682,
38932010646974633,
39091357897195620,
39090150878111935,
36478145167239182,
41993317277796711,
36302240591554617,
42731475724349801,
36909780761382923,
55503744934257442,
44334932516608009,
42662530074327351,
44298747991106700,
36123496472679101,
41747265383082425,
40731976105404595,
42403725651138969,
55750063175326715,
45301229376677943,
55626733567639733,
41378069340244497,
54981322374147132,
47666520990796942,
36786953384322098,
51812243960682600,
41204878173980978,
42151901273860156,
46813856290812029,
48173909921966341,
37190767328043350,
41430208435798206,
36368670327228493,
42274874273667423,
40657967163162739,
38920246720444816,
48784165726436061,
44165108028431503,
37331333320166399,
38720634260650116,
54063230141870187,
40023005495007509,
42960157596445688,
45181184993051498,
44656343017763688,
51026860818047338,
42294950301991396]

def segment1_23 : List Nat := [
51062062378135892,
38932010614075878,
37597517180829796,
55609278400153939,
37457965461719150,
37876794220857455,
37392904596691132,
44737841670173523,
49461247826655320,
43844130366874122,
42538077859701371,
36961665245667775,
40887221994088757,
42151317929739101,
42911329590902875,
36478638271449406,
42949804334106932,
51496670148109169,
39002185998323924,
37789433208184870,
44845257518524416,
43243509009852877,
37524623931474129,
37474537857804561,
37668170132281636,
42556263523961280,
37560411788751849,
39274221274351650,
42063777096600169,
39572205664917547,
37894034118713835,
40083805683374424,
54029571938612221,
37550445220223129,
37632670931417131,
48668663386982653,
53156039596391332,
38900731315484960,
44952761918145021,
44793984216713415,
45128399975477668,
36241294867907431,
54700295603349664,
42380602114126267,
47886654538765269,
47451950330226754,
51317836803313785,
37181815580240188,
41993314626767701,
37138917220358466,
37948837859518483,
37719872453482815,
46779439275204711,
37246000461068348,
39090148059404645,
37210832828004428,
51353442090063945,
37058687306704910,
42344608600134487,
38623328644323588,
37876793583129195,
41837922543933781,
36998171235123207,
48962767105833524,
53500711560821727,
41857145718933738,
55842692735345629,
38741371588096333,
37211549065264174,
56613501541386846,
39863893925096393,
36259110769575968,
36857347922296866,
40047332856555979,
52980132650474475]

def segment1_24 : List Nat := [
51705212993283220,
39430652752800719,
49487198161959164,
39606600102047899,
49558350950164684,
53050518373062799,
42910331275467926,
37034197533217086,
56708250042497810,
52944993798949829,
36672248188141907,
38932010646974633,
36223831571955812,
47886652638519458,
37190792058213140,
38089800049519269,
37296319580676178,
39090147580507235,
36495789958244366,
41382001663658219,
56762090358225023,
55856385660919879,
40796316687101975,
36698754685907150,
36029656704603236,
39097440024234005,
41993313527605439,
37351312001771577,
38843650544786301,
36665165182734386,
42344606846709934,
36981283670954772,
37773190633742442,
37541958389880974,
37632666971195435,
38317593685776847,
51706324765027199,
37127149300988129,
36672246622434162,
41748889766062088,
41487538162182323,
36084186897362944,
50367787125770306,
37861331134650588,
37471632596767067,
41805984671828159,
39020270913390751,
36232447859661477,
40365636329245042,
36706887118794982,
37052240850752612,
41359512858469155,
36489140623849588,
53359016193540331,
42329763284687005,
55503743705165895,
38527670063102069,
42661304959369323,
38202274740672516,
54839272175893540,
51114450658437272,
36381066139800672,
43137045855648391,
4272484]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20 ++ segment1_21 ++ segment1_22 ++ segment1_23 ++ segment1_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 11 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
55802745223482525,
48184997995423802,
39813437035045033,
44036205330995357,
54805226423468203,
42170454915922149,
41993317277796511,
36302240591554617,
38878827245482345,
41665185890762764,
41309898667002152,
37086854650771495,
36232448744526117,
36539332228268819,
42540427664130138,
41984611148185976,
39108219851057210,
36592460595902734,
40094010320146777,
36225583855843686,
50138160394428578,
40339767766366268,
41257125548278061,
49876450983041246,
42646638484806815,
38817519580169306,
42371540716696668,
55856384692134268,
39943737511680046,
54677575481558114,
51132419522246943,
37246557770320992,
36700360974510235,
50158226708173334,
37490298015787008,
37860265618491424,
42051252581826907,
39407064107388929,
55802745223615648,
38298189438462010,
42662529908140917,
36909780761382923,
39007813527325474,
45424872335439964,
51704597903507490,
40393644125411354,
37280922160140375,
47429798209083847,
38828953523661867,
36803583590721809,
51739264915897433,
56825252638615558,
36232474191579429,
38210592583710850,
37630648336373787,
39994744407021654,
51563783356822391,
55802740703823934,
36486194275887162,
39108220560972011,
36627679709444261,
55856384990458985,
36293410195433745,
38843650544785769,
36383690205761620,
42548081014692203,
37085238941786194,
47939274338926887,
36559629496969461,
47957515048206563,
41589972310509969,
39655116487651445,
38079017070012481,
42485215217627495,
39353902474338991]

def segment2_1 : List Nat := [
42450247120617525,
37058799057258503,
39952172334653605,
36241294867732569,
39007815469207712,
45424872335439964,
39740757280231458,
56877152813371392,
39004501465645092,
51097261700227111,
36029656688484712,
36668429922830357,
40093038969841838,
39003929568098500,
40145567074021479,
36785578880393433,
37560661944976475,
39837798955403487,
41359516222198690,
36594704112597092,
52659188694120530,
51087876458383960,
37773507440220195,
37737077970017444,
48925281205314273,
36087801784473911,
52622294916591682,
45377198439365082,
38828776566596521,
56955074519063202,
38598631284206637,
43830152683137702,
38730627423851558,
36703189189503219,
55539007366498661,
57022146896276316,
48160072468775593,
37759096163056022,
55802752724561083,
37842243882226520,
49434489535010888,
51827138923559764,
48736576009375754,
42651072742216412,
42591094730510375,
36141952769915024,
42696503147460989,
38410864306509897,
51774923965881211,
38351601580880201,
48821803900359343,
37125766438979669,
37612697945455480,
55664856151709829,
48982919671616212,
36717972127728502,
36029656256431192,
39478849976809581,
37842244882978823,
39848311532230686,
55644453980881084,
36137468881922095,
41219008787138941,
36102232659417687,
36212436344500467,
48133217682891156,
36962136450455557,
36647693284243466,
42537995525437805,
48982919671616212,
36029295399519094,
36858902554060848,
36785889673804093,
37496528550211913,
57087958418976842]

def segment2_2 : List Nat := [
40641369639493967,
36032112898093448,
39007142602324233,
37560659797776487,
40198755455289528,
47024935596096103,
36860982277978308,
41959418367842621,
42664496820414840,
40709883536118031,
42925312765980904,
46955118914983991,
41651064311863820,
56090383147832064,
40436687898653540,
47011597915460196,
39318536247267950,
36999737723615951,
39248692951238964,
56248072208589421,
47996792592656973,
48154136340881496,
47681363586935307,
55664860004782843,
48982919671616212,
41255930017981302,
36716345350144392,
36398233345665082,
48960292276764849,
38879410082115620,
51353438205909383,
37058687306704910,
42344608600134487,
39478849976809581,
37842244882978823,
39848311532230686,
56212918689431740,
36143928092731400,
42696503147460989,
40692882495068233,
46779437739659383,
40203445873064092,
47024935596096103,
46063465237018859,
43861197473459051,
37034329365240380,
51106250020184149,
36225412095756501,
47886652638519458,
37456255804052021,
37876794220857455,
37392904596691132,
41193574527972179,
39286199722531062,
38159241089696038,
42633332135291228,
36212444406647925,
37621568953022651,
42297491215118411,
37491070185175104,
38069818036855159,
48136956433395717,
36962136450455557,
37898278398226626,
44774633953739247,
42864194728167594,
36190162552136173,
36522315529353296,
51018123243177044,
39304371617102218,
54713007435849987,
43653138985333243,
42875897389914239,
45197208598465412,
41944566324195711]

def segment2_3 : List Nat := [
43314714062671997,
48723054021079065,
44251917284706888,
55196998502284033,
57198309315763377,
41897346470356045,
49102586213170358,
38797162508198195,
57281312042114231,
50585277292726423,
37758741689842070,
37472542059903704,
39765359239842086,
50633604834538348,
50250064594574215,
38828772098919205,
47940167651646113,
55803870919852179,
36398233345665082,
51598991871842481,
37946675511593370,
36153626917445703,
36557448072886299,
39337992992635107,
40700304278235144,
46779437739659383,
39274221272217756,
36436297506056809,
40713671022970999,
43861197606632253,
46095883834513920,
42981036140886507,
37597279318399119,
55609278400153939,
37351312003352686,
42731473576729469,
36909780761382923,
37982228281729826,
36194437051455609,
37242778844995939,
38037390119565388,
55573882509316583,
51442176999831714,
42662530074327369,
37790955583850754,
41237716452718894,
47541088151562547,
36929013721522195,
40990782815148224,
49384704378282247,
37742859072940938,
48925281205314273,
57339162526128439,
41166421272945757,
41133065254424630,
36223533675843693,
42133930463254872,
42309801540806747,
41642929941129483,
45020880832850435,
37528540804806786,
44914562479014785,
39213989042571334,
44562393929478642,
42611884463138871,
45128399975478052,
49704936335295253,
36105722069385309,
49469683149469718,
42450246710200513,
49523716325169917,
38410340320784587,
49575159090412289,
46113613548319047,
39253493308152332]

def segment2_4 : List Nat := [
41752881661755446,
49630438146837252,
42522393974419793,
38932010648315911,
36225223426572388,
50138160394428578,
39952602485568393,
39108220562041817,
45423737990199566,
37209364716650530,
38128211825701389,
48328270403338531,
37281089387513863,
36488246964330681,
37841617784250603,
42002993574776855,
48208554095888692,
48908915065671836,
40749817084773155,
41219007709393188,
39406661191412007,
41574313111533635,
39659118534406337,
38053799847547607,
40820073968347256,
38582793584386724,
40552679868844397,
38425192502913204,
47328884123001557,
37753403291742897,
36035697808167250,
37138917221660816,
48750622090135571,
38797015974852611,
48854686200016979,
38146078868216400,
38298189267833739,
51563780077515637,
40504849019886358,
36510584401233995,
38315876958341205,
50655672402310015,
37127188463212679,
38931834843339660,
38565276056289380,
38843650544786143,
37912186030985367,
48397804859927653,
41326166740719870,
37914443350315019,
36453156989147140,
48186984791121962,
47276176604252523,
48892198959813301,
40532714507853892,
42555963504615602,
36539755412568147,
42802862502754681,
37885315092419286,
50138162798836829,
57421737490981132,
36365594551466292,
47358879302031552,
50209757399939374,
38462764441077857,
48119500603722457,
38140583428200669,
48731200047526613,
41734473235384454,
39004781292952461,
50164419809891123,
54874103320211456,
36264551573952732,
42086437528748251,
46591127423455264]

def segment2_5 : List Nat := [
50263687891268657,
49910398985521684,
39020271987137317,
51915795820301188,
38675368908239674,
37196687992762811,
36035697808167250,
45423871285180419,
39004398420693026,
36398233345665062,
38843650544785585,
38694306862141490,
55820925942472994,
40503251828855477,
36224897671761995,
36100086488889362,
36767876039846131,
41417942563678388,
55118015654103197,
51994215711873534,
48928466428257074,
52020664392407449,
41394698497237334,
36276582423939361,
39336713616672837,
37879094783846408,
41219008787139677,
45179800658289243,
36963888797333509,
36647693284243466,
41518732412991853,
39179141271376182,
39216839575017779,
44984801342106271,
38673131678427450,
38515131530160492,
37789433122344139,
48960292276764672,
38686591551868939,
55820925942472994,
41401444133360309,
40374084466897983,
42751202596772141,
40426887498965099,
45010132807012376,
48397809159158835,
51586226097350836,
48225673840122555,
37231346627963186,
42767807611928764,
49929845568411702,
36510582261737563,
45443248118564989,
50138164161669853,
49964724163776596,
36368669789712450,
52021083464997056,
48750622090135894,
39373906948565112,
41504022607235368,
57476241229950146,
48119499897315641,
38462772578007446,
50263687864645714,
49916020546402632,
50209758087148325,
41985475107668634,
36035697808167126,
39899372246405912,
38779161166574794,
50164422223960794,
39217667290464256,
38792351854278926,
48854686661044307,
40822990674667884]

def segment2_6 : List Nat := [
38057546456357587,
37826108528699512,
37209122831679586,
37759076999301217,
36222311485221339,
41131828723081378,
48211679512170546,
55820928550447223,
41400453317120693,
37350392862436415,
45024702753888638,
40374085221389037,
37227213175101444,
39162405334335676,
43233322017876148,
48186984984861403,
42416110458477054,
39100373187054265,
39477197047939164,
37278778628143111,
42573975699765404,
49102998454463215,
41066511520450902,
37051764659645645,
37400987950204966,
39336996321142951,
36267073395042312,
52868466395799586,
42785726543817056,
37560410312671325,
36614639922137122,
47237245895260463,
36665388507850915,
55573879212503214,
44388169282435186,
38809161996222629,
40927468741280654,
38862582765140648,
45484933642262914,
54698732448695397,
52095165399242875,
45694760930187815,
52146842457282996,
44565364516858279,
39797951942175637,
42309801380167971,
52181611018004724,
39289313871909123,
45282717064360471,
52906458611122229,
46171491211016597,
54944781856027443,
52221763882642145,
38425191957138485,
45395944172256153,
37634122315766832,
36295918336780568,
55609280094972265,
37541821202781032,
38439026164385835,
52856499329327482,
37789467482513713,
39142795038060544,
39961552685807743,
42626203064011737,
37367297959975391,
37242781366984783,
45459628072548371,
43494369965303979,
42820764516554919,
55824623573142563,
38201752081836184,
52485423386643555,
46996746665896779,
47979872770178003]

def segment2_7 : List Nat := [
52289795234736852,
41185404694999811,
39328045060560978,
37631614720912079,
38659645146430365,
56033673933286511,
43866993203491038,
36437540496626095,
46487747405396178,
53500710957283760,
42019358865549643,
55611850553452639,
47102376407485342,
48700560838021904,
41764033948128151,
36963549813246910,
36215293162479644,
42543757195456554,
37896662693857280,
37200474142855197,
37789467481854257,
39142795038060544,
38269318852966437,
41359517593702487,
36665388507576359,
49668136013815982,
44394628887226382,
38809161996222629,
38970337388740886,
54662238430380195,
38712475228649857,
55785882960057429,
48771375201327799,
47944697197943557,
39799736497609628,
42556203645509923,
37735402538703387,
55503742884492001,
38797015974852611,
48854686970675283,
40532688759021669,
36857347905175730,
57641579440892363,
48871937721920267,
39201434391404953,
42697209469614123,
38093259733488847,
38449509688607823,
38659645146430365,
39216841154948207,
40550591061264682,
43614856448338076,
46487747407221664,
54908472248644016,
42063373252360532,
55679418120336473,
47068718514602613,
57763109737171664,
37789467481854257,
42204754532790272,
37666341448395227,
38897761252950174,
40675634703567016,
41185404905085223,
37138919477385484,
41359514338945043,
38808934521944164,
36929013721522991,
37333599931433287,
42080947453426013,
39002203123787808,
36399667772129380,
51598991871842481,
36664134460700709,
42908733663240366]

def segment2_8 : List Nat := [
37058687306704910,
42344608600134487,
37666341448395227,
41242220154106014,
42820764516554919,
55824623573142563,
38201752081836184,
50231303753458787,
42615193395177930,
45729936435872627,
47116593935887075,
43478161855126131,
52164999867542021,
44811577804229029,
40728445831420118,
41185404971526533,
52181611018198226,
40027558620549379,
38899596134881819,
41405026077399549,
42717204643039404,
37386032752302382,
38479394683435060,
40657964356793447,
36434165663545796,
51774922364092654,
40805977617025208,
37338315392866510,
46285170667431958,
36505524090708431,
37896721287698491,
55715925701345775,
38390678820780177,
51809720197575344,
44867729455307302,
44914560750331989,
37123825461872710,
50350341502083958,
45054164648954277,
39863894478428681,
46531649948999781,
36943736807421020,
38923064060583992,
48960291412799488,
48256750004279463,
48789963748524707,
45517196961852089,
48995071437174995,
39513641905002938,
36224901195598527,
36351755033925886,
40426887515738367,
40532757524635716,
55118014034845874,
45006748516800921,
48225671575082035,
43929235821276056,
54877942484940936,
37762041894058390,
57809109102281432,
50403253696415827,
36088567155830941,
37789472532000834,
39142795038060544,
38985685134551515,
54732602351554721,
45502919988161049,
52413938754903077,
47507314480851738,
51038869291035427,
50020420410481335,
48750286832257749,
37245192994625750,
42556203645509989,
37138919477385484]

def segment2_9 : List Nat := [
40307498070247443,
37384866471811693,
38809162007782227,
52062220548450318,
42344611021878184,
57782282468636730,
36707927435784251,
38773788384442564,
40093039674316887,
39848311533783263,
55644453980881084,
49173123655965910,
37190767328043350,
44356902477989921,
36929013721523119,
39110668704237857,
48890716202507127,
51844903593240740,
55609281638264842,
37792106129058554,
39952173035057152,
38968111420610569,
39745379026448547,
39794908517046893,
52413937413808419,
40675652011104642,
50231303762413863,
45501428572957466,
41290978229488677,
57828102126606604,
51038869316571947,
57869112061025496,
55785882985950125,
45485327802001923,
38828953198580837,
50668048486856796,
54768404688984873,
38933355685063201,
41397163812843751,
57920480740551515,
54911659588719537,
43191763506483200,
53362068842738009,
51765892847155847,
36627043802360937,
36171064589499115,
40163188092590117,
52356390169403649,
52884912432774066,
37577365810849814,
55679419553241951,
44402678270720597,
36028845204265060,
36408966976315868,
58024501783224320,
57949521820254245,
37792104432381155,
44402677868077784,
36029532420583524,
38907097798353372,
38967362797893632,
57983846744293543,
36031971989671941,
42425626887498977,
58212715577413632,
36644984044126573,
37253412454874351,
58071807649345561,
36030185262315605,
41156112502037734,
58126421614606336,
40323793985470757,
41156111797665001,
58124584182305032,
36031868907282725]

def segment2_10 : List Nat := [
36039672166169833,
58198023322934506,
42390418211957105,
58286070173482223,
4209003]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2 ++ segment2_3 ++ segment2_4 ++ segment2_5 ++ segment2_6 ++ segment2_7 ++ segment2_8 ++ segment2_9 ++ segment2_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → False :=
  checkLast_sound boundary2 11 segment2 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked2 a (checked1 a (checked0 a ha))
end PEqualNP.Outside.L_meta_139065.Certificate

namespace PEqualNP.Outside.L_meta_139065.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_139065.Certificate

def row (j : Fin 11) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[74,44,76,42,26,37,35,145,19,21,28] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) := C.size ≤ 4 ∧ ∀ j : Fin 11,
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
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 3 false) && (wire C 3 1 false)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact13 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact14 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact15 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || ((((selected C U 3 false) && (wire C 3 0 false)) == true) || ((((selected C U 3 true) && (wire C 3 0 true)) == true) || false)))))))) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact16 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact17 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact18 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 3 false) && (wire C 3 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

theorem fact21 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 3 false) && (bare C 3 false v)) == true) || ((((selected C U 3 true) && (bare C 3 true v)) == true) || ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all

theorem fact22 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 3 false) == false) || (((bare C 3 false v) == false) || false)) = true := by
  cases eq : selected C U 3 false <;> simp [eq]
  exact noSelectedVar C small U off 3 false v mem eq

theorem fact23 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact24 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact25 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

set_option maxHeartbeats 3000000 in
theorem fact26 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 3) == true) || (((selected C U 3 true) == false) || false)) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact27 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 3 false) == false) || (((selected C U 3 true) == false) || false)) = true := by
  cases hp : pick C U 3 <;> cases hr : reach C U 3 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact28 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || ((((selected C U 3 true) && (wire C 3 2 true)) == false) || false)) = true := by
  rw [reachForm2]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact29 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact30 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases hp : pick C U 2 <;> cases hr : reach C U 2 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact31 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact32 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 3 true) && (wire C 3 1 true)) == false) || false)) = true := by
  rw [reachForm1]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact33 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact34 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases hp : pick C U 1 <;> cases hr : reach C U 1 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact35 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

set_option maxHeartbeats 3000000 in
theorem fact36 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases hp : pick C U 0 <;> cases hr : reach C U 0 <;> simp [selected,hp,hr]

theorem fact37 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 3 true) == false) || (((bare C 3 true v) == false) || false)) = true := by
  cases eq : selected C U 3 true <;> simp [eq]
  exact noSelectedVar C small U off 3 true v mem eq

theorem fact38 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact39 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact40 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 4) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

set_option maxHeartbeats 3000000 in
theorem fact41 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  rw [reachForm0]
  simp [Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact42 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 3 true) && (wire C 3 0 true)) == false) || false)) = true := by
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
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then (reach C (row 0) 0) else (if n < 98 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 100 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 101 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else ((selected C (row 0) 3 false) && (wire C 3 0 false))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 3 true) && (wire C 3 0 true)) else (if n < 104 then (selected C (row 0) 0 false) else (selected C (row 0) 0 true))) else (if n < 106 then ((selected C (row 0) 3 false) && (bare C 3 false 0)) else (if n < 107 then ((selected C (row 0) 3 true) && (bare C 3 true 0)) else ((selected C (row 0) 2 false) && (bare C 2 false 0)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 0) 2 true) && (bare C 2 true 0)) else (if n < 110 then ((selected C (row 0) 1 false) && (bare C 1 false 0)) else ((selected C (row 0) 1 true) && (bare C 1 true 0)))) else (if n < 112 then ((selected C (row 0) 0 false) && (bare C 0 false 0)) else (if n < 113 then ((selected C (row 0) 0 true) && (bare C 0 true 0)) else ((selected C (row 0) 3 false) && (bare C 3 false 2))))) else (if n < 117 then (if n < 115 then ((selected C (row 0) 3 true) && (bare C 3 true 2)) else (if n < 116 then ((selected C (row 0) 2 false) && (bare C 2 false 2)) else ((selected C (row 0) 2 true) && (bare C 2 true 2)))) else (if n < 118 then ((selected C (row 0) 1 false) && (bare C 1 false 2)) else (if n < 119 then ((selected C (row 0) 1 true) && (bare C 1 true 2)) else ((selected C (row 0) 0 false) && (bare C 0 false 2)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 0) 0 true) && (bare C 0 true 2)) else (if n < 122 then ((selected C (row 0) 3 false) && (bare C 3 false 4)) else ((selected C (row 0) 3 true) && (bare C 3 true 4)))) else (if n < 124 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else (if n < 125 then ((selected C (row 0) 2 true) && (bare C 2 true 4)) else ((selected C (row 0) 1 false) && (bare C 1 false 4))))) else (if n < 129 then (if n < 127 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else (if n < 128 then ((selected C (row 0) 0 false) && (bare C 0 false 4)) else ((selected C (row 0) 0 true) && (bare C 0 true 4)))) else (if n < 130 then ((selected C (row 0) 3 false) && (bare C 3 false 5)) else (if n < 131 then ((selected C (row 0) 3 true) && (bare C 3 true 5)) else ((selected C (row 0) 2 false) && (bare C 2 false 5)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 0) 2 true) && (bare C 2 true 5)) else (if n < 134 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else ((selected C (row 0) 1 true) && (bare C 1 true 5)))) else (if n < 136 then ((selected C (row 0) 0 false) && (bare C 0 false 5)) else (if n < 137 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else ((selected C (row 0) 3 false) && (bare C 3 false 7))))) else (if n < 141 then (if n < 139 then ((selected C (row 0) 3 true) && (bare C 3 true 7)) else (if n < 140 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 142 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 143 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 146 then (reach C (row 1) 3) else (selected C (row 1) 3 false))) else (if n < 148 then (selected C (row 1) 3 true) else (if n < 149 then (reach C (row 1) 2) else ((selected C (row 1) 3 false) && (wire C 3 2 false))))) else (if n < 153 then (if n < 151 then ((selected C (row 1) 3 true) && (wire C 3 2 true)) else (if n < 152 then (selected C (row 1) 2 false) else (selected C (row 1) 2 true))) else (if n < 154 then (reach C (row 1) 1) else (if n < 155 then ((selected C (row 1) 2 false) && (wire C 2 1 false)) else ((selected C (row 1) 2 true) && (wire C 2 1 true)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((selected C (row 1) 3 false) && (wire C 3 1 false)) else (if n < 158 then ((selected C (row 1) 3 true) && (wire C 3 1 true)) else (selected C (row 1) 1 false))) else (if n < 160 then (selected C (row 1) 1 true) else (if n < 161 then (reach C (row 1) 0) else ((selected C (row 1) 1 false) && (wire C 1 0 false))))) else (if n < 165 then (if n < 163 then ((selected C (row 1) 1 true) && (wire C 1 0 true)) else (if n < 164 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else ((selected C (row 1) 2 true) && (wire C 2 0 true)))) else (if n < 166 then ((selected C (row 1) 3 false) && (wire C 3 0 false)) else (if n < 167 then ((selected C (row 1) 3 true) && (wire C 3 0 true)) else (selected C (row 1) 0 false))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then (selected C (row 1) 0 true) else (if n < 170 then ((selected C (row 1) 3 false) && (bare C 3 false 0)) else ((selected C (row 1) 3 true) && (bare C 3 true 0)))) else (if n < 172 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else (if n < 173 then ((selected C (row 1) 2 true) && (bare C 2 true 0)) else ((selected C (row 1) 1 false) && (bare C 1 false 0))))) else (if n < 177 then (if n < 175 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else (if n < 176 then ((selected C (row 1) 0 false) && (bare C 0 false 0)) else ((selected C (row 1) 0 true) && (bare C 0 true 0)))) else (if n < 178 then ((selected C (row 1) 3 false) && (bare C 3 false 1)) else (if n < 179 then ((selected C (row 1) 3 true) && (bare C 3 true 1)) else ((selected C (row 1) 2 false) && (bare C 2 false 1)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 1) 2 true) && (bare C 2 true 1)) else (if n < 182 then ((selected C (row 1) 1 false) && (bare C 1 false 1)) else ((selected C (row 1) 1 true) && (bare C 1 true 1)))) else (if n < 184 then ((selected C (row 1) 0 false) && (bare C 0 false 1)) else (if n < 185 then ((selected C (row 1) 0 true) && (bare C 0 true 1)) else ((selected C (row 1) 3 false) && (bare C 3 false 4))))) else (if n < 189 then (if n < 187 then ((selected C (row 1) 3 true) && (bare C 3 true 4)) else (if n < 188 then ((selected C (row 1) 2 false) && (bare C 2 false 4)) else ((selected C (row 1) 2 true) && (bare C 2 true 4)))) else (if n < 190 then ((selected C (row 1) 1 false) && (bare C 1 false 4)) else (if n < 191 then ((selected C (row 1) 1 true) && (bare C 1 true 4)) else ((selected C (row 1) 0 false) && (bare C 0 false 4)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 1) 0 true) && (bare C 0 true 4)) else (if n < 194 then ((selected C (row 1) 3 false) && (bare C 3 false 6)) else ((selected C (row 1) 3 true) && (bare C 3 true 6)))) else (if n < 196 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else (if n < 197 then ((selected C (row 1) 2 true) && (bare C 2 true 6)) else ((selected C (row 1) 1 false) && (bare C 1 false 6))))) else (if n < 201 then (if n < 199 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else (if n < 200 then ((selected C (row 1) 0 false) && (bare C 0 false 6)) else ((selected C (row 1) 0 true) && (bare C 0 true 6)))) else (if n < 202 then ((selected C (row 1) 3 false) && (bare C 3 false 7)) else (if n < 203 then ((selected C (row 1) 3 true) && (bare C 3 true 7)) else ((selected C (row 1) 2 false) && (bare C 2 false 7)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 1) 2 true) && (bare C 2 true 7)) else (if n < 206 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else ((selected C (row 1) 1 true) && (bare C 1 true 7)))) else (if n < 208 then ((selected C (row 1) 0 false) && (bare C 0 false 7)) else (if n < 209 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (reach C (row 2) 3)))) else (if n < 213 then (if n < 211 then (selected C (row 2) 3 false) else (if n < 212 then (selected C (row 2) 3 true) else (reach C (row 2) 2))) else (if n < 214 then ((selected C (row 2) 3 false) && (wire C 3 2 false)) else (if n < 215 then ((selected C (row 2) 3 true) && (wire C 3 2 true)) else (selected C (row 2) 2 false))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then (selected C (row 2) 2 true) else (if n < 218 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 220 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 221 then ((selected C (row 2) 3 false) && (wire C 3 1 false)) else ((selected C (row 2) 3 true) && (wire C 3 1 true))))) else (if n < 225 then (if n < 223 then (selected C (row 2) 1 false) else (if n < 224 then (selected C (row 2) 1 true) else (reach C (row 2) 0))) else (if n < 226 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else (if n < 227 then ((selected C (row 2) 1 true) && (wire C 1 0 true)) else ((selected C (row 2) 2 false) && (wire C 2 0 false)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (if n < 230 then ((selected C (row 2) 3 false) && (wire C 3 0 false)) else ((selected C (row 2) 3 true) && (wire C 3 0 true)))) else (if n < 232 then (selected C (row 2) 0 false) else (if n < 233 then (selected C (row 2) 0 true) else ((selected C (row 2) 3 false) && (bare C 3 false 0))))) else (if n < 237 then (if n < 235 then ((selected C (row 2) 3 true) && (bare C 3 true 0)) else (if n < 236 then ((selected C (row 2) 2 false) && (bare C 2 false 0)) else ((selected C (row 2) 2 true) && (bare C 2 true 0)))) else (if n < 238 then ((selected C (row 2) 1 false) && (bare C 1 false 0)) else (if n < 239 then ((selected C (row 2) 1 true) && (bare C 1 true 0)) else ((selected C (row 2) 0 false) && (bare C 0 false 0)))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((selected C (row 2) 0 true) && (bare C 0 true 0)) else (if n < 242 then ((selected C (row 2) 3 false) && (bare C 3 false 1)) else ((selected C (row 2) 3 true) && (bare C 3 true 1)))) else (if n < 244 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else (if n < 245 then ((selected C (row 2) 2 true) && (bare C 2 true 1)) else ((selected C (row 2) 1 false) && (bare C 1 false 1))))) else (if n < 249 then (if n < 247 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else (if n < 248 then ((selected C (row 2) 0 false) && (bare C 0 false 1)) else ((selected C (row 2) 0 true) && (bare C 0 true 1)))) else (if n < 250 then ((selected C (row 2) 3 false) && (bare C 3 false 4)) else (if n < 251 then ((selected C (row 2) 3 true) && (bare C 3 true 4)) else ((selected C (row 2) 2 false) && (bare C 2 false 4)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((selected C (row 2) 2 true) && (bare C 2 true 4)) else (if n < 254 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else ((selected C (row 2) 1 true) && (bare C 1 true 4)))) else (if n < 256 then ((selected C (row 2) 0 false) && (bare C 0 false 4)) else (if n < 257 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else ((selected C (row 2) 3 false) && (bare C 3 false 5))))) else (if n < 261 then (if n < 259 then ((selected C (row 2) 3 true) && (bare C 3 true 5)) else (if n < 260 then ((selected C (row 2) 2 false) && (bare C 2 false 5)) else ((selected C (row 2) 2 true) && (bare C 2 true 5)))) else (if n < 262 then ((selected C (row 2) 1 false) && (bare C 1 false 5)) else (if n < 263 then ((selected C (row 2) 1 true) && (bare C 1 true 5)) else ((selected C (row 2) 0 false) && (bare C 0 false 5)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 2) 0 true) && (bare C 0 true 5)) else (if n < 266 then ((selected C (row 2) 3 false) && (bare C 3 false 7)) else ((selected C (row 2) 3 true) && (bare C 3 true 7)))) else (if n < 268 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else (if n < 269 then ((selected C (row 2) 2 true) && (bare C 2 true 7)) else ((selected C (row 2) 1 false) && (bare C 1 false 7))))) else (if n < 273 then (if n < 271 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else (if n < 272 then ((selected C (row 2) 0 false) && (bare C 0 false 7)) else ((selected C (row 2) 0 true) && (bare C 0 true 7)))) else (if n < 274 then (reach C (row 3) 3) else (if n < 275 then (selected C (row 3) 3 false) else (selected C (row 3) 3 true))))) else (if n < 282 then (if n < 279 then (if n < 277 then (reach C (row 3) 2) else (if n < 278 then ((selected C (row 3) 3 false) && (wire C 3 2 false)) else ((selected C (row 3) 3 true) && (wire C 3 2 true)))) else (if n < 280 then (selected C (row 3) 2 false) else (if n < 281 then (selected C (row 3) 2 true) else (reach C (row 3) 1)))) else (if n < 285 then (if n < 283 then ((selected C (row 3) 2 false) && (wire C 2 1 false)) else (if n < 284 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else ((selected C (row 3) 3 false) && (wire C 3 1 false)))) else (if n < 286 then ((selected C (row 3) 3 true) && (wire C 3 1 true)) else (if n < 287 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then (reach C (row 3) 0) else (if n < 290 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))) else (if n < 292 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 293 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else ((selected C (row 3) 3 false) && (wire C 3 0 false))))) else (if n < 297 then (if n < 295 then ((selected C (row 3) 3 true) && (wire C 3 0 true)) else (if n < 296 then (selected C (row 3) 0 false) else (selected C (row 3) 0 true))) else (if n < 298 then ((selected C (row 3) 3 false) && (bare C 3 false 0)) else (if n < 299 then ((selected C (row 3) 3 true) && (bare C 3 true 0)) else ((selected C (row 3) 2 false) && (bare C 2 false 0)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 3) 2 true) && (bare C 2 true 0)) else (if n < 302 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else ((selected C (row 3) 1 true) && (bare C 1 true 0)))) else (if n < 304 then ((selected C (row 3) 0 false) && (bare C 0 false 0)) else (if n < 305 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else ((selected C (row 3) 3 false) && (bare C 3 false 2))))) else (if n < 309 then (if n < 307 then ((selected C (row 3) 3 true) && (bare C 3 true 2)) else (if n < 308 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))) else (if n < 310 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 311 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 314 then ((selected C (row 3) 3 false) && (bare C 3 false 4)) else ((selected C (row 3) 3 true) && (bare C 3 true 4)))) else (if n < 316 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else (if n < 317 then ((selected C (row 3) 2 true) && (bare C 2 true 4)) else ((selected C (row 3) 1 false) && (bare C 1 false 4))))) else (if n < 321 then (if n < 319 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else (if n < 320 then ((selected C (row 3) 0 false) && (bare C 0 false 4)) else ((selected C (row 3) 0 true) && (bare C 0 true 4)))) else (if n < 322 then ((selected C (row 3) 3 false) && (bare C 3 false 6)) else (if n < 323 then ((selected C (row 3) 3 true) && (bare C 3 true 6)) else ((selected C (row 3) 2 false) && (bare C 2 false 6)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((selected C (row 3) 2 true) && (bare C 2 true 6)) else (if n < 326 then ((selected C (row 3) 1 false) && (bare C 1 false 6)) else ((selected C (row 3) 1 true) && (bare C 1 true 6)))) else (if n < 328 then ((selected C (row 3) 0 false) && (bare C 0 false 6)) else (if n < 329 then ((selected C (row 3) 0 true) && (bare C 0 true 6)) else ((selected C (row 3) 3 false) && (bare C 3 false 7))))) else (if n < 333 then (if n < 331 then ((selected C (row 3) 3 true) && (bare C 3 true 7)) else (if n < 332 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7)))) else (if n < 334 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 335 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))))))
def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 338 then (reach C (row 4) 3) else (selected C (row 4) 3 false))) else (if n < 340 then (selected C (row 4) 3 true) else (if n < 341 then (reach C (row 4) 2) else ((selected C (row 4) 3 false) && (wire C 3 2 false))))) else (if n < 345 then (if n < 343 then ((selected C (row 4) 3 true) && (wire C 3 2 true)) else (if n < 344 then (selected C (row 4) 2 false) else (selected C (row 4) 2 true))) else (if n < 346 then (reach C (row 4) 1) else (if n < 347 then ((selected C (row 4) 2 false) && (wire C 2 1 false)) else ((selected C (row 4) 2 true) && (wire C 2 1 true)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((selected C (row 4) 3 false) && (wire C 3 1 false)) else (if n < 350 then ((selected C (row 4) 3 true) && (wire C 3 1 true)) else (selected C (row 4) 1 false))) else (if n < 352 then (selected C (row 4) 1 true) else (if n < 353 then (reach C (row 4) 0) else ((selected C (row 4) 1 false) && (wire C 1 0 false))))) else (if n < 357 then (if n < 355 then ((selected C (row 4) 1 true) && (wire C 1 0 true)) else (if n < 356 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else ((selected C (row 4) 2 true) && (wire C 2 0 true)))) else (if n < 358 then ((selected C (row 4) 3 false) && (wire C 3 0 false)) else (if n < 359 then ((selected C (row 4) 3 true) && (wire C 3 0 true)) else (selected C (row 4) 0 false))))))
def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then (selected C (row 4) 0 true) else (if n < 362 then ((selected C (row 4) 3 false) && (bare C 3 false 0)) else ((selected C (row 4) 3 true) && (bare C 3 true 0)))) else (if n < 364 then ((selected C (row 4) 2 false) && (bare C 2 false 0)) else (if n < 365 then ((selected C (row 4) 2 true) && (bare C 2 true 0)) else ((selected C (row 4) 1 false) && (bare C 1 false 0))))) else (if n < 369 then (if n < 367 then ((selected C (row 4) 1 true) && (bare C 1 true 0)) else (if n < 368 then ((selected C (row 4) 0 false) && (bare C 0 false 0)) else ((selected C (row 4) 0 true) && (bare C 0 true 0)))) else (if n < 370 then ((selected C (row 4) 3 false) && (bare C 3 false 2)) else (if n < 371 then ((selected C (row 4) 3 true) && (bare C 3 true 2)) else ((selected C (row 4) 2 false) && (bare C 2 false 2)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((selected C (row 4) 2 true) && (bare C 2 true 2)) else (if n < 374 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else ((selected C (row 4) 1 true) && (bare C 1 true 2)))) else (if n < 376 then ((selected C (row 4) 0 false) && (bare C 0 false 2)) else (if n < 377 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else ((selected C (row 4) 3 false) && (bare C 3 false 5))))) else (if n < 381 then (if n < 379 then ((selected C (row 4) 3 true) && (bare C 3 true 5)) else (if n < 380 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 382 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 383 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5)))))))
def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 396 then (if n < 390 then (if n < 387 then (if n < 385 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 386 then ((selected C (row 4) 3 false) && (bare C 3 false 6)) else ((selected C (row 4) 3 true) && (bare C 3 true 6)))) else (if n < 388 then ((selected C (row 4) 2 false) && (bare C 2 false 6)) else (if n < 389 then ((selected C (row 4) 2 true) && (bare C 2 true 6)) else ((selected C (row 4) 1 false) && (bare C 1 false 6))))) else (if n < 393 then (if n < 391 then ((selected C (row 4) 1 true) && (bare C 1 true 6)) else (if n < 392 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else ((selected C (row 4) 0 true) && (bare C 0 true 6)))) else (if n < 394 then ((selected C (row 4) 3 false) && (bare C 3 false 7)) else (if n < 395 then ((selected C (row 4) 3 true) && (bare C 3 true 7)) else ((selected C (row 4) 2 false) && (bare C 2 false 7)))))) else (if n < 402 then (if n < 399 then (if n < 397 then ((selected C (row 4) 2 true) && (bare C 2 true 7)) else (if n < 398 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else ((selected C (row 4) 1 true) && (bare C 1 true 7)))) else (if n < 400 then ((selected C (row 4) 0 false) && (bare C 0 false 7)) else (if n < 401 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (reach C (row 5) 3)))) else (if n < 405 then (if n < 403 then (selected C (row 5) 3 false) else (if n < 404 then (selected C (row 5) 3 true) else (reach C (row 5) 2))) else (if n < 406 then ((selected C (row 5) 3 false) && (wire C 3 2 false)) else (if n < 407 then ((selected C (row 5) 3 true) && (wire C 3 2 true)) else (selected C (row 5) 2 false))))))
def part17 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 420 then (if n < 414 then (if n < 411 then (if n < 409 then (selected C (row 5) 2 true) else (if n < 410 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false)))) else (if n < 412 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 413 then ((selected C (row 5) 3 false) && (wire C 3 1 false)) else ((selected C (row 5) 3 true) && (wire C 3 1 true))))) else (if n < 417 then (if n < 415 then (selected C (row 5) 1 false) else (if n < 416 then (selected C (row 5) 1 true) else (reach C (row 5) 0))) else (if n < 418 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else (if n < 419 then ((selected C (row 5) 1 true) && (wire C 1 0 true)) else ((selected C (row 5) 2 false) && (wire C 2 0 false)))))) else (if n < 426 then (if n < 423 then (if n < 421 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (if n < 422 then ((selected C (row 5) 3 false) && (wire C 3 0 false)) else ((selected C (row 5) 3 true) && (wire C 3 0 true)))) else (if n < 424 then (selected C (row 5) 0 false) else (if n < 425 then (selected C (row 5) 0 true) else ((selected C (row 5) 3 false) && (bare C 3 false 1))))) else (if n < 429 then (if n < 427 then ((selected C (row 5) 3 true) && (bare C 3 true 1)) else (if n < 428 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else ((selected C (row 5) 2 true) && (bare C 2 true 1)))) else (if n < 430 then ((selected C (row 5) 1 false) && (bare C 1 false 1)) else (if n < 431 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else ((selected C (row 5) 0 false) && (bare C 0 false 1)))))))
def part18 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 444 then (if n < 438 then (if n < 435 then (if n < 433 then ((selected C (row 5) 0 true) && (bare C 0 true 1)) else (if n < 434 then ((selected C (row 5) 3 false) && (bare C 3 false 3)) else ((selected C (row 5) 3 true) && (bare C 3 true 3)))) else (if n < 436 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else (if n < 437 then ((selected C (row 5) 2 true) && (bare C 2 true 3)) else ((selected C (row 5) 1 false) && (bare C 1 false 3))))) else (if n < 441 then (if n < 439 then ((selected C (row 5) 1 true) && (bare C 1 true 3)) else (if n < 440 then ((selected C (row 5) 0 false) && (bare C 0 false 3)) else ((selected C (row 5) 0 true) && (bare C 0 true 3)))) else (if n < 442 then ((selected C (row 5) 3 false) && (bare C 3 false 4)) else (if n < 443 then ((selected C (row 5) 3 true) && (bare C 3 true 4)) else ((selected C (row 5) 2 false) && (bare C 2 false 4)))))) else (if n < 450 then (if n < 447 then (if n < 445 then ((selected C (row 5) 2 true) && (bare C 2 true 4)) else (if n < 446 then ((selected C (row 5) 1 false) && (bare C 1 false 4)) else ((selected C (row 5) 1 true) && (bare C 1 true 4)))) else (if n < 448 then ((selected C (row 5) 0 false) && (bare C 0 false 4)) else (if n < 449 then ((selected C (row 5) 0 true) && (bare C 0 true 4)) else ((selected C (row 5) 3 false) && (bare C 3 false 6))))) else (if n < 453 then (if n < 451 then ((selected C (row 5) 3 true) && (bare C 3 true 6)) else (if n < 452 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else ((selected C (row 5) 2 true) && (bare C 2 true 6)))) else (if n < 454 then ((selected C (row 5) 1 false) && (bare C 1 false 6)) else (if n < 455 then ((selected C (row 5) 1 true) && (bare C 1 true 6)) else ((selected C (row 5) 0 false) && (bare C 0 false 6)))))))
def part19 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 468 then (if n < 462 then (if n < 459 then (if n < 457 then ((selected C (row 5) 0 true) && (bare C 0 true 6)) else (if n < 458 then ((selected C (row 5) 3 false) && (bare C 3 false 7)) else ((selected C (row 5) 3 true) && (bare C 3 true 7)))) else (if n < 460 then ((selected C (row 5) 2 false) && (bare C 2 false 7)) else (if n < 461 then ((selected C (row 5) 2 true) && (bare C 2 true 7)) else ((selected C (row 5) 1 false) && (bare C 1 false 7))))) else (if n < 465 then (if n < 463 then ((selected C (row 5) 1 true) && (bare C 1 true 7)) else (if n < 464 then ((selected C (row 5) 0 false) && (bare C 0 false 7)) else ((selected C (row 5) 0 true) && (bare C 0 true 7)))) else (if n < 466 then (reach C (row 6) 3) else (if n < 467 then (selected C (row 6) 3 false) else (selected C (row 6) 3 true))))) else (if n < 474 then (if n < 471 then (if n < 469 then (reach C (row 6) 2) else (if n < 470 then ((selected C (row 6) 3 false) && (wire C 3 2 false)) else ((selected C (row 6) 3 true) && (wire C 3 2 true)))) else (if n < 472 then (selected C (row 6) 2 false) else (if n < 473 then (selected C (row 6) 2 true) else (reach C (row 6) 1)))) else (if n < 477 then (if n < 475 then ((selected C (row 6) 2 false) && (wire C 2 1 false)) else (if n < 476 then ((selected C (row 6) 2 true) && (wire C 2 1 true)) else ((selected C (row 6) 3 false) && (wire C 3 1 false)))) else (if n < 478 then ((selected C (row 6) 3 true) && (wire C 3 1 true)) else (if n < 479 then (selected C (row 6) 1 false) else (selected C (row 6) 1 true))))))
def part20 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 492 then (if n < 486 then (if n < 483 then (if n < 481 then (reach C (row 6) 0) else (if n < 482 then ((selected C (row 6) 1 false) && (wire C 1 0 false)) else ((selected C (row 6) 1 true) && (wire C 1 0 true)))) else (if n < 484 then ((selected C (row 6) 2 false) && (wire C 2 0 false)) else (if n < 485 then ((selected C (row 6) 2 true) && (wire C 2 0 true)) else ((selected C (row 6) 3 false) && (wire C 3 0 false))))) else (if n < 489 then (if n < 487 then ((selected C (row 6) 3 true) && (wire C 3 0 true)) else (if n < 488 then (selected C (row 6) 0 false) else (selected C (row 6) 0 true))) else (if n < 490 then ((selected C (row 6) 3 false) && (bare C 3 false 2)) else (if n < 491 then ((selected C (row 6) 3 true) && (bare C 3 true 2)) else ((selected C (row 6) 2 false) && (bare C 2 false 2)))))) else (if n < 498 then (if n < 495 then (if n < 493 then ((selected C (row 6) 2 true) && (bare C 2 true 2)) else (if n < 494 then ((selected C (row 6) 1 false) && (bare C 1 false 2)) else ((selected C (row 6) 1 true) && (bare C 1 true 2)))) else (if n < 496 then ((selected C (row 6) 0 false) && (bare C 0 false 2)) else (if n < 497 then ((selected C (row 6) 0 true) && (bare C 0 true 2)) else ((selected C (row 6) 3 false) && (bare C 3 false 3))))) else (if n < 501 then (if n < 499 then ((selected C (row 6) 3 true) && (bare C 3 true 3)) else (if n < 500 then ((selected C (row 6) 2 false) && (bare C 2 false 3)) else ((selected C (row 6) 2 true) && (bare C 2 true 3)))) else (if n < 502 then ((selected C (row 6) 1 false) && (bare C 1 false 3)) else (if n < 503 then ((selected C (row 6) 1 true) && (bare C 1 true 3)) else ((selected C (row 6) 0 false) && (bare C 0 false 3)))))))
def part21 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 516 then (if n < 510 then (if n < 507 then (if n < 505 then ((selected C (row 6) 0 true) && (bare C 0 true 3)) else (if n < 506 then ((selected C (row 6) 3 false) && (bare C 3 false 4)) else ((selected C (row 6) 3 true) && (bare C 3 true 4)))) else (if n < 508 then ((selected C (row 6) 2 false) && (bare C 2 false 4)) else (if n < 509 then ((selected C (row 6) 2 true) && (bare C 2 true 4)) else ((selected C (row 6) 1 false) && (bare C 1 false 4))))) else (if n < 513 then (if n < 511 then ((selected C (row 6) 1 true) && (bare C 1 true 4)) else (if n < 512 then ((selected C (row 6) 0 false) && (bare C 0 false 4)) else ((selected C (row 6) 0 true) && (bare C 0 true 4)))) else (if n < 514 then ((selected C (row 6) 3 false) && (bare C 3 false 6)) else (if n < 515 then ((selected C (row 6) 3 true) && (bare C 3 true 6)) else ((selected C (row 6) 2 false) && (bare C 2 false 6)))))) else (if n < 522 then (if n < 519 then (if n < 517 then ((selected C (row 6) 2 true) && (bare C 2 true 6)) else (if n < 518 then ((selected C (row 6) 1 false) && (bare C 1 false 6)) else ((selected C (row 6) 1 true) && (bare C 1 true 6)))) else (if n < 520 then ((selected C (row 6) 0 false) && (bare C 0 false 6)) else (if n < 521 then ((selected C (row 6) 0 true) && (bare C 0 true 6)) else ((selected C (row 6) 3 false) && (bare C 3 false 7))))) else (if n < 525 then (if n < 523 then ((selected C (row 6) 3 true) && (bare C 3 true 7)) else (if n < 524 then ((selected C (row 6) 2 false) && (bare C 2 false 7)) else ((selected C (row 6) 2 true) && (bare C 2 true 7)))) else (if n < 526 then ((selected C (row 6) 1 false) && (bare C 1 false 7)) else (if n < 527 then ((selected C (row 6) 1 true) && (bare C 1 true 7)) else ((selected C (row 6) 0 false) && (bare C 0 false 7)))))))
def part22 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 540 then (if n < 534 then (if n < 531 then (if n < 529 then ((selected C (row 6) 0 true) && (bare C 0 true 7)) else (if n < 530 then (reach C (row 7) 3) else (selected C (row 7) 3 false))) else (if n < 532 then (selected C (row 7) 3 true) else (if n < 533 then (reach C (row 7) 2) else ((selected C (row 7) 3 false) && (wire C 3 2 false))))) else (if n < 537 then (if n < 535 then ((selected C (row 7) 3 true) && (wire C 3 2 true)) else (if n < 536 then (selected C (row 7) 2 false) else (selected C (row 7) 2 true))) else (if n < 538 then (reach C (row 7) 1) else (if n < 539 then ((selected C (row 7) 2 false) && (wire C 2 1 false)) else ((selected C (row 7) 2 true) && (wire C 2 1 true)))))) else (if n < 546 then (if n < 543 then (if n < 541 then ((selected C (row 7) 3 false) && (wire C 3 1 false)) else (if n < 542 then ((selected C (row 7) 3 true) && (wire C 3 1 true)) else (selected C (row 7) 1 false))) else (if n < 544 then (selected C (row 7) 1 true) else (if n < 545 then (reach C (row 7) 0) else ((selected C (row 7) 1 false) && (wire C 1 0 false))))) else (if n < 549 then (if n < 547 then ((selected C (row 7) 1 true) && (wire C 1 0 true)) else (if n < 548 then ((selected C (row 7) 2 false) && (wire C 2 0 false)) else ((selected C (row 7) 2 true) && (wire C 2 0 true)))) else (if n < 550 then ((selected C (row 7) 3 false) && (wire C 3 0 false)) else (if n < 551 then ((selected C (row 7) 3 true) && (wire C 3 0 true)) else (selected C (row 7) 0 false))))))
def part23 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 564 then (if n < 558 then (if n < 555 then (if n < 553 then (selected C (row 7) 0 true) else (if n < 554 then ((selected C (row 7) 3 false) && (bare C 3 false 1)) else ((selected C (row 7) 3 true) && (bare C 3 true 1)))) else (if n < 556 then ((selected C (row 7) 2 false) && (bare C 2 false 1)) else (if n < 557 then ((selected C (row 7) 2 true) && (bare C 2 true 1)) else ((selected C (row 7) 1 false) && (bare C 1 false 1))))) else (if n < 561 then (if n < 559 then ((selected C (row 7) 1 true) && (bare C 1 true 1)) else (if n < 560 then ((selected C (row 7) 0 false) && (bare C 0 false 1)) else ((selected C (row 7) 0 true) && (bare C 0 true 1)))) else (if n < 562 then ((selected C (row 7) 3 false) && (bare C 3 false 2)) else (if n < 563 then ((selected C (row 7) 3 true) && (bare C 3 true 2)) else ((selected C (row 7) 2 false) && (bare C 2 false 2)))))) else (if n < 570 then (if n < 567 then (if n < 565 then ((selected C (row 7) 2 true) && (bare C 2 true 2)) else (if n < 566 then ((selected C (row 7) 1 false) && (bare C 1 false 2)) else ((selected C (row 7) 1 true) && (bare C 1 true 2)))) else (if n < 568 then ((selected C (row 7) 0 false) && (bare C 0 false 2)) else (if n < 569 then ((selected C (row 7) 0 true) && (bare C 0 true 2)) else ((selected C (row 7) 3 false) && (bare C 3 false 3))))) else (if n < 573 then (if n < 571 then ((selected C (row 7) 3 true) && (bare C 3 true 3)) else (if n < 572 then ((selected C (row 7) 2 false) && (bare C 2 false 3)) else ((selected C (row 7) 2 true) && (bare C 2 true 3)))) else (if n < 574 then ((selected C (row 7) 1 false) && (bare C 1 false 3)) else (if n < 575 then ((selected C (row 7) 1 true) && (bare C 1 true 3)) else ((selected C (row 7) 0 false) && (bare C 0 false 3)))))))
def part24 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 584 then (if n < 580 then (if n < 578 then (if n < 577 then ((selected C (row 7) 0 true) && (bare C 0 true 3)) else ((selected C (row 7) 3 false) && (bare C 3 false 5))) else (if n < 579 then ((selected C (row 7) 3 true) && (bare C 3 true 5)) else ((selected C (row 7) 2 false) && (bare C 2 false 5)))) else (if n < 582 then (if n < 581 then ((selected C (row 7) 2 true) && (bare C 2 true 5)) else ((selected C (row 7) 1 false) && (bare C 1 false 5))) else (if n < 583 then ((selected C (row 7) 1 true) && (bare C 1 true 5)) else ((selected C (row 7) 0 false) && (bare C 0 false 5))))) else (if n < 588 then (if n < 586 then (if n < 585 then ((selected C (row 7) 0 true) && (bare C 0 true 5)) else ((selected C (row 7) 3 false) && (bare C 3 false 6))) else (if n < 587 then ((selected C (row 7) 3 true) && (bare C 3 true 6)) else ((selected C (row 7) 2 false) && (bare C 2 false 6)))) else (if n < 590 then (if n < 589 then ((selected C (row 7) 2 true) && (bare C 2 true 6)) else ((selected C (row 7) 1 false) && (bare C 1 false 6))) else (if n < 591 then ((selected C (row 7) 1 true) && (bare C 1 true 6)) else (if n < 592 then ((selected C (row 7) 0 false) && (bare C 0 false 6)) else ((selected C (row 7) 0 true) && (bare C 0 true 6)))))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else if n < 408 then part16 C n else if n < 432 then part17 C n else if n < 456 then part18 C n else if n < 480 then part19 C n else if n < 504 then part20 C n else if n < 528 then part21 C n else if n < 552 then part22 C n else if n < 576 then part23 C n else part24 C n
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
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 0) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 0) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 0) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 0) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 0)),
    toClause (fact10 C (row 0)),
    toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (fact13 C (row 0)),
    toClause (fact14 C (row 0)),
    toClause (singleOff _ (hc 1)),
    toClause (andLeft (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 0) 1 false) (wire C 1 0 false))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 0) 3 false) (wire C 3 0 false)),
    toClause (andIntro (selected C (row 0) 3 false) (wire C 3 0 false)),
    toClause (andLeft (selected C (row 0) 3 true) (wire C 3 0 true)),
    toClause (fact15 C (row 0)),
    toClause (fact16 C (row 0)),
    toClause (fact17 C (row 0)),
    toClause (fact18 C (row 0)),
    toClause (fact19 C (row 0)),
    toClause (fact20 C (row 0)),
    toClause (singleOff _ (hc 0)),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 0))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 0)),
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
    toClause (fact21 C (row 0) 0 h.1 (h.2 0).1 ((h.2 0).2 0 (by decide))),
    toClause (fact22 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact23 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 1 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 2)),
    toClause (fact21 C (row 0) 2 h.1 (h.2 0).1 ((h.2 0).2 2 (by decide))),
    toClause (fact22 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact23 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 3 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andLeft (selected C (row 0) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 0) 3 false) (bare C 3 false 5))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 3 true) (bare C 3 true 5)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact21 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (fact22 C (row 0) 6 h.1 (h.2 0).1 (by decide)),
    toClause (fact23 C (row 0) 6 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 6 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 6 h.1 (h.2 0).1 (by decide)),
    toClause (fact0 C (row 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact26 C (row 1)),
    toClause (fact27 C (row 1)),
    toClause (andLeft (selected C (row 1) 3 false) (wire C 3 2 false)),
    toClause (andRight (selected C (row 1) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 1) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 1) 3 true) (wire C 3 2 true)),
    toClause (andRight (selected C (row 1) 3 true) (wire C 3 2 true)),
    toClause (andIntro (selected C (row 1) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact28 C (row 1)),
    toClause (fact7 C (row 1))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact8 C (row 1)),
    toClause (fact29 C (row 1)),
    toClause (fact30 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 1) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 1) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 1) 3 true) (wire C 3 1 true)),
    toClause (andRight (selected C (row 1) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 1) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 1)),
    toClause (fact10 C (row 1)),
    toClause (fact31 C (row 1))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact32 C (row 1)),
    toClause (fact13 C (row 1)),
    toClause (fact14 C (row 1)),
    toClause (fact33 C (row 1)),
    toClause (fact34 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andLeft (selected C (row 1) 3 false) (wire C 3 0 false)),
    toClause (andRight (selected C (row 1) 3 false) (wire C 3 0 false)),
    toClause (andLeft (selected C (row 1) 3 true) (wire C 3 0 true)),
    toClause (andRight (selected C (row 1) 3 true) (wire C 3 0 true)),
    toClause (fact15 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact35 C (row 1))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact36 C (row 1)),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 0)),
    toClause (andIntro (selected C (row 1) 3 false) (bare C 3 false 0)),
    toClause (andLeft (selected C (row 1) 3 true) (bare C 3 true 0)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 0))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact21 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 1)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 1) 3 true) (bare C 3 true 1)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 1)),
    toClause (andIntro (selected C (row 1) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 1))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (fact21 C (row 1) 1 h.1 (h.2 1).1 ((h.2 1).2 1 (by decide))),
    toClause (fact22 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact23 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact38 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact39 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact40 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact22 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact23 C (row 1) 3 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact38 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact39 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact40 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 4)),
    toClause (andIntro (selected C (row 1) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 4))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 1) 4 h.1 (h.2 1).1 ((h.2 1).2 4 (by decide))),
    toClause (fact22 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact37 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact23 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact38 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact39 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact40 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 3 false) (bare C 3 false 6)),
    toClause (andRight (selected C (row 1) 3 false) (bare C 3 false 6))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 1) 3 true) (bare C 3 true 6)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact21 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (fact0 C (row 2))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact27 C (row 2)),
    toClause (andRight (selected C (row 2) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 2) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 2) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 2)),
    toClause (fact5 C (row 2)),
    toClause (fact6 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact29 C (row 2)),
    toClause (fact30 C (row 2)),
    toClause (fact34 C (row 2))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact36 C (row 2)),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (fact21 C (row 2) 0 h.1 (h.2 2).1 ((h.2 2).2 0 (by decide))),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 2) 3 true) (bare C 3 true 1))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact21 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact22 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact23 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact24 C (row 2) 2 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact23 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact38 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact40 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 4))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 2) 4 h.1 (h.2 2).1 ((h.2 2).2 4 (by decide))),
    toClause (andLeft (selected C (row 2) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 2) 3 false) (bare C 3 false 5)),
    toClause (andLeft (selected C (row 2) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 2) 3 true) (bare C 3 true 5)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 5))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 5)),
    toClause (fact21 C (row 2) 5 h.1 (h.2 2).1 ((h.2 2).2 5 (by decide))),
    toClause (fact37 C (row 2) 6 h.1 (h.2 2).1 (by decide)),
    toClause (fact38 C (row 2) 6 h.1 (h.2 2).1 (by decide)),
    toClause (fact24 C (row 2) 6 h.1 (h.2 2).1 (by decide)),
    toClause (fact39 C (row 2) 6 h.1 (h.2 2).1 (by decide)),
    toClause (fact40 C (row 2) 6 h.1 (h.2 2).1 (by decide)),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact26 C (row 3)),
    toClause (fact27 C (row 3)),
    toClause (andIntro (selected C (row 3) 3 false) (wire C 3 2 false)),
    toClause (fact5 C (row 3))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact6 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact30 C (row 3)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 3) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 3) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 3)),
    toClause (fact31 C (row 3)),
    toClause (fact32 C (row 3)),
    toClause (fact13 C (row 3)),
    toClause (fact33 C (row 3)),
    toClause (fact34 C (row 3)),
    toClause (fact36 C (row 3))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact21 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact22 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact37 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact38 C (row 3) 1 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact39 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 2)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact21 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (fact38 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact39 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 4)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (fact22 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact23 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact24 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact40 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (andRight (selected C (row 3) 3 false) (bare C 3 false 6)),
    toClause (andLeft (selected C (row 3) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 3) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 6))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 6)),
    toClause (fact21 C (row 3) 6 h.1 (h.2 3).1 ((h.2 3).2 6 (by decide))),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact27 C (row 4)),
    toClause (andLeft (selected C (row 4) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 4) 3 false) (wire C 3 2 false)),
    toClause (andRight (selected C (row 4) 3 true) (wire C 3 2 true)),
    toClause (andIntro (selected C (row 4) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 4))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact28 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact29 C (row 4)),
    toClause (fact30 C (row 4)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 4) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 4) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 4) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 4))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4)),
    toClause (fact31 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact32 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (fact33 C (row 4)),
    toClause (fact34 C (row 4)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (fact16 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact36 C (row 4)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 0)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 0)),
    toClause (andLeft (selected C (row 4) 3 true) (bare C 3 true 0))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 0)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (fact21 C (row 4) 0 h.1 (h.2 4).1 ((h.2 4).2 0 (by decide))),
    toClause (fact37 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact23 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact38 C (row 4) 1 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact39 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact40 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact21 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (fact37 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact38 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact22 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact23 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact38 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact24 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact39 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact40 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 5)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 5))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (fact21 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (andLeft (selected C (row 4) 3 false) (bare C 3 false 6)),
    toClause (andRight (selected C (row 4) 3 false) (bare C 3 false 6)),
    toClause (andLeft (selected C (row 4) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 4) 3 true) (bare C 3 true 6)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 6))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (fact21 C (row 4) 6 h.1 (h.2 4).1 ((h.2 4).2 6 (by decide))),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact26 C (row 5)),
    toClause (fact27 C (row 5)),
    toClause (andLeft (selected C (row 5) 3 false) (wire C 3 2 false)),
    toClause (andRight (selected C (row 5) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 5) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 5) 3 true) (wire C 3 2 true))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 5) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 5)),
    toClause (fact5 C (row 5)),
    toClause (fact6 C (row 5)),
    toClause (fact28 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact30 C (row 5)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 5) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 5) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 5) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 5) 3 true) (wire C 3 1 true))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact9 C (row 5)),
    toClause (fact10 C (row 5)),
    toClause (fact11 C (row 5)),
    toClause (fact31 C (row 5)),
    toClause (fact12 C (row 5)),
    toClause (fact32 C (row 5)),
    toClause (fact13 C (row 5)),
    toClause (fact14 C (row 5)),
    toClause (fact33 C (row 5)),
    toClause (fact34 C (row 5)),
    toClause (andIntro (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 5) 3 false) (wire C 3 0 false)),
    toClause (fact16 C (row 5)),
    toClause (fact41 C (row 5)),
    toClause (fact17 C (row 5))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (fact36 C (row 5)),
    toClause (fact22 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact37 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact23 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact38 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact24 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact39 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact25 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact40 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 5) 3 true) (bare C 3 true 1)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 1))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (fact21 C (row 5) 1 h.1 (h.2 5).1 ((h.2 5).2 1 (by decide))),
    toClause (fact22 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact37 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact23 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact38 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact24 C (row 5) 2 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact39 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact25 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact40 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 3)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 3))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (fact21 C (row 5) 3 h.1 (h.2 5).1 ((h.2 5).2 3 (by decide))),
    toClause (andLeft (selected C (row 5) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 5) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 5) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 4))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 5) 4 h.1 (h.2 5).1 ((h.2 5).2 4 (by decide))),
    toClause (fact37 C (row 5) 5 h.1 (h.2 5).1 (by decide)),
    toClause (fact38 C (row 5) 5 h.1 (h.2 5).1 (by decide)),
    toClause (fact39 C (row 5) 5 h.1 (h.2 5).1 (by decide)),
    toClause (fact40 C (row 5) 5 h.1 (h.2 5).1 (by decide)),
    toClause (fact0 C (row 6)),
    toClause (fact1 C (row 6)),
    toClause (fact2 C (row 6)),
    toClause (fact3 C (row 6)),
    toClause (fact26 C (row 6)),
    toClause (fact27 C (row 6)),
    toClause (andLeft (selected C (row 6) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 6) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 6) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 6))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 6)),
    toClause (fact6 C (row 6)),
    toClause (fact7 C (row 6)),
    toClause (fact29 C (row 6)),
    toClause (fact30 C (row 6)),
    toClause (andIntro (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 6) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 6) 3 true) (wire C 3 1 true)),
    toClause (fact10 C (row 6)),
    toClause (fact11 C (row 6)),
    toClause (fact12 C (row 6)),
    toClause (fact32 C (row 6)),
    toClause (fact13 C (row 6)),
    toClause (fact34 C (row 6)),
    toClause (andLeft (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 6) 1 false) (wire C 1 0 false))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 6) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 6) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 6) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 6) 3 false) (wire C 3 0 false)),
    toClause (andIntro (selected C (row 6) 3 false) (wire C 3 0 false)),
    toClause (andLeft (selected C (row 6) 3 true) (wire C 3 0 true)),
    toClause (fact15 C (row 6)),
    toClause (fact41 C (row 6)),
    toClause (fact17 C (row 6)),
    toClause (fact18 C (row 6)),
    toClause (fact19 C (row 6)),
    toClause (fact35 C (row 6)),
    toClause (fact22 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact23 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact38 C (row 6) 0 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact39 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact25 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact40 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact37 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact23 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact38 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact24 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact39 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact25 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact40 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (andLeft (selected C (row 6) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 2)),
    toClause (andLeft (selected C (row 6) 3 true) (bare C 3 true 2)),
    toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 2))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 2)),
    toClause (fact21 C (row 6) 2 h.1 (h.2 6).1 ((h.2 6).2 2 (by decide))),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 3)),
    toClause (andLeft (selected C (row 6) 3 true) (bare C 3 true 3)),
    toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 3)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 3))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 3)),
    toClause (fact21 C (row 6) 3 h.1 (h.2 6).1 ((h.2 6).2 3 (by decide))),
    toClause (andLeft (selected C (row 6) 3 false) (bare C 3 false 4)),
    toClause (andRight (selected C (row 6) 3 false) (bare C 3 false 4)),
    toClause (andLeft (selected C (row 6) 3 true) (bare C 3 true 4)),
    toClause (andRight (selected C (row 6) 3 true) (bare C 3 true 4)),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 4))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (fact21 C (row 6) 4 h.1 (h.2 6).1 ((h.2 6).2 4 (by decide))),
    toClause (fact22 C (row 6) 5 h.1 (h.2 6).1 (by decide)),
    toClause (fact39 C (row 6) 5 h.1 (h.2 6).1 (by decide)),
    toClause (fact0 C (row 7)),
    toClause (fact1 C (row 7)),
    toClause (fact2 C (row 7)),
    toClause (fact3 C (row 7)),
    toClause (fact26 C (row 7))⟩
theorem satBlock48 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block48, ClauseSat (model C) c := by
  simp only [block48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 7)),
    toClause (andLeft (selected C (row 7) 3 false) (wire C 3 2 false)),
    toClause (andRight (selected C (row 7) 3 false) (wire C 3 2 false)),
    toClause (andIntro (selected C (row 7) 3 false) (wire C 3 2 false)),
    toClause (andLeft (selected C (row 7) 3 true) (wire C 3 2 true)),
    toClause (andRight (selected C (row 7) 3 true) (wire C 3 2 true)),
    toClause (andIntro (selected C (row 7) 3 true) (wire C 3 2 true)),
    toClause (fact4 C (row 7)),
    toClause (fact5 C (row 7)),
    toClause (fact6 C (row 7)),
    toClause (fact28 C (row 7)),
    toClause (fact7 C (row 7)),
    toClause (fact8 C (row 7)),
    toClause (fact29 C (row 7)),
    toClause (fact30 C (row 7)),
    toClause (andLeft (selected C (row 7) 2 false) (wire C 2 1 false))⟩
theorem satBlock49 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block49, ClauseSat (model C) c := by
  simp only [block49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 7) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 7) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 7) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 7) 2 true) (wire C 2 1 true)),
    toClause (andLeft (selected C (row 7) 3 false) (wire C 3 1 false)),
    toClause (andRight (selected C (row 7) 3 false) (wire C 3 1 false)),
    toClause (andIntro (selected C (row 7) 3 false) (wire C 3 1 false)),
    toClause (andLeft (selected C (row 7) 3 true) (wire C 3 1 true)),
    toClause (andRight (selected C (row 7) 3 true) (wire C 3 1 true)),
    toClause (andIntro (selected C (row 7) 3 true) (wire C 3 1 true)),
    toClause (fact9 C (row 7)),
    toClause (fact11 C (row 7)),
    toClause (fact12 C (row 7)),
    toClause (fact32 C (row 7)),
    toClause (fact13 C (row 7)),
    toClause (fact14 C (row 7))⟩
theorem satBlock50 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block50, ClauseSat (model C) c := by
  simp only [block50,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact33 C (row 7)),
    toClause (fact34 C (row 7)),
    toClause (andIntro (selected C (row 7) 3 true) (wire C 3 0 true)),
    toClause (fact42 C (row 7)),
    toClause (fact19 C (row 7)),
    toClause (fact36 C (row 7)),
    toClause (fact22 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact37 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact23 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact38 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact24 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact39 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact25 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (fact40 C (row 7) 0 h.1 (h.2 7).1 (by decide)),
    toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 1)),
    toClause (andLeft (selected C (row 7) 3 true) (bare C 3 true 1))⟩
theorem satBlock51 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block51, ClauseSat (model C) c := by
  simp only [block51,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 1)),
    toClause (andLeft (selected C (row 7) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 7) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 7) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 1)),
    toClause (fact21 C (row 7) 1 h.1 (h.2 7).1 ((h.2 7).2 1 (by decide))),
    toClause (andLeft (selected C (row 7) 3 false) (bare C 3 false 2)),
    toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 2))⟩
theorem satBlock52 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block52, ClauseSat (model C) c := by
  simp only [block52,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 7) 3 true) (bare C 3 true 2)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 2)),
    toClause (andIntro (selected C (row 7) 3 true) (bare C 3 true 2)),
    toClause (andLeft (selected C (row 7) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 7) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 7) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 2)),
    toClause (fact21 C (row 7) 2 h.1 (h.2 7).1 ((h.2 7).2 2 (by decide)))⟩
theorem satBlock53 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block53, ClauseSat (model C) c := by
  simp only [block53,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 3)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 3)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 7) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 7) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 3)),
    toClause (fact21 C (row 7) 3 h.1 (h.2 7).1 ((h.2 7).2 3 (by decide))),
    toClause (fact22 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact37 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact23 C (row 7) 4 h.1 (h.2 7).1 (by decide))⟩
theorem satBlock54 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block54, ClauseSat (model C) c := by
  simp only [block54,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact38 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact24 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact39 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact25 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (fact40 C (row 7) 4 h.1 (h.2 7).1 (by decide)),
    toClause (andRight (selected C (row 7) 3 false) (bare C 3 false 5)),
    toClause (andRight (selected C (row 7) 3 true) (bare C 3 true 5)),
    toClause (andLeft (selected C (row 7) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 7) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 7) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 7) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 7) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 7) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 7) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 7) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 7) 0 true) (bare C 0 true 5))⟩
theorem satBlock55 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block55, ClauseSat (model C) c := by
  simp only [block55,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact21 C (row 7) 5 h.1 (h.2 7).1 ((h.2 7).2 5 (by decide))),
    toClause (forbid2 C h he 0 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 0 1 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 0 1 false 3 false (by decide +kernel))⟩
theorem satBlock56 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block56, ClauseSat (model C) c := by
  simp only [block56,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 0 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 0 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 0 2 true 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 1 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 0 true 3 false (by decide +kernel))⟩
theorem satBlock57 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block57, ClauseSat (model C) c := by
  simp only [block57,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 1 0 true 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 1 true 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 1 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 1 2 true 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 2 false (by decide +kernel))⟩
theorem satBlock58 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block58, ClauseSat (model C) c := by
  simp only [block58,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 2 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 2 1 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 1 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 1 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 2 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 2 2 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 2 2 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 3 0 true 1 true (by decide +kernel))⟩
theorem satBlock59 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block59, ClauseSat (model C) c := by
  simp only [block59,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 3 0 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 3 1 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 1 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 1 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 1 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 1 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 0 false 3 true (by decide +kernel)),
    toClause (forbid2 C h he 4 0 true 3 false (by decide +kernel)),
    toClause (forbid2 C h he 4 1 false 2 false (by decide +kernel)),
    toClause (forbid2 C h he 4 1 false 2 true (by decide +kernel)),
    toClause (forbid2 C h he 4 1 true 2 false (by decide +kernel))⟩
theorem satBlock60 (C : AndCountCircuit 8) (h : Feasible C) (he : C.outVars = ∅) (hc : ∀ i : Fin 4, selected C (row 0) i true = false) :
    ∀ c ∈ block60, ClauseSat (model C) c := by
  simp only [block60,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (forbid2 C h he 4 1 true 2 true (by decide +kernel)),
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
end PEqualNP.Outside.L_meta_139065.Graph

namespace PEqualNP.Outside.L_meta_139065.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 11, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 11, v ∈ row j := by decide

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
end PEqualNP.Outside.L_meta_139065.Graph

theorem PEqualNP.Outside.L_meta_139065 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_139065.Graph.ruleOut C small sep
