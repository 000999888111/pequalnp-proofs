import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138091.Graph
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


def evaluate (C : AndCountCircuit 8) (U : Finset V) : Bool :=
  decide (∃ i : Fin 4, tap C i = true ∧ sim C U 4 i = true)

theorem evaluate_eq (C : AndCountCircuit 8) (small : C.size ≤ 4) (emptyOut : C.outVars = ∅)
    (U : Finset V) : evaluate C U = C.eval U := by
  unfold evaluate eval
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

theorem unfoldGate (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V) (i : Fin 4) :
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
  rw [unfoldGate C small] at off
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
    (off : evaluate C U = false) (i : Fin 4) (hi : reach C U i = true) : sim C U 4 i = false := by
  induction k : 4 - i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases fromParent C U i hi with tap | ⟨j,lt,rj,w⟩
    · have yes : evaluate C U = true := decide_eq_true ⟨i,tap,ht⟩
      simp [off] at yes
    · have oj := ih (4-j.val) (by omega) j rj rfl
      have os := chosen_off C small U j oj
      have pos : raw C U j (pick C U j) = true := decide_eq_true (Or.inr ⟨i,w,ht⟩)
      simp [os] at pos

def selected (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) (s : Bool) : Bool :=
  reach C U i && (pick C U i == s)

theorem noSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : evaluate C U = false) (i : Fin 4) (s : Bool) (v : V) (mem : v ∈ U)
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
    (off : evaluate C U = false) (v : V) (on : evaluate C (insert v U) = true) :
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
      rw [unfoldGate C small]
      cases h : pick C U i <;> simp_all
  obtain ⟨i,t,g⟩ := of_decide_eq_true on
  simp [preserve i (tap_reach C U i t)] at g

end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount

def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (packBits n (fun i => f (i+1)))

theorem packSmall (n : Nat) (f : Nat → Bool) : packBits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [packBits]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    simp only [packBits,Nat.bit_val,Nat.pow_succ]
    cases e : f 0 <;> simp <;> omega

theorem packTest (n i : Nat) (f : Nat → Bool) (lt : i < n) :
    (packBits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [packBits,Nat.testBit_bit_zero]
    | succ i =>
      rw [packBits,Nat.testBit_bit_succ]
      exact ih i (fun j => f (j+1)) (by omega)

def slot (i : Fin 4) (s : Bool) := 2*i.val+s.toNat
def encodeChoice (f : Fin 4 → Bool) := packBits 4 (fun i => f (Fin.ofNat 4 i))
def encodeTerminal (C : AndCountCircuit 8) (v : V) := packBits 8
  (fun n => bare C (n/2) (decide (n%2=1)) v)
def encodeOut (C : AndCountCircuit 8) := packBits 4 (fun n => tap C n)
def encodeWires (C : AndCountCircuit 8) := packBits 12 (fun n =>
  match n with
  | 0 => wire C 1 0 false | 1 => wire C 1 0 true
  | 2 => wire C 2 0 false | 3 => wire C 2 1 false
  | 4 => wire C 2 0 true | 5 => wire C 2 1 true
  | 6 => wire C 3 0 false | 7 => wire C 3 1 false | 8 => wire C 3 2 false
  | 9 => wire C 3 0 true | 10 => wire C 3 1 true | _ => wire C 3 2 true)

def address (i j : Nat) (s : Bool) := i*(i-1)+i*s.toNat+j

theorem choiceBit (f : Fin 4 → Bool) (i : Fin 4) : (encodeChoice f).testBit i.val = f i := by
  rw [encodeChoice,packTest _ _ _ i.isLt]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem terminalBit (C : AndCountCircuit 8) (v : V) (i : Fin 4) (s : Bool) :
    (encodeTerminal C v).testBit (slot i s) = bare C i s v := by
  fin_cases i <;> cases s <;> rw [encodeTerminal,packTest _ _ _ (by decide)] <;> rfl

theorem outBit (C : AndCountCircuit 8) (i : Fin 4) :
    (encodeOut C).testBit i = tap C i := packTest _ _ _ i.isLt

theorem wireBit (C : AndCountCircuit 8) (i j : Fin 4) (s : Bool) (h : j < i) :
    (encodeWires C).testBit (address i j s) = wire C i j s := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  all_goals cases s <;> rw [encodeWires,packTest _ _ _ (by decide)] <;> rfl

def flatReach (t : Fin 4 → Bool) (edge : Fin 4 → Fin 4 → Bool) : Fin 4 → Bool :=
  let r3 := t 3
  let r2 := t 2 || (r3 && edge 3 2)
  let r1 := t 1 || (r2 && edge 2 1) || (r3 && edge 3 1)
  let r0 := t 0 || (r1 && edge 1 0) || (r2 && edge 2 0) || (r3 && edge 3 0)
  fun i => if i=0 then r0 else if i=1 then r1 else if i=2 then r2 else r3

def reachMask (w o a : Nat) := flatReach (fun i => o.testBit i)
  (fun i j => w.testBit (address i j (a.testBit i.val)))

def branchMask (w o a : Nat) := packBits 8 (fun n =>
  reachMask w o a (Fin.ofNat 4 (n/2)) && (a.testBit (n/2) == decide (n%2=1)))

theorem branchBit (w o a : Nat) (i : Fin 4) (s : Bool) :
    (branchMask w o a).testBit (slot i s) = (reachMask w o a i && (a.testBit i.val == s)) := by
  fin_cases i <;> cases s <;> rw [branchMask,packTest _ _ _ (by decide)] <;> rfl

end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount

def physical (C : AndCountCircuit 8) (f : Fin 4 → Bool) :=
  flatReach (fun i => tap C i) (fun i j => wire C i j (f i))

theorem flatCongr {t u : Fin 4 → Bool} {x y : Fin 4 → Fin 4 → Bool} (ht : ∀ i, t i = u i)
    (he : ∀ i j, j < i → x i j = y i j) : flatReach t x = flatReach u y := by
  funext i
  simp only [flatReach,ht,he 1 0 (by decide),he 2 0 (by decide),he 2 1 (by decide),
    he 3 0 (by decide),he 3 1 (by decide),he 3 2 (by decide)]

theorem reachMask_eq (C : AndCountCircuit 8) (f : Fin 4 → Bool) :
    reachMask (encodeWires C) (encodeOut C) (encodeChoice f) = physical C f := by
  apply flatCongr
  · exact outBit C
  · intro i j lt
    rw [choiceBit,wireBit C i j _ lt]

theorem actualTap (C : AndCountCircuit 8) (f : Fin 4 → Bool) (i : Fin 4) (ht : tap C i = true) :
    physical C f i = true := by
  fin_cases i <;> simp [physical,flatReach,ht]

theorem actualFollow (C : AndCountCircuit 8) (f : Fin 4 → Bool) (i j : Fin 4)
    (ri : physical C f i = true) (w : wire C i j (f i) = true) : physical C f j = true := by
  have lt := wire_lt C i j _ w
  fin_cases i <;> fin_cases j <;> simp_all [physical,flatReach]

theorem physicalPick (C : AndCountCircuit 8) (U : Finset V) (i : Fin 4) :
    physical C (pick C U) i = reach C U i := by
  fin_cases i <;> rfl

theorem hitPositive (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (on : evaluate C U = true) (f : Fin 4 → Bool) :
    ∃ v ∈ U, ∃ i : Fin 4, physical C f i = true ∧ bare C i (f i) v = true := by
  have go (i : Fin 4) (r : physical C f i = true) (yes : sim C U 4 i = true) :
      ∃ v ∈ U, ∃ g : Fin 4, physical C f g = true ∧ bare C g (f g) v = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin 4 → Fin 4 → Prop)).induction) with
    | h i ih =>
      rw [unfoldGate C small,Bool.and_eq_true] at yes
      have sideOn : raw C U i (f i) = true := by
        cases e : f i
        · exact yes.1
        · exact yes.2
      rcases of_decide_eq_true sideOn with ⟨v,hv,b⟩ | ⟨j,w,b⟩
      · exact ⟨v,hv,i,r,b⟩
      · exact ih j (wire_lt C i j _ w) (actualFollow C f i j r w) b
  obtain ⟨i,t,h⟩ := of_decide_eq_true on
  exact go i (actualTap C f i t) h

theorem blockedBit (C : AndCountCircuit 8) (f : Fin 4 → Bool) (v : V) (i : Fin 4) (s : Bool) :
    ((branchMask (encodeWires C) (encodeOut C) (encodeChoice f) &&& encodeTerminal C v).testBit (slot i s)) =
      (physical C f i && (f i == s) && bare C i s v) := by
  rw [Nat.testBit_and,branchBit,terminalBit,reachMask_eq,choiceBit]

theorem maskPositive (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (on : evaluate C U = true) (f : Fin 4 → Bool) :
    ∃ v ∈ U, branchMask (encodeWires C) (encodeOut C) (encodeChoice f) &&& encodeTerminal C v ≠ 0 := by
  obtain ⟨v,hv,i,r,b⟩ := hitPositive C small U on f
  refine ⟨v,hv,?_⟩
  intro z
  have h := blockedBit C f v i (f i)
  simp [z,r,b] at h

theorem maskNegative (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : evaluate C U = false) (v : V) (hv : v ∈ U) :
    branchMask (encodeWires C) (encodeOut C) (encodeChoice (pick C U)) &&& encodeTerminal C v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 8
  · let i : Fin 4 := ⟨n/2,by omega⟩
    let s := decide (n%2=1)
    have idx : n = slot i s := by
      unfold slot s
      change n = 2*(n/2)+(decide (n%2=1)).toNat
      by_cases h : n%2=1 <;> simp [h] <;> omega
    rw [idx,blockedBit,physicalPick]
    have neg := noSelectedVar C small U off i s v hv
    change (selected C U i s && bare C i s v) = _
    cases h : selected C U i s <;> simp_all
  · have zero := Nat.testBit_lt_two_pow (i := n) (x := encodeTerminal C v) (by
        exact (packSmall 8 _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [Nat.testBit_and,zero]
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount

abbrev ShapeState := Nat × Nat × Nat × Nat

def armMask (g : Fin 4) (s : Bool) : Nat := if s then
  (#[43690,52428,61680,65280] : Array Nat).getD g.val 0
  else (#[21845,13107,3855,255] : Array Nat).getD g.val 0

theorem armTest : ∀ (g : Fin 4) (s : Bool) (a : Fin 16),
    (armMask g s).testBit a = (a.val.testBit g == s) := by decide
theorem fullTest : ∀ a : Fin 16, (65535 : Nat).testBit a = true := by decide

def arms (g : Fin 4) (r : Nat) := [0, r &&& armMask g false, r &&& armMask g true, r]
def contribution (g : Fin 4) (r : Nat) (l h : Bool) :=
  if l then (if h then r else r &&& armMask g false) else (if h then r &&& armMask g true else 0)
theorem contribution_mem (g : Fin 4) (r : Nat) (l h : Bool) :
    contribution g r l h ∈ arms g r := by cases l <;> cases h <;> simp [contribution,arms]
theorem contribution_bit (g : Fin 4) (r : Nat) (l h : Bool) (a : Fin 16) :
    (contribution g r l h).testBit a = (r.testBit a && (if a.val.testBit g then h else l)) := by
  cases e : a.val.testBit g <;> cases l <;> cases h <;> simp [contribution,Nat.testBit_and,armTest,e]

def joins : List (List Nat) → List Nat
  | [] => [0]
  | xs :: more => let ys := joins more; xs.flatMap (fun x => ys.map (fun y => x ||| y))
def options (xs : List (List Nat)) := (65535 :: joins xs).eraseDups

theorem joins_cons {x y : Nat} {xs : List Nat} {rest : List (List Nat)}
    (hx : x ∈ xs) (hy : y ∈ joins rest) : x ||| y ∈ joins (xs::rest) := by
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

def starting (o : Nat) (g : Fin 4) (rest : Nat) := if o.testBit g then 65535 else rest
theorem starting_mem {x : Nat} {xs : List (List Nat)} (o : Nat) (g : Fin 4) (hx : x ∈ joins xs) :
    starting o g x ∈ options xs := by
  cases e : o.testBit g <;> simp [starting,options,e,hx]
theorem starting_bit (o : Nat) (g : Fin 4) (x : Nat) (a : Fin 16) :
    (starting o g x).testBit a = (o.testBit g || x.testBit a) := by
  cases e : o.testBit g <;> simp [starting,e,fullTest]

def fromWire (w : Nat) (i j : Fin 4) (r : Nat) :=
  contribution i r (w.testBit (address i j false)) (w.testBit (address i j true))

theorem fromWire_bit (w : Nat) (i j : Fin 4) (r : Nat) (a : Fin 16) :
    (fromWire w i j r).testBit a = (r.testBit a && w.testBit (address i j (a.val.testBit i))) := by
  rw [fromWire,contribution_bit]
  cases e : a.val.testBit i <;> rfl

def structureState (w o : Nat) : ShapeState :=
  let z := starting o 3 0
  let y := starting o 2 (fromWire w 3 2 z ||| 0)
  let x := starting o 1 (fromWire w 2 1 y ||| (fromWire w 3 1 z ||| 0))
  let u := starting o 0 (fromWire w 1 0 x ||| (fromWire w 2 0 y ||| (fromWire w 3 0 z ||| 0)))
  (u,x,y,z)

def stateMasks (s : ShapeState) (g : Fin 4) := if g=0 then s.1 else if g=1 then s.2.1 else if g=2 then s.2.2.1 else s.2.2.2
theorem state_bit (w o : Nat) (g : Fin 4) (a : Fin 16) :
    (stateMasks (structureState w o) g).testBit a = reachMask w o a g := by
  fin_cases g <;> simp [structureState,stateMasks,reachMask,flatReach,starting_bit,fromWire_bit,Nat.testBit_or,Bool.or_assoc]

def allShapes : List ShapeState :=
  (options []).flatMap (fun z =>
    (options [arms 3 z]).flatMap (fun y =>
      (options [arms 2 y, arms 3 z]).flatMap (fun x =>
        (options [arms 1 x, arms 2 y, arms 3 z]).map (fun u => (u,x,y,z)))))

theorem structure_mem (w o : Nat) : structureState w o ∈ allShapes := by
  let z := starting o 3 0
  let y := starting o 2 (fromWire w 3 2 z ||| 0)
  let x := starting o 1 (fromWire w 2 1 y ||| (fromWire w 3 1 z ||| 0))
  have base : 0 ∈ joins [] := by decide
  have entry i j (r : Nat) : fromWire w i j r ∈ arms i r := contribution_mem _ _ _ _
  apply List.mem_flatMap.mpr
  refine ⟨z, starting_mem o 3 base, List.mem_flatMap.mpr ?_⟩
  refine ⟨y, starting_mem o 2 (joins_cons (entry 3 2 z) base), List.mem_flatMap.mpr ?_⟩
  refine ⟨x, starting_mem o 1 (joins_cons (entry 2 1 y) (joins_cons (entry 3 1 z) base)), List.mem_map.mpr ?_⟩
  exact ⟨_,starting_mem o 0 (joins_cons (entry 1 0 x) (joins_cons (entry 2 0 y) (joins_cons (entry 3 0 z) base))),rfl⟩

theorem shapeCount : allShapes.length = 572 := by decide +kernel
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
def recordedMask (s : ShapeState) (a : Fin 16) := packBits 8 (fun n =>
  (stateMasks s (Fin.ofNat 4 (n/2))).testBit a && (a.val.testBit (n/2) == decide (n%2=1)))
theorem recorded_eq (w o : Nat) (a : Fin 16) : recordedMask (structureState w o) a = branchMask w o a := by
  simp only [recordedMask,branchMask,state_bit]
def pool (s : ShapeState) := ((List.finRange 16).map (recordedMask s)).eraseDups
def profile : List Nat → Nat → Nat
  | [], _ => 0
  | p :: rest, b => Nat.bit (decide (p &&& b = 0)) (profile rest b)
def shapeKey (s : ShapeState) := s.1 + 65536*(s.2.1+65536*(s.2.2.1+65536*s.2.2.2))
def option0 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,512,514,768,771,1024,1028,1280,1285,2048,2056,2560,2570,3072,3084,3840,3855,4096,4112,4352,4369,8192,8224,8704,8738,12288,12336,13056,13107,16384,16448,17408,17476,20480,20560,21760,21845,32768,32896,34816,34952,40960,41120,43520,43690,49152,49344,52224,52428,61440,61680,65280,65535]
def option1 : List Nat := [0,1,2,3,4,5,6,7,8,9,16,18,24,27,32,36,40,45,48,54,56,63,64,65,128,130,192,195,256,260,320,325,384,390,448,455,512,520,576,585,1024,1040,1152,1170,1536,1560,1728,1755,2048,2080,2304,2340,2560,2600,2880,2925,3072,3120,3456,3510,3584,3640,4032,4095]
def option2 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,72,76,80,85,96,106,112,127,128,129,256,258,384,387,512,516,640,645,1024,1032,1280,1290,1536,1548,1920,1935,2048,2064,2176,2193,4096,4128,4352,4386,6144,6192,6528,6579,8192,8256,8704,8772,9216,9288,9728,9804,10240,10320,10880,10965,12288,12384,13568,13674,14336,14448,16256,16383]
def option3 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,512,514,768,771,1024,1028,1280,1285,2048,2056,2560,2570,3072,3084,3840,3855,4096,4112,4352,4369,8192,8224,8704,8738,12288,12336,13056,13107,16384,16448,16512,16576,17408,17476,18432,18568,19456,19660,20480,20560,21760,21845,24576,24736,27136,27306,28672,28912,32512,32767]
def option4 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,512,514,768,771,1024,1028,1280,1285,2048,2056,2560,2570,3072,3084,3840,3855,4096,4112,4128,4144,4160,4176,4224,4256,4288,4336,4352,4369,4608,4642,4864,4915,5120,5188,5376,5461,6144,6280,6656,6826,7168,7372,7936,8191]
def option5 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,72,76,80,85,96,106,112,127,128,129,256,258,384,387,512,516,640,645,1024,1032,1280,1290,1536,1548,1920,1935,2048,2064,2080,2096,2112,2128,2144,2160,2176,2193,2304,2338,2432,2483,2560,2628,2688,2773,3072,3144,3328,3434,3584,3660,3968,4095]
def option6 : List Nat := [0,1,2,3,4,5,6,7,8,9,16,18,24,27,32,36,40,45,64,68,80,86,96,100,120,127,128,129,256,258,384,387,512,516,640,645,768,774,896,903,1024,1032,1056,1064,1152,1161,1536,1572,1664,1709,2048,2064,2112,2128,2304,2322,2560,2628,2816,2902,3072,3096,3168,3192,3456,3483,3584,3684,3968,4095]
def option7 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,258,259,512,516,520,524,768,773,778,783,1024,1040,1088,1104,1280,1297,1536,1604,1792,1877,2048,2080,2176,2208,2304,2338,2560,2696,2816,2986,3072,3120,3264,3312,3328,3379,3584,3788,3840,4095]
def option8 : List Nat := [0,1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,512,514,768,771,1024,1028,1032,1036,1280,1285,1536,1546,1792,1807,2048,2064,2112,2128,2304,2321,3072,3140,3328,3413,4096,4128,4224,4256,4608,4642,5120,5256,5632,5802,6144,6192,6336,6384,6912,6963,7168,7372,7936,8191]
def option9 : List Nat := [0,1,2,3,4,5,8,9,12,13,16,18,20,23,32,34,40,43,48,50,60,63,64,65,128,129,192,193,256,258,320,323,512,514,640,643,768,770,960,963,1024,1028,1040,1044,1088,1093,1280,1298,1344,1367,2048,2056,2080,2088,2176,2185,2560,2594,2688,2731,3072,3084,3120,3132,3264,3277,3840,3890,4032,4095]
def option10 : List Nat := [0,1,2,3,4,5,6,7,8,9,16,18,24,27,32,36,40,45,64,68,80,86,96,100,120,127,128,129,256,258,384,387,512,516,640,645,1024,1028,1280,1286,1536,1540,1920,1927,2048,2056,2080,2088,2176,2185,2560,2596,2688,2733,4096,4112,4160,4176,4352,4370,5120,5188,5376,5462,6144,6168,6240,6264,6528,6555,7680,7780,8064,8191]
def permitted : Nat → List Nat
  | 0 => option0
  | 1 => option1
  | 2 => option2
  | 3 => option3
  | 4 => option4
  | 5 => option5
  | 6 => option6
  | 7 => option7
  | 8 => option8
  | 9 => option9
  | 10 => option10
  | _ => []
def expectedLen (k : Nat) := (#[16,12,14,15,13,12,12,12,13,12,13] : Array Nat).getD k 0
def layout (s : ShapeState) : Nat × List Nat :=
  let k := shapeKey s
  (if k < 18446744073693822204 then (if k < 18446744073457844223 then (if k < 18446744069683019007 then (if k < 18446744069682958143 then (if k < 18446744069667291135 then (if k < 18446742978492891135 then (if k = 18446463698244468735 then (1,[85,101,133,86,102,134,89,105,137,90,106,138]) else (11,[])) else if k = 18446742978492891135 then (1,[149,165,69,150,166,70,153,169,73,154,170,74]) else (if k = 18446744069431361535 then (1,[85,89,145,86,90,146,101,105,161,102,106,162]) else (11,[]))) else if k = 18446744069667291135 then (1,[85,89,97,86,90,98,149,153,161,150,154,162]) else (if k < 18446744069682957567 then (if k = 18446744069682955263 then (5,[85,86,89,90,149,150,152,101,102,105,106,160]) else (11,[])) else if k = 18446744069682957567 then (5,[89,90,85,86,153,154,148,105,106,101,102,160]) else (11,[]))) else if k = 18446744069682958143 then (5,[85,86,89,90,101,102,104,149,150,153,154,160]) else (if k < 18446744069683016691 then (if k < 18446744069682958335 then (if k = 18446744069682958287 then (5,[89,90,85,86,105,106,100,153,154,149,150,160]) else (11,[])) else if k = 18446744069682958335 then (4,[85,86,89,90,101,102,105,106,149,150,153,154,160]) else (if k = 18446744069683015935 then (7,[85,86,89,90,101,102,105,106,148,152,161,162]) else (11,[]))) else if k = 18446744069683016691 then (6,[85,86,88,101,102,105,106,149,150,152,161,162]) else (if k < 18446744069683019004 then (if k = 18446744069683016703 then (8,[85,86,89,90,101,102,105,106,149,150,152,161,162]) else (11,[])) else if k = 18446744069683019004 then (6,[89,90,84,105,106,101,102,153,154,148,161,162]) else (11,[])))) else if k = 18446744069683019007 then (8,[89,90,85,86,105,106,101,102,153,154,148,161,162]) else (if k < 18446744069683019763 then (if k < 18446744069683019724 then (if k < 18446744069683019571 then (if k = 18446744069683019535 then (7,[85,86,89,90,149,150,153,154,100,104,161,162]) else (11,[])) else if k = 18446744069683019571 then (6,[85,86,88,149,150,153,154,101,102,104,161,162]) else (if k = 18446744069683019583 then (8,[85,86,89,90,149,150,153,154,101,102,104,161,162]) else (11,[]))) else if k = 18446744069683019724 then (6,[89,90,84,153,154,149,150,105,106,100,161,162]) else (if k < 18446744069683019760 then (if k = 18446744069683019727 then (8,[89,90,85,86,153,154,149,150,105,106,100,161,162]) else (11,[])) else if k = 18446744069683019760 then (9,[84,88,101,102,105,106,149,150,153,154,161,162]) else (11,[]))) else if k = 18446744069683019763 then (10,[85,86,88,101,102,105,106,149,150,153,154,161,162]) else (if k < 18446744073457831935 then (if k < 18446744069683019775 then (if k = 18446744069683019772 then (10,[89,90,84,105,106,101,102,153,154,149,150,161,162]) else (11,[])) else if k = 18446744069683019775 then (2,[85,89,101,105,149,153,161,86,90,102,106,150,154,162]) else (if k = 18446744073456910335 then (1,[101,105,81,102,106,82,165,169,145,166,170,146]) else (11,[]))) else if k = 18446744073457831935 then (7,[101,102,105,106,85,86,89,90,164,168,145,146]) else (if k < 18446744073457844031 then (if k = 18446744073457840383 then (5,[101,102,105,106,165,166,168,85,86,89,90,144]) else (11,[])) else if k = 18446744073457844031 then (6,[101,102,104,85,86,89,90,165,166,168,145,146]) else (11,[]))))) else if k = 18446744073457844223 then (8,[101,102,105,106,85,86,89,90,165,166,168,145,146]) else (if k < 18446744073457893372 then (if k < 18446744073457893135 then (if k < 18446744073457889523 then (if k < 18446744073457881039 then (if k = 18446744073457877247 then (5,[105,106,101,102,169,170,164,89,90,85,86,144]) else (11,[])) else if k = 18446744073457881039 then (6,[105,106,100,89,90,85,86,169,170,164,145,146]) else (if k = 18446744073457881087 then (8,[105,106,101,102,89,90,85,86,169,170,164,145,146]) else (11,[]))) else if k = 18446744073457889523 then (5,[101,102,105,106,85,86,88,165,166,169,170,144]) else (if k < 18446744073457889535 then (if k = 18446744073457889532 then (5,[105,106,101,102,89,90,84,169,170,165,166,144]) else (11,[])) else if k = 18446744073457889535 then (4,[101,102,105,106,85,86,89,90,165,166,169,170,144]) else (11,[]))) else if k = 18446744073457893135 then (9,[100,104,85,86,89,90,165,166,169,170,145,146]) else (if k < 18446744073457893327 then (if k < 18446744073457893183 then (if k = 18446744073457893171 then (6,[101,102,104,165,166,169,170,85,86,88,145,146]) else (11,[])) else if k = 18446744073457893183 then (10,[101,102,104,85,86,89,90,165,166,169,170,145,146]) else (if k = 18446744073457893324 then (6,[105,106,100,169,170,165,166,89,90,84,145,146]) else (11,[]))) else if k = 18446744073457893327 then (10,[105,106,100,89,90,85,86,169,170,165,166,145,146]) else (if k < 18446744073457893363 then (if k = 18446744073457893360 then (7,[101,102,105,106,165,166,169,170,84,88,145,146]) else (11,[])) else if k = 18446744073457893363 then (8,[101,102,105,106,165,166,169,170,85,86,88,145,146]) else (11,[])))) else if k = 18446744073457893372 then (8,[105,106,101,102,169,170,165,166,89,90,84,145,146]) else (if k < 18446744073693809919 then (if k < 18446744073693770751 then (if k < 18446744073692839935 then (if k = 18446744073457893375 then (2,[101,105,85,89,165,169,145,102,106,86,90,166,170,146]) else (11,[])) else if k = 18446744073692839935 then (1,[149,153,81,150,154,82,165,169,97,166,170,98]) else (if k = 18446744073693761535 then (7,[149,150,153,154,85,86,89,90,164,168,97,98]) else (11,[]))) else if k = 18446744073693770751 then (6,[149,150,152,85,86,89,90,165,166,168,97,98]) else (if k < 18446744073693773823 then (if k = 18446744073693773583 then (5,[149,150,153,154,165,166,168,85,86,89,90,96]) else (11,[])) else if k = 18446744073693773823 then (8,[149,150,153,154,85,86,89,90,165,166,168,97,98]) else (11,[]))) else if k = 18446744073693809919 then (6,[153,154,148,89,90,85,86,169,170,164,97,98]) else (if k < 18446744073693819135 then (if k < 18446744073693810687 then (if k = 18446744073693810447 then (5,[153,154,149,150,169,170,164,89,90,85,86,96]) else (11,[])) else if k = 18446744073693810687 then (8,[153,154,149,150,89,90,85,86,169,170,164,97,98]) else (11,[])) else if k = 18446744073693819135 then (9,[148,152,165,166,169,170,85,86,89,90,97,98]) else (if k < 18446744073693819903 then (if k = 18446744073693819891 then (6,[149,150,152,165,166,169,170,85,86,88,97,98]) else (11,[])) else if k = 18446744073693819903 then (10,[149,150,152,165,166,169,170,85,86,89,90,97,98]) else (11,[])))))) else if k = 18446744073693822204 then (6,[153,154,148,169,170,165,166,89,90,84,97,98]) else (if k < 18446744073709486335 then (if k < 18446744073708556239 then (if k < 18446744073693822972 then (if k < 18446744073693822735 then (if k < 18446744073693822723 then (if k = 18446744073693822207 then (10,[153,154,148,169,170,165,166,89,90,85,86,97,98]) else (11,[])) else if k = 18446744073693822723 then (5,[149,150,153,154,85,86,88,165,166,169,170,96]) else (if k = 18446744073693822732 then (5,[153,154,149,150,89,90,84,169,170,165,166,96]) else (11,[]))) else if k = 18446744073693822735 then (4,[149,150,153,154,165,166,169,170,85,86,89,90,96]) else (if k < 18446744073693822963 then (if k = 18446744073693822960 then (7,[149,150,153,154,165,166,169,170,84,88,97,98]) else (11,[])) else if k = 18446744073693822963 then (8,[149,150,153,154,165,166,169,170,85,86,88,97,98]) else (11,[]))) else if k = 18446744073693822972 then (8,[153,154,149,150,169,170,165,166,89,90,84,97,98]) else (if k < 18446744073708519231 then (if k < 18446744073708507135 then (if k = 18446744073693822975 then (2,[149,153,165,169,85,89,97,150,154,166,170,86,90,98]) else (11,[])) else if k = 18446744073708507135 then (9,[164,168,149,150,153,154,101,102,105,106,81,82]) else (if k = 18446744073708516351 then (6,[165,166,168,101,102,105,106,149,150,152,81,82]) else (11,[]))) else if k = 18446744073708519231 then (6,[165,166,168,149,150,153,154,101,102,104,81,82]) else (if k < 18446744073708555519 then (if k = 18446744073708519423 then (10,[165,166,168,149,150,153,154,101,102,105,106,81,82]) else (11,[])) else if k = 18446744073708555519 then (6,[169,170,164,105,106,101,102,153,154,148,81,82]) else (11,[])))) else if k = 18446744073708556239 then (6,[169,170,164,153,154,149,150,105,106,100,81,82]) else (if k < 18446744073708568335 then (if k < 18446744073708565503 then (if k < 18446744073708564735 then (if k = 18446744073708556287 then (10,[169,170,164,153,154,149,150,105,106,101,102,81,82]) else (11,[])) else if k = 18446744073708564735 then (7,[165,166,169,170,101,102,105,106,148,152,81,82]) else (if k = 18446744073708565488 then (5,[165,166,169,170,149,150,152,101,102,105,106,80]) else (11,[]))) else if k = 18446744073708565503 then (8,[165,166,169,170,101,102,105,106,149,150,152,81,82]) else (if k < 18446744073708567807 then (if k = 18446744073708567792 then (5,[169,170,165,166,153,154,148,105,106,101,102,80]) else (11,[])) else if k = 18446744073708567807 then (8,[169,170,165,166,105,106,101,102,153,154,148,81,82]) else (11,[]))) else if k = 18446744073708568335 then (7,[165,166,169,170,149,150,153,154,100,104,81,82]) else (if k < 18446744073708568527 then (if k < 18446744073708568383 then (if k = 18446744073708568368 then (5,[165,166,169,170,101,102,104,149,150,153,154,80]) else (11,[])) else if k = 18446744073708568383 then (8,[165,166,169,170,149,150,153,154,101,102,104,81,82]) else (if k = 18446744073708568512 then (5,[169,170,165,166,105,106,100,153,154,149,150,80]) else (11,[]))) else if k = 18446744073708568527 then (8,[169,170,165,166,153,154,149,150,105,106,100,81,82]) else (if k < 18446744073708568575 then (if k = 18446744073708568560 then (4,[165,166,169,170,149,150,153,154,101,102,105,106,80]) else (11,[])) else if k = 18446744073708568575 then (2,[165,169,149,153,101,105,81,166,170,150,154,102,106,82]) else (11,[]))))) else if k = 18446744073709486335 then (1,[85,86,148,89,90,152,101,102,164,105,106,168]) else (if k < 18446744073709548543 then (if k < 18446744073709538508 then (if k < 18446744073709499391 then (if k < 18446744073709490175 then (if k = 18446744073709489935 then (1,[85,86,100,89,90,104,149,150,164,153,154,168]) else (11,[])) else if k = 18446744073709490175 then (2,[85,86,101,102,149,150,164,89,90,105,106,153,154,168]) else (if k = 18446744073709499187 then (1,[85,86,88,101,102,104,149,150,152,165,166,168]) else (11,[]))) else if k = 18446744073709499391 then (2,[85,86,89,90,149,150,152,101,102,105,106,165,166,168]) else (if k < 18446744073709502463 then (if k = 18446744073709502271 then (2,[85,86,89,90,101,102,104,149,150,153,154,165,166,168]) else (11,[])) else if k = 18446744073709502463 then (3,[85,86,89,90,101,102,105,106,149,150,153,154,165,166,168]) else (11,[]))) else if k = 18446744073709538508 then (1,[89,90,84,105,106,100,153,154,148,169,170,164]) else (if k < 18446744073709547760 then (if k < 18446744073709539279 then (if k = 18446744073709538559 then (2,[89,90,85,86,153,154,148,105,106,101,102,169,170,164]) else (11,[])) else if k = 18446744073709539279 then (2,[89,90,85,86,105,106,100,153,154,149,150,169,170,164]) else (if k = 18446744073709539327 then (3,[89,90,85,86,105,106,101,102,153,154,149,150,169,170,164]) else (11,[]))) else if k = 18446744073709547760 then (1,[101,102,84,105,106,88,165,166,148,169,170,152]) else (if k < 18446744073709548531 then (if k = 18446744073709547775 then (2,[101,102,85,86,165,166,148,105,106,89,90,169,170,152]) else (11,[])) else if k = 18446744073709548531 then (2,[101,102,105,106,85,86,88,165,166,169,170,149,150,152]) else (11,[])))) else if k = 18446744073709548543 then (3,[101,102,105,106,85,86,89,90,165,166,169,170,149,150,152]) else (if k < 18446744073709551564 then (if k < 18446744073709551375 then (if k < 18446744073709550847 then (if k = 18446744073709550844 then (2,[105,106,101,102,89,90,84,169,170,165,166,153,154,148]) else (11,[])) else if k = 18446744073709550847 then (3,[105,106,101,102,89,90,85,86,169,170,165,166,153,154,148]) else (if k = 18446744073709551360 then (1,[149,150,84,153,154,88,165,166,100,169,170,104]) else (11,[]))) else if k = 18446744073709551375 then (2,[149,150,165,166,85,86,100,153,154,169,170,89,90,104]) else (if k < 18446744073709551423 then (if k = 18446744073709551411 then (2,[149,150,153,154,85,86,88,165,166,169,170,101,102,104]) else (11,[])) else if k = 18446744073709551423 then (3,[149,150,153,154,165,166,169,170,85,86,89,90,101,102,104]) else (11,[]))) else if k = 18446744073709551564 then (2,[153,154,149,150,89,90,84,169,170,165,166,105,106,100]) else (if k < 18446744073709551603 then (if k < 18446744073709551600 then (if k = 18446744073709551567 then (3,[153,154,149,150,169,170,165,166,89,90,85,86,105,106,100]) else (11,[])) else if k = 18446744073709551600 then (2,[165,166,149,150,101,102,84,169,170,153,154,105,106,88]) else (11,[])) else if k = 18446744073709551603 then (3,[165,166,169,170,149,150,153,154,101,102,105,106,85,86,88]) else (if k < 18446744073709551615 then (if k = 18446744073709551612 then (3,[169,170,165,166,153,154,149,150,105,106,101,102,89,90,84]) else (11,[])) else if k = 18446744073709551615 then (0,[85,86,89,90,101,102,105,106,149,150,153,154,165,166,169,170]) else (11,[])))))))
def checkLayout (s : ShapeState) :=
  let L := pool s
  if L.length < 12 then true else
    let (k,q) := layout s
    decide (k < 11) && (q.length == expectedLen k) && (L.all (q.contains ·)) && (q.all (L.contains ·)) &&
      ((List.range 256).all (fun b => (permitted k).contains (profile q b)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog0 : ((allShapes.drop 0).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog8 : ((allShapes.drop 8).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog16 : ((allShapes.drop 16).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog24 : ((allShapes.drop 24).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog32 : ((allShapes.drop 32).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog40 : ((allShapes.drop 40).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog48 : ((allShapes.drop 48).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog56 : ((allShapes.drop 56).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog64 : ((allShapes.drop 64).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog72 : ((allShapes.drop 72).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog80 : ((allShapes.drop 80).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog88 : ((allShapes.drop 88).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog96 : ((allShapes.drop 96).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog104 : ((allShapes.drop 104).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog112 : ((allShapes.drop 112).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog120 : ((allShapes.drop 120).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog128 : ((allShapes.drop 128).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog136 : ((allShapes.drop 136).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog144 : ((allShapes.drop 144).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog152 : ((allShapes.drop 152).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog160 : ((allShapes.drop 160).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog168 : ((allShapes.drop 168).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog176 : ((allShapes.drop 176).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog184 : ((allShapes.drop 184).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog192 : ((allShapes.drop 192).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog200 : ((allShapes.drop 200).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog208 : ((allShapes.drop 208).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog216 : ((allShapes.drop 216).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog224 : ((allShapes.drop 224).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog232 : ((allShapes.drop 232).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog240 : ((allShapes.drop 240).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog248 : ((allShapes.drop 248).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog256 : ((allShapes.drop 256).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog264 : ((allShapes.drop 264).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog272 : ((allShapes.drop 272).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog280 : ((allShapes.drop 280).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog288 : ((allShapes.drop 288).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog296 : ((allShapes.drop 296).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog304 : ((allShapes.drop 304).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog312 : ((allShapes.drop 312).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog320 : ((allShapes.drop 320).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog328 : ((allShapes.drop 328).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog336 : ((allShapes.drop 336).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog344 : ((allShapes.drop 344).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog352 : ((allShapes.drop 352).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog360 : ((allShapes.drop 360).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog368 : ((allShapes.drop 368).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog376 : ((allShapes.drop 376).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog384 : ((allShapes.drop 384).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog392 : ((allShapes.drop 392).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog400 : ((allShapes.drop 400).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog408 : ((allShapes.drop 408).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog416 : ((allShapes.drop 416).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog424 : ((allShapes.drop 424).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog432 : ((allShapes.drop 432).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog440 : ((allShapes.drop 440).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog448 : ((allShapes.drop 448).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog456 : ((allShapes.drop 456).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog464 : ((allShapes.drop 464).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog472 : ((allShapes.drop 472).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog480 : ((allShapes.drop 480).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog488 : ((allShapes.drop 488).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog496 : ((allShapes.drop 496).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog504 : ((allShapes.drop 504).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog512 : ((allShapes.drop 512).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog520 : ((allShapes.drop 520).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog528 : ((allShapes.drop 528).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog536 : ((allShapes.drop 536).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog544 : ((allShapes.drop 544).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog552 : ((allShapes.drop 552).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog560 : ((allShapes.drop 560).take 8).all checkLayout = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem catalog568 : ((allShapes.drop 568).take 8).all checkLayout = true := by decide +kernel
theorem checkPieces {l : List ShapeState} {n : Nat} (left : (l.take n).all checkLayout = true)
    (right : (l.drop n).all checkLayout = true) : l.all checkLayout = true := by
  rw [← List.take_append_drop n l,List.all_append,Bool.and_eq_true]
  exact ⟨left,right⟩
set_option maxRecDepth 65536 in
theorem catalogAll : allShapes.all checkLayout = true := by
  have h576 : (allShapes.drop 576).all checkLayout = true := by rw [List.drop_eq_nil_of_le (by rw [shapeCount]; decide)]; rfl
  have h568 : (allShapes.drop 568).all checkLayout = true := checkPieces (n := 8) (catalog568) (by simpa only [List.drop_drop] using h576)
  have h560 : (allShapes.drop 560).all checkLayout = true := checkPieces (n := 8) (catalog560) (by simpa only [List.drop_drop] using h568)
  have h552 : (allShapes.drop 552).all checkLayout = true := checkPieces (n := 8) (catalog552) (by simpa only [List.drop_drop] using h560)
  have h544 : (allShapes.drop 544).all checkLayout = true := checkPieces (n := 8) (catalog544) (by simpa only [List.drop_drop] using h552)
  have h536 : (allShapes.drop 536).all checkLayout = true := checkPieces (n := 8) (catalog536) (by simpa only [List.drop_drop] using h544)
  have h528 : (allShapes.drop 528).all checkLayout = true := checkPieces (n := 8) (catalog528) (by simpa only [List.drop_drop] using h536)
  have h520 : (allShapes.drop 520).all checkLayout = true := checkPieces (n := 8) (catalog520) (by simpa only [List.drop_drop] using h528)
  have h512 : (allShapes.drop 512).all checkLayout = true := checkPieces (n := 8) (catalog512) (by simpa only [List.drop_drop] using h520)
  have h504 : (allShapes.drop 504).all checkLayout = true := checkPieces (n := 8) (catalog504) (by simpa only [List.drop_drop] using h512)
  have h496 : (allShapes.drop 496).all checkLayout = true := checkPieces (n := 8) (catalog496) (by simpa only [List.drop_drop] using h504)
  have h488 : (allShapes.drop 488).all checkLayout = true := checkPieces (n := 8) (catalog488) (by simpa only [List.drop_drop] using h496)
  have h480 : (allShapes.drop 480).all checkLayout = true := checkPieces (n := 8) (catalog480) (by simpa only [List.drop_drop] using h488)
  have h472 : (allShapes.drop 472).all checkLayout = true := checkPieces (n := 8) (catalog472) (by simpa only [List.drop_drop] using h480)
  have h464 : (allShapes.drop 464).all checkLayout = true := checkPieces (n := 8) (catalog464) (by simpa only [List.drop_drop] using h472)
  have h456 : (allShapes.drop 456).all checkLayout = true := checkPieces (n := 8) (catalog456) (by simpa only [List.drop_drop] using h464)
  have h448 : (allShapes.drop 448).all checkLayout = true := checkPieces (n := 8) (catalog448) (by simpa only [List.drop_drop] using h456)
  have h440 : (allShapes.drop 440).all checkLayout = true := checkPieces (n := 8) (catalog440) (by simpa only [List.drop_drop] using h448)
  have h432 : (allShapes.drop 432).all checkLayout = true := checkPieces (n := 8) (catalog432) (by simpa only [List.drop_drop] using h440)
  have h424 : (allShapes.drop 424).all checkLayout = true := checkPieces (n := 8) (catalog424) (by simpa only [List.drop_drop] using h432)
  have h416 : (allShapes.drop 416).all checkLayout = true := checkPieces (n := 8) (catalog416) (by simpa only [List.drop_drop] using h424)
  have h408 : (allShapes.drop 408).all checkLayout = true := checkPieces (n := 8) (catalog408) (by simpa only [List.drop_drop] using h416)
  have h400 : (allShapes.drop 400).all checkLayout = true := checkPieces (n := 8) (catalog400) (by simpa only [List.drop_drop] using h408)
  have h392 : (allShapes.drop 392).all checkLayout = true := checkPieces (n := 8) (catalog392) (by simpa only [List.drop_drop] using h400)
  have h384 : (allShapes.drop 384).all checkLayout = true := checkPieces (n := 8) (catalog384) (by simpa only [List.drop_drop] using h392)
  have h376 : (allShapes.drop 376).all checkLayout = true := checkPieces (n := 8) (catalog376) (by simpa only [List.drop_drop] using h384)
  have h368 : (allShapes.drop 368).all checkLayout = true := checkPieces (n := 8) (catalog368) (by simpa only [List.drop_drop] using h376)
  have h360 : (allShapes.drop 360).all checkLayout = true := checkPieces (n := 8) (catalog360) (by simpa only [List.drop_drop] using h368)
  have h352 : (allShapes.drop 352).all checkLayout = true := checkPieces (n := 8) (catalog352) (by simpa only [List.drop_drop] using h360)
  have h344 : (allShapes.drop 344).all checkLayout = true := checkPieces (n := 8) (catalog344) (by simpa only [List.drop_drop] using h352)
  have h336 : (allShapes.drop 336).all checkLayout = true := checkPieces (n := 8) (catalog336) (by simpa only [List.drop_drop] using h344)
  have h328 : (allShapes.drop 328).all checkLayout = true := checkPieces (n := 8) (catalog328) (by simpa only [List.drop_drop] using h336)
  have h320 : (allShapes.drop 320).all checkLayout = true := checkPieces (n := 8) (catalog320) (by simpa only [List.drop_drop] using h328)
  have h312 : (allShapes.drop 312).all checkLayout = true := checkPieces (n := 8) (catalog312) (by simpa only [List.drop_drop] using h320)
  have h304 : (allShapes.drop 304).all checkLayout = true := checkPieces (n := 8) (catalog304) (by simpa only [List.drop_drop] using h312)
  have h296 : (allShapes.drop 296).all checkLayout = true := checkPieces (n := 8) (catalog296) (by simpa only [List.drop_drop] using h304)
  have h288 : (allShapes.drop 288).all checkLayout = true := checkPieces (n := 8) (catalog288) (by simpa only [List.drop_drop] using h296)
  have h280 : (allShapes.drop 280).all checkLayout = true := checkPieces (n := 8) (catalog280) (by simpa only [List.drop_drop] using h288)
  have h272 : (allShapes.drop 272).all checkLayout = true := checkPieces (n := 8) (catalog272) (by simpa only [List.drop_drop] using h280)
  have h264 : (allShapes.drop 264).all checkLayout = true := checkPieces (n := 8) (catalog264) (by simpa only [List.drop_drop] using h272)
  have h256 : (allShapes.drop 256).all checkLayout = true := checkPieces (n := 8) (catalog256) (by simpa only [List.drop_drop] using h264)
  have h248 : (allShapes.drop 248).all checkLayout = true := checkPieces (n := 8) (catalog248) (by simpa only [List.drop_drop] using h256)
  have h240 : (allShapes.drop 240).all checkLayout = true := checkPieces (n := 8) (catalog240) (by simpa only [List.drop_drop] using h248)
  have h232 : (allShapes.drop 232).all checkLayout = true := checkPieces (n := 8) (catalog232) (by simpa only [List.drop_drop] using h240)
  have h224 : (allShapes.drop 224).all checkLayout = true := checkPieces (n := 8) (catalog224) (by simpa only [List.drop_drop] using h232)
  have h216 : (allShapes.drop 216).all checkLayout = true := checkPieces (n := 8) (catalog216) (by simpa only [List.drop_drop] using h224)
  have h208 : (allShapes.drop 208).all checkLayout = true := checkPieces (n := 8) (catalog208) (by simpa only [List.drop_drop] using h216)
  have h200 : (allShapes.drop 200).all checkLayout = true := checkPieces (n := 8) (catalog200) (by simpa only [List.drop_drop] using h208)
  have h192 : (allShapes.drop 192).all checkLayout = true := checkPieces (n := 8) (catalog192) (by simpa only [List.drop_drop] using h200)
  have h184 : (allShapes.drop 184).all checkLayout = true := checkPieces (n := 8) (catalog184) (by simpa only [List.drop_drop] using h192)
  have h176 : (allShapes.drop 176).all checkLayout = true := checkPieces (n := 8) (catalog176) (by simpa only [List.drop_drop] using h184)
  have h168 : (allShapes.drop 168).all checkLayout = true := checkPieces (n := 8) (catalog168) (by simpa only [List.drop_drop] using h176)
  have h160 : (allShapes.drop 160).all checkLayout = true := checkPieces (n := 8) (catalog160) (by simpa only [List.drop_drop] using h168)
  have h152 : (allShapes.drop 152).all checkLayout = true := checkPieces (n := 8) (catalog152) (by simpa only [List.drop_drop] using h160)
  have h144 : (allShapes.drop 144).all checkLayout = true := checkPieces (n := 8) (catalog144) (by simpa only [List.drop_drop] using h152)
  have h136 : (allShapes.drop 136).all checkLayout = true := checkPieces (n := 8) (catalog136) (by simpa only [List.drop_drop] using h144)
  have h128 : (allShapes.drop 128).all checkLayout = true := checkPieces (n := 8) (catalog128) (by simpa only [List.drop_drop] using h136)
  have h120 : (allShapes.drop 120).all checkLayout = true := checkPieces (n := 8) (catalog120) (by simpa only [List.drop_drop] using h128)
  have h112 : (allShapes.drop 112).all checkLayout = true := checkPieces (n := 8) (catalog112) (by simpa only [List.drop_drop] using h120)
  have h104 : (allShapes.drop 104).all checkLayout = true := checkPieces (n := 8) (catalog104) (by simpa only [List.drop_drop] using h112)
  have h96 : (allShapes.drop 96).all checkLayout = true := checkPieces (n := 8) (catalog96) (by simpa only [List.drop_drop] using h104)
  have h88 : (allShapes.drop 88).all checkLayout = true := checkPieces (n := 8) (catalog88) (by simpa only [List.drop_drop] using h96)
  have h80 : (allShapes.drop 80).all checkLayout = true := checkPieces (n := 8) (catalog80) (by simpa only [List.drop_drop] using h88)
  have h72 : (allShapes.drop 72).all checkLayout = true := checkPieces (n := 8) (catalog72) (by simpa only [List.drop_drop] using h80)
  have h64 : (allShapes.drop 64).all checkLayout = true := checkPieces (n := 8) (catalog64) (by simpa only [List.drop_drop] using h72)
  have h56 : (allShapes.drop 56).all checkLayout = true := checkPieces (n := 8) (catalog56) (by simpa only [List.drop_drop] using h64)
  have h48 : (allShapes.drop 48).all checkLayout = true := checkPieces (n := 8) (catalog48) (by simpa only [List.drop_drop] using h56)
  have h40 : (allShapes.drop 40).all checkLayout = true := checkPieces (n := 8) (catalog40) (by simpa only [List.drop_drop] using h48)
  have h32 : (allShapes.drop 32).all checkLayout = true := checkPieces (n := 8) (catalog32) (by simpa only [List.drop_drop] using h40)
  have h24 : (allShapes.drop 24).all checkLayout = true := checkPieces (n := 8) (catalog24) (by simpa only [List.drop_drop] using h32)
  have h16 : (allShapes.drop 16).all checkLayout = true := checkPieces (n := 8) (catalog16) (by simpa only [List.drop_drop] using h24)
  have h8 : (allShapes.drop 8).all checkLayout = true := checkPieces (n := 8) (catalog8) (by simpa only [List.drop_drop] using h16)
  have h0 : (allShapes.drop 0).all checkLayout = true := checkPieces (n := 8) (catalog0) (by simpa only [List.drop_drop] using h8)
  simpa using h0
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount

theorem profileTest (L : List Nat) (b : Nat) (i : Fin L.length) :
    (profile L b).testBit i.val = decide (L.get i &&& b = 0) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · simpa only [profile,Fin.val_succ,Nat.testBit_bit_succ,List.get_eq_getElem,List.getElem_cons_succ] using ih j

theorem profileSmall (L : List Nat) (b : Nat) : profile L b < 2^L.length := by
  induction L with
  | nil => simp [profile]
  | cons x xs ih =>
    simp only [profile,Nat.bit_val,List.length_cons,Nat.pow_succ]
    cases e : decide (x &&& b = 0) <;> simp <;> omega

theorem recoverChoice (a : Fin 16) : encodeChoice (fun i => a.val.testBit i.val) = a.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 4
  · exact choiceBit _ (⟨n,hn⟩ : Fin 4)
  · have bounds : 2^4 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    unfold encodeChoice
    rw [Nat.testBit_lt_two_pow ((packSmall 4 _).trans_le bounds),Nat.testBit_lt_two_pow (a.isLt.trans_le bounds)]

theorem poolPos (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (pos : evaluate C U = true) (m : Nat) (mem : m ∈ pool (structureState (encodeWires C) (encodeOut C))) :
    ∃ v ∈ U, m &&& encodeTerminal C v ≠ 0 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  obtain ⟨v,hv,hit⟩ := maskPositive C small U pos (fun i => a.val.testBit i.val)
  exact ⟨v,hv,by simpa only [recorded_eq,recoverChoice] using hit⟩

theorem chooseMask (C : AndCountCircuit 8) (small : C.size ≤ 4) (U : Finset V)
    (off : evaluate C U = false) (sep : ∀ v : V, v ∉ U → evaluate C (insert v U) = true) :
    ∃ m ∈ pool (structureState (encodeWires C) (encodeOut C)),
      ∀ v : V, (m &&& encodeTerminal C v = 0) ↔ v ∈ U := by
  let a : Fin 16 := ⟨encodeChoice (pick C U),packSmall 4 _⟩
  let m := recordedMask (structureState (encodeWires C) (encodeOut C)) a
  have hm : m ∈ pool (structureState (encodeWires C) (encodeOut C)) :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩)
  have neg (v : V) (hv : v ∈ U) : m &&& encodeTerminal C v = 0 := by
    simpa only [m,recorded_eq,a] using maskNegative C small U off v hv
  refine ⟨m,hm,fun v => ⟨?_,neg v⟩⟩
  intro eq
  by_contra absent
  obtain ⟨w,hw,hit⟩ := poolPos C small _ (sep v absent) m hm
  rcases Finset.mem_insert.mp hw with rfl | old
  · exact hit eq
  · exact hit (neg w old)

theorem rowIndices (R : Fin 12 → Finset V) (term : V → Nat) (L : List Nat)
    (hd : ∀ i j, i ≠ j → ∃ v ∈ R i, v ∉ R j)
    (containsRows : ∀ i, ∃ m ∈ L, ∀ v : V, (m &&& term v = 0) ↔ v ∈ R i) :
    ∃ f : Fin 12 → Fin L.length, Function.Injective f ∧
      ∀ i v, (profile L (term v)).testBit (f i).val = decide (v ∈ R i) := by
  have existsIndex (i : Fin 12) : ∃ p : Fin L.length, ∀ v : V, (L.get p &&& term v = 0) ↔ v ∈ R i := by
    obtain ⟨m,mem,facts⟩ := containsRows i
    obtain ⟨p,e⟩ := List.mem_iff_get.mp mem
    exact ⟨p,by simpa only [e] using facts⟩
  choose f spec using existsIndex
  refine ⟨f,?_,fun i v => ?_⟩
  · intro i j eq
    by_contra diff
    obtain ⟨v,vi,vj⟩ := hd i j diff
    have yes := (spec i v).2 vi
    rw [eq] at yes
    exact vj ((spec j v).1 yes)
  · rw [profileTest]
    exact decide_eq_decide.mpr (spec i v)

end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
def smallCount (x : Nat) := (4841987667533046032 : Nat) >>> (4*(x % 16)) &&& 15
def byteCount (x : Nat) := smallCount x + smallCount (x >>> 4)
def count4 (x : Nat) := smallCount (x % 16)
theorem finiteCount4 : ∀ y : Fin 16, smallCount y.val =
    ∑ i : Fin 4, ((y.val.testBit i).toNat) := by decide +kernel

theorem correctCount4 (x : Nat) : count4 x = ∑ i : Fin 4, (x.testBit i).toNat := by
  let y : Fin 16 := ⟨x % 16,Nat.mod_lt _ (by decide)⟩
  apply (finiteCount4 y).trans
  apply Finset.sum_congr rfl
  intro i _
  change ((x % 2^4).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow x 4 i]
  simp only [i.isLt,decide_true,Bool.true_and]

def count8 (x : Nat) := byteCount (x % 256)
theorem finiteCount8 : ∀ y : Fin 256, byteCount y.val =
    ∑ i : Fin 8, ((y.val.testBit i).toNat) := by decide +kernel

theorem correctCount8 (x : Nat) : count8 x = ∑ i : Fin 8, (x.testBit i).toNat := by
  let y : Fin 256 := ⟨x % 256,Nat.mod_lt _ (by decide)⟩
  apply (finiteCount8 y).trans
  apply Finset.sum_congr rfl
  intro i _
  change ((x % 2^8).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow x 8 i]
  simp only [i.isLt,decide_true,Bool.true_and]

def count12 (x : Nat) := count8 x + count4 (x >>> 8)
def active12 (x : Nat) : Finset (Fin 12) := Finset.univ.filter (fun i => x.testBit i.val)
theorem activeCount12 (x : Nat) : count12 x = (active12 x).card := by
  rw [count12,correctCount8,correctCount4]
  rw [active12,Finset.card_filter]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.testBit_shiftRight,Fin.sum_univ_zero,Nat.add_zero]
  simp only [Bool.toNat,Bool.cond_eq_ite]
  norm_num1 <;> omega
def count16 (x : Nat) := count8 x + count8 (x >>> 8)
def active16 (x : Nat) : Finset (Fin 16) := Finset.univ.filter (fun i => x.testBit i.val)
theorem activeCount16 (x : Nat) : count16 x = (active16 x).card := by
  rw [count16,correctCount8,correctCount8]
  rw [active16,Finset.card_filter]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.testBit_shiftRight,Fin.sum_univ_zero,Nat.add_zero]
  simp only [Bool.toNat,Bool.cond_eq_ite]
  norm_num1 <;> omega
theorem capacity (e : Fin 12 → Fin 16) (inj : Function.Injective e) (r p : Nat)
    (hit : ∀ i : Fin 12, r.testBit i.val = true → p.testBit (e i).val = true) :
    count12 r ≤ count16 p := by
  rw [activeCount12,activeCount16]
  apply Finset.card_le_card_of_injOn e
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit i (Finset.mem_filter.mp hi).2⟩
  · exact inj.injOn
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph

abbrev SearchStep := Nat × List Nat × List (Nat × Nat)
abbrev Cell := Nat × Nat

def splitCells (r q : Nat) (cs : List Cell) : List Cell :=
  (cs.flatMap (fun (a,b) => [(a &&& r,b &&& q),(a ^^^ (a &&& r), b ^^^ (b &&& q))])).filter
    (fun c => c.1 != 0)

def positiveGuard (q : Nat) (hist : List Nat) (pairs : List (Nat × Nat)) :=
  pairs.all (fun (i,j) => q &&& hist.getD i 0 &&& hist.getD j 0 == 0)

def feasibleCells (cs : List Cell) := cs.all (fun c => decide (count12 c.1 ≤ count16 c.2))
def walk : List SearchStep → List Cell → List Nat → Bool
  | [], _, _ => true
  | step::more, cs, hist => step.2.1.any (fun q =>
    positiveGuard q hist step.2.2 && (let next := splitCells step.1 q cs
      feasibleCells next && walk more next (q::hist)))

def cellInvariant (e : Fin 12 → Fin 16) (cs : List Cell) : Prop :=
  ∀ c ∈ cs, ∀ i : Fin 12, c.1.testBit i.val = true → c.2.testBit (e i).val = true

def listedPath (e : Fin 12 → Fin 16) : List SearchStep → List Nat → Prop
  | [], _ => True
  | s::ss, hist => ∃ q ∈ s.2.1, (∀ i : Fin 12, s.1.testBit i.val = q.testBit (e i).val) ∧
    positiveGuard q hist s.2.2 = true ∧ listedPath e ss (q::hist)

theorem splitInvariant {e : Fin 12 → Fin 16} {cs : List Cell} (valid : cellInvariant e cs) (r q : Nat)
    (col : ∀ i : Fin 12, r.testBit i.val = q.testBit (e i).val) : cellInvariant e (splitCells r q cs) := by
  intro c hc i inside
  obtain ⟨k,hk,elem⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  obtain ⟨a,b⟩ := k
  have old := valid (a,b) hk i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at elem
  rcases elem with rfl | rfl
  · simp only [Nat.testBit_and,Bool.and_eq_true] at inside ⊢
    exact ⟨old inside.1, (col i) ▸ inside.2⟩
  · change (a ^^^ (a &&& r)).testBit i.val = true at inside
    change (b ^^^ (b &&& q)).testBit (e i).val = true
    simp only [Nat.testBit_xor,Nat.testBit_and] at inside ⊢
    change a.testBit i.val = true → b.testBit (e i).val = true at old
    rw [← col]
    cases ha : a.testBit i.val <;> cases hr : r.testBit i.val <;> simp_all

theorem walk_of_path (e : Fin 12 → Fin 16) (inj : Function.Injective e) (steps : List SearchStep)
    (cs : List Cell) (hist : List Nat) (path : listedPath e steps hist) (valid : cellInvariant e cs) :
    walk steps cs hist = true := by
  induction steps generalizing cs hist with
  | nil => rfl
  | cons step more ih =>
    obtain ⟨q,hq,col,ok,rest⟩ := path
    apply List.any_eq_true.mpr
    refine ⟨q,hq,Bool.and_eq_true_iff.mpr ⟨ok,?_⟩⟩
    have next := splitInvariant valid step.1 q col
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_,ih _ _ rest next⟩
    intro c hc
    exact decide_eq_true (capacity e inj _ _ (next c hc))
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
def domain0_0 : List Nat := [15,51,85,170,204,240,255,771,1285,2570,3084,3840,3855,4369,8738,12336,13056,13107,17476,20560,21760,21845,34952,41120,43520,43690,49344,52224,52428,61440,61680,65280]
def pairs0_0 : List (Nat × Nat) := []
def domain0_1 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_1 : List (Nat × Nat) := []
def domain0_2 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_2 : List (Nat × Nat) := [(1, 0)]
def domain0_3 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_3 : List (Nat × Nat) := [(2, 1),(2, 0),(1, 0)]
def domain0_4 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0),(2, 0),(0, 1)]
def domain0_5 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(3, 2),(3, 1),(3, 0),(1, 2),(1, 0)]
def domain0_6 : List Nat := [3,5,10,12,15,17,34,48,51,68,80,85,136,160,170,192,204,240,257,514,768,771,1028,1280,1285,2056,2560,2570,3072,3084,3840,4112,4352,4369,8224,8704,8738,12288,12336,13056,16448,17408,17476,20480,20560,21760,32896,34816,34952,40960,41120,43520,49152,49344,52224,61440]
def pairs0_6 : List (Nat × Nat) := [(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 3),(4, 2),(4, 1),(4, 0),(2, 3),(2, 1)]
def domain0_7 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,20560,21760,34952,41120,43520,49344,52224,61440]
def pairs0_7 : List (Nat × Nat) := [(6, 4),(6, 2),(6, 1),(6, 0),(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 2),(4, 0),(3, 4),(3, 2),(3, 1),(2, 0),(1, 4),(1, 2),(1, 0)]
def plan0 : List SearchStep := [(1170,domain0_0,pairs0_0),(2053,domain0_1,pairs0_1),(112,domain0_2,pairs0_2),(289,domain0_3,pairs0_3),(896,domain0_4,pairs0_4),(14,domain0_5,pairs0_5),(3072,domain0_6,pairs0_6),(584,domain0_7,pairs0_7)]
def domain1_0 : List Nat := [7,56,448,3584]
def pairs1_0 : List (Nat × Nat) := []
def domain1_1 : List Nat := [7,56,448,3584]
def pairs1_1 : List (Nat × Nat) := []
def domain1_2 : List Nat := [7,56,448,3584]
def pairs1_2 : List (Nat × Nat) := [(0, 1)]
def domain1_3 : List Nat := [7,56,448,3584]
def pairs1_3 : List (Nat × Nat) := [(2, 0),(1, 2),(1, 0)]
def domain1_4 : List Nat := [27,45,54,195,325,390,585,1170,1560,1728,2340,2600,2880,3120,3456]
def pairs1_4 : List (Nat × Nat) := [(3, 1),(2, 3),(2, 1),(2, 0),(0, 3),(0, 1)]
def domain1_5 : List Nat := [7,56,448,3584]
def pairs1_5 : List (Nat × Nat) := [(4, 2),(3, 4),(3, 2),(3, 1),(1, 4),(1, 2),(0, 4),(0, 2)]
def domain1_6 : List Nat := [3,5,6,9,18,24,36,40,48,65,130,192,260,320,384,520,576,1040,1152,1536,2080,2304,2560,3072]
def pairs1_6 : List (Nat × Nat) := [(4, 5),(4, 3),(4, 2),(4, 0),(2, 3),(1, 5),(1, 4),(1, 3),(1, 2),(1, 0),(0, 5),(0, 3)]
def domain1_7 : List Nat := [7,56,448,3584]
def pairs1_7 : List (Nat × Nat) := [(5, 6),(5, 3),(5, 1),(5, 0),(3, 6),(3, 4),(3, 1),(3, 0),(2, 6),(2, 5),(2, 4),(2, 3),(2, 1),(2, 0),(1, 6),(1, 4),(1, 0)]
def plan1 : List SearchStep := [(14,domain1_0,pairs1_0),(2053,domain1_1,pairs1_1),(112,domain1_2,pairs1_2),(289,domain1_3,pairs1_3),(1170,domain1_4,pairs1_4),(584,domain1_5,pairs1_5),(3072,domain1_6,pairs1_6),(896,domain1_7,pairs1_7)]
def domain2_0 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_0 : List (Nat × Nat) := []
def domain2_1 : List Nat := [15,51,85,106,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9804,10320,10880,12384,13568,14448]
def pairs2_1 : List (Nat × Nat) := []
def domain2_2 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_2 : List (Nat × Nat) := [(0, 1)]
def domain2_3 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_3 : List (Nat × Nat) := [(1, 2),(0, 2)]
def domain2_4 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_4 : List (Nat × Nat) := [(2, 3),(2, 1),(2, 0),(1, 0),(0, 3)]
def domain2_5 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_5 : List (Nat × Nat) := [(3, 4),(3, 2),(3, 1),(3, 0),(2, 4),(2, 1),(2, 0),(1, 4),(1, 0)]
def domain2_6 : List Nat := [15,51,76,85,106,112,387,645,1290,1548,1920,2193,4386,6192,6528,8772,9288,9728,10320,10880,12384,13568,14336]
def pairs2_6 : List (Nat × Nat) := [(4, 5),(4, 3),(4, 1),(4, 0),(3, 5),(3, 2),(3, 1),(3, 0),(2, 5),(2, 1),(2, 0),(1, 5),(0, 5),(0, 1)]
def domain2_7 : List Nat := [3,5,10,12,15,17,34,48,51,68,72,76,80,85,96,106,112,129,258,384,387,516,640,645,1032,1280,1290,1536,1548,1920,2064,2176,2193,4128,4352,4386,6144,6192,6528,8256,8704,8772,9216,9288,9728,10240,10320,10880,12288,12384,13568,14336]
def pairs2_7 : List (Nat × Nat) := [(5, 6),(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 6),(4, 3),(4, 2),(4, 1),(4, 0),(3, 6),(3, 2),(3, 1),(0, 6),(0, 2)]
def plan2 : List SearchStep := [(896,domain2_0,pairs2_0),(1170,domain2_1,pairs2_1),(2053,domain2_2,pairs2_2),(584,domain2_3,pairs2_3),(112,domain2_4,pairs2_4),(14,domain2_5,pairs2_5),(289,domain2_6,pairs2_6),(3072,domain2_7,pairs2_7)]
def domain3_0 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,17476,18568,19660,20560,21760,24736,27136,28912,32512]
def pairs3_0 : List (Nat × Nat) := []
def domain3_1 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_1 : List (Nat × Nat) := []
def domain3_2 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_2 : List (Nat × Nat) := [(1, 0)]
def domain3_3 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_3 : List (Nat × Nat) := [(2, 1),(2, 0),(1, 0)]
def domain3_4 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0),(2, 0),(0, 1)]
def domain3_5 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(3, 2),(3, 1),(3, 0),(1, 2),(1, 0)]
def domain3_6 : List Nat := [3,5,10,12,15,17,34,48,51,68,80,85,136,160,170,192,204,240,257,514,768,771,1028,1280,1285,2056,2560,2570,3072,3084,3840,4112,4352,4369,8224,8704,8738,12288,12336,13056,16448,16512,16576,17408,17476,18432,18568,19456,20480,20560,21760,24576,24736,27136,28672]
def pairs3_6 : List (Nat × Nat) := [(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 3),(4, 2),(4, 1),(4, 0),(2, 3),(2, 1)]
def domain3_7 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4369,8738,12336,13056,16576,17476,18568,19456,20560,21760,24736,27136,28672]
def pairs3_7 : List (Nat × Nat) := [(6, 4),(6, 2),(6, 1),(6, 0),(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 2),(4, 0),(3, 4),(3, 2),(3, 1),(2, 0),(1, 4),(1, 2),(1, 0)]
def plan3 : List SearchStep := [(1170,domain3_0,pairs3_0),(2053,domain3_1,pairs3_1),(112,domain3_2,pairs3_2),(289,domain3_3,pairs3_3),(896,domain3_4,pairs3_4),(14,domain3_5,pairs3_5),(3072,domain3_6,pairs3_6),(584,domain3_7,pairs3_7)]
def domain4_0 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4336,4369,4642,5188,6280,7936]
def pairs4_0 : List (Nat × Nat) := []
def domain4_1 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_1 : List (Nat × Nat) := []
def domain4_2 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_2 : List (Nat × Nat) := [(1, 0)]
def domain4_3 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_3 : List (Nat × Nat) := [(2, 1),(2, 0)]
def domain4_4 : List Nat := [3,5,10,12,17,34,48,68,80,136,160,192,257,514,768,1028,1280,2056,2560,3072,4112,4128,4144,4160,4176,4224,4256,4288,4352,4608,4864,5120,5376,6144,6656,7168]
def pairs4_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0),(1, 2),(1, 0)]
def domain4_5 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(2, 3),(2, 1),(2, 0)]
def domain4_6 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_6 : List (Nat × Nat) := [(5, 4),(5, 2),(5, 1),(5, 0),(4, 2),(4, 1),(3, 4),(3, 2),(3, 1),(3, 0),(2, 1),(0, 4),(0, 2),(0, 1)]
def domain4_7 : List Nat := [15,51,85,170,204,240,771,1285,2570,3084,3840,4144,4176,4256,4288,4369,4642,4864,5188,5376,6280,6656,7168]
def pairs4_7 : List (Nat × Nat) := [(6, 5),(6, 4),(6, 3),(6, 2),(6, 1),(5, 3),(5, 2),(4, 5),(4, 3),(4, 2),(4, 1),(4, 0),(3, 2),(1, 5),(1, 3),(0, 5),(0, 3),(0, 1)]
def plan4 : List SearchStep := [(1170,domain4_0,pairs4_0),(112,domain4_1,pairs4_1),(2053,domain4_2,pairs4_2),(896,domain4_3,pairs4_3),(3072,domain4_4,pairs4_4),(14,domain4_5,pairs4_5),(584,domain4_6,pairs4_6),(289,domain4_7,pairs4_7)]
def domain5_0 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_0 : List (Nat × Nat) := []
def domain5_1 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_1 : List (Nat × Nat) := []
def domain5_2 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_2 : List (Nat × Nat) := []
def domain5_3 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_3 : List (Nat × Nat) := [(2, 1),(2, 0)]
def domain5_4 : List Nat := [3,5,10,12,17,34,48,68,72,80,96,129,258,384,516,640,1032,1280,1536,2064,2080,2112,2176,2304,2560,3072]
def pairs5_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0)]
def domain5_5 : List Nat := [15,51,85,106,387,645,1290,1548,1920,2160,2193,2338,2628,3144]
def pairs5_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(3, 0),(2, 3),(2, 0),(1, 3),(1, 2),(1, 0)]
def domain5_6 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_6 : List (Nat × Nat) := [(5, 4),(5, 3),(5, 2),(5, 1),(4, 1),(3, 4),(3, 1),(2, 4),(2, 3),(0, 5),(0, 4),(0, 3),(0, 2),(0, 1)]
def domain5_7 : List Nat := [76,112,2096,2128,2144,2432,2688,3328,3584]
def pairs5_7 : List (Nat × Nat) := [(6, 5),(6, 4),(6, 3),(6, 2),(6, 0),(5, 2),(4, 5),(4, 2),(3, 5),(3, 4),(3, 2),(1, 5),(1, 4),(1, 3),(1, 2),(0, 5),(0, 4),(0, 3)]
def plan5 : List SearchStep := [(2053,domain5_0,pairs5_0),(896,domain5_1,pairs5_1),(112,domain5_2,pairs5_2),(14,domain5_3,pairs5_3),(3072,domain5_4,pairs5_4),(1170,domain5_5,pairs5_5),(289,domain5_6,pairs5_6),(584,domain5_7,pairs5_7)]
def domain6_0 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_0 : List (Nat × Nat) := []
def domain6_1 : List Nat := [27,45,86,120,387,645,774,1161,1572,2322,2628,3096,3168,3456]
def pairs6_1 : List (Nat × Nat) := []
def domain6_2 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_2 : List (Nat × Nat) := [(0, 1)]
def domain6_3 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_3 : List (Nat × Nat) := [(1, 2),(1, 0)]
def domain6_4 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_4 : List (Nat × Nat) := [(2, 3),(2, 1),(2, 0),(0, 3),(0, 1)]
def domain6_5 : List Nat := [3,5,6,9,18,24,36,40,68,80,96,129,258,384,516,640,768,1032,1056,1152,1536,2064,2112,2304,2560,3072]
def pairs6_5 : List (Nat × Nat) := [(3, 4),(3, 2),(3, 1),(3, 0),(0, 4),(0, 2),(0, 1)]
def domain6_6 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_6 : List (Nat × Nat) := [(5, 3),(5, 0),(4, 5),(4, 3),(4, 2),(4, 1),(4, 0),(3, 0),(2, 5),(2, 3),(1, 5),(1, 3),(1, 2),(1, 0)]
def domain6_7 : List Nat := [7,100,896,1064,1664,2128,2816,3584]
def pairs6_7 : List (Nat × Nat) := [(6, 4),(6, 1),(5, 6),(5, 4),(5, 3),(5, 1),(4, 1),(3, 6),(3, 4),(3, 1),(2, 6),(2, 4),(2, 3),(2, 1),(2, 0),(0, 6),(0, 4),(0, 3)]
def plan6 : List SearchStep := [(112,domain6_0,pairs6_0),(1170,domain6_1,pairs6_1),(896,domain6_2,pairs6_2),(14,domain6_3,pairs6_3),(2053,domain6_4,pairs6_4),(3072,domain6_5,pairs6_5),(289,domain6_6,pairs6_6),(584,domain6_7,pairs6_7)]
def domain7_0 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_0 : List (Nat × Nat) := []
def domain7_1 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_1 : List (Nat × Nat) := []
def domain7_2 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_2 : List (Nat × Nat) := []
def domain7_3 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_3 : List (Nat × Nat) := [(2, 1),(2, 0)]
def domain7_4 : List Nat := [3,5,10,12,17,34,48,68,80,136,160,192,257,258,516,520,768,1040,1088,1280,1536,2080,2176,2304,2560,3072]
def pairs7_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0)]
def domain7_5 : List Nat := [15,51,85,170,204,240,773,778,1297,1604,2338,2696,3120,3264,3840]
def pairs7_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(3, 0),(2, 3),(2, 0),(1, 3),(1, 2),(1, 0)]
def domain7_6 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_6 : List (Nat × Nat) := [(5, 4),(5, 3),(5, 2),(5, 1),(4, 1),(3, 4),(3, 1),(2, 4),(2, 3),(0, 5),(0, 4),(0, 3),(0, 2),(0, 1)]
def domain7_7 : List Nat := [259,524,1104,1792,2208,2816,3328,3584]
def pairs7_7 : List (Nat × Nat) := [(6, 5),(6, 4),(6, 3),(6, 2),(6, 0),(5, 2),(4, 5),(4, 2),(3, 5),(3, 4),(3, 2),(1, 5),(1, 4),(1, 3),(1, 2),(0, 5),(0, 4),(0, 3)]
def plan7 : List SearchStep := [(2053,domain7_0,pairs7_0),(896,domain7_1,pairs7_1),(112,domain7_2,pairs7_2),(14,domain7_3,pairs7_3),(3072,domain7_4,pairs7_4),(1170,domain7_5,pairs7_5),(289,domain7_6,pairs7_6),(584,domain7_7,pairs7_7)]
def domain8_0 : List Nat := [15,51,85,170,204,240,771,1285,1546,2321,3140,4642,5256,6192,6336,6912,7936]
def pairs8_0 : List (Nat × Nat) := []
def domain8_1 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_1 : List (Nat × Nat) := []
def domain8_2 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_2 : List (Nat × Nat) := [(1, 0)]
def domain8_3 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_3 : List (Nat × Nat) := [(2, 1),(2, 0),(0, 1)]
def domain8_4 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0),(1, 0),(0, 2)]
def domain8_5 : List Nat := [3,5,10,12,17,34,48,68,80,136,160,192,257,514,768,1028,1032,1036,1280,1536,1792,2064,2112,2128,2304,3072,3328,4128,4224,4256,4608,5120,5632,6144,7168]
def pairs8_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(2, 3),(2, 1),(2, 0),(1, 3),(1, 0)]
def domain8_6 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_6 : List (Nat × Nat) := [(5, 4),(5, 1),(5, 0),(4, 1),(4, 0),(3, 4),(3, 2),(3, 1),(3, 0),(2, 4),(2, 1),(1, 0)]
def domain8_7 : List Nat := [15,51,85,170,204,240,771,1036,1285,1546,1792,2128,2321,3140,3328,4256,4642,5256,5632,6192,6336,6912,7168]
def pairs8_7 : List (Nat × Nat) := [(6, 5),(6, 4),(6, 3),(6, 2),(6, 1),(6, 0),(4, 5),(4, 3),(4, 2),(4, 1),(4, 0),(3, 5),(3, 2),(3, 0),(0, 5),(0, 2),(0, 1)]
def plan8 : List SearchStep := [(1170,domain8_0,pairs8_0),(112,domain8_1,pairs8_1),(2053,domain8_2,pairs8_2),(289,domain8_3,pairs8_3),(896,domain8_4,pairs8_4),(3072,domain8_5,pairs8_5),(584,domain8_6,pairs8_6),(14,domain8_7,pairs8_7)]
def domain9_0 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_0 : List (Nat × Nat) := []
def domain9_1 : List Nat := [23,43,60,323,643,960,1093,1298,2185,2594,3084,3120,3264,3840]
def pairs9_1 : List (Nat × Nat) := []
def domain9_2 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_2 : List (Nat × Nat) := [(0, 1)]
def domain9_3 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_3 : List (Nat × Nat) := [(1, 2),(1, 0)]
def domain9_4 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_4 : List (Nat × Nat) := [(2, 3),(2, 1),(2, 0),(0, 3),(0, 1)]
def domain9_5 : List Nat := [3,5,9,12,18,20,34,40,48,65,129,192,258,320,514,640,768,1028,1040,1088,1280,2056,2080,2176,2560,3072]
def pairs9_5 : List (Nat × Nat) := [(3, 4),(3, 2),(3, 1),(3, 0),(0, 4),(0, 2),(0, 1)]
def domain9_6 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_6 : List (Nat × Nat) := [(5, 3),(5, 0),(4, 5),(4, 3),(4, 2),(4, 1),(4, 0),(3, 0),(2, 5),(2, 3),(1, 5),(1, 3),(1, 2),(1, 0)]
def domain9_7 : List Nat := [13,50,193,770,1044,1344,2088,2688]
def pairs9_7 : List (Nat × Nat) := [(6, 4),(6, 1),(5, 6),(5, 4),(5, 3),(5, 1),(4, 1),(3, 6),(3, 4),(3, 1),(2, 6),(2, 4),(2, 3),(2, 1),(2, 0),(0, 6),(0, 4),(0, 3)]
def plan9 : List SearchStep := [(112,domain9_0,pairs9_0),(1170,domain9_1,pairs9_1),(896,domain9_2,pairs9_2),(14,domain9_3,pairs9_3),(2053,domain9_4,pairs9_4),(3072,domain9_5,pairs9_5),(289,domain9_6,pairs9_6),(584,domain9_7,pairs9_7)]
def domain10_0 : List Nat := [27,45,86,120,387,645,1286,1920,2185,2596,4370,5188,6168,6240,6528,7680]
def pairs10_0 : List (Nat × Nat) := []
def domain10_1 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_1 : List (Nat × Nat) := []
def domain10_2 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_2 : List (Nat × Nat) := [(1, 0)]
def domain10_3 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_3 : List (Nat × Nat) := [(2, 1),(2, 0),(1, 0)]
def domain10_4 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_4 : List (Nat × Nat) := [(3, 2),(3, 1),(3, 0),(2, 0),(0, 1)]
def domain10_5 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_5 : List (Nat × Nat) := [(4, 3),(4, 2),(4, 1),(4, 0),(3, 2),(3, 1),(3, 0),(1, 2),(1, 0)]
def domain10_6 : List Nat := [3,5,6,7,9,18,24,36,40,68,80,96,100,129,258,384,516,640,1028,1280,1536,1540,2056,2080,2088,2176,2560,2688,4112,4160,4176,4352,5120,5376,6144]
def pairs10_6 : List (Nat × Nat) := [(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 3),(4, 2),(4, 1),(4, 0),(2, 3),(2, 1)]
def domain10_7 : List Nat := [7,27,45,86,100,120,387,645,1286,1540,1920,2088,2185,2596,2688,4176,4370,5188,5376,6168,6240,6528,7680]
def pairs10_7 : List (Nat × Nat) := [(6, 4),(6, 2),(6, 1),(6, 0),(5, 4),(5, 3),(5, 2),(5, 1),(5, 0),(4, 2),(4, 0),(3, 4),(3, 2),(3, 1),(2, 0),(1, 4),(1, 2),(1, 0)]
def plan10 : List SearchStep := [(1170,domain10_0,pairs10_0),(2053,domain10_1,pairs10_1),(112,domain10_2,pairs10_2),(289,domain10_3,pairs10_3),(896,domain10_4,pairs10_4),(14,domain10_5,pairs10_5),(3072,domain10_6,pairs10_6),(584,domain10_7,pairs10_7)]
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph

def location (p : Nat) (i : Fin 16) : Fin 16 := Fin.ofNat 16 (p >>> (4*i.val))
def reorder (p x : Nat) := packBits 16 (fun i => x.testBit (location p (Fin.ofNat 16 i)))
theorem reorderBit (p x : Nat) (i : Fin 16) :
    (reorder p x).testBit i.val = x.testBit (location p i) := by
  rw [reorder,packTest _ _ _ i.isLt]
  have eq : Fin.ofNat 16 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [eq]

def validOrder (opts anchors : List Nat) (full x p : Nat) : Prop :=
  reorder p x ∈ anchors ∧ (∀ b ∈ opts, reorder p b ∈ opts) ∧
  (∀ i : Fin 16, full.testBit i.val = true → ∃ j : Fin 16, full.testBit j.val = true ∧ location p j = i)

theorem normalize (opts anchors : List Nat) (full p : Nat) (v0 : V) (q : V → Nat)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (inRange : ∀ j, full.testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ opts) (T : V → V → V → Prop) (rows : Fin 12 → Finset V)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ rows j))
    (positive : ∀ v w u, T v w u → q v &&& q w &&& q u = 0)
    (correct : validOrder opts anchors full (q v0) p) :
    ∃ f : Fin 12 → Fin 16, Function.Injective f ∧ (∀ j, full.testBit (f j).val = true) ∧
    ∃ z : V → Nat, (∀ v, z v ∈ opts) ∧ (∀ j v, (z v).testBit (f j).val = decide (v ∈ rows j)) ∧
      (∀ v w u, T v w u → z v &&& z w &&& z u = 0) ∧ z v0 ∈ anchors := by
  obtain ⟨anchor,perm,cover⟩ := correct
  have images j := cover (e j) (inRange j)
  choose f good eq using images
  refine ⟨f,?_,good,fun v => reorder p (q v),fun v => perm _ (allowed v),?_,?_,anchor⟩
  · intro i j h
    exact inj ((eq i).symm.trans ((congrArg (location p) h).trans (eq j)))
  · intro j v
    rw [reorderBit,eq]
    exact negative j v
  · intro v w u h
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 16
    · let i : Fin 16 := ⟨n,hn⟩
      change ((reorder p (q v) &&& reorder p (q w) &&& reorder p (q u)).testBit i.val) = _
      simp only [Nat.testBit_and,reorderBit]
      have orig := congrArg (fun b : Nat => b.testBit (location p i).val) (positive v w u h)
      simpa only [Nat.testBit_and,Nat.zero_testBit] using orig
    · have lt : reorder p (q v) < 2^16 := packSmall 16 _
      have off := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hn)))
      simp only [Nat.testBit_and,off,Bool.false_and,Nat.zero_testBit]
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
def anchors0 : List Nat := [15,255]
def perm0 (x : Nat) : Nat := (if x < 13056 then (if x < 1285 then (if x < 204 then (if x < 85 then (if x < 51 then (if x = 15 then 18364758544493064720 else 0) else if x = 51 then 18355225778678027280 else 0) else if x = 85 then 18282904370552071200 else (if x = 170 then 17053158961729008945 else 0)) else if x = 204 then 15895734961031902770 else (if x < 255 then (if x = 240 then 13445776909200815700 else 0) else if x = 255 then 18364758544493064720 else (if x = 771 then 18336085189344794640 else 0))) else if x = 1285 then 18263763781218838560 else (if x < 3855 then (if x < 3084 then (if x = 2570 then 17034018372395776305 else 0) else if x = 3084 then 15876594371698670130 else (if x = 3840 then 8526720216205408920 else 0)) else if x = 3855 then 18364683486789906960 else (if x < 8738 then (if x = 4369 then 18119083436115347520 else 0) else if x = 8738 then 16889338027292285265 else (if x = 12336 then 13417066025200966740 else 0)))) else if x = 13056 then 8517149921538792600 else (if x < 43520 then (if x < 21760 then (if x < 17476 then (if x = 13107 then 18355113192123290640 else 0) else if x = 17476 then 15659573854043433570 else (if x = 20560 then 13344725852649221220 else 0)) else if x = 21760 then 8444809748987047080 else (if x < 34952 then (if x = 21845 then 18282773019571545120 else 0) else if x = 34952 then 14429790916368792435 else (if x = 41120 then 12114942914974580085 else 0))) else if x = 43520 then 7215026811312405945 else (if x < 52428 then (if x < 49344 then (if x = 43690 then 17052990081896903985 else 0) else if x = 49344 then 10957500149851684470 else (if x = 52224 then 6057584046189510330 else 0)) else if x = 52428 then 15895547316774008370 else (if x < 61680 then (if x = 61440 then 3607588465506844380 else 0) else if x = 61680 then 13445551736091342420 else (if x = 65280 then 8526495043095935640 else 0)))))
def shortPlan0 : List SearchStep := (1170,anchors0,pairs0_0) :: plan0.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm0 : ∀ x ∈ domain0_0, validOrder (permitted 0) anchors0 65535 x (perm0 x) := by unfold validOrder; decide +kernel
def anchors1 : List Nat := [7]
def perm1 (x : Nat) : Nat := (if x < 448 then (if x < 56 then (if x = 7 then 18364758544493064720 else 0) else if x = 56 then 18364702276978804035 else 0) else if x = 448 then 18364645995727358070 else (if x = 3584 then 18364589700738726825 else 0))
def shortPlan1 : List SearchStep := (14,anchors1,pairs1_0) :: plan1.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm1 : ∀ x ∈ domain1_0, validOrder (permitted 1) anchors1 4095 x (perm1 x) := by unfold validOrder; decide +kernel
def anchors2 : List Nat := [15,76,85,387,645,1548,8772]
def perm2 (x : Nat) : Nat := (if x < 2193 then (if x < 112 then (if x < 76 then (if x < 51 then (if x = 15 then 18364758544493064720 else 0) else if x = 51 then 18364162746627544080 else 0) else if x = 76 then 18364758544493064720 else (if x < 106 then (if x = 85 then 18364758544493064720 else 0) else if x = 106 then 18364493626882728705 else 0)) else if x = 112 then 18364162746627544080 else (if x < 1290 then (if x < 645 then (if x = 387 then 18364758544493064720 else 0) else if x = 645 then 18364758544493064720 else 0) else if x = 1290 then 18364493626882728705 else (if x < 1920 then (if x = 1548 then 18364758544493064720 else 0) else if x = 1920 then 18331131667525904775 else 0))) else if x = 2193 then 18364162746627544080 else (if x < 9728 then (if x < 6528 then (if x < 6192 then (if x = 4386 then 18363897829017208065 else 0) else if x = 6192 then 18364162746627544080 else 0) else if x = 6528 then 18330535869660384135 else (if x < 9288 then (if x = 8772 then 18364758544493064720 else 0) else if x = 9288 then 18364493626882728705 else 0)) else if x = 9728 then 18331131667525904775 else (if x < 12384 then (if x < 10880 then (if x = 10320 then 18364162746627544080 else 0) else if x = 10880 then 18331131667525904775 else 0) else if x = 12384 then 18363897829017208065 else (if x < 14336 then (if x = 13568 then 18330866749915568760 else 0) else if x = 14336 then 18330535869660384135 else 0))))
def shortPlan2 : List SearchStep := (896,anchors2,pairs2_0) :: plan2.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm2 : ∀ x ∈ domain2_0, validOrder (permitted 2) anchors2 16383 x (perm2 x) := by unfold validOrder; decide +kernel
def anchors3 : List Nat := [15,85,204,17476,19660]
def perm3 (x : Nat) : Nat := (if x < 8738 then (if x < 771 then (if x < 170 then (if x < 51 then (if x = 15 then 18364758544493064720 else 0) else if x = 51 then 18355225778678027280 else (if x = 85 then 18364758544493064720 else 0)) else if x = 170 then 18360519862490833665 else (if x < 240 then (if x = 204 then 18364758544493064720 else 0) else if x = 240 then 18355225778678027280 else 0)) else if x = 771 then 18336085189344794640 else (if x < 3084 then (if x < 2570 then (if x = 1285 then 18364683486789906960 else 0) else if x = 2570 then 18360444804787675905 else 0) else if x = 3084 then 18364683486789906960 else (if x < 4369 then (if x = 3840 then 18336085189344794640 else 0) else if x = 4369 then 18355113192123290640 else 0))) else if x = 8738 then 18350874510121059585 else (if x < 20560 then (if x < 17476 then (if x < 13056 then (if x = 12336 then 18355113192123290640 else 0) else if x = 13056 then 18336047660493215760 else 0) else if x = 17476 then 18364758544493064720 else (if x < 19660 then (if x = 18568 then 18360519862490833665 else 0) else if x = 19660 then 18364758544493064720 else 0)) else if x = 20560 then 18355225778678027280 else (if x < 27136 then (if x < 24736 then (if x = 21760 then 18336085189344794640 else 0) else if x = 24736 then 18350987096675796225 else 0) else if x = 27136 then 18331846507342563585 else (if x < 32512 then (if x = 28912 then 18355225778678027280 else 0) else if x = 32512 then 18336085189344794640 else 0))))
def shortPlan3 : List SearchStep := (1170,anchors3,pairs3_0) :: plan3.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm3 : ∀ x ∈ domain3_0, validOrder (permitted 3) anchors3 32767 x (perm3 x) := by unfold validOrder; decide +kernel
def anchors4 : List Nat := [15,51,240,4336,4369]
def perm4 (x : Nat) : Nat := (if x < 2570 then (if x < 204 then (if x < 85 then (if x < 51 then (if x = 15 then 18364758544493064720 else 0) else if x = 51 then 18364758544493064720 else 0) else if x = 85 then 18364757513685184800 else (if x = 170 then 18364738894717853745 else 0)) else if x = 204 then 18364721306558402610 else (if x < 771 then (if x = 240 then 18364758544493064720 else 0) else if x = 771 then 18364683486789906960 else (if x = 1285 then 18364682455982027040 else 0))) else if x = 2570 then 18364663837014695985 else (if x < 4642 then (if x < 4336 then (if x < 3840 then (if x = 3084 then 18364646248855244850 else 0) else if x = 3840 then 18364683486789906960 else 0) else if x = 4336 then 18364758544493064720 else (if x = 4369 then 18364758544493064720 else 0)) else if x = 4642 then 18364741987141493505 else (if x < 6280 then (if x = 5188 then 18364724398982042370 else 0) else if x = 6280 then 18364705780014711315 else (if x = 7936 then 18364683486789906960 else 0))))
def shortPlan4 : List SearchStep := (1170,anchors4,pairs4_0) :: plan4.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm4 : ∀ x ∈ domain4_0, validOrder (permitted 4) anchors4 8191 x (perm4 x) := by unfold validOrder; decide +kernel
def anchors5 : List Nat := [76,112,2096,2128,2432,2688,3584]
def perm5 (x : Nat) : Nat := (if x < 2144 then (if x < 2096 then (if x < 112 then (if x = 76 then 18364758544493064720 else 0) else if x = 112 then 18364758544493064720 else 0) else if x = 2096 then 18364758544493064720 else (if x = 2128 then 18364758544493064720 else 0)) else if x = 2144 then 18364757509673394945 else (if x < 3328 then (if x < 2688 then (if x = 2432 then 18364758544493064720 else 0) else if x = 2688 then 18364758544493064720 else 0) else if x = 3328 then 18364757509673394945 else (if x = 3584 then 18364758544493064720 else 0)))
def shortPlan5 : List SearchStep := (2053,anchors5,pairs5_0) :: plan5.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm5 : ∀ x ∈ domain5_0, validOrder (permitted 5) anchors5 4095 x (perm5 x) := by unfold validOrder; decide +kernel
def anchors6 : List Nat := [7,100,896,1064,1664,3584]
def perm6 (x : Nat) : Nat := (if x < 1664 then (if x < 896 then (if x < 100 then (if x = 7 then 18364758544493064720 else 0) else if x = 100 then 18364758544493064720 else 0) else if x = 896 then 18364758544493064720 else (if x = 1064 then 18364758544493064720 else 0)) else if x = 1664 then 18364758544493064720 else (if x < 2816 then (if x = 2128 then 18364742047776326145 else 0) else if x = 2816 then 18364742047776326145 else (if x = 3584 then 18364758544493064720 else 0)))
def shortPlan6 : List SearchStep := (112,anchors6,pairs6_0) :: plan6.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm6 : ∀ x ∈ domain6_0, validOrder (permitted 6) anchors6 4095 x (perm6 x) := by unfold validOrder; decide +kernel
def anchors7 : List Nat := [259,1792]
def perm7 (x : Nat) : Nat := (if x < 2208 then (if x < 1104 then (if x < 524 then (if x = 259 then 18364758544493064720 else 0) else if x = 524 then 18364758479500349490 else 0) else if x = 1104 then 18364721305965589860 else (if x = 1792 then 18364758544493064720 else 0)) else if x = 2208 then 18364721241256977525 else (if x < 3328 then (if x = 2816 then 18364742051566002945 else 0) else if x = 3328 then 18364721305965589860 else (if x = 3584 then 18364704812785882950 else 0)))
def shortPlan7 : List SearchStep := (2053,anchors7,pairs7_0) :: plan7.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm7 : ∀ x ∈ domain7_0, validOrder (permitted 7) anchors7 4095 x (perm7 x) := by unfold validOrder; decide +kernel
def anchors8 : List Nat := [15,51,85,204,240,771,1285,2321,3140,6192,6336,6912,7936]
def perm8 (x : Nat) : Nat := (if x < 1546 then (if x < 204 then (if x < 85 then (if x < 51 then (if x = 15 then 18364758544493064720 else 0) else if x = 51 then 18364758544493064720 else 0) else if x = 85 then 18364758544493064720 else (if x = 170 then 18364494597025243905 else 0)) else if x = 204 then 18364758544493064720 else (if x < 771 then (if x = 240 then 18364758544493064720 else 0) else if x = 771 then 18364758544493064720 else (if x = 1285 then 18364758544493064720 else 0))) else if x = 1546 then 18364494597025243905 else (if x < 6192 then (if x < 4642 then (if x < 3140 then (if x = 2321 then 18364758544493064720 else 0) else if x = 3140 then 18364758544493064720 else 0) else if x = 4642 then 18364494597025243905 else (if x = 5256 then 18364494597025243905 else 0)) else if x = 6192 then 18364758544493064720 else (if x < 6912 then (if x = 6336 then 18364758544493064720 else 0) else if x = 6912 then 18364758544493064720 else (if x = 7936 then 18364758544493064720 else 0))))
def shortPlan8 : List SearchStep := (1170,anchors8,pairs8_0) :: plan8.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm8 : ∀ x ∈ domain8_0, validOrder (permitted 8) anchors8 8191 x (perm8 x) := by unfold validOrder; decide +kernel
def anchors9 : List Nat := [13]
def perm9 (x : Nat) : Nat := (if x < 1044 then (if x < 193 then (if x < 50 then (if x = 13 then 18364758544493064720 else 0) else if x = 50 then 18364758399032382465 else 0) else if x = 193 then 18364758251298911760 else (if x = 770 then 18364758105838229505 else 0)) else if x = 1044 then 18364571623489749690 else (if x < 2088 then (if x = 1344 then 18364571330295596730 else 0) else if x = 2088 then 18364571550759408555 else (if x = 2688 then 18364571257565255595 else 0)))
def shortPlan9 : List SearchStep := (112,anchors9,pairs9_0) :: plan9.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm9 : ∀ x ∈ domain9_0, validOrder (permitted 9) anchors9 4095 x (perm9 x) := by unfold validOrder; decide +kernel
def anchors10 : List Nat := [27,45,120,2185,2596,6168,6240]
def perm10 (x : Nat) : Nat := (if x < 2185 then (if x < 387 then (if x < 86 then (if x < 45 then (if x = 27 then 18364758544493064720 else 0) else if x = 45 then 18364758544493064720 else 0) else if x = 86 then 18364493626867925505 else (if x = 120 then 18364758544493064720 else 0)) else if x = 387 then 18364753853386617360 else (if x < 1286 then (if x = 645 then 18364753853386617360 else 0) else if x = 1286 then 18364488935761478145 else (if x = 1920 then 18364753853386617360 else 0))) else if x = 2185 then 18364758544493064720 else (if x < 6168 then (if x < 4370 then (if x = 2596 then 18364758544493064720 else 0) else if x = 4370 then 18364493626867925505 else (if x = 5188 then 18364493626867925505 else 0)) else if x = 6168 then 18364758544493064720 else (if x < 6528 then (if x = 6240 then 18364758544493064720 else 0) else if x = 6528 then 18364753853386617360 else (if x = 7680 then 18364753853386617360 else 0))))
def shortPlan10 : List SearchStep := (1170,anchors10,pairs10_0) :: plan10.tail
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem validPerm10 : ∀ x ∈ domain10_0, validOrder (permitted 10) anchors10 8191 x (perm10 x) := by unfold validOrder; decide +kernel
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
def nextTry0 (q x : Nat) := positiveGuard x [q] pairs0_1 && (let next := splitCells 2053 x (splitCells 1170 q [(4095,65535)]); feasibleCells next && walk plan0.tail.tail next [x,q])
def try0 (q : Nat) := positiveGuard q [] pairs0_0 && (let next := splitCells 1170 q [(4095,65535)]; feasibleCells next && walk plan0.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block0 : ([15,51,85,170,204,240,771] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block1 : ([1285,2570,3084,3840,4369,8738,12336] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block2 : ([13056,17476,20560] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block3 : ([21760,34952,41120] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block4 : ([43520,49344] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0block5 : ([52224,61440] : List Nat).any (nextTry0 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_0 : try0 15 = false := by
  change (_ && (_ && domain0_1.any (nextTry0 15))) = false
  have h : domain0_1 = [15,51,85,170,204,240,771] ++ [1285,2570,3084,3840,4369,8738,12336] ++ [13056,17476,20560] ++ [21760,34952,41120] ++ [43520,49344] ++ [52224,61440] := rfl
  rw [h]
  simp only [List.any_append,refused0_0block0, refused0_0block1, refused0_0block2, refused0_0block3, refused0_0block4, refused0_0block5,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused0_1 : try0 255 = false := by decide +kernel
theorem failed0 : walk shortPlan0 [(4095,65535)] [] = false := by
  change anchors0.any try0 = false
  simp only [anchors0,List.any_cons,List.any_nil,Bool.false_or,refused0_0, refused0_1]
def try1 (q : Nat) := positiveGuard q [] pairs1_0 && (let next := splitCells 14 q [(4095,4095)]; feasibleCells next && walk plan1.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused1_0 : try1 7 = false := by decide +kernel
theorem failed1 : walk shortPlan1 [(4095,4095)] [] = false := by
  change anchors1.any try1 = false
  simp only [anchors1,List.any_cons,List.any_nil,Bool.false_or,refused1_0]
def nextTry2 (q x : Nat) := positiveGuard x [q] pairs2_1 && (let next := splitCells 1170 x (splitCells 896 q [(4095,16383)]); feasibleCells next && walk plan2.tail.tail next [x,q])
def try2 (q : Nat) := positiveGuard q [] pairs2_0 && (let next := splitCells 896 q [(4095,16383)]; feasibleCells next && walk plan2.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_0block0 : ([15,51,85,106,387,645,1290] : List Nat).any (nextTry2 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_0block1 : ([1548,1920,2193] : List Nat).any (nextTry2 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_0block2 : ([4386,6192,6528,8772] : List Nat).any (nextTry2 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_0block3 : ([9288,9804,10320,10880,12384,13568,14448] : List Nat).any (nextTry2 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_0 : try2 15 = false := by
  change (_ && (_ && domain2_1.any (nextTry2 15))) = false
  have h : domain2_1 = [15,51,85,106,387,645,1290] ++ [1548,1920,2193] ++ [4386,6192,6528,8772] ++ [9288,9804,10320,10880,12384,13568,14448] := rfl
  rw [h]
  simp only [List.any_append,refused2_0block0, refused2_0block1, refused2_0block2, refused2_0block3,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_1block0 : ([15,51,85,106,387,645] : List Nat).any (nextTry2 76) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_1block1 : ([1290,1548,1920,2193,4386,6192,6528] : List Nat).any (nextTry2 76) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_1block2 : ([8772,9288,9804,10320,10880,12384,13568] : List Nat).any (nextTry2 76) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_1block3 : ([14448] : List Nat).any (nextTry2 76) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_1 : try2 76 = false := by
  change (_ && (_ && domain2_1.any (nextTry2 76))) = false
  have h : domain2_1 = [15,51,85,106,387,645] ++ [1290,1548,1920,2193,4386,6192,6528] ++ [8772,9288,9804,10320,10880,12384,13568] ++ [14448] := rfl
  rw [h]
  simp only [List.any_append,refused2_1block0, refused2_1block1, refused2_1block2, refused2_1block3,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_2block0 : ([15,51,85,106,387,645,1290] : List Nat).any (nextTry2 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_2block1 : ([1548,1920,2193,4386,6192,6528,8772] : List Nat).any (nextTry2 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_2block2 : ([9288,9804,10320,10880,12384,13568,14448] : List Nat).any (nextTry2 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_2 : try2 85 = false := by
  change (_ && (_ && domain2_1.any (nextTry2 85))) = false
  have h : domain2_1 = [15,51,85,106,387,645,1290] ++ [1548,1920,2193,4386,6192,6528,8772] ++ [9288,9804,10320,10880,12384,13568,14448] := rfl
  rw [h]
  simp only [List.any_append,refused2_2block0, refused2_2block1, refused2_2block2,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_3 : try2 387 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_4 : try2 645 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_5 : try2 1548 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused2_6 : try2 8772 = false := by decide +kernel
theorem failed2 : walk shortPlan2 [(4095,16383)] [] = false := by
  change anchors2.any try2 = false
  simp only [anchors2,List.any_cons,List.any_nil,Bool.false_or,refused2_0, refused2_1, refused2_2, refused2_3, refused2_4, refused2_5, refused2_6]
def nextTry3 (q x : Nat) := positiveGuard x [q] pairs3_1 && (let next := splitCells 2053 x (splitCells 1170 q [(4095,32767)]); feasibleCells next && walk plan3.tail.tail next [x,q])
def try3 (q : Nat) := positiveGuard q [] pairs3_0 && (let next := splitCells 1170 q [(4095,32767)]; feasibleCells next && walk plan3.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_0block0 : ([15,51,85,170,204,240,771] : List Nat).any (nextTry3 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_0block1 : ([1285,2570,3084,3840,4369,8738,12336] : List Nat).any (nextTry3 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_0block2 : ([13056,16576,17476,18568,19456] : List Nat).any (nextTry3 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_0block3 : ([20560,21760,24736,27136,28672] : List Nat).any (nextTry3 15) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_0 : try3 15 = false := by
  change (_ && (_ && domain3_1.any (nextTry3 15))) = false
  have h : domain3_1 = [15,51,85,170,204,240,771] ++ [1285,2570,3084,3840,4369,8738,12336] ++ [13056,16576,17476,18568,19456] ++ [20560,21760,24736,27136,28672] := rfl
  rw [h]
  simp only [List.any_append,refused3_0block0, refused3_0block1, refused3_0block2, refused3_0block3,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1block0 : ([15,51,85,170,204,240,771] : List Nat).any (nextTry3 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1block1 : ([1285,2570,3084,3840,4369] : List Nat).any (nextTry3 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1block2 : ([8738,12336,13056,16576,17476] : List Nat).any (nextTry3 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1block3 : ([18568,19456,20560,21760] : List Nat).any (nextTry3 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1block4 : ([24736,27136,28672] : List Nat).any (nextTry3 85) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_1 : try3 85 = false := by
  change (_ && (_ && domain3_1.any (nextTry3 85))) = false
  have h : domain3_1 = [15,51,85,170,204,240,771] ++ [1285,2570,3084,3840,4369] ++ [8738,12336,13056,16576,17476] ++ [18568,19456,20560,21760] ++ [24736,27136,28672] := rfl
  rw [h]
  simp only [List.any_append,refused3_1block0, refused3_1block1, refused3_1block2, refused3_1block3, refused3_1block4,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_2block0 : ([15,51,85,170,204,240,771] : List Nat).any (nextTry3 204) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_2block1 : ([1285,2570,3084,3840,4369] : List Nat).any (nextTry3 204) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_2block2 : ([8738,12336,13056,16576,17476,18568,19456] : List Nat).any (nextTry3 204) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_2block3 : ([20560,21760,24736,27136,28672] : List Nat).any (nextTry3 204) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_2 : try3 204 = false := by
  change (_ && (_ && domain3_1.any (nextTry3 204))) = false
  have h : domain3_1 = [15,51,85,170,204,240,771] ++ [1285,2570,3084,3840,4369] ++ [8738,12336,13056,16576,17476,18568,19456] ++ [20560,21760,24736,27136,28672] := rfl
  rw [h]
  simp only [List.any_append,refused3_2block0, refused3_2block1, refused3_2block2, refused3_2block3,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3block0 : ([15,51,85,170,204,240] : List Nat).any (nextTry3 17476) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3block1 : ([771,1285,2570,3084,3840] : List Nat).any (nextTry3 17476) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3block2 : ([4369,8738,12336] : List Nat).any (nextTry3 17476) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3block3 : ([13056,16576,17476,18568,19456,20560,21760] : List Nat).any (nextTry3 17476) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3block4 : ([24736,27136,28672] : List Nat).any (nextTry3 17476) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_3 : try3 17476 = false := by
  change (_ && (_ && domain3_1.any (nextTry3 17476))) = false
  have h : domain3_1 = [15,51,85,170,204,240] ++ [771,1285,2570,3084,3840] ++ [4369,8738,12336] ++ [13056,16576,17476,18568,19456,20560,21760] ++ [24736,27136,28672] := rfl
  rw [h]
  simp only [List.any_append,refused3_3block0, refused3_3block1, refused3_3block2, refused3_3block3, refused3_3block4,Bool.false_or,Bool.and_false]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused3_4 : try3 19660 = false := by decide +kernel
theorem failed3 : walk shortPlan3 [(4095,32767)] [] = false := by
  change anchors3.any try3 = false
  simp only [anchors3,List.any_cons,List.any_nil,Bool.false_or,refused3_0, refused3_1, refused3_2, refused3_3, refused3_4]
def try4 (q : Nat) := positiveGuard q [] pairs4_0 && (let next := splitCells 1170 q [(4095,8191)]; feasibleCells next && walk plan4.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused4_0 : try4 15 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused4_1 : try4 51 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused4_2 : try4 240 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused4_3 : try4 4336 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused4_4 : try4 4369 = false := by decide +kernel
theorem failed4 : walk shortPlan4 [(4095,8191)] [] = false := by
  change anchors4.any try4 = false
  simp only [anchors4,List.any_cons,List.any_nil,Bool.false_or,refused4_0, refused4_1, refused4_2, refused4_3, refused4_4]
def try5 (q : Nat) := positiveGuard q [] pairs5_0 && (let next := splitCells 2053 q [(4095,4095)]; feasibleCells next && walk plan5.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_0 : try5 76 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_1 : try5 112 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_2 : try5 2096 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_3 : try5 2128 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_4 : try5 2432 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_5 : try5 2688 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused5_6 : try5 3584 = false := by decide +kernel
theorem failed5 : walk shortPlan5 [(4095,4095)] [] = false := by
  change anchors5.any try5 = false
  simp only [anchors5,List.any_cons,List.any_nil,Bool.false_or,refused5_0, refused5_1, refused5_2, refused5_3, refused5_4, refused5_5, refused5_6]
def try6 (q : Nat) := positiveGuard q [] pairs6_0 && (let next := splitCells 112 q [(4095,4095)]; feasibleCells next && walk plan6.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_0 : try6 7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_1 : try6 100 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_2 : try6 896 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_3 : try6 1064 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_4 : try6 1664 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused6_5 : try6 3584 = false := by decide +kernel
theorem failed6 : walk shortPlan6 [(4095,4095)] [] = false := by
  change anchors6.any try6 = false
  simp only [anchors6,List.any_cons,List.any_nil,Bool.false_or,refused6_0, refused6_1, refused6_2, refused6_3, refused6_4, refused6_5]
def try7 (q : Nat) := positiveGuard q [] pairs7_0 && (let next := splitCells 2053 q [(4095,4095)]; feasibleCells next && walk plan7.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused7_0 : try7 259 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused7_1 : try7 1792 = false := by decide +kernel
theorem failed7 : walk shortPlan7 [(4095,4095)] [] = false := by
  change anchors7.any try7 = false
  simp only [anchors7,List.any_cons,List.any_nil,Bool.false_or,refused7_0, refused7_1]
def try8 (q : Nat) := positiveGuard q [] pairs8_0 && (let next := splitCells 1170 q [(4095,8191)]; feasibleCells next && walk plan8.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_0 : try8 15 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_1 : try8 51 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_2 : try8 85 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_3 : try8 204 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_4 : try8 240 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_5 : try8 771 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_6 : try8 1285 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_7 : try8 2321 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_8 : try8 3140 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_9 : try8 6192 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_10 : try8 6336 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_11 : try8 6912 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused8_12 : try8 7936 = false := by decide +kernel
theorem failed8 : walk shortPlan8 [(4095,8191)] [] = false := by
  change anchors8.any try8 = false
  simp only [anchors8,List.any_cons,List.any_nil,Bool.false_or,refused8_0, refused8_1, refused8_2, refused8_3, refused8_4, refused8_5, refused8_6, refused8_7, refused8_8, refused8_9, refused8_10, refused8_11, refused8_12]
def try9 (q : Nat) := positiveGuard q [] pairs9_0 && (let next := splitCells 112 q [(4095,4095)]; feasibleCells next && walk plan9.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused9_0 : try9 13 = false := by decide +kernel
theorem failed9 : walk shortPlan9 [(4095,4095)] [] = false := by
  change anchors9.any try9 = false
  simp only [anchors9,List.any_cons,List.any_nil,Bool.false_or,refused9_0]
def try10 (q : Nat) := positiveGuard q [] pairs10_0 && (let next := splitCells 1170 q [(4095,8191)]; feasibleCells next && walk plan10.tail next [q])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_0 : try10 27 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_1 : try10 45 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_2 : try10 120 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_3 : try10 2185 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_4 : try10 2596 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_5 : try10 6168 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem refused10_6 : try10 6240 = false := by decide +kernel
theorem failed10 : walk shortPlan10 [(4095,8191)] [] = false := by
  change anchors10.any try10 = false
  simp only [anchors10,List.any_cons,List.any_nil,Bool.false_or,refused10_0, refused10_1, refused10_2, refused10_3, refused10_4, refused10_5, refused10_6]
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount
def row (j : Fin 12) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[6,17,18,24,33,36,40,65,68,72,129,130] : Array Nat).getD j.val 0).testBit v.val)
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
theorem rowGood : ∀ j, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide
theorem covers : ∀ v : V, ∃ j, v ∈ row j := by decide
theorem separatesRows : ∀ i j, i ≠ j → ∃ v ∈ row i, v ∉ row j := by decide
def triple (v w u : V) : Prop := ∃ (i : Fin 12) (x : V), x ∉ row i ∧ insert x (row i) = {v,w,u}
def tripleDec (v w u : V) : Decidable (triple v w u) := by unfold triple; infer_instance
theorem countsFit (e : Fin 12 → Fin 16) (inj : Function.Injective e) (r q full : Nat)
    (inRange : ∀ i, full.testBit (e i).val = true)
    (agree : ∀ i : Fin 12, r.testBit i.val = q.testBit (e i).val) :
    count12 r ≤ count16 q ∧ count12 (4095 ^^^ r) ≤ count16 (full ^^^ q) := by
  constructor
  · exact capacity e inj r q (fun i yes => (agree i).symm.trans yes)
  · apply capacity e inj
    intro i hi
    have one : (4095 : Nat).testBit i.val = true := (by decide : ∀ j : Fin 12, (4095 : Nat).testBit j.val = true) i
    simpa only [Nat.testBit_xor,one,inRange,agree] using hi
theorem filter0_4 : ∀ x ∈ permitted 0, 4 ≤ count16 x → 8 ≤ count16 (65535 ^^^ x) → x ∈ domain0_0 := by decide +kernel
theorem filter0_3 : ∀ x ∈ permitted 0, 3 ≤ count16 x → 9 ≤ count16 (65535 ^^^ x) → x ∈ domain0_1 := by decide +kernel
theorem triple501 : triple 5 0 1 := ⟨4,1,by decide,by decide⟩
theorem triple201 : triple 2 0 1 := ⟨0,0,by decide,by decide⟩
theorem triple205 : triple 2 0 5 := ⟨4,2,by decide,by decide⟩
theorem triple215 : triple 2 1 5 := ⟨0,5,by decide,by decide⟩
theorem triple601 : triple 6 0 1 := ⟨7,1,by decide,by decide⟩
theorem triple605 : triple 6 0 5 := ⟨4,6,by decide,by decide⟩
theorem triple602 : triple 6 0 2 := ⟨7,2,by decide,by decide⟩
theorem triple612 : triple 6 1 2 := ⟨0,6,by decide,by decide⟩
theorem triple625 : triple 6 2 5 := ⟨5,6,by decide,by decide⟩
theorem triple401 : triple 4 0 1 := ⟨1,1,by decide,by decide⟩
theorem triple405 : triple 4 0 5 := ⟨1,5,by decide,by decide⟩
theorem triple402 : triple 4 0 2 := ⟨1,2,by decide,by decide⟩
theorem triple406 : triple 4 0 6 := ⟨1,6,by decide,by decide⟩
theorem triple415 : triple 4 1 5 := ⟨2,5,by decide,by decide⟩
theorem triple412 : triple 4 1 2 := ⟨0,4,by decide,by decide⟩
theorem triple416 : triple 4 1 6 := ⟨2,6,by decide,by decide⟩
theorem triple425 : triple 4 2 5 := ⟨5,4,by decide,by decide⟩
theorem triple426 : triple 4 2 6 := ⟨8,4,by decide,by decide⟩
theorem filter0_2 : ∀ x ∈ permitted 0, 2 ≤ count16 x → 10 ≤ count16 (65535 ^^^ x) → x ∈ domain0_6 := by decide +kernel
theorem triple701 : triple 7 0 1 := ⟨10,1,by decide,by decide⟩
theorem triple705 : triple 7 0 5 := ⟨4,7,by decide,by decide⟩
theorem triple702 : triple 7 0 2 := ⟨10,2,by decide,by decide⟩
theorem triple706 : triple 7 0 6 := ⟨7,7,by decide,by decide⟩
theorem triple704 : triple 7 0 4 := ⟨1,7,by decide,by decide⟩
theorem triple715 : triple 7 1 5 := ⟨11,5,by decide,by decide⟩
theorem triple712 : triple 7 1 2 := ⟨0,7,by decide,by decide⟩
theorem triple716 : triple 7 1 6 := ⟨11,6,by decide,by decide⟩
theorem triple714 : triple 7 1 4 := ⟨2,7,by decide,by decide⟩
theorem triple725 : triple 7 2 5 := ⟨5,7,by decide,by decide⟩
theorem triple726 : triple 7 2 6 := ⟨8,7,by decide,by decide⟩
theorem triple305 : triple 3 0 5 := ⟨4,3,by decide,by decide⟩
theorem triple306 : triple 3 0 6 := ⟨7,3,by decide,by decide⟩
theorem triple304 : triple 3 0 4 := ⟨1,3,by decide,by decide⟩
theorem triple307 : triple 3 0 7 := ⟨10,3,by decide,by decide⟩
theorem triple315 : triple 3 1 5 := ⟨6,1,by decide,by decide⟩
theorem triple312 : triple 3 1 2 := ⟨0,3,by decide,by decide⟩
theorem triple316 : triple 3 1 6 := ⟨9,1,by decide,by decide⟩
theorem triple314 : triple 3 1 4 := ⟨2,3,by decide,by decide⟩
theorem triple317 : triple 3 1 7 := ⟨11,3,by decide,by decide⟩
theorem triple356 : triple 3 5 6 := ⟨6,6,by decide,by decide⟩
theorem triple357 : triple 3 5 7 := ⟨6,7,by decide,by decide⟩
theorem triple325 : triple 3 2 5 := ⟨5,3,by decide,by decide⟩
theorem triple326 : triple 3 2 6 := ⟨8,3,by decide,by decide⟩
theorem triple324 : triple 3 2 4 := ⟨3,2,by decide,by decide⟩
theorem triple367 : triple 3 6 7 := ⟨9,7,by decide,by decide⟩
theorem triple345 : triple 3 4 5 := ⟨3,5,by decide,by decide⟩
theorem triple346 : triple 3 4 6 := ⟨3,6,by decide,by decide⟩
theorem triple347 : triple 3 4 7 := ⟨3,7,by decide,by decide⟩
theorem filter1_3 : ∀ x ∈ permitted 1, 3 ≤ count16 x → 9 ≤ count16 (4095 ^^^ x) → x ∈ domain1_0 := by decide +kernel
theorem triple514 : triple 5 1 4 := ⟨2,5,by decide,by decide⟩
theorem triple245 : triple 2 4 5 := ⟨5,4,by decide,by decide⟩
theorem triple214 : triple 2 1 4 := ⟨0,4,by decide,by decide⟩
theorem filter1_4 : ∀ x ∈ permitted 1, 4 ≤ count16 x → 8 ≤ count16 (4095 ^^^ x) → x ∈ domain1_4 := by decide +kernel
theorem triple045 : triple 0 4 5 := ⟨1,5,by decide,by decide⟩
theorem triple014 : triple 0 1 4 := ⟨1,1,by decide,by decide⟩
theorem triple015 : triple 0 1 5 := ⟨4,1,by decide,by decide⟩
theorem triple012 : triple 0 1 2 := ⟨0,0,by decide,by decide⟩
theorem triple024 : triple 0 2 4 := ⟨1,2,by decide,by decide⟩
theorem triple025 : triple 0 2 5 := ⟨4,2,by decide,by decide⟩
theorem filter1_2 : ∀ x ∈ permitted 1, 2 ≤ count16 x → 10 ≤ count16 (4095 ^^^ x) → x ∈ domain1_6 := by decide +kernel
theorem triple713 : triple 7 1 3 := ⟨11,3,by decide,by decide⟩
theorem triple703 : triple 7 0 3 := ⟨10,3,by decide,by decide⟩
theorem triple734 : triple 7 3 4 := ⟨3,7,by decide,by decide⟩
theorem triple735 : triple 7 3 5 := ⟨6,7,by decide,by decide⟩
theorem triple614 : triple 6 1 4 := ⟨2,6,by decide,by decide⟩
theorem triple613 : triple 6 1 3 := ⟨9,1,by decide,by decide⟩
theorem triple617 : triple 6 1 7 := ⟨11,6,by decide,by decide⟩
theorem triple624 : triple 6 2 4 := ⟨8,4,by decide,by decide⟩
theorem triple623 : triple 6 2 3 := ⟨8,3,by decide,by decide⟩
theorem triple627 : triple 6 2 7 := ⟨8,7,by decide,by decide⟩
theorem triple604 : triple 6 0 4 := ⟨1,6,by decide,by decide⟩
theorem triple603 : triple 6 0 3 := ⟨7,3,by decide,by decide⟩
theorem triple607 : triple 6 0 7 := ⟨7,7,by decide,by decide⟩
theorem triple634 : triple 6 3 4 := ⟨3,6,by decide,by decide⟩
theorem triple635 : triple 6 3 5 := ⟨6,6,by decide,by decide⟩
theorem triple637 : triple 6 3 7 := ⟨9,7,by decide,by decide⟩
theorem filter2_3 : ∀ x ∈ permitted 2, 3 ≤ count16 x → 9 ≤ count16 (16383 ^^^ x) → x ∈ domain2_0 := by decide +kernel
theorem filter2_4 : ∀ x ∈ permitted 2, 4 ≤ count16 x → 8 ≤ count16 (16383 ^^^ x) → x ∈ domain2_1 := by decide +kernel
theorem triple106 : triple 1 0 6 := ⟨7,1,by decide,by decide⟩
theorem triple506 : triple 5 0 6 := ⟨4,6,by decide,by decide⟩
theorem triple503 : triple 5 0 3 := ⟨4,3,by decide,by decide⟩
theorem triple513 : triple 5 1 3 := ⟨6,1,by decide,by decide⟩
theorem triple536 : triple 5 3 6 := ⟨6,6,by decide,by decide⟩
theorem triple403 : triple 4 0 3 := ⟨1,3,by decide,by decide⟩
theorem triple413 : triple 4 1 3 := ⟨2,3,by decide,by decide⟩
theorem triple436 : triple 4 3 6 := ⟨3,6,by decide,by decide⟩
theorem triple435 : triple 4 3 5 := ⟨3,5,by decide,by decide⟩
theorem triple206 : triple 2 0 6 := ⟨7,2,by decide,by decide⟩
theorem triple204 : triple 2 0 4 := ⟨1,2,by decide,by decide⟩
theorem triple216 : triple 2 1 6 := ⟨0,6,by decide,by decide⟩
theorem triple213 : triple 2 1 3 := ⟨0,3,by decide,by decide⟩
theorem triple236 : triple 2 3 6 := ⟨8,3,by decide,by decide⟩
theorem triple235 : triple 2 3 5 := ⟨5,3,by decide,by decide⟩
theorem triple234 : triple 2 3 4 := ⟨3,2,by decide,by decide⟩
theorem triple256 : triple 2 5 6 := ⟨5,6,by decide,by decide⟩
theorem triple246 : triple 2 4 6 := ⟨8,4,by decide,by decide⟩
theorem filter2_2 : ∀ x ∈ permitted 2, 2 ≤ count16 x → 10 ≤ count16 (16383 ^^^ x) → x ∈ domain2_7 := by decide +kernel
theorem triple736 : triple 7 3 6 := ⟨9,7,by decide,by decide⟩
theorem filter3_4 : ∀ x ∈ permitted 3, 4 ≤ count16 x → 8 ≤ count16 (32767 ^^^ x) → x ∈ domain3_0 := by decide +kernel
theorem filter3_3 : ∀ x ∈ permitted 3, 3 ≤ count16 x → 9 ≤ count16 (32767 ^^^ x) → x ∈ domain3_1 := by decide +kernel
theorem filter3_2 : ∀ x ∈ permitted 3, 2 ≤ count16 x → 10 ≤ count16 (32767 ^^^ x) → x ∈ domain3_6 := by decide +kernel
theorem filter4_4 : ∀ x ∈ permitted 4, 4 ≤ count16 x → 8 ≤ count16 (8191 ^^^ x) → x ∈ domain4_0 := by decide +kernel
theorem filter4_3 : ∀ x ∈ permitted 4, 3 ≤ count16 x → 9 ≤ count16 (8191 ^^^ x) → x ∈ domain4_1 := by decide +kernel
theorem triple105 : triple 1 0 5 := ⟨4,1,by decide,by decide⟩
theorem filter4_2 : ∀ x ∈ permitted 4, 2 ≤ count16 x → 10 ≤ count16 (8191 ^^^ x) → x ∈ domain4_4 := by decide +kernel
theorem triple407 : triple 4 0 7 := ⟨1,7,by decide,by decide⟩
theorem triple417 : triple 4 1 7 := ⟨2,7,by decide,by decide⟩
theorem triple207 : triple 2 0 7 := ⟨10,2,by decide,by decide⟩
theorem triple257 : triple 2 5 7 := ⟨5,7,by decide,by decide⟩
theorem triple217 : triple 2 1 7 := ⟨0,7,by decide,by decide⟩
theorem triple267 : triple 2 6 7 := ⟨8,7,by decide,by decide⟩
theorem filter5_3 : ∀ x ∈ permitted 5, 3 ≤ count16 x → 9 ≤ count16 (4095 ^^^ x) → x ∈ domain5_0 := by decide +kernel
theorem filter5_2 : ∀ x ∈ permitted 5, 2 ≤ count16 x → 10 ≤ count16 (4095 ^^^ x) → x ∈ domain5_4 := by decide +kernel
theorem filter5_4 : ∀ x ∈ permitted 5, 4 ≤ count16 x → 8 ≤ count16 (4095 ^^^ x) → x ∈ domain5_5 := by decide +kernel
theorem triple016 : triple 0 1 6 := ⟨7,1,by decide,by decide⟩
theorem triple017 : triple 0 1 7 := ⟨10,1,by decide,by decide⟩
theorem triple067 : triple 0 6 7 := ⟨7,7,by decide,by decide⟩
theorem triple056 : triple 0 5 6 := ⟨4,6,by decide,by decide⟩
theorem triple057 : triple 0 5 7 := ⟨4,7,by decide,by decide⟩
theorem triple046 : triple 0 4 6 := ⟨1,6,by decide,by decide⟩
theorem triple047 : triple 0 4 7 := ⟨1,7,by decide,by decide⟩
theorem filter6_3 : ∀ x ∈ permitted 6, 3 ≤ count16 x → 9 ≤ count16 (4095 ^^^ x) → x ∈ domain6_0 := by decide +kernel
theorem filter6_4 : ∀ x ∈ permitted 6, 4 ≤ count16 x → 8 ≤ count16 (4095 ^^^ x) → x ∈ domain6_1 := by decide +kernel
theorem triple104 : triple 1 0 4 := ⟨1,1,by decide,by decide⟩
theorem triple145 : triple 1 4 5 := ⟨2,5,by decide,by decide⟩
theorem triple146 : triple 1 4 6 := ⟨2,6,by decide,by decide⟩
theorem filter6_2 : ∀ x ∈ permitted 6, 2 ≤ count16 x → 10 ≤ count16 (4095 ^^^ x) → x ∈ domain6_5 := by decide +kernel
theorem filter7_3 : ∀ x ∈ permitted 7, 3 ≤ count16 x → 9 ≤ count16 (4095 ^^^ x) → x ∈ domain7_0 := by decide +kernel
theorem filter7_2 : ∀ x ∈ permitted 7, 2 ≤ count16 x → 10 ≤ count16 (4095 ^^^ x) → x ∈ domain7_4 := by decide +kernel
theorem filter7_4 : ∀ x ∈ permitted 7, 4 ≤ count16 x → 8 ≤ count16 (4095 ^^^ x) → x ∈ domain7_5 := by decide +kernel
theorem filter8_4 : ∀ x ∈ permitted 8, 4 ≤ count16 x → 8 ≤ count16 (8191 ^^^ x) → x ∈ domain8_0 := by decide +kernel
theorem filter8_3 : ∀ x ∈ permitted 8, 3 ≤ count16 x → 9 ≤ count16 (8191 ^^^ x) → x ∈ domain8_1 := by decide +kernel
theorem filter8_2 : ∀ x ∈ permitted 8, 2 ≤ count16 x → 10 ≤ count16 (8191 ^^^ x) → x ∈ domain8_5 := by decide +kernel
theorem triple423 : triple 4 2 3 := ⟨3,2,by decide,by decide⟩
theorem triple437 : triple 4 3 7 := ⟨3,7,by decide,by decide⟩
theorem filter9_3 : ∀ x ∈ permitted 9, 3 ≤ count16 x → 9 ≤ count16 (4095 ^^^ x) → x ∈ domain9_0 := by decide +kernel
theorem filter9_4 : ∀ x ∈ permitted 9, 4 ≤ count16 x → 8 ≤ count16 (4095 ^^^ x) → x ∈ domain9_1 := by decide +kernel
theorem filter9_2 : ∀ x ∈ permitted 9, 2 ≤ count16 x → 10 ≤ count16 (4095 ^^^ x) → x ∈ domain9_5 := by decide +kernel
theorem filter10_4 : ∀ x ∈ permitted 10, 4 ≤ count16 x → 8 ≤ count16 (8191 ^^^ x) → x ∈ domain10_0 := by decide +kernel
theorem filter10_3 : ∀ x ∈ permitted 10, 3 ≤ count16 x → 9 ≤ count16 (8191 ^^^ x) → x ∈ domain10_1 := by decide +kernel
theorem filter10_2 : ∀ x ∈ permitted 10, 2 ≤ count16 x → 10 ≤ count16 (8191 ^^^ x) → x ∈ domain10_6 := by decide +kernel
set_option maxRecDepth 8192 in
theorem anchoredPath0 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (65535 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 0)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 0 ∈ anchors0 → listedPath e shortPlan0 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 1170 (q 0) 65535 inRange col0
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds0
  refine ⟨q 0,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 2053 (q 1) 65535 inRange col1
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds1
  refine ⟨q 1,filter0_3 _ (perm 1) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 65535 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter0_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 5 0 1 triple501)
  have col3 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 289 (q 2) 65535 inRange col3
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds3
  refine ⟨q 2,filter0_3 _ (perm 2) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
  have col4 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 896 (q 6) 65535 inRange col4
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds4
  refine ⟨q 6,filter0_3 _ (perm 6) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 2 triple602)
    · exact beq_iff_eq.mpr (positive 6 1 2 triple612)
    · exact beq_iff_eq.mpr (positive 6 2 5 triple625)
  have col5 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 14 (q 4) 65535 inRange col5
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds5
  refine ⟨q 4,filter0_3 _ (perm 4) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 2 triple402)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 1 2 triple412)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 2 5 triple425)
    · exact beq_iff_eq.mpr (positive 4 2 6 triple426)
  have col6 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 3072 (q 7) 65535 inRange col6
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds6
  refine ⟨q 7,filter0_2 _ (perm 7) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
    · exact beq_iff_eq.mpr (positive 7 2 6 triple726)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 65535 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter0_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs0_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath1 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (4095 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 1)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 4 ∈ anchors1 → listedPath e shortPlan1 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 14 (q 4) 4095 inRange col0
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds0
  refine ⟨q 4,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 2053 (q 1) 4095 inRange col1
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds1
  refine ⟨q 1,filter1_3 _ (perm 1) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 4095 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter1_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 5 1 4 triple514)
  have col3 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 289 (q 2) 4095 inRange col3
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds3
  refine ⟨q 2,filter1_3 _ (perm 2) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
  have col4 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 1170 (q 0) 4095 inRange col4
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds4
  refine ⟨q 0,filter1_4 _ (perm 0) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 0 4 5 triple045)
    · exact beq_iff_eq.mpr (positive 0 1 4 triple014)
    · exact beq_iff_eq.mpr (positive 0 1 5 triple015)
    · exact beq_iff_eq.mpr (positive 0 1 2 triple012)
    · exact beq_iff_eq.mpr (positive 0 2 4 triple024)
    · exact beq_iff_eq.mpr (positive 0 2 5 triple025)
  have col5 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 584 (q 3) 4095 inRange col5
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds5
  refine ⟨q 3,filter1_3 _ (perm 3) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
  have col6 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 3072 (q 7) 4095 inRange col6
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds6
  refine ⟨q 7,filter1_2 _ (perm 7) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 1 3 triple713)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 0 3 triple703)
    · exact beq_iff_eq.mpr (positive 7 3 4 triple734)
    · exact beq_iff_eq.mpr (positive 7 3 5 triple735)
  have col7 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 896 (q 6) 4095 inRange col7
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds7
  refine ⟨q 6,filter1_3 _ (perm 6) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs1_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 1 4 triple614)
    · exact beq_iff_eq.mpr (positive 6 1 2 triple612)
    · exact beq_iff_eq.mpr (positive 6 1 3 triple613)
    · exact beq_iff_eq.mpr (positive 6 1 7 triple617)
    · exact beq_iff_eq.mpr (positive 6 2 4 triple624)
    · exact beq_iff_eq.mpr (positive 6 2 5 triple625)
    · exact beq_iff_eq.mpr (positive 6 2 3 triple623)
    · exact beq_iff_eq.mpr (positive 6 2 7 triple627)
    · exact beq_iff_eq.mpr (positive 6 0 4 triple604)
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 2 triple602)
    · exact beq_iff_eq.mpr (positive 6 0 3 triple603)
    · exact beq_iff_eq.mpr (positive 6 0 7 triple607)
    · exact beq_iff_eq.mpr (positive 6 3 4 triple634)
    · exact beq_iff_eq.mpr (positive 6 3 5 triple635)
    · exact beq_iff_eq.mpr (positive 6 3 7 triple637)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath2 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (16383 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 2)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 6 ∈ anchors2 → listedPath e shortPlan2 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 896 (q 6) 16383 inRange col0
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds0
  refine ⟨q 6,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 1170 (q 0) 16383 inRange col1
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds1
  refine ⟨q 0,filter2_4 _ (perm 0) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 2053 (q 1) 16383 inRange col2
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds2
  refine ⟨q 1,filter2_3 _ (perm 1) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 1 0 6 triple106)
  have col3 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 584 (q 3) 16383 inRange col3
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds3
  refine ⟨q 3,filter2_3 _ (perm 3) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
  have col4 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 112 (q 5) 16383 inRange col4
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds4
  refine ⟨q 5,filter2_3 _ (perm 5) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 5 0 6 triple506)
    · exact beq_iff_eq.mpr (positive 5 0 1 triple501)
    · exact beq_iff_eq.mpr (positive 5 0 3 triple503)
    · exact beq_iff_eq.mpr (positive 5 1 3 triple513)
    · exact beq_iff_eq.mpr (positive 5 3 6 triple536)
  have col5 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 14 (q 4) 16383 inRange col5
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds5
  refine ⟨q 4,filter2_3 _ (perm 4) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 3 triple403)
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 1 3 triple413)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 3 6 triple436)
    · exact beq_iff_eq.mpr (positive 4 3 5 triple435)
  have col6 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 289 (q 2) 16383 inRange col6
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds6
  refine ⟨q 2,filter2_3 _ (perm 2) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 3 triple213)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 3 6 triple236)
    · exact beq_iff_eq.mpr (positive 2 3 5 triple235)
    · exact beq_iff_eq.mpr (positive 2 3 4 triple234)
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
  have col7 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 3072 (q 7) 16383 inRange col7
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds7
  refine ⟨q 7,filter2_2 _ (perm 7) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs2_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 3 triple703)
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 3 triple713)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 3 6 triple736)
    · exact beq_iff_eq.mpr (positive 7 3 5 triple735)
    · exact beq_iff_eq.mpr (positive 7 3 4 triple734)
    · exact beq_iff_eq.mpr (positive 7 2 6 triple726)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath3 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (32767 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 3)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 0 ∈ anchors3 → listedPath e shortPlan3 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 1170 (q 0) 32767 inRange col0
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds0
  refine ⟨q 0,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 2053 (q 1) 32767 inRange col1
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds1
  refine ⟨q 1,filter3_3 _ (perm 1) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 32767 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter3_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 5 0 1 triple501)
  have col3 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 289 (q 2) 32767 inRange col3
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds3
  refine ⟨q 2,filter3_3 _ (perm 2) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
  have col4 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 896 (q 6) 32767 inRange col4
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds4
  refine ⟨q 6,filter3_3 _ (perm 6) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 2 triple602)
    · exact beq_iff_eq.mpr (positive 6 1 2 triple612)
    · exact beq_iff_eq.mpr (positive 6 2 5 triple625)
  have col5 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 14 (q 4) 32767 inRange col5
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds5
  refine ⟨q 4,filter3_3 _ (perm 4) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 2 triple402)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 1 2 triple412)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 2 5 triple425)
    · exact beq_iff_eq.mpr (positive 4 2 6 triple426)
  have col6 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 3072 (q 7) 32767 inRange col6
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds6
  refine ⟨q 7,filter3_2 _ (perm 7) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
    · exact beq_iff_eq.mpr (positive 7 2 6 triple726)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 32767 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter3_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs3_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath4 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (8191 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 4)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 0 ∈ anchors4 → listedPath e shortPlan4 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 1170 (q 0) 8191 inRange col0
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds0
  refine ⟨q 0,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 112 (q 5) 8191 inRange col1
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds1
  refine ⟨q 5,filter4_3 _ (perm 5) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 2053 (q 1) 8191 inRange col2
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds2
  refine ⟨q 1,filter4_3 _ (perm 1) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 1 0 5 triple105)
  have col3 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 896 (q 6) 8191 inRange col3
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds3
  refine ⟨q 6,filter4_3 _ (perm 6) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
  have col4 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 3072 (q 7) 8191 inRange col4
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds4
  refine ⟨q 7,filter4_2 _ (perm 7) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
  have col5 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 14 (q 4) 8191 inRange col5
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds5
  refine ⟨q 4,filter4_3 _ (perm 4) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 0 7 triple407)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 1 7 triple417)
  have col6 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 584 (q 3) 8191 inRange col6
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds6
  refine ⟨q 3,filter4_3 _ (perm 3) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
  have col7 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 289 (q 2) 8191 inRange col7
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds7
  refine ⟨q 2,filter4_3 _ (perm 2) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs4_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 7 triple207)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 5 7 triple257)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 7 triple217)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 3 triple213)
    · exact beq_iff_eq.mpr (positive 2 6 7 triple267)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 3 5 triple235)
    · exact beq_iff_eq.mpr (positive 2 3 6 triple236)
    · exact beq_iff_eq.mpr (positive 2 3 4 triple234)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath5 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (4095 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 5)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 1 ∈ anchors5 → listedPath e shortPlan5 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 2053 (q 1) 4095 inRange col0
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds0
  refine ⟨q 1,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 896 (q 6) 4095 inRange col1
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds1
  refine ⟨q 6,filter5_3 _ (perm 6) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 4095 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter5_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · rfl
  have col3 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 14 (q 4) 4095 inRange col3
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds3
  refine ⟨q 4,filter5_3 _ (perm 4) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs5_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
  have col4 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 3072 (q 7) 4095 inRange col4
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds4
  refine ⟨q 7,filter5_2 _ (perm 7) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs5_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
  have col5 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 1170 (q 0) 4095 inRange col5
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds5
  refine ⟨q 0,filter5_4 _ (perm 0) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs5_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 0 1 6 triple016)
    · exact beq_iff_eq.mpr (positive 0 1 5 triple015)
    · exact beq_iff_eq.mpr (positive 0 1 4 triple014)
    · exact beq_iff_eq.mpr (positive 0 1 7 triple017)
    · exact beq_iff_eq.mpr (positive 0 6 7 triple067)
    · exact beq_iff_eq.mpr (positive 0 5 6 triple056)
    · exact beq_iff_eq.mpr (positive 0 5 7 triple057)
    · exact beq_iff_eq.mpr (positive 0 4 6 triple046)
    · exact beq_iff_eq.mpr (positive 0 4 5 triple045)
    · exact beq_iff_eq.mpr (positive 0 4 7 triple047)
  have col6 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 289 (q 2) 4095 inRange col6
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds6
  refine ⟨q 2,filter5_3 _ (perm 2) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs5_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 7 triple217)
    · exact beq_iff_eq.mpr (positive 2 6 7 triple267)
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 5 7 triple257)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 0 7 triple207)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 4095 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter5_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs5_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath6 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (4095 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 6)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 5 ∈ anchors6 → listedPath e shortPlan6 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 112 (q 5) 4095 inRange col0
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds0
  refine ⟨q 5,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 1170 (q 0) 4095 inRange col1
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds1
  refine ⟨q 0,filter6_4 _ (perm 0) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 896 (q 6) 4095 inRange col2
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds2
  refine ⟨q 6,filter6_3 _ (perm 6) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 6 0 5 triple605)
  have col3 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 14 (q 4) 4095 inRange col3
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds3
  refine ⟨q 4,filter6_3 _ (perm 4) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
  have col4 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 2053 (q 1) 4095 inRange col4
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds4
  refine ⟨q 1,filter6_3 _ (perm 1) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 1 0 5 triple105)
    · exact beq_iff_eq.mpr (positive 1 0 6 triple106)
    · exact beq_iff_eq.mpr (positive 1 0 4 triple104)
    · exact beq_iff_eq.mpr (positive 1 4 5 triple145)
    · exact beq_iff_eq.mpr (positive 1 4 6 triple146)
  have col5 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 3072 (q 7) 4095 inRange col5
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds5
  refine ⟨q 7,filter6_2 _ (perm 7) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
  have col6 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 289 (q 2) 4095 inRange col6
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds6
  refine ⟨q 2,filter6_3 _ (perm 2) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 5 7 triple257)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 7 triple207)
    · exact beq_iff_eq.mpr (positive 2 6 7 triple267)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 7 triple217)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 4095 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter6_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs6_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath7 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (4095 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 7)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 1 ∈ anchors7 → listedPath e shortPlan7 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 2053 (q 1) 4095 inRange col0
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds0
  refine ⟨q 1,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 896 (q 6) 4095 inRange col1
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds1
  refine ⟨q 6,filter7_3 _ (perm 6) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 4095 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter7_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · rfl
  have col3 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 14 (q 4) 4095 inRange col3
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds3
  refine ⟨q 4,filter7_3 _ (perm 4) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs7_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
  have col4 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 3072 (q 7) 4095 inRange col4
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds4
  refine ⟨q 7,filter7_2 _ (perm 7) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs7_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
  have col5 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 1170 (q 0) 4095 inRange col5
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds5
  refine ⟨q 0,filter7_4 _ (perm 0) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs7_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 0 1 6 triple016)
    · exact beq_iff_eq.mpr (positive 0 1 5 triple015)
    · exact beq_iff_eq.mpr (positive 0 1 4 triple014)
    · exact beq_iff_eq.mpr (positive 0 1 7 triple017)
    · exact beq_iff_eq.mpr (positive 0 6 7 triple067)
    · exact beq_iff_eq.mpr (positive 0 5 6 triple056)
    · exact beq_iff_eq.mpr (positive 0 5 7 triple057)
    · exact beq_iff_eq.mpr (positive 0 4 6 triple046)
    · exact beq_iff_eq.mpr (positive 0 4 5 triple045)
    · exact beq_iff_eq.mpr (positive 0 4 7 triple047)
  have col6 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 289 (q 2) 4095 inRange col6
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds6
  refine ⟨q 2,filter7_3 _ (perm 2) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs7_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 7 triple217)
    · exact beq_iff_eq.mpr (positive 2 6 7 triple267)
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 5 7 triple257)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 0 7 triple207)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 4095 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter7_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs7_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath8 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (8191 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 8)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 0 ∈ anchors8 → listedPath e shortPlan8 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 1170 (q 0) 8191 inRange col0
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds0
  refine ⟨q 0,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 112 (q 5) 8191 inRange col1
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds1
  refine ⟨q 5,filter8_3 _ (perm 5) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 2053 (q 1) 8191 inRange col2
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds2
  refine ⟨q 1,filter8_3 _ (perm 1) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 1 0 5 triple105)
  have col3 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 289 (q 2) 8191 inRange col3
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds3
  refine ⟨q 2,filter8_3 _ (perm 2) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
  have col4 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 896 (q 6) 8191 inRange col4
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds4
  refine ⟨q 6,filter8_3 _ (perm 6) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
    · exact beq_iff_eq.mpr (positive 6 0 2 triple602)
    · exact beq_iff_eq.mpr (positive 6 1 2 triple612)
    · exact beq_iff_eq.mpr (positive 6 2 5 triple625)
  have col5 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 3072 (q 7) 8191 inRange col5
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds5
  refine ⟨q 7,filter8_2 _ (perm 7) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
    · exact beq_iff_eq.mpr (positive 7 2 6 triple726)
  have col6 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 584 (q 3) 8191 inRange col6
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds6
  refine ⟨q 3,filter8_3 _ (perm 3) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
  have col7 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 14 (q 4) 8191 inRange col7
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds7
  refine ⟨q 4,filter8_3 _ (perm 4) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs8_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 2 triple402)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 0 7 triple407)
    · exact beq_iff_eq.mpr (positive 4 0 3 triple403)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 1 2 triple412)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 1 7 triple417)
    · exact beq_iff_eq.mpr (positive 4 1 3 triple413)
    · exact beq_iff_eq.mpr (positive 4 2 5 triple425)
    · exact beq_iff_eq.mpr (positive 4 2 6 triple426)
    · exact beq_iff_eq.mpr (positive 4 2 3 triple423)
    · exact beq_iff_eq.mpr (positive 4 3 5 triple435)
    · exact beq_iff_eq.mpr (positive 4 3 6 triple436)
    · exact beq_iff_eq.mpr (positive 4 3 7 triple437)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath9 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (4095 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 9)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 5 ∈ anchors9 → listedPath e shortPlan9 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 112 (q 5) 4095 inRange col0
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds0
  refine ⟨q 5,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 1170 (q 0) 4095 inRange col1
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds1
  refine ⟨q 0,filter9_4 _ (perm 0) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 896 (q 6) 4095 inRange col2
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds2
  refine ⟨q 6,filter9_3 _ (perm 6) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 6 0 5 triple605)
  have col3 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 14 (q 4) 4095 inRange col3
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds3
  refine ⟨q 4,filter9_3 _ (perm 4) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
  have col4 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 2053 (q 1) 4095 inRange col4
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds4
  refine ⟨q 1,filter9_3 _ (perm 1) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 1 0 5 triple105)
    · exact beq_iff_eq.mpr (positive 1 0 6 triple106)
    · exact beq_iff_eq.mpr (positive 1 0 4 triple104)
    · exact beq_iff_eq.mpr (positive 1 4 5 triple145)
    · exact beq_iff_eq.mpr (positive 1 4 6 triple146)
  have col5 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 3072 (q 7) 4095 inRange col5
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds5
  refine ⟨q 7,filter9_2 _ (perm 7) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
  have col6 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 289 (q 2) 4095 inRange col6
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds6
  refine ⟨q 2,filter9_3 _ (perm 2) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 5 6 triple256)
    · exact beq_iff_eq.mpr (positive 2 5 7 triple257)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 0 6 triple206)
    · exact beq_iff_eq.mpr (positive 2 0 4 triple204)
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 7 triple207)
    · exact beq_iff_eq.mpr (positive 2 6 7 triple267)
    · exact beq_iff_eq.mpr (positive 2 4 5 triple245)
    · exact beq_iff_eq.mpr (positive 2 4 6 triple246)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
    · exact beq_iff_eq.mpr (positive 2 1 6 triple216)
    · exact beq_iff_eq.mpr (positive 2 1 4 triple214)
    · exact beq_iff_eq.mpr (positive 2 1 7 triple217)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 4095 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter9_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs9_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
  trivial
set_option maxRecDepth 8192 in
theorem anchoredPath10 (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (inRange : ∀ i, (8191 : Nat).testBit (e i).val = true)
    (perm : ∀ v, q v ∈ permitted 10)
    (negative : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (positive : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) :
    q 0 ∈ anchors10 → listedPath e shortPlan10 [] := by
  intro first
  let : ∀ v w u : V, Decidable (triple v w u) := tripleDec
  have col0 (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have bounds0 := countsFit e inj 1170 (q 0) 8191 inRange col0
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at bounds0
  refine ⟨q 0,first,col0,?_,?_⟩
  · rfl
  have col1 (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have bounds1 := countsFit e inj 2053 (q 1) 8191 inRange col1
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at bounds1
  refine ⟨q 1,filter10_3 _ (perm 1) bounds1.1 bounds1.2,col1,?_,?_⟩
  · rfl
  have col2 (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have bounds2 := countsFit e inj 112 (q 5) 8191 inRange col2
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at bounds2
  refine ⟨q 5,filter10_3 _ (perm 5) bounds2.1 bounds2.2,col2,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_2,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst pair
    exact beq_iff_eq.mpr (positive 5 0 1 triple501)
  have col3 (j : Fin 12) : (289 : Nat).testBit j.val = (q 2).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (289 : Nat).testBit j.val = decide ((2 : V) ∈ row j)) j
  have bounds3 := countsFit e inj 289 (q 2) 8191 inRange col3
  rw [show count12 289 = 3 by decide +kernel,show count12 (4095 ^^^ 289) = 9 by decide +kernel] at bounds3
  refine ⟨q 2,filter10_3 _ (perm 2) bounds3.1 bounds3.2,col3,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_3,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 2 0 1 triple201)
    · exact beq_iff_eq.mpr (positive 2 0 5 triple205)
    · exact beq_iff_eq.mpr (positive 2 1 5 triple215)
  have col4 (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have bounds4 := countsFit e inj 896 (q 6) 8191 inRange col4
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at bounds4
  refine ⟨q 6,filter10_3 _ (perm 6) bounds4.1 bounds4.2,col4,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_4,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 6 0 1 triple601)
    · exact beq_iff_eq.mpr (positive 6 0 5 triple605)
    · exact beq_iff_eq.mpr (positive 6 0 2 triple602)
    · exact beq_iff_eq.mpr (positive 6 1 2 triple612)
    · exact beq_iff_eq.mpr (positive 6 2 5 triple625)
  have col5 (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have bounds5 := countsFit e inj 14 (q 4) 8191 inRange col5
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at bounds5
  refine ⟨q 4,filter10_3 _ (perm 4) bounds5.1 bounds5.2,col5,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_5,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 4 0 1 triple401)
    · exact beq_iff_eq.mpr (positive 4 0 5 triple405)
    · exact beq_iff_eq.mpr (positive 4 0 2 triple402)
    · exact beq_iff_eq.mpr (positive 4 0 6 triple406)
    · exact beq_iff_eq.mpr (positive 4 1 5 triple415)
    · exact beq_iff_eq.mpr (positive 4 1 2 triple412)
    · exact beq_iff_eq.mpr (positive 4 1 6 triple416)
    · exact beq_iff_eq.mpr (positive 4 2 5 triple425)
    · exact beq_iff_eq.mpr (positive 4 2 6 triple426)
  have col6 (j : Fin 12) : (3072 : Nat).testBit j.val = (q 7).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (3072 : Nat).testBit j.val = decide ((7 : V) ∈ row j)) j
  have bounds6 := countsFit e inj 3072 (q 7) 8191 inRange col6
  rw [show count12 3072 = 2 by decide +kernel,show count12 (4095 ^^^ 3072) = 10 by decide +kernel] at bounds6
  refine ⟨q 7,filter10_2 _ (perm 7) bounds6.1 bounds6.2,col6,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_6,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 7 0 1 triple701)
    · exact beq_iff_eq.mpr (positive 7 0 5 triple705)
    · exact beq_iff_eq.mpr (positive 7 0 2 triple702)
    · exact beq_iff_eq.mpr (positive 7 0 6 triple706)
    · exact beq_iff_eq.mpr (positive 7 0 4 triple704)
    · exact beq_iff_eq.mpr (positive 7 1 5 triple715)
    · exact beq_iff_eq.mpr (positive 7 1 2 triple712)
    · exact beq_iff_eq.mpr (positive 7 1 6 triple716)
    · exact beq_iff_eq.mpr (positive 7 1 4 triple714)
    · exact beq_iff_eq.mpr (positive 7 2 5 triple725)
    · exact beq_iff_eq.mpr (positive 7 2 6 triple726)
  have col7 (j : Fin 12) : (584 : Nat).testBit j.val = (q 3).testBit (e j).val := by
    rw [negative]
    exact (by decide : ∀ j : Fin 12, (584 : Nat).testBit j.val = decide ((3 : V) ∈ row j)) j
  have bounds7 := countsFit e inj 584 (q 3) 8191 inRange col7
  rw [show count12 584 = 3 by decide +kernel,show count12 (4095 ^^^ 584) = 9 by decide +kernel] at bounds7
  refine ⟨q 3,filter10_3 _ (perm 3) bounds7.1 bounds7.2,col7,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro pair mem
    simp only [pairs10_7,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr (positive 3 0 5 triple305)
    · exact beq_iff_eq.mpr (positive 3 0 6 triple306)
    · exact beq_iff_eq.mpr (positive 3 0 4 triple304)
    · exact beq_iff_eq.mpr (positive 3 0 7 triple307)
    · exact beq_iff_eq.mpr (positive 3 1 5 triple315)
    · exact beq_iff_eq.mpr (positive 3 1 2 triple312)
    · exact beq_iff_eq.mpr (positive 3 1 6 triple316)
    · exact beq_iff_eq.mpr (positive 3 1 4 triple314)
    · exact beq_iff_eq.mpr (positive 3 1 7 triple317)
    · exact beq_iff_eq.mpr (positive 3 5 6 triple356)
    · exact beq_iff_eq.mpr (positive 3 5 7 triple357)
    · exact beq_iff_eq.mpr (positive 3 2 5 triple325)
    · exact beq_iff_eq.mpr (positive 3 2 6 triple326)
    · exact beq_iff_eq.mpr (positive 3 2 4 triple324)
    · exact beq_iff_eq.mpr (positive 3 6 7 triple367)
    · exact beq_iff_eq.mpr (positive 3 4 5 triple345)
    · exact beq_iff_eq.mpr (positive 3 4 6 triple346)
    · exact beq_iff_eq.mpr (positive 3 4 7 triple347)
  trivial
set_option maxRecDepth 8192 in
theorem badModel0 (fail : walk shortPlan0 [(4095,65535)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (65535 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 0)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have b := countsFit e inj 1170 (q 0) 65535 rangeOK col
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at b
  have d : q 0 ∈ domain0_0 := filter0_4 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 65535 _ 0 q e inj rangeOK allowed triple row neg pos (validPerm0 _ d)
  have path := anchoredPath0 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan0 [(4095,65535)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel1 (fail : walk shortPlan1 [(4095,4095)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (4095 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 1)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (14 : Nat).testBit j.val = (q 4).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (14 : Nat).testBit j.val = decide ((4 : V) ∈ row j)) j
  have b := countsFit e inj 14 (q 4) 4095 rangeOK col
  rw [show count12 14 = 3 by decide +kernel,show count12 (4095 ^^^ 14) = 9 by decide +kernel] at b
  have d : q 4 ∈ domain1_0 := filter1_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 4095 _ 4 q e inj rangeOK allowed triple row neg pos (validPerm1 _ d)
  have path := anchoredPath1 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan1 [(4095,4095)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel2 (fail : walk shortPlan2 [(4095,16383)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (16383 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 2)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (896 : Nat).testBit j.val = (q 6).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (896 : Nat).testBit j.val = decide ((6 : V) ∈ row j)) j
  have b := countsFit e inj 896 (q 6) 16383 rangeOK col
  rw [show count12 896 = 3 by decide +kernel,show count12 (4095 ^^^ 896) = 9 by decide +kernel] at b
  have d : q 6 ∈ domain2_0 := filter2_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 16383 _ 6 q e inj rangeOK allowed triple row neg pos (validPerm2 _ d)
  have path := anchoredPath2 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan2 [(4095,16383)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel3 (fail : walk shortPlan3 [(4095,32767)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (32767 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 3)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have b := countsFit e inj 1170 (q 0) 32767 rangeOK col
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at b
  have d : q 0 ∈ domain3_0 := filter3_4 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 32767 _ 0 q e inj rangeOK allowed triple row neg pos (validPerm3 _ d)
  have path := anchoredPath3 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan3 [(4095,32767)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel4 (fail : walk shortPlan4 [(4095,8191)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (8191 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 4)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have b := countsFit e inj 1170 (q 0) 8191 rangeOK col
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at b
  have d : q 0 ∈ domain4_0 := filter4_4 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 8191 _ 0 q e inj rangeOK allowed triple row neg pos (validPerm4 _ d)
  have path := anchoredPath4 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan4 [(4095,8191)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel5 (fail : walk shortPlan5 [(4095,4095)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (4095 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 5)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have b := countsFit e inj 2053 (q 1) 4095 rangeOK col
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at b
  have d : q 1 ∈ domain5_0 := filter5_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 4095 _ 1 q e inj rangeOK allowed triple row neg pos (validPerm5 _ d)
  have path := anchoredPath5 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan5 [(4095,4095)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel6 (fail : walk shortPlan6 [(4095,4095)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (4095 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 6)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have b := countsFit e inj 112 (q 5) 4095 rangeOK col
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at b
  have d : q 5 ∈ domain6_0 := filter6_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 4095 _ 5 q e inj rangeOK allowed triple row neg pos (validPerm6 _ d)
  have path := anchoredPath6 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan6 [(4095,4095)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel7 (fail : walk shortPlan7 [(4095,4095)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (4095 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 7)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (2053 : Nat).testBit j.val = (q 1).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (2053 : Nat).testBit j.val = decide ((1 : V) ∈ row j)) j
  have b := countsFit e inj 2053 (q 1) 4095 rangeOK col
  rw [show count12 2053 = 3 by decide +kernel,show count12 (4095 ^^^ 2053) = 9 by decide +kernel] at b
  have d : q 1 ∈ domain7_0 := filter7_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 4095 _ 1 q e inj rangeOK allowed triple row neg pos (validPerm7 _ d)
  have path := anchoredPath7 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan7 [(4095,4095)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel8 (fail : walk shortPlan8 [(4095,8191)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (8191 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 8)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have b := countsFit e inj 1170 (q 0) 8191 rangeOK col
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at b
  have d : q 0 ∈ domain8_0 := filter8_4 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 8191 _ 0 q e inj rangeOK allowed triple row neg pos (validPerm8 _ d)
  have path := anchoredPath8 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan8 [(4095,8191)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel9 (fail : walk shortPlan9 [(4095,4095)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (4095 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 9)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (112 : Nat).testBit j.val = (q 5).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (112 : Nat).testBit j.val = decide ((5 : V) ∈ row j)) j
  have b := countsFit e inj 112 (q 5) 4095 rangeOK col
  rw [show count12 112 = 3 by decide +kernel,show count12 (4095 ^^^ 112) = 9 by decide +kernel] at b
  have d : q 5 ∈ domain9_0 := filter9_3 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 4095 _ 5 q e inj rangeOK allowed triple row neg pos (validPerm9 _ d)
  have path := anchoredPath9 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan9 [(4095,4095)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
set_option maxRecDepth 8192 in
theorem badModel10 (fail : walk shortPlan10 [(4095,8191)] [] = false)
    (e : Fin 12 → Fin 16) (inj : Function.Injective e) (q : V → Nat)
    (rangeOK : ∀ j, (8191 : Nat).testBit (e j).val = true)
    (allowed : ∀ v, q v ∈ permitted 10)
    (neg : ∀ j v, (q v).testBit (e j).val = decide (v ∈ row j))
    (pos : ∀ v w u, triple v w u → q v &&& q w &&& q u = 0) : False := by
  have col (j : Fin 12) : (1170 : Nat).testBit j.val = (q 0).testBit (e j).val := by
    rw [neg]
    exact (by decide : ∀ j : Fin 12, (1170 : Nat).testBit j.val = decide ((0 : V) ∈ row j)) j
  have b := countsFit e inj 1170 (q 0) 8191 rangeOK col
  rw [show count12 1170 = 4 by decide +kernel,show count12 (4095 ^^^ 1170) = 8 by decide +kernel] at b
  have d : q 0 ∈ domain10_0 := filter10_4 _ (allowed _) b.1 b.2
  obtain ⟨f,fi,fr,z,allowed',neg',pos',anchor⟩ := normalize _ _ 8191 _ 0 q e inj rangeOK allowed triple row neg pos (validPerm10 _ d)
  have path := anchoredPath10 f fi z fr allowed' neg' pos' anchor
  have good := walk_of_path f fi shortPlan10 [(4095,8191)] [] path (by
    intro c hc j _
    simp only [List.mem_singleton] at hc
    subst c
    exact fr j)
  simp [fail] at good
end PEqualNP.Outside.L_meta_138091.Graph

namespace PEqualNP.Outside.L_meta_138091.Graph
open PEqualNP.AndCount

theorem shapeWidth : ∀ k : Fin 11, expectedLen k.val ≤ 16 := by decide

theorem ruleOut (allOK : allShapes.all checkLayout = true)
    (fail0 : walk shortPlan0 [(4095,65535)] [] = false)
    (fail1 : walk shortPlan1 [(4095,4095)] [] = false)
    (fail2 : walk shortPlan2 [(4095,16383)] [] = false)
    (fail3 : walk shortPlan3 [(4095,32767)] [] = false)
    (fail4 : walk shortPlan4 [(4095,8191)] [] = false)
    (fail5 : walk shortPlan5 [(4095,4095)] [] = false)
    (fail6 : walk shortPlan6 [(4095,4095)] [] = false)
    (fail7 : walk shortPlan7 [(4095,4095)] [] = false)
    (fail8 : walk shortPlan8 [(4095,8191)] [] = false)
    (fail9 : walk shortPlan9 [(4095,4095)] [] = false)
    (fail10 : walk shortPlan10 [(4095,8191)] [] = false)
    (C : AndCountCircuit 8) (small : C.size ≤ 4)
    (sep : ∀ I : Finset V, ((∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
      (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)) →
      C.eval I = false ∧ ∀ v, v ∉ I → C.eval (insert v I) = true) : False := by
  have empty : C.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨j,mem⟩ := covers v
    have yes : C.eval (row j) = true := decide_eq_true (Or.inl ⟨v,hv,mem⟩)
    simp [(sep _ (rowGood j)).1] at yes
  have h j : evaluate C (row j) = false ∧ ∀ v : V, v ∉ row j → evaluate C (insert v (row j)) = true := by
    simpa only [evaluate_eq C small empty] using sep _ (rowGood j)
  let s := structureState (encodeWires C) (encodeOut C)
  let actual := pool s
  have inputRows j := chooseMask C small (row j) (h j).1 (h j).2
  have card : 12 ≤ actual.length := by
    obtain ⟨f,inj,_⟩ := rowIndices row (encodeTerminal C) actual separatesRows inputRows
    simpa using Fintype.card_le_of_injective f inj
  have known := List.all_eq_true.mp allOK s (structure_mem _ _)
  let k := (layout s).1
  let L := (layout s).2
  have long : ¬ (pool s).length < 12 := Nat.not_lt.mpr card
  simp only [checkLayout,long,if_false,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at known
  have hk : k < 11 := known.1.1.1.1
  have size : L.length = expectedLen k := known.1.1.1.2
  have forward : ∀ x ∈ actual, x ∈ L := by
    intro x hx
    simpa using List.all_eq_true.mp known.1.1.2 x hx
  have back : ∀ x ∈ L, x ∈ actual := by
    intro x hx
    simpa using List.all_eq_true.mp known.1.2 x hx
  have rows j : ∃ m ∈ L, ∀ v : V, (m &&& encodeTerminal C v = 0) ↔ v ∈ row j := by
    obtain ⟨m,hm,facts⟩ := inputRows j
    exact ⟨m,forward m hm,facts⟩
  obtain ⟨f,inj,neg⟩ := rowIndices row (encodeTerminal C) L separatesRows rows
  have cap : L.length ≤ 16 := size ▸ shapeWidth ⟨k,hk⟩
  let e (j : Fin 12) : Fin 16 := ⟨(f j).val,Nat.lt_of_lt_of_le (f j).isLt cap⟩
  have ei : Function.Injective e := by
    intro i j eq
    apply inj
    exact Fin.ext (congrArg (fun m : Fin 16 => m.val) eq)
  let q (v : V) := profile L (encodeTerminal C v)
  have allowed v : q v ∈ permitted k := by
    have lt : encodeTerminal C v < 256 := packSmall 8 _
    simpa [q,L,k] using List.all_eq_true.mp known.2 (encodeTerminal C v) (List.mem_range.mpr lt)
  have positive v w u (danger : triple v w u) : q v &&& q w &&& q u = 0 := by
    obtain ⟨j,t,miss,eq⟩ := danger
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases lt : a < L.length
    · let i : Fin L.length := ⟨a,lt⟩
      have pos := poolPos C small _ ((h j).2 t miss) (L.get i) (back _ (List.get_mem L i))
      rw [eq] at pos
      obtain ⟨z,hz,no⟩ := pos
      change (profile L (encodeTerminal C v) &&& profile L (encodeTerminal C w) &&& profile L (encodeTerminal C u)).testBit i.val = _
      simp only [Nat.testBit_and,profileTest]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      simp only [List.get_eq_getElem] at no
      rcases hz with rfl | rfl | rfl <;> simp [no]
    · have bv := Nat.testBit_lt_two_pow ((profileSmall L (encodeTerminal C v)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lt)))
      simp only [q,Nat.testBit_and,bv,Bool.false_and,Nat.zero_testBit]
  have inRange (j : Fin 12) : (2^expectedLen k-1 : Nat).testBit (e j).val = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (size ▸ (f j).isLt)
  have valid : cellInvariant e [(4095,2^expectedLen k-1)] := by
    intro c mem i _
    simp only [List.mem_singleton] at mem
    subst c
    exact inRange i
  have impossible (plan : List SearchStep) (bad : walk plan [(4095,2^expectedLen k-1)] [] = false)
      (path : listedPath e plan []) : False := by
    have good := walk_of_path e ei plan _ [] path valid
    simp [bad] at good
  have nk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases nk with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have width : (2^expectedLen 0-1 : Nat) = 65535 := by decide
    exact badModel0 fail0 e ei q (by simpa only [h0,width] using inRange) (by simpa only [h0] using allowed) neg positive
  · have width : (2^expectedLen 1-1 : Nat) = 4095 := by decide
    exact badModel1 fail1 e ei q (by simpa only [h1,width] using inRange) (by simpa only [h1] using allowed) neg positive
  · have width : (2^expectedLen 2-1 : Nat) = 16383 := by decide
    exact badModel2 fail2 e ei q (by simpa only [h2,width] using inRange) (by simpa only [h2] using allowed) neg positive
  · have width : (2^expectedLen 3-1 : Nat) = 32767 := by decide
    exact badModel3 fail3 e ei q (by simpa only [h3,width] using inRange) (by simpa only [h3] using allowed) neg positive
  · have width : (2^expectedLen 4-1 : Nat) = 8191 := by decide
    exact badModel4 fail4 e ei q (by simpa only [h4,width] using inRange) (by simpa only [h4] using allowed) neg positive
  · have width : (2^expectedLen 5-1 : Nat) = 4095 := by decide
    exact badModel5 fail5 e ei q (by simpa only [h5,width] using inRange) (by simpa only [h5] using allowed) neg positive
  · have width : (2^expectedLen 6-1 : Nat) = 4095 := by decide
    exact badModel6 fail6 e ei q (by simpa only [h6,width] using inRange) (by simpa only [h6] using allowed) neg positive
  · have width : (2^expectedLen 7-1 : Nat) = 4095 := by decide
    exact badModel7 fail7 e ei q (by simpa only [h7,width] using inRange) (by simpa only [h7] using allowed) neg positive
  · have width : (2^expectedLen 8-1 : Nat) = 8191 := by decide
    exact badModel8 fail8 e ei q (by simpa only [h8,width] using inRange) (by simpa only [h8] using allowed) neg positive
  · have width : (2^expectedLen 9-1 : Nat) = 4095 := by decide
    exact badModel9 fail9 e ei q (by simpa only [h9,width] using inRange) (by simpa only [h9] using allowed) neg positive
  · have width : (2^expectedLen 10-1 : Nat) = 8191 := by decide
    exact badModel10 fail10 e ei q (by simpa only [h10,width] using inRange) (by simpa only [h10] using allowed) neg positive
end PEqualNP.Outside.L_meta_138091.Graph

theorem PEqualNP.Outside.L_meta_138091 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138091.Graph.ruleOut PEqualNP.Outside.L_meta_138091.Graph.catalogAll PEqualNP.Outside.L_meta_138091.Graph.failed0 PEqualNP.Outside.L_meta_138091.Graph.failed1 PEqualNP.Outside.L_meta_138091.Graph.failed2 PEqualNP.Outside.L_meta_138091.Graph.failed3 PEqualNP.Outside.L_meta_138091.Graph.failed4 PEqualNP.Outside.L_meta_138091.Graph.failed5 PEqualNP.Outside.L_meta_138091.Graph.failed6 PEqualNP.Outside.L_meta_138091.Graph.failed7 PEqualNP.Outside.L_meta_138091.Graph.failed8 PEqualNP.Outside.L_meta_138091.Graph.failed9 PEqualNP.Outside.L_meta_138091.Graph.failed10 C small sep
