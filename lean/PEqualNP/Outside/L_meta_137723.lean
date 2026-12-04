import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137723.Graph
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
    (previous : Fin 3 → Bool) : Bool :=
  decide ((∃ v ∈ U, bare C i s v = true) ∨
    ∃ j : Fin 3, wire C i j s = true ∧ previous j = true)

def sim (C : AndCountCircuit 8) (U : Finset V) : Nat → Nat → Bool
  | 0, _ => false
  | d+1, i => side C U i false (fun j => sim C U d j) &&
              side C U i true (fun j => sim C U d j)

theorem side_eq (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V)
    (i : Fin C.size) (s : Bool) (p : Fin 3 → Bool) (q : Fin C.size → Bool)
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
    · let j : Fin 3 := ⟨k.val,Nat.lt_of_lt_of_le k.isLt small⟩
      exact Or.inr ⟨j,by simpa [wire,j,i.isLt,k.isLt] using And.intro hi hk,(eq k).trans hq⟩

theorem sim_eq (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V) (d : Nat)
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
  decide (∃ i : Fin 3, tap C i = true ∧ sim C U 3 i = true)

theorem eval3_eq (C : AndCountCircuit 8) (small : C.size ≤ 3) (emptyOut : C.outVars = ∅)
    (U : Finset V) : eval3 C U = C.eval U := by
  unfold eval3 eval
  apply decide_eq_decide.mpr
  have stable (i : Fin C.size) : sim C U 3 i = C.gateVal U i := by
    rw [sim_eq C small U]
    exact gateValFuel_indep C U C.size i i.isLt 3 C.size (Nat.lt_of_lt_of_le i.isLt small) i.isLt
  constructor
  · rintro ⟨i,hi,hg⟩
    by_cases lt : i.val < C.size
    · let j : Fin C.size := ⟨i.val,lt⟩
      exact Or.inr ⟨j,by simpa [tap,lt,j] using hi,(stable j).symm.trans hg⟩
    · simp [tap,lt] at hi
  · rintro (⟨v,hv,_⟩ | ⟨j,hj,ht⟩)
    · simp [emptyOut] at hv
    · let i : Fin 3 := ⟨j.val,Nat.lt_of_lt_of_le j.isLt small⟩
      exact ⟨i,by simpa [tap,i,j.isLt] using hj,(stable j).trans ht⟩


theorem sim_absent (C : AndCountCircuit 8) (U : Finset V) (d i : Nat) (h : ¬ i < C.size) :
    sim C U d i = false := by
  cases d with
  | zero => rfl
  | succ d => simp [sim, side, bare, wire, h]

def raw (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3) (s : Bool) :=
  side C U i s (fun j => sim C U 3 j)

theorem unfold3 (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V) (i : Fin 3) :
    sim C U 3 i = (raw C U i false && raw C U i true) := by
  change sim C U 3 i = sim C U 4 i
  by_cases lt : i.val < C.size
  · let j : Fin C.size := ⟨i.val,lt⟩
    change sim C U 3 j = sim C U 4 j
    rw [sim_eq C small U, sim_eq C small U]
    exact gateValFuel_indep C U C.size j lt 3 4 i.isLt (by omega)
  · rw [sim_absent C U _ _ lt, sim_absent C U _ _ lt]

def pick (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3) := raw C U i false

theorem chosen_off (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V) (i : Fin 3)
    (off : sim C U 3 i = false) : raw C U i (pick C U i) = false := by
  rw [unfold3 C small] at off
  unfold pick
  cases h : raw C U i false <;> simp_all

def reach2 (C : AndCountCircuit 8) := tap C 2
def reach1 (C : AndCountCircuit 8) (U : Finset V) :=
  tap C 1 || (reach2 C && wire C 2 1 (pick C U 2))
def reach0 (C : AndCountCircuit 8) (U : Finset V) :=
  tap C 0 || (reach2 C && wire C 2 0 (pick C U 2)) ||
    (reach1 C U && wire C 1 0 (pick C U 1))


def reach (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3) : Bool :=
  if i = 0 then reach0 C U else if i = 1 then reach1 C U else reach2 C

theorem tap_reach (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3)
    (ht : tap C i = true) : reach C U i = true := by
  fin_cases i <;> simp [reach,reach0,reach1,reach2,ht]

theorem wire_lt (C : AndCountCircuit 8) (i j : Fin 3) (s : Bool)
    (hw : wire C i j s = true) : j < i := by
  unfold wire at hw
  rw [Bool.and_eq_true] at hw
  exact of_decide_eq_true hw.1

theorem follow (C : AndCountCircuit 8) (U : Finset V) (i j : Fin 3)
    (hr : reach C U i = true) (hw : wire C i j (pick C U i) = true) :
    reach C U j = true := by
  have lt := wire_lt C i j _ hw
  fin_cases i <;> fin_cases j 
  all_goals simp_all [reach,reach0,reach1,reach2]

theorem fromParent (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3) (hi : reach C U i = true) :
    tap C i = true ∨ ∃ j : Fin 3, i < j ∧ reach C U j = true ∧ wire C j i (pick C U j) = true := by
  fin_cases i
  · change reach0 C U = true at hi
    simp only [reach0,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with ((t | p) | q)
    · exact Or.inl t
    · exact Or.inr ⟨2,by decide,p.1,p.2⟩
    · exact Or.inr ⟨1,by decide,q.1,q.2⟩
  · change reach1 C U = true at hi
    simp only [reach1,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with t | p
    · exact Or.inl t
    · exact Or.inr ⟨2,by decide,p.1,p.2⟩
  · exact Or.inl hi

theorem reach_off (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 3) (hi : reach C U i = true) : sim C U 3 i = false := by
  induction k : 3 - i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases fromParent C U i hi with tap | ⟨j,lt,rj,w⟩
    · have yes : eval3 C U = true := decide_eq_true ⟨i,tap,ht⟩
      simp [off] at yes
    · have oj := ih (3-j.val) (by omega) j rj rfl
      have os := chosen_off C small U j oj
      have pos : raw C U j (pick C U j) = true := decide_eq_true (Or.inr ⟨i,w,ht⟩)
      simp [os] at pos

def selected (C : AndCountCircuit 8) (U : Finset V) (i : Fin 3) (s : Bool) : Bool :=
  reach C U i && (pick C U i == s)

theorem noSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 3) (s : Bool) (v : V) (mem : v ∈ U)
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

theorem someSelectedVar (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V)
    (off : eval3 C U = false) (v : V) (on : eval3 C (insert v U) = true) :
    ∃ i : Fin 3, ∃ s : Bool, selected C U i s = true ∧ bare C i s v = true := by
  by_contra! none
  have preserve (i : Fin 3) (hr : reach C U i = true) : sim C (insert v U) 3 i = false := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin 3 → Fin 3 → Prop)).induction) with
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

end PEqualNP.Outside.L_meta_137723.Graph

namespace PEqualNP.Outside.L_meta_137723.Graph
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
    (s : Bool) (p : Fin 3 → Bool) :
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

theorem swap_raw (C : AndCountCircuit 8) (f : Nat → Bool) (U : Finset V) (i : Fin 3) (s : Bool) :
    raw (swap C f) U i s = raw C U i (flipSide f i s) := by
  simp only [raw,swap_sim,swap_side]

def orientBy (C : AndCountCircuit 8) (U : Finset V) (i : Nat) :=
  if h : i < 3 then pick C U ⟨i,h⟩ else false

theorem firstLeft (C : AndCountCircuit 8) (small : C.size ≤ 3) (U : Finset V)
    (off : eval3 C U = false) (i : Fin 3) :
    selected (swap C (orientBy C U)) U i true = false := by
  let D := swap C (orientBy C U)
  change selected D U i true = false
  by_cases hr : reach D U i = true
  · have hh : sim D U 3 i = false :=
      reach_off D small U (by simpa [D,swap_eval3] using off) i hr
    have hs : sim C U 3 i = false := by simpa [D,swap_sim] using hh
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
end PEqualNP.Outside.L_meta_137723.Graph

namespace PEqualNP.Outside.L_meta_137723.Certificate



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

end PEqualNP.Outside.L_meta_137723.Certificate

namespace PEqualNP.Outside.L_meta_137723.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [135,128]]
def block1 : List (List Nat) := [[135,98], [134,129,99], [137,130], [139,118], [139,102], [138,119,103], [141,120], [133,110,134,136,138,140], [132,111], [132,135], [132,139], [133,142,144], [132,143], [145], [119,67], [129,35]]
def block2 : List (List Nat) := [[143,3], [119,69], [129,37], [143,5], [119,71], [129,39], [143,7], [147,118], [147,72], [149,120], [151,128], [151,40], [153,130], [155,142], [157,144], [146,148,150,152,154,156]]
def block3 : List (List Nat) := [[171,118], [171,76], [173,120], [175,128], [175,44], [177,130], [179,142], [179,12], [181,144], [170,172,174,176,178,180], [195,118], [195,80], [197,120], [199,128], [199,48], [201,130]]
def block4 : List (List Nat) := [[203,142], [203,16], [205,144], [194,196,198,200,202,204], [207,114], [206,115], [207,208,210], [206,209], [206,211], [209,211], [215,208], [215,104], [214,209,105], [217,210], [217,108], [216,211,109]]
def block5 : List (List Nat) := [[213,112,214,216], [212,113], [212,215], [212,217], [213,218,220], [212,219], [212,221], [219,221], [225,98], [224,219,99], [227,220], [226,221,101], [229,102], [231,210], [230,211,107], [223,110,224,226,228,230]]
def block6 : List (List Nat) := [[222,225], [222,227], [222,231], [223,232,234], [222,233], [222,235], [233,235], [211,83], [219,35], [221,51], [233,3], [235,19], [237,208], [237,68], [239,210], [239,84]]
def block7 : List (List Nat) := [[241,218], [241,36], [243,220], [245,232], [245,4], [247,234], [247,20], [236,238,240,242,244,246], [211,87], [219,39], [221,55], [233,7], [235,23], [261,208], [263,90], [265,218]]
def block8 : List (List Nat) := [[267,220], [269,232], [271,234], [260,262,264,266,268,270], [209,77], [211,93], [219,45], [221,61], [233,13], [235,29], [285,208], [285,80], [287,210], [287,96], [289,218], [289,48]]
def block9 : List (List Nat) := [[291,220], [291,64], [293,232], [295,234], [295,32], [284,286,288,290,292,294], [297,114], [296,115], [297,298,300], [296,299], [296,301], [305,298], [305,104], [307,108], [303,112,304,306], [302,309]]
def block10 : List (List Nat) := [[302,311], [315,308], [315,98], [314,309,99], [317,310], [317,100], [316,311,101], [319,102], [321,300], [321,106], [320,301,107], [313,110,314,316,318,320], [312,315], [312,317], [312,321], [313,322,324]]
def block11 : List (List Nat) := [[312,323], [312,325], [301,83], [309,35], [311,51], [323,3], [325,19], [339,298], [339,70], [341,300], [341,86], [343,308], [343,38], [345,310], [345,54], [347,322]]
def block12 : List (List Nat) := [[347,6], [349,324], [349,22], [338,340,342,344,346,348], [301,91], [299,77], [309,45], [311,61], [323,13], [375,298], [377,96], [379,308], [379,48], [381,310], [381,64], [383,322]]
def block13 : List (List Nat) := [[385,324], [374,376,378,380,382,384], [387,114], [386,115], [387,388,390], [386,389], [386,391], [395,388], [395,104], [397,390], [397,108], [393,112,394,396], [392,399], [392,401], [405,398], [405,98]]
def block14 : List (List Nat) := [[407,400], [407,100], [409,388], [409,102], [411,390], [411,106], [403,110,404,406,408,410], [402,413], [402,415], [417,388], [417,66], [419,390], [419,82], [421,398], [421,34], [423,400]]
def block15 : List (List Nat) := [[423,50], [425,412], [425,2], [427,414], [427,18], [416,418,420,422,424,426], [391,85], [399,37], [415,21], [389,73], [391,89], [399,41], [401,57], [465,388], [467,390], [469,398]]
def block16 : List (List Nat) := [[471,64], [473,412], [475,414], [464,466,468,470,472,474], [477,114], [476,115], [477,478,480], [476,479], [476,481], [479,481], [485,478], [485,104], [484,479,105], [487,480], [487,108], [486,481,109]]
def block17 : List (List Nat) := [[483,112,484,486], [482,113], [482,485], [482,487], [483,488,490], [482,489], [482,491], [489,491], [495,98], [494,489,99], [497,490], [496,491,101], [499,102], [498,479,103], [501,480], [500,481,107]]
def block18 : List (List Nat) := [[493,110,494,496,498,500], [492,111], [492,495], [492,497], [492,499], [492,501], [493,502,504], [492,505], [481,83], [489,35], [491,51], [503,3], [505,19], [507,478], [507,68], [509,480]]
def block19 : List (List Nat) := [[509,84], [511,488], [511,36], [513,490], [515,502], [515,4], [517,504], [506,508,510,512,514,516], [481,87], [489,39], [491,55], [503,7], [505,23], [519,478], [521,88], [523,488]]
def block20 : List (List Nat) := [[523,40], [522,489,41], [525,490], [525,56], [527,502], [529,504], [518,520,522,524,526,528], [531,478], [533,480], [533,90], [535,488], [537,490], [539,502], [541,504], [530,532,534,536,538,540], [543,478]]
def block21 : List (List Nat) := [[543,76], [545,480], [545,92], [547,488], [547,44], [549,490], [549,60], [551,502], [551,12], [553,504], [553,28], [542,544,546,548,550,552], [479,81], [481,97], [489,49], [491,65]]
def block22 : List (List Nat) := [[503,17], [505,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22
def keys_0 : List Nat := [
1400803265062372504,
1269001470113587399,
1213084016016739371,
1507960435744662881,
1170154169703649300,
1381565018484546567,
1560820709916199948,
1556390737053247657,
1543761672403985712,
1238678292349037606,
1451333733328178539,
1681032394284830056,
1338978879334908374,
1292815825519111478,
1492014435250939958,
1358115857653490780,
1374081808095963435,
1247571983041985989,
1331100992211642840,
1266931043460593724,
1566244535295762586,
1572161286831461746,
1272385816020205632,
1287000414050488391,
1186995405415661647,
1493261344823295263,
1606908091764513018,
1264821170871865464,
1593579484519458192,
1342343378439117193,
1401759940802018360,
1172089341291443210,
1277035482100840483,
1465062116382096769,
1426774921483498860,
1687970490717869278,
1497928664333160648,
1349306566450527644,
1481998982707349788,
1496324606524615688,
1159694703924466692,
1472007792604164268,
1581184986284156325,
1397295719718972797,
1367194648626394303,
1333415282727879806,
1438242770691222614,
1262607062759817644,
1263746970519136687,
1184522669266485318,
1510071615876458544,
1261112691934741639,
1619123433905444883,
1625135815080701344,
1466324329110603165,
1209452021144604884,
1254453789613758694,
1191317641526100108,
1456081145271724077]

def keys : List Nat := keys_0

def proof_0 : List Nat := [
1539238391802148189,
1540364291708943473,
1541490191615800630,
1542626930946393438,
1543752830853211492,
1544878730760103265,
1153119608008517655,
1503462494635734365,
1197218769748885641,
1153146022082580674,
1285906337919870305,
1317448407846131712,
1553742039108180116,
1168684297673348249,
1168684323456784529,
1168684272015744145,
1339821049266938001,
1339821100707980409,
1156320132854032505,
1192491968330073088,
1206037835662004429,
1417865390059636217,
1168151066176417153,
1194803048354024591,
1258051562638440627,
1390826313493813737,
1222946189850354199,
1196992271802978479,
1237493921632771266,
1202588804997750864,
1391737791631701471,
1421409108345730579,
1199413511403389224,
1465210553553371233,
1466511246047300117,
1207374912975785024,
1156765418105723358,
1394080727331539968,
1417865389933594659,
1186921748993422721,
1561842137215250755,
1321936415744892283,
1160928310485588084,
1188352219339086241,
1424724086219646035,
1156717279033955705,
1753296694195630130,
1693754878562664746,
1487577071518790896,
1239742541094570175,
1275644598118534570,
1565230736442904875,
1222064295503943941,
1566385245137188165,
1186994665821375759,
1153247215963095363,
1154377514842382452,
1428867295259714678,
1568474392096151635,
1163513108072767751,
1276825473604654421,
1205006867536862429,
1572132307501174105,
1239923891583854810,
1152925258428623396,
1719279438430463023,
1575394875092278383,
1692465566871309591,
1207375401066136766,
1703557514095264901,
1174782521048946764,
1167757238622752168,
1468777206157186191,
1222918638729732173,
1209778494311052416]

def proof_1 : List Nat := [
1394428254754973735,
1259311400129398819,
1183704580308923909,
1171291078124510711,
1159752840217898331,
1161360422061748291,
1306136484448927137,
1398463361547677152,
1157889103867422115,
1215186897532357976,
1156765418105842045,
1192467760845707264,
1201492444929102029,
1468777206157186251,
1222918638729732173,
1399624827796572288,
1196954869960976509,
1248675936960914630,
1628427426281357800,
1542949439407565144,
1166505977284930560,
1158924842826734931,
1428857150641500578,
1326829569195497855,
1343362555846984704,
1153086573207618707,
1470851026675590259,
1575564118571841935,
1579025546612171221,
1152925245543709068,
1626927602216391702,
1685889250233750589,
1327580179749839988,
1543626711317531685,
1705031883316178112,
1210417225792554072,
1629180834202738046,
1538225688063105407,
1239922892070832279,
1350105904560780672,
1287282261595916311,
1168684106889101715,
1181215255727977617,
1165756289703241867,
1210464466403078215,
1209598048002406535,
1349205231727071271,
1401070450666115477,
1706170880438240556,
1513555258839026803,
1316192384265318784,
1356733788566271011,
1309449222274300941,
1268917909016662016,
1277917796145456301,
1516620352104639531,
1214940627369065708,
1541383770133861551,
1377065884939869360,
1344349985884519486,
1692276020142489675,
1575395069375327341,
1577650866779948073,
1607955897402158273,
1590196284871201044,
1174685781617631361,
1735115652826398723,
1719279219346052157,
1543626711317875847,
1539116207579372594,
1724983475964476550,
1596546374650910729,
1690347938976891224,
1193679338717842451,
1388789889164662981]

def proof_2 : List Nat := [
1183704580308923933,
1201492445287893495,
1171291077772088523,
1222946189827510619,
1237550939496291503,
1276171307846770768,
1430420699368083755,
1163641971775916565,
1285027831491022165,
1729828797441648679,
1152925357615606168,
1302685037473448974,
1719278989571374099,
1264442809798626439,
1724983545935953030,
1592333720488405147,
1156320527887250603,
1193679338869897216,
1206391883758065861,
1262680443418908153,
1591253975484627445,
1594621034417756473,
1418076531725649217,
1189208776344909185,
1181215255727977767,
1184702960713812107,
1213916952099073317,
1165436147149570524,
1166545581176325191,
1595850054540880211,
1597090238190308843,
1597711367532493144,
1241189387783465061,
1222946189827404067,
1237550939496291503,
1224379912132010064,
1207548768756544721,
1199669704924404192,
1390802007624995937,
1285831638705534440,
1298162596242803852,
1193679338874210461,
1168164154015509701,
1186921749006126223,
1206196207369601347,
1599385988206999033,
1323059261074601374,
1322133353177218165,
1476583847477076087,
1344486298757660971,
1428240459090674883,
1196996669809586515,
1209269439850258630,
1238867041265451047,
1205315468487823907,
1298434599373909302,
1542949522843872604,
1250213993288634368,
1195748636069224503,
1405585980642043939,
1156752327113535888,
1229699340932516864,
1180003668295945267,
1159806647615357273,
1166510381062954051,
1169831044753447251,
1201492445168259499,
1431400329650403531,
1237577344960514177,
1188352219342221392,
1163515307821647955,
1155549342132606293,
1298603676390305826,
1630771585279649084,
1268917931590287492]

def proof_3 : List Nat := [
1622429534288936034,
1192369927796931603,
1507711269193485364,
1245254436762585093,
1282940120648167823,
1192487445564755356,
1172219047351193805,
1154174948008289413,
1160027753591892086,
1311070917518957635,
1174781020280470547,
1230035781824851055,
1227613958445206579,
1371901416481797142,
1352756748113483064,
1604756080046554609,
1237577344960514177,
1188352219342221392,
1288490197502230611,
1155518657812501825,
1540674355384961058,
1152925245648498817,
1302685037473448974,
1406444803071286323,
1194664915602803750,
1539116209698751645,
1410949506477992985,
1232872747224339521,
1633697278051306508,
1415329969385940084,
1543626711317599373,
1209220163560708320,
1390654847642064905,
1422167973974740059,
1430003072487365812,
1544876944129240259,
1316192384265384055,
1309449222274300941,
1228363641509747738,
1419892897592280071,
1631556966867291276,
1415329995188976659,
1192369822597633165,
1626927823347354676,
1502001423052932274,
1401844394884126744,
1426580296990891011,
1390660195843475461,
1430003081076259982,
1434611137416232117,
1153460385882801495,
1493387519983931564,
1696824946871215221,
1478483022623912133,
1176565406303898972,
1432361324164189315,
1159806647615357419,
1166510381062954051,
1169831044753447251,
1201492445168259499,
1609292514931538123,
1196966886209833089,
1237501546213774530,
1433797294835211344,
1173278996184482097,
1434771424885612631,
1406589882003886423,
1156635865392405806,
1333527290067490215,
1258160331308403174,
1616918847927965161,
1383769624123801603,
1719279038933177380,
1721579046579826977,
1710518473959388229]

def proof_4 : List Nat := [
1504415928737625297,
1313940061791169784,
1283526043077055505,
1512191437651957761,
1688909681649585158,
1631556966867291276,
1381527043663051795,
1350022371786017829,
1243076143086766119,
1489685937888768040,
1753297150261349588,
1273498436908898517,
1514467766005375187,
1626927670975564893,
1508815179944881271,
1611223572995426307,
1316192384265384051,
1631556966867291276,
1277917427812940813,
1719278993839103027,
1285778917680483463,
1268917854261023809,
1512191774787366042,
1545052981996006648,
1721579370827503682,
1708066580205985986,
1194664601420551265,
1728403797916552230,
1724983449241424898,
1593336900209430745,
1514467766225185888,
1209220137890519045,
1156752445841660194,
1192491968330073088,
1167697962911961293,
1283749140994591887,
1611632274283049385,
1322232239052971123,
1343628737762261111,
1480772964932873363,
1196996669891373473,
1281327033888186566,
1282937723835947130,
1159081116289730672,
1229537677588649382,
1694791848025368984,
1152925166184219166,
1250895172984730703,
1476118653741388809,
1415330441928891419,
1543626711317648412,
1540235839163372633,
1493190724597110830,
1480644468175762522,
1396250546909851845,
1702454345397143711,
1203676113537296437,
1483968550583698550,
1184561302497435681,
1694791848025171049,
1156670960024470046,
1173787022764096512,
1218330396212601943,
1228962748985011487,
1171291077891617001,
1292604656314638683,
1313985757279608290,
1180544617345597731,
1290657330626688345,
1395223213153200344,
1185814551674838235,
1309678911802737958,
1270622060801009189,
1475252377478507819,
1316192384265380124]

def proof_5 : List Nat := [
1313939916819165410,
1415329969385640977,
1702811502292276252,
1609362918837992730,
1479464799530419318,
1316379537543631024,
1316192384265079936,
1320823695950875669,
1356733788566271011,
1309449222274300941,
1268917909016662016,
1534614843413652653,
1688909455141767460,
1277917716869968098,
1415330416474709019,
1381526631263540252,
1377065908333366309,
1317448158655200318,
1280259427314894887,
1243076038143112294,
1591219937638166568,
1699307539834305580,
1764339449162155257,
1473880459317878173,
1262178971544668217,
1545061535366784415,
1721579275328444482,
1748980191740599328,
1413282801433939129,
1742096351372619006,
1705073214900154785,
1611625730972992932,
1477212997569252495,
1440356068507093166,
1168684106644957207,
1279186261156955281,
1239756691190408705,
1168120197971866661,
1153074363706131599,
1347815466229302388,
1289713011158746521,
1408954025321468141,
1305523942650310034,
1300683924394020355,
1234541627753736347,
1259001422543880439,
1361755121273360901,
1262580502766910691,
1351607799909672437,
1199513493556002916,
1370463376768036961,
1208406222563484059,
1265592075574898207,
1301771342377686254,
1469401718055894166,
1490164896788191272,
1239028012404475403,
1282939271363245479,
1196886714146095107,
1285778917680307210,
1179097941940444171,
1543626711317705794,
1540235836762709010,
1480644376796387352,
1764339551027297340,
1771138718223139881,
1773414939188475960,
1388304169005458499,
1389423463296707693,
1257717373072622893,
1766625166055555369,
1398425989663641746,
1767699186030519400,
1282939271574364342,
1296035231960137731]

def proof_6 : List Nat := [
1539116209698635921,
1232872619323281408,
1545933164826151948,
1250894960316976158,
1213746857227146249,
1699161594694693978,
1313939706186164338,
1208161486525090853,
1345494452264010870,
1399582692036753431,
1397377145808049205,
1700267322271554816,
1388517275720589510,
1705141783674178682,
1177831061866941555,
1253510396765273269,
1164223438450214437,
1154174947990554967,
1216344646791212150,
1228962748985011406,
1194737045588701417,
1199464948840822963,
1218319376545017953,
1157800047932392735,
1406308383369247064,
1630623106975492398,
1332470745752744425,
1282520012578498023,
1373712448480285820,
1198042280626533680,
1244167923931569323,
1441386133946719451,
1217411235492136151,
1189052641341109458,
1190108200684306666,
1156426174568702504,
1172219047296645120,
1211609193085193349,
1303832857251587171,
1154174948008289791,
1226654112375924854,
1183442868815161413,
1279569210480139767,
1306595208403005953,
1638751814978812413,
1156426164951153145,
1250287934470371328,
1172219047506370615,
1211609193085193349,
1164223438646271075,
1154174948008289623,
1165657253126105206,
1186820568359383111,
1173740786633687363,
1227613533157467223,
1371901416481797142,
1352756748113483064,
1288140732119482865,
1546335667751121217,
1213879543794764915,
1202986719110281692,
1252539734431009873,
1172219047449869377,
1211609193085193349,
1329728554919910499,
1154174948008289521,
1226455848095606902,
1228478864805717061,
1183590334145261801,
1272623184841083383,
1234329554362899691,
1230853924872814839,
1350500635878094317,
1288381443781849189,
1318691726884599914]

def proof_7 : List Nat := [
1219666289851732255,
1282876327470390492,
1356733732708417539,
1277917427812940813,
1719278993839103027,
1482841213889977455,
1543626711317531685,
1384918582622122038,
1268917858561284097,
1297196367943650316,
1539116274125151282,
1226202281979118770,
1480715666807301303,
1694811782776392780,
1244168288872203397,
1535732246169023651,
1476216632800008201,
1239685290064583860,
1348853960447011880,
1478402470430421130,
1185688301915641885,
1407574489046415555,
1220628567452848161,
1316192384265407649,
1356733737125180545,
1296035249154896931,
1719279094814882829,
1302685101929450533,
1304974658871913603,
1605783298915810323,
1690185892677930417,
1692465182429023453,
1593393977194153150,
1345783675147668649,
1766683771975961770,
1321952067773162930,
1297221623278123031,
1290406689266249866,
1703557163031563316,
1768872751581479027,
1400678194330423442,
1407577259359965360,
1774454775632925835,
1175554981638678654,
1499052166754599337,
1179346376909353171,
1692293843222790692,
1476118653741595697,
1417625124815234119,
1257717281907317792,
1766625220856340602,
1398426271978049659,
1167675899543527452,
1646102539416407222,
1283002901506163177,
1178158616611410944,
1200339044261691573,
1377091145516030075,
1222851652318601611,
1188357839306944687,
1221957689449390163,
1272291155302693907,
1160876477935329515,
1216232613640996257,
1225509263002137806,
1286312211325650993,
1156418086243407137,
1496564086794928178,
1444965188128271752,
1498835887940873606,
1297265452532273363,
1198198509829946581,
1265707233309888683,
1380357964231120116,
1153379359296725195]

def proof_8 : List Nat := [
1604743147178861588,
1648323415687730484,
1153048474943980672,
1285778917680090133,
1517763000204856326,
1246405740238752829,
1771138831118404616,
1280259770273623082,
1271254763229541478,
1275820940650323103,
1703719029801627835,
1224979687079904476,
1241271861964298289,
1208624037630112035,
1233176020208625183,
1189208801254920697,
1498675115633802535,
1294258312997574765,
1184570002225788391,
1212608608433490152,
1190125767106851034,
1407641191008360994,
1316192384386848897,
1230680325371237453,
1413202551953929337,
1157712326025269348,
1302685037671709111,
1277917429996071961,
1410949502210251802,
1546389916266759346,
1204054314331524586,
1227700406049633604,
1272875015386242070,
1253398253306675435,
1159806647615357477,
1199174693975759939,
1218684403668021345,
1195846911571051807,
1156763204044458019,
1219599286192420914,
1296141849436698867,
1232272632889556177,
1239089217489083677,
1332544357130130979,
1333078782744077799,
1184685628052319341,
1379544076593004837,
1720902249115376859,
1502167118388431872,
1237453105450507405,
1197050567047839939,
1451441156759232714,
1436064514683757047,
1437197412144047599,
1654095874071391331,
1282939129571895435,
1193679338851124224,
1154174948400545989,
1214277717400290422,
1259311425480886748,
1207524498087541253,
1507794460645306846,
1260413151677313513,
1511491278617060866,
1376007133330734084,
1196966964597140605,
1401999459387295942,
1175439630884373993,
1164223510408608169,
1173650599509587287,
1162019996970263639,
1165764907517352355,
1276831064491307079,
1157890201235775539,
1191556161810208090]

def proof_9 : List Nat := [
1235455492413733894,
1246627499575799951,
1230754852008672491,
1174466462030625261,
1361763947370507375,
1261117018005858531,
1287254443063173227,
1264734308410712379,
1479745323581590760,
1692293531257242912,
1476118653741595697,
1485097703786654803,
1772203050817594452,
1513327135522267164,
1770297800585753811,
1401999827566329975,
1478436372737199182,
1192430624231693429,
1536863361879675906,
1262179458641001532,
1624682450820299834,
1232872940378328070,
1257717281907362828,
1766625220856340602,
1203676294988124283,
1633697278147988662,
1503136902465099781,
1515479238315435054,
1415374944329537570,
1774454851703970908,
1416417297354233885,
1705141849247120489,
1356733717683372147,
1285778917680391188,
1426580290695165161,
1192430624231693429,
1250895105450480642,
1699161594694816777,
1771138859904617503,
1230680514192542726,
1534614843413476473,
1291453560606898232,
1700267323331560549,
1395210002998862951,
1397422361072061760,
1239685295507718201,
1424549438831160521,
1158773258000189463,
1543646419017014345,
1175732342208321636,
1210403318878492718,
1657330614626856128,
1287506500060161235,
1240984937890336768,
1284969679320842531,
1155211887545165863,
1163150281113004453,
1208624037630112085,
1188140023934920223,
1160876478115618899,
1296283540177038753,
1231854688548240593,
1315586688144195869,
1244359147726719088,
1169831143612274733,
1214900978728310187,
1171316338796312887,
1274533207246670146,
1190398389082222825,
1188981199928849960,
1705141849583363306,
1316192840623063155,
1246405647890734098,
1771138784978963464,
1228363522137772032]

def proof_10 : List Nat := [
1534614843413660679,
1626927606409497693,
1408601076557765642,
1390979104067800123,
1175732237132602548,
1403086134576392264,
1209220251608591552,
1542487640910388279,
1302685037536221218,
1277917429996071961,
1410949502210251802,
1396348364812158130,
1770297800645525900,
1631451095929716855,
1692293896837618706,
1476118653741595697,
1228363845341367327,
1534614843413660679,
1473880043811980415,
1392879507526081799,
1478402472708107465,
1633697278147726414,
1270234320983171275,
1297083003274653799,
1539116205390994482,
1209220251608585218,
1542487640910388279,
1167782510246299664,
1482841555365766252,
1184561366918799393,
1396359221336057888,
1176565530791216240,
1173347147594092675,
1162019996970263639,
1165764907517352355,
1383791555641356359,
1297416050017679572,
1269003759412841686,
1209357282662520956,
1155550447683016743,
1191670499124449701,
1235567601797577734,
1246627499575799951,
1172504113243536619,
1181611135832553605,
1361335053706120331,
1211581577903047907,
1347819939420102755,
1370667877263391129,
1497633930989432219,
1153052872989443184,
1250894782081928213,
1534614843413582857,
1353357108906736702,
1271254397033247846,
1543646483428940873,
1540235796156865786,
1705141812653776097,
1631451091731218547,
1771138784978719766,
1228363522137772032,
1534614843413660679,
1250894676864743480,
1703980605929589768,
1701410100295011404,
1498789497003951241,
1390981398509532422,
1345494451886440505,
1426580296990684481,
1290406679495705027,
1539116432065858598,
1175732424884220019,
1394147105042440390,
1628056990754712768,
1203676114547075125]

def proof_11 : List Nat := [
1541407738052271159,
1312840344827774999,
1696865460094507042,
1267887648366779878,
1485177536949403773,
1626175956234499525,
1254719810139446620,
1156678561662351415,
1425708366396883367,
1287216164369466594,
1185843240980597760,
1662083379507568932,
1287286745908880840,
1176782045310913536,
1336532297554350211,
1160876477880806685,
1258002943344389537,
1225509263006356515,
1164643400746855473,
1206057766554294615,
1170032146469105683,
1235268374938006955,
1200343601464248327,
1219599286192772224,
1331045075113818355,
1163515307821786195,
1156677441064801621,
1402247920213866546,
1287286344051419562,
1160876478121922560,
1254625243623861665,
1179999295798195255,
1338034186195435865,
1162024525742897362,
1157886904844166563,
1341285623350167894,
1394055715678800330,
1356733577218519152,
1387171590567132307,
1399714668786963584,
1353357287195061288,
1414161082450481181,
1280148318074251371,
1175656145404071039,
1159806647615357353,
1326386026793409603,
1216344646791212539,
1415820353124489422,
1366276384952360285,
1237453105807802855,
1509244026280381635,
1509956167499077119,
1377212195927293413,
1281409457528707467,
1197024082289313921,
1451441156759232714,
1191768494890362359,
1206393055561743707,
1456258087153578003,
1668903703808517415,
1162024525742897362,
1363896014071670179,
1291644818770106764,
1395028757623919828,
1158928147808258087,
1204767879484936614,
1279257827440909622,
1153461389812594976,
1417625124815234119,
1768872841785416736,
1391837997350061144,
1771193617642222753,
1257717281907230884,
1481716748515570758,
1166533707696740385]

def proof_12 : List Nat := [
1153048323684775019,
1356733717683807252,
1633697277968453677,
1431098198874675266,
1629180518568798282,
1285778917680449660,
1230680514192542726,
1246405502985024633,
1624682876052276265,
1594498052043078714,
1191204728135389189,
1298204609464014283,
1350022468428088477,
1293771264587066410,
1274656246350715029,
1598983900727827656,
1422348124348094723,
1392796719861953996,
1414285547265052772,
1387171371463953530,
1344349860281896170,
1472992120675777576,
1358961715075129888,
1313996754604077545,
1250942039813755171,
1190397290642287905,
1273406087806087718,
1300437482268357797,
1210417692858033172,
1283526411474607107,
1622429534288730113,
1177764381482760248,
1721579275328753709,
1485097426787257405,
1694986693162607700,
1691154959746761861,
1297082959190419605,
1626927602031948963,
1390660195843475461,
1239685290064641171,
1408601076599913701,
1401977877196688443,
1334658703525268961,
1251115834937584701,
1220850442237397281,
1218330396424455647,
1339155693284916511,
1156355352948713821,
1359340544898193831,
1313996754604077545,
1159806647615357219,
1166510381062954051,
1231836837712100691,
1169831143610073373,
1340984175032800683,
1171316338794344757,
1274533207246670146,
1190398389082222825,
1188981199928849960,
1282929096621401322,
1169151417356669952,
1188199344938961041,
1236622004878057555,
1250213993288634858,
1154174948224294967,
1165764907517352054,
1337801582706700359,
1200343549678519513,
1164219027425380480,
1158931439900690775,
1169816637124133290,
1364747995966576658,
1206097274825978359,
1230853924702930425,
1174462091813217773]

def proof_13 : List Nat := [
1182745861901444207,
1261119144010502247,
1328908364346919019,
1192837181867155773,
1300437482268225747,
1283526411474675786,
1298204609464096769,
1397377156436415541,
1516724730636769429,
1168684227287338203,
1173446177812692113,
1236622004796269655,
1153300861945993706,
1166510380749423732,
1157802247501077843,
1411885117095297370,
1275071950908106040,
1295327026329175273,
1262255861908137183,
1182442612797392373,
1490802715351154791,
1328914962490427491,
1390842733348904253,
1515928588526931425,
1188357839306944733,
1230021538866012243,
1153451602798971955,
1160876477799990388,
1159013900721012129,
1212835339553488298,
1315289817404295381,
1192838309073775078,
1216170934617099745,
1224081958581375182,
1163150280786747469,
1250287737115940181,
1154174948224294967,
1196078448468044918,
1346768770014813313,
1194960236664872279,
1694705937582950542,
1356734033362419827,
1629180518568798282,
1228363522137772032,
1419892897592280071,
1624682450820216888,
1426580296990684482,
1387171614166306116,
1192838358393500735,
1173204653024121858,
1431098181922565203,
1427751171707356420,
1353357226048404542,
1402214275507827819,
1631451095929716851,
1399744862486590625,
1285778917680251991,
1694706376867555402,
1297083003324308669,
1688909685939276838,
1473982285472036912,
1210417541555979397,
1768872841785547779,
1228363708043953240,
1623553384475165703,
1515478954851789047,
1167782730493073442,
1387171665711178860,
1239685381302557788,
1189246653535918109,
1518931875828637729,
1300437482268019923,
1417599784469021710,
1704693949522890752,
1701443083623172220]

def proof_14 : List Nat := [
1196886714038216853,
1214940932392442890,
1534614843413586968,
1542487636576394393,
1504455169694566416,
1415375470446394441,
1404136251725059089,
1277917429996071961,
1268918030614119601,
1273672179223989300,
1510003637243673698,
1282643336107459704,
1207493786918246400,
1302979728135729630,
1676691521327409697,
1206097274600439210,
1519447094764536313,
1458269139284151507,
1633067483308031518,
1631451095929716851,
1426580290794570766,
1285778917680188507,
1694706376867555402,
1297083003324308669,
1546042443560946726,
1228363849631059012,
1542754900576207879,
1390660114266015752,
1430055857634294857,
1309449330779886609,
1403085807898729523,
1410949502210251802,
1153048170898621618,
1285778917680090133,
1694706376867555402,
1297083003324308669,
1426580296990684486,
1417599261523487186,
1521253767155240261,
1682608056450416847,
1522382824004386933,
1523552704376340957,
1524711589632016771,
1459480863290949929,
1460806973224124625,
1387624578790981843,
1525759426636546167,
1526958280708981215,
1528055593313501665,
1529216580956717445,
1687969567333155207,
1689165739348459819,
1718440236437995821,
1699501054099456237,
1704689649470931229,
1720664453910888663,
1701391116736135407,
1703648414107959583,
1710422505246687449,
1708509256161951883,
1714931503579791507,
1530338894438989949,
1709449338603700395,
1700295904302465219,
1532404163951985183,
1698377643188027899,
1531370625170407969,
1692377610383786493,
1690296136089207201,
1691623246623932811,
1693638653586178445,
1534841686744629667,
1533744275503710547,
1694721576051671381,
1600429758809637290]

def proof_15 : List Nat := [
1631451403500260373,
1345818919443008992,
1537225552511366480,
1279228323967618387,
1297083003273695378,
1192369822597422130,
1626928113233779722,
1401866383988791301,
1398426485693668407,
1203676611803964462,
1312840164459068554,
1733109608921175242,
1544739624385342498,
1461496168099340382,
1535744423526137874,
1695696538784760043,
1462611068812525893,
1717049054596170233,
1702440076669092087,
1705773795924508967,
1706914086268174685,
1696835056232825349,
1536946274344895017,
1767069711749611741,
1476590823585117669,
1395528978790653416,
1534974673968827413,
1724123839681885675,
1391837743891879404,
1279163402128174351,
1290392861603791984,
1196960381317652565,
1728404059865519181,
1159714839446513668,
1153189226222180487,
1153062609376998741,
1320823685595165825,
1374763578571306019,
1307511889729828150,
1377065908333700371,
1380396332237331952,
1301883357394778243,
1708066143423945993,
1297412725698708793,
1297412725787838541,
1195126258692247666,
1290828850150237341,
1722753437790238195,
1431569896218558708,
1422565997649573366,
1279577547768065124,
1428197435003891858,
1392169737481876621,
1152936349143364949,
1152971530350862844,
1153114467908938237,
1153117767577155070,
1356733760962477567,
1730704419643197463,
1288205]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_137723.Certificate

namespace PEqualNP.Outside.L_meta_137723.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137723.Certificate

def row (j : Fin 5) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[7,37,49,74,133] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) := C.size ≤ 3 ∧ ∀ j : Fin 5,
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
set_option maxHeartbeats 3000000 in
theorem fact0 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((tap C 2) == true) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact1 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((tap C 2) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact2 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((selected C U 2 false) == true) || (((selected C U 2 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact3 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact4 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((tap C 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == true) || false)))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact5 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact6 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact7 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact8 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact9 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact13 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact14 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact15 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact16 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact17 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

theorem fact18 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all

set_option maxHeartbeats 3000000 in
theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact24 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact25 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact26 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact27 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact28 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact29 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact30 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (wire C 1 0 false) else (wire C 1 0 true))) else (if n < 52 then (wire C 2 0 false) else (if n < 53 then (wire C 2 1 false) else (wire C 2 0 true)))) else (if n < 57 then (if n < 55 then (wire C 2 1 true) else (if n < 56 then (tap C 0) else (tap C 1))) else (if n < 58 then (tap C 2) else (if n < 59 then (reach C (row 0) 2) else (selected C (row 0) 2 false))))) else (if n < 66 then (if n < 63 then (if n < 61 then (selected C (row 0) 2 true) else (if n < 62 then (reach C (row 0) 1) else ((selected C (row 0) 2 false) && (wire C 2 1 false)))) else (if n < 64 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else (if n < 65 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true)))) else (if n < 69 then (if n < 67 then (reach C (row 0) 0) else (if n < 68 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 70 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 71 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else (selected C (row 0) 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 3)) else ((selected C (row 0) 2 true) && (bare C 2 true 3)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 3)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 3)) else ((selected C (row 0) 0 false) && (bare C 0 false 3))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 3)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 104 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 106 then (selected C (row 1) 2 true) else (if n < 107 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 110 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 112 then (reach C (row 1) 0) else (if n < 113 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 116 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 118 then (selected C (row 1) 0 true) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 1)) else ((selected C (row 1) 2 true) && (bare C 2 true 1)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 1)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 1)) else ((selected C (row 1) 0 false) && (bare C 0 false 1)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 1)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 3)) else ((selected C (row 1) 2 true) && (bare C 2 true 3))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 3)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 3)) else ((selected C (row 1) 0 false) && (bare C 0 false 3)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 3)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 4)) else ((selected C (row 1) 2 true) && (bare C 2 true 4)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 4)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 4)) else ((selected C (row 1) 0 false) && (bare C 0 false 4)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 4)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 149 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 2 true) else (if n < 152 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 154 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 155 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 2) 0) else (if n < 158 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 160 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 161 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 0 true) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 2)) else ((selected C (row 2) 2 true) && (bare C 2 true 2)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 2)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 2)) else ((selected C (row 2) 0 false) && (bare C 0 false 2))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 2)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 194 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 196 then (selected C (row 3) 2 true) else (if n < 197 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 200 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 202 then (reach C (row 3) 0) else (if n < 203 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 206 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 208 then (selected C (row 3) 0 true) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 239 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 2 true) else (if n < 242 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 244 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 245 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 249 then (if n < 247 then (reach C (row 4) 0) else (if n < 248 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 250 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 251 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 0 true) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 273 then (if n < 268 then (if n < 266 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else ((selected C (row 4) 2 false) && (bare C 2 false 4))) else (if n < 267 then ((selected C (row 4) 2 true) && (bare C 2 true 4)) else ((selected C (row 4) 1 false) && (bare C 1 false 4)))) else (if n < 270 then (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))) else (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))))) else (if n < 278 then (if n < 275 then (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else ((selected C (row 4) 1 true) && (bare C 1 true 5))) else (if n < 276 then ((selected C (row 4) 0 false) && (bare C 0 false 5)) else (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else ((selected C (row 4) 2 false) && (bare C 2 false 6))))) else (if n < 280 then (if n < 279 then ((selected C (row 4) 2 true) && (bare C 2 true 6)) else ((selected C (row 4) 1 false) && (bare C 1 false 6))) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 6)) else (if n < 282 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else ((selected C (row 4) 0 true) && (bare C 0 true 6)))))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else part11 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact0 C (row 0)),
    toClause (fact1 C (row 0)),
    toClause (fact2 C (row 0)),
    toClause (fact3 C (row 0)),
    toClause (singleOff _ (hc 2)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 0)),
    toClause (fact5 C (row 0)),
    toClause (fact6 C (row 0)),
    toClause (fact7 C (row 0)),
    toClause (fact8 C (row 0)),
    toClause (singleOff _ (hc 1)),
    toClause (andLeft (selected C (row 0) 1 false) (wire C 1 0 false))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 0)),
    toClause (fact10 C (row 0)),
    toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (fact13 C (row 0)),
    toClause (fact14 C (row 0)),
    toClause (singleOff _ (hc 0)),
    toClause (fact15 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 0 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 0) 3 h.1 (h.2 0).1 ((h.2 0).2 3 (by decide)))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact18 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (fact13 C (row 1)),
    toClause (fact14 C (row 1)),
    toClause (fact26 C (row 1)),
    toClause (fact27 C (row 1)),
    toClause (fact28 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (fact18 C (row 1) 1 h.1 (h.2 1).1 ((h.2 1).2 1 (by decide))),
    toClause (fact28 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 4))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 4)),
    toClause (fact18 C (row 1) 4 h.1 (h.2 1).1 ((h.2 1).2 4 (by decide))),
    toClause (fact15 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2)),
    toClause (fact8 C (row 2))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact22 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 2)),
    toClause (fact11 C (row 2)),
    toClause (fact24 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (fact13 C (row 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact28 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 2))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (fact18 C (row 2) 2 h.1 (h.2 2).1 ((h.2 2).2 2 (by decide))),
    toClause (fact28 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact22 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 3)),
    toClause (fact14 C (row 3)),
    toClause (fact26 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact18 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact28 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 7))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 3) 7 h.1 (h.2 3).1 ((h.2 3).2 7 (by decide))),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact9 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4)),
    toClause (fact24 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact25 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 1))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (fact18 C (row 4) 1 h.1 (h.2 4).1 ((h.2 4).2 1 (by decide))),
    toClause (fact28 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact18 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 5))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (fact18 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (fact15 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 7 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 7 h.1 (h.2 4).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc⟩
end PEqualNP.Outside.L_meta_137723.Graph

namespace PEqualNP.Outside.L_meta_137723.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 5, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 5, v ∈ row j := by decide

theorem ruleOut (C : AndCountCircuit 8) (small : C.size ≤ 3)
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
  · exact firstLeft C small (row 0) (by simpa only [eval3_eq C small empty] using (sep _ (rowGood 0)).1)
end PEqualNP.Outside.L_meta_137723.Graph

theorem PEqualNP.Outside.L_meta_137723 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137723.Graph.ruleOut C small sep
