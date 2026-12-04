import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138697.Graph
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

end PEqualNP.Outside.L_meta_138697.Graph

namespace PEqualNP.Outside.L_meta_138697.Graph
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
end PEqualNP.Outside.L_meta_138697.Graph

namespace PEqualNP.Outside.L_meta_138697.Certificate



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

end PEqualNP.Outside.L_meta_138697.Certificate

namespace PEqualNP.Outside.L_meta_138697.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [134,129,99]]
def block1 : List (List Nat) := [[138,119,103], [132,111], [132,135], [132,139], [133,142,144], [145], [119,67], [129,35], [143,3], [147,118], [147,68], [149,120], [151,128], [151,36], [153,130], [155,142]]
def block2 : List (List Nat) := [[155,4], [157,144], [146,148,150,152,154,156], [119,71], [129,39], [143,7], [119,73], [129,41], [143,9], [159,118], [159,74], [161,120], [163,128], [163,42], [165,130], [167,142]]
def block3 : List (List Nat) := [[167,10], [169,144], [158,160,162,164,166,168], [171,76], [173,120], [175,128], [175,44], [177,130], [179,142], [179,12], [181,144], [170,172,174,176,178,180], [207,114], [206,115], [207,208,210], [206,209]]
def block4 : List (List Nat) := [[206,211], [209,211], [215,208], [215,104], [214,209,105], [217,210], [217,108], [216,211,109], [213,112,214,216], [212,113], [212,215], [212,217], [213,218,220], [212,219], [212,221], [219,221]]
def block5 : List (List Nat) := [[225,218], [225,98], [224,219,99], [227,220], [226,221,101], [229,208], [229,102], [228,209,103], [231,210], [231,106], [230,211,107], [223,110,224,226,228,230], [222,111], [222,225], [222,227], [222,229]]
def block6 : List (List Nat) := [[222,231], [223,232,234], [222,233], [222,235], [233,235], [237,208], [237,66], [239,210], [239,82], [241,218], [241,34], [243,220], [243,50], [245,232], [245,2], [247,234]]
def block7 : List (List Nat) := [[247,18], [236,238,240,242,244,246], [209,69], [211,85], [219,37], [221,53], [233,5], [235,21], [211,87], [219,39], [221,55], [233,7], [235,23], [211,89], [219,41], [221,57]]
def block8 : List (List Nat) := [[233,9], [235,25], [249,208], [251,210], [251,90], [253,218], [253,42], [255,220], [255,58], [257,232], [259,234], [259,26], [248,250,252,254,256,258], [261,208], [263,210], [263,92]]
def block9 : List (List Nat) := [[265,218], [265,44], [267,220], [267,60], [269,232], [269,12], [271,234], [271,28], [260,262,264,266,268,270], [285,208], [287,96], [289,218], [289,48], [291,220], [291,64], [293,232]]
def block10 : List (List Nat) := [[295,234], [295,32], [284,286,288,290,292,294], [297,114], [296,115], [297,298,300], [296,299], [296,301], [299,301], [305,298], [305,104], [307,300], [307,108], [306,301,109], [303,112,304,306], [302,113]]
def block11 : List (List Nat) := [[302,307], [303,308,310], [302,309], [302,311], [309,311], [315,308], [315,98], [314,309,99], [317,310], [317,100], [316,311,101], [319,298], [319,102], [321,300], [321,106], [320,301,107]]
def block12 : List (List Nat) := [[313,110,314,316,318,320], [312,315], [312,317], [312,321], [313,322,324], [312,323], [312,325], [323,325], [327,298], [327,66], [329,300], [329,82], [331,308], [331,34], [333,310], [333,50]]
def block13 : List (List Nat) := [[335,322], [335,2], [337,324], [337,18], [326,328,330,332,334,336], [299,69], [301,85], [309,37], [311,53], [323,5], [325,21], [339,298], [339,70], [341,300], [341,86], [343,308]]
def block14 : List (List Nat) := [[343,38], [345,310], [345,54], [347,322], [347,6], [349,324], [349,22], [338,340,342,344,346,348], [301,89], [309,41], [311,57], [323,9], [325,25], [351,298], [353,90], [355,308]]
def block15 : List (List Nat) := [[355,42], [357,310], [359,322], [361,324], [361,26], [350,352,354,356,358,360], [299,77], [301,93], [309,45], [311,61], [323,13], [325,29], [387,114], [386,115], [387,388,390], [386,389]]
def block16 : List (List Nat) := [[386,391], [389,391], [395,388], [395,104], [397,390], [396,391,109], [393,112,394,396], [392,113], [392,397], [393,398,400], [392,399], [392,401], [399,401], [405,398], [405,98], [407,100]]
def block17 : List (List Nat) := [[409,388], [409,102], [411,390], [411,106], [410,391,107], [403,110,404,406,408,410], [402,411], [402,413], [402,415], [413,415], [417,66], [419,390], [419,82], [421,398], [421,34], [423,400]]
def block18 : List (List Nat) := [[423,50], [425,412], [425,2], [427,414], [427,18], [416,418,420,422,424,426], [429,388], [429,68], [431,390], [431,84], [433,398], [433,36], [435,400], [435,52], [437,412], [437,4]]
def block19 : List (List Nat) := [[439,414], [439,20], [428,430,432,434,436,438], [441,388], [441,70], [443,390], [443,86], [445,398], [445,38], [447,400], [447,54], [449,412], [449,6], [451,414], [451,22], [440,442,444,446,448,450]]
def block20 : List (List Nat) := [[453,388], [453,72], [455,390], [455,88], [457,398], [457,40], [459,400], [459,56], [461,412], [461,8], [463,414], [463,24], [452,454,456,458,460,462], [389,75], [391,91], [399,43]]
def block21 : List (List Nat) := [[401,59], [415,27], [389,77], [391,93], [399,45], [401,61], [413,13], [415,29], [489,114], [488,115], [489,490,492], [488,491], [488,493], [491,493], [497,104], [496,491,105]]
def block22 : List (List Nat) := [[499,492], [499,108], [498,493,109], [495,112,496,498], [494,497], [494,499], [495,500,502], [494,503], [501,503], [507,500], [507,98], [509,502], [509,100], [508,503,101], [511,102], [513,106]]
def block23 : List (List Nat) := [[512,493,107], [505,110,506,508,510,512], [504,509], [504,513], [505,514,516], [504,517], [515,517], [493,83], [501,35], [503,51], [515,3], [517,19], [519,490], [521,84], [523,36], [525,52]]
def block24 : List (List Nat) := [[527,514], [527,4], [529,516], [529,20], [518,520,522,524,526,528], [531,490], [531,70], [533,492], [533,86], [535,500], [535,38], [537,502], [537,54], [539,514], [539,6], [541,516]]
def block25 : List (List Nat) := [[541,22], [530,532,534,536,538,540], [543,490], [543,72], [545,492], [545,88], [547,40], [549,502], [549,56], [551,514], [551,8], [553,516], [553,24], [542,544,546,548,550,552], [491,75], [501,43]]
def block26 : List (List Nat) := [[503,59], [515,11], [517,27], [555,490], [555,76], [557,492], [557,92], [559,500], [559,44], [561,502], [561,60], [563,514], [563,12], [565,516], [565,28], [554,556,558,560,562,564]]
def block27 : List (List Nat) := [[579,114], [578,115], [579,580,582], [578,581], [578,583], [587,104], [586,581,105], [589,582], [589,108], [588,583,109], [585,112,586,588], [584,587], [584,589], [585,590,592], [584,591], [584,593]]
def block28 : List (List Nat) := [[591,593], [597,590], [597,98], [599,592], [599,100], [598,593,101], [601,580], [601,102], [603,582], [603,106], [602,583,107], [595,110,596,598,600,602], [594,599], [594,603], [595,604,606], [594,605]]
def block29 : List (List Nat) := [[594,607], [605,607], [609,66], [611,582], [611,82], [613,590], [613,34], [615,592], [615,50], [617,604], [617,2], [619,606], [619,18], [608,610,612,614,616,618], [581,69], [583,85]]
def block30 : List (List Nat) := [[591,37], [593,53], [605,5], [607,21], [583,87], [591,39], [593,55], [605,7], [607,23], [621,580], [621,72], [623,582], [623,88], [625,590], [625,40], [627,592]]
def block31 : List (List Nat) := [[627,56], [629,604], [629,8], [631,606], [631,24], [620,622,624,626,628,630], [633,580], [635,90], [637,590], [637,42], [639,592], [639,58], [641,604], [643,26], [632,634,636,638,640,642], [583,97]]
def block32 : List (List Nat) := [[591,49], [593,65], [607,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32
def keys_0 : List Nat := [
1453539210690564311,
1246448703306289545,
1179962951625507922,
1194591902240883765,
1272296023221560336,
1156860498777495033,
1638308656515775519,
1284089149934533756,
1494638905408358025,
1743465026691800384,
1279364637478929717,
1337981768694108483,
1522320203816612047,
1459421560775768314,
1789233502516303960,
1602255832531352657,
1617493037875753027,
1221682948742389790,
1217451960781861286,
1371397909707305001,
1168749145257901078,
1774662373909482619,
1402013186438490354,
1398850566633019997,
1790326207097178315,
1579917154685571396,
1669001750768852425,
1897867200193774881,
1650831365015965284,
1512392832327194806,
1313002170722008428,
1632689248106075555,
1432442004274955339,
1520485252099086457,
1830217855541848441,
1380683282349890865,
1281289102905386189,
1218262248727917591,
1338764268237034573,
1762430664521744436,
1560850809346174373,
1462817902721922350,
1498917258446263606,
1775920490294430363,
1763335610190517532,
1553235375129161058,
1295177889380366872,
1524750632086810853,
1412202250258425227,
1267913969628207207,
1198370993674952252,
1542624057739604001,
1391804951879245955,
1210723980215952571,
1240894600602751447,
1365957637780344936,
1657691467235657972,
1547144955587502345,
1796507036394273119,
1655488964464147907,
1620774184665256150,
1506909728768697710,
1344823770545041645,
1640913816561822768,
1746749639589751154,
1442421284259770475,
1263421612744712343,
1354518154818139675,
1225090312773392483,
1481932363903929478,
1681485575428058444,
1370547090964606180,
1374327573679737490,
1844418178027176549,
1467537182652046911]

def keys_1 : List Nat := [
1253557092888012909,
1782771340244314375,
1586676921001024879,
1676889784330070400,
1492036459040166491,
1424392209835410679,
1366850624909654095,
1248654986712397839,
1648824347094237240,
1574418809896886852,
1631194697692604]

def keys : List Nat := keys_0 ++ keys_1

def boundaryWords1_0 : List Nat := [
1289157592434727937,
1157425180594670592,
1285906341843553396,
1160802959653601400,
1853912952462189165,
1163055280884927088,
1545115472937439570,
1153079986892056576,
1317316085215779851,
1217340811767867542,
1179943255004959744,
1180636921051856004,
1184446729088429056,
1858892632279982303,
1152994326882549816,
1856644130796602399,
1639783513958907944,
1661865646354780594,
1153429973380833734,
1667497344509502499,
1152960126065311784,
1642730845125393446,
1152943966254006324,
1401791563579999273,
1152963654387236919,
1764334632088765484,
1152927252396113992,
1386037761025456177,
1217439803247904976,
1215971942913334272,
1421145228382839413,
1219349863507151088,
1153065605054618859,
1541425142419409981,
1768261570103607606,
1518910443165882916,
1152983570174705689,
1545936438422879300,
1153045880490688836,
1422090747184075847,
1152959146851565778,
1672047123574910029,
1299429362140971016,
1257630845142914048,
1398601981207024859,
1153013293527335132,
1759245566657185890,
1152983666846073372,
1775655203788649572,
1653307519940952088,
1323048939244945854,
1152999040689897508,
1314049436344900718,
1153251724360679433,
1636062307106233461,
1291407456340017220,
1620624199540319451,
1299288500162657280,
1196195124401445399,
1304918241420906496,
1212837337768195383,
1308296119554548736,
1617299290336644444,
1316177083999858688,
1409879826843795676,
1415416711714427116,
1152944943472312329,
1757695780894211222,
1152929451536810038,
1413182504392080544,
1152942950631604434,
1834282263498704045,
1152928583970193415,
1445858890255439031,
1153218660788347142]

def boundaryWords1_1 : List Nat := [
1854566053802609851,
1153048086090613318,
1453761080334755019,
1393987458897543228,
1152928680644706520,
1284888189141978324,
1153052471271096434,
1399738775422258393,
1152994520364744743,
1630767510425338086,
1152930892576981418,
1391887162883133676,
1524829463982899421,
1627206840716966220,
1455789036164612130,
1603773249689752093,
1491817396341872640,
1153290167419754055,
1386322534756336945,
1153047264795558002,
1587861916497426743,
1153351828445856133,
1395345127350240572,
1153179081651519696,
1625035305129300296,
1153361763796779090,
1528217808736052561,
1153350740774748470,
1153357334383568214,
1665587493172868442,
1153151524113744262,
1526027581585059198,
1153360631075700770,
1411198985415565716,
1153048175430336720,
1420212781928002971,
1153348601956532432,
1449515866120449441,
1153161440196034770,
1403592563868640729,
1153047168522649715,
1486913554826727058,
1153252776127496491,
1804420627580914326,
1153249510882804295,
1598385342378233498,
1153348589339017604]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1

noncomputable def boundary1 := decodeF (unpack 10 boundaryWords1)
def segment0_0 : List Nat := [
1716004500008992245,
1716997491196554440,
1154047565032315007,
1219349763925204089,
1158551173251719299,
1326475173783135377,
1725047427105810432,
1154047577924564125,
1219349776817453177,
1158551186143968387,
1339999179793498257,
1732941928122024960,
1154047590816813225,
1219349789709702265,
1158551199036217475,
1353523185759820945,
1740836429138239488,
1619120056372309173,
1153612440951792240,
1852556770575246337,
1660934856797013032,
1283529674691392650,
1389414487819499568,
1250897964629564418,
1663004114074821645,
1854373028338003071,
1603573510095448097,
1214932189980475488,
1744133785027802457,
1862502818989373509,
1674326411178307830,
1861205554736084106,
1388278828764472366,
1386321558934631835,
1591238743369846069,
1663407417896344888,
1668620205729193306,
1391632136264708156,
1545236545917803731,
1203667264763947468,
1176938150051711429,
1209591457129706583,
1222105011043967431,
1287285178875577654,
1430275769913260374,
1217453018862065100,
1164449981978949979,
1185652866328561731,
1392110412298727661,
1220741641211550931,
1191264792987346140,
1190450044557395289,
1222824109856114118,
1862502818989373970,
1156305144833628508,
1206345823392105472,
1175596749577985539,
1174390033339227291,
1271281759314521235,
1256547209330196516,
1544197149874497755,
1156436929018859639,
1418046017680646259,
1258172631500551380,
1199669727731398876,
1390873574667027511,
1860554671134457975,
1852112022209036802,
1750890979611147308,
1773386392941405335,
1253140983405112519,
1854373125012608139,
1718319643081871423,
1214932299558764640,
1750881584525368847]

def segment0_1 : List Nat := [
1407639353261706355,
1152924809051757174,
1732811763601261573,
1775710730504889580,
1415307435908363392,
1302676241382626395,
1277921828043631632,
1283529358786993237,
1228367920187521072,
1419791778979062784,
1390873852572630060,
1425451078103841863,
1318449917919826984,
1321818693800354834,
1297064617816134754,
1707210711292739647,
1614889126820468065,
1733929964999557474,
1169969437764226053,
1172214652458771599,
1202541365487034471,
1188197149120137759,
1419200182149503601,
1297644885282027001,
1217453019521700445,
1248745067419580763,
1549336142400214567,
1242466923783936630,
1324660890489872990,
1225237511818817106,
1264447273788688709,
1619388502249598301,
1747650713798888549,
1243372894792371515,
1311210661717483627,
1274628114831467828,
1538226240174324244,
1198329621381355760,
1158551007367950876,
1308798206801378449,
1170191595286372813,
1269011265637852303,
1552873374553229775,
1199325584566794462,
1226484366630209591,
1280647408149078475,
1416838446797867308,
1159118395211897235,
1313941813883568131,
1283529413576780820,
1387162788144732164,
1321818743121187880,
1424343684123590681,
1415307347830096927,
1407958963700620397,
1198084621540545626,
1154047407740580356,
1163211850189378681,
1207135146054045829,
1459296026056723662,
1174389512307000531,
1212734964158704787,
1200252214096089187,
1334456450330693975,
1326423358357651687,
1155671431582843109,
1455165194391007303,
1217453019345594909,
1554197640603786587,
1182439375190261138,
1458549525422815257,
1191264792987346140,
1190450044557395289,
1222824109856114118,
1617359657296845336]

def segment0_2 : List Nat := [
1158684046121765893,
1211614544622795921,
1156525755424854151,
1208322889177108596,
1165468052264886480,
1281383002680616086,
1193943323554904379,
1171198762883818531,
1155524149669545099,
1185646280384306247,
1255634632201971949,
1229865900739419381,
1218566875703774532,
1620415186289669355,
1754401740890890643,
1390728342368784795,
1320791734874056131,
1236724193854371263,
1755394633332326720,
1159004557024546329,
1768848257201471491,
1543671791338693783,
1732811896839709742,
1327458133961382997,
1285782312902053891,
1235112274044193802,
1764333896545317917,
1387162817998834960,
1321818743121187880,
1196864623941386265,
1862828152487920713,
1178934876003989583,
1431139003204348954,
1214891315746293816,
1771148676079608850,
1490816305655533576,
1733930415814697046,
1775710179349763484,
1313942275681160239,
1282991019031424020,
1287140513945867478,
1293951992777387357,
1766883883604921560,
1297064768950130699,
1290457275334430825,
1279242530486277321,
1390865885414341905,
1502017546166059312,
1401790788599339042,
1274779507606472885,
1617360071811097762,
1219509033665301509,
1205094492398493827,
1163211850319531241,
1282522064526262405,
1419200181738426535,
1201379760351274489,
1244459322477504641,
1380532672772727931,
1230985881321715977,
1276931034999507057,
1291481980464226462,
1172139870618082378,
1301770133300137063,
1166557878110262571,
1358170772177254739,
1313124924203778309,
1314255223235069416,
1508808297345471980,
1289444798252472427,
1229865337270465857,
1236270278082945348,
1360428132849700156,
1199324411867568394,
1300479263738172776]

def segment0_3 : List Nat := [
1543671830293056584,
1341073521860912174,
1399627863181913108,
1322960010486273188,
1539259389035318427,
1293749274321194524,
1286015357892577291,
1283762368386502675,
1388278678432062466,
1281509807411735684,
1446981819030653964,
1486369517692353895,
1490874221127403796,
1541529689231071509,
1536877660035183772,
1550760278530289672,
1185874250722250820,
1221749024755079530,
1390863000108542136,
1667018085586526556,
1167558321513103820,
1296006473489332313,
1159757168754317755,
1166917315966536301,
1234677981542220115,
1391868520822793539,
1228812107135328718,
1553801281903064088,
1210699810100767122,
1456033800253421625,
1227889705223221561,
1243686197328774375,
1552156460607506539,
1324506129466811803,
1253571139413847634,
1466359865704376916,
1467090717688102478,
1391083531900422591,
1657830715624115548,
1158684046121908229,
1171082147963923601,
1172191549811854475,
1464119956664836199,
1193015229442911618,
1205108009734316489,
1624795636330361065,
1401975301297164467,
1200548100958615801,
1379569724083691558,
1403013153185706021,
1512249714263042267,
1165584881874453679,
1245369616048495762,
1246454940218444925,
1292961004181917801,
1357138495075097905,
1424382383984175410,
1404432893603062011,
1425820594861352190,
1365031852219732026,
1558372289145459087,
1159044079801325826,
1316182618580975758,
1283529341602501641,
1728657789360920580,
1228368157492714498,
1199324415075267613,
1543671791338595363,
1304975429797651502,
1391083586215590935,
1230652802034023495,
1297064341546355731,
1264443911407963172,
1724351260039300169,
1180017029554846043]

def segment0_4 : List Nat := [
1518909397203644476,
1505624484345863209,
1514799915716666402,
1490816271673282568,
1826442106933193128,
1763841499512559846,
1152925477981686384,
1302676241382523909,
1773386364791929879,
1766631626810418189,
1769984474063944718,
1819560341779630087,
1724354299257410773,
1616919301065274916,
1154206839068429317,
1405690889303506041,
1187869717224030235,
1429269496751774321,
1633952688891930883,
1297530625142696440,
1255634632390562397,
1211621149198263541,
1156469650220932231,
1164310250558374004,
1185685869933101123,
1160273986581476589,
1771602796155599469,
1288053789324022108,
1273651242174841144,
1180551240160972383,
1254907098864578167,
1636591631911160035,
1198186252163161299,
1181233940987399237,
1235221106402562176,
1220741641291286769,
1226216142701349084,
1236737311758235083,
1223057394003659072,
1204712903548498356,
1282557240432357609,
1405690889316094119,
1393991119338198043,
1566257843373658229,
1396253609275218129,
1773566369136556179,
1181247241430510843,
1333111974170567808,
1378540393208049786,
1404428785361904752,
1426579213909217534,
1156304825587601776,
1278055828947993600,
1163211850311194833,
1157552650950033541,
1313150136627512438,
1300670628315174376,
1175623244782263565,
1459721786583202971,
1290423176950768680,
1181465061937549531,
1421177270083677335,
1276931035208656187,
1174345783206600862,
1301838555317922884,
1314255223529805099,
1397359771535962604,
1236530765711402247,
1304133137286245692,
1855606518739985779,
1167558768843141331,
1638277904128292953,
1382844948040185353,
1639351045137157173,
1161378314123768333]

def segment0_5 : List Nat := [
1777336442423790198,
1390869153018194964,
1289156492849583219,
1734290630377606203,
1199324581790248160,
1250898164603012127,
1433513798009181206,
1235112324512206851,
1534614843404432390,
1861205554736007444,
1543671830293056584,
1732811909859877934,
1327458159836020081,
1336613775885855825,
1317315119937602629,
1229503701823158382,
1489711039909013627,
1548507623930074351,
1255618647324760341,
1541765270690065649,
1195752211414865928,
1399738010101397784,
1438083527511165109,
1439145652521119981,
1218489826555605274,
1604674977196810523,
1158677674903253236,
1316182618580975619,
1183567647133023247,
1856643075497370944,
1854372635309804598,
1536877655534109782,
1283529341602501641,
1829684216255862788,
1764334199334052864,
1834232049746123778,
1543671791338771540,
1277921828043727918,
1297647513357519919,
1539151458498288670,
1502017915313542252,
1820665972528306210,
1827539631722763362,
1180053729999102015,
1821873427395999823,
1413077597341056027,
1282632458008897689,
1158684046121765893,
1171082147976461457,
1172191549811854475,
1159757168932926567,
1248162439324807789,
1634248508209937013,
1399890851528933880,
1779609081438328873,
1225003394540835164,
1266179013986019353,
1565246091256947241,
1636591631911160403,
1538579980336985373,
1199083991708551710,
1263639063556016183,
1280746396407833125,
1400777880450980140,
1418884818483265760,
1220725379141056756,
1552886511760062707,
1158677822224577771,
1316182618580975619,
1277921825851063311,
1283529455497880622,
1419791740317063172,
1410922018677861392,
1422089895871204787,
1387162782541179924]

def segment0_6 : List Nat := [
1321818743121187880,
1424343684123590681,
1406447002095590452,
1541394414961914000,
1768848171346580833,
1613800863424355358,
1232863180103951360,
1606014196578077708,
1732812006325816392,
1180053646538742869,
1518909595431817224,
1505624183549505649,
1266733397823425626,
1616056030777683369,
1152924808631599421,
1834231815658947589,
1428867287572141140,
1309439326661262351,
1327458099609607220,
1285782312902053891,
1268907965092531210,
1410922574864692253,
1413181631475547230,
1230652802034023495,
1297064341546355731,
1264443913569078308,
1406447566860829769,
1217117826880695410,
1517788215461399580,
1181139706155391075,
1863391385977334842,
1853239582504746011,
1808403706138561626,
1509986921692107863,
1156304924227994745,
1163211850189378560,
1175561573372055685,
1300769612212779163,
1783867925770719501,
1501052505563551859,
1502180667846516099,
1452841124289109203,
1646352831914139773,
1165758906733479175,
1333105184997401750,
1379468277816808570,
1380798967146815797,
1460738921588954377,
1623614879862942006,
1360430583124274492,
1461449161026319630,
1506798472262062646,
1287136147190022384,
1428867193039224835,
1253141146790612063,
1739989336930761742,
1309439326661262351,
1410922250686798865,
1228368460281619456,
1732811752887006237,
1721761010906840433,
1413624622867809593,
1508787475404096633,
1265666587652838535,
1407471214330918320,
1193930228253600178,
1181098224419842075,
1805951824713860301,
1492512688291951657,
1156430273135624496,
1398630671675653120,
1328838126930943067,
1168781974072157277,
1278271351445018223,
1515735290576296145]

def segment0_7 : List Nat := [
1155856107660378327,
1185646280277241927,
1648657389034006765,
1380631764205220065,
1310894093640037641,
1238844001837130071,
1432154782520564742,
1215511390019811341,
1400888962454181493,
1344892445180416257,
1429038905855016979,
1404263326450832643,
1433334613161341182,
1385298050558216404,
1649562513017172184,
1471883705764309298,
1304229960069957000,
1791600539406102589,
1517289138886468221,
1652848579574292714,
1161490219500855887,
1593758095197606469,
1287135964254683564,
1435787461465735171,
1250898471525901325,
1638225137733293078,
1235112465400022127,
1534614843404352556,
1732812102975886543,
1775710771068062970,
1718319559388747076,
1717232084806852706,
1503132688043798073,
1440292663124806078,
1783636675233408061,
1220725513654591651,
1604899270152114338,
1643316212828170333,
1201541950895854684,
1438267130585203813,
1619456754423617568,
1415429935200213068,
1809566617571691765,
1736680385857012057,
1153499975719698736,
1422220843153443935,
1228368460281619456,
1502017800444910878,
1493293595869894690,
1161989414341367147,
1426581508470393013,
1274779625820759185,
1714114798750520411,
1709612295076954168,
1717495490863466569,
1855860587382693033,
1851211564381183404,
1476333058729705908,
1248706129016480781,
1474118762423041061,
1493251180575641740,
1818592467723785417,
1478722658116094133,
1815580902092288237,
1400722366360932514,
1217117647556657606,
1858891999640356415,
1175482854029954624,
1485479343973182657,
1859994656520657999,
1672120799495168254,
1860255202125938908,
1475191232004360834,
1153052573168165255,
1435788045813116122]

def segment0_8 : List Nat := [
1388357299883566093,
1395344294915896607,
1228368460281619456,
1440660660043363357,
1436893729981238598,
1391971870726908076,
1274930144039287996,
1603550169385021722,
1869481615737023731,
1208591515027847747,
1862246453289274464,
1189453429210388768,
1282632364644182474,
1300479393513078787,
1250898374851388429,
1433513798009181206,
1285782216218205506,
1663004307229844480,
1228368157492714498,
1804009664129959140,
1486369711205097614,
1732812102975886543,
1341073386448108913,
1322960010486115348,
1293749274320997531,
1271232424057128971,
1496457395221630995,
1807287374972437963,
1490874522936939759,
1636045340050843084,
1778116468448565525,
1262410972522852495,
1780368899333778650,
1422220759313710333,
1667496289572916552,
1734525343915084854,
1431371754055421098,
1444799419623228998,
1539523358125329781,
1159760812736604168,
1834281414105769151,
1428867712783168589,
1875032678091457756,
1399912726030152141,
1424452730300195858,
1274930404810552601,
1673123818416359480,
1218489835146693058,
1719435506115573863,
1716286417498686707,
1192826537066798409,
1507022053909631205,
1390869382777309808,
1167717637950540919,
1309517272289728601,
1163211850394917397,
1258869363947094149,
1155770386555601215,
1179189950347847751,
1377581508783553647,
1419242075254436379,
1618520766712743417,
1619105744444195325,
1221950095834008677,
1238844001837130073,
1330823790904728582,
1289847045540096233,
1180196076605767786,
1183579215474264088,
1287135729230898761,
1313941839657566211,
1264444014510347273,
1856643075313063020,
1854372635309804598,
1268908035976758358]

def segment0_9 : List Nat := [
1852112022209651800,
1732811752887319596,
1213757815896185941,
1771148942413718579,
1774488165782506524,
1404027123003318372,
1832007488686496834,
1836510523683327065,
1673095635764106324,
1856138604997890104,
1662510604175733192,
1168781973796272568,
1296006473313208943,
1190765625869403579,
1228812107435220430,
1182649135340272664,
1416407487088845035,
1227726978152426945,
1320798324837687527,
1253778691095422006,
1544876758912919126,
1316182488660434131,
1304975309452491791,
1507705960725056565,
1667496916062086187,
1654090474250607646,
1854372635309595690,
1536878134546226197,
1829684216255884304,
1852112022209363038,
1750890979611055149,
1277922047045330039,
1542000765725838383,
1504474200718796808,
1861173514226115775,
1510033319691084238,
1411966558054711370,
1178881225422764098,
1863391315151053850,
1213885698490785889,
1390869514369450080,
1154206839068429427,
1177250413520368761,
1178178523132734551,
1156773133656599893,
1159757168520466548,
1287487548086553197,
1442351459037360569,
1170290564958207585,
1205987290272244879,
1813291701049223683,
1201378113803554944,
1200883617106023465,
1192916379046644055,
1281961322613889481,
1674234235273686331,
1316184857575502443,
1240109665349611529,
1391990526106983885,
1268948605471880654,
1303854819103158686,
1195737904279795773,
1583632339440791987,
1242560297681855079,
1273416068627696222,
1362821615407546391,
1270686075677985219,
1467138150374671806,
1332481751559438736,
1306656674774472079,
1189559637812414897,
1363891507299691948,
1405371820663678541,
1418884913051187444,
1501005131005558894]

def segment0_10 : List Nat := [
1400778152265106604,
1817357589322985546,
1390830783924779240,
1167717637950540919,
1163211850608891993,
1258869363947094149,
1202541365097031999,
1179077817928788511,
1255984318844550255,
1254500094878706933,
1289273127220611299,
1224454689623979329,
1210585411311733284,
1346925030516343095,
1281383194001746138,
1279667067777793284,
1248705460517948854,
1194850908397550629,
1274774246280212655,
1211510313304115232,
1818430841570939042,
1862362220882153690,
1167558672197569974,
1384381076707752025,
1185097716617715313,
1350197000314071096,
1335436286102697548,
1282632128907087065,
1300479393513078787,
1181139718986101201,
1176727624744557592,
1417571778115853351,
1854372635309564024,
1283529655157085259,
1852112022209157124,
1645016735297282190,
1291496433025956879,
1293749274320997531,
1236373450473502830,
1705885011849850051,
1246476178910786662,
1163214282681466046,
1194681190925849655,
1856643496280106106,
1211510753374685216,
1282632271278981216,
1316182618580975619,
1309439326661262351,
1268908013415157763,
1852112022209363038,
1158779089500797996,
1277921828043936838,
1773386416544812079,
1638225141962986571,
1854373125012528178,
1177800502172545489,
1181139393725128824,
1647234697054418194,
1863391327988169795,
1199130817847678248,
1768848618014477365,
1769984261138007071,
1717231614144534706,
1510033586162818099,
1272400257997930570,
1780369057158100124,
1163214282091100226,
1668620621266236493,
1819560232349190151,
1212787779683368095,
1642730348132877448,
1238854295471302848,
1545420305931309158,
1289156492849695976,
1302676241382523909]

def segment0_11 : List Nat := [
1327458125409795095,
1387162788133287984,
1321818743121187880,
1406447002095583257,
1228367920187428867,
1268908035976442909,
1422089895871222938,
1428867296189778980,
1757694740424519824,
1196864924671108130,
1512187297320688769,
1534615337434160130,
1808403637042940975,
1491885639824662542,
1514583337270072342,
1515524526695606280,
1417572089655744658,
1265666765903687754,
1414824711651822682,
1158684046121766003,
1178963447324359825,
1207135146054045807,
1198186252133995726,
1181233940987399237,
1156546787821016192,
1185646280045498484,
1326423358357651693,
1193716761010275557,
1315320569504277539,
1275109293408953564,
1252589073683479125,
1206422754793884249,
1180609491808493059,
1182220306465579032,
1262379016222034155,
1250969503990376980,
1448566080475877477,
1282655454877541979,
1316182618580975619,
1302676241383022161,
1327458125409795095,
1387162788133287984,
1321818743121187880,
1406447002095583257,
1228367920187428867,
1268908035976442909,
1422089895871222938,
1428867296189778980,
1858891593745133712,
1825202866724330537,
1768848798398850091,
1829684473980034078,
1764334199334052864,
1732811997688437762,
1859995012249984085,
1160993657510785108,
1535736862031047756,
1417536662382076004,
1832127459952761972,
1266733694900735066,
1152924926865787059,
1313941839657690113,
1327458125409817609,
1387162788133287984,
1321818743121187880,
1507705425943986201,
1768848171346396340,
1422089906516167716,
1283529341602602145,
1512187039596009476,
1764333610917401754,
1277921937541106698,
1428867629062818863,
1771148366825353360,
1177800502172545619]

def segment0_12 : List Nat := [
1417571781300248696,
1765480562635088996,
1266733147289259098,
1514583105343894590,
1152924926987554890,
1390773513183421441,
1302676241382612129,
1285782216218127376,
1304975412683709457,
1387162782541179924,
1321818743121187880,
1406447002095583257,
1403385005452934167,
1217117827013773582,
1214891572376226844,
1212743004216386710,
1861173028966550566,
1543692342847288397,
1768848798398850091,
1755419833675490339,
1843421441539005482,
1852112022209475701,
1232863083468717100,
1228368157493185642,
1645016735297406209,
1773386416544812079,
1535736862031244487,
1249773408092688535,
1253194857618361514,
1850363246939305116,
1854373028337990693,
1673124201911334180,
1835304154209835015,
1176754069023257895,
1848112527498566763,
1844509401967680551,
1209640383258476576,
1719435503775135880,
1785066451343816012,
1825295451456847317,
1154206839068429427,
1170290564958207097,
1211621149198263439,
1175636765339311239,
1338921540292447387,
1172142067495735592,
1326992893898962023,
1208344760322102501,
1284813442390204624,
1201475965090278829,
1188326916217689129,
1678972348399800945,
1239864576981484766,
1305160176232357325,
1226583326971676725,
1229865968926224843,
1196859157506051396,
1190770019625143735,
1365813398362660294,
1339914670069316166,
1189035287669413162,
1341384540885787056,
1156666783782219950,
1176005801847831552,
1386602078980394139,
1393991169990531077,
1395528019832263797,
1546290816557046903,
1396253609570957803,
1826681449075882131,
1165919186475847087,
1271281759327205526,
1256638608297979940,
1587957775975261403,
1407851118234640885]

def segment0_13 : List Nat := [
1257962632003169839,
1303850511520515292,
1189567371844556861,
1486643478090940854,
1528972336683064348,
1528972433514126339,
1528972530108948483,
1528972736346022915,
1455350101600462851,
1219482641091382620,
1188466836029781123,
1230743925217602600,
1245375043756625009,
1350599611119651965,
1177787085233667660,
1290616777545589077,
1423330221332048091,
1271181941255743527,
1166510371286192279,
1329917707407234387,
1217478239183886681,
1373612446292451650,
1165503439960086683,
1342147476326620306,
1340248800269307980,
1649545786059495724,
1650858668450910514,
1485403119296044334,
1381777448690128925,
1545030012612305163,
1300479393513078899,
1285782216218236022,
1232863083468235776,
1228368157493093495,
1817428070769079325,
1194850908397150239,
1399627863181794544,
1654090268001066089,
1280224319334640721,
1395415608408011858,
1815143694856406140,
1536877655633762639,
1397611447490899071,
1392964907549572167,
1318449919191749672,
1429954619709312060,
1160941593789872148,
1181097614337123440,
1672046506349521996,
1540240365866912954,
1603588564012431464,
1602330451042941246,
1667975025414949045,
1253195253550461316,
1545029567907152946,
1300479393513078899,
1854372635309587759,
1388356997096758293,
1283529863643534518,
1852112022209157124,
1228368157492714498,
1486369820586089758,
1501005131005690923,
1336613775885855825,
1539259460084835530,
1271232388594254917,
1542492039073285244,
1519266690876377145,
1314063739614401608,
1861173185786234160,
1330934792945048691,
1489710791873597459,
1707021811233303685,
1449271863349965980,
1502321367892436293]

def segment0_14 : List Nat := [
1858891598161568819,
1457117466058829003,
1683249199626346520,
1646186851232737622,
1287286450605386323,
1246508724027134976,
1176689721872609385,
1194673340536608855,
1162301451262757295,
1329747200441382232,
1257156390239285466,
1361691315837049893,
1253783121175877207,
1375961931445574232,
1171407719377159237,
1352361928890024068,
1240072228986536348,
1539535309819190733,
1310547718242091228,
1403203637125097780,
1419994078684304603,
1401284863894653036,
1544989986103885880,
1289156633568477299,
1854372635309495414,
1283529863643542659,
1852112022209157124,
1179970167115467804,
1413077190327905306,
1406462936529087568,
1431138907096988820,
1647234467392747599,
1821873863697986818,
1293749285071301697,
1280224388003767379,
1322960053513403694,
1665261428538385713,
1663003916612441342,
1587822857992866081,
1515524318781857159,
1163264615933548620,
1327651648123712760,
1341073425305121869,
1344508603315406859,
1619157388771883118,
1807287133370658984,
1705885011794750913,
1877285887766291916,
1262411400932104469,
1422220797980789855,
1831191079030454733,
1664581932013770862,
1153080939161705902,
1200548101074498633,
1267287464307008550,
1592682271441443249,
1172137882033414724,
1189095454790505610,
1279475483165074868,
1269396152985449481,
1860127444358432207,
1219349722956013779,
1156458639008990339,
1245380623994982516,
1231254220994333821,
1496616885665708145,
1168781974275394601,
1194673340656175727,
1159757169052304815,
1161492228291495533,
1324084705131314806,
1197090014145719890,
1371468291472649655,
1243247555445352673,
1582131911918249067]

def segment0_15 : List Nat := [
1195816845212523739,
1683598144533876147,
1233992976911361370,
1231891863553957893,
1341093033947644341,
1172145546441277610,
1268424196490456167,
1466571769879029165,
1544989986103886297,
1300479393513078899,
1854372635309587759,
1248705826229672981,
1446981715937901605,
1283529863643542659,
1852112022209157124,
1228368157492714498,
1486369820586089758,
1336613775885855825,
1293749274321009966,
1216639630569481299,
1454205616790926354,
1541424400586595719,
1159760812736604168,
1167830887724029317,
1327651856616406142,
1341073425305097286,
1330934818878408715,
1236373419424026643,
1705885011795029124,
1707021949678694566,
1449271863349965980,
1500112446884750661,
1640547263644210377,
1416737515167295073,
1647234471535072449,
1857743008909876248,
1845544097117425702,
1541951024779083994,
1154047528300399745,
1378235798544235641,
1199142811031969916,
1187350596264728797,
1595438690118796327,
1278482583305344331,
1157552651103403217,
1164764458240706678,
1579147497768777795,
1840035217662965025,
1301871901467211050,
1174675849580113989,
1842337555572623507,
1343841361910501962,
1430483594931280375,
1389526624606716965,
1175596868359433222,
1646186851232607846,
1544967159126780499,
1232862752713736311,
1536877655533898764,
1820665969289551880,
1212818832966114489,
1638225137733389350,
1640547321486808156,
1806372904449430636,
1308314457744709720,
1643849190113457269,
1163178191638116361,
1674326906248789117,
1414362954621100244,
1685605202524228956,
1300791570029639808,
1168060717833962765,
1177786983270856793,
1156621634620310869,
1159757168520466548]

def segment0_16 : List Nat := [
1162301451262757485,
1210401810316064088,
1161492228041909305,
1324084705131314806,
1668609065620778578,
1197189011218655265,
1183645649289234871,
1371468291592470751,
1325301924239575265,
1845584243380034139,
1414362954755976304,
1158684046121880924,
1300881967590718609,
1192929492232094989,
1250433907465139657,
1237851217727608353,
1156986623958750293,
1159757168520466548,
1155671432075719277,
1409700361845988423,
1686008875032279457,
1595443081198473344,
1846965269924412747,
1431025460608820570,
1367973962022524216,
1232105360071981065,
1163660685340652981,
1211590370424638597,
1172170711728406663,
1259412620586371175,
1210404469205983551,
1236604597268831543,
1518955652830195008,
1227773059937681490,
1302923507442793694,
1182220253251437643,
1362821614926949401,
1277464312546431427,
1473365380520017058,
1365241701582686250,
1240800160489055631,
1196171217993867319,
1270485720723772851,
1497900126553872832,
1687059180385596807,
1414362418035004843,
1219482641091382620,
1215537003460118659,
1247680838853836808,
1297418304829437532,
1443574315786246149,
1177786983266995807,
1278370323595603285,
1388530494724144337,
1157552651111758449,
1155856107660378230,
1442351459037360199,
1244656111813166689,
1230787985162658939,
1276931034999507057,
1291481980450458782,
1422650611518795850,
1268403522772276613,
1580870392933924269,
1162244535442570583,
1191543016183430488,
1199141894175749174,
1195746482403227869,
1267314005323880883,
1848083368223444401,
1370274551270776398,
1477505440959373547,
1153048322349682292,
1847973537756865537,
1285782216218260611]

def segment0_17 : List Nat := [
1232863180103951360,
1838877194313878540,
1250897977593536654,
1536878024917607437,
1667496289284686934,
1833058082125024310,
1836627060104110135,
1314048344285254784,
1543692804464160083,
1277921862469424137,
1268908035976338484,
1192367721852527704,
1843421510275996702,
1540240509791198250,
1212818558059599933,
1820665976910308403,
1784801531072531494,
1830811765813370041,
1245666523899070723,
1402944381147912272,
1416412295905981770,
1181097612331265157,
1674287300167761019,
1671068732281627748,
1616944044226156607,
1717422198043969621,
1640586253390853384,
1789411798673833186,
1589883413702553632,
1538664933333479755,
1153293513316942170,
1251002434355534013,
1498999752688448574,
1502017871471271944,
1543174042493088062,
1287286893700235850,
1155856107660378112,
1161488464700518471,
1241384132727112306,
1530477342034672695,
1177787084979577414,
1855720796692021877,
1285921792988405084,
1204269803654611189,
1164665516152850885,
1181204329429759043,
1165443930700977303,
1588800920791108762,
1295430515894120663,
1238724314703970311,
1215352957492705627,
1346819548245204597,
1275915134697533681,
1362366403011733738,
1689543678356426179,
1337901442811441494,
1590273183177692201,
1169184434873760044,
1451973282195605103,
1488878553331237264,
1350443641477347912,
1530584069676619340,
1417069402219740742,
1855744954791717492,
1428896724280504552,
1667496289009550341,
1192367952102464542,
1636061281633158217,
1852112022209186835,
1228368157492714498,
1404027135975470109,
1408599858847402040,
1269328136437470606,
1217117649605022855,
1642730390936458327]

def segment0_18 : List Nat := [
1827533034652787746,
1249773408092508168,
1809448789273040171,
1832127889435704357,
1821873825809815559,
1647235084707714219,
1194850386361006358,
1640547377189361717,
1643849213730230324,
1616986884284758025,
1672046469790573680,
1776710304721747047,
1642066242248921652,
1287064582340681963,
1218732845054322688,
1196854898517493783,
1155671431582843319,
1266803534753540167,
1175918924334640561,
1279030126478279822,
1240208659700785161,
1190665644508853709,
1393167366340477382,
1482299147168625141,
1388370053120066093,
1378338547887746048,
1216658415663298684,
1768043959322448436,
1855644035094960584,
1165472542580923740,
1415266198913831066,
1179970618562524711,
1153430651011175031,
1204184083124459593,
1226477745952786885,
1190765625963809227,
1209900404268137926,
1223367418051882072,
1283619674926691629,
1195190342929990743,
1221979640073170351,
1195772915213349174,
1401308447920852403,
1666932424546308331,
1317773740121348630,
1285777821755097326,
1179970618524966133,
1317328242630300279,
1153404232109590045,
1155770387130226761,
1164553251558893639,
1220736114849189955,
1256774836255028467,
1266803534215840805,
1517882411567983025,
1279030126195003957,
1856089128130791433,
1162308101197581368,
1222821078682944852,
1169283429933552729,
1354019990394699375,
1351136145387389430,
1196171217597446197,
1262613217563269555,
1294200239804302868,
1522686674557042079,
1298543698580313507,
1287286473330243793,
1201568726690988032,
1187201016780609577,
1193831079399785511,
1198222562007710755,
1153083153667183685,
1166510371613186121,
1179970618325058899]

def segment0_19 : List Nat := [
1173248220324285047,
1162618128078768185,
1169014078776024404,
1388376794312276056,
1153052720396615918,
1290457877955363845,
1768848171346383248,
1755419833675490339,
1843421441539005482,
1318450142391637032,
1663004223517828096,
1534615337434160130,
1860676694072953866,
1821958945593978964,
1160993024969899266,
1327652159448300656,
1302676666789057606,
1304975285844858891,
1264443908265487376,
1825202731493727249,
1212742870060590168,
1642729806747458601,
1669781606860416034,
1249773408092508168,
1257801815385265451,
1665261400623750260,
1841269207894373668,
1265708967422154841,
1719435217970710913,
1416412372482095194,
1181097614337135809,
1674287409801911335,
1752007371565605988,
1601179791968907297,
1731727957739155723,
1167849002021991756,
1778116511502177676,
1863576059061521805,
1511617861329209444,
1505834625222896212,
1152921633036890568,
1155671432157468745,
1354806284977822791,
1223057394246953559,
1190761212786296921,
1242322906317331918,
1274046068187854430,
1363000889313568791,
1284011990219758019,
1282782873549667415,
1156458639008990208,
1159757168520466548,
1207290333219567213,
1860674065565617358,
1208353459784728787,
1284813442390204624,
1186832814164268461,
1192817423650171943,
1217478907000144329,
1234329610747982146,
1294799452817783813,
1240096359339724943,
1163251640347712973,
1211590370406706309,
1212633894976766087,
1281514985925657699,
1252351542176100667,
1199141820089595481,
1321158919146457143,
1864053770161292735,
1183564990546795620,
1196859116703909098,
1190770019625143735,
1365813398362660294,
1339914670069316166]

def segment0_20 : List Nat := [
1189035287669413162,
1341384540885787056,
1857133756001104046,
1533858674798543059,
1384105942688224256,
1290324431935143502,
1162308204310341851,
1495741063488690810,
1545313387383738480,
1534614843403796599,
1753179080508425693,
1852112022209385494,
1540240545610746986,
1398540864212006991,
1197076219076566123,
1755420321472083090,
1718405269278974049,
1544876094117100990,
1300479393513078899,
1163214282564216071,
1160977118668641335,
1158601954344594642,
1327651963745615481,
1235112324512206851,
1232863180104512518,
1622672526362889228,
1291496474832079137,
1293749274320985113,
1229503701823145995,
1712998858693592188,
1807287278239296707,
1253141515189045297,
1538677034708403286,
1635224715787554956,
1589882879870018724,
1593485408327994422,
1625108299299463231,
1174500942152208535,
1634003352729042322,
1871497887873406587,
1653408692653637843,
1759162021053710678,
1287286488165607872,
1159757168653752320,
1272344962774643309,
1164553251464535571,
1176658941918082115,
1195088003258659927,
1309908812031875503,
1269574206359689749,
1221633601876009374,
1383226627556673846,
1199150614937914421,
1185050439564957917,
1224120445076475507,
1323194135097646632,
1598868232316468740,
1259907399436905987,
1362821615350704621,
1270627877797382595,
1441591985545774526,
1306594976388513270,
1369564912643443121,
1363548705885624874,
1289156492967374985,
1283529648951776374,
1852112022209157124,
1750890979611147308,
1622672526362889228,
1414656070793802781,
1160976532209118844,
1645016995039552657,
1760012934129740876,
1861173611026920525,
1196864623941386877]

def segment0_21 : List Nat := [
1627205999701042219,
1755420269719411754,
1856643618637816867,
1387162817998835326,
1400685528940267576,
1214891136510243957,
1642730338529633298,
1858892109279749154,
1174500884894716055,
1248952209460473969,
1854373002554205246,
1176754069909919751,
1762194354319940715,
1601179772444393504,
1246476081217122571,
1872623783484235081,
1348951863133960817,
1273481003672797509,
1278059365821383801,
1504334688350655635,
1810773648139172045,
1815143396323585146,
1396295221087890670,
1266733289030504610,
1488884221071389837,
1636061290496595076,
1353515774890912936,
1873787729159286961,
1348951863133960819,
1273481003672797509,
1278059363782952057,
1176727493681435723,
1819560137707674663,
1212788341093752860,
1815143398352581650,
1274774121811987494,
1398470166683279523,
1640547321486808156,
1488884221071387762,
1636061290496595076,
1353515774651837608,
1874913629066129585,
1831367926725652699,
1256504766786287840,
1274994891632647205,
1196363305038414421,
1403577359990449204,
1300479263709987027,
1428896879853298689,
1248706129016480781,
1411198110011931685,
1291496380296187907,
1814039267520934994,
1336613801946104901,
1181139718986100873,
1647234467367607320,
1228368460281619456,
1278059646122439709,
1413077194688922818,
1857312181940497488,
1833058081634373248,
1158692379673239607,
1302676557120289904,
1330934785434098803,
1829684185228483601,
1636045242175460591,
1422220578772201615,
1818614481526419073,
1266733694025166992,
1671523347126114393,
1154047528122142132,
1156799535898440825,
1246508723998822516,
1231043336458144873,
1225335413791663217]

def segment0_22 : List Nat := [
1196854849043500057,
1384229112671895991,
1290923726975565390,
1414601153760640219,
1497684546039158892,
1258067067354122631,
1605595959060157660,
1190579183486567823,
1219349722725305988,
1157552650931143811,
1246508724004144246,
1231043336458144873,
1225335413791663217,
1318937937398751257,
1218247995220335637,
1204269803654611179,
1194677671742746053,
1876434256053455279,
1316182538292587742,
1215352957480015881,
1261696198114938485,
1351722323035583056,
1196352402040571957,
1335554959160353203,
1290322074184807636,
1189452816474805289,
1451711700433667500,
1536158914619689360,
1153048086089913741,
1428896864877536257,
1417571778115760265,
1285782216218238061,
1291496508097629194,
1271232388594254917,
1397611447533657475,
1399853353430924359,
1426581411619632377,
1481926697399495736,
1533608715100474579,
1520139828735383145,
1278495720538649891,
1201476149915712721,
1483974599353882665,
1264768372661453413,
1218904661536386070,
1225335413736336619,
1157552651384229913,
1164777585810342006,
1257948361316893763,
1437898678481486037,
1594915554081316960,
1445075631451013224,
1343253978353900134,
1224403359928338935,
1473242318440368678,
1882687281294875811,
1282632229448175241,
1371505521215931392,
1256850764709731553,
1243247555661370405,
1176687607691732075,
1194673340643671127,
1299331405796545967,
1318785106059601341,
1156642381264624661,
1286981661117911156,
1351141491547931065,
1196047704001689653,
1236586839862826419,
1301652543740727614,
1171407719377159237,
1352361928890024068,
1349284519948188060,
1400208378905710017,
1289156492967234782]

def segment0_23 : List Nat := [
1273481003672945669,
1406462633700846745,
1854372635309358228,
1651834894752881714,
1856643075312582853,
1654089941571281955,
1181139718986100873,
1504334714150444056,
1235112324512206851,
1232863083468796934,
1507705426130953335,
1859995016602670188,
1821958945593978964,
1658642031464946861,
1268908035976336393,
1508787884441009246,
1819657992161286233,
1669781089241064499,
1659691305851616405,
1888272027479339146,
1154047528215486684,
1264768372790384761,
1885001664385050646,
1319802289484007643,
1609140884301150319,
1235150719502456037,
1164310250463956209,
1315587805586420803,
1314015555765284078,
1282632228827921900,
1168781973923038208,
1296006473313208943,
1187869528001025467,
1299331406141361777,
1225335413791663549,
1156808350813413401,
1159757168520466548,
1286981661469226605,
1320743282274248121,
1190765625869403583,
1247950244407156172,
1390494267724658268,
1390932898811656643,
1631718266496876659,
1856643075312582853,
1196865077059816502,
1627205778471935105,
1181139718986100873,
1674287422638775320,
1283529663749051539,
1852112022209157124,
1232863083468717100,
1622672526363085930,
1253140983404647499,
1665261510252215333,
1402462934556771414,
1160976532209115789,
1760012921135441041,
1861173611026920525,
1857743131348772897,
1819560341779398921,
1212787768654445727,
1629610837855493198,
1634842425864670246,
1734180942373220449,
1625107893246631218,
1403556982137728293,
1289156756036911219,
1387162788285331504,
1512187039996679566,
1424343684123590853,
1228367920187428867,
1177800528014586909,
1422089912996572218,
1408599975792986168]

def segment0_24 : List Nat := [
1278059462511400023,
1230653045761692807,
1176727378823918709,
1486369631584574503,
1248952944681359549,
1514583227641410622,
1239947087666522278,
1194800986783535342,
1350305197549729132,
1616987071085727776,
1282644789052846288,
1158684046378784768,
1235150719502455953,
1164310250463956209,
1264768372781904963,
1610308563441346582,
1220741641211550931,
1226794422466791644,
1207456341878154699,
1187869528084759758,
1299331406141361777,
1179970659221049789,
1153264681569291895,
1155671432157468745,
1254374701389700167,
1602266711767529699,
1259414895847421031,
1161488502556287295,
1411887338962899572,
1348985438826837586,
1212742689713300929,
1236894622449518691,
1448237375911191872,
1209312282108033606,
1270520906165386695,
1294114417767754178]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 10 keys) 10 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1285910735595097395,
1207092247151254773,
1155246982560747726,
1409887298837807175,
1160273986663328161,
1264741910531155565,
1218251255736060950,
1180551240135777515,
1193594850527786615,
1235157323994920995,
1214308477251615985,
1233092831540706851,
1198223643042170095,
1305389808377458757,
1195768392614716469,
1185050439672027571,
1204968016243736179,
1231744549390546949,
1215452081137338805,
1508263879581433461,
1490782838740678124,
1195040848810725461,
1262608819512552879,
1332507225975038492,
1483275624011442577,
1498572902325523883,
1498572998774577267,
1498573095412486259,
1498573192050655347,
1498573398209778803,
1893763771780449395,
1692227784755338357,
1692227786904026319,
1693353781446891727,
1693353783595781417,
1694479777911165225,
1694479780059340163,
1695605884249760131,
1695605886398649923,
1899393301390973507,
1537979504115540087,
1537979519337826513,
1537979527733859537,
1537979553709190353,
1539105406168783057,
1539105421391118547,
1539105429786887379,
1539105455762119891,
1696731511444134099,
1696731524125843755,
1697857413497644331,
1697857426181021997,
1611163191525623085,
1611163240724326789,
1611163253614472581,
1612289093579207045,
1612289142777270663,
1612289155669590407,
1905023309897361799,
1906149211950705221,
1153163631948658247,
1422545092072414878,
1600642902627956198,
1652230781199068833,
1406733029745288680,
1276929052838708396,
1301565702657005624,
1312809609321490541,
1604850899281271866,
1654326779116002430,
1540345904062987543,
1395528978790351068,
1422544986203901602,
1535141696426456550,
1665749607886706156]

def segment1_1 : List Nat := [
1391972059943521340,
1199217583314736220,
1539151514387464398,
1326322315957838883,
1192367736257380433,
1424343656285871230,
1429954949417364556,
1181097614337353837,
1540240365866808419,
1216043700570236961,
1400997716335169587,
1400997716342510841,
1400997716170358141,
1400997716172455977,
1392355554835994642,
1922137873890631146,
1940147876697997577,
1934333482925818201,
1926578627415114175,
1928738070400598475,
1917438389401944691,
1613490553777815674,
1300479395297755264,
1297486392975859793,
1297486392979866660,
1297486392981964830,
1193075669601007659,
1197378058613092745,
1197378058720039978,
1199630958057930882,
1199630958234093603,
1919659628956408863,
1923329145108605191,
1925649116867902793,
1516944584761960779,
1435815049239511311,
1304133302642486604,
1928046054012379635,
1929167349116024265,
1932729978497714803,
1702848266176747117,
1180452248664857017,
1308986193051944567,
1348158620667302300,
1270508962943552519,
1225006022721345208,
1935448863938982585,
1229840786875840186,
1300709809917764285,
1707248737803659966,
1941431521809771861,
1942177347556876631,
1543254730275453160,
1153441471]

def segment1 : List Nat := segment1_0 ++ segment1_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 10 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_138697.Certificate

namespace PEqualNP.Outside.L_meta_138697.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138697.Certificate

def row (j : Fin 6) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[13,14,42,48,81,134] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) := C.size ≤ 3 ∧ ∀ j : Fin 6,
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
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact13 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact14 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact15 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

theorem fact16 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all

set_option maxHeartbeats 3000000 in
theorem fact17 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact18 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact24 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact25 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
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
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 104 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 106 then (selected C (row 1) 2 true) else (if n < 107 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 110 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 112 then (reach C (row 1) 0) else (if n < 113 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 116 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 118 then (selected C (row 1) 0 true) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 4)) else ((selected C (row 1) 2 true) && (bare C 2 true 4))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 4)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 4)) else ((selected C (row 1) 0 false) && (bare C 0 false 4)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 4)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 149 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 2 true) else (if n < 152 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 154 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 155 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 2) 0) else (if n < 158 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 160 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 161 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 0 true) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 0)) else ((selected C (row 2) 2 true) && (bare C 2 true 0)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 0)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 0)) else ((selected C (row 2) 0 false) && (bare C 0 false 0)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 0)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 2)) else ((selected C (row 2) 2 true) && (bare C 2 true 2)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 2)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 2)) else ((selected C (row 2) 0 false) && (bare C 0 false 2))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 2)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 194 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 196 then (selected C (row 3) 2 true) else (if n < 197 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 200 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 202 then (reach C (row 3) 0) else (if n < 203 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 206 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 208 then (selected C (row 3) 0 true) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 1)) else ((selected C (row 3) 2 true) && (bare C 2 true 1)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 1)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 1)) else ((selected C (row 3) 0 false) && (bare C 0 false 1)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 1)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 3)) else ((selected C (row 3) 2 true) && (bare C 2 true 3)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 3)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 3)) else ((selected C (row 3) 0 false) && (bare C 0 false 3)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 3)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 6)) else ((selected C (row 3) 2 true) && (bare C 2 true 6))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 6)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 6)) else ((selected C (row 3) 0 false) && (bare C 0 false 6)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 6)) else (if n < 239 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7)))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 242 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 244 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 245 then (reach C (row 4) 2) else (selected C (row 4) 2 false)))) else (if n < 249 then (if n < 247 then (selected C (row 4) 2 true) else (if n < 248 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 250 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 251 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true))))) else (if n < 258 then (if n < 255 then (if n < 253 then (reach C (row 4) 0) else (if n < 254 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 256 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 257 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false)))) else (if n < 261 then (if n < 259 then (selected C (row 4) 0 true) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else (if n < 266 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 268 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2))))) else (if n < 273 then (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 275 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 278 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 280 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5))))) else (if n < 285 then (if n < 283 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 284 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 286 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 287 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7)))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 290 then (reach C (row 5) 2) else (selected C (row 5) 2 false))) else (if n < 292 then (selected C (row 5) 2 true) else (if n < 293 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false))))) else (if n < 297 then (if n < 295 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 296 then (selected C (row 5) 1 false) else (selected C (row 5) 1 true))) else (if n < 298 then (reach C (row 5) 0) else (if n < 299 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else ((selected C (row 5) 1 true) && (wire C 1 0 true)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else (if n < 302 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (selected C (row 5) 0 false))) else (if n < 304 then (selected C (row 5) 0 true) else (if n < 305 then ((selected C (row 5) 2 false) && (bare C 2 false 0)) else ((selected C (row 5) 2 true) && (bare C 2 true 0))))) else (if n < 309 then (if n < 307 then ((selected C (row 5) 1 false) && (bare C 1 false 0)) else (if n < 308 then ((selected C (row 5) 1 true) && (bare C 1 true 0)) else ((selected C (row 5) 0 false) && (bare C 0 false 0)))) else (if n < 310 then ((selected C (row 5) 0 true) && (bare C 0 true 0)) else (if n < 311 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else ((selected C (row 5) 2 true) && (bare C 2 true 3)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 323 then (if n < 317 then (if n < 314 then (if n < 313 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else ((selected C (row 5) 1 true) && (bare C 1 true 3))) else (if n < 315 then ((selected C (row 5) 0 false) && (bare C 0 false 3)) else (if n < 316 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else ((selected C (row 5) 2 false) && (bare C 2 false 4))))) else (if n < 320 then (if n < 318 then ((selected C (row 5) 2 true) && (bare C 2 true 4)) else (if n < 319 then ((selected C (row 5) 1 false) && (bare C 1 false 4)) else ((selected C (row 5) 1 true) && (bare C 1 true 4)))) else (if n < 321 then ((selected C (row 5) 0 false) && (bare C 0 false 4)) else (if n < 322 then ((selected C (row 5) 0 true) && (bare C 0 true 4)) else ((selected C (row 5) 2 false) && (bare C 2 false 5)))))) else (if n < 328 then (if n < 325 then (if n < 324 then ((selected C (row 5) 2 true) && (bare C 2 true 5)) else ((selected C (row 5) 1 false) && (bare C 1 false 5))) else (if n < 326 then ((selected C (row 5) 1 true) && (bare C 1 true 5)) else (if n < 327 then ((selected C (row 5) 0 false) && (bare C 0 false 5)) else ((selected C (row 5) 0 true) && (bare C 0 true 5))))) else (if n < 331 then (if n < 329 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else (if n < 330 then ((selected C (row 5) 2 true) && (bare C 2 true 6)) else ((selected C (row 5) 1 false) && (bare C 1 false 6)))) else (if n < 332 then ((selected C (row 5) 1 true) && (bare C 1 true 6)) else (if n < 333 then ((selected C (row 5) 0 false) && (bare C 0 false 6)) else ((selected C (row 5) 0 true) && (bare C 0 true 6)))))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else part13 C n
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
    toClause (andIntro (selected C (row 0) 1 false) (wire C 1 0 false))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (fact9 C (row 0)),
    toClause (fact10 C (row 0)),
    toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (singleOff _ (hc 0)),
    toClause (fact13 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 1))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (fact13 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact21 C (row 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 1)),
    toClause (fact9 C (row 1)),
    toClause (fact10 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (fact11 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 1)),
    toClause (fact12 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (fact26 C (row 1)),
    toClause (fact27 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact13 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 3 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 1) 4 h.1 (h.2 1).1 ((h.2 1).2 4 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 5))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact17 C (row 2)),
    toClause (fact18 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2)),
    toClause (fact5 C (row 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact19 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact22 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (fact24 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact27 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 0))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 ((h.2 2).2 0 (by decide))),
    toClause (fact13 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 2))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 ((h.2 2).2 2 (by decide))),
    toClause (fact28 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 4))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 2) 4 h.1 (h.2 2).1 ((h.2 2).2 4 (by decide))),
    toClause (fact13 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3)),
    toClause (fact5 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (fact25 C (row 3)),
    toClause (fact26 C (row 3)),
    toClause (fact27 C (row 3)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 1))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 3) 1 h.1 (h.2 3).1 ((h.2 3).2 1 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide)))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 ((h.2 3).2 3 (by decide))),
    toClause (fact13 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 4 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact13 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (andLeft (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 0 true))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (fact24 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact27 C (row 4)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 1))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 ((h.2 4).2 1 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (fact13 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 4 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 4 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 5)),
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
    toClause (fact16 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide)))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact17 C (row 5)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 5)),
    toClause (fact6 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact20 C (row 5))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact21 C (row 5)),
    toClause (andLeft (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (fact24 C (row 5)),
    toClause (fact12 C (row 5)),
    toClause (fact25 C (row 5))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact26 C (row 5)),
    toClause (fact27 C (row 5)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 5) 0 h.1 (h.2 5).1 ((h.2 5).2 0 (by decide))),
    toClause (fact13 C (row 5) 1 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 1 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 5) 1 h.1 (h.2 5).1 (by decide)),
    toClause (fact29 C (row 5) 1 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 1 h.1 (h.2 5).1 (by decide)),
    toClause (fact30 C (row 5) 1 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact14 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact29 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact30 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 3))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 5) 3 h.1 (h.2 5).1 ((h.2 5).2 3 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 5) 4 h.1 (h.2 5).1 ((h.2 5).2 4 (by decide))),
    toClause (fact28 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact29 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact30 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc, satBlock26 C h hc, satBlock27 C h hc, satBlock28 C h hc, satBlock29 C h hc, satBlock30 C h hc, satBlock31 C h hc, satBlock32 C h hc⟩
end PEqualNP.Outside.L_meta_138697.Graph

namespace PEqualNP.Outside.L_meta_138697.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 6, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 6, v ∈ row j := by decide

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
end PEqualNP.Outside.L_meta_138697.Graph

theorem PEqualNP.Outside.L_meta_138697 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138697.Graph.ruleOut C small sep
