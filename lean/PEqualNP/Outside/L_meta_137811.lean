import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137811.Graph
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

end PEqualNP.Outside.L_meta_137811.Graph

namespace PEqualNP.Outside.L_meta_137811.Graph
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
end PEqualNP.Outside.L_meta_137811.Graph

namespace PEqualNP.Outside.L_meta_137811.Certificate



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

end PEqualNP.Outside.L_meta_137811.Certificate

namespace PEqualNP.Outside.L_meta_137811.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [124,119,105], [122,113], [122,125], [123,128,130], [131], [135,128], [134,129,99], [137,130], [139,118], [139,102], [138,119,103]]
def block1 : List (List Nat) := [[141,120], [133,110,134,136,138,140], [132,111], [132,135], [132,139], [133,142,144], [132,143], [145], [119,67], [129,35], [143,3], [119,69], [129,37], [143,5], [119,71], [129,39]]
def block2 : List (List Nat) := [[143,7], [147,118], [147,72], [149,120], [151,128], [151,40], [153,130], [155,142], [155,8], [157,144], [146,148,150,152,154,156], [159,118], [159,74], [161,120], [163,128], [163,42]]
def block3 : List (List Nat) := [[165,130], [167,142], [167,10], [169,144], [158,160,162,164,166,168], [171,118], [173,120], [175,128], [175,44], [177,130], [179,142], [181,144], [170,172,174,176,178,180], [183,78], [185,120], [187,128]]
def block4 : List (List Nat) := [[187,46], [189,130], [191,142], [193,144], [182,184,186,188,190,192], [195,80], [197,120], [199,128], [201,130], [203,142], [203,16], [205,144], [194,196,198,200,202,204], [207,114], [206,115], [207,208,210]]
def block5 : List (List Nat) := [[206,209], [206,211], [209,211], [215,208], [215,104], [217,210], [217,108], [216,211,109], [213,112,214,216], [212,217], [213,218,220], [212,219], [212,221], [219,221], [225,218], [225,98]]
def block6 : List (List Nat) := [[224,219,99], [227,220], [227,100], [226,221,101], [229,208], [229,102], [228,209,103], [231,210], [231,106], [230,211,107], [223,110,224,226,228,230], [222,111], [222,225], [222,227], [222,229], [222,231]]
def block7 : List (List Nat) := [[223,232,234], [222,233], [222,235], [233,235], [237,208], [237,66], [239,210], [239,82], [241,218], [241,34], [243,220], [243,50], [245,232], [245,2], [247,234], [247,18]]
def block8 : List (List Nat) := [[236,238,240,242,244,246], [211,85], [219,37], [221,53], [233,5], [235,21], [211,87], [219,39], [221,55], [233,7], [235,23], [209,75], [211,91], [219,43], [221,59], [233,11]]
def block9 : List (List Nat) := [[235,27], [273,208], [273,78], [275,210], [275,94], [277,218], [277,46], [279,220], [279,62], [281,232], [281,14], [283,234], [283,30], [272,274,276,278,280,282], [297,114], [296,115]]
def block10 : List (List Nat) := [[297,298,300], [296,299], [296,301], [299,301], [305,298], [305,104], [307,300], [307,108], [306,301,109], [303,112,304,306], [302,307], [303,308,310], [302,309], [302,311], [309,311], [315,308]]
def block11 : List (List Nat) := [[315,98], [314,309,99], [317,310], [317,100], [316,311,101], [319,298], [319,102], [318,299,103], [321,300], [321,106], [320,301,107], [313,110,314,316,318,320], [312,315], [312,317], [312,319], [312,321]]
def block12 : List (List Nat) := [[313,322,324], [312,323], [312,325], [299,67], [301,83], [309,35], [311,51], [323,3], [325,19], [327,298], [327,68], [329,300], [329,84], [331,308], [331,36], [333,310]]
def block13 : List (List Nat) := [[333,52], [335,322], [335,4], [337,324], [337,20], [326,328,330,332,334,336], [339,70], [341,300], [343,38], [345,310], [347,322], [349,324], [338,340,342,344,346,348], [299,73], [301,89], [309,41]]
def block14 : List (List Nat) := [[311,57], [323,9], [301,93], [309,45], [311,61], [325,29], [375,298], [377,96], [379,308], [379,48], [381,310], [383,322], [385,32], [374,376,378,380,382,384], [387,114], [386,115]]
def block15 : List (List Nat) := [[387,388,390], [386,389], [386,391], [389,391], [395,388], [395,104], [397,390], [396,391,109], [393,112,394,396], [392,113], [392,397], [393,398,400], [392,399], [392,401], [399,401], [405,398]]
def block16 : List (List Nat) := [[405,98], [407,400], [407,100], [406,401,101], [409,388], [409,102], [408,389,103], [411,390], [411,106], [410,391,107], [403,110,404,406,408,410], [402,111], [402,405], [402,407], [402,409], [402,411]]
def block17 : List (List Nat) := [[403,412,414], [402,413], [402,415], [413,415], [417,388], [417,66], [419,390], [419,82], [421,398], [421,34], [423,400], [423,50], [425,412], [425,2], [427,414], [427,18]]
def block18 : List (List Nat) := [[416,418,420,422,424,426], [391,85], [399,37], [401,53], [413,5], [415,21], [391,87], [399,39], [401,55], [413,7], [415,23], [441,388], [441,74], [443,390], [443,90], [445,398]]
def block19 : List (List Nat) := [[445,42], [447,400], [447,58], [449,412], [449,10], [451,414], [451,26], [440,442,444,446,448,450], [453,388], [455,92], [457,398], [457,44], [459,400], [461,412], [463,414], [463,28]]
def block20 : List (List Nat) := [[452,454,456,458,460,462], [389,79], [391,95], [399,47], [401,63], [413,15], [415,31], [477,114], [476,115], [477,478,480], [476,479], [476,481], [479,481], [485,478], [485,104], [487,480]]
def block21 : List (List Nat) := [[487,108], [486,481,109], [483,112,484,486], [482,487], [483,488,490], [482,489], [482,491], [489,491], [495,98], [494,489,99], [497,490], [497,100], [496,491,101], [499,102], [501,480], [501,106]]
def block22 : List (List Nat) := [[500,481,107], [493,110,494,496,498,500], [492,111], [492,495], [492,497], [492,501], [493,502,504], [492,503], [492,505], [479,67], [481,83], [489,35], [491,51], [503,3], [505,19], [481,85]]
def block23 : List (List Nat) := [[489,37], [491,53], [503,5], [505,21], [507,478], [507,70], [509,480], [509,86], [511,488], [511,38], [513,490], [513,54], [515,502], [515,6], [517,504], [517,22]]
def block24 : List (List Nat) := [[506,508,510,512,514,516], [519,478], [521,88], [523,488], [523,40], [525,490], [525,56], [527,502], [529,504], [518,520,522,524,526,528], [543,478], [545,92], [547,488], [547,44], [549,490], [549,60]]
def block25 : List (List Nat) := [[551,502], [553,504], [553,28], [542,544,546,548,550,552], [479,81], [481,97], [489,49], [503,17], [505,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25
def keys_0 : List Nat := [
1256729917569107151,
1173568190951851090,
1544075015031933362,
1157807743969543196,
1289181065460590608,
1654248522583665815,
1652132900409647214,
1577557754065243575,
1561750091728055726,
1648713744616300967,
1634030634380993969,
1316667532377515176,
1368448248900146604,
1723827967857074256,
1484179384428641518,
1305210843602104615,
1326577584383840653,
1488540022534773143,
1346719514357957920,
1219528854180418755,
1714977616425955565,
1272525559159663727,
1379356306112098544,
1329879241441991808,
1232904608482899124,
1199191219630043243,
1668833493837165770,
1392012936825904222,
1439175314606580041,
1453745081499862391,
1332251259695209842,
1509223042326321469,
1406296610704751894,
1337963205276795937,
1213760837348640782,
1683741532485635122,
1463067850599527899,
1433523897979170104,
1701767339888153971,
1252014305416969605,
1496949968805851225,
1364796841549556247,
1308410434193510707,
1374189631185389819,
1425966699713257751,
1309625209718955545,
1170051958310066668,
1205938291177711747,
1403091332575070216,
1239810673117236262,
1238667002724554925,
1191399004421837999,
1530472170812422480,
1246414181263365620,
1359161522226562172,
1489759699013464341,
1451567829454421208,
1743183826397814999,
1449450251894397208,
1548281003302666593,
1225060729092511101,
1242023840999150640,
1165545028884521334,
1235150740880684052,
1564272374593149958,
1515814555321948608,
1566477914569417072,
1606066945991705055,
1408]

def keys : List Nat := keys_0

def proof_0 : List Nat := [
1627058625338074278,
1628184525244904878,
1629310425151714647,
1630447156966114735,
1631573056872932789,
1632698956779812005,
1633824856686667186,
1634939924685948017,
1636076656500315248,
1153119608008517993,
1540706252088325550,
1317779120255402121,
1153146022082580674,
1285906338004805042,
1317414409958797312,
1644939931562432660,
1156299399050483865,
1156299411731963025,
1156299424593797265,
1156299373009101969,
1156299385906587793,
1382605245695585425,
1382605297280282745,
1156320132918080633,
1312963226149948416,
1500253979958983885,
1224223788184453649,
1289312656262747639,
1212949410857799835,
1405264930916261199,
1315217235034700085,
1317463528498676935,
1318508249005441218,
1461494327757976656,
1554993337368465707,
1406772546073057607,
1301870388967561512,
1504564028919569493,
1210918880378096137,
1526089635099770166,
1156765418105651718,
1462743375130185728,
1500253980193732643,
1187278276753686033,
1160015709509885071,
1433315998589771812,
1558438367850420526,
1244306701787682315,
1170146650386442353,
1503535032286161987,
1217670979949471833,
1563213072670451107,
1691597618257356266,
1630324413591525680,
1532405097844178947,
1737604764622195776,
1247511742622543298,
1486290648222183587,
1664279196415259830,
1630324413591525674,
1374881236683587587,
1721553086668901651,
1732798979696497698,
1496570783491832862,
1689153397888350659,
1622586109937665172,
1726151001770150095,
1376010339413696737,
1297195149059993826,
1196860264669072426,
1728267896665574457,
1209244537501161479,
1527079210615023635,
1264385599050108330,
1209573927283691677]

def proof_1 : List Nat := [
1225149653019818321,
1268091437399987523,
1460654093597165869,
1316342026637150355,
1521095509388238132,
1554070015605838848,
1249877540840350839,
1492260835643359346,
1312958723785755667,
1162085966443330765,
1250074452040899717,
1203716743982219378,
1243348708558569575,
1509059156958795077,
1504300466441574507,
1324613594812317193,
1500045514372256237,
1356163262369000977,
1506493664539591883,
1558387331796773929,
1258975053707582987,
1318539010714519958,
1563275896196193360,
1607166378550549005,
1156299207568831820,
1338907371416588433,
1162085966430771389,
1250074452040899717,
1203716743982219378,
1323010617355993191,
1243348708534345211,
1509059156958795077,
1206391922654206059,
1191748804048740857,
1192450076481473029,
1671203855258525187,
1226197371830929739,
1303092897722274183,
1343399979962695165,
1245386257843156154,
1164626197841209743,
1434959437065452031,
1527231846673304676,
1521095172210822445,
1620372719744208333,
1678099294149059754,
1152925344878596195,
1374881236683736067,
1710751561892224063,
1302675141887042926,
1381677689754229776,
1377134441289352209,
1763510206784376175,
1571919511257432211,
1316180289637076269,
1505633089219791936,
1192630712045729136,
1313958718923326507,
1309446999639200776,
1257882073270886493,
1422075476513500476,
1283526142054663489,
1268938744991438849,
1527231792633066527,
1222008327061690419,
1771448716354440224,
1406396424993885240,
1417721538332032090,
1683242616292103378,
1329796641635454066,
1492226746009932900,
1735049682129069219,
1719318788884993104,
1327569184651480099,
1284878652862172224]

def proof_2 : List Nat := [
1692531153184453839,
1724163033338971387,
1297156700617831557,
1728267391871261722,
1526723022463249414,
1306158297019557907,
1264545027791522835,
1187058046565716125,
1171057978037510287,
1289721679931571335,
1679085154744729755,
1463099283167330651,
1465180011224942627,
1567715580294760761,
1336774542189090109,
1406374834062448969,
1154375301766054184,
1684420274811062390,
1320842512141801575,
1686029775502770593,
1182335756868359507,
1164289373618853927,
1269253140163029503,
1689214900633038229,
1189061748565512502,
1181516772460830771,
1185005259811999143,
1437100390199891030,
1360541393423006115,
1161272391428647327,
1152925126687326685,
1374881236683721780,
1361395709413360804,
1334315811707462767,
1467112687209074724,
1629204707786676275,
1705853138788142136,
1281368969912301821,
1228373417742422016,
1587614780669461653,
1422075443181744309,
1496570886489541689,
1633731607655369864,
1368152184732138526,
1291500865462676660,
1371506790414609616,
1330939229811885137,
1240926744051007635,
1274751205976909946,
1693553795476624479,
1460340976538589438,
1598981379413477631,
1594479072572317952,
1626941186095746295,
1630310812241609771,
1616979480740614164,
1417741095386980562,
1411891981231350881,
1316180289637365069,
1309447023241608222,
1283526016297640029,
1613625783380727809,
1622585664949425305,
1422075443181499423,
1431100166001560633,
1304935703430736942,
1210377640100550707,
1426577185333015657,
1467112693662391321,
1297561596886187083,
1626940864868682761,
1609024458308437035,
1616979445217140743,
1620321714758197458,
1403059312389408961]

def proof_3 : List Nat := [
1660793923881381076,
1411977921543170142,
1389577507798543400,
1388308670170889254,
1649527221728144452,
1463683548775203884,
1601114379429277729,
1156630491395750994,
1314150743777792000,
1340028874210316485,
1280329733935054009,
1316517142114341025,
1569969590454223179,
1412210807924968509,
1153046941584684365,
1320754274235319412,
1251432411107056033,
1514437875670898050,
1268224051767192097,
1204733937391471915,
1192934174230642091,
1341130572997622275,
1212949410857799871,
1387244016637198671,
1244332859254271163,
1318602636347483249,
1290367235858291792,
1260000970074640458,
1358432666282678661,
1301840506638131680,
1361317481870824533,
1197391282802013580,
1209585938414627091,
1273425028389557572,
1198566044588914923,
1566727446832646427,
1169224366202019304,
1159017205125369253,
1261049688275200510,
1262572777965356047,
1166872309220317465,
1249150895479975190,
1405567719389465024,
1226105116880507288,
1519291083210886535,
1258984870746723771,
1307252313435498902,
1413489452629740944,
1349317453811987855,
1470971187275269567,
1608228409895750080,
1613625672853461216,
1213786596427666585,
1604545043622892823,
1467112693879430394,
1411977879560322123,
1259924002891503811,
1255453387402908738,
1460341031286623271,
1652857643494468677,
1445746067769440362,
1316180289637365047,
1313958534431710212,
1486290280888013832,
1285778917680072790,
1410921247914695725,
1419794315295656975,
1384944291380534422,
1624736494421888042,
1633731607655369864,
1719318571953273883,
1530156594401643555,
1426577086799203360,
1297563714313427993,
1264404324672379930]

def proof_4 : List Nat := [
1424311113216424970,
1630311196663186566,
1414361622996307988,
1605745918649318496,
1417741317729954972,
1658666551403111521,
1523356959380892712,
1721586740966539266,
1712744976473396258,
1249780228387505478,
1615880997989391397,
1387186998797069637,
1237423614008383582,
1649632715868618889,
1654031689079733479,
1618012141126089902,
1316180289637174401,
1334315811707462767,
1605745774724922464,
1304935727032843294,
1196860623249574929,
1283526043075345418,
1613625783380727809,
1587615070705228950,
1719318546195101775,
1593220015915011107,
1615881287695027459,
1387187046058430552,
1241972486890321029,
1460547695512988726,
1214983506211535994,
1730574427218937970,
1399632676726548856,
1417647918191499336,
1298617208477607948,
1157584536641473837,
1171082146902735175,
1309867004566455431,
1201373693407795515,
1182558847014820081,
1364932914918205479,
1250074452244535613,
1169939746776940658,
1323010617175473219,
1200322598856056315,
1376178549910726739,
1183592460940615999,
1225545385241541743,
1308312287856088387,
1246680264216872351,
1155535057794336195,
1329709803102062928,
1285207131077848376,
1324626774762496320,
1410177943604460013,
1159110798872013297,
1216028053380025856,
1328817202513596659,
1520458765644770315,
1727674166117106045,
1186857934219381879,
1203739857366556815,
1323010617450435687,
1192881123457265147,
1448467074951540227,
1191757763374487021,
1156299207864354073,
1364932914725261457,
1250074452244535613,
1169939746776940658,
1217189104296547395,
1306394849061214627,
1162085966684403731,
1225127550010813573,
1182748024530588995]

def proof_5 : List Nat := [
1172100295632640039,
1169048048629721187,
1696149768473030053,
1181533004146846109,
1449597250487526450,
1167651804121789937,
1176921698457356617,
1285207131158639636,
1577502487887372608,
1576568288472066549,
1527138208766509384,
1521095172528849270,
1584561477689375782,
1177771008596458549,
1417647643321992575,
1471595520581830016,
1500230094367877505,
1602463755223994374,
1464873073373310186,
1598981575880585427,
1604543028282849404,
1593447736531199163,
1153192307988742628,
1486290426933640230,
1285778917680072790,
1246417630872538127,
1213786596427676730,
1401872982205761750,
1426577276626420861,
1497807632104447035,
1594479101867339961,
1192574719496606026,
1464912585851714642,
1414361483244195860,
1492355456734308392,
1374881157132320771,
1281368969912202382,
1381677251365925045,
1371506829057721625,
1693554085485166739,
1764637402949846402,
1291500778339553280,
1699175486798820480,
1582316313831916625,
1489678312464807141,
1773642538133347717,
1695895942418730048,
1700283734802541943,
1274755497004144101,
1189372843000201601,
1500062057393076553,
1768013646531175790,
1152925126632021479,
1338818307529247796,
1383887327837987951,
1370400709644838054,
1486290680522712454,
1313958591189862486,
1363693624412535975,
1591001105901476009,
1726035436970055768,
1377134133901750453,
1692390373759060114,
1577811385044664502,
1341116467115021444,
1236372407902702747,
1283526186978460726,
1293799862610024449,
1280237775470306395,
1528099470762630404,
1489678271484337302,
1174463464147901829,
1732798979696221258,
1731046373639654464,
1152925126880634885]

def proof_6 : List Nat := [
1365898205235135491,
1383887327838012580,
1343320811938940017,
1414197654261668868,
1168791238246149276,
1486290370164061280,
1313958397907945558,
1336613752532016282,
1388294038349838450,
1651771127422470215,
1377134133901750453,
1692390373759060114,
1523356959016190134,
1363693690865190999,
1591001105901476009,
1528099534860064856,
1283526043074958344,
1410920919195572225,
1530156594401229851,
1176651188255842338,
1660793983931415728,
1615796463028554850,
1602463545708023814,
1654031873800891626,
1655109389702628617,
1397432062363005043,
1337713181186854189,
1306247480028075201,
1192881123788634131,
1257840382128978435,
1217223236051314984,
1154471909539185059,
1323006073999874166,
1469641606156146171,
1244325229202855041,
1255578688839352433,
1260415446883147881,
1184542399647539589,
1593710451065494013,
1344778690166359320,
1174876558701603241,
1331995743776627178,
1160921782508611046,
1523379972707000740,
1318623759129870638,
1234286591560646956,
1281500914718462157,
1505888357531821282,
1264549529990991272,
1162085966388661405,
1397412338758336645,
1275809629799105837,
1163401099285120128,
1306397138406619171,
1178939277693728787,
1195107709639225483,
1386443751777627527,
1407502427212711026,
1203661014636168490,
1161153782677132391,
1364645689849664934,
1322932934952386870,
1463800882341991494,
1153047071319655900,
1156841704314510828,
1156471934109716480,
1171082146902734993,
1352536974282581127,
1172202657706775699,
1178939277765223523,
1165424179506333835,
1448034824074112114,
1203699430971147762,
1321107728445637661,
1165437261976988738]

def proof_7 : List Nat := [
1735553815799661682,
1264549529990991260,
1344783016600277149,
1397412338766739881,
1275809629799105837,
1178154212021773440,
1306405806629984293,
1212949411092543507,
1580787736300783951,
1177021888976730604,
1286142734044858705,
1189007515210272155,
1449498300883509299,
1437078718896938481,
1156299208090066312,
1180115832153411729,
1289312656052720123,
1266799213775381659,
1164223412680373398,
1172210254412259839,
1159717609930894435,
1183674048464457035,
1192881123486620783,
1194948194802401795,
1165866085470193751,
1174441146722554994,
1203645386323920362,
1155524283054723175,
1329709803102062928,
1324405862278707512,
1467594280813210093,
1320790541892743561,
1521095619971806307,
1327569184651471896,
1321917699333600473,
1728267394023030893,
1194604442475858953,
1174463489850551302,
1732798979696405550,
1631616241751100480,
1624951062748730861,
1503111613720729607,
1730529405148048457,
1517768595471679490,
1735442197158094318,
1320790697584885763,
1492056321707635811,
1530156594401453219,
1318623571027835934,
1194604127969237093,
1176651705759378438,
1211508238665991189,
1705853188117513351,
1401861383589971207,
1502006794681343035,
1177770728372620320,
1617224678206844031,
1169916040670772362,
1728267394023187553,
1264404432053998600,
1192338138683915497,
1431100166001378347,
1259923926473096219,
1462587277697222674,
1486435740748466187,
1285779113338064896,
1693772484464151875,
1246683704224625695,
1414361442450390074,
1658666305608232092,
1388308478108604506,
1651771322818194500,
1204829925330407436,
1308745644422608973,
1204013967515779072]

def proof_8 : List Nat := [
1165435047921347703,
1152925223494877298,
1152925226715582856,
1320790710570599427,
1343321179066539012,
1516657716252284016,
1530156787673742366,
1341116280397239304,
1304935733491403811,
1523522117777341467,
1297156700617460913,
1264404326833495066,
1728267787093486598,
1605745489108955529,
1593694165356799073,
1603432536475069635,
1212742692926192763,
1527886306896796796,
1417625651956236290,
1735049443751224398,
1693499787309477893,
1462778686329802055,
1587614747433486543,
1237423787952259143,
1460547436725484639,
1200623013431773298,
1153388841204410438,
1153190937016405386,
1245300697199545738,
1428819758751946176,
1300472014789059625,
1177770917352422458,
1720412925395893424,
1633731607655369775,
1283526016219088914,
1419793939345561601,
1426577228220994626,
1625807419781585945,
1601270497129228524,
1298172534497431819,
1291501129620145383,
1293799851868748875,
1254328475363764257,
1396358003674012909,
1657586477983846638,
1173457134818827781,
1154174947982060930,
1419875329091174518,
1351104154894943447,
1206392991069064607,
1187898085363230739,
1316661957739219181,
1468212201985677620,
1175928868348931471,
1473868035231199474,
1190313932736346324,
1229581728627276218,
1593717258391257589,
1278255939001044992,
1247674239659655337,
1189005701422295489,
1411118775739281719,
1268026141138302045,
1351104155111069995,
1287355619924347295,
1529094292492154987,
1198216022964293069,
1176588576675105051,
1196204139945724241,
1167651731965779039,
1716050844982531401,
1208444700044822859,
1422168941681473540,
1221785183051699433,
1309760602250544409]

def proof_9 : List Nat := [
1432392379949762658,
1532590991538776109,
1533780313221683657,
1166872472424853962,
1492257314427759894,
1521095172601419164,
1620363503690990595,
1273524077954747490,
1658543041110410398,
1532372885587877922,
1489678080213603393,
1209651149773294634,
1510038840871803936,
1525601010593169909,
1157479326104762370,
1506582871887110430,
1304935689589232648,
1593518126346256401,
1265684225054527488,
1561784989395194005,
1153046861148342579,
1167651731801113716,
1266772726554670409,
1600041344134366362,
1602511137152265224,
1438107529907328305,
1316543183556175159,
1735465115465025867,
1428819914037133703,
1532372885587877922,
1192338034641909136,
1620363503691088939,
1273524077954747490,
1278073852904408222,
1417648105036645460,
1431100165908098088,
1283526016219088914,
1419793939345561601,
1259924250798986306,
1157479326104701991,
1415519119851446558,
1404139322618287112,
1408817587780987927,
1512323374742871085,
1265804304809520267,
1656281463939024161,
1420907972304030860,
1255453387402725538,
1463683548775203884,
1601114379429277729,
1153351969210141778,
1177770730511997956,
1417648105036610736,
1176651705759329320,
1431100165908153365,
1283526016219088914,
1419793939345561601,
1259924250798986306,
1523356958945725479,
1615796541512418388,
1413234296032967841,
1194604128106755472,
1424311016570784777,
1502006907305803254,
1401860887534424100,
1408627488275711111,
1420908152709471291,
1255453387402725538,
1651771275781358636,
1399632167935864865,
1468186914532381766,
1719437423409331290,
1153351968863938891,
1428820206122607657,
1283526016219088914]

def proof_10 : List Nat := [
1271241184735516673,
1422075475434626285,
1169915999012949049,
1417647644389696609,
1174365821085183016,
1228373749575965770,
1462586961987613727,
1192574330612273297,
1424311113216126186,
1425411725421990982,
1223988675038560386,
1396358076747174173,
1387157289477357580,
1593716903869145155,
1199352833018695680,
1217360645290227113,
1208096311707209123,
1234295364835705167,
1191513306426375190,
1206209358217689592,
1173657244046272531,
1154174947982060930,
1195966318678916214,
1167651731965779039,
1255515972640523593,
1155537783087150185,
1189007515210272076,
1181336243964847155,
1161066708512861607,
1453974620739973540,
1272504625516333268,
1228655878633404693,
1593716904270278865,
1199442945522061312,
1377428897755329961,
1241295888059515909,
1204733841861792789,
1217459552670254507,
1177832131442237859,
1169048048130597925,
1210806401627064741,
1735079960577598774,
1428820109459194247,
1283526016219088914,
1419793939345561601,
1248694760264268838,
1177771008596452365,
1417647643321977903,
1471595520581688394,
1158769823162200355,
1245800910095148129,
1194604128106755114,
1424311016570784777,
1211508215095046146,
1604556038727584800,
1420907972304030776,
1460340782169016482,
1204829744919698938,
1391906282971293766,
1280706072946287803,
1613973350571422905,
1211468719911469387,
1314150744172028035,
1280329733935054021,
1249081524621452449,
1315230478136067195,
1268224051767191751,
1173756217333615915,
1196229263068507522,
1184542399526902879,
1433310170594821629,
1416821088632144174,
1169020750868599003,
1391048467611195813,
1363895995875910764]

def proof_11 : List Nat := [
1292593700478774672,
1192893156229706007,
1274537816820342262,
1326533723009785999,
1281487556303713447,
1319636185760550046,
1202989061729475039,
1440336056525519121,
1380892321396237794,
1181538589359547807,
1459398825326157223,
1229483118233583896,
1165730834862380123,
1297166436250157170,
1244652848215583869,
1196190667707058289,
1396157676952525919,
1450598062408074728,
1332428955437832674,
1482119882765196774,
1363698198669093080,
1347771590024403344,
1166923972310331451,
1246404398517617946,
1297529279798782366,
1343320775368638855,
1723779318646215792,
1283526016219088914,
1293799862610024449,
1280237775470306395,
1384944302024723611,
1259924250798986306,
1726035436969937959,
1415519119851641997,
1469366628115811363,
1388294038349838450,
1255453388480726060,
1729388303573511237,
1695840613238810643,
1700284112382948468,
1274755569587346491,
1594479009486745785,
1201473973450395941,
1205929438165219515,
1182390912792594465,
1485106210107844620,
1593590611840307601,
1287355620033323008,
1334639149855229035,
1184542399780681839,
1220586860060997117,
1254813252759915009,
1442517758781696224,
1491995940185417214,
1338818316116951431,
1175462855605126257,
1615796541512383709,
1278073760475360375,
1174401911712320595,
1674657395651107914,
1658543417101443229,
1246417865264952549,
1512301599347948602,
1283526016219088914,
1419793939345561601,
1649527344163141711,
1403059312389461327,
1732820609442782408,
1388294038349838450,
1255453388480681202,
1670082727169682501,
1652857837109836875,
1501097299969880401,
1424523205481294974,
1502157443780898933]

def proof_12 : List Nat := [
1459607550684088376,
1470546660890534112,
1223988438955784505,
1510124544873043233,
1398444987390382092,
1405422699999758475,
1470546660890534114,
1153351737332262350,
1489678215840625893,
1663322916556963014,
1604783695547431974,
1202832125907643731,
1205929292228606461,
1508834815567523152,
1400684462951651340,
1491958556790358306,
1338818316116951431,
1307548175601665137,
1305297498725102926,
1185928865169870898,
1620413210458120349,
1606767223115300244,
1611427868348673142,
1415817278668254327,
1411198125063038013,
1459728371602918688,
1269335677319987244,
1339946383145335930,
1612670349766432090,
1211468719911469389,
1314150744172028035,
1280329733935054021,
1249081524621452449,
1315230478136067195,
1268224051767191751,
1173756217333615915,
1196229263068507522,
1184542399526902879,
1437831394622492157,
1270258199784620334,
1181405649751383531,
1391050455109397927,
1363895995875910764,
1272310052760406414,
1192893156227557653,
1274537816820342262,
1326533723009785999,
1281487556303713447,
1319636185760550046,
1202989061729475039,
1440336056525519121,
1380890122372982242,
1169153690367679903,
1491958556975439269,
1528295125447344519,
1523356958945783193,
1159115415994434644,
1459607623716648962,
1179943522498251034,
1196936095922715131,
1291966874723063059,
1220782395963339839,
1232295254674125313,
1459549185306011866,
1593608265137654042,
1180401630304052224,
1196936095922715131,
1615100147986896147,
1399955387048921489,
1272310052760406414,
1158856681794316565,
1283585332083748352,
1211468719911469245,
1200478732925538435,
1173648459756005459]

def proof_13 : List Nat := [
1154174947982060930,
1226365616163667062,
1244254728604365909,
1419875329091174513,
1732000632530166999,
1426971627487330716,
1253435663241649159,
1155541693969259947,
1243015510275180880,
1198229159956032531,
1228585544314089755,
1453771212161530067,
1310812727502206171,
1593479571674517747,
1365986019420168192,
1182459930694657152,
1218315004301813799,
1165730834939967727,
1169939746776940658,
1184542399487048771,
1215104612356530685,
1176002458324941315,
1235167234031111410,
1492310250129200643,
1723779301350834567,
1469366699131393072,
1424310698746446013,
1246417925055749146,
1735080376123243578,
1283526016219088914,
1419793939345561601,
1719404735452240933,
1302675541323824248,
1309447338204856325,
1704633468894452752,
1268939117657344046,
1721552689446358033,
1609024458308602040,
1429915401437039672,
1403084840553137380,
1734082053133069491,
1593479802437003597,
1165730834654740480,
1229713672165735538,
1486488091415876699,
1163195544488703209,
1218315004018732067,
1169939746776940783,
1238917678665595971,
1210644807529044409,
1271197104332640566,
1219616840986270941,
1166702805293018391,
1354508279528667412,
1240111868722366491,
1617021267981927869,
1199442945385045293,
1165730834835076521,
1202692074401512562,
1221857903431995665,
1168722596007703833,
1200573245524302245,
1376178550099469395,
1226407406224841023,
1208096650922308693,
1209585938353099087,
1243336713380582724,
1205169435190602771,
1161246012601402795,
1454910378037519782,
1538419217411589351,
1387678402016982336,
1631474045402002844,
1297244851498550301,
1194604442475858953]

def proof_14 : List Nat := [
1624736326901640198,
1411019018362508353,
1416426095696439813,
1403084611842899146,
1532373295778147417,
1603424457569245191,
1527902800891403296,
1158706393912956963,
1593479568148667441,
1207522178452425728,
1201373693306139893,
1200771161914370289,
1173756217264236627,
1154174947982060930,
1194840418772073590,
1288582699708084311,
1158697248317541519,
1183469253486992896,
1203646438980996207,
1283582047380587623,
1216219433627968733,
1175684790711602419,
1528418037990099190,
1428819758751724774,
1297244656076581912,
1196860447092935689,
1422075443181779978,
1281286603098559550,
1228373417742422016,
1726035436969899039,
1210377640100550707,
1426577281937273961,
1429915422772399219,
1159737628558886917,
1302675141968492738,
1277926226052394007,
1410920914871229485,
1492270934871213190,
1631474396109472135,
1316180834046608413,
1192338034588362024,
1525601010593469454,
1246417925055749146,
1512301599348132921,
1726035436970185790,
1387678585528079425,
1159121898917022787,
1531226430430854193,
1504374920364494898,
1620413210457820240,
1606767158784076846,
1615796228188444679,
1603424457569230065,
1705818731966475383,
1730529388193449118,
1263413079502547061,
1314044082440378423,
1593479583183802384,
1180401630304052224,
1184542399780682235,
1366177343662500349,
1164218996286843008,
1308749250402728447,
1215315586518863263,
1181631958042549763,
1416765891263089714,
1414251663357049238,
1469366449049370832,
1384943869253519378,
1651771127422470215,
1613780022120956972,
1462586961987822668,
1463683312614927400,
1273688612770389260,
1654032067146955858]

def proof_15 : List Nat := [
1620372759304883294,
1617021103163058259,
1723779301350834567,
1587539208549997594,
1389438771643140107,
1411019140827802692,
1735080408363844652,
1259924250798986306,
1726035436969937959,
1415519119851641997,
1469366591455497251,
1277926226052775941,
1401873033686210620,
1609024458308600957,
1656281525973650547,
1403084840803654793,
1660898322717633715,
1614671785072109777,
1399632554438469792,
1188046800568088674,
1387478686136297484,
1180302646968720796,
1165730834549837307,
1229713672165735538,
1247797311165240411,
1153490019006271937,
1238917678540784756,
1194882208833247673,
1167651732211134551,
1177734211562619209,
1741005201305774117,
1193818941612409861,
1305457964140831796,
1449597250265214353,
1158998652944985585,
1546993128653753858,
1162185104969282028,
1171088760223364229,
1172175101155634311,
1415701596229342307,
1355007625311647215,
1287399664502778907,
1333507620543169946,
1380594214561220650,
1166743681392252959,
1470920606471424351,
1179943522674164154,
1238917678959229435,
1194882208833247673,
1615103422268207191,
1284017456085528977,
1333372317262185693,
1231975426713202730,
1277217433086878221,
1657553697617938836,
1196860343971742087,
1587538963768802314,
1389438771643140107,
1460341033426578500,
1283526238767723764,
1462586961987491841,
1159737916243052895,
1415476238885564766,
1309447120005239816,
1406564787525131280,
1512323374742871085,
1604783931974470917,
1266087019914182918,
1746335864300263773,
1387453084097464449,
1286335171779763648,
1388785795983334811,
1743015274882516199,
1241992953788909973,
1230708726971833550]

def proof_16 : List Nat := [
1227799412782385595,
1184542399701004677,
1744580816919357949,
1378345761409922328,
1485624932987624455,
1284017456085528977,
1333315202787083485,
1451525908493068330,
1470920190104723984,
1229483118575239379,
1607220295342560347,
1211468720027943443,
1180107037142518915,
1352537003581854203,
1165730834939967635,
1238917678633139314,
1203020782082495929,
1229713672190019857,
1209586501108700251,
1273736010865333572,
1246682402050503915,
1334643416011737539,
1746524967223286895,
1266772726554670209,
1214853812177724570,
1345705541166973443,
1190567764181687518,
1295222581219197372,
1164428178374265051,
1282962949452950015,
1427096948231434460,
1156856682492861569,
1159717609943339153,
1428202943096580427,
1173756217350449453,
1154174947982060930,
1226664680126190710,
1216213942616994901,
1189008688542765106,
1364956863657996599,
1215397992440272189,
1208247946174411782,
1179186640658112847,
1209338574872264843,
1329796659993949508,
1284998289455016248,
1298716986247218706,
1156658748925025510,
1173551647760078993,
1154174947982060930,
1174675356210234486,
1283584279642698218,
1155423017389560029,
1288582699178575182,
1549384515968983183,
1203735451810159727,
1304044044672844903,
1593379404567898337,
1156856682749411328,
1335571488571396241,
1165730834939967727,
1169939746776940658,
1184542399487048771,
1182556655558133245,
1164218996284741671,
1748787584146872831,
1276790365283700979,
1371901390713077994,
1159115623042697438,
1311680048123645442,
1162297093020299269,
1171088760276781189,
1203644213790534791,
1325427295270224999,
1254502209078565093]

def proof_17 : List Nat := [
1329796642042704225,
1338818316117103716,
1307548175601665137,
1387692683930416372,
1332073810800888899,
1305297485791626651,
1326421501964094619,
1312932353782487154,
1620413210457811285,
1606767169549504859,
1411198004837448833,
1752347867300899162,
1157982582399704193,
1208096311707272519,
1308861999302823247,
1262150391797206431,
1227799412963738905,
1196936095809745285,
1226664680126190867,
1177734211773150293,
1160238765447736357,
1158651132932853067,
1174800760862454272,
1283584279642698218,
1219715775557924061,
1176934841131869463,
1548423576895466516,
1272278100591260096,
1298601386020335662,
1454785044757722335,
1466039615719831783,
1723779146065611285,
1732820437541744993,
1726035436970185790,
1730529572875119830,
1153351554319252696,
1587538922974612532,
1285778917680072715,
1492085911913040911,
1620321714758381921,
1633778923186691315,
1291500790707915831,
1293799851868635376,
1271241071880638514,
1699175626401926224,
1471595424000466157,
1693681636362127893,
1422075803974323484,
1390560275614417244,
1399787382747915502,
1426669372616963357,
1593292404636792852,
1593292404622146755,
1593292404670266902,
1593292404644999493,
1418904723797859580,
1624774983760740481,
1521095619972080681,
1192338338542142467,
1194604442476069931,
1213786596427770886,
1604544861041644648,
1629204913970295844,
1632562817075141769,
1619141941950367906,
1605736119586084099,
1157479338936181773,
1708157438119107725,
1309446999979987976,
1264404726488898576,
1387668659953356894,
1521618682623586304,
1386210460965268691,
1418904913626348658,
1631474494985994369]

def proof_18 : List Nat := [
1626940796141208605,
1210423025543391251,
1174402017986416690,
1605765841832814599,
1622453651732933113,
1521095622185624617,
1278073571334560899,
1626940796141200920,
1628059420411841583,
1510038817229293593,
1532372885587702835,
1248908125614937110,
1281483354471086492,
1515519963282356226,
1504517152571396145,
1269479883188354168,
1512323508004328456,
1264404535397456912,
1514509435915054349,
1387366526508100725,
1631474492772450433,
1651905433176542300,
1720412893110897673,
1628059420411841583,
1654032054212771970,
1660794067845404744,
1424310915946503278,
1391078355027559508,
1425411494634568866,
1588657099552967759,
1656390495971110061,
1387470687657452620,
1444859609075430400,
1249976572048405715,
1416752074405788786,
1199544194943812816,
1429126526817826217,
1178154212021773641,
1760335745109727269,
1204718611574341020,
1155637306194970027,
1189291205043709260,
1153063565190840861,
1521095327887125528,
1622454107981122652,
1431139982666788110,
1726335863708189996,
1194604442475858953,
1728267394023238662,
1718162292657886748,
1314043944057706551,
1526722615518247985,
1277926226052394007,
1613673007610648627,
1604555856114977809,
1611313854004221031,
1619142355391522823,
1277023719410661560,
1385309884535599242,
1514509220146425101,
1285779134698606592,
1387366414453676250,
1631474494985994369,
1316180834046608413,
1420089083355714608,
1424310698746594348,
1728267394023330830,
1730838314216578158,
1175462940433007133,
1721586739954639005,
1628059517036440622,
1603424457569339397,
1223988772635416631,
1510038733653687404,
1469366591455255676]

def proof_19 : List Nat := [
1304935733491104897,
1264404535397432347,
1422189930354109579,
1463683332901719253,
1764674615287967884,
1521095172326375937,
1622454107981122652,
1416836622701446147,
1523612316179911787,
1626940796141024555,
1704633705095533590,
1212708813333911612,
1173269497492065353,
1611313854004147236,
1632562920135582767,
1719404633510645809,
1708157716284980344,
1309446999979987976,
1264404726488898576,
1298391529487224926,
1157584537173123072,
1186039938809950535,
1168722596304533921,
1182558847014820261,
1429326956933949479,
1273418220017448265,
1764655712531718165,
1215397992440272385,
1208247946174411782,
1179182242611601743,
1210464474779107467,
1172511755662823734,
1269330244183031907,
1161250452733453717,
1360542381265484202,
1300414531161298464,
1337728521993240967,
1457118067544986817,
1228585735619280283,
1201373693422504147,
1153047053159595249,
1187898085227889780,
1310813595112683757,
1251366465092891868,
1342159652787413378,
1288514562818103479,
1341401101271022735,
1247742426526785727,
1171088760123860417,
1510081673569528967,
1479541347925077038,
1434841894540626021,
1190519406117074327,
1735611079837540802,
1207394749842064618,
1186039938809950453,
1228585735619280289,
1201373693422504147,
1153047053159595249,
1187898085227889780,
1310813595112683757,
1348006828603443420,
1251186001711380539,
1414217246825341314,
1393223254154467601,
1234540488708602131,
1205169386645666838,
1299752494392495531,
1239685199155142032,
1166924920424362429,
1328817042280878360,
1206964839000549922,
1156856682835349749,
1367069225965025425,
1169939746776940658]

def proof_20 : List Nat := [
1335549358658059331,
1177956331067286767,
1164223412893128741,
1176003874590407167,
1271196030767083762,
1449399356648137781,
1155541693434986993,
1580166576215176520,
1159120037375776245,
1546993128653753858,
1178963446250713580,
1203709075338051723,
1415805119553881191,
1298421529225468399,
1199544195353807872,
1354944877104756137,
1221857813239875611,
1367069225965025561,
1260308701162593394,
1346658810224418895,
1163357198394396089,
1221014280557574179,
1293902109639517238,
1237670825158534545,
1308750985574751679,
1379721156830112157,
1333368968261436699,
1313254624712529962,
1300414531162454464,
1338907371225746823,
1354944876861626557,
1403115584286279707,
1251000345054903504,
1342159652787413378,
1213849843143803063,
1374955855611605067,
1343344832700128487,
1509980226471353530,
1245354166980752430,
1239863331671664015,
1282890411750287805,
1528448891775793372,
1256934345743140075,
1368426914746770851,
1392108355756150203,
1404226120916727017,
1252425201432590542,
1214020515441769860,
1392970254121087051,
1210805309320209683,
1271197104332640566,
1219814719793274077,
1253594996254256407,
1247531398971140510,
1166920522382124481,
1295024661610004756,
1156299343086491173,
1162383015988551825,
1619166141292302469,
1521095172326507046,
1194604146112064536,
1728267394023238662,
1735090946111154722,
1159154994155882019,
1247511742622546993,
1731640100956636292,
1618185501116733495,
1277926563278623752,
1593292404341070238,
1622454107981122652,
1192338372819145776,
1387353035628778510,
1237423597877934303,
1462778431759567038,
1587614650714219692]

def proof_21 : List Nat := [
1228373707743942657,
1460547520381926495,
1175462940433007142,
1620413210457820240,
1471595424000683054,
1425411725422169171,
1602409790993481858,
1399882874853850235,
1656390377693181005,
1468187153733538886,
1774590026169985220,
1780167738256261271,
1775923623373045895,
1620775935624085679,
1300471705778520187,
1298433072646488149,
1298433072621468880,
1291863490592713883,
1291863490605366353,
1329796641983871104,
1370400666626973224,
1361395709413354912,
1157479326104820867,
1327872649954600334,
1358021261989706919,
1283751377612429584,
1588741648201159775,
1357103013057430615,
1363922391427890729,
1593292603022046373,
1344721617727704423,
1240926542375344297,
1281501011167531213,
1153067239381273688,
1152929796405213601,
1153488202032626081,
1287444049714748970,
1381616915633750262,
1157793765156503665,
1170343454363970887,
1270545289552362563,
1193988434682782773,
1473205163961409869,
1167821049041129555,
1418996723858035017,
1693814406556686554,
1723779146163163648,
1726150913782451618,
1696906529574722858,
1694821905192165592,
1381479450084164074,
1218315263868452977,
1359017297328731375,
1175558476813885746,
1440063410927827184,
1287519595423587810,
1494206906318012662,
1186039938809950605,
1381838730644732321,
1187939948220660849,
1495530856265202925,
1499011810124416395,
1161268037401406865,
1191757405296310698,
1625237635955469829,
1779283606184792544,
1316539832432905527,
1536059792844396852,
1391017724265815529,
1416772682677222508,
1305530571764531536,
1343320776973100376,
1334315811707457071,
1310038546043886702,
1339946351942860338]

def proof_22 : List Nat := [
1414272131089529129,
1153291068827552924,
1624775177027355677,
1600237054148930751,
1521095532211193035,
1384943869457715405,
1595735943489365083,
1416772887332142386,
1604745401764703411,
1629320553988291659,
1618070343360358407,
1236427686194644052,
1523612179867321398,
1213786596427928751,
1401872984385751254,
1274755447140096159,
1193460730557704194,
1788252543879696677,
1494206906318012535,
1186039938809950605,
1624105144296865185,
1157793765018250755,
1353361567284301127,
1384299510354804163,
1350079553930882164,
1496547560829272549,
1399934818425555337,
1299780055191336357,
1308750985574751655,
1347060109604376989,
1429326956617324618,
1159115658343030089,
1442814574307846654,
1331980637302956251,
1155292282877909478,
1482867390797877580,
1531846512799229140,
1296168459793804288,
1154178852529971223,
1464194568327004277,
1488973547154173407,
1174844838215323111,
1790181200366885354,
1791306772783352144,
1792433110777938244,
1256504717540898835,
1186039938818827683,
1399934818425555361,
1596987870746380709,
1381916017567524864,
1625799577749996657,
1625799882693722506,
1796936379698572682,
1588151185675926632,
1285285416681403392,
1281908513395243008,
1153557034544200704,
1126022918559296]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15 ++ proof_16 ++ proof_17 ++ proof_18 ++ proof_19 ++ proof_20 ++ proof_21 ++ proof_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_137811.Certificate

namespace PEqualNP.Outside.L_meta_137811.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137811.Certificate

def row (j : Fin 5) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[7,22,41,70,131] : Array Nat).getD j.val 0).testBit v.val)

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
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact5 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact6 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact7 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact8 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact9 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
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
    (((reach C U 1) == false) || (((tap C 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == true) || false)))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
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
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 104 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 106 then (selected C (row 1) 2 true) else (if n < 107 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 110 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 112 then (reach C (row 1) 0) else (if n < 113 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 116 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 118 then (selected C (row 1) 0 true) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 3)) else ((selected C (row 1) 2 true) && (bare C 2 true 3))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 3)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 3)) else ((selected C (row 1) 0 false) && (bare C 0 false 3)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 3)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 149 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 2 true) else (if n < 152 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 154 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 155 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 2) 0) else (if n < 158 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 160 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 161 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 0 true) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 2)) else ((selected C (row 2) 2 true) && (bare C 2 true 2)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 2)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 2)) else ((selected C (row 2) 0 false) && (bare C 0 false 2))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 2)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 194 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 196 then (selected C (row 3) 2 true) else (if n < 197 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 200 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 202 then (reach C (row 3) 0) else (if n < 203 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 206 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 208 then (selected C (row 3) 0 true) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 3)) else ((selected C (row 3) 2 true) && (bare C 2 true 3)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 3)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 3)) else ((selected C (row 3) 0 false) && (bare C 0 false 3)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 3)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 239 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 2 true) else (if n < 242 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 244 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 245 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 249 then (if n < 247 then (reach C (row 4) 0) else (if n < 248 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 250 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 251 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 0 true) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))))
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
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (fact4 C (row 0)),
    toClause (fact5 C (row 0)),
    toClause (fact6 C (row 0)),
    toClause (singleOff _ (hc 1)),
    toClause (andLeft (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 0 false))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (fact7 C (row 0)),
    toClause (fact8 C (row 0)),
    toClause (fact9 C (row 0)),
    toClause (fact10 C (row 0)),
    toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (singleOff _ (hc 0)),
    toClause (fact13 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 2 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 0) 3 h.1 (h.2 0).1 ((h.2 0).2 3 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact3 C (row 1)),
    toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact9 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact10 C (row 1)),
    toClause (fact25 C (row 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 1)),
    toClause (fact12 C (row 1)),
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
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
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
    toClause (fact13 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact30 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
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
    toClause (fact16 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact17 C (row 2)),
    toClause (fact18 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (fact6 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact7 C (row 2)),
    toClause (fact9 C (row 2)),
    toClause (fact24 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact25 C (row 2))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact13 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 ((h.2 2).2 2 (by decide))),
    toClause (fact13 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 3 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact19 C (row 3)),
    toClause (fact4 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact6 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (fact22 C (row 3)),
    toClause (fact23 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact9 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (fact10 C (row 3)),
    toClause (fact25 C (row 3))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 3)),
    toClause (fact12 C (row 3)),
    toClause (fact26 C (row 3)),
    toClause (fact27 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact28 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 5))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 3) 5 h.1 (h.2 3).1 ((h.2 3).2 5 (by decide))),
    toClause (fact13 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 0 true))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact9 C (row 4)),
    toClause (fact24 C (row 4)),
    toClause (fact25 C (row 4)),
    toClause (fact11 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact13 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 1 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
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
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 5))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (fact13 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 7 h.1 (h.2 4).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc⟩
end PEqualNP.Outside.L_meta_137811.Graph

namespace PEqualNP.Outside.L_meta_137811.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_137811.Graph

theorem PEqualNP.Outside.L_meta_137811 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137811.Graph.ruleOut C small sep
