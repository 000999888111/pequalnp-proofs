import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137409.Graph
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

end PEqualNP.Outside.L_meta_137409.Graph

namespace PEqualNP.Outside.L_meta_137409.Graph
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
end PEqualNP.Outside.L_meta_137409.Graph

namespace PEqualNP.Outside.L_meta_137409.Certificate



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

end PEqualNP.Outside.L_meta_137409.Certificate

namespace PEqualNP.Outside.L_meta_137409.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [135,128]]
def block1 : List (List Nat) := [[135,98], [134,129,99], [137,130], [139,118], [139,102], [138,119,103], [141,120], [133,110,134,136,138,140], [132,111], [132,135], [132,139], [133,142,144], [132,143], [145], [147,118], [147,66]]
def block2 : List (List Nat) := [[149,120], [151,128], [151,34], [153,130], [155,142], [155,2], [157,144], [146,148,150,152,154,156], [159,68], [161,120], [163,128], [163,36], [165,130], [167,142], [167,4], [169,144]]
def block3 : List (List Nat) := [[158,160,162,164,166,168], [119,71], [129,39], [143,7], [171,118], [171,72], [173,120], [175,128], [175,40], [177,130], [179,142], [179,8], [181,144], [170,172,174,176,178,180], [119,75], [129,43]]
def block4 : List (List Nat) := [[143,11], [183,118], [183,76], [185,120], [187,128], [187,44], [189,130], [191,142], [191,12], [193,144], [182,184,186,188,190,192], [195,78], [197,120], [199,128], [199,46], [201,130]]
def block5 : List (List Nat) := [[203,142], [205,144], [194,196,198,200,202,204], [207,80], [209,120], [211,128], [211,48], [213,130], [215,142], [217,144], [206,208,210,212,214,216], [219,114], [218,115], [219,220,222], [218,221], [218,223]]
def block6 : List (List Nat) := [[221,223], [227,220], [227,104], [226,221,105], [229,222], [229,108], [225,112,226,228], [224,227], [225,230,232], [224,231], [224,233], [231,233], [237,230], [237,98], [239,100], [241,220]]
def block7 : List (List Nat) := [[241,102], [243,106], [235,110,236,238,240,242], [234,245], [234,247], [245,247], [249,220], [249,66], [251,222], [251,82], [253,230], [253,34], [255,232], [255,50], [257,244], [257,2]]
def block8 : List (List Nat) := [[259,246], [259,18], [248,250,252,254,256,258], [221,69], [223,85], [231,37], [233,53], [245,5], [247,21], [261,220], [261,70], [263,222], [263,86], [265,230], [265,38], [267,232]]
def block9 : List (List Nat) := [[267,54], [269,244], [269,6], [271,246], [271,22], [260,262,264,266,268,270], [221,73], [223,89], [231,41], [233,57], [245,9], [223,91], [233,59], [245,11], [247,27], [273,220]]
def block10 : List (List Nat) := [[273,76], [275,222], [275,92], [277,230], [277,44], [279,232], [279,60], [281,244], [281,12], [283,246], [283,28], [272,274,276,278,280,282], [309,114], [308,115], [309,310,312], [308,311]]
def block11 : List (List Nat) := [[308,313], [311,313], [317,310], [317,104], [316,311,105], [319,312], [319,108], [318,313,109], [315,112,316,318], [314,317], [314,319], [315,320,322], [314,321], [314,323], [321,323], [327,320]]
def block12 : List (List Nat) := [[327,98], [326,321,99], [329,322], [329,100], [331,310], [331,102], [330,311,103], [333,312], [333,106], [325,110,326,328,330,332], [324,111], [324,327], [324,331], [325,334,336], [324,335], [324,337]]
def block13 : List (List Nat) := [[335,337], [311,67], [313,83], [321,35], [323,51], [335,3], [337,19], [339,310], [341,312], [341,84], [343,320], [343,36], [345,322], [345,52], [347,334], [349,336]]
def block14 : List (List Nat) := [[349,20], [338,340,342,344,346,348], [311,71], [313,87], [321,39], [323,55], [335,7], [337,23], [311,77], [313,93], [321,45], [323,61], [335,13], [337,29], [375,310], [375,78]]
def block15 : List (List Nat) := [[377,312], [377,94], [379,320], [379,46], [381,322], [381,62], [383,334], [383,14], [385,336], [385,30], [374,376,378,380,382,384], [387,310], [387,80], [389,312], [389,96], [391,320]]
def block16 : List (List Nat) := [[391,48], [393,322], [393,64], [392,323,65], [395,334], [395,16], [397,336], [397,32], [386,388,390,392,394,396], [399,114], [398,115], [399,400,402], [398,401], [398,403], [401,403], [407,400]]
def block17 : List (List Nat) := [[407,104], [409,402], [409,108], [405,112,406,408], [404,411], [411,413], [425,427], [429,400], [429,66], [431,82], [433,410], [433,34], [435,412], [435,50], [437,424], [437,2]]
def block18 : List (List Nat) := [[439,426], [439,18], [428,430,432,434,436,438], [441,400], [441,68], [443,402], [443,84], [445,410], [445,36], [447,412], [447,52], [449,424], [449,4], [451,426], [451,20], [440,442,444,446,448,450]]
def block19 : List (List Nat) := [[453,400], [453,70], [455,402], [455,86], [457,410], [457,38], [459,412], [459,54], [461,424], [461,6], [463,426], [463,22], [452,454,456,458,460,462], [401,73], [403,89], [411,41]]
def block20 : List (List Nat) := [[413,57], [425,9], [427,25], [465,74], [467,402], [467,90], [469,42], [471,412], [473,424], [473,10], [475,426], [475,26], [464,466,468,470,472,474], [401,77], [403,93], [411,45]]
def block21 : List (List Nat) := [[413,61], [425,13], [427,29], [501,114], [500,115], [501,502,504], [500,503], [500,505], [503,505], [506,113], [507,512,514], [513,515], [518,513,99], [522,503,103], [516,111], [516,519]]
def block22 : List (List Nat) := [[516,523], [517,526,528], [527,529], [503,67], [505,83], [513,35], [515,51], [527,3], [529,19], [503,69], [505,85], [513,37], [515,53], [527,5], [529,21], [531,502]]
def block23 : List (List Nat) := [[531,70], [533,504], [533,86], [535,512], [535,38], [537,514], [537,54], [539,526], [539,6], [541,528], [541,22], [530,532,534,536,538,540], [543,502], [545,88], [547,512], [547,40]]
def block24 : List (List Nat) := [[549,514], [551,526], [551,8], [553,24], [542,544,546,548,550,552], [567,502], [567,76], [569,504], [569,92], [571,512], [571,44], [573,514], [573,60], [575,526], [575,12], [577,528]]
def block25 : List (List Nat) := [[577,28], [566,568,570,572,574,576], [503,79], [505,95], [513,47], [515,63], [527,15], [529,31], [579,502], [579,80], [581,504], [581,96], [583,512], [583,48], [585,514], [585,64]]
def block26 : List (List Nat) := [[587,526], [587,16], [589,528], [589,32], [578,580,582,584,586,588], [591,114], [590,115], [591,592,594], [590,593], [590,595], [593,595], [599,592], [599,104], [598,593,105], [601,594], [601,108]]
def block27 : List (List Nat) := [[600,595,109], [597,112,598,600], [596,113], [596,599], [596,601], [597,602,604], [596,603], [596,605], [603,605], [609,602], [608,603,99], [611,604], [611,100], [610,605,101], [613,592], [613,102]]
def block28 : List (List Nat) := [[612,593,103], [615,594], [615,106], [614,595,107], [607,110,608,610,612,614], [606,111], [606,609], [606,611], [606,613], [606,615], [607,616,618], [606,617], [606,619], [593,67], [595,83], [603,35]]
def block29 : List (List Nat) := [[605,51], [617,3], [619,19], [593,71], [595,87], [603,39], [605,55], [617,7], [619,23], [645,592], [645,74], [647,594], [649,602], [649,42], [651,604], [651,58]]
def block30 : List (List Nat) := [[653,616], [653,10], [655,618], [655,26], [644,646,648,650,652,654], [657,592], [657,76], [659,594], [659,92], [661,602], [661,44], [663,604], [663,60], [665,616], [665,12], [667,618]]
def block31 : List (List Nat) := [[667,28], [656,658,660,662,664,666], [669,592], [669,78], [671,594], [671,94], [673,602], [673,46], [675,604], [675,62], [677,616], [677,14], [679,618], [679,30], [668,670,672,674,676,678], [593,81]]
def block32 : List (List Nat) := [[595,97], [603,49], [605,65], [617,17], [619,33], [681,114], [680,115], [681,682,684], [680,683], [680,685], [683,685], [689,682], [689,104], [688,683,105], [691,684], [691,108]]
def block33 : List (List Nat) := [[690,685,109], [687,112,688,690], [686,113], [686,689], [686,691], [687,692,694], [686,693], [686,695], [693,695], [699,692], [699,98], [698,693,99], [701,694], [700,695,101], [703,682], [703,102]]
def block34 : List (List Nat) := [[702,683,103], [705,684], [705,106], [704,685,107], [697,110,698,700,702,704], [696,111], [696,699], [696,701], [696,703], [696,705], [697,706,708], [696,707], [696,709], [707,709], [683,67], [685,83]]
def block35 : List (List Nat) := [[693,35], [695,51], [707,3], [709,19], [711,682], [713,684], [713,84], [715,692], [715,36], [717,694], [717,52], [719,706], [719,4], [721,708], [721,20], [710,712,714,716,718,720]]
def block36 : List (List Nat) := [[723,682], [723,70], [725,684], [725,86], [727,692], [727,38], [729,694], [729,54], [731,706], [731,6], [733,708], [733,22], [732,709,23], [722,724,726,728,730,732], [735,682], [737,88]]
def block37 : List (List Nat) := [[739,692], [741,694], [741,56], [743,706], [745,708], [734,736,738,740,742,744], [747,682], [747,74], [749,684], [749,90], [751,692], [751,42], [753,694], [753,58], [755,706], [757,708]]
def block38 : List (List Nat) := [[746,748,750,752,754,756], [759,682], [759,76], [761,684], [761,92], [763,692], [763,44], [765,694], [765,60], [767,706], [767,12], [769,708], [769,28], [758,760,762,764,766,768], [683,79], [685,95]]
def block39 : List (List Nat) := [[693,47], [695,63], [707,15], [709,31], [683,81], [685,97], [693,49], [695,65], [707,17], [709,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39
def keys_0 : List Nat := [
1828693539776637017,
1582128089461551236,
1619363376522215544,
1385595004755064495,
1455954220668056775,
1924185128223923398,
1894011758903563382,
1898599907121726976,
1428162315932426908,
1451623264758779556,
1929592552662128272,
1426143680674824278,
2016106020901371045,
1545576538119514879,
1895270708199966353,
1469609816884535976,
1521731499968536053,
1401092723729747203,
1565536975154816596,
1240006273919347055,
1194996710568422806,
1558292789331761255,
1699764915753222477,
1332015002022023241,
1220718622196176026,
1584432231675907342,
2041944203129785642,
1856062087005581703,
1333465033889822223,
1591334782241246357,
1772459438252680741,
1483223919573139936,
1476489301636653471,
1700521373973874237,
1219079467557948988,
1801565200852257139,
1952061709059129028,
1338439423320947262,
1306186928555796812,
1719523291800317085,
1434942219515812429,
1252195548930886869,
1296032869713646609,
1168726109159482375,
2039871622586583041,
1770612618807602564,
1207106808124361251,
2025824936719941803,
1978857697940915735,
2124006704830475782,
1341815872009369081,
1369527700031735170,
1741904775583275457,
1583684669447832143,
1734492049699691133,
1417937062111867319,
1441431561929205182,
1649095577064303023,
1563557987493837523,
1198505352639967864,
2057334153037560211,
1843378992457446832,
1727622245162260698,
1994885285974038747,
1759328110887282271,
2033109734625438520,
1657914867387491871,
1626173734819091029,
1317460220241449079,
1236579518682073304,
1500938939001790505,
1690530057457917081,
1186987814159710470,
2120467846725397913,
1622743270327584057]

def keys_1 : List Nat := [
1732031259887348185,
1316520881713128739,
1372599539597384769,
1985086038354270235,
1716125842813387963,
1633859653609532604,
2018497101491402579,
1572224477883249066,
1634834227837217825,
1209322380583837804,
1420992432809540624,
1550414752484716695,
1473037982721304681,
1212790175885840563,
1574592420633646406,
1689103360399086908,
1265921697212669474,
2075425826365642981,
1188954754505630819,
1548937193805203596,
1351722211961164097,
1225134246937622618,
1324132140303295519,
1930304218385628981,
1567915082546368083,
1629746170427961713,
1788730887337450790,
1500552190570627391,
1213923775338529390,
1223910419006020885,
1122378995927]

def keys : List Nat := keys_0 ++ keys_1

def boundaryWords1_0 : List Nat := [
1596957495627483137,
1153289165620642188,
1159677639203136515,
1225411214230802088,
1164180607162392576,
1285906348286004340,
1167558327494782976,
1599919161409618511,
1971121658650427424,
1905040235332070104,
1153667700047381150,
1325203981647350801,
1326477377242418176,
1176565439316119552,
1226869182755276485,
1179943173392194560,
1831453246695218295,
1183321464226473984,
1513639414981549651,
1153586256648632320,
1951219723658814495,
1153573133858373651,
1937712222685449250,
1173472515097039554,
1195705755021382656,
1948610623713919373,
1811087589346681856,
1188604000560820810,
1439177426570619904,
1196973485218597120,
1642037515357565952,
1209694837973375412,
1208090688540950528,
1187445123894495671,
1212594255159151616,
1924222315150365359,
1152991520147636319,
1813887422206393400,
1152995505880433166,
1445721451169836091,
1153218660788347142,
1300482562131639357,
1224979203516070912,
1247025476086569687,
1228356836282927104,
1195997144663397085,
1232860436300370944,
1223469546489286235,
1236238173148881920,
1215511284548665933,
1239615919485956096,
1278661738111240441,
1645028824501534720,
1365807846667667456,
1357928746334638080,
1153132815047649464,
1283621551392087126,
1153262768841818231,
1967046093420221529,
1152976028238348970,
1532452027895452764,
1849405598058151959,
1261007983258729472,
1226770307240012455,
1264385664717260800,
1942942706770710187,
1153033302265926656,
1817316798894795878,
1153675403547640401,
1455906227370450026,
1153586334519001094,
1969319883437724781,
1153016345118376620,
1532475117563128945,
1283526030286389267]

def boundaryWords1_1 : List Nat := [
1279157659731250795,
1718760002849732732,
1153064578686509056,
1458174519867520121,
1153046389499887862,
1661965701499513980,
1153429973380833734,
1595539806046866558,
1152959353066619202,
1503219312216159361,
1153580752159375437,
1826355884054410372,
1947446342905341521,
1153039888602504192,
1834241581437478024,
1153193347191406643,
1971605768736808076,
1153575335143408308,
1290439623453514895,
1152995808766853249,
1437935809298242706,
1927664523632705766,
1504543456088818354,
1324058326529629184,
1823484123856001757,
1327436048429639680,
1228910020218405559,
1331939638449959936,
1282738815274033419,
1335317927996589056,
1889977623875558020,
1337569753588468736,
1166642487377354041,
1340946795975579648,
1178200556829743557,
1345450395886069760,
1153116302848977329,
1346763392391754925,
1958132352721010862,
1957597652912702132,
1574202684079815372,
1153344127640136056,
1929989253634898098,
1312945719698634413,
1756991565670307840,
1297202915433804314,
1522575233294458880,
1242618762331763018,
1363465520201000960,
1158820587427146373,
1369094328002214912,
1250249381618178507,
1372472747406592000,
1243630324840210001,
1375850021577233408,
1278041743475988627,
1379227440981942272,
1272633249000165705,
1387108769683680256,
1171370434621385857,
1396115985812117504,
1280282567501154889,
1399493625568782336,
1415510406310418973,
1402871307832620032,
1153103163469887873,
1153104199800748256,
1449283868829056225,
1153586308878172382,
1516844460251981033,
1152971424184401975,
1530358557668883692,
1152940859052785671,
1161481460327384303,
1427641234548312064]

def boundaryWords1_2 : List Nat := [
1929421068464890027,
1153037687415101440,
2016201679120881911,
1820204861824697088,
1575407748809167540,
1152990083685548342,
1636209641653683451,
1152999040842989968,
1721783532141434111,
1153014629432033365,
1153172436041303299,
1925575813352749316,
1276299448391041719,
1450159725957356544,
1162125800984552693,
1511305241246836736,
1454663315703999488,
1235355479787088543,
1460292912262953984,
1192892345017359101,
1465922220484480000,
1277438197492181601,
1471551838163143264,
1275278762023941716,
1476054835319306240,
1194834097583790411,
1480558416323970048,
1821253364013962846,
1153273699748544615,
1516915928551089449,
1152926082284912701,
1949266990618437935,
1152937625012666385,
1835559896117275959,
1152965673306030699,
1942524785021132091,
1938921334592504502,
1825433394428443324,
2010082078553102448,
1515813456895279196,
1515461331196904448,
1287055672944503940,
1153292388257497191,
1925647281747670341,
1153040498092409525,
1835578588196949320,
1274047663681045095,
1527846205077662720,
1214310897024062687,
1682609533115252736,
1617310498054171096,
1534602016913180672,
1170389810909981135,
1553742615272587264,
1400869458725770936,
1559371445297324032,
1832508040197801566,
1152968381341630563,
1891920861908493683,
1153654493010350738,
1581889481981686140,
1236749780789621882,
1586393066685987840,
1606033959412607445,
1589771127395585024,
1270364057790467473,
1593148468463278080,
1461717567151370515,
1596526370991921428,
1502314838205297099,
1599904127667023872,
1502299448263341483,
1612289302882311168,
1268437742409919167,
1623548304115008512]

def boundaryWords1_3 : List Nat := [
1257229329465842912,
1632554895686411264,
1820177087084950167,
1639310911448986624,
1651053516698965521,
1644940247551113660,
1254766438452290069,
1648317921530141696,
1282838074116017665,
1153363938196777984,
1512572857794971068,
1152928680892170348,
1799817584414611904,
1153388193002816064,
1687724706249448898,
1275180013209703099,
1716997387185531904,
1747992038818938077,
1153033205535212544,
1652264711002618370,
1153192288886718548,
1465376320954590735,
1153030007848697900,
1472138317469920789,
1153390368493928476,
1800904388815423000,
1153474068819739150,
1949526475120633371,
1507928158091870223,
1152988091127956141,
1514934609077923360,
1767663490113958003,
1616111156353673921,
1612735189003833344,
1153037287593382912,
1686077991783033382,
1153036594240815528,
1661354373081878095,
1153051381825798164,
1771707957441390174,
1152949451522834946,
1764955856141067873,
1768261570677178870,
1767209855531653668,
1153372795719123032,
1963128533384167022,
1153190087819788292,
1584830562798159473,
1152935413445296142,
1719945149164306040,
1153040691687850489,
1688423250172206715,
1153364010386587674,
1229246303515729545,
1153573148550090121,
2006698243601929002,
2013910216013955794,
2066027087317621172,
1949698870716205385,
2069404140873495552,
1951962772674070937,
1152947555425637376,
1595181365262343992,
1721001566682547523,
2090796765501256704,
1163522792785183267,
2102055138037147648,
1162535441006602893,
2112188307530927104,
1185293144490093211,
2123447873486810112,
1193944110567170497,
1126342758072320]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3

noncomputable def boundary1 := decodeF (unpack 10 boundaryWords1)
def segment0_0 : List Nat := [
1889419760630957137,
1890545660537788051,
1891645109888566949,
1892771009795360409,
1893923360258352806,
1353525389082929325,
1343931572467420160,
1284663498719375360,
1282002100827455606,
1355186694283853951,
1900678759699331205,
1153104199800748255,
1911385698328544921,
1910260871746027677,
1382214889117843605,
1247107999808356493,
1173925605375213753,
1909526407520868498,
1347892028357903509,
1375560139994777600,
1385238042416203776,
1388978954733572306,
1153103163108320934,
1153143322127240253,
1153156070664965181,
1153116302490078269,
1153089748855819325,
1153129401068686397,
1153072357461593149,
1153147719106300989,
1192469481510814988,
1370309247072614419,
1393116615493743698,
1514407028897006763,
1985472453333621788,
1951219049733375089,
1354794243827934673,
1989978266948296025,
1363978683246001156,
1357927834787728784,
1238583538732972378,
1234253565488388784,
1820683628102081665,
1588740663646268467,
1398751104036096088,
1821719482148141067,
1983225511090939442,
1594275063151334407,
1932067398612605617,
1156320838709013569,
1349568085626046464,
1283192949753020107,
1391263743604784747,
1177309799513072335,
1212257026043904695,
1428297522164641455,
1284184640970632881,
1302291521927777404,
1350689596688707153,
1231361095405420232,
1820204861823702110,
2007776402780918452,
2012369842866965593,
2016825109217244226,
1973736343742409766,
1923656843338178806,
1822861266994157676,
1929805169550280731,
1152924823580132010,
1910679177731404832,
1917512659725112388,
1915183891837817887,
1223913317802380291,
1258832681575812167,
1817541834794682509]

def segment0_1 : List Nat := [
1933175760071861250,
1152924823579927120,
1532474437889492033,
1597653427029423141,
1918583006310345394,
1589770790897060880,
1821719346498058251,
1156455355417024545,
1280796138770155520,
1188260947967922513,
1196483059777604293,
1154468745451672283,
1230128172279831947,
1232298841019057845,
1502380415601750619,
1314066671340763515,
1262565910151614586,
1371435248529364553,
1294295819980128327,
1161440564055376595,
1223281747224105056,
1275749481101973165,
1169098848286794453,
1434033675091231448,
1590508087791376446,
1152925531554607490,
1847610967351180292,
1226128155998852121,
1909543156667026503,
1207086292832491520,
1152924955633356890,
1530102537998459921,
1813886888477850836,
1951219288186227715,
1917512563388925041,
1816416712812540965,
1317322844370144950,
1820738605947095062,
1922019433374866489,
1575407366923472982,
1281371472830794839,
1821719973561186315,
1259940374061428738,
1577620589403051015,
1932316566053616709,
1580025749742599444,
1810491438875090065,
1693798214717733113,
1156420786990967469,
1214460097310512128,
1189624808693898303,
1157043601189905053,
1170547849699579587,
1199763001010341542,
1265151992131804869,
1303903250911729341,
1466598385807319147,
1441347871120148891,
1467237978996911104,
1469544870293102811,
1551766484038015197,
1347979310697768185,
1506498392143055022,
1277422151146318233,
1280231395167305731,
1942524436509543601,
1847611261589216662,
1944877399489025049,
1187870229392986359,
1923560038033195324,
1908476325625166901,
1834401651882550748,
1910679255079546264,
1313450948165164047,
1296036366169145347]

def segment0_2 : List Nat := [
1395369435482690739,
1280231397516819508,
1271410462201391513,
1389741050422312283,
1707021626794699892,
1973316284603595355,
1196483059008933532,
1267381792060482267,
1274192207872944167,
1227976384215792291,
1950948187613218500,
1928335302134774484,
1646545871976447408,
1244263498583312574,
1305121491000576193,
1196549356922402909,
1430698895386885851,
1223902090185685754,
1678858644609986598,
1396316085924519099,
1435155302260495473,
1691573620188671377,
1205058661750190398,
1820218624051575858,
1152925078169247402,
1444568084160630066,
1281726267107888178,
1246503872712318981,
1590904369168247866,
1285788813294771339,
1716150204891208727,
1595406834881607691,
1302863772706854045,
1962676293718883526,
1746314060595805188,
1821719890307345692,
1208189593743039589,
1437972667810536474,
1432191433563315310,
1719419916044535884,
1598778409150188631,
1188964956093109504,
1951206553584084225,
1756603640649905370,
1211820695761924271,
1441308758376112413,
1302863169098612739,
1174705221497138497,
1440065618083843107,
1285788813294160283,
1918539294526512450,
1278114519555572757,
1530102537998441884,
1923039999049477121,
1820218827731993662,
1318453067240246416,
1297236964879502352,
1514406949692672019,
1598778287579274654,
1518068251053342757,
1942286939389105172,
1273540237750633605,
1694680928193160392,
1446080158439447123,
1153354974451988872,
1246441841677841732,
1435586246341657633,
1436694743130444807,
1531264802350313472,
1453710527363785947,
1313564202567482588,
1172296368367078644,
1354742399044522137,
1284804970611415173,
1268000060733704347]

def segment0_3 : List Nat := [
1162363012379578625,
1214497458228323945,
1232931888850585663,
1616098481098756771,
1178946955695367282,
1620457015899129927,
1360176203384414821,
1544034300531411023,
1238651550060193999,
1790345798171846905,
1254289900153749552,
1180296115437743707,
1184738145159370401,
1312350038423733639,
1259915034430029471,
1191868740163118698,
1504973140133173945,
1435193288676184164,
2013910210912186681,
1221602157254592770,
1305108392411573379,
1253961416349907037,
1196549356846769875,
1430698895386885851,
1223902090185685754,
1425531165570396198,
1396302987348008111,
1456547400486472817,
1691375818691079389,
1193799662493018430,
1820221922586459186,
1152925078169246378,
2014534783293613073,
1327564911163755876,
1584374625100549426,
1948936667625176103,
1925646219632890423,
1437972145968823572,
1809480986800577555,
1285994368295127058,
1283620992055565369,
1281371472830782712,
1499874228413478923,
1504365737704769548,
1250903487992122432,
1807169675610651701,
1950825403280741484,
1586635996265479209,
1810491438875096137,
1941496194223110393,
1152925078169246378,
1338939217302152209,
1327564911163755876,
1228515764426939960,
1433354302158092391,
1918539099898234935,
1923039276437733558,
1831916858421405839,
1435586890614000760,
1275840428934614193,
1270159377170559092,
1832997574264051844,
1436694734461521032,
1405581620118001810,
1331059123917327648,
1406643781570359654,
1393116416767676558,
1975996877089539174,
1309774677886066009,
1942524432449912006,
1244176205180789790,
1386365051481006125,
1947203985531324443,
1207587148280318298,
1232886431087712266]

def segment0_4 : List Nat := [
1940447488758619458,
1977096385016319101,
1942568426210518332,
1936203229491695300,
1281304511314395139,
1720655973375791357,
1503139813645178112,
1285788813294439511,
1817215114693123095,
1753305524350830604,
1226128505988809790,
1958131997290669062,
1530103143687982083,
1760094381600549889,
1959259000875467969,
1831241070277672013,
1208189598071000349,
1593269889141335397,
1177931421294555317,
1924237220202758181,
1212594203620219472,
1160909523858297951,
1251216806523208069,
1175473632370685315,
1462980499775472673,
1936203229038294718,
1382760334711852276,
1193510030734819465,
1406991230296971519,
1162211388010157198,
1223095640231274089,
1160907314554855521,
1795422298160818565,
1192611720704634947,
1260252653157469202,
1407811430034536103,
1445199570312117573,
1180307654231477359,
1478647519808693850,
1385008838246723719,
1428405975370691263,
1953589888855048195,
1442390204693400626,
1282406222672869054,
1501223233669786903,
1823170836351384856,
1435968017805927906,
1591112793276540258,
1173226462906813527,
1917512356927745139,
1831467030607705125,
1910678530194857552,
1912982074754233376,
1746314363416454152,
1908476327015578677,
1747796506153849315,
1921436915826980913,
1300481462615921335,
1456145558175139001,
1437421610995104772,
1514407090072881332,
1415497623487907089,
1924794347323481792,
1279184653603491143,
1723402144389909509,
1297167866732440855,
1402054586525027010,
1196879214346036706,
1447313826552796445,
1451359011800962755,
1545368280858191556,
1955342913753045113,
1152925550014805251,
1244223168847119422,
1595406834881399824]

def segment0_5 : List Nat := [
1948936461408877572,
1430527319264044040,
1532474779342842995,
1937711774930545218,
1843417355076908069,
1946827926774332675,
1269209504517855232,
1513240376153052260,
1426916760719967718,
1704023374514195943,
1176565406128332458,
1193510030445385793,
1154415745473550591,
1954114746377571723,
1268978356455621200,
1215271527924183630,
1223479367645009010,
1218651416830271585,
1355860610138185979,
1482114216852784162,
1167927679446417735,
1322586066192239648,
1265053099531209323,
1480207776212924093,
1480676169229636197,
1475295231503179879,
1922565629245840715,
1160909492016123575,
1176990930915347845,
1154415745616058433,
1193006409351957899,
1188505123155411986,
1257888102640371397,
1407811430128847455,
1264507919919292741,
1699411769697735357,
1410863741434930503,
1563016644274450535,
1565110245327870191,
1428405881941762284,
1307394243826810883,
1281304510993181161,
1232885813472251913,
1433354216338101320,
1226128503850746931,
1440065618083980294,
1442390072741738721,
1948936461408877572,
1435586257086401600,
1436694739466720263,
1593179499247208628,
1188964879249584128,
1298210632893503555,
1944679973164606498,
1269141131565841485,
1156568232158244046,
1804968402953120768,
1704163206059164243,
1163179977798104746,
1566209346656807028,
1234064388597672683,
1568005948217357573,
1171025019079341805,
1330119904561485187,
1407048479711598261,
1156595320986162318,
1158255550886091459,
1364143194864878927,
1192034748190493325,
1265212745645570745,
1486310006238450365,
1410863741383645238,
1504458781286803559,
1412031537130929763,
1625947020436077195]

def segment0_6 : List Nat := [
1228404299670793344,
1957533292250383625,
1503348481788643354,
1466219776317741662,
1465083914615797344,
1336497162219011674,
1153349425493555513,
1267763298582584457,
1214464496438878465,
1194196147891128383,
1360176203384202495,
1380778814039230543,
1312328222847873693,
1199104325537443487,
1208375411169316895,
1463282867324860071,
1569847728851149188,
1355859527570888787,
1276075936622618877,
1891940985224188224,
1597653427029016579,
1588741140620354568,
1257779055215042708,
1895354997451061726,
1515812050304297439,
1898675227561979304,
1921436423282999721,
1382760334711852276,
1189673138316702857,
1307927554756273821,
1320836963733895863,
1196483059278518404,
1192008114680894171,
1240384756219371193,
1393916058790073455,
1277510924276978737,
1959217790769726855,
1252128332206782582,
1332687263689092210,
1225731167368524084,
1212689885200155731,
1274946412348500063,
1707662519951234773,
1202062437388451419,
1396251252527279233,
1446900432141175921,
1306708028724353624,
1159957318235947059,
1797009980128966025,
1200566155829391690,
1280168023222880514,
1935046542662135277,
1923039970060140547,
1817215264825113653,
1969317777766959116,
1973736298453300256,
1530103156391480323,
1971520728184429669,
1933474391251794347,
1532451046823057559,
1228483865210065270,
1152925549034291909,
1503139669618449563,
1190098594678836311,
1187869907985445961,
1906184140279684145,
1597653478787070980,
1746314363416454152,
1918539572337781816,
1262170813896411148,
1807169823733546037,
1832381928218944725,
1222806087875068952,
1226211105069166699,
1808239652841792727]

def segment0_7 : List Nat := [
1513240811027175424,
1580026044116680174,
1436722573512930799,
1711367861878565456,
1188472092485505732,
1268527603060345875,
1328081464175140097,
1467174645830638071,
1469544870696050907,
1609163379414787293,
1461668052882262267,
1193709394091616837,
1306610674310755378,
1290924738516093533,
1316838928847774292,
1819731450621159472,
1228996714136064682,
1187870242425267276,
1444568083820354609,
1442390677246342176,
1817215271221961736,
1821719891394863109,
1246442288273076226,
1908476477970676789,
1209256806085556266,
1819732098551476331,
1442389930854830762,
1950604626764512295,
1444568098840529951,
1433354216845947977,
1717411009749176014,
1721915711037865240,
1435967929930210734,
1804947917172346214,
1209256331872303146,
1834241035326423469,
1824092617868165378,
1207124775744903208,
1156568218077675610,
1307951694619960320,
1157087930738571959,
1158228888790453955,
1355861337341730127,
1349627584401444898,
1574575936498984651,
1638554043582623044,
1323725764439404565,
1605203429448400605,
1182942948139053740,
1165956227958599251,
1303318850194471410,
1558396323354586112,
1480667617413073505,
1383884038958515303,
1590045817361247816,
1282400417216717186,
1167843014523115539,
1193884910077651341,
1832482576747591730,
1639310267840637180,
1158676408141192784,
1218315088235072168,
1259183813491226875,
1238563719830585425,
1267908590776321273,
1162363012379578625,
1810877077412473449,
1713741982740870763,
1156568217720979152,
1640024169090982912,
1163180007768563280,
1362421463518292084,
1288781562241881733,
1160909523417884755,
1259467652295975301]

def segment0_8 : List Nat := [
1238563719830585425,
1157707788973122809,
1364143194864878927,
1635987579122084493,
1715410908747179232,
1300007746599417483,
1302219964560829015,
1277020548838793321,
1520727065815681072,
1352964642987626604,
1152925065850122963,
1819929385797563595,
1283535911870085223,
1879331534323963914,
1246503872712318981,
1807169510258764858,
1244223446033452184,
1433354216386661571,
1442390072741738721,
1746314337816519688,
1883959946204752952,
1173226462906678992,
1890564632904051827,
1735411511923932253,
1738056962650286241,
1226210662569046246,
1808239859095186638,
1278181274836009102,
1428391197144127693,
1935572713679618051,
1597653427029292356,
1233073790320722352,
1446860960685439079,
1283536519555041335,
1262202092004225026,
1191400284873954311,
1514407587133757586,
1415497216903703622,
1453710922434133044,
1275840428934614193,
1401013352211387718,
1292950047931081137,
1290699390292940932,
1832997071741341826,
1451358717093125163,
1598778157689086982,
1968174553046735068,
1152925065758896731,
1246441983311971361,
1918583651817483322,
1285788813294159899,
1228465326951308311,
1969319519457633356,
1935572988510422067,
1948936313338815518,
1597653427029765158,
1971520058821745765,
1950131992412953710,
1444568098840529951,
1594274540864025613,
1969418085758715940,
1152925065759254783,
1753305524350356541,
1921039645952541729,
1283535911840817197,
1751051508330387466,
1935572988510422067,
1746314060595805188,
1209256331872595228,
1834241035326423469,
1825116211803131079,
1280282980092617854,
1407658803782071557,
1927810154404880817,
1297168271409277308]

def segment0_9 : List Nat := [
1208325937452208180,
1761106885855435993,
1531264579087511552,
1152925065155258460,
1921039375576216779,
1283535911840817197,
1967084652467443722,
1935573351533294696,
1301704272250627102,
1847611328167611395,
1836445763957795955,
1278181916212425794,
1940335312895694862,
1264795824057667724,
1970550382116613326,
1224979102122462460,
1192349521543227475,
1238563670748011779,
1200873083864455417,
1156568124496762110,
1184068519032232960,
1178946955695367282,
1276397872345117767,
1307595320109092565,
1196483059773373111,
1190510510050644699,
1355861344713186401,
1226867033365432354,
1310794230552140097,
1169114043134300887,
1227355224525755100,
1640472469738608324,
1153172470699668707,
1446851755592980872,
1186228192790282840,
1413004386565189109,
1165431777611789994,
1163705528161323598,
1293737083107551348,
1307967055530664659,
1320836963733895863,
1158228888777657476,
1223896188786319695,
1256528648194767575,
1257987780537074001,
1440829159180196447,
1490229120208997620,
1184068519032233609,
1167086979530108018,
1164308057366364752,
1179526587258872950,
1521844052036809799,
1187462810256389811,
1162732488405028569,
1193709394510147177,
1715410908747179058,
1300007746599417483,
1302219964560829015,
1323690584362303593,
1519637235525373661,
1922745331767980725,
1311896593072527100,
2010351094382863564,
1937711949063912755,
1940335312895731958,
1269141726571904077,
1305235900357250421,
1152925065222515917,
1823309859878694389,
1918583651817913485,
1242070238266247195,
1244176190699593206,
1935572988510932163,
1301704272250664208,
1597653478787070980]

def segment0_10 : List Nat := [
1746314363416454152,
1505735753890081848,
1578032700215256791,
1239758258565339284,
1187870242670108376,
1917461831045121044,
1911795167004079117,
1733204807980742727,
1595407393430242400,
1729538806321322024,
1516999542361620508,
1240935621002128737,
1196483059008933108,
1268507691967324891,
1413805960005297409,
1270102154618648234,
1380478659176008365,
1163328464528455325,
1293737083107551348,
1641846875289627347,
1717735282265546323,
1976235496511136347,
1355860610129127507,
1212267795766644770,
1238121823892159151,
1199199113317517425,
1510578396713268255,
1274058302675762773,
1986578586903712481,
1157049817738237613,
1329878190362110976,
1680655699068238517,
1449301545441177311,
1720380757265096713,
1678368219383457217,
1370799671885385447,
1350720385197754065,
1240386662157474504,
1681061196583801967,
1441269672490143832,
1563192807625404921,
1546412800991409391,
1528110449830883548,
1818441021652218949,
1348276920792632761,
1561667487878838446,
1722650410427842064,
1283213000537883069,
1157049706948947639,
1245457589845640192,
1262205286569036989,
1204769029513812553,
1254671677580695987,
1267067422967481393,
1296076839710690343,
1308564057085849009,
1391980625832043767,
1216551384307991935,
1159199728041554507,
1166559857026004648,
1225108852471499346,
1212689885200155731,
1205916890320922719,
1278535308640525743,
1297198344909837575,
1284821138099216813,
1219645481562468494,
1820643612044720394,
1724568133537328181,
1982970959834186175,
1175473631647530692,
1167981753129812001,
1153400939538883981,
1251341312160997762,
1298177135875316022]

def segment0_11 : List Nat := [
1248833179586482253,
1351284487961958583,
1328914066701413754,
1921436189097385700,
1347891494722207747,
1834542374157599834,
1427727537121406182,
1847610735698388231,
1813886888478127291,
1283213161227420693,
1284749089070201911,
1719722490384174388,
1807371311547276374,
1814994814401842294,
1297302808933087405,
1890564110861053078,
1191865749218141553,
1827781950530300496,
1824407226238530592,
1282942835916201700,
1924550603526808603,
1830141181545762100,
1910067322318126221,
1932101464587155531,
1921436799079020820,
1910678670915141635,
1847611283224556576,
1760094381600838681,
1924794797327973430,
1919662282489105479,
1290518911238914195,
1717411408946745466,
1823171247330164855,
1196879420517246329,
1753506262652345418,
1757897566144974332,
1186752957892958223,
1283179244208800253,
1221601402861208154,
1403061684306881667,
1182848025595227301,
1255485084951228503,
1727882525910505029,
1362008030607080119,
1450169258267982513,
1721684899205935283,
1197635385517149418,
1227909306338304527,
1169445231294188253,
1302788321419055830,
1223907305308100289,
1316294782828794918,
1564136078981508679,
1287083362782267635,
1396289846944904315,
1318503798297316465,
1472104590380119730,
1447418124480107628,
1563404661198010968,
1261679148145865828,
1258273515034379329,
1235148643367953002,
1157049706948447974,
1245457589845640192,
1727794104899816637,
1296076840138465975,
1308564057041699249,
1154415745488250103,
1166050800444645771,
1166559857214494286,
1225108852471499346,
1212689885200155731,
1161276744006655071,
1234724144565828997,
1199104325537469701]

def segment0_12 : List Nat := [
1207038990219235359,
1178127823344289207,
1173928790323232915,
1306200148849831066,
1220547070410172467,
1159970638391195655,
1219829033707088265,
1414172136821797128,
1337922388105407501,
1247927036089420991,
1250958451058671798,
1921436189243606326,
1347891494722207747,
1427726980268319761,
1163344066437700746,
1832496818541481224,
1284748786172808934,
1286998389112929560,
1345970738431270115,
1349018461955814999,
1297302817774659602,
1290438771768178805,
1279150122692779068,
1452476391091352682,
1365798009003667485,
1967044993792780880,
1962676293719497867,
1746313996174847014,
1831916858421316327,
1935983458701237388,
1277220977405277534,
1747796126425682403,
1178918380534841570,
1954755440025486919,
1249868378711740430,
1281304419705200992,
1831876078721383436,
1948936037283218565,
1850019234991154184,
1277981708521235490,
1153574156154306034,
1283535911870085223,
1830141042003925002,
1826558328701043928,
1191865665914512763,
1221769642456911530,
1177765125076219011,
1284821137983818899,
1338990871687786638,
1269365420050240973,
1164308056807366222,
1582598753908532342,
1288781562241881553,
1255485115781397587,
1333719862736854597,
1340107939061631623,
1171572729813498309,
1241563678295327107,
1364888784926288116,
1732772603633328133,
1158255550860889561,
1364143194864878927,
1267282869205638797,
1254918141617004583,
1412381164283431985,
1831354419907771019,
1153569195755058209,
1294855268668055944,
1416020366570249538,
1733944436724014135,
1205006634690215665,
1408788919326600627,
1831932963499407582,
1584628808193332973,
1585314570233306234]

def segment0_13 : List Nat := [
1485775957170592213,
1336096060113848052,
1206990109181771370,
1293012527855345079,
1587961286157971910,
1833487787082780075,
1643205094714996163,
1532801116725920188,
1157049717717824235,
1489997691878474752,
1215494822559938185,
1271270748056462450,
1155920978372651083,
1161441718022765228,
1372057642980237701,
1372561148371791943,
1154415745609777731,
1197549783503348107,
1412471425506271759,
1300007746599417483,
1302219964560829015,
1589807113431007337,
1235548718448732477,
1185086661124424269,
1737306793157212480,
1451873452183444794,
1357052908383081790,
1950881346170818068,
1680652485934926536,
1338939080821090999,
1985472477067400349,
1281335200742719677,
1237479573053100041,
1923039970060617085,
1427727607360355796,
1165871732189303996,
1948936289065068035,
1746314408708775378,
1992228982482312936,
1277981809459258402,
1273540237750633605,
1986604467437682028,
1216625778279821678,
1618737358465899091,
1733073361797420319,
1769609164646473040,
1331059390286435934,
1181736479085734326,
1764955351020985677,
1157049108494034530,
1244263498743038976,
1738592955134986433,
1177765125076219483,
1284821137983818899,
1296206675227766926,
1158676408141192625,
1205930189259803304,
1332367307435997615,
1259043145768962356,
1241213525673656401,
1157723202067245300,
1176621531844838735,
1994400849986631745,
1584201722149235292,
1201476066144838778,
1585558511401778215,
1785921587847949781,
1526820739638349913,
1825683639658566741,
1995878863157515505,
1175460426840915652,
1168040940868373537,
1153400939246408077,
1184913217132037510,
1328576433025537344]

def segment0_14 : List Nat := [
1247702837726711853,
1157049108507751150,
1346771085885032448,
1740361172253869229,
1739230875370224311,
1269540309513317979,
1164308056807366222,
1159260388935705718,
1160909523871861416,
1324298358061720965,
1436726555441267283,
1457340007719205395,
1449301545441177335,
1499350134137561097,
1154415745958104831,
1197549783503348107,
1186288631501058575,
1290940040979056213,
1279137885276244081,
1300763354235820055,
1283962414442965117,
1347894863006415995,
1456230044279229610,
1591141035107870941,
1443114850553507933,
1690761000177097417,
1742120266660295724,
1153510400867725825,
1415601754160101768,
1648908260325205047,
1438995914034435384,
1152925535470031461,
1935994926144840721,
1228515763893814788,
1326330043624999958,
1455905135359309941,
1994629821828766914,
1458173685627342926,
2005551801488313347,
1214928003590091502,
1297167821416032639,
1451358693587196971,
1995419272238317062,
1998892445356751075,
1966621802403426625,
1507024764113257178,
1968088772052212799,
1999777547403190712,
1172061806959561308,
1346771085885032601,
1167594509497373869,
1739998093236010381,
1490229141374532279,
1177765125076219529,
1284821137983818899,
1296417844811067534,
1163180007768563121,
1362421463518292084,
1288781562241881733,
1160909523606617171,
1333719862746736005,
1259254352933227143,
1253598424648925265,
1743164783596747475,
1156496300386295067,
1154415745970510531,
1412596665710289291,
1300007746599417483,
1302219964560829015,
1300763354225295465,
1284331998444428413,
1347894863006415995,
1456230044279229610,
1591197211132618973,
1184800451899824221]

def segment0_15 : List Nat := [
1488793855292604807,
1377036309719463997,
1368318316346094643,
1202804621038369227,
1369560801864748468,
1745646366066188743,
1416685968280885529,
1157049108318927917,
1246579092821722112,
1215494822559937721,
1213346268483425394,
1205930188938105951,
1161441718022764975,
1171572729813498245,
1157896932231889283,
1197265909542244687,
1843574373016986127,
1175473631647530692,
1167981753129812001,
1306708805032158605,
1160155241066364979,
1153400939534714249,
1184913217661477254,
1575148512969111872,
1337621296851349827,
1550569912866946239,
1249034403206746491,
1936098278351560780,
1226142948882648746,
1366146526454518081,
1158676408141192784,
1160909523871861416,
1157850632499067269,
1162706062217839951,
1153353619187193449,
1516622373200106892,
1191882860941824324,
1240386662021822137,
1266185808043447407,
1378215048244238437,
1359325433347384649,
1345450392614015732,
1747536415984627889,
1212233121421922338,
1459955005033361071,
1461006083902479101,
1548898710115160577,
1215494822559938299,
1271270748056462450,
1545172752012601419,
1372057642980237530,
1310256411450798151,
1450169258267982535,
1391330040749231283,
1197549783503348431,
1371066002618741263,
1511740715963767505,
1441595401718465628,
1644254143469400569,
1426596007042709013,
1425433598791693483,
1283660188006803584,
2001381784255859836,
1185819702736324834,
1487374329779572316,
1357425706175641659,
1335341713532814876,
1152925535609930346,
1819662481284742148,
1588662994356749406,
1923039970060257335,
1191783061271970878,
1831916458986886212,
1926472662108216348,
1275840428934614193]

def segment0_16 : List Nat := [
1190098952767471036,
1224986116621743117,
1506786777581815934,
1827478824898090013,
1823495617326981508,
1250903548104802307,
1590904369137851503,
1281304510993180840,
1237479573053100041,
1446860621390523759,
1318453052212726909,
1969319588454380648,
1427727259338359859,
1948936328390630538,
1530103182428695590,
1192405009142524929,
1971520290725872730,
1326330301418462227,
1455905135359309941,
1213888574129449019,
2001188475429252393,
1531264980438361214,
1951206553583386637,
1972592843082658967,
1932507879746287911,
1156587430661866653,
1220626351301798912,
1342217984760981511,
1163179977798104746,
1566209346656807028,
1270302144837213931,
1308564057125929645,
1483587535538087159,
1410393080272820979,
1410874712475947711,
1478454132505524327,
1202097562799476834,
1485353420435395623,
1330877914960424688,
1261788196304626920,
1190098369165393923,
1187869907985445961,
1590904888890137649,
1281304510993180840,
1906370728652427517,
1588662982642058291,
1341277747615617102,
1226128718641511463,
1258832590393735443,
1729538930224207912,
1230974775828404479,
2005473096139705632,
1402871287771184732,
1182301590379415717,
1847254869739682903,
1199519920896889527,
1272274656450102303,
1161542801682965773,
1184068519032168837,
1178946955695367282,
1360637115210211399,
1171025019020716111,
1289427121139169667,
1157609045877780751,
1181747409956373839,
1170466443497680549,
1606762595364235934,
1405199308124585465,
1728296248829770911,
1828595742918605952,
1300706925977129225,
1416012910024615016,
1211900543843422531,
1276824600618992308,
1182194906030030586]

def segment0_17 : List Nat := [
1160909492292009047,
1184068519032168837,
1178946955695367282,
1171025018592763975,
1289427121139169667,
1220909807535395087,
1176218525267765255,
1236903015975236641,
1159970638003273783,
1228785608177020297,
1819885613759885350,
1380062136119590915,
1920970123327510264,
1283535911840817197,
1967084652467443722,
1318453052212590603,
1242070685964743784,
1588662447767752441,
1530103156391480323,
1902185465373928449,
1262170717270197674,
1897612582120199175,
1302863223568088826,
1305371204223396981,
1321826401235643713,
1264839743882003197,
1196878916500954434,
1525909185645696276,
1934920243725272129,
1951861907536616476,
1937711910193865734,
1942286972653809664,
1266747404653510693,
1834172660338160970,
1526922200937211080,
1505047407383699199,
1950722470012088743,
1978278868390248451,
1918583651751772552,
1285788813294159899,
1228465326951308311,
1969319519457528854,
1948936452834411571,
1597653427029765158,
1208189593743039589,
1593269476617051199,
1934329190680322062,
1301704189357996149,
1190738529519671825,
1505507822133139567,
1950823626219851776,
1838899760867573763,
1948936769748239384,
1269141738254689314,
1942286310221387167,
1908556012274139528,
1906370728652545440,
1223913299315893256,
1841190120165839972,
1848832752693712911,
1381479189660150071,
1342307254444175501,
1163179977798104746,
1566209346656807028,
1211166329920398059,
1483587535471209553,
1410393080272820979,
1384970381117437631,
1485890464161466507,
1625941524789861102,
1542629327759622279,
1936104007662720214,
1950738301137715203,
1599918693785043988,
1174348416819428393]

def segment0_18 : List Nat := [
1822999711012281392,
1918583651751853197,
1285788813294159899,
1663136961658952727,
1318453440938052706,
1244176190699289784,
1427727259338869955,
1472127613447429258,
1847611025860334780,
1813886888478151705,
1226128143109127222,
1642739266468843795,
1909543069893076065,
1246778109763613831,
1665417364141336600,
1196943114480393327,
1451358699906960454,
1322953746324858046,
1326330349668080785,
1312928389820649512,
1167813748986470674,
1661366559152544828,
1672143083353357650,
1668720477592630378,
1414304448625518651,
1213246276030066001,
1467625300566449371,
1459596486390513147,
1230132746332332467,
1221601402778553703,
1595075845007454339,
1342784245402329680,
1163179977798104746,
1362421463518292084,
1270810176117563013,
1196483059769259693,
1267355577727591131,
1224518844132253735,
1169400132461264599,
1386007136848436956,
1336031269421695019,
1221601402702431887,
1156667545664626819,
1196140009943492291,
1289427121139170011,
1203676116332749071,
1171689180333531816,
1276380384747089283,
1164308057427504853,
1234781379098598518,
1312327764720099589,
1199849042801699487,
1168304824439033887,
1187469598421266829,
1170550000937864921,
1236893710072000162,
1325318742083731511,
1201476066276808971,
1169483516179713063,
1279392928399253212,
1699650463182588523,
1481232689627781447,
1750416254389773415,
1617145732511724642,
1153077827867799684,
1272610152820830596,
1278184529755016461,
2022120101381303375,
2023246001288250606,
2024371901195277392,
1936085433595604744,
1458210888649556992,
1173353749623675649,
1375065795643594898,
1332065028731394166]

def segment0_19 : List Nat := [
1511060074846638388,
1155920978412407545,
1457412736537353900,
1366885476655835895,
1154886709495887305,
1597666513807163726,
1420537462600741188,
1191709154272196201,
1240386662186605241,
1265578298878071919,
1378556062205089893,
1359466285726115145,
1341054986202771782,
1558926189664773142,
1357977277939414622,
1804445439739893118,
1244120143922276726,
1212797698639481025,
1262205286770496607,
1354876769289689673,
1375998562813592709,
1291516488450134127,
1502303586807609388,
1624706788622516603,
1752544612428600849,
1265151992237702160,
1303903250911729341,
1359327541098389611,
1673384432788052593,
1752188622046183964,
1666915366120722886,
1760271937329963542,
1756603155227292837,
1732026868052732028,
1212907809757622665,
1960543829797959101,
1961510350330551821,
1428326082568020359,
1664665284562922684,
1936085407345545796,
1421056191723750400,
1231916156333408513,
1177851850740747299,
1249878851022122050,
1440576008441913460,
1217882027128521208,
1305261198895381815,
1159302076098287709,
1234064388638378664,
1286559596106914053,
1432570286476620355,
1316230964153035127,
1296189162901322311,
1397744465257534897,
1159748395130228247,
1210002838320739721,
1370500601203439667,
1195015208179606225,
1524493861768668496,
1391968873463530525,
1401128737878272383,
1207249511525143823,
1551960710110554551,
1434472733512821980,
1855684348539535437,
1792589946287670545,
1728434717467617447,
1241868233631952177,
1244599969702233243,
1176768901620517057,
1209648615074661441,
1433339909081446451,
1295964765519157629,
1316607018415443377,
1374796377797708359]

def segment0_20 : List Nat := [
1263812916582343798,
1251287379772267179,
1165431843004209539,
1155826427925370446,
1182301590333227692,
1218697639280825431,
1369733201094778107,
1393027476066924999,
1199104325537508729,
1402228121197891615,
1203108791656134017,
1436166738401034668,
1434974884913481104,
1248639853375237197,
1247918882097893559,
1501998986706469050,
1907899436988789056,
1811186534643731012,
1207433665467544226,
1606213988366299154,
1501571246827527697,
1534617293315653197,
1656844237024027151,
1313365278484111932,
1977830448675872256,
1172232312151687863,
1245457590143500441,
1362008030036708541,
1177305400378443441,
1311309622313845825,
1214198436580084439,
1189704846483201087,
1295960438339602077,
1292035853038669233,
1374796377797707963,
1250302117700232310,
1252637440938108020,
1332687263689092210,
1320306759543304500,
1182301590333227320,
1205941199864648791,
1231405860682558895,
1202944626375813791,
1248707927938952620,
1220631888639643831,
1486988337296352263,
1448563720414373942,
1318548918045370969,
1946226477451472562,
1496321612578459758,
1214460097310512731,
1189624808693898303,
1230726389904234141,
1466667164344214175,
1598522016089079391,
1253127232700486314,
1497126989806626515,
1446454976390002267,
1418651698496276142,
1343877242756054023,
1265129992330709723,
1266286793912825533,
1276398601298567269,
1319229251135020757,
1236893537696784496,
1950804843705693789,
1465459111805665975,
1232929725912998497,
1213329807951486627,
1495938362957173855,
2036404965685093390,
1240386662116133470,
1303903250911728751,
1466598385807319147,
1820219170963732248]

def segment0_21 : List Nat := [
1309565693449189376,
1330480745819596487,
1193510030783199925,
1167927679750770943,
1280180434276282400,
1341541859565131795,
1192639735725781455,
1605161206663970051,
1319177561203613385,
1467181951083353200,
1616105914871701723,
1469544870304668850,
2038432347972822237,
1201491660238507411,
1698160271600880679,
1725465165418654981,
1220974425444582931,
1367430958907722759,
1950808840347436489,
1172232312151687863,
1244599969811511449,
1209419998918953153,
1298443007165511731,
1623626579318989901,
1297198344706282804,
1560784320989311405,
1159199727969912946,
1155826427346737832,
1182286230410276524,
1206130243462089815,
1260171286763596207,
1192353410392903274,
1200507505028940035,
1344577533663817980,
1330863419411361178,
1247791829444848907,
1220631888446728382,
1261015592866288906,
1500229279430271172,
2046898248054553612,
1227231534843105962,
1452842994407331549,
2045069387586195845,
1153351444044998029,
1922565775360613762,
1242035840780787396,
1173349354831972507,
1482037290466299030,
1228399725624088903,
1163179977798104329,
1566209346656807028,
1182481952103489259,
1568005947734998103,
1627687496317180653,
1597669783684253423,
1420537462600741188,
1192032547606997609,
1410397548107308729,
1265575720201041599,
1378357991194203237,
1359254927162243401,
1400736248450051404,
1522897392652067862,
1820219170814522974,
1421053926130662400,
1176747060898119937,
1204769029513812033,
2047314026545844659,
1264007411787681450,
1177816676279795779,
1545008532637745299,
1173315256561183962,
1357965041384566934,
1182286230405008512,
1201417776790527063]

def segment0_22 : List Nat := [
1206191813299485735,
1340321373355043247,
1228868480641606085,
1184962785748121865,
1195015208179625351,
1340967801127530832,
1694962097213967823,
1732109093256079604,
1344577533216223243,
1476238720005311898,
1531403403372348453,
1292707055818646999,
1557586245201396172,
1646310130569316573,
1645452496114940379,
1153573162456516384,
1645027889127779407,
1361304449861223505,
1816156849541157404,
1174348416819428393,
1910679177977584688,
1210398003677955093,
1912982074753993774,
1192399816814654496,
1542232970360829084,
1363600189272015999,
1532451085067770007,
1546737009770432534,
1283620992055565369,
1281371472830746175,
1716150364620273675,
1720656167562725388,
1259940374060813376,
1807169868872635648,
1634855410230524997,
1169018784598102031,
1359055212264895738,
1808239434953993272,
1530356908536377508,
1539984055633745419,
1230609331174780480,
1500451898910717022,
1158676408236509774,
1241868233632033569,
1244599969702233243,
1761110953271838913,
1168205894162338500,
1402492005060224397,
1496803713358003585,
1262205287080682075,
1204769029513812553,
1233279579350686131,
2054377038127835811,
1453953827910742337,
1181084722567069343,
1215990846117465704,
1251299208404877899,
1789128680536147254,
1177892604776712505,
1560912418577711251,
1174962326665709682,
1225543441864208418,
1206479968080528467,
1198432537757707695,
1416934164776790594,
1718328998669930541,
1337989291948724599,
1935591517332918284,
1325203048564261456,
1591189215862064366,
1210397443140252704,
1440066288120562709,
1832175127720502278,
1174348448473449496,
1444568098840542249]

def segment0_23 : List Nat := [
1816157240375811121,
1918583006310345505,
1805032370991074402,
1433354302157604891,
1321826818979346443,
1246441602146715660,
1730808668230878241,
1593179778447567930,
1596526338530417806,
1171164848649218088,
1847862371414456376,
1915183404651910946,
1331059600403897645,
1721944133997787205,
1921215632497958221,
1325203048564261558,
1192399521257422876,
1322954025588812295,
1931113110579100724,
1285994368295093323,
1510268405836733497,
1918539280545859672,
1765607501440594364,
1153573148550090049,
1370309411369806927,
1645027923556758610,
1250904021620307979,
1638236130690946156,
1593642795315548319,
1591189821251603545,
1192399816814642602,
1595538754943098187,
1971520168269366399,
1317323392800713851,
1159862792403773454,
1847864684016098361,
1504365418892311788,
1597653781874670833,
1598778063225713799,
1531264636930379175,
1174437879135749370,
1647245056899724539,
1617676984781293612,
1509460721506775465,
1238123950207841595,
1653170992598665329,
1977207102304251687,
1159315330079212202,
1493297455226161832,
1762382325996381498,
1633732738953564846,
1305261198895382177,
1286330914990221405,
1368029110730253891,
1160307506242955723,
1163796889642041408,
1339898979288098932,
1182848025595227589,
1190873463904206935,
1253864655916461153,
1267373003601115859,
1367641899557546023,
1344001247995381193,
1494747832419129350,
1170455988475552785,
1625353165796853414,
2059918873774375441,
1293175251281288769,
1647658238216461772,
2061025233717142017,
1282832174751874623,
1515599813696727772,
1834196570088991022,
1817215278714101765,
1503139787800397836]

def segment0_24 : List Nat := [
1832727191471060365,
1280282980092826653,
1437802733614341]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 10 keys) 10 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1820204876718024495,
1244287640756370432,
1243196996124231873,
1182848025595227573,
1205930129173360727,
1227982967272379823,
1327105133434384093,
1160412512451066551,
1493608584425109568,
1205455185614413114,
1297198344585388467,
1174454535903529389,
1232496532699261986,
1212244820948483675,
1760584213621400239,
1495201855151043599,
1169967298122233509,
1260092261330454182,
1247518111174841962,
1202509611550163130,
1598549352265263536,
1241868233618428019,
1227711471099593883,
1165666257754161885,
1274614380597621326,
1159024944205595349,
1457253300477889192,
1327067853172598519,
1633396284139272887,
1417525798589433489,
1494077126704770061,
1343408772375762627,
1169445231294188251,
1230257996893861590,
1303833941931004963,
1266803442309004395,
1634967213109880411,
1596868077291592341,
1305278828666573131,
1629532078136403037,
1598845258348124819,
1571364200263361565,
1921590723110072110,
1969317777766351542,
1973736277311966297,
1971520048096539963,
1947848626900002830,
1937440206448901180,
1278114749427618995,
1273755188251434312,
1940509038212124009,
1673569494060620092,
1153722682131958903,
1232886156069309501,
1665417161896039590,
1638236130690946156,
1976140893976743001,
1195775749851133093,
1192402906695520396,
1640575934442158405,
1929954203153843416,
1612055686394520955,
1832997574402466053,
1642738600751713416,
1666468661177035967,
1607085118942757115,
2073383601370976802,
1153573148550090125,
1283536140825331232,
1821719876930230282,
1973736268456688907,
1188964956093707296,
1518068237199236188,
1647244837587102870,
1910679178511555679]

def segment1_1 : List Nat := [
1847864684015786614,
1836445729591268531,
1911794653886295361,
1269243894350585160,
1267200460387348587,
1523562834050755870,
1820204876717970615,
1281442337682177024,
1246579092821722239,
1327116103609041081,
1253864655717598903,
1610464863187925715,
1159199728514138711,
1225731167368524456,
1274992634614540371,
2072088812096881365,
1251299208407598475,
1248696725251687734,
1173659531011446967,
1313962595216185494,
1232496532699262074,
1212244820948483675,
1760584213621400239,
1343322914932573199,
1283645932404260870,
1301075710142640252,
1770571402575070312,
1771706060988567868,
1512825860175031610,
1377721071489493314,
1205392500967254067,
1207446333492940211,
1327522852313880916,
1294317736912118801,
1297236964879256773,
1933245037985957907,
2075116729398313076,
1326310726631517790,
1252128332223697591,
1611928408705815666,
1508233098672746175,
1445199570252669629,
1766646193220559983,
1832334268701362881,
1172232312151687850,
1249879004768528537,
1176218323241754740,
2074344149096670241,
1253556988238928579,
1182848025595227859,
1275019179054069847,
1332578503862814421,
1437146538214186292,
1267065391600925203,
1397295757134993447,
1174816284424076823,
1173992561085400215,
1279094885586197650,
1251428017607075435,
1286401693633892739,
2075659728197918275,
1419767736380257886,
1387615737823557649,
1198388510054699403,
1489005057014889032,
1763723775011169341,
1764790035507657277,
1726512665272178235,
1599357988322494992,
1656833756230082589,
1153573147789456181,
1286152273980386754,
1950433694615457878,
1817215015694912543,
1179719584788858892]

def segment1_2 : List Nat := [
1921220430957853302,
1370309716378387024,
1832334127394911314,
1286152273980458008,
1950433694615457878,
1174348416819428393,
1908694659399867440,
1821719876930829719,
1942524148298370112,
1171164960166409248,
1161062637005452523,
1915183434587284717,
1210492582090147855,
1177858115653520430,
1845711238988409968,
1273755190558833923,
1528067932982187520,
1932566158456988872,
1634855508310527044,
1503139477557676160,
1359055001869169914,
1513530731996190903,
1921217136705974395,
1325203048564261456,
1832334353655528562,
1286152273980458008,
1950433694615457878,
1599918693785043988,
1918539667940080681,
1908694332007428098,
1250904021620307979,
1807169510228565184,
1591189525040798743,
1587519587015548310,
1228419553341790295,
1321826439706238775,
1290438559931695286,
1514407587133561899,
1926472406112142609,
1931113579934182943,
1292660753628775499,
1825432405985027548,
1507058357148906020,
1914046680386931819,
1215102256349771050,
1798658747981117744,
1746643983003100257,
1813886940538215663,
1673224221675173029,
1722196306680076406,
1803154601400104332,
1221602035295382975,
1536491799329194115,
1165431842518685814,
1277992080318149198,
1205930128890331399,
1179328884545529263,
1189448558908088391,
1188603222801264285,
1208573337218884627,
2083654825386904231,
1261362073766467976,
1377036309719464541,
1368624827101981747,
1170288340439819723,
1181193378718816932,
1652829016565225064,
1272773947189486911,
1600018533776106765,
1580837197819800886,
1202601966221525114,
1344371990075583920,
1585769749937196442,
1219794388504626645,
1769306984888267022]

def segment1_3 : List Nat := [
1867210800681313686,
1589112475489905040,
1869514505415421331,
1241868233122069971,
1326449850804356251,
1177765075779120823,
1174454535903529107,
1212230334463228962,
1428891307850584751,
1228962770062528617,
1244819941207786496,
1233356379289502720,
1823329137360847872,
1818114108613149696,
1319341496780145664,
1636309720823798784,
1433776494269209600,
1589149526067289088,
1805533350003864576,
1967561973719233536,
1751483674432834560,
1663393138203888640,
1447288433469230080,
1846292306164386816,
1882298383355809792,
1895822101499547648,
1909013659757514752,
1281772324776251392,
1322508038727070720,
1242035840935065600,
1662954893030213787,
1662954493793277042,
1662954590644108402,
1662954287832425586,
1871245783190217842,
1871245682155903126,
2088544454564662422,
1774418384665978996,
1774418295537155200,
1774418300026006656,
1664080806775307392,
1664080407462744098,
1664080613815157794,
1664080710031655970,
1872371626283178018,
1665206247246374006,
1665206537347468327,
1665206743415874599,
1665206453337652263,
1873497949248616487,
1873498142722621483,
1537980092899509291,
1537980041351495349,
1666332282440563381,
1666332269960261953,
1666332214114441537,
1874623933109801281,
1874623971566879233,
1423138205460478465,
1423138137055453787,
1423138192882947675,
1875749744768627291,
1875749938239239243,
1936200819103950923,
1819684399374926509,
1361304449861223505,
1210397844746712407,
1638236130749369390,
1167816606026643457,
1847863090838049163,
1942286939388574884,
1266748103488289869,
1528067528893508742,
1502383793131301047,
1835535789339545891]

def segment1_4 : List Nat := [
1362431909926460501,
1647244387642526835,
1883817925027458282,
1470616892340457785,
1663393358663385550,
1257778815950832811,
1665417364140809379,
1163972052202762364,
1469877914022458600,
1234253771693009069,
1936201301689070011,
1593652675131474602,
1442539732277267915,
1500406131200537943,
1361304449861223505,
1880045523553428878,
1447288952889941828,
1751484115267626446,
1958861828712257158,
1595406834881564487,
1440066030396296242,
1435586242145857538,
1590904369168432175,
1598576331947973771,
1188964956093427712,
1174437879135362140,
1674397361040370838,
1444568367814163676,
1436695164090768432,
1614727630503198764,
1618288951962936634,
1453710690804085994,
1670142176002334344,
1506041959413995023,
1359054728861112468,
1166612827495220848,
1166231549444765937,
1672454451327147068,
1455905706995234634,
1447972849487124604,
1403121521847060865,
1214927459525424517,
1462972880139677054,
1679197824633833059,
1752099567710184705,
1720854707371993423,
1163343780892813750,
1963127461339717240,
1776213239841464139,
1211820732534436015,
1921549995733420638,
1243465556649518080,
1885182448312461749,
1245457590292983367,
1155590925759630525,
1288444238118311596,
1255485115781397587,
1209285827571490373,
1205132081681683507,
2104950244756167091,
1175473631647530692,
1167981753129812001,
1153396541492372877,
1154498387431694730,
1417557712545309006,
1337774830089751565,
1351280089923963071,
1298503707561907574,
1537980005844598613,
1388374345648651957,
2107398562092663376,
1602658471923813774,
2109536014549066181,
1238119418672227989,
1301654782309683313]

def segment1_5 : List Nat := [
1236902234499975766,
1457755898388872247,
1861120496009195255,
1430399934522832537,
1305361512998959864,
1319994970542048569,
1769999584871969078,
1771763845306686780,
2111416711246889274,
1632157240135035547,
1919035918789199700,
1296036268584129878,
1433777004478021841,
1447288432553624814,
1926472662043076046,
1270159264207455307,
1832997574264051844,
1210492220286753866,
1931113688234982436,
1246503384498943154,
1174437872443583546,
1436694738755665116,
1405581620118001810,
1401013352211320096,
1332186120368231783,
1454727729301953763,
1776877023516430637,
1933546903649125034,
1819684178870008946,
1589149864706010352,
1667895836971283799,
1262202699733472655,
1638236459195518072,
1931113691509087785,
1292660753628775499,
1826354896240535161,
1210492582008279170,
1642738611512204362,
1533286979106974911,
1528973596058596389,
1672143606608043244,
1647779161823015766,
1664216865658322258,
1608385832368367786,
2116263451842463107,
1887211286880583759,
1777911034986627757,
1783647639509664413,
2120190107548910293,
2121555700990608051,
1906758771967058951,
1286481002609935916,
1433777018009913176,
1645028185822463214,
1246778301203355085,
1251054479729749050,
1642738596431797359,
1912982074753809444,
1302863667547749436,
1278114247156077593,
1848832211573970959,
1178940368288847263,
1647244618405345591,
1840026403228564647,
1833908893219287082,
1214927803756288146,
1203844536547190074,
1350298422293769407,
1454727848806080136,
1430469288116120201,
1388235323423114378,
1290940041018568272,
1814581371873661041,
1832103031952697184,
1969815440481541678]

def segment1_6 : List Nat := [
1667895938495569540,
1451793235022648719,
1636309973332125132,
1805533959411913808,
1925575213692966534,
1214928011914727985,
1669920351636958361,
1811679672553465166,
1440066030396296242,
1161748473463266467,
1449155798468336832,
1976140423544355887,
1455905622948605374,
1673224181021110286,
1747957067116984379,
1174347951965120850,
1746964570350584852,
1444568092891325826,
1661353905987443760,
1659397750747900984,
1639358913501949563,
1614727630503350312,
1618288741581316370,
1683590275355727104,
1677959673801015135,
1603947104190259635,
1423138228914718083,
1784221000330164827,
1780788321746202325,
1186228513924190879,
1214521961438325340,
1387475923895393343,
1343877242021982224,
1170614861463316187,
1199116439492037286,
1669246925151068002,
1783099497039474055,
1779658022777832147,
1445724808304703137,
1160419150700500654,
1236902234500416905,
1373942961965146167,
1195015208179697029,
1321831878218495312,
1169430774472138347,
1181075781518900954,
2127951562278157928,
1929619873564285623,
1281102832887018496,
1272097651193164800,
1429517444289760256,
1674338338296951653,
1153879303921977466,
1270049585361765]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → False :=
  checkLast_sound boundary1 10 segment1 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked1 a (checked0 a ha)
end PEqualNP.Outside.L_meta_137409.Certificate

namespace PEqualNP.Outside.L_meta_137409.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137409.Certificate

def row (j : Fin 7) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[20,26,37,40,67,133,193] : Array Nat).getD j.val 0).testBit v.val)

def Feasible (C : AndCountCircuit 8) := C.size ≤ 3 ∧ ∀ j : Fin 7,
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

theorem fact15 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all

theorem fact16 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact17 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact18 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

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
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact24 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact25 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact26 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact27 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

set_option maxHeartbeats 3000000 in
theorem fact28 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact29 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact30 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (wire C 1 0 false) else (wire C 1 0 true))) else (if n < 52 then (wire C 2 0 false) else (if n < 53 then (wire C 2 1 false) else (wire C 2 0 true)))) else (if n < 57 then (if n < 55 then (wire C 2 1 true) else (if n < 56 then (tap C 0) else (tap C 1))) else (if n < 58 then (tap C 2) else (if n < 59 then (reach C (row 0) 2) else (selected C (row 0) 2 false))))) else (if n < 66 then (if n < 63 then (if n < 61 then (selected C (row 0) 2 true) else (if n < 62 then (reach C (row 0) 1) else ((selected C (row 0) 2 false) && (wire C 2 1 false)))) else (if n < 64 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else (if n < 65 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true)))) else (if n < 69 then (if n < 67 then (reach C (row 0) 0) else (if n < 68 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 70 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 71 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else (selected C (row 0) 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 0)) else ((selected C (row 0) 2 true) && (bare C 2 true 0)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 0)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 0)) else ((selected C (row 0) 0 false) && (bare C 0 false 0))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 0)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 3)) else ((selected C (row 0) 2 true) && (bare C 2 true 3)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 3)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 3)) else ((selected C (row 0) 0 false) && (bare C 0 false 3))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 3)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 104 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 106 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 107 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 110 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 112 then (selected C (row 1) 2 true) else (if n < 113 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 116 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 118 then (reach C (row 1) 0) else (if n < 119 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 122 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 124 then (selected C (row 1) 0 true) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 2)) else ((selected C (row 1) 2 true) && (bare C 2 true 2)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 2)) else ((selected C (row 1) 0 false) && (bare C 0 false 2)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 149 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7))))) else (if n < 153 then (if n < 151 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 152 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 154 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 155 then (reach C (row 2) 2) else (selected C (row 2) 2 false))))) else (if n < 162 then (if n < 159 then (if n < 157 then (selected C (row 2) 2 true) else (if n < 158 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 160 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 161 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true)))) else (if n < 165 then (if n < 163 then (reach C (row 2) 0) else (if n < 164 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 166 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 167 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then (selected C (row 2) 0 true) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 194 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 196 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 197 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7))))) else (if n < 201 then (if n < 199 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 200 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 202 then (selected C (row 3) 2 true) else (if n < 203 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 206 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 208 then (reach C (row 3) 0) else (if n < 209 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 212 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 214 then (selected C (row 3) 0 true) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 1)) else ((selected C (row 3) 2 true) && (bare C 2 true 1))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 1)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 1)) else ((selected C (row 3) 0 false) && (bare C 0 false 1)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 1)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 239 then ((selected C (row 3) 2 false) && (bare C 2 false 6)) else ((selected C (row 3) 2 true) && (bare C 2 true 6)))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((selected C (row 3) 1 false) && (bare C 1 false 6)) else (if n < 242 then ((selected C (row 3) 1 true) && (bare C 1 true 6)) else ((selected C (row 3) 0 false) && (bare C 0 false 6)))) else (if n < 244 then ((selected C (row 3) 0 true) && (bare C 0 true 6)) else (if n < 245 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 249 then (if n < 247 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 248 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 250 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 251 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 2 true) else (if n < 254 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 256 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 257 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 261 then (if n < 259 then (reach C (row 4) 0) else (if n < 260 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 262 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 263 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then (selected C (row 4) 0 true) else (if n < 266 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 268 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2))))) else (if n < 273 then (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 275 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 278 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else ((selected C (row 4) 2 true) && (bare C 2 true 4)))) else (if n < 280 then ((selected C (row 4) 1 false) && (bare C 1 false 4)) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))))) else (if n < 285 then (if n < 283 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 284 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 286 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 287 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5)))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 290 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 292 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 293 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7))))) else (if n < 297 then (if n < 295 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 296 then (reach C (row 5) 2) else (selected C (row 5) 2 false))) else (if n < 298 then (selected C (row 5) 2 true) else (if n < 299 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 302 then (selected C (row 5) 1 false) else (selected C (row 5) 1 true))) else (if n < 304 then (reach C (row 5) 0) else (if n < 305 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else ((selected C (row 5) 1 true) && (wire C 1 0 true))))) else (if n < 309 then (if n < 307 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else (if n < 308 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (selected C (row 5) 0 false))) else (if n < 310 then (selected C (row 5) 0 true) else (if n < 311 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else ((selected C (row 5) 2 true) && (bare C 2 true 1)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((selected C (row 5) 1 false) && (bare C 1 false 1)) else (if n < 314 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else ((selected C (row 5) 0 false) && (bare C 0 false 1)))) else (if n < 316 then ((selected C (row 5) 0 true) && (bare C 0 true 1)) else (if n < 317 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else ((selected C (row 5) 2 true) && (bare C 2 true 3))))) else (if n < 321 then (if n < 319 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else (if n < 320 then ((selected C (row 5) 1 true) && (bare C 1 true 3)) else ((selected C (row 5) 0 false) && (bare C 0 false 3)))) else (if n < 322 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else (if n < 323 then ((selected C (row 5) 2 false) && (bare C 2 false 4)) else ((selected C (row 5) 2 true) && (bare C 2 true 4)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((selected C (row 5) 1 false) && (bare C 1 false 4)) else (if n < 326 then ((selected C (row 5) 1 true) && (bare C 1 true 4)) else ((selected C (row 5) 0 false) && (bare C 0 false 4)))) else (if n < 328 then ((selected C (row 5) 0 true) && (bare C 0 true 4)) else (if n < 329 then ((selected C (row 5) 2 false) && (bare C 2 false 5)) else ((selected C (row 5) 2 true) && (bare C 2 true 5))))) else (if n < 333 then (if n < 331 then ((selected C (row 5) 1 false) && (bare C 1 false 5)) else (if n < 332 then ((selected C (row 5) 1 true) && (bare C 1 true 5)) else ((selected C (row 5) 0 false) && (bare C 0 false 5)))) else (if n < 334 then ((selected C (row 5) 0 true) && (bare C 0 true 5)) else (if n < 335 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else ((selected C (row 5) 2 true) && (bare C 2 true 6)))))))
def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then ((selected C (row 5) 1 false) && (bare C 1 false 6)) else (if n < 338 then ((selected C (row 5) 1 true) && (bare C 1 true 6)) else ((selected C (row 5) 0 false) && (bare C 0 false 6)))) else (if n < 340 then ((selected C (row 5) 0 true) && (bare C 0 true 6)) else (if n < 341 then (reach C (row 6) 2) else (selected C (row 6) 2 false)))) else (if n < 345 then (if n < 343 then (selected C (row 6) 2 true) else (if n < 344 then (reach C (row 6) 1) else ((selected C (row 6) 2 false) && (wire C 2 1 false)))) else (if n < 346 then ((selected C (row 6) 2 true) && (wire C 2 1 true)) else (if n < 347 then (selected C (row 6) 1 false) else (selected C (row 6) 1 true))))) else (if n < 354 then (if n < 351 then (if n < 349 then (reach C (row 6) 0) else (if n < 350 then ((selected C (row 6) 1 false) && (wire C 1 0 false)) else ((selected C (row 6) 1 true) && (wire C 1 0 true)))) else (if n < 352 then ((selected C (row 6) 2 false) && (wire C 2 0 false)) else (if n < 353 then ((selected C (row 6) 2 true) && (wire C 2 0 true)) else (selected C (row 6) 0 false)))) else (if n < 357 then (if n < 355 then (selected C (row 6) 0 true) else (if n < 356 then ((selected C (row 6) 2 false) && (bare C 2 false 1)) else ((selected C (row 6) 2 true) && (bare C 2 true 1)))) else (if n < 358 then ((selected C (row 6) 1 false) && (bare C 1 false 1)) else (if n < 359 then ((selected C (row 6) 1 true) && (bare C 1 true 1)) else ((selected C (row 6) 0 false) && (bare C 0 false 1)))))))
def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 372 then (if n < 366 then (if n < 363 then (if n < 361 then ((selected C (row 6) 0 true) && (bare C 0 true 1)) else (if n < 362 then ((selected C (row 6) 2 false) && (bare C 2 false 2)) else ((selected C (row 6) 2 true) && (bare C 2 true 2)))) else (if n < 364 then ((selected C (row 6) 1 false) && (bare C 1 false 2)) else (if n < 365 then ((selected C (row 6) 1 true) && (bare C 1 true 2)) else ((selected C (row 6) 0 false) && (bare C 0 false 2))))) else (if n < 369 then (if n < 367 then ((selected C (row 6) 0 true) && (bare C 0 true 2)) else (if n < 368 then ((selected C (row 6) 2 false) && (bare C 2 false 3)) else ((selected C (row 6) 2 true) && (bare C 2 true 3)))) else (if n < 370 then ((selected C (row 6) 1 false) && (bare C 1 false 3)) else (if n < 371 then ((selected C (row 6) 1 true) && (bare C 1 true 3)) else ((selected C (row 6) 0 false) && (bare C 0 false 3)))))) else (if n < 378 then (if n < 375 then (if n < 373 then ((selected C (row 6) 0 true) && (bare C 0 true 3)) else (if n < 374 then ((selected C (row 6) 2 false) && (bare C 2 false 4)) else ((selected C (row 6) 2 true) && (bare C 2 true 4)))) else (if n < 376 then ((selected C (row 6) 1 false) && (bare C 1 false 4)) else (if n < 377 then ((selected C (row 6) 1 true) && (bare C 1 true 4)) else ((selected C (row 6) 0 false) && (bare C 0 false 4))))) else (if n < 381 then (if n < 379 then ((selected C (row 6) 0 true) && (bare C 0 true 4)) else (if n < 380 then ((selected C (row 6) 2 false) && (bare C 2 false 5)) else ((selected C (row 6) 2 true) && (bare C 2 true 5)))) else (if n < 382 then ((selected C (row 6) 1 false) && (bare C 1 false 5)) else (if n < 383 then ((selected C (row 6) 1 true) && (bare C 1 true 5)) else ((selected C (row 6) 0 false) && (bare C 0 false 5)))))))
def part16 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  ((selected C (row 6) 0 true) && (bare C 0 true 5))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else if n < 384 then part15 C n else part16 C n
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
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 0))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 0)),
    toClause (fact15 C (row 0) 0 h.1 (h.2 0).1 ((h.2 0).2 0 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (fact16 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact18 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 3)),
    toClause (fact15 C (row 0) 3 h.1 (h.2 0).1 ((h.2 0).2 3 (by decide))),
    toClause (fact16 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 4 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact15 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact15 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact15 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact19 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact20 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 1)),
    toClause (fact14 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (fact24 C (row 1)),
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
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact15 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact16 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact18 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 2))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (fact15 C (row 1) 2 h.1 (h.2 1).1 ((h.2 1).2 2 (by decide))),
    toClause (fact16 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact18 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact18 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact15 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2)),
    toClause (fact6 C (row 2)),
    toClause (fact28 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact11 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (fact13 C (row 2)),
    toClause (fact14 C (row 2)),
    toClause (fact23 C (row 2))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 2)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact18 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact15 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact18 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact18 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 6))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (fact15 C (row 2) 6 h.1 (h.2 2).1 ((h.2 2).2 6 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact15 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact22 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact15 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (fact15 C (row 3) 1 h.1 (h.2 3).1 ((h.2 3).2 1 (by decide)))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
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
    toClause (fact15 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 3 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact26 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact18 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact15 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (fact16 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 5 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact26 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact18 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact12 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (fact24 C (row 4)),
    toClause (fact16 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact18 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact18 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact15 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact15 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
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
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 5))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (fact15 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (fact16 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact18 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 7))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (fact15 C (row 4) 7 h.1 (h.2 4).1 ((h.2 4).2 7 (by decide))),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (fact20 C (row 5)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 1 true))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 5)),
    toClause (fact5 C (row 5)),
    toClause (fact6 C (row 5)),
    toClause (fact28 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact21 C (row 5)),
    toClause (fact22 C (row 5)),
    toClause (andLeft (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 0 false))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 5)),
    toClause (fact10 C (row 5)),
    toClause (fact11 C (row 5)),
    toClause (fact29 C (row 5)),
    toClause (fact12 C (row 5)),
    toClause (fact30 C (row 5)),
    toClause (fact13 C (row 5)),
    toClause (fact14 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (fact16 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact25 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 0 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact26 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact18 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact16 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact25 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact26 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact18 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 2 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 4))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (fact15 C (row 5) 4 h.1 (h.2 5).1 ((h.2 5).2 4 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 5))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 5)),
    toClause (fact15 C (row 5) 5 h.1 (h.2 5).1 ((h.2 5).2 5 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 6)),
    toClause (fact15 C (row 5) 6 h.1 (h.2 5).1 ((h.2 5).2 6 (by decide))),
    toClause (fact16 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact26 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact18 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact0 C (row 6)),
    toClause (fact1 C (row 6)),
    toClause (fact2 C (row 6)),
    toClause (fact3 C (row 6)),
    toClause (fact19 C (row 6)),
    toClause (fact20 C (row 6)),
    toClause (andLeft (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 6) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 6) 2 true) (wire C 2 1 true))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 6) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 6)),
    toClause (fact5 C (row 6)),
    toClause (fact6 C (row 6)),
    toClause (fact28 C (row 6)),
    toClause (fact7 C (row 6)),
    toClause (fact8 C (row 6)),
    toClause (fact21 C (row 6)),
    toClause (fact22 C (row 6)),
    toClause (andLeft (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 6) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 6) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 6) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 6) 2 false) (wire C 2 0 false))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 6) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 6) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 6) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 6) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 6)),
    toClause (fact10 C (row 6)),
    toClause (fact11 C (row 6)),
    toClause (fact29 C (row 6)),
    toClause (fact12 C (row 6)),
    toClause (fact30 C (row 6)),
    toClause (fact13 C (row 6)),
    toClause (fact14 C (row 6)),
    toClause (fact23 C (row 6)),
    toClause (fact24 C (row 6)),
    toClause (fact16 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact25 C (row 6) 0 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact26 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact18 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 0 h.1 (h.2 6).1 (by decide)),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 1)),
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
    toClause (fact15 C (row 6) 1 h.1 (h.2 6).1 ((h.2 6).2 1 (by decide)))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 2)),
    toClause (andIntro (selected C (row 6) 0 true) (bare C 0 true 2)),
    toClause (fact15 C (row 6) 2 h.1 (h.2 6).1 ((h.2 6).2 2 (by decide))),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 3))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 3)),
    toClause (fact15 C (row 6) 3 h.1 (h.2 6).1 ((h.2 6).2 3 (by decide))),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 4))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 6) 4 h.1 (h.2 6).1 ((h.2 6).2 4 (by decide))),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 5)),
    toClause (fact15 C (row 6) 5 h.1 (h.2 6).1 ((h.2 6).2 5 (by decide))),
    toClause (fact16 C (row 6) 6 h.1 (h.2 6).1 (by decide)),
    toClause (fact25 C (row 6) 6 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact17 C (row 6) 6 h.1 (h.2 6).1 (by decide)),
    toClause (fact26 C (row 6) 6 h.1 (h.2 6).1 (by decide)),
    toClause (fact18 C (row 6) 6 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 6 h.1 (h.2 6).1 (by decide)),
    toClause (fact16 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact25 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact17 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact26 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact18 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 7 h.1 (h.2 6).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc, satBlock26 C h hc, satBlock27 C h hc, satBlock28 C h hc, satBlock29 C h hc, satBlock30 C h hc, satBlock31 C h hc, satBlock32 C h hc, satBlock33 C h hc, satBlock34 C h hc, satBlock35 C h hc, satBlock36 C h hc, satBlock37 C h hc, satBlock38 C h hc, satBlock39 C h hc⟩
end PEqualNP.Outside.L_meta_137409.Graph

namespace PEqualNP.Outside.L_meta_137409.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowGood : ∀ j : Fin 7, (∀ a ∈ row j, ∀ b ∈ row j, ¬ rel a b) ∧
    (∀ u : V, u ∉ row j → ∃ a ∈ row j, rel u a) := by
  let : DecidableRel rel := relationDec
  decide

theorem covered : ∀ v : V, ∃ j : Fin 7, v ∈ row j := by decide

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
end PEqualNP.Outside.L_meta_137409.Graph

theorem PEqualNP.Outside.L_meta_137409 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137409.Graph.ruleOut C small sep
