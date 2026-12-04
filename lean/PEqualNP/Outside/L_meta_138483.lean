import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138483.Graph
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

end PEqualNP.Outside.L_meta_138483.Graph

namespace PEqualNP.Outside.L_meta_138483.Graph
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
end PEqualNP.Outside.L_meta_138483.Graph

namespace PEqualNP.Outside.L_meta_138483.Certificate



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

end PEqualNP.Outside.L_meta_138483.Certificate

namespace PEqualNP.Outside.L_meta_138483.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [134,129,99]]
def block1 : List (List Nat) := [[138,119,103], [132,111], [132,135], [132,139], [133,142,144], [145], [119,67], [129,35], [143,3], [119,69], [129,37], [143,5], [119,71], [129,39], [143,7], [119,73]]
def block2 : List (List Nat) := [[129,41], [143,9], [147,118], [147,74], [149,120], [151,128], [151,42], [153,130], [155,142], [155,10], [157,144], [146,148,150,152,154,156], [159,76], [161,120], [163,128], [165,130]]
def block3 : List (List Nat) := [[167,142], [167,12], [169,144], [158,160,162,164,166,168], [171,78], [173,120], [175,128], [177,130], [179,142], [181,144], [170,172,174,176,178,180], [183,80], [185,120], [187,128], [189,130], [191,142]]
def block4 : List (List Nat) := [[193,144], [182,184,186,188,190,192], [195,114], [194,115], [195,196,198], [194,197], [194,199], [197,199], [203,196], [203,104], [202,197,105], [205,198], [205,108], [204,199,109], [201,112,202,204], [200,113]]
def block5 : List (List Nat) := [[200,203], [200,205], [201,206,208], [200,207], [200,209], [207,209], [213,98], [212,207,99], [215,208], [214,209,101], [217,102], [216,197,103], [219,198], [218,199,107], [211,110,212,214,216,218], [210,213]]
def block6 : List (List Nat) := [[210,215], [210,217], [210,219], [211,220,222], [210,221], [210,223], [197,67], [199,83], [207,35], [209,51], [221,3], [223,19], [197,69], [199,85], [207,37], [209,53]]
def block7 : List (List Nat) := [[221,5], [223,21], [197,71], [199,87], [207,39], [209,55], [221,7], [223,23], [225,196], [225,72], [227,198], [227,88], [229,206], [229,40], [231,208], [231,56]]
def block8 : List (List Nat) := [[233,220], [233,8], [235,222], [235,24], [224,226,228,230,232,234], [197,75], [199,91], [207,43], [209,59], [221,11], [223,27], [237,196], [237,76], [239,198], [239,92], [241,206]]
def block9 : List (List Nat) := [[241,44], [243,208], [243,60], [245,220], [245,12], [247,222], [247,28], [236,238,240,242,244,246], [249,196], [249,78], [251,198], [251,94], [253,206], [253,46], [255,208], [255,62]]
def block10 : List (List Nat) := [[257,220], [259,222], [248,250,252,254,256,258], [273,114], [272,115], [273,274,276], [272,275], [272,277], [281,274], [281,104], [283,276], [283,108], [282,277,109], [279,112,280,282], [278,283], [279,284,286]]
def block11 : List (List Nat) := [[278,285], [278,287], [285,287], [291,284], [291,98], [293,286], [293,100], [292,287,101], [295,274], [295,102], [297,276], [297,106], [296,277,107], [289,110,290,292,294,296], [288,293], [288,297]]
def block12 : List (List Nat) := [[289,298,300], [288,299], [288,301], [299,301], [277,83], [285,35], [287,51], [299,3], [301,19], [303,274], [303,68], [302,275,69], [305,276], [305,84], [304,277,85], [307,284]]
def block13 : List (List Nat) := [[307,36], [309,286], [309,52], [308,287,53], [311,298], [311,4], [313,300], [313,20], [302,304,306,308,310,312], [315,70], [317,276], [317,86], [319,284], [319,38], [321,286], [321,54]]
def block14 : List (List Nat) := [[323,298], [323,6], [325,300], [325,22], [314,316,318,320,322,324], [327,274], [327,72], [329,276], [331,40], [333,286], [335,298], [335,8], [337,300], [337,24], [326,328,330,332,334,336], [275,77]]
def block15 : List (List Nat) := [[277,93], [285,45], [287,61], [299,13], [301,29], [375,114], [374,115], [375,376,378], [374,377], [374,379], [383,376], [383,104], [385,378], [385,108], [384,379,109], [381,112,382,384]]
def block16 : List (List Nat) := [[380,385], [381,386,388], [380,387], [380,389], [387,389], [393,98], [395,388], [395,100], [397,376], [397,102], [399,378], [399,106], [391,110,392,394,396,398], [390,401], [390,403], [401,403]]
def block17 : List (List Nat) := [[405,376], [405,66], [407,378], [407,82], [406,379,83], [409,386], [409,34], [411,388], [411,50], [413,400], [413,2], [415,402], [415,18], [404,406,408,410,412,414], [379,85], [387,37]]
def block18 : List (List Nat) := [[389,53], [401,5], [403,21], [417,70], [419,378], [419,86], [421,386], [421,38], [423,388], [423,54], [425,400], [425,6], [427,402], [427,22], [416,418,420,422,424,426], [429,72]]
def block19 : List (List Nat) := [[431,88], [433,386], [433,40], [435,388], [435,56], [437,8], [439,402], [428,430,432,434,436,438], [441,376], [443,90], [445,386], [447,58], [449,400], [451,26], [440,442,444,446,448,450], [377,79]]
def block20 : List (List Nat) := [[379,95], [387,47], [389,63], [401,15], [477,114], [476,115], [477,478,480], [476,479], [476,481], [479,481], [485,104], [487,480], [487,108], [486,481,109], [483,112,484,486], [482,487]]
def block21 : List (List Nat) := [[483,488,490], [482,489], [482,491], [489,491], [495,98], [497,100], [499,102], [501,480], [493,110,494,496,498,500], [492,111], [493,502,504], [492,503], [492,505], [503,505], [507,478], [507,66]]
def block22 : List (List Nat) := [[509,480], [509,82], [511,488], [511,34], [513,490], [513,50], [515,502], [515,2], [517,504], [517,18], [506,508,510,512,514,516], [519,68], [521,480], [521,84], [523,488], [523,36]]
def block23 : List (List Nat) := [[525,490], [525,52], [527,502], [527,4], [529,504], [529,20], [518,520,522,524,526,528], [481,87], [489,39], [491,55], [503,7], [505,23], [481,89], [489,41], [491,57], [503,9]]
def block24 : List (List Nat) := [[505,25], [555,478], [557,480], [557,94], [559,488], [559,46], [561,490], [561,62], [563,502], [563,14], [565,504], [554,556,558,560,562,564], [479,81]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24
def keys_0 : List Nat := [
1721674821443520645,
1182204098097737180,
1218311725635824647,
1165362489441990713,
1244177777517726775,
1227374047622385883,
1321823372258084205,
1559554299181516155,
1562937267973294340,
1614954288830076071,
1613829519779979627,
1199232953745457156,
1313301928541907221,
1436745192060484733,
1309692406750513345,
1516823917611070677,
1524783036388223114,
1237447665851106395,
1225300219575508159,
1310923601040450679,
1209376177211381938,
1438924481758643260,
1323462618718998541,
1338941596904946152,
1384009442515019212,
1449504229810116930,
1386230505319824646,
1349020612560035043,
1197149486697239843,
1459461194457054496,
1388697894247352464,
1598074378260911344,
1337606606154833205,
1547317835210016947,
1239717091537440885,
1236273401327688797,
1288294589792326676,
1311871467957441657,
1469609744935617599,
1265824122158932248,
1274871874319756511,
1295272179654636716,
1497782363831395576,
1454003223187941593,
1420019695984322986,
1186861263018454416,
1361312151745290707,
1384918464515432882,
1246629627297901662,
1425479519580518669,
1623890056210120886,
1512541315763947923,
1704021440836638183,
1647482165730087402,
1646555425801663932,
1509073449693664588,
1589071644767630653,
1594794846453110150,
1193682618395282825,
1640586882392797460,
1192687567427948630,
1262254789381633295,
1390783559130766459,
1421232370291422394,
1644310216649817284,
1532719683114305971,
1435]

def keys : List Nat := keys_0

def proof_0 : List Nat := [
1557263609334265236,
1558389509241083039,
1559515409147913583,
1560630480368493973,
1561756380275324277,
1562882280182142318,
1289328016784217088,
1328731376079355245,
1567421289823844352,
1568511779716332914,
1569504603400170841,
1155173494865382527,
1353523185760718979,
1352617191615234228,
1316186886906465655,
1316186886893634936,
1316186886868317561,
1316186886881048954,
1289328016829350267,
1152924823579918716,
1338869993212900365,
1491857153501332640,
1431243321491383327,
1313984898902830193,
1341231729006005410,
1386108392988439627,
1424443840586347683,
1336624771009662080,
1330997465112034470,
1236309692805982376,
1230681249876619433,
1462653042237231234,
1281419555180504195,
1459276632189809885,
1248683766287034540,
1422257101047166174,
1475012700832845843,
1373933348306612525,
1347794671237189632,
1204838388737349904,
1490691802024426691,
1348959001435829316,
1154172892843344144,
1152925080427482421,
1356886577708665858,
1327451575700044854,
1193554232998065227,
1386175338409914496,
1291414088903429325,
1438061341651917856,
1317319505020580889,
1240928741154269352,
1577529918280028290,
1574196388063987844,
1274647743461353510,
1435810865905499361,
1590106292476047664,
1439041102176909618,
1152925080427453828,
1356886577708665858,
1327451575700044854,
1291414066405012555,
1293686668831906848,
1344509363505710087,
1283668914242443393,
1281419634459911194,
1470467461537358932,
1260129501960333484,
1581097990526206255,
1205133328547836130,
1152924823748750643,
1489690146931622921,
1483231600899830820,
1505362809002691968,
1444756332225985610]

def proof_1 : List Nat := [
1304979707517877302,
1503134799082142777,
1433520420761597003,
1498912852700005553,
1211569762002587667,
1267060762122410212,
1730594143197336669,
1440278017111213442,
1264451610155811080,
1407388609601049649,
1694733559626031334,
1717424515198421127,
1285777818169493507,
1723770460240415794,
1719679596559322501,
1735105768053007752,
1163054607009702920,
1214053273239041169,
1217246293635656847,
1212949453908067439,
1184689774761359671,
1176896394539116777,
1354801768578513131,
1595636710401954117,
1198173429599447257,
1285991017202388167,
1226354629675462727,
1229941238763883667,
1154212347780539707,
1194709543666352244,
1243102413272956965,
1208428247898967079,
1287366553826992357,
1219602499905852735,
1218284247611222224,
1233213534913177653,
1174661115407331751,
1599996250370057520,
1416821215694216299,
1419077414640922019,
1200676680557057425,
1736445733827300766,
1152925069547569466,
1509947673780771912,
1193554303739276401,
1386175477207822464,
1466115501199854797,
1514467768425216206,
1176634696725194790,
1633785567546290293,
1511026063895446614,
1387204383668904078,
1212658030473618701,
1744066688966995214,
1157531112661596182,
1391932689529323601,
1421444498942331114,
1279579106912470266,
1502048580297297092,
1408748363866937775,
1246392217767212281,
1184729517236760069,
1458148285302968553,
1336749042850651420,
1447033323327229987,
1303228054765607165,
1284931312567726322,
1497508878466998380,
1506510255111332926,
1241272000582000107,
1162407422502171137,
1606085368066930178,
1512563303418934705,
1152925013918220709,
1329702224294724617]

def proof_2 : List Nat := [
1334367488803251358,
1366160997352658081,
1496434551256442261,
1174446911343789233,
1302696032633099347,
1489689970897697849,
1327451575700216885,
1401828052901731587,
1322967706988946460,
1363912476497972389,
1317319505020580889,
1358284071108769959,
1240928696099002497,
1230681242236699033,
1235168344892625026,
1462652943409978447,
1622467360489596035,
1281419786818219076,
1485291136610724880,
1459276632189854804,
1578701296926656559,
1693807770842976357,
1257874389766067255,
1739552835272526881,
1726043296955100422,
1499028436929449190,
1175520089247899667,
1606755955562021136,
1647648126587337791,
1390589991395265742,
1399693924366507145,
1481016093576375619,
1475088414773907639,
1210538411665081482,
1470467333822848059,
1590061184357762126,
1198011598292234357,
1192453867839032645,
1695952071235708221,
1731643379282344971,
1643148099104859450,
1625024778268058861,
1373917055260332147,
1309506373298421892,
1285777901969592321,
1273748047573227566,
1388436115006201040,
1301756108277508388,
1303918985975227392,
1422314135161582865,
1500058413021172009,
1175598941593406660,
1289402973823278383,
1214288636643643411,
1280296688418843791,
1184689774924977451,
1207005421928617193,
1255416889877786665,
1314177032609902899,
1174875465518696739,
1459188348198354232,
1259014503865056544,
1388475573830034643,
1308610307874339108,
1219408326399543505,
1201899334249047271,
1196928605194564109,
1225192549360311494,
1156872400459218003,
1153049049456211058,
1178890923502798966,
1162374038814736903,
1360639188763940354,
1290286905146100112,
1297502909787898385]

def proof_3 : List Nat := [
1167702241566526660,
1333247080022571165,
1256843296921257121,
1238770519098058804,
1453988774629525790,
1410054493582901533,
1157446125139234070,
1214075353814910367,
1444700020001638543,
1338861049980393639,
1181352959929391267,
1341107333971844221,
1298406905540157598,
1309507536180913270,
1227309019640691735,
1182268623272675397,
1310962148397124713,
1179163622196205893,
1247942431322804743,
1206137975157730585,
1267053195572582594,
1214964872574449940,
1311769126379750485,
1271588527742683340,
1251226707004897597,
1349992593674653902,
1202910820606101541,
1178144307267520011,
1272271396277510670,
1628513498799656264,
1157425123767511552,
1205966345193213343,
1211686052580819138,
1234077626154403911,
1187255971824575575,
1245692829872721301,
1306496896635773347,
1362346782922826230,
1200678986952459667,
1316186886707024083,
1313985010520312953,
1277959211443164187,
1211569762002587975,
1615764640637177010,
1629443671587292238,
1196919668267418024,
1626992857820728330,
1282761182401684498,
1579844682483358827,
1611324821622641853,
1593407195802123538,
1482028885427503288,
1316187055294775299,
1309506396889431094,
1281277600845730003,
1268976183131885569,
1235168589871723785,
1237437831343998021,
1297072038131944513,
1613434906408422410,
1595655361057135672,
1410806503417613455,
1228456316024951845,
1377020110937936926,
1737288919313255463,
1735103461516659833,
1415287206602456121,
1477479766491967519,
1417531390478744639,
1411891973923753054,
1387173645571546249,
1210449489527567395,
1615764331446719546,
1597945001662743630,
1603484329395515397]

def proof_4 : List Nat := [
1158667971380893832,
1746376736225354898,
1738414051583083642,
1496565527372452919,
1316187055294775299,
1281277600845730003,
1579698132755011755,
1433739058327445676,
1246407777233288466,
1302696032632986653,
1285777818169519181,
1327451809883724879,
1321823141215939651,
1438061376093333747,
1613434395306360864,
1595655361057135672,
1377020001430604890,
1620174384521276843,
1442524308645723193,
1439148797231107278,
1210449276062358665,
1597944879303988362,
1603484197563297797,
1167558206937282796,
1183478090388481181,
1172277534007571589,
1153049049148951746,
1168922925067222134,
1169971701290699931,
1165344897360756886,
1216434859324555775,
1286012118401872007,
1171009667469452359,
1289396391674683899,
1283648001336757267,
1214937294469975316,
1635267611896876411,
1393889522909258974,
1231963460018994390,
1241206867048367159,
1424828540167170561,
1505802264128921606,
1373830051892559875,
1283527115722131473,
1406324928385505280,
1237437831343914038,
1297072038131944513,
1377019812471940144,
1415287206602574887,
1404066767047774281,
1390589991395102958,
1387173787414534156,
1316186886707161226,
1401828172756055053,
1415287290394197046,
1503134816195974171,
1304979683927010381,
1237437878615871699,
1399703834706774033,
1321823105717521473,
1285777831086903297,
1264451610155717669,
1498672942243980339,
1406325078879343665,
1505802392902526164,
1388298412742725651,
1416395508059184187,
1203948978133224662,
1180418094961525251,
1532825865314894237,
1153273684620863697,
1280156334142524461,
1606755945639179289,
1489701138838498485,
1620174384432221288]

def proof_5 : List Nat := [
1214923180247356499,
1629255449700256865,
1376012964794362969,
1250954050527234183,
1611195199100405763,
1283527443296351337,
1228411850237007872,
1507655189846402074,
1699347332671728656,
1612294711773887613,
1197127784291868947,
1581001491184322892,
1512214868882668851,
1585406210124257613,
1517781699455925683,
1603370933919646132,
1260129900653729932,
1778163732141063606,
1789423893346825655,
1387327898642568528,
1587755300174168176,
1379323451642428530,
1274791593695903870,
1505543810845172877,
1732809878134587712,
1280156115427077396,
1606755945639179289,
1489701138838498485,
1620174384432221288,
1371397888136451155,
1232917785246554112,
1271169654120846402,
1250954050527122534,
1737289183326012457,
1584279042778459152,
1611195199100822562,
1613719581210506345,
1589002526648592389,
1627220442786878557,
1274791785879057451,
1384952757825515661,
1194772257832995954,
1741815877046107147,
1704826112173408264,
1721619764094195852,
1630349812734270535,
1157531086932686870,
1513553832517589098,
1193783788460597248,
1649567616289738771,
1365005404159978611,
1431464287145486715,
1396534934133427585,
1370670118145877379,
1505543803562366363,
1732809575316324672,
1297043421040899096,
1613434906408422410,
1626992778245348432,
1175520328705676325,
1490726020198059096,
1174353532183424123,
1283527548524198916,
1375900390398298159,
1228411848104156212,
1250954050527122534,
1737289183326012457,
1739553174364613648,
1509947660840727587,
1614546513735093330,
1589983400543195198,
1212696513526913164,
1744066688966976620,
1745169500172993658,
1661944815128297553]

def proof_6 : List Nat := [
1300416591726699716,
1175520320117175320,
1490725813871672383,
1174353545251826811,
1514467871310642180,
1290587199252018456,
1192339040536494086,
1613434603653377305,
1575251741252254731,
1460439723116295611,
1694967950106551483,
1464986208130530749,
1611324829964979374,
1724244837616055503,
1523652880017960270,
1729391493243018688,
1589982927986704667,
1388341263890622658,
1721715887647554823,
1782794935604583483,
1786046937280599375,
1663215286153650372,
1505576884273011840,
1329702224294576448,
1175520008756864051,
1291414042569833535,
1280156024905554976,
1164344443678124047,
1388605358009953497,
1413069504484942972,
1664238636813729019,
1741004546215770321,
1633124955682406726,
1179943459394845006,
1262194344412099997,
1253591766025693235,
1159128294454540699,
1318518982537388438,
1215150600141094266,
1191564143651745877,
1200579040909543945,
1372911878090870184,
1261589668316686841,
1153236301146774031,
1528154381638321161,
1174353206807146527,
1404066885875838075,
1530405182750856275,
1374095117955542197,
1228455968128439486,
1232990348688567363,
1399703834707106839,
1608944496631035028,
1622466968146824257,
1235168399601029121,
1297535013114682708,
1196919605977715749,
1525903898152307722,
1613434809824285745,
1413069479162149899,
1162144457261538549,
1389673999609589788,
1277959215760151579,
1264451676760316984,
1665441486639162580,
1736709851441417721,
1631518456222319008,
1212658539443541080,
1629255289656587307,
1633785758678539372,
1740665896250653805,
1667683200618858764,
1153236175506589087,
1210449208186244141,
1375900472052286542]

def proof_7 : List Nat := [
1509947673780771912,
1248735693445876800,
1285777818169910306,
1230681710350371890,
1507654818343689239,
1514467630857487401,
1404078567025166487,
1722001584507106340,
1702663572460934229,
1473982240610355211,
1515529757074455671,
1314165204904319128,
1302696188476355925,
1538179618158365790,
1153236175520124113,
1494091610093390850,
1334367488803251358,
1246441778268276783,
1285777818169793565,
1459276665327782962,
1336624730181069830,
1505468031684625511,
1210449267433722956,
1275020513249538172,
1191222330741128649,
1467362368714732707,
1488498255132416019,
1461529143944697120,
1330997391111920929,
1373738747725033641,
1494091307274993950,
1334367488803251358,
1371398024827454806,
1509947317288114222,
1291414349673485414,
1285777818169504793,
1230681577320719386,
1507654818343689239,
1336624730181222500,
1505468068134175847,
1212696799048160332,
1585406171059450105,
1378257835817808120,
1194772257833171031,
1741815864131648631,
1167799316473239571,
1429044238331720827,
1515529614157747379,
1462652837241630889,
1746390898739502265,
1747421147772843230,
1175534359545101535,
1204090816251064606,
1672107855961119948,
1373943472534655183,
1482969762199765278,
1512214458911753336,
1488554032657401918,
1477398618734476506,
1393092454166696987,
1479662382148185270,
1475144519802896527,
1160131028257343488,
1288166959343475835,
1153134860450137409,
1227309019826272374,
1267878771813304389,
1229578433180270677,
1247942431747366203,
1191623349119560985,
1538327931102721545,
1370648391001068753,
1157867270477714843,
1193699171825180690,
1672318895694895405]

def proof_8 : List Nat := [
1311898944037543119,
1528157461515024493,
1674751179435842019,
1460867513965527531,
1223305665904361997,
1361219748177753410,
1155173611716346321,
1269222368674329731,
1160016735073598769,
1675463313870323835,
1299588803174994035,
1298465145408894071,
1170119277658924179,
1351236034187270298,
1277108181873559837,
1153236175502200119,
1732809590356360212,
1500908453463647359,
1194620621017105511,
1498672869157149776,
1501971915143025725,
1477398385490438197,
1604524153085508706,
1304980021107102747,
1398597794837662780,
1371494746280892607,
1402974731510041664,
1624764272098789379,
1283527013790932107,
1285778248826268767,
1622466917730163764,
1729391506166901776,
1680074084788000839,
1167558510620598678,
1175893626953140381,
1160938050867475759,
1319773536788790385,
1154172752263922893,
1182332368105504884,
1435743516418597993,
1210592031111528655,
1226187534100403273,
1320849931781570707,
1369350503226562570,
1176822701498625233,
1438230482678524126,
1249204769865796632,
1261013498597489157,
1254673743720069647,
1367399956906801219,
1238834181575826501,
1258057014116881717,
1295362183043212341,
1677684379136286080,
1192663476419463251,
1457250950960929277,
1336983314069848552,
1162490566652659747,
1167558510620463571,
1160938050464778397,
1319773536788790385,
1154172752263922893,
1182332368105504884,
1435743516418597993,
1210592031111528655,
1226187534100403273,
1320849931781570707,
1369350503226562570,
1176822701498625233,
1169041594929786078,
1247852402253719694,
1288375912679725337,
1223038625236886849,
1351392407504066878,
1300416591726510279]

def proof_9 : List Nat := [
1281277600845729903,
1291413916919910401,
1271169703467938841,
1246407777601322109,
1191222331226610717,
1581001269906376919,
1471867150529748254,
1630858823440904440,
1376975893601726992,
1195042761094545536,
1285993317627113509,
1178893273214788679,
1260435206896202247,
1178150944067663275,
1473205193861581320,
1179943409887167967,
1377135025458296221,
1173749565219678336,
1278260634379665817,
1154172752263922884,
1535807792166731892,
1171381237608180039,
1232100936412972539,
1232918734439547959,
1201899334249047463,
1157867270477714957,
1193895005154009106,
1681435940885715245,
1162497243171215697,
1470729878576860668,
1683587901794008393,
1375277095393188872,
1183863368432425103,
1216124814301291653,
1387217601413856391,
1327960654013938983,
1494091166912846246,
1626992477556834503,
1194620729028551728,
1371364988802092123,
1285777818169493507,
1232990382029087795,
1408543878130598953,
1164344662774047871,
1158658993734957070,
1503197572125170906,
1495216218276537585,
1178970124895614997,
1624931309882567735,
1376975893368893482,
1539320796246665344,
1541472790674405579,
1153236188772396156,
1732809760018953229,
1192339134110441948,
1410806503417838603,
1373720261872882725,
1283527115722131473,
1406324928385505280,
1228455912320085059,
1408543878130691088,
1413069586139767935,
1323199618292594775,
1312814695435102223,
1158658993735244253,
1503197572125218887,
1495216218276605138,
1463797448279852226,
1735105304088536259,
1153236238745465891,
1500908294407240724,
1373720268353344657,
1283527115722131473,
1194620620737992704,
1610563756694490203]

def proof_10 : List Nat := [
1487576857679317021,
1488498283842421876,
1314033252870131822,
1277959215760151579,
1264451676760316984,
1693554983128308944,
1482016637274030141,
1327729867129618717,
1542733868383076630,
1441347901185851443,
1400950503113752819,
1482951221122695475,
1707128447886688575,
1279320568146952483,
1326408001919123867,
1705824175897182721,
1300416591645769924,
1343372641570176020,
1356886582157808799,
1291414051406282021,
1336624796919776263,
1212658451811986913,
1386265923571471452,
1514533345925776548,
1381782905613918400,
1382741761417593959,
1488498163718608915,
1248735355321978990,
1167799089933413859,
1604524069131433083,
1652227886421231619,
1429044238331737193,
1658984018288645299,
1330997432885198948,
1238675841693690024,
1230681242236696746,
1507655146991275107,
1649978022634724375,
1159844129906427966,
1430039657022995679,
1183856502839458925,
1748617598095873087,
1588058189862466025,
1388375537588670508,
1159897012669253632,
1705862611327804539,
1319768014537662660,
1154269639126027469,
1182324644666106996,
1153151738682074605,
1297257038489218160,
1214923404476451850,
1282771950979318964,
1620174766758448164,
1709324300082078907,
1153151513293623506,
1399693926320082412,
1543870769800516746,
1494091166832285892,
1730677637310106844,
1297257038489218160,
1613434906408422410,
1212658423453228112,
1629255289656366172,
1501971703047439463,
1477398385490438197,
1302696116633091170,
1174395205166778862,
1607790688354073604,
1710447971093830763,
1617944554631485745,
1732809985645505648,
1613434395306361032,
1608944024262218075,
1604612308216477701]

def proof_11 : List Nat := [
1622466922096796753,
1196920110598056976,
1629255289656480829,
1246407571073683572,
1624931397866482743,
1720468973602476040,
1388681360633256031,
1175893627246854144,
1326577546786205999,
1164321456452056577,
1195029521278970915,
1256562632978116645,
1337796964738182453,
1198033571399691505,
1179030526043973831,
1187255971638188551,
1265966698593258901,
1252020492334947600,
1235693932033157141,
1174649485644738873,
1436662810244338998,
1264469475269416181,
1711459153588884755,
1162501586460642389,
1276198840132721156,
1153151626254633462,
1512405992984591380,
1574215183980976476,
1285777818169493611,
1245277521105198132,
1461529421919048737,
1230992582523303011,
1739552830793456663,
1510088218218011712,
1741815574164537544,
1386265923571209274,
1514533345925776548,
1431372046007301440,
1517781506277575784,
1158870985794089220,
1748657261708305516,
1494091166832075798,
1426796999777504476,
1212658193878015046,
1744066493643293876,
1194620620739236956,
1245277619109768236,
1377046252274182291,
1510088052611340476,
1281391998663967860,
1283527285475386402,
1230992454438897765,
1737288921315882083,
1492364172145702183,
1501971715603096607,
1159844349846292542,
1429044598999626971,
1747421108956052589,
1380422576586848460,
1547051567810609383,
1713889263186084055,
1279022738908272755,
1379371424486023579,
1153134860450137297,
1186772222985943158,
1281311497137427861,
1159897999435901135,
1464933244718020731,
1610585657415068030,
1327580028338600132,
1714071678185660694,
1363765098135530611,
1366019139819451769,
1158860278590498197,
1160840206794922392]

def proof_12 : List Nat := [
1373821093786167418,
1245277619267568030,
1574214991694129299,
1715923257593629742,
1167812407477986339,
1157446033924455581,
1156512528042503583,
1210472142349534322,
1226187534100403273,
1235361829030502547,
1281532502001908756,
1189202244542671055,
1373767227488088215,
1290832360243214344,
1615789955102015801,
1174353507410794651,
1228455965078486020,
1613434395820446750,
1464832150763624453,
1281277600845819033,
1293686607454523393,
1468215372734907399,
1300416591755226196,
1395374969349971146,
1174353206807146527,
1417531518066326591,
1371364991948755147,
1281277627871759399,
1235168399601029121,
1297043421274539077,
1414143723072169008,
1314142031328583876,
1309506396889499933,
1268976201444211769,
1392972613965417532,
1153137140003494102,
1730677706230880411,
1293686602093562925,
1604612308216477899,
1748617135967872081,
1285777901969592321,
1230681242236819502,
1248735259644726322,
1622466939228081216,
1469392281810770967,
1624764272099206178,
1382760232829347878,
1192453566954152078,
1728268491543321850,
1733895214244205629,
1719409711256166485,
1628098010759474271,
1211515995628777494,
1327436200749136989,
1303919075097845014,
1325486743173117201,
1282953089339656475,
1730677622270066884,
1297043421117549613,
1196920110597573642,
1741815574164837437,
1604612308216477899,
1748617135967872081,
1285777901969592321,
1230681242236819502,
1246441656994040882,
1737289292819029064,
1726043599552375824,
1720469070203489362,
1633785758678539372,
1742917698211822701,
1328664200535740658,
1413226625098580164,
1406443765795865801,
1404078567025178827]

def proof_13 : List Nat := [
1297043421117262869,
1282953294180820016,
1287046739415651460,
1294213304798092423,
1414143597754944551,
1384952551723704574,
1327451429757140165,
1152997913164668147,
1153140625447784604,
1152995549885173916,
1153004511386865820,
1153135354320195740,
1153000115411292316,
1153492702095151260,
1153171412671862265,
1153162849597725992,
1153147454446837032,
1153479337262128424,
1153367188011289952,
1153083511878520160,
1153047395535236602,
1153380565747173883,
1153049595607064060,
1153051524005480957,
1153002317637865982,
1153169214751758594,
1610178157322774015,
1550536809143863296,
1327661939930957971,
1380600996118701334,
1204151215768045799,
1180395122334207491,
1189085548543215005,
1169934255670715543,
1168695258516580506,
1293968046136976526,
1292538696072059263,
1261264112233519305,
1315354720901262863,
1192585300039206117,
1372716100596528637,
1290849832041261561,
1159111764096324113,
1430317524544933272,
1460333081620865515,
1178266394786134541,
1214938395363761672,
1279467977561233924,
1488689585319862683,
1443563119664376033,
1732996727670573174,
1208129093729566848,
1157880307845712101,
1166690711503972370,
1374965708886315240,
1239762061691745423,
1242016091563156619,
1392977006524690535,
1733885945126803669,
1735012054244291990,
1553742199483565138,
1553742175686218005,
1443403812112065813,
1181380547686067318,
1195821177823566973,
1736137794103890200,
1199654053902026874,
1197403398694284288,
1192900932938279936,
1411326539215449088,
1627504860672302080,
1728833666147688448,
1328016544155313152,
1740888966308340736,
1743237764741277925]

def proof_14 : List Nat := [
1551827858239803697,
1204149415109093883,
1321144051421428227,
1263502848757348362,
1277026710641141765,
1174570901888550199,
1256748410191738164,
1257655634490494004,
1425858876075496837,
1386442426813522343,
1322388437317274080,
1167720210799017984,
1748522600979512477,
1749648678055038102,
1750774571338027050,
1382064219516773583,
1280734602282244096,
1271729506487736320,
1540446744556883968,
1554992588468281878,
1153510883933187355,
1218372187742742]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_138483.Certificate

namespace PEqualNP.Outside.L_meta_138483.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138483.Certificate

def row (j : Fin 5) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[15,23,33,66,140] : Array Nat).getD j.val 0).testBit v.val)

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

theorem fact27 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact28 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact29 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

set_option maxHeartbeats 3000000 in
theorem fact30 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (wire C 1 0 false) else (wire C 1 0 true))) else (if n < 52 then (wire C 2 0 false) else (if n < 53 then (wire C 2 1 false) else (wire C 2 0 true)))) else (if n < 57 then (if n < 55 then (wire C 2 1 true) else (if n < 56 then (tap C 0) else (tap C 1))) else (if n < 58 then (tap C 2) else (if n < 59 then (reach C (row 0) 2) else (selected C (row 0) 2 false))))) else (if n < 66 then (if n < 63 then (if n < 61 then (selected C (row 0) 2 true) else (if n < 62 then (reach C (row 0) 1) else ((selected C (row 0) 2 false) && (wire C 2 1 false)))) else (if n < 64 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else (if n < 65 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true)))) else (if n < 69 then (if n < 67 then (reach C (row 0) 0) else (if n < 68 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 70 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 71 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else (selected C (row 0) 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 98 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 100 then (selected C (row 1) 2 true) else (if n < 101 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false))))) else (if n < 105 then (if n < 103 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 104 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 106 then (reach C (row 1) 0) else (if n < 107 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 110 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 112 then (selected C (row 1) 0 true) else (if n < 113 then ((selected C (row 1) 2 false) && (bare C 2 false 3)) else ((selected C (row 1) 2 true) && (bare C 2 true 3))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 1 false) && (bare C 1 false 3)) else (if n < 116 then ((selected C (row 1) 1 true) && (bare C 1 true 3)) else ((selected C (row 1) 0 false) && (bare C 0 false 3)))) else (if n < 118 then ((selected C (row 1) 0 true) && (bare C 0 true 3)) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 137 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 141 then (if n < 139 then (selected C (row 2) 2 true) else (if n < 140 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 142 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 143 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then (reach C (row 2) 0) else (if n < 146 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 148 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 149 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 0 true) else (if n < 152 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 154 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 155 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 158 then ((selected C (row 2) 2 false) && (bare C 2 false 2)) else ((selected C (row 2) 2 true) && (bare C 2 true 2)))) else (if n < 160 then ((selected C (row 2) 1 false) && (bare C 1 false 2)) else (if n < 161 then ((selected C (row 2) 1 true) && (bare C 1 true 2)) else ((selected C (row 2) 0 false) && (bare C 0 false 2))))) else (if n < 165 then (if n < 163 then ((selected C (row 2) 0 true) && (bare C 0 true 2)) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 188 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 190 then (selected C (row 3) 2 true) else (if n < 191 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 194 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 196 then (reach C (row 3) 0) else (if n < 197 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 200 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 202 then (selected C (row 3) 0 true) else (if n < 203 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 206 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 208 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 3)) else ((selected C (row 3) 2 true) && (bare C 2 true 3)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 3)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 3)) else ((selected C (row 3) 0 false) && (bare C 0 false 3)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 3)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 239 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 2 true) else (if n < 242 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 244 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 245 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 249 then (if n < 247 then (reach C (row 4) 0) else (if n < 248 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 250 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 251 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 0 true) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 0)) else ((selected C (row 4) 2 true) && (bare C 2 true 0)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 0)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 0)) else ((selected C (row 4) 0 false) && (bare C 0 false 0))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 0)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 273 then (if n < 268 then (if n < 266 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else ((selected C (row 4) 2 false) && (bare C 2 false 4))) else (if n < 267 then ((selected C (row 4) 2 true) && (bare C 2 true 4)) else ((selected C (row 4) 1 false) && (bare C 1 false 4)))) else (if n < 270 then (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))) else (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))))) else (if n < 278 then (if n < 275 then (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else ((selected C (row 4) 1 true) && (bare C 1 true 5))) else (if n < 276 then ((selected C (row 4) 0 false) && (bare C 0 false 5)) else (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else ((selected C (row 4) 2 false) && (bare C 2 false 6))))) else (if n < 280 then (if n < 279 then ((selected C (row 4) 2 true) && (bare C 2 true 6)) else ((selected C (row 4) 1 false) && (bare C 1 false 6))) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 6)) else (if n < 282 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else ((selected C (row 4) 0 true) && (bare C 0 true 6)))))))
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
    toClause (fact13 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 3 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact6 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 1)),
    toClause (fact10 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact23 C (row 1)),
    toClause (fact11 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact12 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (fact26 C (row 1)),
    toClause (fact13 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact13 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact13 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 3))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 1) 3 h.1 (h.2 1).1 ((h.2 1).2 3 (by decide))),
    toClause (fact13 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 6))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact17 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact7 C (row 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact8 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (fact24 C (row 2))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact12 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact30 C (row 2)),
    toClause (fact27 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 2))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 ((h.2 2).2 2 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (fact13 C (row 2) 5 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact19 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 3)),
    toClause (fact25 C (row 3)),
    toClause (fact26 C (row 3)),
    toClause (fact30 C (row 3))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact27 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 1 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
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
    toClause (fact16 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 3))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 ((h.2 3).2 3 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (fact13 C (row 3) 6 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 4)),
    toClause (fact19 C (row 4))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact22 C (row 4)),
    toClause (fact9 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact25 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact30 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 0))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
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
    toClause (fact16 C (row 4) 0 h.1 (h.2 4).1 ((h.2 4).2 0 (by decide))),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 1))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 ((h.2 4).2 1 (by decide))),
    toClause (fact27 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 3 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 4) 6 h.1 (h.2 4).1 ((h.2 4).2 6 (by decide))),
    toClause (fact13 C (row 4) 7 h.1 (h.2 4).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc⟩
end PEqualNP.Outside.L_meta_138483.Graph

namespace PEqualNP.Outside.L_meta_138483.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138483.Graph

theorem PEqualNP.Outside.L_meta_138483 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138483.Graph.ruleOut C small sep
