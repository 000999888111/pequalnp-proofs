import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137285.Graph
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

end PEqualNP.Outside.L_meta_137285.Graph

namespace PEqualNP.Outside.L_meta_137285.Graph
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
end PEqualNP.Outside.L_meta_137285.Graph

namespace PEqualNP.Outside.L_meta_137285.Certificate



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

end PEqualNP.Outside.L_meta_137285.Certificate

namespace PEqualNP.Outside.L_meta_137285.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [134,129,99]]
def block1 : List (List Nat) := [[138,119,103], [132,111], [132,135], [132,139], [133,142,144], [145], [119,67], [129,35], [143,3], [147,118], [147,68], [149,120], [151,128], [151,36], [153,130], [155,142]]
def block2 : List (List Nat) := [[157,144], [146,148,150,152,154,156], [159,118], [161,120], [163,128], [165,130], [167,6], [169,144], [158,160,162,164,166,168], [119,73], [129,41], [143,9], [119,75], [129,43], [143,11], [183,118]]
def block3 : List (List Nat) := [[183,78], [185,120], [187,128], [187,46], [189,130], [191,142], [191,14], [193,144], [182,184,186,188,190,192], [195,118], [195,80], [197,120], [199,128], [199,48], [201,130], [203,142]]
def block4 : List (List Nat) := [[205,144], [194,196,198,200,202,204], [207,114], [206,115], [207,208,210], [206,209], [206,211], [209,211], [215,208], [215,104], [217,210], [217,108], [213,112,214,216], [212,219], [212,221], [219,221]]
def block5 : List (List Nat) := [[225,98], [227,220], [227,100], [229,208], [229,102], [231,210], [231,106], [230,211,107], [223,110,224,226,228,230], [222,231], [223,232,234], [222,233], [222,235], [233,235], [237,208], [237,66]]
def block6 : List (List Nat) := [[239,210], [239,82], [238,211,83], [241,218], [241,34], [243,220], [243,50], [242,221,51], [245,232], [245,2], [247,234], [247,18], [236,238,240,242,244,246], [209,69], [211,85], [221,53]]
def block7 : List (List Nat) := [[235,21], [209,73], [211,89], [219,41], [221,57], [233,9], [235,25], [211,91], [219,43], [221,59], [233,11], [235,27], [261,208], [263,92], [265,44], [267,220]]
def block8 : List (List Nat) := [[269,12], [271,234], [260,262,264,266,268,270], [273,208], [273,78], [275,210], [275,94], [277,218], [277,46], [279,62], [281,232], [281,14], [283,234], [283,30], [272,274,276,278,280,282], [296,115]]
def block9 : List (List Nat) := [[297,298,300], [299,301], [305,298], [305,104], [307,300], [307,108], [306,301,109], [303,112,304,306], [302,113], [302,307], [303,308,310], [302,309], [302,311], [309,311], [312,111], [313,322,324]]
def block10 : List (List Nat) := [[323,325], [327,66], [329,82], [331,308], [331,34], [333,310], [333,50], [335,322], [335,2], [337,324], [337,18], [326,328,330,332,334,336], [299,69], [309,37], [311,53], [301,87]]
def block11 : List (List Nat) := [[311,55], [323,7], [325,23], [339,72], [341,300], [341,88], [343,308], [343,40], [345,310], [345,56], [347,322], [347,8], [349,324], [349,24], [338,340,342,344,346,348], [351,74]]
def block12 : List (List Nat) := [[353,300], [353,90], [355,308], [355,42], [357,310], [357,58], [359,322], [359,10], [361,324], [361,26], [350,352,354,356,358,360], [309,45], [363,298], [363,78], [365,94], [367,308]]
def block13 : List (List Nat) := [[367,46], [369,62], [371,322], [373,30], [362,364,366,368,370,372], [387,114], [386,115], [387,388,390], [386,389], [386,391], [389,391], [395,388], [395,104], [394,389,105], [397,390], [397,108]]
def block14 : List (List Nat) := [[396,391,109], [393,112,394,396], [392,113], [392,395], [392,397], [393,398,400], [392,399], [392,401], [399,401], [405,398], [404,399,99], [407,400], [406,401,101], [409,388], [409,102], [408,389,103]]
def block15 : List (List Nat) := [[411,390], [411,106], [410,391,107], [403,110,404,406,408,410], [402,111], [402,405], [402,407], [402,409], [402,411], [403,412,414], [402,413], [402,415], [413,415], [389,67], [391,83], [399,35]]
def block16 : List (List Nat) := [[401,51], [413,3], [415,19], [417,388], [417,68], [419,390], [419,84], [421,398], [421,36], [423,400], [423,52], [425,412], [427,414], [416,418,420,422,424,426], [429,388], [431,390]]
def block17 : List (List Nat) := [[433,398], [435,400], [437,412], [439,414], [439,22], [428,430,432,434,436,438], [389,73], [391,89], [399,41], [401,57], [413,9], [415,25], [441,388], [441,74], [443,390], [443,90]]
def block18 : List (List Nat) := [[445,398], [445,42], [447,400], [449,412], [449,10], [451,414], [451,26], [440,442,444,446,448,450], [453,388], [455,390], [455,92], [457,398], [459,400], [459,60], [461,412], [463,414]]
def block19 : List (List Nat) := [[452,454,456,458,460,462], [389,79], [391,95], [399,47], [401,63], [413,15], [415,31], [465,388], [465,80], [467,390], [467,96], [469,398], [469,48], [471,400], [471,64], [473,412]]
def block20 : List (List Nat) := [[475,414], [464,466,468,470,472,474], [477,114], [476,115], [477,478,480], [476,479], [476,481], [479,481], [485,478], [487,108], [483,112,484,486], [482,113], [483,488,490], [482,491], [489,491], [503,505]]
def block21 : List (List Nat) := [[507,478], [507,66], [509,480], [509,82], [511,488], [511,34], [513,490], [513,50], [515,502], [515,2], [517,504], [517,18], [506,508,510,512,514,516], [531,478], [533,86], [535,488]]
def block22 : List (List Nat) := [[537,54], [539,502], [541,22], [530,532,534,536,538,540], [543,478], [543,72], [545,480], [545,88], [547,488], [547,40], [549,490], [549,56], [551,502], [551,8], [553,504], [553,24]]
def block23 : List (List Nat) := [[542,544,546,548,550,552], [555,478], [555,74], [557,480], [557,90], [559,488], [559,42], [561,58], [563,502], [563,10], [565,504], [565,26], [554,556,558,560,562,564], [481,93], [491,61], [503,13]]
def block24 : List (List Nat) := [[479,79], [481,95], [489,47], [491,63], [503,15], [505,31], [579,114], [578,115], [579,580,582], [578,581], [581,583], [587,104], [586,581,105], [589,582], [588,583,109], [585,112,586,588]]
def block25 : List (List Nat) := [[584,113], [584,587], [584,589], [585,590,592], [584,591], [584,593], [597,590], [597,98], [596,591,99], [599,592], [599,100], [601,102], [603,582], [603,106], [602,583,107], [595,110,596,598,600,602]]
def block26 : List (List Nat) := [[594,597], [594,603], [595,604,606], [594,605], [594,607], [605,607], [583,83], [591,35], [593,51], [605,3], [607,19], [609,580], [611,84], [613,590], [613,36], [615,592]]
def block27 : List (List Nat) := [[615,52], [617,604], [619,606], [619,20], [608,610,612,614,616,618], [633,580], [633,72], [635,582], [635,88], [634,583,89], [637,590], [637,40], [639,592], [639,56], [641,604], [641,8]]
def block28 : List (List Nat) := [[643,606], [643,24], [632,634,636,638,640,642], [581,75], [583,91], [591,43], [593,59], [607,27], [657,580], [657,78], [659,582], [659,94], [661,590], [661,46], [663,592], [663,62]]
def block29 : List (List Nat) := [[665,604], [665,14], [667,30], [656,658,660,662,664,666], [581,81], [583,97], [591,49], [593,65]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29
def keys_0 : List Nat := [
1487513916439279643,
1294912909119454426,
1211509061375425973,
1174369679008895049,
1805021435071500299,
1659029066354938289,
1161383827683599881,
1255570911639142415,
1198436964271311906,
1660798659002301581,
1653311531789871222,
1622659577221933244,
1524609508964481418,
1676748803959823598,
1682193922739407971,
1663453956418248152,
1292544390447882359,
1204847594918412341,
1678150902755777565,
1271263183552975955,
1710788779981419059,
1517151773201522171,
1423595229419207049,
1709381389217412380,
1775033323145689586,
1772577109758602740,
1306167600429212197,
1685657309274333351,
1512629077932238339,
1280512696565250419,
1377388080674281869,
1281421688666528153,
1387484872131653969,
1721627549970443514,
1427949572454734162,
1177714424773070070,
1399920368936882339,
1397349709583469660,
1405409098795647146,
1493329550913012896,
1328690775679539462,
1495649199361143915,
1190118092556177928,
1511351914929168446,
1510179559366426080,
1763577475879009661,
1192444558371586570,
1440239489293264973,
1442593480254930110,
1326694139956397541,
1166674359416729896,
1481874859209320590,
1544137950141930041,
1402000743711634802,
1500039816863343838,
1266910406353827127,
1207255018794691898,
1238648779384614100,
1599221405114055704,
1206065516764354965,
1228432698168624297,
1551742373049971916,
1456236329186895114,
1727638752728535347,
1392880248438410399,
1529559791557516826,
1795348914469417528,
1266128735109929326,
1337818768868653525,
1352591141663503847,
1216066653986035907,
1720931928457452599,
1761308222503101923,
1159879823003535363,
1227258461452041301]

def keys_1 : List Nat := [
1309645186823188482,
1514705107372348690,
1389590643013300757,
1499189253208]

def keys : List Nat := keys_0 ++ keys_1

def proof_0 : List Nat := [
1639454530167006353,
1640569399524064694,
1641695299430966289,
1642832229887570960,
1300649688025918517,
1300649688102791604,
1153057964436946357,
1153103479610408374,
1153085489067199702,
1373811279039423669,
1379713370235807942,
1356709514569593275,
1152921724805116025,
1152921711855203473,
1152921686610737297,
1356709561161415825,
1152921673335767161,
1356709599354750097,
1156320132897114233,
1317471272142258176,
1170026690967057557,
1213923527679295681,
1435978744722383455,
1164885332065312219,
1242077646006930575,
1267157735213924555,
1479574334538439055,
1284818018199854549,
1244280084868710599,
1660777289561951426,
1321892288057661558,
1250955067415094481,
1155298677071294021,
1361848615103139449,
1481915375173082318,
1156812990957308001,
1543184362359748219,
1422512996210506128,
1370236679305497022,
1313936385061876752,
1658592843268291623,
1385093368588224630,
1593210566924659816,
1803804276882000059,
1589794381084624916,
1649650156547681627,
1362360254842723361,
1183383523720313021,
1387606835338412269,
1284665209346186290,
1421129907174492347,
1664340675560456434,
1289424902779509993,
1407620275915223287,
1316176991102597520,
1606683799809633575,
1313936683702840391,
1304997276106757124,
1204790361290058787,
1290490628933812304,
1595469928089095241,
1280255271062701144,
1286103260952916159,
1663123597830788314,
1411976827424183394,
1402952761739712809,
1316176991102192697,
1361231882024584207,
1606683801987478560,
1192608811839810631,
1674379672257020937,
1277952612171398154,
1672128692554443811,
1426650852506170490,
1656371879448120476]

def proof_1 : List Nat := [
1363967502501264840,
1285876733447428115,
1283553799288880286,
1281303167855860772,
1587541370212684898,
1257958269190111453,
1413147808516648010,
1601198133421220059,
1668785364509231192,
1222790209364560915,
1222308411307252351,
1196370965143117215,
1190583240034910849,
1165833239426852942,
1326390361173550469,
1401315477239654853,
1177093405933588956,
1544832536336968070,
1154549017631264199,
1271184981076633212,
1169810006451044651,
1403074712028856513,
1180610564581292089,
1215355235937089155,
1196988842546076253,
1485569015627677887,
1231939027842050507,
1367281253384011822,
1224355839877331066,
1262568335259735433,
1486302459373747313,
1326390361460009078,
1154546818605910469,
1160899564608464506,
1152924823678490063,
1302670743819142144,
1406345847046806600,
1603610905299428366,
1617953611478780965,
1611279747665787965,
1217342134887224427,
1192608816287054910,
1876902184803877897,
1874665776006413363,
1865618455572587712,
1252004675697480802,
1413288313835703378,
1590033520553851004,
1395080272527087616,
1176690948175880398,
1662261889157058947,
1153427776436904424,
1668824881358642473,
1696111099959689376,
1174519713433628109,
1603610377013166083,
1602440601922489381,
1620237479645226137,
1266755480066608150,
1217342311922633985,
1192608818194414654,
1876902184803877897,
1302670743819467927,
1834151566416919603,
1204790361290572838,
1199099319123312720,
1406346424648567881,
1597829475748681167,
1592354759288011840,
1867871358954857479,
1409725218507955330,
1276156091184521218,
1169969432395516947,
1164383931778220225,
1192450102037319823]

def proof_2 : List Nat := [
1197536429363747979,
1214176462833221823,
1180386229216345695,
1233125390582904451,
1403528193158261147,
1273832921009027129,
1211718164907332709,
1190276333246565619,
1181496724236101710,
1225092387073693812,
1263955688604854511,
1176989835846611173,
1156416931621772678,
1253825887027202683,
1679950508256845024,
1152925230899282393,
1302670743819142144,
1281306394458467363,
1268928904144474125,
1649650152283465054,
1615953814724418820,
1277952947373102303,
1656371868536828960,
1606907040465575136,
1604651968103872768,
1152921507963986520,
1191469338653136017,
1157582345804511289,
1264494525560201349,
1173888097248623189,
1214968100287423523,
1681422694250224221,
1245476321360998631,
1337141382639736921,
1179969561116542555,
1178344621205399134,
1372919602117439891,
1526965572513934436,
1864862525146096254,
1316176991102305606,
1304997299679804426,
1825192842327329865,
1870125611289191438,
1174433805218384914,
1834151540625327408,
1408784001324942374,
1253216982025869401,
1875750710631066627,
1417629579706654785,
1830814653198452930,
1543826001226638468,
1523525466689981535,
1516709579078308102,
1152925004339624408,
1313936440906892288,
1297124798643704836,
1199099035634469961,
1424273315361059845,
1728546053734578246,
1174433878087613704,
1277952734621340747,
1874665776006442019,
1228606802139444256,
1723799059301475520,
1534725398009814151,
1237408104799391757,
1829679204250262564,
1217135612685161570,
1872440085448805413,
1528030342917901364,
1610154622271584730,
1181114526807246954,
1252004675697904705,
1246475877125527857,
1413288313835580645]

def proof_3 : List Nat := [
1427672466554614827,
1414262776317315161,
1165525745693585564,
1787098363620027659,
1549458781126575334,
1156441720561737296,
1156397068530483200,
1234132537390934651,
1169340618148750471,
1214968100702655529,
1247951230115813981,
1226810886718764671,
1371802428518719512,
1233522403199441490,
1594616295773605275,
1183480231277628603,
1243256349560944877,
1231999490088519808,
1342634822305165358,
1275778939468653091,
1164452131907906579,
1343351458699939983,
1486324421677385101,
1198037771793491062,
1182308190607427659,
1410223934666705010,
1176100398884235819,
1216069763850065282,
1201934483944810579,
1381004575140793853,
1212085372800029755,
1179085513904154867,
1377527826764390914,
1455218040396451851,
1498055124578273843,
1550966713267462709,
1500225633482125792,
1287426194913154530,
1316176991102364744,
1534725301581624347,
1422082369055745026,
1424273315360538704,
1204790131396988013,
1603351157809757241,
1427672129175866405,
1773364930846892152,
1217135540423587964,
1771073909461482558,
1313936773915059308,
1617953499791889412,
1268928849423487001,
1829678959339620378,
1265897838358008930,
1253134728949012501,
1619068840533444714,
1688898265662660616,
1419789469345836104,
1297124910304728334,
1174433708385537042,
1602218289065614381,
1210383511349240119,
1414262486412282932,
1217135774393181316,
1663123911494636574,
1667626574826415212,
1764506651014362144,
1282414413185408475,
1593222547878841373,
1766762850105656592,
1181114674968950935,
1183320805509046316,
1189221929336288493,
1243044150334611869,
1173725480498553984,
1163656217496806435]

def proof_4 : List Nat := [
1334689634140305649,
1224284541480403339,
1186754616693393808,
1288297804584768037,
1689455762047373544,
1167686859265939528,
1228881513851942003,
1493472434126643591,
1323531845063909838,
1202488632900854174,
1316176991102305486,
1370236882256061457,
1368011421323080731,
1240778176665414792,
1283553508387591179,
1592045972505085978,
1253134839476997176,
1309460217377358894,
1829678854074113060,
1422082630767158278,
1764540785435835550,
1735094240332525021,
1304997276106873901,
1199098831550065757,
1782689415672466505,
1768842078939497481,
1210435921906992216,
1730572189465887974,
1731659607513987196,
1165525745693597816,
1787098363619976324,
1789391996523682882,
1216005481949597704,
1390600971584891145,
1702458763986046108,
1152921508247751070,
1315219472320186513,
1172287285791635613,
1183533024140083385,
1164698745610664173,
1174519357740457103,
1182322472500947126,
1385080171708651634,
1249962289032975489,
1482324304376978512,
1318655489440257121,
1320841278496366747,
1270246192295598148,
1553835711479852123,
1190746188953261667,
1176989836021607502,
1193606771089871238,
1280230700642044007,
1481017259570823519,
1210614027566298577,
1189629087481650287,
1508047605355245981,
1509149002475761067,
1233305867122898340,
1693393557049898395,
1331978181261994032,
1299938554374584419,
1559618855835280615,
1184690927367062883,
1328817105858028788,
1560562428770720988,
1695998007997343797,
1307849680176138855,
1602694476946967578,
1361231679073975846,
1374809755409904656,
1775592558489187405,
1313936902805552300,
1377104367657888847,
1807165093983750225]

def proof_5 : List Nat := [
1363614525894051089,
1590908746783184915,
1281302805869615194,
1253134711678961684,
1689092267310613550,
1895192011207049437,
1901996336538483944,
1897493230884273209,
1769924160686427184,
1703717982842190059,
1152921508247915918,
1317528373774334097,
1172234581128135829,
1405335305788080313,
1196988842342774167,
1254452627936256191,
1361338359737246838,
1360229145819368654,
1321881417564704919,
1439000248392542417,
1284875079999658427,
1250962849977681095,
1165392201532939845,
1157910242694333829,
1298616725367999621,
1404486670078762433,
1698308101349933461,
1700776411178439706,
1425929665808528986,
1171139331021082000,
1164441117124476093,
1174519357740457103,
1225406820560962742,
1702632286856525039,
1267075526307397022,
1227495891001649187,
1288285821627035656,
1374809548165366127,
1325343779680629837,
1365734377846371472,
1368011421323035663,
1285876845101902984,
1385060417501515801,
1323134839408454803,
1388399585051953300,
1651974537111357626,
1377104446981998694,
1807165093983750225,
1293796564042061927,
1280274868953261182,
1587541276577839137,
1867871339557558293,
1649703527949345798,
1617954038813914167,
1425929622399681665,
1820673844205111348,
1396256208670904557,
1598965416435233044,
1817507435449491821,
1199198896063395903,
1659682699781534958,
1180015015425083393,
1172061806680069161,
1317515113054355641,
1240914475445535893,
1191642300368893125,
1310025256423979065,
1164909732506614847,
1284793852111174799,
1250962849977681095,
1360257670297437765,
1321881417564704919,
1306253940820871377,
1165392201113423035,
1182322472500947333]

def proof_6 : List Nat := [
1161231636442927218,
1331412973783092313,
1461946082459349471,
1160401777778251871,
1215443284068927561,
1347307807012067933,
1387420193865638943,
1388842662986057371,
1158601925940217492,
1342313830408106024,
1423742222525077027,
1297052614652924184,
1171148124966620486,
1316349769237415101,
1240967180058773657,
1215003240816476357,
1242387937276258909,
1558416053412863179,
1306612419999676009,
1254338293753990331,
1181496724614707318,
1557631157061084276,
1267888667762001313,
1400945469124961858,
1177093405933588956,
1709207378279573894,
1360229146190458119,
1319689987866875031,
1320804959224153234,
1710471917569398852,
1362626392999681323,
1269559182307607762,
1554974737599663686,
1566640557595660707,
1195010950796938640,
1333528724965197875,
1562868353214769548,
1716513965055921740,
1435992211353752878,
1567769712889491931,
1560839616352076852,
1718462307477343453,
1511606684915064075,
1721539635938058277,
1562185071976770149,
1452433414985637482,
1727145297529270774,
1732814382738963727,
1530294237301905408,
1428870887783077888,
1602569536789616640,
1183590283372559602,
1172269628103081197,
1424290914510095545,
1347283344933564765,
1237384954230589471,
1217136390910817797,
1206103792237519919,
1158954824678578687,
1184824011154047613,
1225069386593851630,
1245345464411446660,
1369168198350503001,
1345575933875072073,
1339393182912264545,
1279718287712758101,
1573083416490091859,
1269098123228191083,
1543764944823136836,
1348838017815674955,
1231214502468502539,
1162323680155604609,
1382983461079352868,
1389701735848694250,
1521146940567529535]

def proof_7 : List Nat := [
1218616447506566453,
1281832670962492929,
1461774724005962088,
1429168565859236959,
1594539670624262515,
1212736056032502784,
1523582568271836283,
1228793486062486740,
1463795254473959810,
1166667735464162521,
1590353545025205366,
1428870336311869682,
1339263618751116315,
1595469866045965830,
1611409522622354655,
1431068280085728634,
1605866888803808775,
1422082390583850364,
1298182420315750428,
1638604798130556424,
1646487192317881605,
1178264271616850145,
1519201938823242250,
1161379075849521675,
1749102177821031949,
1723322331010628846,
1428870336311707760,
1312842725360645147,
1168838723271402527,
1181114673958214784,
1174381363530867756,
1423168533836600395,
1818528695036446729,
1870321000256852297,
1389553486965989503,
1766587621045265490,
1769923996229954563,
1819547134782470145,
1728545583411995895,
1812909426919081018,
1425512971341691094,
1876946639848997279,
1874699220891613223,
1245376364461406737,
1867871870077985874,
1821002990317286731,
1870321642103192961,
1153378231683254273,
1361231882024584207,
1597889884368289144,
1228606804672496737,
1271380773197391040,
1764506835540765738,
1814191118331599905,
1298371632069473497,
1754173146455539219,
1620437576358328711,
1240967180054429696,
1159152488584160453,
1292134313981175421,
1212071963918461148,
1456518127609271346,
1202488632992158295,
1387142955448469033,
1228454662516127387,
1156898488247930242,
1154652144618468987,
1227782926431696512,
1297166448573061128,
1529625372527721487,
1388380824691359385,
1210490911380770448,
1250988085462975599,
1250409792816043089,
1256722086944278723]

def proof_8 : List Nat := [
1235220056380659284,
1426954304384170375,
1365734386434048415,
1768841574341600273,
1400754924905610297,
1181114671770428538,
1588668278692684844,
1690229873011969044,
1359060660360698905,
1772175453494740173,
1219490875688630412,
1234207813228560927,
1281528208954978616,
1425816467039966220,
1419789732507812255,
1374809768360180795,
1771073600051626370,
1594419016249703563,
1188014111544337449,
1431068280085966032,
1423168525266463905,
1818528695036446729,
1897509723788411922,
1768841662333918325,
1592122949203248243,
1895192004484234381,
1718198615199482926,
1313959292386156610,
1891741859478922574,
1243088678210963537,
1595835702503982167,
1333203062991473664,
1425699759990110602,
1419789732507812255,
1374809768360180795,
1188014111544337449,
1431068280085966032,
1224006451898761602,
1771074250949583906,
1241880106509931031,
1893064476351405316,
1283540808181888091,
1297095097981196300,
1424273321798700050,
1389490482996350000,
1809425699549825143,
1806057408277546030,
1718198111697410056,
1169950950167683138,
1381566761503177759,
1817570998725791953,
1590201153278230809,
1732814415804236191,
1399922630092638490,
1820673661594785093,
1604448277063400532,
1188014208203121705,
1735094240281914691,
1587592631497620621,
1867871539557387320,
1283540734031546397,
1228411852336257036,
1602586020915307522,
1280255273161073727,
1397545772835255466,
1292671743371204735,
1192347930050291837,
1870125791555134478,
1704845143109533719,
1695943977152290885,
1698198207948104836,
1459430675631596827,
1620596999923514526,
1291673578327043072,
1194634832798528732]

def proof_9 : List Nat := [
1175865036702769553,
1484573271267667059,
1596039562146307281,
1296607362610805975,
1224284311867759728,
1370236679737458204,
1764350223868687376,
1590204429071891634,
1283540309889124514,
1548236697295247372,
1241880118246644996,
1534724796913474593,
1521239280393511938,
1400754984184179754,
1771073909460886650,
1209274058096569611,
1181114768464364629,
1876947206788183281,
1735094581986348093,
1594586579917114469,
1525810426782196841,
1870125374006029382,
1366863746093845552,
1312842187511300149,
1163089228855290973,
1773367501395078318,
1543826064413322635,
1866743729181007082,
1808531117047107717,
1246476165086228876,
1751212054600051941,
1550552734790657190,
1729407902301050255,
1704844789192958066,
1703758197901562231,
1755721634974555466,
1153377866782111124,
1361231882024584207,
1174381226075126843,
1876947168165651497,
1209273934695408684,
1604448685999222907,
1872463965387444461,
1228606804530336798,
1723799021701637312,
1602749500246057986,
1280255271062873151,
1814191118331520218,
1291617431930926297,
1253216894981458095,
1867871829224516688,
1312842187511363603,
1773367129764519040,
1868995531142464581,
1706010571938701480,
1730740191542976897,
1724904494782296396,
1794788993204296011,
1788275843894608299,
1776946476082004443,
1355052869388075447,
1763441174758031811,
1727751001616202321,
1185997085874373632,
1293788748340802674,
1283045764885510269,
1198514998443296881,
1201426520777920587,
1249265523858024957,
1218870569111623731,
1411319956580412929,
1266124208337992795,
1771640223829271031,
1602401448464096378,
1228516227986550784]

def proof_10 : List Nat := [
1166559860915991938,
1161498797039163510,
1158596197526539353,
1187260402756589181,
1431261905177227320,
1763774164821504489,
1231312287364633169,
1177848566439292936,
1233305866771370387,
1332092459608560027,
1252113984873637987,
1253378489947654369,
1425828227057229344,
1208250029663383552,
1167683579264699907,
1200283021784133748,
1267197092874478075,
1227782926845918243,
1188278582155251720,
1157868231584791695,
1233305867168799877,
1218376569017455003,
1193571628558220338,
1299535977334209639,
1253376353199294695,
1722985693768664610,
1565397085883724126,
1353897989127010634,
1386038951746414927,
1179183519689140581,
1432698989261756932,
1425744543536599364,
1281682276244252021,
1532679987858233696,
1788325296659002666,
1153188015078246952,
1316177436765355067,
1870125830210888809,
1192439446376594489,
1260037575628106948,
1246433184060630023,
1867871829224699124,
1726052189624977437,
1235118921590362125,
1865618416654691368,
1521239752645639281,
1216005473158340128,
1401879656006133964,
1408672444768648402,
1552772148455916787,
1873499230707467810,
1313959719680876613,
1609081533992684566,
1309460193872342087,
1268928892398308511,
1410860583584236632,
1425880081279528025,
1170070616713295872,
1354661016034623681,
1419068362837787075,
1472728816436745657,
1184652386087478664,
1289175233095397622,
1533503279658490090,
1535209650875555867,
1255808892891440693,
1333491023714911629,
1182329166204260464,
1257761064804734069,
1174803141253752875,
1298178136546050238,
1533834438609555868,
1530293686825722204,
1528286310598762020,
1539710259884811638]

def proof_11 : List Nat := [
1517986124962021510,
1525121078156134808,
1522612874389061986,
1248688085121812480,
1281640411048393779,
1432498991962134886,
1421317111409655108,
1419789732507812082,
1280255002400947260,
1587592631497929897,
1275831770600787000,
1281306346143738883,
1499178871084623014,
1416515143089639437,
1181190600374999052,
1237408056474627410,
1546126244838444082,
1534725398009848969,
1493393327984573553,
1270467314751685018,
1550733740905641245,
1201437592677116029,
1552772146225253394,
1821188863273807044,
1873499187951828052,
1618002377596477509,
1606683994307574815,
1278024378997675012,
1273474303530249251,
1832018475205368868,
1780149548916237395,
1647800693406712196,
1611409212989443251,
1649703315743112349,
1422082390583850364,
1654155236175396395,
1593760118694368479,
1651907810664299902,
1617209462270382463,
1314116938384812318,
1617974384037837025,
1655273399840267663,
1172269628103080960,
1364673193888107705,
1232165811635938745,
1212803127407985851,
1535774851806146688,
1261501715364166045,
1660899175428407476,
1361231882024584207,
1587697406728141981,
1281306399929875467,
1651907795453402145,
1237408104799391757,
1654155199705965756,
1597889943458686015,
1271380699397604449,
1368011402212687022,
1298371699534851263,
1425819322141949008,
1208351213545945088,
1228953896881408515,
1166559860915991938,
1615781950462751862,
1304991713115360561,
1279102565496170823,
1287463291197645139,
1338792853632096495,
1427745687450204501,
1341002904290644333,
1186761211020110157,
1163460584544546341,
1184810851336502513,
1289524973664230646,
1277127002943536362]

def proof_12 : List Nat := [
1278449556022054937,
1425773270972543299,
1613822748963967349,
1342409580321186094,
1473854771382761960,
1430292366647123243,
1153362829228246577,
1587592691620150332,
1285791012321609757,
1618002377596477509,
1606683994307574815,
1278024378997675012,
1273474307786693738,
1832018479461536875,
1786904952635481283,
1428870336130456698,
1530294239497532443,
1283540309889124419,
1521239280207386636,
1548236697295645738,
1246433449206686726,
1523525349637878827,
1260037708725707783,
1210383511471803670,
1217135733582935207,
1467310429687118910,
1271279667639338099,
1818528497760689325,
1875240812527875255,
1835243262271162369,
1174373005600730222,
1559522308373339257,
1423168630744945739,
1398675902030149655,
1391974355322773767,
1503435966516342322,
1465252457455247487,
1388692207643759957,
1550552481679895656,
1414441829304393968,
1425819499481802986,
1208351213545945088,
1195019799654100483,
1186761211020109875,
1216396382912388645,
1287028969556719699,
1166559861330193647,
1787360649721989238,
1168722605671240826,
1207526601295668265,
1289722766288777763,
1265539101722033386,
1162534608362844663,
1722769112413856161,
1221072597182465656,
1289721694588502431,
1204195077615892714,
1169391115685648402,
1173888097779236905,
1218279814561053731,
1187401156374071809,
1162626897537972773,
1227782926981137958,
1239045258906474504,
1314578490320780701,
1178963442228288005,
1272389065506075132,
1491907582832484759,
1259990925897215079,
1265044412859240007,
1867375463659440725,
1239616057404284009,
1356106361658751181,
1209912493033396624,
1476485927620618307]

def proof_13 : List Nat := [
1212728530556775815,
1175564875108213888,
1203684205595219330,
1169391115685648402,
1789690579883398185,
1445232235041032659,
1154689028022634895,
1250883667291643520,
1188278582240664657,
1794070434597132431,
1244342683243377224,
1568431649004451014,
1465448188175688768,
1545042922278821439,
1727493882555679272,
1604779378521479522,
1219915900563671040,
1218590015944168991,
1187078045984393729,
1260189016191544869,
1201697118263415891,
1179186782622887421,
1278450702011851268,
1265545807809292611,
1608167035969463799,
1598257872028110365,
1423511459383593499,
1599119083037532436,
1604935352997805356,
1458578156602930231,
1607245635748514271,
1431655834252098071,
1315521194690332791,
1476218762030105757,
1175564875108214151,
1594361141725779330,
1255809545767407889,
1168824897827423629,
1159152488900890665,
1206202949067360893,
1361603466517116415,
1200568986021972174,
1160062954040762875,
1796506344777433161,
1445232235041032611,
1289175233304262031,
1796963857859664106,
1203168112283044073,
1307479058846828073,
1798294236320662889,
1799264078716397843,
1496962609028683169,
1230724666046285435,
1188278582040202248,
1318896420627054735,
1320019024346154139,
1569544673234894998,
1875261461393373495,
1220475929723541082,
1195714571400118687,
1351237152093057628,
1490837716423694930,
1234433913065165209,
1235223363479450759,
1265044412859239523,
1823562177980756565,
1298884457023498434,
1239775226620167287,
1219805961067247821,
1191803585882503711,
1417577401773226041,
1244265636615503511,
1210490911380769990,
1235225486209344623,
1265046491613078627]

def proof_14 : List Nat := [
1388892192568065621,
1273426003431198362,
1381921303716647318,
1239094637944134185,
1153187714808481801,
1732814087205934174,
1600004243316046907,
1730571983291564212,
1541575361955947554,
1568645819349373982,
1235118919456792707,
1290475978792971304,
1534725398009595930,
1297095511230479473,
1201437869668370534,
1589793802244099090,
1728308292831513742,
1539286079948583941,
1562033994483186699,
1389490482996043331,
1253216854088960119,
1766587910581722207,
1895317619558968323,
1244215677451594978,
1875751033188322390,
1174373005601110040,
1559522654293674178,
1724904660423677003,
1564143353734857032,
1165497728301677126,
1557377229679795266,
1553867589570568200,
1502325757360726219,
1501184463058533588,
1566768184312583410,
1428870336130484470,
1764350578237092891,
1217135603736789172,
1730572518007295013,
1287546134683065631,
1588676777886209036,
1692571025468257511,
1422082375383745808,
1726365782408424761,
1297095097916178592,
1424273321798700050,
1429924255403342895,
1720532539201294359,
1775593071799460974,
1152976930095012932,
1153163706457377186,
1153573882351045026,
1153362719170152867,
1153155055303575971,
1152986827013189920,
1153162926072492320,
1152984629224108320,
1153624361100603680,
1153580480454018390,
1153413357028066646,
1153369641659548961,
1153314485759788321,
1153538783966195108,
1153226698781683108,
1153525594245525065,
1153301292490220965,
1602860723965322661,
1153377866357005703,
1195714571876523153,
1351237152093057628,
1327582229931514450,
1192450172122111381,
1193571628558220427,
1247034378032352359,
1287142607993008729]

def proof_15 : List Nat := [
1208793456828515328,
1350571267737594371,
1270713288116750546,
1515691519801304155,
1200283021773918481,
1160287377893138939,
1216076505056020553,
1201637865214355539,
1267075068882757117,
1159112905091818531,
1226810886762881661,
1308554195730718744,
1534913179366250523,
1391049360142315061,
1422549508808722922,
1378409607515611415,
1376986869191175730,
1392077378400944341,
1361231882024584207,
1283553866037001561,
1237408392570587162,
1363552880242910396,
1271279667639338099,
1389553131640282285,
1593794257441877096,
1595595198188368987,
1358997900163628043,
1657430420019934397,
1815324926300665996,
1220475627203043931,
1161182592181379487,
1168825069855741017,
1312846670596313129,
1160062954040762723,
1407491607161323593,
1232960699867671110,
1281727116770192786,
1375078096370217318,
1448290053394644315,
1153052766741996109,
1764350578237504762,
1555334335166977450,
1246433313957153842,
1192347930218460203,
1867871339557682223,
1235119478854951950,
1875751032941306882,
1735094240274905112,
1224084622535032855,
1559522033206150387,
1537035186614615097,
1564143353595462702,
1201438042569923748,
1548236697295490190,
1543825967773207664,
1720598632318148616,
1516709253816324358,
1570900136129058034,
1488810590341540086,
1593587707128623440,
1620236623027372151,
1253134936428397568,
1199098931613133827,
1865618423051580421,
1835243925776500056,
1559522642076134538,
1618001738224725580,
1302671023004597279,
1309460193872336027,
1825192711276301471,
1593157798953837651,
1872646853859737719,
1732814422632070203,
1595469866270770598,
1701572426525455529]

def proof_16 : List Nat := [
1726051925369144417,
1766588213200249863,
1768841574246121685,
1728308071650423813,
1228412374539611229,
1778046722128735274,
1874699890876032006,
1774427738620861506,
1183473076075591704,
1789428226611760182,
1729408150620607563,
1693742113851224264,
1698198422730279220,
1220475627203282229,
1435055457228030367,
1158596099284620927,
1161498797039164029,
1238499328867175513,
1157868231192509853,
1192450172122111109,
1193571628595880075,
1247034377510134887,
1372000395363192409,
1196412713447899743,
1354457716154697345,
1819613679112775107,
1182277408628172183,
1393162618190098546,
1821069687634621568,
1370656790885438855,
1165799088277444027,
1190529338846771279,
1618360612338972855,
1192773543139479951,
1193902743705668747,
1633680891080702055,
1633680974848995447,
1822832073107916919,
1634807080723428469,
1634806887450965107,
1635932982953045107,
1635932985101552003,
1637058689588333955,
1637058691737098447,
1823958323243998415,
1825084225297297797,
1826209880382571911,
1827335782438151377,
1828461569602927827,
1296150032340655319,
1831962940128436828,
1538622036078311855,
1638184411261589073,
1638184417705179726,
1834091426698470990,
1835217062467975211,
1836343229738673201,
1837960500578799037,
1381027389959144891,
1841063035439515648,
1164856790514480323,
1313474699078504448,
1153598888807601152,
1317226312514150]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15 ++ proof_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_137285.Certificate

namespace PEqualNP.Outside.L_meta_137285.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137285.Certificate

def row (j : Fin 6) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[25,26,38,73,96,145] : Array Nat).getD j.val 0).testBit v.val)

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
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact24 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact25 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact26 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact27 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact28 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

set_option maxHeartbeats 3000000 in
theorem fact29 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact30 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (wire C 1 0 false) else (wire C 1 0 true))) else (if n < 52 then (wire C 2 0 false) else (if n < 53 then (wire C 2 1 false) else (wire C 2 0 true)))) else (if n < 57 then (if n < 55 then (wire C 2 1 true) else (if n < 56 then (tap C 0) else (tap C 1))) else (if n < 58 then (tap C 2) else (if n < 59 then (reach C (row 0) 2) else (selected C (row 0) 2 false))))) else (if n < 66 then (if n < 63 then (if n < 61 then (selected C (row 0) 2 true) else (if n < 62 then (reach C (row 0) 1) else ((selected C (row 0) 2 false) && (wire C 2 1 false)))) else (if n < 64 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else (if n < 65 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true)))) else (if n < 69 then (if n < 67 then (reach C (row 0) 0) else (if n < 68 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 70 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 71 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else (selected C (row 0) 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 2)) else ((selected C (row 0) 2 true) && (bare C 2 true 2)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 2)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 2)) else ((selected C (row 0) 0 false) && (bare C 0 false 2)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 2)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 104 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 106 then (selected C (row 1) 2 true) else (if n < 107 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 110 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 112 then (reach C (row 1) 0) else (if n < 113 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 116 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 118 then (selected C (row 1) 0 true) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 2)) else ((selected C (row 1) 2 true) && (bare C 2 true 2))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 2)) else ((selected C (row 1) 0 false) && (bare C 0 false 2)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 149 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 2 true) else (if n < 152 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 154 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 155 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 2) 0) else (if n < 158 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 160 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 161 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 0 true) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 0)) else ((selected C (row 2) 2 true) && (bare C 2 true 0)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 0)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 0)) else ((selected C (row 2) 0 false) && (bare C 0 false 0)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 0)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 194 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 196 then (selected C (row 3) 2 true) else (if n < 197 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 200 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 202 then (reach C (row 3) 0) else (if n < 203 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 206 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 208 then (selected C (row 3) 0 true) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 1)) else ((selected C (row 3) 2 true) && (bare C 2 true 1))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 1)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 1)) else ((selected C (row 3) 0 false) && (bare C 0 false 1)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 1)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 239 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 2 true) else (if n < 242 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 244 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 245 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 249 then (if n < 247 then (reach C (row 4) 0) else (if n < 248 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 250 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 251 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 0 true) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 0)) else ((selected C (row 4) 2 true) && (bare C 2 true 0)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 0)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 0)) else ((selected C (row 4) 0 false) && (bare C 0 false 0))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 0)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else (if n < 266 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 268 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2))))) else (if n < 273 then (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 275 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 278 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else ((selected C (row 4) 2 true) && (bare C 2 true 4)))) else (if n < 280 then ((selected C (row 4) 1 false) && (bare C 1 false 4)) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))))) else (if n < 285 then (if n < 283 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 284 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 286 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 287 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7)))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 290 then (reach C (row 5) 2) else (selected C (row 5) 2 false))) else (if n < 292 then (selected C (row 5) 2 true) else (if n < 293 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false))))) else (if n < 297 then (if n < 295 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 296 then (selected C (row 5) 1 false) else (selected C (row 5) 1 true))) else (if n < 298 then (reach C (row 5) 0) else (if n < 299 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else ((selected C (row 5) 1 true) && (wire C 1 0 true)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else (if n < 302 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (selected C (row 5) 0 false))) else (if n < 304 then (selected C (row 5) 0 true) else (if n < 305 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else ((selected C (row 5) 2 true) && (bare C 2 true 1))))) else (if n < 309 then (if n < 307 then ((selected C (row 5) 1 false) && (bare C 1 false 1)) else (if n < 308 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else ((selected C (row 5) 0 false) && (bare C 0 false 1)))) else (if n < 310 then ((selected C (row 5) 0 true) && (bare C 0 true 1)) else (if n < 311 then ((selected C (row 5) 2 false) && (bare C 2 false 2)) else ((selected C (row 5) 2 true) && (bare C 2 true 2)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 323 then (if n < 317 then (if n < 314 then (if n < 313 then ((selected C (row 5) 1 false) && (bare C 1 false 2)) else ((selected C (row 5) 1 true) && (bare C 1 true 2))) else (if n < 315 then ((selected C (row 5) 0 false) && (bare C 0 false 2)) else (if n < 316 then ((selected C (row 5) 0 true) && (bare C 0 true 2)) else ((selected C (row 5) 2 false) && (bare C 2 false 3))))) else (if n < 320 then (if n < 318 then ((selected C (row 5) 2 true) && (bare C 2 true 3)) else (if n < 319 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else ((selected C (row 5) 1 true) && (bare C 1 true 3)))) else (if n < 321 then ((selected C (row 5) 0 false) && (bare C 0 false 3)) else (if n < 322 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else ((selected C (row 5) 2 false) && (bare C 2 false 5)))))) else (if n < 328 then (if n < 325 then (if n < 324 then ((selected C (row 5) 2 true) && (bare C 2 true 5)) else ((selected C (row 5) 1 false) && (bare C 1 false 5))) else (if n < 326 then ((selected C (row 5) 1 true) && (bare C 1 true 5)) else (if n < 327 then ((selected C (row 5) 0 false) && (bare C 0 false 5)) else ((selected C (row 5) 0 true) && (bare C 0 true 5))))) else (if n < 331 then (if n < 329 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else (if n < 330 then ((selected C (row 5) 2 true) && (bare C 2 true 6)) else ((selected C (row 5) 1 false) && (bare C 1 false 6)))) else (if n < 332 then ((selected C (row 5) 1 true) && (bare C 1 true 6)) else (if n < 333 then ((selected C (row 5) 0 false) && (bare C 0 false 6)) else ((selected C (row 5) 0 true) && (bare C 0 true 6)))))))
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
  exact ⟨toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 0) 2 h.1 (h.2 0).1 ((h.2 0).2 2 (by decide))),
    toClause (fact13 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact13 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 6))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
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
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact12 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 0))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andIntro (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andIntro (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact13 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact13 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (fact1 C (row 2))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 2)),
    toClause (fact18 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2)),
    toClause (fact5 C (row 2)),
    toClause (fact29 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (fact9 C (row 2)),
    toClause (fact12 C (row 2))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 2)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 ((h.2 2).2 0 (by decide))),
    toClause (fact13 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 1 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 2 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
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
    toClause (fact16 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 4))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 2) 4 h.1 (h.2 2).1 ((h.2 2).2 4 (by decide))),
    toClause (fact14 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 6))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 2) 6 h.1 (h.2 2).1 ((h.2 2).2 6 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3)),
    toClause (fact5 C (row 3)),
    toClause (fact6 C (row 3)),
    toClause (fact29 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 0 false))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 3)),
    toClause (fact9 C (row 3)),
    toClause (fact10 C (row 3)),
    toClause (fact30 C (row 3)),
    toClause (fact11 C (row 3)),
    toClause (fact22 C (row 3)),
    toClause (fact12 C (row 3)),
    toClause (fact23 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (fact25 C (row 3)),
    toClause (fact13 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 0 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 3) 1 h.1 (h.2 3).1 ((h.2 3).2 1 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 2))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (fact13 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 5))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 3) 5 h.1 (h.2 3).1 ((h.2 3).2 5 (by decide))),
    toClause (fact13 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 7))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 3) 7 h.1 (h.2 3).1 ((h.2 3).2 7 (by decide))),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact25 C (row 4))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 0)),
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
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 3))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (fact26 C (row 4) 5 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 5 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 5 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact13 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact18 C (row 5)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 5))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 5)),
    toClause (fact6 C (row 5)),
    toClause (fact29 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (andLeft (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 5))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact10 C (row 5)),
    toClause (fact22 C (row 5)),
    toClause (fact12 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (fact24 C (row 5)),
    toClause (fact25 C (row 5)),
    toClause (fact26 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact14 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 1))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 5) 1 h.1 (h.2 5).1 ((h.2 5).2 1 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andIntro (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 3))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 5) 3 h.1 (h.2 5).1 ((h.2 5).2 3 (by decide))),
    toClause (fact13 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact26 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact14 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 4 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 6))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 5) 6 h.1 (h.2 5).1 ((h.2 5).2 6 (by decide))),
    toClause (fact13 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact26 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact14 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc, satBlock26 C h hc, satBlock27 C h hc, satBlock28 C h hc, satBlock29 C h hc⟩
end PEqualNP.Outside.L_meta_137285.Graph

namespace PEqualNP.Outside.L_meta_137285.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_137285.Graph

theorem PEqualNP.Outside.L_meta_137285 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137285.Graph.ruleOut C small sep
