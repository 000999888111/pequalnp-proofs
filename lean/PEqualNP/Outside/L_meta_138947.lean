import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_138947.Graph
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

end PEqualNP.Outside.L_meta_138947.Graph

namespace PEqualNP.Outside.L_meta_138947.Graph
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
end PEqualNP.Outside.L_meta_138947.Graph

namespace PEqualNP.Outside.L_meta_138947.Certificate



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

end PEqualNP.Outside.L_meta_138947.Certificate

namespace PEqualNP.Outside.L_meta_138947.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [135,98]]
def block1 : List (List Nat) := [[134,129,99], [137,130], [139,102], [138,119,103], [141,120], [133,110,134,136,138,140], [132,111], [132,135], [132,139], [133,142,144], [132,143], [145], [119,67], [129,35], [143,3], [147,118]]
def block2 : List (List Nat) := [[147,68], [149,120], [151,128], [151,36], [153,130], [155,142], [155,4], [157,144], [146,148,150,152,154,156], [159,118], [159,70], [161,120], [163,128], [163,38], [165,130], [167,142]]
def block3 : List (List Nat) := [[167,6], [169,144], [158,160,162,164,166,168], [119,73], [129,41], [143,9], [171,118], [171,74], [173,120], [175,128], [175,42], [177,130], [179,142], [179,10], [181,144], [170,172,174,176,178,180]]
def block4 : List (List Nat) := [[183,118], [183,76], [185,120], [187,128], [187,44], [189,130], [191,142], [191,12], [193,144], [182,184,186,188,190,192], [195,78], [197,120], [199,128], [199,46], [201,130], [203,142]]
def block5 : List (List Nat) := [[203,14], [205,144], [194,196,198,200,202,204], [207,118], [207,80], [209,120], [211,128], [211,48], [213,130], [215,142], [217,144], [206,208,210,212,214,216], [219,114], [218,115], [219,220,222], [218,221]]
def block6 : List (List Nat) := [[218,223], [221,223], [227,220], [227,104], [226,221,105], [229,222], [229,108], [228,223,109], [225,112,226,228], [224,113], [224,227], [224,229], [225,230,232], [224,231], [224,233], [231,233]]
def block7 : List (List Nat) := [[237,230], [237,98], [239,232], [239,100], [238,233,101], [241,220], [241,102], [243,222], [243,106], [242,223,107], [235,110,236,238,240,242], [234,239], [234,243], [235,244,246], [234,245], [234,247]]
def block8 : List (List Nat) := [[245,247], [249,220], [249,66], [251,222], [251,82], [253,230], [253,34], [255,232], [255,50], [257,244], [257,2], [259,246], [259,18], [248,250,252,254,256,258], [221,69], [223,85]]
def block9 : List (List Nat) := [[231,37], [233,53], [245,5], [247,21], [261,220], [261,70], [263,222], [263,86], [265,230], [265,38], [267,232], [267,54], [269,244], [269,6], [271,246], [271,22]]
def block10 : List (List Nat) := [[260,262,264,266,268,270], [273,72], [275,222], [275,88], [277,230], [277,40], [279,232], [279,56], [281,244], [281,8], [283,246], [283,24], [272,274,276,278,280,282], [221,75], [223,91], [231,43]]
def block11 : List (List Nat) := [[233,59], [245,11], [247,27], [285,220], [285,76], [287,222], [287,92], [289,230], [289,44], [291,232], [291,60], [293,244], [293,12], [295,246], [295,28], [284,286,288,290,292,294]]
def block12 : List (List Nat) := [[297,220], [297,78], [299,222], [301,230], [303,62], [305,244], [307,246], [307,30], [296,298,300,302,304,306], [309,220], [311,96], [313,230], [313,48], [315,232], [315,64], [317,244]]
def block13 : List (List Nat) := [[319,246], [319,32], [308,310,312,314,316,318], [321,114], [320,115], [321,322,324], [320,323], [320,325], [323,325], [329,322], [329,104], [328,323,105], [331,324], [331,108], [330,325,109], [327,112,328,330]]
def block14 : List (List Nat) := [[326,113], [326,329], [326,331], [327,332,334], [326,333], [326,335], [333,335], [339,332], [339,98], [338,333,99], [341,334], [341,100], [340,335,101], [343,322], [343,102], [342,323,103]]
def block15 : List (List Nat) := [[345,324], [345,106], [344,325,107], [337,110,338,340,342,344], [336,111], [336,339], [336,341], [336,343], [336,345], [337,346,348], [336,347], [336,349], [347,349], [351,322], [351,66], [353,324]]
def block16 : List (List Nat) := [[353,82], [355,332], [355,34], [354,333,35], [357,334], [357,50], [359,346], [359,2], [361,348], [361,18], [350,352,354,356,358,360], [363,322], [363,68], [365,324], [365,84], [367,332]]
def block17 : List (List Nat) := [[367,36], [369,334], [369,52], [371,346], [371,4], [373,348], [373,20], [362,364,366,368,370,372], [323,71], [325,87], [333,39], [335,55], [347,7], [349,23], [375,72], [377,324]]
def block18 : List (List Nat) := [[377,88], [379,332], [379,40], [381,334], [381,56], [383,346], [383,8], [385,348], [385,24], [374,376,378,380,382,384], [387,322], [387,74], [389,324], [389,90], [391,332], [391,42]]
def block19 : List (List Nat) := [[393,334], [393,58], [395,346], [395,10], [397,348], [397,26], [386,388,390,392,394,396], [323,77], [325,93], [333,45], [335,61], [347,13], [349,29], [399,322], [401,94], [403,332]]
def block20 : List (List Nat) := [[405,62], [407,346], [409,348], [398,400,402,404,406,408], [411,322], [413,96], [415,332], [415,48], [417,334], [419,346], [419,16], [421,348], [421,32], [410,412,414,416,418,420], [423,114], [422,115]]
def block21 : List (List Nat) := [[423,424,426], [422,425], [422,427], [425,427], [431,424], [431,104], [430,425,105], [433,426], [433,108], [432,427,109], [429,112,430,432], [428,113], [428,431], [428,433], [429,434,436], [428,435]]
def block22 : List (List Nat) := [[428,437], [435,437], [441,434], [441,98], [440,435,99], [443,436], [443,100], [442,437,101], [445,424], [445,102], [444,425,103], [447,426], [447,106], [446,427,107], [439,110,440,442,444,446], [438,111]]
def block23 : List (List Nat) := [[438,441], [438,443], [438,445], [438,447], [439,448,450], [438,449], [449,451], [453,424], [453,66], [455,426], [455,82], [457,434], [457,34], [459,436], [459,50], [461,448]]
def block24 : List (List Nat) := [[461,2], [463,450], [463,18], [452,454,456,458,460,462], [465,424], [465,68], [467,426], [467,84], [469,434], [469,36], [471,436], [471,52], [473,448], [473,4], [475,450], [475,20]]
def block25 : List (List Nat) := [[464,466,468,470,472,474], [477,424], [477,70], [479,426], [479,86], [481,434], [481,38], [483,436], [483,54], [485,448], [485,6], [487,450], [487,22], [476,478,480,482,484,486], [427,89], [435,41]]
def block26 : List (List Nat) := [[437,57], [449,9], [451,25], [425,75], [427,91], [435,43], [437,59], [449,11], [451,27], [425,77], [427,93], [435,45], [437,61], [449,13], [451,29], [513,114]]
def block27 : List (List Nat) := [[512,115], [513,514,516], [512,515], [512,517], [515,517], [521,514], [521,104], [520,515,105], [523,516], [523,108], [522,517,109], [519,112,520,522], [518,113], [518,521], [518,523], [519,524,526]]
def block28 : List (List Nat) := [[518,525], [518,527], [525,527], [531,524], [531,98], [530,525,99], [533,526], [532,527,101], [535,102], [534,515,103], [537,516], [537,106], [536,517,107], [529,110,530,532,534,536], [528,111], [528,531]]
def block29 : List (List Nat) := [[528,533], [528,535], [528,537], [529,538,540], [528,539], [528,541], [517,83], [525,35], [527,51], [539,3], [541,19], [515,69], [517,85], [525,37], [527,53], [539,5]]
def block30 : List (List Nat) := [[541,21], [515,71], [517,87], [525,39], [527,55], [539,7], [541,23], [543,514], [543,72], [545,516], [545,88], [547,524], [547,40], [549,526], [549,56], [551,538]]
def block31 : List (List Nat) := [[551,8], [553,540], [553,24], [542,544,546,548,550,552], [555,514], [555,74], [557,516], [557,90], [559,524], [559,42], [561,526], [561,58], [563,538], [563,10], [565,540], [565,26]]
def block32 : List (List Nat) := [[554,556,558,560,562,564], [567,514], [567,76], [569,516], [569,92], [571,524], [571,44], [573,526], [573,60], [575,538], [575,12], [577,540], [577,28], [566,568,570,572,574,576], [515,79], [517,95]]
def block33 : List (List Nat) := [[525,47], [527,63], [539,15], [541,31], [579,514], [581,516], [581,96], [583,524], [583,48], [585,526], [585,64], [587,538], [589,540], [578,580,582,584,586,588], [591,114], [590,115]]
def block34 : List (List Nat) := [[591,592,594], [590,593], [590,595], [593,595], [599,592], [599,104], [601,594], [601,108], [597,112,598,600], [596,603], [596,605], [603,605], [609,602], [609,98], [611,100], [613,592]]
def block35 : List (List Nat) := [[613,102], [615,594], [615,106], [607,110,608,610,612,614], [606,617], [606,619], [617,619], [621,592], [621,66], [623,594], [623,82], [625,602], [625,34], [624,603,35], [627,604], [627,50]]
def block36 : List (List Nat) := [[629,616], [629,2], [631,618], [631,18], [630,619,19], [620,622,624,626,628,630], [633,592], [633,68], [635,594], [635,84], [637,602], [637,36], [639,604], [639,52], [641,616], [641,4]]
def block37 : List (List Nat) := [[643,618], [643,20], [632,634,636,638,640,642], [645,592], [645,70], [647,594], [647,86], [649,602], [649,38], [651,604], [651,54], [650,605,55], [653,616], [653,6], [655,618], [655,22]]
def block38 : List (List Nat) := [[644,646,648,650,652,654], [657,72], [659,594], [659,88], [661,602], [661,40], [660,603,41], [663,604], [663,56], [665,616], [665,8], [667,618], [667,24], [656,658,660,662,664,666], [669,592], [669,74]]
def block39 : List (List Nat) := [[671,594], [671,90], [673,602], [673,42], [675,604], [675,58], [677,616], [677,10], [679,618], [679,26], [668,670,672,674,676,678], [681,592], [681,76], [683,594], [683,92], [685,602]]
def block40 : List (List Nat) := [[685,44], [687,604], [687,60], [689,616], [689,12], [691,618], [691,28], [680,682,684,686,688,690], [593,81], [595,97], [603,49], [605,65], [617,17], [619,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40
def keys_0 : List Nat := [
1745146308380855626,
1264470543122403689,
2007696913375389434,
1373630547164709584,
1161933114473203759,
1234347762379179018,
1664108378194067209,
1250595562950755349,
1182208101711617320,
2006647399821405793,
1294325337546946672,
1582055106669937406,
1431360453870695173,
1668295326690316021,
1394695920252874061,
1842101015558709000,
1505158058572051981,
1621124763156382049,
1490145120527695037,
1588937924398103961,
1666904266607434042,
1503152887432579486,
1585579552468862146,
1212805367435769671,
1533745304753504367,
1253686622664365545,
1462610065025908777,
1647514047777992088,
1333369297830342039,
1318621444952995853,
1596972583582468452,
1226254900787317875,
1604872918529414970,
1759130006153909763,
1860569822891842156,
1698479428225961393,
1445926709927119001,
1351617200950163943,
1915579431613796683,
2190165073030658452,
1913915743316294069,
1607033562220879456,
1562881372922160305,
2101315400803971170,
1751027479072768133,
1292640127341894688,
1315210569890407746,
1614682477502228571,
1622932198219311425,
1570797655067757821,
1340153305766103572,
1334251949209770149,
2046055069403694130,
2050006192072975131,
1712973909323073974,
1216657362938997422,
1625372071792591934,
1575513726914070080,
1626294784996290113,
1709745713272387242,
1770599284906453810,
1771750268485494294,
1497552334170379569,
1859217243660379373,
1510111140814867273,
1296425750997658067,
1346665659604701458,
1762383182614302009,
1214035876595836009,
1248697136627304499,
1347874010121350394,
1731877310176582957,
1849984940240804870,
1532551479254541710,
1699505260928133338]

def keys_1 : List Nat := [
1387515963749451110,
1669959892423343473,
1198157266459930183,
1203629059965589367,
1485158916758220926,
1468285770525626514,
1564273175400437946,
1256731147326568590,
1428419065006871117,
1772417636266215705,
1836860899578206417,
1413479676528350493,
2046981937831306075,
1903386076090091768,
1780930211535744669,
1730054713970836012,
1681460524173425116,
1735759575141275971,
1691764215200245215,
1544467229963999800,
1487811517586545419,
1371149734884745693,
1616087649670703454,
1457532811228679749,
1593332595753883874,
1555198615024595320,
1423590554251574847,
1720860344831836886,
1442682658035702939,
1354987919101810278,
1595598369470182656,
1755688569995387159,
1459547326950797516,
1760535380618372428]

def keys : List Nat := keys_0 ++ keys_1

def boundaryWords1_0 : List Nat := [
1285906338622333953,
1153048073001238648,
1286909091149634564,
1153048498206146633,
1161929258451862535,
1246939654050057345,
1298175786881133568,
1153021799623032873,
1153102940131730446,
1333239230792631312,
1173187883492872354,
1847622638000814213,
1152998641167762027,
1153089754582119446,
1319715246360908824,
1182195069850116246,
1282751866605675663,
1185572607530921984,
1229644358693796996,
1153500410908015616,
1547022755973936160,
1153317713566075232,
1153116155746112546,
1346763245289124900,
1195705894527221934,
1195884963338178063,
1153515819113684992,
1514381554447823913,
1221969781490782530,
1204712974949855232,
1572163484775723370,
1206964849523866624,
1548166248086494346,
1153024108206751810,
1732817131329203251,
1153015202595209287,
1698387540021047350,
1592449493309063654,
1628112838361229704,
1436923425385873523,
1415319954846384382,
1153003052139020347,
1454955433476493372,
1153166933060747534,
1223853656596978750,
1191480346600931451,
1479749444328031232,
1254680277113149732,
1229482725588667392,
1227504750942036625,
1232860489802913792,
1193620004818727279,
1365797951063008256,
1357918850729978880,
1153132815047649464,
1521176536169965645,
1735098618209443952,
1152950518268559447,
1684863534101905489,
1153416782067794394,
1671339528182763603,
1768261570124579278,
1631522424082700836,
1153077814663053387,
1746367512619519063,
1152981165017137205,
1527946229201583194,
1153515834761543719,
1413107737271172189,
1152994558878941417,
1568485222915482720,
1152959269283299380,
1292643044349306979,
1250038176601449591,
1268889254620141568]

def boundaryWords1_1 : List Nat := [
1240956213777173105,
1272266953220793344,
1177989385099122977,
1275644951345082368,
1153500437322662349,
1354580733273021551,
1152971340304613518,
1480684821356598386,
1153048182641393724,
1285777932215872629,
1735578132708139551,
1289155481751904256,
1291407404803555533,
1153146022082580674,
1359098626875706492,
1152942976354222156,
1897282080573185151,
1153001072232497192,
1381623221765467266,
1152964949413200014,
1527993508508836997,
1153022967982063951,
1543759405403905160,
1152959378846908423,
1834754104082406539,
1312799555790713856,
1312969869225927203,
1316177084855500800,
1177160395207548227,
1319554927341751296,
1585687490694865270,
1321806587973751808,
1204065450108008639,
1325184536504590336,
1248010734068372803,
1328561899361692672,
1153204247672679875,
1555042593787210910,
1153004205443645774,
1546038693059693729,
1153190100221296663,
1597833387579873444,
1152985698435858778,
1428951699827596455,
1153489437973283063,
1694667376325833898,
1153388209892229554,
1413195698191901869,
1152951456818528299,
1352206147096222896,
1732319243594462555,
1355583550823517184,
1917025635713841820,
1357835864805397504,
1735585898009067695,
1153497105579376749,
1762237863612916921,
1152981577436758039,
1887723622889033916,
1414383412458816142,
1367969026312173568,
1152997608407433837,
1860675611050750145,
1153011934272946806,
1301755796644297923,
1264527576472223879,
1376976158926772224,
1279269899037942089,
1657858141834154210,
1381479669390583808,
1221231082549077429,
1384857135833363456,
1414410880723984935,
1153033121701249024,
1776900951006303441]

def boundaryWords1_2 : List Nat := [
1153542233195592236,
1153155928217052371,
1313035916159435989,
1391843405853842432,
1761542104439546070,
1398367822939382784,
1277029114741638662,
1400619744209647852,
1186068718946683243,
1403997650328713216,
1157595769054702837,
1871945615982954496,
1735601338417023616,
1153513646618312811,
1561876058517902565,
1153513659506360388,
1799817584414611688,
1533596981494022720,
1431276067678935380,
1152969250930950165,
1665466546573192428,
1153401384773615698,
1901247628808175855,
1153018969477612186,
1658717744455349489,
1153021058983395341,
1525864853863142645,
1152972296075346244,
1823105727623345400,
1153022018914877537,
1636209641586519291,
1162350088472154546,
1440026436606097408,
1847220491472275931,
1443403760730899456,
1192905523050580523,
1446781496604233728,
1732257761137393875,
1450159189894896640,
1292656370705760383,
1153033913843581054,
1546155241255386379,
1152950821261934621,
1890683911261523214,
1923787638246998038,
1699283126824125102,
1153414593983283206,
1459469744553084179,
1153231867825377554,
1579943233544717589,
1153005799001292840,
1782608515307171096,
1153601680619602444,
1440338242706142491,
1153023270934544434,
1701550319185661214,
1152941683738935318,
1523661432351583521,
1153304548349051202,
1467369735527556388,
1153391452720464104,
1341272244497181991,
1152977153735786502,
1420088536577205546,
1153599505237540962,
1595732220605541677,
1152999163301986638,
1647526914799457584,
1633055471277902272,
1784890002586782720,
1153498262130393614,
1435864329475005750,
1153165842402246878,
1426860428694615353,
1152941574245580906]

def boundaryWords1_3 : List Nat := [
1676813506487960892,
1152963802851967044,
1408852627206466879,
1153018666767352028,
1825438891252239682,
1670065804244768880,
1152948306617303090,
1323293030918692167,
1153052471389585536,
1520328812705994058,
1153011202125726029,
1541724209435327821,
1153031712745193578,
1737634092016829776,
1447153015770849392,
1152968104283734086,
1911027075741204820,
1152932924209758250,
1483188409569942871,
1637182070848487436,
1152953033250832816,
1875005975562927451,
1152963570956239464,
1534988601740879198,
1153040498119672140,
1568768897118873954,
1153005373880271182,
1744412580868928869,
1153601719355048463,
1294055916698031464,
1153018847198969960,
1553016194325823851,
1153498236419309900,
1405526604612195694,
1153573134209646823,
1753432974363745649,
1153003284394410510,
1924573058693518708,
1153586321913020460,
1884043960638681463,
1153192288731529254,
1462960693900346746,
1153599543976132696,
1354877601386265981,
1153584094981914634,
1426940693072661889,
1152976028549775582,
1884060453815588230,
1153045990349996634,
1480991585700849033,
1153398053117362408,
1599903885109412236,
1601029909463140678,
1734461329542062601,
1606659814163103744,
1529347440749409616,
1610037129110770688,
1427950481656820001,
1613414805164941312,
1518128030541914351,
1616792305549077504,
1164925316503259795,
1620170229259073536,
1404248319160718560,
1153302347310432365,
1643149759076548003,
1264963408519758261,
1635932829067423744,
1400959694914210423,
1639310367768624128,
1502289590239687229,
1641562405958117688,
1617243533071188381,
1643814315400528286,
1518092875160959393]

def boundaryWords1_4 : List Nat := [
1647191909887039488,
1163548756935762199,
1650569324256486400,
1162238142296683957,
1653947613391024128,
1298757907269051035,
1822367335722372623,
1658450675076890624,
1645410838058019249,
1668584311138750464,
1277352628858163567,
1670836037840556562,
1275094234122218033,
1675339708493151232,
1894443640785265021,
1892238252034384554,
1153390398487397040,
1830103020030352852,
1153585150561353836,
1738909525245222359,
1740085412048774659,
1693354024149412864,
1412157176092426427,
1696731808860178432,
1519191337742747969,
1700109425737962496,
1519202336080372027,
1153285793507180653,
1627464126318255593,
1153286988584976732,
1646607723509777900,
1267118356891173307,
1711367980075957248,
1542944101396125965,
1714745602601371648,
1297216451023290967,
1719249625275684864,
1847207563620364721,
1722626977114350592,
1414424399133880699,
1731634612385874944,
1849474772702972417,
1740641630032503808,
1796385396360571217,
1153047084631326764,
1420339225390443021,
1153489429759787238,
1564458811537030674,
1153278164617658692,
1600493106489900567,
1153399183916400988,
1850446183951296026,
1153586309202182177,
1539701108413795869,
1908005182054072642,
1914751830631025298,
1767662884413277184,
1634171735425382687,
1153413457179050091,
1729995784409632294,
1153601693798105603,
1882002167765991990,
1452813551861236306,
1153216571575114092,
1637691783895465535,
1638655574981846441,
1804817596352628736,
1849381379713182175,
1892266817838826152,
1809321799506793472,
1236848954805698064,
1829587374969533440,
1285979554929930489,
1841972374475998208,
1822444480851309786]

def boundaryWords1_5 : List Nat := [
1847601817556982784,
1732207566928546143,
1852105398624563200,
1797552397003141644,
1153513465360970242,
1628737360670137967,
1153389250823061931,
1789747644332310132,
1153575348542111770,
1880968197676049017,
1674910252508265070,
1153388160985595922,
1649017852987366012,
1400885151461903795,
1880253322702230528,
1765013030828418492,
1152957141750907394,
1517352434713251511,
1153130934156364260,
1939925652571759290,
1755859250674214214,
1153035307842206720,
1465574233576355523,
1192991677616226534,
1953436985420617728,
1822405003659231647,
1307959241341613056,
1963569591217765376,
1276917503573989515,
1965821387815919750,
1225326222196705415,
1991717582291032064,
1530344078246470181,
2120069648617702723,
1408748006072660543,
1153037190862574592,
1760762319332721527,
1152937116675604495,
1532235424363529111,
1269244705452851311,
1152982628042696704,
2205637962161083292,
1074176453]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3 ++ boundaryWords1_4 ++ boundaryWords1_5

noncomputable def boundary1 := decodeF (unpack 10 boundaryWords1)
def boundaryWords2_0 : List Nat := [
1285906338622333953,
1153048073001238648,
1286909091149634564,
1153048498206146633,
1161929258451862535,
1246939654050057345,
1167558247554494464,
1153107337104420063,
1153098543158957071,
1340001383163787281,
1153602764823068840,
1331962679660133396,
1178817371064762438,
1181069162290610329,
1328731378231169170,
1183320811905247232,
1158820414554754368,
1187824474887583744,
1563910155528581639,
1551877475566354516,
1356746771518560612,
1347741771094854656,
1351271388096271360,
1427936894527918258,
1153278092455749632,
1732808335206726699,
1565401481486532677,
1548166248368818544,
1153024108206751810,
1732817131329203251,
1153015202595209287,
1698387540021047350,
1592449493309063654,
1628112838361229704,
1436923425385873523,
1415319954846384382,
1153003052139020347,
1454955433476493372,
1153166933060747534,
1223853656596978750,
1191480346600931451,
1479749444328031232,
1254680277113149732,
1229482725588667392,
1227504750942036625,
1232860489802913792,
1153133788734501231,
1153124994788815946,
1367049395002071116,
1153045880498028736,
1153284695749106766,
1599991728645346383,
1680355531728879642,
1674303321925968342,
1666831525824430530,
1763251613577195978,
1153529026158561824,
1341041347128632405,
1153008919093706894,
1530196929502522457,
1152964743211778103,
1692329815132644444,
1153177938949046358,
1415361736087114847,
1152979075523936309,
1290390144928812130,
1271271969957871741,
1268889287629313024,
1240956213777173105,
1272266953220793344,
1177989385099122977,
1275644951345082368,
1153500437322662349,
1354580733273021551,
1152971340304613518]

def boundaryWords2_1 : List Nat := [
1480684821356598386,
1153001252609589308,
1550496113660267639,
1290281513485598802,
1376065398875619525,
1542890924332495050,
1295910813744363520,
1198684415505519063,
1299288570199147520,
1313022632899162299,
1302666234643484672,
1530464254652936553,
1306043991022771200,
1161184481592242471,
1309421628644534272,
1153587356754772327,
1768944884559121549,
1153017511235551272,
1762193882981141649,
1153163703335518229,
1583433489708341396,
1153021181290348928,
1642853990488276118,
1153275963048460333,
1678886086234147993,
1152931014900711508,
1442450404019735708,
1331939680655144960,
1179201105968839013,
1337569351629442048,
1542917356635110726,
1340946851738851328,
1431288342334495367,
1344325043392521216,
1642091112879396365,
1347702644257501184,
1201589374618252713,
1351079917461355520,
1543803386189918535,
1153487322711327069,
1905220554532228275,
1153667700047381150,
1740842466740976822,
1742336900477335045,
1362339134518256640,
1214436082435776029,
1885469621902045184,
1412126076234775180,
1153576350953505000,
1853913151104988351,
1371346763650812528,
1212171097072552187,
1378101597989706752,
1379227630932443361,
1660112141745062373,
1382605147264461824,
1415502693622936239,
1385982794491181056,
1761528902783836415,
1784039577508595712,
1153160325190177330,
1153151531244278996,
1385093280565517526,
1153159229121710288,
1660945355000622300,
1153399196471001117,
1327682280783860959,
1153048087192666116,
1874199616969892066,
1153513646618313346,
1642946349338189034,
1153023393289732139,
1669971245701471469,
1896739626399302068,
1895153426705834646]

def boundaryWords2_2 : List Nat := [
1153289150838866008,
1780316033569457395,
1153163677668474970,
1633955643075669238,
1152936171109613659,
1437774649644987644,
1630814610745467263,
1441152364440714240,
1236973946944463525,
1444530132964608000,
1274882912067554829,
1453536917394297856,
1185956619226228911,
1456914508083901440,
1178411773657633411,
1926041639659520000,
1160210460319599280,
1462544460521162752,
1461717442597298449,
1464796081891334420,
1239238964519382465,
1470425286418128896,
1270264991148780151,
1477180701910793216,
1175962081078298985,
1480558723588196352,
1157945486767124865,
1483936326619534336,
1159860840317758889,
1490691550338131968,
1258100010605191821,
1494069535422330880,
1633055471277513349,
1784890002586782720,
1153062456094884366,
1411095631134715191,
1152941574245581022,
1676813506487960892,
1152963802851967044,
1408852627206466879,
1153018666767352028,
1153581853799175491,
1773651893604975941,
1153062404574151194,
1285014632669499721,
1153287992365809778,
1386348922780861772,
1153278125757431888,
1153496008140266833,
1593521102697796946,
1152968407081025578,
1636311896166798680,
1931298771711735920,
1153599492402970652,
1866000974748067165,
1153040498119672400,
1888526669776799075,
1153601719355047942,
1766934977083561320,
1153286924027297880,
1405526605057002861,
1153573134209646823,
1924573058693518708,
1153586321913020460,
1471965694245908855,
1152926591318229238,
1929084354932526459,
1152932692323467880,
1884060453815588230,
1153045990349996634,
1480991585700849033,
1153398053117362408,
1599903885109412236,
1601029909463140678,
1734461329542062601]

def boundaryWords2_3 : List Nat := [
1614540513960417280,
1194154731468296569,
1622421777207948288,
1270489434328230271,
1647192033392496640,
1222082360099528983,
1652821072130010112,
1822367335722874452,
1658450675076890624,
1645410838058019249,
1668584311138750464,
1831466911133634927,
1676465021818191872,
1919288419916860010,
1679230233754616468,
1153401397899690410,
1405642053860807126,
1736659924718681415,
1153586334911169037,
1513741638544197091,
1153165879095066949,
1520509132966659564,
1152967052183470193,
1635358619707018741,
1153040717320290739,
1403428736669707770,
1726004680804559126,
1735575257227698443,
1737263679203182592,
1545145349445364391,
1744019078335967232,
1518114966325132506,
1757530102882127872,
1403187430026561993,
1853929024878321664,
1729995785053534840,
1153276991053496835,
1448307788431468089,
1782935070534126109,
1153390411489738794,
1412522797628522053,
1475174490379163880,
1887688378783500616,
1153608298447641220,
1359627491836421721,
1153051431227359350,
1548790770814904932,
1153047303778468162,
1628738460509969008,
1152941793623409065,
1765013031165017723,
1153174690450113026,
1344796695156150985,
1734366022070661606,
1831440805248748777,
1282656539274599424,
2196630778955932672,
2205638041229670836,
1074176453]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1 ++ boundaryWords2_2 ++ boundaryWords2_3

noncomputable def boundary2 := decodeF (unpack 10 boundaryWords2)
def segment0_0 : List Nat := [
2001994522434925641,
2003120422341792979,
2004246322248623863,
2005372222155441186,
2006498122062243533,
1382827399758153850,
1291476179124739072,
1392449154307850368,
1449871137889583313,
1193167058641092735,
1237078254519582893,
1289996649652814009,
1179659558293864645,
1170653458550751381,
1169528658155536545,
1177411068193931429,
1190922981189091485,
1234834177067581621,
1959914816585859265,
1168408255806832781,
1390211662746747049,
1178543579771961561,
1288882855552745625,
1353060264355823821,
1542573867699538543,
1160326126477779538,
1852314259454102017,
2031196836283285504,
1154696665180933712,
1231469518051018869,
1444149826178105890,
1366843077734015528,
1368660491438915181,
1897415766210292957,
1486876378123126303,
1310001074648058930,
1247111597199046235,
1729479402095551008,
1730977702056305152,
1282864047119860850,
1283992152495415514,
1166514857298835678,
1320290539038368859,
1732200498120018591,
1876442208363208819,
1289155393603870978,
1285778917682689214,
1729388021901495299,
1854552436011304283,
1248699535355023366,
1868041217790528520,
1438962301208358081,
1871493284613453182,
1490818762513896543,
1862516193435691640,
1570182362265145986,
1167691244302765300,
1310724529216043177,
1603564453397793027,
1163660785280397617,
1154174950185194639,
1733357117149024374,
1210910974151842306,
1176038917281353799,
1275822733090966687,
1250944496345061902,
1261341501155272757,
1203915109457533297,
1211560692258611564,
1552158951150720663,
1277164695425733215,
1287021484017983488,
1690367221315495265,
1898377707698420322,
1536395256754458381]

def segment0_1 : List Nat := [
1495589281591445864,
1289155549037854723,
1492284917158023239,
1305132539623652361,
1839162002380030279,
1759830520391312395,
1757728239185839143,
1277927329890870363,
1283528642585468230,
1235116667796838401,
1764414173816658991,
1766722227609900586,
1241962743745480710,
1224294422276487277,
1841372240032142543,
1403338136634042791,
1551656938093259353,
1761244165083320927,
1316187986218762598,
1753243326795508780,
1302685037469709867,
1814436197603351747,
1264601138392596807,
1809983710746391721,
1731072841335557901,
1733373023982536191,
1846013611727132160,
1840245539369193006,
1745809068505244207,
1558619957156800719,
1156633840828336370,
1177863948583577600,
1197424285141982361,
1387692915162272273,
1204859153771669045,
1313418560280752267,
1783586007065311387,
1522290344622847094,
1201578397863558260,
1776795750952387075,
1282962949798102629,
1162172920538077402,
1287003662602361939,
1189562990625034593,
1468228699468245348,
1499188727483766319,
1153077923304279494,
1361294554247136328,
1334208059465180173,
1347740861485732897,
1341040452779035759,
1203710182326350187,
1298170639556844634,
1336485171789575426,
1291475550964295004,
1344364240856864843,
1286443019561727074,
1271249925994256404,
1401920759398519112,
1447049783881835718,
1517983004534057037,
1251032580722110723,
1736339149478701238,
1213817421419522107,
1444083215929984101,
1389360488534090280,
1267993320891829465,
1736831750175260273,
1163660785280397991,
1487965062784308367,
1527321447852485700,
1165537530846786767,
1856178062130155649,
1774689133150198012,
1288029496905419368]

def segment0_2 : List Nat := [
1177863948638217421,
1584426092919282841,
1313022631975331073,
1201422154900966555,
1185971970717621317,
1430057834411845779,
1277348003216170030,
2035958441485644007,
1761178334242310934,
1366842490384403048,
1169991437837678189,
1311255080572576929,
1689484509907610883,
1412471167462538869,
1224036908597782079,
2038575665788328189,
1730637153558792307,
1780178947413601793,
1663639530207969795,
1369720560119190687,
1195760994645721714,
1471002663153865766,
1545613430612087357,
1156567857325699318,
1192522651601503232,
1178985451530245293,
1236445983996453013,
1391846707621480633,
1633976576556147921,
1737522430415935759,
1547634680599677171,
1603729814000364903,
1393384195655512369,
1320877522655787223,
1738786522026234047,
1903146428144297333,
1160841036256007775,
1357076241853974657,
1445861603541327023,
1193897854380894419,
1394064276471177386,
1292607891108888782,
1201463096221446220,
1523994940100739587,
1839034104024709234,
1160330669474190926,
1905127947561591300,
2048654645980326469,
1604476392222323092,
1421256488558005021,
1152921508097061122,
1235324481011984505,
1172219043043682493,
1154174950155794565,
1156676618244111478,
1158902876040400963,
1356165171930771968,
1412000559641353753,
1160300607587898943,
1370338077124338180,
1385136221861524731,
1194691570220428520,
1414760606310184463,
1298212191220366674,
1413204575333656763,
1333166949793919544,
1283277448536966467,
1497730810196083964,
1316187986218701340,
1374857047404831744,
1320706043799565333,
1753243326795508780,
1496761057198777435,
1309472312018484233,
1773650913282628803]

def segment0_3 : List Nat := [
1283528259402935426,
1268940950445611009,
1732510736060021877,
1230656432427318358,
1766721881277507012,
1321833091641265181,
1193532104341764342,
1413125435873047799,
1492285033409973612,
1224294667803725907,
1537255020370695375,
1403337846466849191,
1532627570092255565,
1428235146991225070,
1392970414939963395,
1338710563874882772,
1442699030259991567,
1341040478615911433,
1400068754759601950,
1404573565863451976,
1294236407766924744,
1389596050366654040,
1297322838495234064,
1290518841737123878,
1279313131144230019,
1761178795531312158,
1164180507152706152,
1192522651601503377,
1178985451530245293,
1375305470347096213,
1172219043131728405,
1312921367379753093,
1634018866989481115,
1737522430314950927,
2052906344531988723,
1224130995427887452,
1443545525330083874,
1356956071689350669,
1548247678569487535,
1263420250123178323,
1185702997230956669,
1205966695874792516,
1523592469654056039,
1158801906826745970,
1159921329676583424,
1359079390975285764,
1414708658684900870,
1545472836512202068,
1417897333892677874,
1152921508191457810,
1191401148629657721,
1172219043031059633,
1154174950155794565,
1156564471279303798,
1547226289385029699,
1202583176505134439,
1301737224667368987,
1836734208913450345,
1194947207747572053,
1529589229260790287,
1373705958710274287,
1468366087955851393,
1218835252259099183,
1166675466378267722,
1540601716058214623,
1313206376002334962,
1235324481011984384,
1451662393922889917,
1550774410914538737,
1320802666721330410,
1414393425261081791,
1745510270597556562,
1277138973609804006,
1667863862125397029,
1292931164773887343]

def segment0_4 : List Nat := [
1202884584621173836,
1152925421954193980,
1361294554247136328,
1313935704533265452,
1796384497408867477,
1238626847096494155,
1518893197386936604,
1532673551517778985,
1313120868585929048,
1190235641582977024,
1172252056301373621,
1154174950155794565,
1182572316101491830,
1279219226056356160,
1344697600551573837,
1253494266274226657,
1281805269836277815,
1504668652580951331,
1315133644839497798,
1199271479851978051,
1452513187204206916,
1225233271889205290,
1551617068208596256,
1802060545152012535,
1152921508134611428,
1172219043001673849,
1154174950155794565,
1158902875887287414,
1442685831795279360,
1241309052377765419,
1407466151697519703,
1287304949053616235,
1908780031420982625,
1334223562487515484,
1910062011567447063,
1586972633681527908,
1431408132838681148,
1802047387513414164,
1164180507203037668,
1289380922194395281,
1169991437837677765,
1550774410914538657,
1172219043238767850,
1184595345593645189,
1299894674008354927,
1154174950185194699,
1284765093947510902,
1250314904818427423,
1201413321229719631,
1176038917174041669,
1171153737795998879,
1195846770389932194,
1254361558877985830,
1231995402890621261,
1386561246052044143,
1261271037628210277,
1587919139452971377,
1282157057746697438,
1389360488974463654,
1167788229182835929,
1202638138159151273,
1392895425206858267,
1523992868689106135,
1688376519972881525,
1729949103597888083,
1667070293334932997,
1902282159204799695,
1785855390536391237,
1301077813492750384,
1355099250309348877,
2055431952093724322,
1698534939347753024,
1316187986218701146,
1365797058656723968,
1338710563874858058]

def segment0_5 : List Nat := [
1455833287203390479,
1302685037469406370,
1368132333261171758,
1802802724648164437,
1789284283407967323,
1757728237211370535,
1183512382096823493,
1282157731175967073,
1552166395836694554,
1457414014596405249,
1196930605456137263,
1363606883236075626,
1357918125929172006,
1238626599366195216,
1542099507521591316,
1265129418275490976,
1420088046079250473,
1426859943693233829,
1266865249884584218,
1282965428522225998,
1428319070652586254,
1160239859496910848,
1241017882078355972,
1154174950285873239,
1584415020407590006,
1268041539474465025,
1487593113685331569,
1257873393341118532,
1219641167534346471,
1862535694282918693,
1428035369137604968,
1154174950136872960,
1158936984332274806,
1286994862117231104,
1330868910655832417,
1253485212679050574,
1160841050918576183,
1186833808865101953,
1359085514108537351,
1375969728460328459,
1283287382802828617,
1572040331160205618,
1313067944376813186,
1288162534486976512,
1168869934933075149,
1177863948600360101,
1664375874047204505,
1603689518604843363,
1184599583646303537,
1248793573675108463,
1205968543795906727,
1250314910495522919,
1201413321229719631,
1746485271187624005,
1185971970679788057,
1180121240642381971,
1232902220285204630,
1277136728919104548,
1631832561501618407,
1604986107135994157,
1261341500861668415,
1630703335971921265,
1847154301818928350,
1389360488521230820,
1547216497788800217,
1392895424872882535,
1590365270861720791,
1361234012333557264,
1280855468926356503,
1635203896868923765,
1788649522376845943,
1659703773405583667,
1728609817902523983,
1789186146668342865,
1790890454906539331]

def segment0_6 : List Nat := [
1530484563622961799,
1786068712972048737,
1253790017715861552,
1364180769653004343,
1697984083430247078,
1759829932910039386,
1757728239185839143,
1775644815531724138,
1835840933318952151,
1482988626106490206,
1431695362528375871,
1418008538751749634,
1546302938323074660,
2063381291839346271,
1428022032711840258,
1316188116138065923,
1347740861485732897,
1361294554247136328,
1388467910530524370,
1753243326795508780,
1802802752737797300,
1309472312018484233,
1268940998760845314,
1398494471761008170,
1817872505402556421,
1570766261258396265,
1787052860513777044,
1354579864800787686,
1778079087460547733,
1248699417048440069,
1846011145751735522,
1191947941113482553,
1350153563894055943,
1390772459265977406,
1344364684618808600,
1385092376404542540,
1243358616749156410,
1516763552806040735,
1402999159511401803,
1822377099300087869,
1262406574626925580,
1503549776892310771,
1745483020098912465,
1736669884855675339,
1530144403129210063,
1508113894959753552,
1525003489851322828,
1520500983504931332,
1506009129812018563,
1531965286046321316,
1282994599534778897,
1288029496905394660,
1163376934828238029,
1395582668803016847,
1197453048961658433,
1375314417829653009,
1268976149311824405,
1160943873437067459,
1845616757498283043,
1415881194304183543,
1570099587631556974,
1458156952483791116,
1413107038293087377,
1568484408082617439,
1232105422246383675,
1552059249436461275,
1293659255318109725,
1156584315372731411,
1547372452383887427,
1198240487001156967,
1162022236529441037,
1287304948827131987,
1410018144129582433,
1253706079022512178,
1232028162529039415]

def segment0_7 : List Nat := [
1216252496290832751,
1161056207060925692,
1222973982975985793,
1238627442251298939,
1357950843222154353,
1377227752426730605,
1156567857186852650,
1288162534486976512,
1168869934933075149,
1177863948600360101,
1603689518384307353,
1172219043131728177,
1299410568497641605,
1158734714013628619,
1205968543795907072,
1590365273959284839,
1786828639591089680,
1788227133925082143,
1746839933541620019,
1210429354155186713,
1269216235368787015,
1185971970679787715,
1180121240642381971,
1232902220285204630,
1277136728919104548,
1631832561501618407,
1604986107135994157,
1261341500861668415,
1630703335971921265,
1698483837069196510,
1316187986218701146,
1388467910530524370,
1334208059465180173,
1320706043799565333,
1455832958499945735,
1277927323417590793,
1341040414117027029,
1835840933318913068,
1285014168086368042,
1821142235504510434,
1519370166566735323,
1846013611726831116,
1319044688624434632,
1449570134252451341,
1321833052875475158,
1195747620220355122,
1290519435625402439,
1413125893218710618,
1566203856768566951,
1405553549212486109,
1414337556000117214,
1453634108204833893,
1851022909293215941,
1797552397003141644,
1153513465360970242,
1789284246588284165,
1800567443471008983,
1779152264171666712,
1256816654230806759,
1630370484335324409,
1587578322895115795,
1797552398999006578,
1156594245079429634,
1176724842700865536,
1395153836667066525,
1587016672416393793,
1562053195076845612,
1197424285341547875,
1160239859933303313,
1505707864628627972,
1241129952807493875,
1561107776064819287,
1172219043442278931,
1154174950155794565,
1215223413399927926]

def segment0_8 : List Nat := [
1312921367648309670,
1242125262027667611,
1334561257525247373,
1606957248888938519,
1851273111000933710,
1544775535621705228,
1180229038903467273,
1368043184973926546,
1542609896571681580,
1164313544582237428,
1192522651601503377,
1356165171930771629,
1407942238532539929,
1370311455151862891,
1387719190729987323,
1172219043454869045,
1154174950155794565,
1156789098068884598,
1282751865793089603,
1752393051512826074,
1184742513845861814,
1470622210693762159,
1321855283124031037,
1921271797980505523,
1338760258885578164,
1665490886315519369,
1385113790210216171,
1160840255260123391,
1468366087955679361,
1218835252259099183,
1166675466378267722,
1282994282928656607,
1289155393338200410,
1352243365895357450,
1365797058656777251,
1748566015073248330,
1802802722643662021,
1309472312018484233,
1268940998760845314,
1398494471760836153,
1657545085487153157,
1455832984313059860,
1354579752937200835,
1791594284389170325,
1273641377764741126,
1746038139661851748,
1266865053267139044,
1648903979581844568,
1298378563586722364,
1350153048384646378,
1593520204404616254,
1280231939538219393,
1236301934264244299,
1530144234622429520,
1516763212824147103,
1402999107777602861,
1255391938204798103,
1520500754154334694,
1182282120269541430,
1451667875363331162,
1567525123784981931,
1569768741871663342,
1176821840485548142,
1403296096038668506,
2070564104867000365,
1152925065497660956,
1383863082608092160,
1338710563874870393,
1325208548209230863,
1302685037469258775,
1285778917682195502,
1654572844317776943,
1698484364311077892,
1570766080832897224,
1277927325751887248]

def segment0_9 : List Nat := [
1381622714181643308,
1775644388053118094,
1732528532188840999,
1232917028334025814,
1372585555514168363,
1561875129699959976,
1335335094430354461,
1297376491425912856,
1744290573800478758,
1413125687017049284,
1650072538965380460,
1770006236664020038,
1266865062171654253,
1422379145012237399,
1655659299068112443,
1499138191052089965,
1427086148923272647,
1542610192927259048,
1153080944530296052,
1167774937324314745,
1176742440301770921,
1291571045237545117,
1163350415666200947,
1184599583646303375,
1248793573675108463,
1154174950546871463,
2071118562649488502,
1361236233363526172,
1272677133935234071,
1918924255688970511,
1250314052578065925,
1661904175047429199,
1410927427302038825,
1171153737569301867,
1195756542899544226,
1254830005079317542,
1232318905938196813,
1568964002507564399,
1628109632892716558,
1203915109459657007,
1211560692258611564,
1164180507152705997,
1391846707621480593,
1169991437837677777,
1178985451530245281,
1163350415479413909,
1184595345587324047,
1248793573687776367,
1795092502956519591,
2072137986384011748,
1696071021113975923,
1854488340870999361,
1743250916134994347,
1783600761410101471,
2073273943692162195,
1394153780598557117,
1445820433069785298,
1396155543179008128,
1300780626516054138,
1797059680333314573,
1593718148592376249,
1365169062885741792,
1386043367016164584,
1793013405640122900,
1614853391071092253,
1885427660074166558,
1689558599021658594,
1482217141834256996,
1172814533641633902,
1891017805820164663,
1882710912693341869,
1262407121256401499,
1618394904427840701,
1621773792121103752,
1202870477920055567]

def segment0_10 : List Nat := [
1480684189058659370,
1700167449196332202,
1856851322336211079,
1152925065260069379,
1374857047404856330,
1334208059465180173,
1320706043799565333,
1388467910530524370,
1753243326795508780,
1302685037469672539,
1843707387587996718,
1235116854902873350,
1546054458140032117,
1929012900805383657,
1699282728114986120,
1482988587074273619,
1773650913282628803,
1327592338924723413,
1735141583732513877,
1372585310272166963,
1331961860627924136,
1676813099843679544,
1375983984451380521,
1204983541268645904,
1193532007420920117,
1527945236138439927,
1839162483592633454,
1620708981433781632,
1770006223443469496,
1212689916343367789,
1453634055483528399,
1872585356200258746,
1422379475783734637,
1251032375014809832,
1449143478247322673,
1922170221098400860,
1456979792406805638,
1416770239586359723,
1425629704949355753,
1403296205744246029,
1248680269016429628,
1868041289413719186,
1915436780361305241,
1831133945104303451,
1391104960245056899,
1243358756430581217,
1909723773305177419,
1681212020308879700,
1700167640339154090,
1925829184305168657,
1152925065255875087,
1370299481387582474,
1356745870349104201,
1759830118700860450,
1729388331257054247,
1733447278100860930,
1541723224967483398,
1778079041811733582,
1313935693772772549,
1268941021356626961,
1628112082058960134,
1699282034247428557,
1305132711574585683,
1354580238477147164,
1214957614246591637,
1696846109336507599,
1527106565428303213,
1196930605456132480,
1478752080818734276,
1357917939119392061,
1236301951122188324,
1401920662888844448,
1632622447485587497,
1700167233358296210,
1659797772827716857]

def segment0_11 : List Nat := [
1783655281738691827,
1479502909094009991,
1761484478201701433,
1289155393338200179,
1365797058656748554,
1531596979746038858,
1309472312018484233,
1268940998760845314,
1748566015073410310,
1733447701159765172,
1541723224967483398,
1513238681873398812,
1798372780088548613,
1534987859281359233,
1214944215070757096,
1642853241038802024,
1250961161100690602,
1789284246588193884,
1628112031852864516,
1469746301200505992,
1368132831689624803,
1737297155037117720,
1280387398231437521,
1256816654230760631,
1404010836721251510,
1630370490997871665,
1522301682234707351,
1270232874607522988,
1637691196237339772,
1635440505327380555,
1644090324803518943,
1217319927558480907,
1467529468911572271,
1156567609211796755,
1167717643446124544,
1176742440301770921,
1163218455857485981,
1155326186068395151,
1448020580486874228,
1258829766603318615,
1158790821491796421,
1755661873667585536,
1335613101445565837,
1409093467588555045,
1395173694450580019,
1561078955003560513,
1442844700805616147,
1241309052377765419,
1265629385787973719,
1528113691469525255,
1499203099518744921,
1322172748310906417,
1756833878967156147,
1606769510499721673,
1252067811773211982,
1300991416195991819,
1195815010171003943,
1488605779615641763,
1175600057376850157,
1368323683759715398,
1317659177202638045,
1208334816451481885,
1303892160849964125,
1426942962044415263,
1398981436444608045,
1347957713319560430,
1339012860901123303,
1305351257902350729,
1464165994873574428,
1858217858798011841,
1708493823517635021,
1921509383783822773,
1928262629525731992,
1458774138741650432,
1573544572622191276]

def segment0_12 : List Nat := [
1700688855797214812,
1891888385697110286,
1698613936172294518,
1153077974841688401,
1374857047404856330,
1320706043799565333,
1361294554247136328,
1440337197442643134,
1683358956195007784,
1696845795602521189,
1277927325751710737,
1368132380625415298,
1230655953468210262,
1690319088398830695,
1375983984451208508,
1193532104341870616,
1264601137251656715,
1897281388245392494,
1535024456687416383,
1434458338703500825,
1249859086454102075,
1518996295816279100,
1678885318617697599,
1515506759816799668,
1529415259524518120,
1221647775038088470,
1202603675381590091,
1694666780591967382,
1657625342851375184,
1257960059555981890,
1901814678955320370,
1580925805263498475,
1636209011497951695,
1276079023271101834,
1415480725074056544,
1847622202397355493,
1512773644563023386,
1822086813608163520,
1889840160879772078,
1876270690997647846,
1730861366730441046,
1532882637642138023,
1190076354335617280,
1389550738322000053,
1392968210551360729,
1250935378277416151,
1362870063118455861,
2076440108222057099,
1230704339983538691,
1340347654083715157,
1216248084706784903,
1161056207060925692,
1445848089306970241,
1394051040970959059,
1247585414271789262,
1222126050202693033,
1594983871438747050,
1406351560853739177,
1417985353977097856,
1322468816038751915,
1572421624386308141,
1458796317952767661,
1313386999155527121,
1289380922219571200,
1299410568491320517,
1269457769307658443,
1668801496803196099,
1431595492674099730,
1624030775022531381,
1648748592781200026,
1153042825236378260,
1593266468484953623,
1518297331767082474,
1633954890202048577,
1656950082971790773]

def segment0_13 : List Nat := [
1530277668947565645,
1217320348852605610,
1261484696551190962,
2078863766447605998,
1686882411446666758,
1153077910500920962,
1356745801551987722,
1370299537258890274,
1729387953188435017,
1435734676097994758,
1228360223602888706,
1437843487859139652,
1212698902598514744,
1595581650825600126,
1305132539623735500,
1856721570689551556,
1248699572867343371,
1268941021356969113,
1892711489069315641,
1368132406362618908,
1275845267327927513,
1407594042047567200,
1230818685597479231,
1676812822889278522,
1847042282579682601,
1172814533641677066,
1625427447600565482,
1657625336437232861,
1163537301474040340,
1527623686925200725,
1363606974572311664,
1515779228970590285,
1407733749713547388,
1709480519848396101,
1549489174255999089,
1862535879384499888,
1441534634959005954,
1167691244302907660,
1176742440301770921,
1234150149988571293,
1158754493447349441,
1370311455223585280,
1241255333642441979,
1154174950285873239,
1156711658703294582,
1215197871382532163,
1320851167904041382,
1160847895917843647,
1216250143875290147,
1257876705834645758,
1295076461074545895,
1300990569252444631,
1557298832399836199,
1180116842546535893,
1315125889194807442,
1512439860912389443,
1252293230126682339,
1599197039696110646,
1298212191220186438,
1346659984802393275,
1243461955093788073,
1513702349230623192,
1437068452422933881,
1152925065255858999,
1347740801320502282,
1398494322517787682,
1455832752328948745,
1546054458139739519,
1877170936035701423,
1444874847662861600,
1458156952484437420,
1160952698669168020,
1167833782829946128,
1628112152129357115,
1283528436449017861]

def segment0_14 : List Nat := [
1433345420145317889,
1892711813468988420,
1268941021356626961,
1890683334940777734,
1747823840769621620,
1298919610054628721,
1236302051961650357,
1255391828761605279,
1784889498612053235,
1787053320091843612,
1788159420707421464,
1273024486821093834,
1418008520893389998,
1152925065256165895,
1356745801551987722,
1397472867627746338,
1542989971869357267,
1167833494997791920,
1888525577574073659,
1442699254752056592,
1313935427690050600,
1395224329853211665,
1729388207645314159,
1285778917682380826,
1268940950445558787,
1892711813469168708,
1761663393628249350,
1174451064491491716,
1688041310403976377,
1458157605573889338,
1746961952399662366,
1733893007072580977,
1881561777683127374,
1390772446068606640,
1236302090802997284,
1820944544141754700,
1866000332674790571,
1257960781061428613,
1196976200501341419,
1694828602235849986,
1884962723924800575,
1833558347072636981,
1831992645214720540,
1924671657722574265,
1156567744221199563,
1390725204611704832,
1168869934945751253,
1177863948600360101,
1163194524295519385,
1184595345587324047,
1248793573687776367,
1672297142769725607,
1523469902911196506,
1522458029001771125,
1841204207923287159,
1663182251174146269,
1762171357031350431,
1630630506260779351,
1180121240655059243,
1232902220371202198,
1300523454635925540,
1585390497846901261,
1414700063335556435,
1604517710880864596,
1375057391955164223,
1788522830542315024,
1746565978472893470,
1168869934726385012,
1177863948600360101,
1261066263351811225,
1424557046307591537,
1183619228489653492,
1312956531594298373,
1201413320862684315,
1410927427371484229]

def segment0_15 : List Nat := [
1180121240588809579,
1254292154916837526,
1360490683637545293,
1188112537497941257,
1517345893608038484,
1282934718903652830,
1365797058656600067,
1431202662284715082,
1368132367601147222,
1359097876126446752,
1204327171535234484,
1282995395910880385,
1365797058656600067,
1568484180347774026,
1179021130841775205,
1573006437374205214,
1158580953201246213,
1368132367601225025,
1167833442435472520,
1483187599156155664,
1250961112466722618,
1563909569883755589,
1565050738532748978,
1196930605456371782,
1357918267826695297,
1630491163331358773,
1894501029713049772,
1153665479534604962,
1909723771148344838,
1833375812988590318,
1282995396087180427,
1316188116138065923,
1343213094168638584,
1356745844517409806,
1852314439759610914,
1625219309181955763,
1859186585203952677,
1683359295506273367,
1179021130841775205,
1863834957333896478,
1573006437374076191,
1302685037469592864,
1285778917682195502,
1235116854902627375,
1228360802419098898,
1427906298375404592,
1431203127394053342,
1570983318675287416,
1305132648487150883,
1354579851828378652,
1232916558001642581,
1331961789515109419,
1676812796971939128,
1297376615738841210,
1192335741962721318,
1897281338657049796,
1552723295359751471,
1620709120781038890,
1518081801708732448,
1516754393850007583,
1616147367319534644,
1462991741545424161,
1237539075748229236,
1345514878953300376,
1913099841664248889,
1681212020308879626,
1697915834083017898,
1253182053143718354,
1895152336619269369,
1901814569633479828,
1645161925834987795,
1280559876772639995,
1521175792219960715,
1849324030544657571,
1861635949543924754]

def segment0_16 : List Nat := [
1617270122341635764,
1764557936439937370,
1152921507949213199,
1236445983996452985,
1391846707621480633,
1475649348014630097,
1316574222980609511,
1155880579732111381,
1228437067132830836,
1158936984332275345,
1403139823977422336,
1577391296745992203,
1392895425087049345,
1250935378290037975,
1362870063118455861,
1410329480097036939,
2084435828414270821,
1230704339983538691,
1340347654083715157,
1287417230399796871,
1262499223570514273,
1160845781592293410,
1510545760971785345,
1394064276539576801,
1346664606076104910,
1438298832316476841,
1591592934411662801,
1243525718392290949,
1406349306659654100,
1402238180660539004,
1583753200928013746,
1712504125931171418,
1326990707920088105,
1763901941627354777,
1587917199195321148,
1687007579521454476,
1190235641456102640,
1424453635434121397,
1341381462300260596,
1514340901562177783,
1163312333440978291,
1278018470261310607,
1204017024736499891,
1200266578728683888,
1612608747133303869,
1220720005317093615,
1226418516227272925,
1609342033720312197,
1321870439716332588,
1402226269003888051,
1243511868752144853,
1218690163968872912,
1735366157471404106,
1523660333206852110,
1563909146805644507,
1568768157191313738,
1744204812298598445,
1741968488074320926,
1862523336658331725,
1152921507949213019,
1191401148629657721,
1163617559272000689,
1155326186068395151,
1567365970612192372,
1568958596455469591,
1231175953161864725,
1241255333936004181,
1474954365875875927,
1477590916969678311,
1424615254047073755,
1183645525500665076,
1278045038105134085,
1434766281230393523,
1539638728217247757,
1323288274094546213]

def segment0_17 : List Nat := [
1208446886213807491,
1232101379862042717,
1488844345691664751,
1373965503577995362,
1356769956692325505,
1193985077344085167,
1247740259653970090,
1225503749600070057,
1344373302650524960,
1696137770880358834,
1370299351664400862,
1233018926387098697,
1359098039502976160,
1641749180948381749,
1263792749394571393,
1152921507949213004,
1191401148629657721,
1172219043031059633,
1154174950155794565,
1590359302427688054,
1568958596017844752,
1929256370985163285,
1476075803058153578,
1160243652363031913,
1862626701384622596,
1207038371012376923,
1331205150759824735,
1336974365265323342,
1187917934680414534,
1447308145238030701,
1474954365974637111,
1451695219112297959,
1183589342036125937,
1278154123832001541,
1399849472912151731,
1203943286550857067,
1912961219770881392,
1612671856309009744,
1765677369849556207,
1321855282768644673,
1345973813624613299,
1193641980097286568,
1364844860080924846,
1239868030244494561,
1847171016784510282,
1889944634233832068,
1861636580538581622,
1882710925279638827,
1804971029587128771,
1896746258291862098,
1616418010292699822,
1901275854439662227,
1745829307315016304,
1152925508190198414,
1334208059465180173,
1214944593891619882,
1868040660118547642,
1427906759063854158,
1313935775553819675,
1239791795681008725,
1919965698279504916,
1744163032564664336,
1741968488074320926,
1847171384380339382,
1820788595472575506,
1825438435430229341,
1873009909782115771,
1526863003194619262,
1289155393338068509,
1352243365895357450,
1559686951346549795,
1302685037469630469,
1285778917682195502,
1747823840769186863,
1733271802229571103]

def segment0_18 : List Nat := [
1550495102735486982,
1228360482740858486,
1553777437374250032,
1480683787366250654,
1563909146805648454,
1890682836618951857,
1573006437374352812,
1460593523748900109,
1628112082059281475,
1471964860004946161,
1570983318675299670,
1199095687731616963,
1897281087512546311,
1698769225853981999,
1167824295334183112,
1483188024000144826,
1561864311526835515,
1257684467197481001,
1415360944810283104,
1403319079652318500,
1633735977769984378,
1477251501852488850,
1345514407422143572,
2089962884061768877,
1152921507949213004,
1191401148629657721,
1235324481041370289,
1390725204653713597,
1547368679213322453,
1172219043386496359,
1154174950155794565,
1590359302427688054,
1677051397750160912,
1286994862117231107,
1325585545473103201,
1352917350473611731,
1294379463012968047,
1316574223622647827,
1156821781979448341,
1424503199539183683,
1184065613856995572,
1393258566612485125,
1231944664982076631,
1331205150759824751,
1362399456324128078,
1222919907849338507,
1193686177576090747,
1237488324169533610,
1264467021737973942,
1332027907287150697,
1333427442073817309,
1438018397795593539,
1591295926585079249,
1444629649623989893,
1358573219254154348,
1359018465482407434,
1186954790262176262,
1443444544206205452,
1268279351576802339,
1865007102801826417,
1571310987528064616,
1355199950118983739,
1152921507949213171,
1168869934878435449,
1172219043018456229,
1154174950155794565,
1159139638106963062,
1514340901508597248,
1316757950025520499,
1568958596292658197,
2090237582082786837,
1196060487955081548,
1175613242835353763,
1549616867111878328,
1194579919638977044]

def segment0_19 : List Nat := [
1564267741174774835,
1534985734582411605,
1189345402488492379,
1152921507948989986,
1168869934878435449,
1235324481028766885,
1202601021072812221,
1375305470349659675,
1395611432549274133,
1204859153771669057,
1205968543795906699,
1156564471531182183,
1424727435486740547,
1341381462300260596,
1372729715927111927,
1412497752082903175,
1315234801102509631,
1175797007312388167,
1292846835642620063,
1171315703149837495,
1715913280467315874,
1300780626458313856,
1321915552865935885,
1273783511390977459,
1489067829284331911,
1499203099518755053,
1397866555574876721,
1450727078797537393,
1407941259191169148,
1442744039203250283,
1800675339508442667,
1939061558009349550,
1529071290907427142,
1435889806256529508,
1258116709671252404,
1766604069204452583,
1339012861298979103,
1851300573269313929,
1425417954203622796,
1531014193475644865,
1169810006551881971,
1179003034060994721,
1163227249803024533,
1203024055992727695,
1356165171933335067,
1160245594336585241,
1180104761791262210,
1271395100160760982,
1175517623005304097,
1254294318636613791,
1166676809944771917,
1317545947908080731,
1199439129641773341,
1472992781966296388,
1395415658058253881,
1403139823977422401,
1538251031848506379,
1200567917107976487,
1413324463979019325,
1539189240502485558,
1222095339936460812,
1495677251258715562,
1214156690546650562,
1364846934566802824,
1239868030244494561,
1299079863500963146,
1289155393338068495,
1338710563874817034,
1325208548209230863,
1762582589304099863,
1266865566616405031,
1670064758903258446,
1513238675528889701,
1257684419948645922,
1757728082371050630]

def segment0_20 : List Nat := [
1309472312018484233,
1268940998760845314,
1663057588443661577,
1165550757409718277,
1485438275491867989,
1277927325751814557,
1192335877331905678,
1420087927837396164,
1403295809559316698,
1255391827629446370,
1473963750829066246,
1230655953468527681,
1335335039572016148,
1193532007420942360,
1593266264076530778,
1595731481573229673,
1406684815509757103,
1660873037290956879,
1481755143376768393,
1672650138304131415,
1656801782902742320,
1282980187641129265,
1316188116138065923,
1347740861485732897,
1320706043799565333,
1517758501792055322,
1588811406067725361,
1748566017698196524,
1802802722643662021,
1309472312018484233,
1268940998760845314,
1729387988664960265,
1598026913318949105,
1416836689295315995,
1327592738461432860,
1212690421270105199,
1683359512624469199,
1350153139296386382,
1317329461858950471,
1401920279412811834,
1402999380297294932,
1733893062693176573,
1797190329829518348,
1678885404135238882,
1530144414135021999,
1412457248593260762,
1593520042956336301,
1686686446639338855,
2093218834572929103,
1289155393338068097,
1325208548209214474,
1771160966825923607,
1517187851491013914,
1476202212338503721,
1588811184809239836,
1748566017698196524,
1802802739730212020,
1309472312018484233,
1268940998760845314,
1235116854902873350,
1663057588443970677,
1427906517355686003,
1431202824524410078,
1570983318675299670,
1277927325751814557,
1327592738461883718,
1264601137251656715,
1535024276335791245,
1734071158693934378,
1248699416091648361,
1633735855537474568,
1665465838913248517,
1630370506107768121,
1421125423619172583,
1527969881851507884]

def segment0_21 : List Nat := [
1474193554220880206,
1593266410063172777,
1212698716684917853,
1595581897836223559,
1571805904767403104,
1401955764947456029,
1535982798123647378,
1590968395676871692,
1480684147082064938,
1660873100494923855,
1658717141820518743,
1668674293586146930,
2095842254267018732,
1153080944530295923,
1192522651601503353,
1178985451530245293,
1391846707621480597,
1616804599480698065,
1618438547596930725,
1204859153771668714,
1779514536939778187,
1313035915688647243,
1159200370098027675,
1155525176287415808,
1451398280207402100,
1778430602536013041,
1356167717762145869,
1208446886172199449,
1471005472106770525,
1356852121933804093,
1193686177538186415,
1218450428532908202,
1332027907278664778,
1526160668876689629,
1781685197421531729,
1566694125455283779,
1211568368829172381,
1407423676053429333,
1325922121671762027,
1505806624617714131,
1401854693694140659,
2094434731568971221,
1612952087898056752,
1259946928852319464,
1354975593907800117,
1438928956507112102,
1164180507505880514,
1391846707621480593,
1169991437837677777,
1236445983996453025,
1202618340467809465,
1392948351647962651,
1372594062436091095,
1480563904303318151,
1853360242905912793,
1854488340977912231,
1697086908978020779,
1834266257218019653,
1438288153463502007,
1530484563765654993,
1171167030701117793,
1195846717923208354,
1160937176347837478,
1322383875002011683,
1585657499732943283,
1187268282329298259,
1295370580434968078,
1197352855938471383,
1442449460193165852,
1861449896368346112,
1672081009790227456,
1557272205714854912,
1531024665210328064,
1880629266424140456,
1921508999220801798]

def segment0_22 : List Nat := [
1572040620693232270,
1153048514998700506,
1212690133296473088,
1886086912286245984,
1285778917682326616,
1575275412679894020,
1513238329531894787,
1221648031589859333,
1566204474105869445,
1157778419110758445,
1167833442435472520,
1699282289683690672,
1929013175940429156,
1882710593715438882,
1831142211191054395,
1208516120732211384,
1506009487346213981,
1511433328065310181,
1529338017174554138,
1572053487295140204,
1561864310815195663,
1212690139680169103,
1453633595919156320,
1569554299459320902,
1413407175987135884,
1456333122537790600,
1282979575602017339,
1329068881025695744,
1367534408662395137,
1169991437837678189,
1307560222661811361,
1165584648325142985,
1516643290031717417,
1486580647764192715,
1267340191489678963,
1155466969197242423,
1228437067132830836,
1259029947330072209,
1293682238767022533,
1477887952615040019,
1506963829308900827,
1272961146509622531,
1245965767505377551,
1369481349435548102,
1530342398287464046,
1491256816311822660,
1211711356350285917,
1432499987059719253,
1417586103423267937,
1427891014230851243,
1188522760504521989,
1762744916748898669,
1546202982301003095,
1176188691745740409,
1254618439599597727,
1545448658058647591,
1220066681655673097,
1198635121241052428,
1184001419126007028,
1578119528839276549,
1573581701540723329,
1863008253938891356,
1175011372484903512,
1367534408286355056,
1251564508173866605,
1369775791326562357,
1406902465742816878,
1714281975005771388,
1631232498803889751,
1675858151582884528,
1682820869365873106,
1283528222746607731,
1892711489068980225,
1632622398579054647,
1253181672070231384]

def segment0_23 : List Nat := [
1895153060107701749,
1686686756104525021,
1834244263813671374,
1904385637915583554,
1685050468005133550,
1298518471666516600,
1308428732658208271,
1325277705160208743,
1319654759928591827,
1194970231977549471,
1154174950384570419,
1324444270638140534,
1301936151226301765,
1454072549010998620,
1333085589799789597,
1504280496200505421,
1165993708350481885,
1251379819851152425,
1270075676999940149,
1619168731161786851,
1680319288677137637,
1173867503498752601,
1580369285334957673,
1482892731323594417,
1804192256745537963,
1244647220035275231,
1416411936507210178,
1536474329138747435,
1458781643116761761,
1652348951409952426,
1714277512534750804,
1874238975020477262,
1174733856210280920,
1497447278232864120,
1325277705328065141,
1319654759928591827,
1165993707907849887,
1486243992251421737,
1736655661675142771,
1543166975427241639,
1355193555895907922,
1402223922877125280,
1227725951918490069,
1674631134137618457,
1596998028358789176,
1941171710411004337,
1477922207992074840,
1220721188989788800,
1473090515232278910,
1211468377624807080,
1282029676934620245,
1251601710096330019,
1297759144256862261,
1417605893034652023,
1225703933732854443,
1616804599480617252,
1719927576399264421,
1673839619228429977,
1322471844464677466,
1421401591381349811,
1438926946462417562,
1530343719433210306,
1152921628639888707,
1177863948808104057,
1303173183197699225,
1381546301412453709,
1262172286595022511,
1155566074938299747,
1207038370759312500,
1189338789274870111,
1621677585731817832,
1541389145408180607,
1613434666188152499,
1552700806138449273,
1654570891617786141]

def segment0_24 : List Nat := [
1517089799038787101,
1259384248252863947,
1215408954881872325,
1413569539103881638,
1509297659457875518,
1484097737230427601,
1404517565299186693,
1180476658240840859,
1271395100160760982,
1217353088093732129,
2108116911554480187,
1245711555873785259,
1569999337422934478,
1242303061862542723,
1746412939683004242,
1557271433690742899,
1672080775910642994,
1210383463066143751,
1285778917682418916,
1519006477031902211,
1544880194303919439,
1701549923148782753,
1690319500678864016,
1199096166611362953,
1859186694825858175,
1696846208022142053,
1663058222018274308,
1734820062545669132,
1246380546068667470,
1854552455013432412,
1673178098180758764,
1847622021607434521,
1658990452142007362,
1902198698473592063,
1699203591103475132,
1831142573513253051,
1201593136081979562,
1911026701146152309,
1822158665998289134,
1272529263]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 10 keys) 10 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1282979575373315923,
1328956763051917312,
1194970231977549057,
1154174950384570419,
1324444270638140534,
1301936151226301765,
1750056506481623388,
1251155476101528941,
1282673845690531893,
2110340021701711066,
1216213916765706463,
1411023213530643714,
1280557260746237291,
1637568877632396124,
1153438580323346718,
1678885077704281481,
1481754887938409577,
1427819449081251207,
1640988124503979423,
1679931082935854371,
1677964511771282933,
1233986802749475280,
1439103570251162817,
1279130458978090459,
1580972457143174189,
1495715438889519116,
1402230950963790263,
1733132159390708146,
1756048712779777364,
1538234470776290886,
1153057091698105606,
1280691706817281287,
1622817723367139001,
1152921628639888707,
1168065194596903033,
1328738927725525161,
1262172286561481985,
1165584648149017955,
1194714173904540713,
1409907363182611507,
1267155400521768293,
1154174950290055223,
1156711658703294582,
1207462880095572035,
1333143710182937951,
1175726837470486605,
1644202351490363551,
1301936151251543385,
1351105350203754844,
2111483885244229979,
1318804157495492943,
1244615347697684864,
1496411390026533327,
1160144511638184362,
1350313055574291970,
1544913933426583884,
1467054492613624073,
2113686675456564763,
1702605906161853906,
1216266632120555783,
1341217419489747202,
1153282384208298455,
1524553382581355911,
1252256701427594655,
1856233004320654404,
1176565480513229076,
1497610728189745309,
1422314354565642869,
1509402185084991123,
1195278160110970321,
1371404454723887155,
1228657259738954367,
1277023584190239377,
1233376455087777829,
1312803929030942871]

def segment1_1 : List Nat := [
1610046789490076814,
1511268033238296857,
1415752133770600472,
1243700772465801237,
1544101647293318616,
1508260592301099624,
1369842453505664689,
1366370069042831982,
1418950963349165910,
1761332173114523051,
1593266373621973519,
1255391902847530026,
1424964008423068737,
1428797247652656274,
1278536624810509351,
1266865309852652741,
1183512374089603414,
1425629401956198753,
1164555551285585974,
1646668678575880739,
1450476160741630256,
1448221980321295596,
1302666758645483882,
1281341209678256461,
1220876854136721699,
1317590125787083997,
1267043218123480349,
1514341789517045815,
1453919968516158835,
1272591395641787421,
1335612022288613647,
1617925294717754612,
1495788013099403498,
1720867128318401975,
1386101020963312751,
1398630826462471269,
1404365761891708761,
1761332254760151326,
1153001235998331504,
1221647998358205573,
1255391902848171211,
1473963744114906177,
1415070461051622452,
1420338189055532125,
1595581897836340408,
1185814523617413976,
1596585758426543183,
1166809807664222272,
1298408143458233594,
1274651735452929551,
1178985451530245581,
1336805239398237333,
1273759075054083398,
1167062786498406791,
1199435272833533019,
1417823686531007812,
1265607306944737963,
1654372636667636999,
1307208282872700445,
1494114268823525833,
1516643290031717653,
1155801456823342539,
1258829766474073204,
1186036654944555461,
1222102004654761107,
1244204244624558504,
1413034236926450114,
2119535409310547518,
1404378982808590348,
1213885052504674459,
1276834443239169416,
1530871132181292263,
1152921628639888607,
1187917916311548025,
1199438991129078125]

def segment1_2 : List Nat := [
1400119511361832260,
1161437453586199915,
1471607293330127907,
1555273594275192063,
1154174950609048077,
1158824855621078134,
1638550644699736576,
1201410890120895037,
1413571738124686851,
1370811970930876990,
1514619108838381819,
1415665249803186547,
1412281388523176981,
1561023144766382312,
1280578344915567119,
1276101138099650170,
1643239280405300726,
1690164276214858922,
1401811746665092148,
1568484180347876498,
1696845567983311998,
1697915843929152713,
1430268921394797404,
1570765632768928904,
1414384096281744497,
1691416360259068178,
1459746018653743432,
1226205067287498752,
1524828520135717253,
2122751348720081229,
1510987528253016514,
1214028258527493403,
1402882645444417930,
1630716775838753631,
1587917244385688910,
1176565480512940308,
1423301334338132125,
1317545947912516989,
1303894399556844829,
1461944844027051295,
2123767604562755857,
1233107081625712870,
1350123339207028887,
1279178577300127052,
1608920889583234093,
1225400482488551713,
1479463409274735910,
1576561689648967004,
1522574255125340818,
1579237644075141482,
1168869934726455823,
1367534408454651045,
1166851475617525357,
1512326632087638107,
1257215858392055011,
1267327106869663199,
1228887974833481783,
1201413321080832657,
1186282111341973573,
1217344309188983955,
1350696350121340987,
1575313230911334732,
1248805533303240329,
1326731473806451854,
1479459214165429913,
1379252847995062620,
1363997008409672167,
1464347499576894092,
1470044190832347147,
1566810873510001271,
1631254346226559568,
1152921628639888607,
1944936130318313593,
1622773637798150479,
1399855634182088003]

def segment1_3 : List Nat := [
1262172286399700331,
1165993708350481763,
1465522692644191273,
1410131706076239227,
1157554847801674085,
1258829766743687241,
1215408955173421509,
1422109493010953638,
2126001796086563475,
1286994862117231107,
1245641155991023969,
1351574755781775822,
1518134634080176475,
1484191411490409857,
1587879815786406284,
1226205067300185088,
1271454512637342085,
1683541487080632609,
1403237775888779591,
1214154773225384971,
1590138101181947746,
1370299351869756642,
1595731319715984457,
1593520244014492845,
1526913111324694924,
1167833129738922148,
1772249122225712257,
1152921628639888607,
1168869935209885817,
1182589775204334757,
1208446886172067136,
1265607306648885341,
1654372636632057095,
1262172286586405405,
1516643289817818467,
1252061278371025355,
1155788232619037963,
1258829766474073204,
1221038454707634629,
1427891013635027165,
1945041828421108997,
1347043410713032015,
1293002899205476429,
1245745902832394423,
1400649337828099534,
2128275325234265117,
1382860800717414631,
1670068427901953248,
1254870646517841457,
1196297482073052199,
1197965497293043875,
1171232834782010637,
1334268376920467614,
1160073970019519837,
1286994861945291268,
1449033312408666750,
2130327288632151167,
1414774983485562985,
1289155393455930497,
1352243365895472284,
1325208548209243171,
1290519282861626391,
1400747267482413171,
1437843487859114622,
1283528366924811301,
1433345420145317889,
1430047090402389302,
1416770512560051367,
1237538977839387839,
1426939889163873338,
1517758501656789018,
1762523151301958799,
1465128974860887177,
1696845567983299907,
1663057809918469124]

def segment1_4 : List Nat := [
1422460482967044101,
1201525719196473532,
1350246484500583534,
1353371754770357319,
1701456258303944728,
1664170226795686269,
1245505360767681812,
1647526336220539185,
1631751677055353895,
1756049186604826104,
1269661564529018886,
1641749240203411509,
2131656285085741274,
1912533014020800554,
1896702271371258534,
1191401148478276210,
1367534408467254449,
1194194237834668653,
1440182231397223602,
1326990707295020648,
1369842453505664665,
1366370069042831982,
1282979575385989990,
1302948934335856640,
1381546301412453709,
1217353515549232815,
1161545165841798203,
1471607293330127907,
1156428947894831359,
1502196257640222787,
1349098718852342011,
1341383380703653915,
1283765711110822133,
1441339959602740444,
1622773637687172765,
1417610290249377091,
1478833342629691051,
1165993708277095753,
1486914790874201129,
1157956280077358707,
1215568450849884233,
1209684957901008294,
1226829833434293337,
1338002355596185989,
1459180841362137434,
1416429196100824549,
1379761805946169779,
1462855482255411650,
1436003084760701206,
1597776614657501613,
1530872308030321773,
1289155393455930497,
1414775091916702876,
1192336008349457501,
1440337197442266175,
1228360223602888706,
1435863469850354756,
1428950864512682040,
1517046014490743970,
1476202212338503721,
1663058009686221961,
1631259952802755626,
1474193763479925932,
1673177737269288241,
2133822699293667463,
1594648613591908802,
1153451884034881932,
1590968134596531400,
1693412205699505353,
1650141673122364964,
1201592601786370218,
1593520373902708348,
1532605283021704576,
1829141704242194596,
1746957545089647236]

def segment1_5 : List Nat := [
1195262802551687168,
1362399469524787251,
1364158881432402571,
1543145197786038920,
1516113488568079954,
1746413048694295126,
1442449434402095219,
1347740861485732897,
1537296836468251786,
1219412520996304112,
1785056753145488549,
1210383353508826119,
1285778917682314523,
1404602182661114883,
1430047090402389302,
1599991358393707694,
1398494430283158695,
1345514241048932468,
1462992198823358024,
1517758501656789018,
1692329409939332239,
1762523052579839517,
1856721477850158288,
1897281278750794763,
1214957433722891541,
1782607979876945000,
1892711704100414468,
1729388131402505344,
1632622447485687863,
1895152424466867250,
1780315654680077632,
1758905254941346001,
1888525577723774228,
1471900849854155623,
1466224761058493764,
1162205841380997267,
1313953148513380768,
1559516698828436656,
1200502148778080292,
1735021019860650103,
1640869923761075451,
1276078977834927478,
1849503448543401262,
1902198724197196818,
1831152664732926131,
1624114851678351733,
1916572514518383264,
1788380201500584204,
1168869934726921840,
1314384154880654501,
1266926674808838231,
1468751105733255223,
1947884959466379823,
1493118120570996269,
1408797715539904133,
1334199385787050522,
1704204922573331805,
1254294318636614053,
1641921792819308877,
1640560939859680668,
1680497136830486624,
1355137843809850969,
1298808280366205604,
1328694930981375503,
1235324481343435009,
1367534408479877309,
1472056200952583789,
1371404454723887359,
1154174950504004223,
1259029947330071670,
1158790821491796421,
1268041539229064704,
1387703999315191409,
1199535769630705205,
1772917672238957892]

def segment1_6 : List Nat := [
1216213916765706463,
1310623563030625538,
1509316731889516790,
1349097648725206481,
1454958491240473627,
1813221427951974055,
1360152020097529064,
1946297401087569161,
1482895024836157775,
1496522320680081835,
1244627459970124231,
1460324301706603970,
1402260042085131737,
1535777112063191474,
1238117562713245345,
1711749657384054974,
1160362090385221027,
1469392911666971140,
1580315987967899242,
1407003540279619249,
1310083908461156988,
1434764177162086250,
1439131152914442706,
1328562018435160702,
1169991437837677825,
1391846707621480609,
1706498491872932049,
1861142399751046593,
1517740633497878069,
1433782126420202881,
1209644280349707355,
1417610559814434905,
1157857535899976363,
1229556369165779017,
1693418392522945785,
1388518319855185149,
1415847964154409522,
1455796575708420117,
1485767169377862275,
1401919124526940327,
1321854020962242994,
1533830970037748781,
1323349403592151431,
1337989261024090499,
1181083564373176666,
1394100709100940431,
1546512937982963918,
1458739911062856313,
1310086270690917038,
1297338261955639935,
1356745801551839347,
1283528278618063906,
1293766877237073921,
1280232001002120291,
1460593523748420789,
1400747273674254451,
1413406885040850119,
1353371568611437626,
1162414840589082899,
1484191403699186713,
1514696131905760652,
1595713685808017408,
1491119256571733283,
1323364822107166813,
1701598120254678403,
1608960565508750662,
1225026563643876641,
1213988554770041124,
1661665900936526218,
1152921628640098731,
1169991437837677689,
1513512246461909153,
1814394817037451641,
1155297630967888001,
1264523139688170612]

def segment1_7 : List Nat := [
1601603973923877993,
1230884782916772356,
1286476052565222485,
1375968927920948739,
1194812077457789257,
1371404454333803571,
1468751105947204223,
1182607356560675375,
1400649337382439232,
1242291257413531677,
1481941402373987725,
1315406073693863191,
1428941825947885639,
1248982619842953547,
1721510880360081550,
1416220612840649083,
1777057350109589990,
1554021267892607454,
1328561961526855946,
1207238551921633537,
1217351886575972703,
1693645028280441915,
1216216325493828861,
1310567620160844034,
1341541759331848438,
1388530397307158773,
1272278479615880754,
1378485388876992534,
1189478124494131685,
1254617923891557730,
1590199884162759534,
1153048086233604370,
1352243365895332864,
1595731530343429155,
1285778917682232501,
1398494530923209732,
1237539123434319988,
1589051771528141176,
1599990820205784238,
1163082514670172271,
1546054497649125540,
1529442510154629267,
1274651735452929551,
1814394817037451725,
1155297630967888001,
1264523139688170612,
1601603973923877993,
1418910067359490564,
1325277723300584903,
1241352202785774035,
1671124741189103703,
1516643289576797292,
1251267567234084299,
1252061278490458165,
1468751105959764235,
1156711658703295023,
1209319077128009795,
1304259699267593305,
1226407770519306527,
1438298832278637957,
1379736547212767697,
1756905320521923047,
1712543397437483442,
1465113972938459177,
1595707245517976955,
1620413022674467107,
1364837422525991140,
1243509553619908838,
1183813676436852184,
1436970611994189045,
1305340362644062591,
1856449804251727900,
1853966449134696483,
1852314929669866098,
1911091523710709444]

def segment1_8 : List Nat := [
1847622264375847193,
1455098814487446783,
1594732382591027594,
1407736165740165472,
1153306619948666992,
1413106878401322122,
1451487535081516089,
1401811593414216882,
1590968317126994956,
1592082131876215956,
1546037950061500522,
1627463414333118794,
1517982834911160397,
1616147199878531169,
1208516758178743151,
1828815937804521941,
1261484622469296562,
1297347053695265016,
2147794005984804979,
1289155393455930702,
1361294554247136328,
1347740861485732897,
1298808562621297772,
1283528214236490814,
1271249980797081601,
1734324023011583373,
1550495502406077448,
1250961227536403574,
1638644076763159652,
1408814497743330751,
1210383269880851935,
1859186585204370755,
1228360383681584229,
1628112115368137822,
1634648783267964205,
1636311251973227968,
1643238900027700396,
1345514878953249916,
1366925441541475698,
1166850614062401572,
1543884133456947581,
1183491253306905822,
1455832984313040368,
1917702636827864382,
1403427936689956721,
1590968281872821260,
1412085610182836638,
1644284305898252626,
1921544591587433084,
1459867993287289518,
1391846707621480448,
1578987082637953233,
1322283948638087443,
1494822741320647725,
1181078273258704149,
1526947003080332431,
1594970634307578960,
1785308108002920105,
1856452835706007146,
1853986244655091368,
1852314929669866098,
1924671591825370820,
1847622277357218073,
1192666988529176955,
1826894282433939774,
1356745672285665392,
1239805099227923490,
1345514891861109844,
1429011084501764132,
1831493473210267028,
1506009413588141443,
1822196764770918722,
1282979457182826926,
1176960275628163072,
1328725742163351709]

def segment1_9 : List Nat := [
1157554847801673985,
1229556369058973769,
1555331824680485113,
1250935378633265677,
1270643246823937077,
1486593700572367331,
1814105429632062067,
1222893676384146561,
1238627441928573051,
1376422958105463921,
1671409768229961033,
1285873435419228268,
1256595564180608515,
1330372976372356575,
1370608442390118011,
1200567916855938299,
1638547286320616509,
1562026767440621117,
1208486458927863139,
1473059850269384797,
1453936138320588345,
1765792773466915869,
1291942963126298177,
1412287550426684787,
1467053391875261978,
1577556433492485127,
1576611182307197569,
1216132454129217819,
1693390911003718908,
1277026780658728166,
1699290037026731045,
1345918630974875963,
2149870745098974685,
1180647240165927348,
1152921628222765144,
1559766243979831417,
1423530177947042337,
1165696834399640957,
1174730615743984681,
1155777053901309455,
1284732062474962036,
1207038371028927007,
1246794857324294495,
1384322873205870118,
1181650496115867656,
1301686545976311951,
1204861543887434089,
1205947862702129291,
1567837256262212711,
1746860586061275671,
1869724623980385143,
1401868622339121632,
1153643493149027814,
1347740861485732897,
1230819119319358630,
1345514241049355561,
1690164233307321600,
1253182292533275897,
1872584907343678703,
1697325620853271609,
1165610350037930037,
1849323774937830812,
1200502433304983588,
1642945938437322027,
1636209223049816251,
1640870010399846939,
1276079538473357755,
2153075310437424626,
1700351971771374083,
1153047991792412075,
1374857047404831744,
1906430097959296166,
1253182292533275897,
1577738198775516538,
1913099718206573807]

def segment1_10 : List Nat := [
1768944494666077487,
1771160966113127701,
1235116722555572226,
1764414502401754386,
1232916558001855616,
1879459206520119768,
1206110942273214937,
1377246105834658947,
1870571061835867511,
1163082244166985850,
1901814569633185020,
1774509925120646349,
1178994803752661282,
1877171616918557841,
1899876989375271799,
1470728359396007350,
1847621802873432422,
1888463624942415022,
1909723752715427084,
1874776823820808731,
1682693093849524741,
1289155393455523172,
1192336193036328074,
1199095986259332193,
1771160966113299597,
1235116722555572226,
1663057588443970677,
1246380084308573232,
1665465826120518809,
1173503754627293216,
1643149240481272045,
1772258216652612699,
1157745640133320784,
1415725911781532966,
1289155393455523150,
1383863312523066631,
1555042043948110969,
1253182077761803359,
1676743594378560873,
1674302706243625600,
1731641209590869246,
1701455970564127830,
1552722661752567024,
1290519375237915659,
1283528682422942739,
1764413875270309889,
1292823741058845699,
1250725821761560936,
1742926390257785305,
1558280706167506255,
1380487445836143862,
1775644361257153661,
1954788228807533593,
1700296237448133044,
1352243365895209436,
1641838560778826787,
1657544611614658613,
1353371282544180490,
1529228718421961085,
1288162534335040641,
1168869934933075149,
1331376645378948261,
1209734505272802661,
1438241788658033753,
1244615347698008529,
1160246040326306255,
1176149012088147458,
1379441901327964319,
1319655014239743463,
1422426442112035487,
1423879843785795219,
1494114268555348349,
1465397363753483541,
1155777053894659451,
1461498347849254004]

def segment1_11 : List Nat := [
1297633853813361937,
1441227952224370039,
2154245890577066653,
1187268282286463088,
1343241610526449164,
1575313231079266341,
1290685305213744777,
1485218247537082570,
1437029957704377350,
1384462326393399679,
1246793567569047079,
1334785223963216424,
1280868664128717847,
1314282002517636469,
1955273801045471319,
1646795112519510452,
1556304029513136407,
1349506506657489514,
1455380982492560411,
1760520619090439847,
1744666717929750108,
1567851013122402668,
1288162534335041058,
1168869934933075149,
1276224057650461861,
1157554847801674277,
1300466335233463369,
1195924768060253223,
1171158135846937763,
1181075916250548390,
1292013244536463369,
1255787463352339827,
1634238372937582108,
1449033303722375401,
1331331695211805823,
1311718483646843237,
1282979457050829347,
1482908088070575322,
1874008990121567657,
1439409242274596888,
1250314052557211099,
1175654018181024847,
1283601806506453151,
1187917916422771934,
1397812463689872749,
1684482884093043825,
1271748478894448745,
1288162534335041058,
1276224057688319181,
1157554847801674277,
1285864647944164425,
1342287204864975365,
1187303322871621153,
2156150264428829196,
1290505452088711183,
1865174823387900455,
1367534408286454398,
1406943077879826029,
1661364679418774140,
1614901669803470428,
1916915628553701944,
1871868686131389082,
1152921628222849698,
1161501162505049209,
1295955885219223587,
1155803627931061909,
1228437067132830836,
1413575062433616529,
1358427072417160766,
1577749985939986541,
1704978951009547905,
1759334073138453919,
1642025702311328801,
1719903633556293020,
1355182608106493593]

def segment1_12 : List Nat := [
1573544504976456352,
1279097546159042140,
1152921628222765289,
1176960275634723961,
1185736453994338461,
1450293453024175251,
1724216810448199804,
1441234434769614251,
1260505923589419677,
1353396621084395573,
1423596446050056867,
1165696834399640957,
1174730615743984681,
1154174950611118607,
1156711658703294582,
1227793854148689987,
1814982771919186969,
1455396531041800745,
1849294585471730343,
1162496058957415945,
1301936151226080339,
1621757094165397852,
1208447281364356479,
1645565691294802013,
1343775692152931739,
1531389976341080101,
1404116425171296778,
1701827712033200132,
1413369609455900998,
1403655796257047098,
1153048087307199600,
1370299846573024256,
1557271502488007753,
1334208059465180173,
1630370594337232951,
1239805509972864084,
1919965311788047484,
1212699142146969042,
1413107143534050498,
1622900436810105961,
1667608776407026695,
1290519497629803531,
1283528695515462675,
1892711489068980225,
1548165634970422275,
1476654561469098099,
1676812481251733620,
1674302707112469801,
1644074940106239230,
1681211618946895267,
1684434959440579698,
1760105292136190243,
1167824295333975067,
1901814582224669923,
1484007186101370236,
1184595400567482443,
1176821618033340545,
1789746902460626187,
1627463414333443341,
1549273807485042154,
1616146941072444999,
1731641252608742408,
1743200995337877713,
1194765660638575636,
1339839165732391974,
1625219296072309031,
1823104731595567538,
1873745499282599623,
1563315953058030610,
1174313726890066025,
1210910974151842319,
1269461447936617543,
1410927427669106883,
1187276378394289515,
1298530079772970879]

def segment1_13 : List Nat := [
1289155529975791731,
1365797058656967818,
1552722661752366154,
1285778917682418846,
1729388131402189827,
1568768384832676875,
1270411052525414616,
1563909146787674825,
1246380547025407566,
1544880194303919223,
1597832699396320432,
1803164627497940235,
1255392272260381873,
1634238670401049665,
1635440445745438781,
1239805329359842388,
1791824253761543292,
1582153938229056607,
1897281652202546477,
1798372779388955925,
1575275412679894020,
1586749239662240834,
1576421924147981756,
1200581283946043446,
1642945349713997931,
1922170137469826160,
1796384497409118459,
1222086344967894388,
1899877544529950795,
1758908694790847691,
1158874270250221839,
1875038574977065339,
1865096783410605074,
1877083588426025371,
1853555244268173637,
1472877906763610746,
1529219773553572520,
1235324480860602497,
1267801785722022077,
1208817513636310641,
1304543311237099613,
1279343420636314911,
1571962017395410989,
1237376330623905453,
1617497458701778110,
1181746708537824933,
1774023694514931721,
1616317652629224056,
1529228380709516882,
1449166221013535873,
1168065194596903039,
1234163335550744745,
1215049488789480641,
1247963355658317222,
1292617940836024395,
1497070042411797687,
1217800595588611527,
1271395082577299515,
1607051862601838881,
1262172286381033813,
1311718483738895715,
1155752767577612835,
1228437067132830836,
1207462879904665233,
1450722035671001439,
1220720356286111868,
1512177089308012765,
1188522760883818723,
1817321575096196461,
1162496058957415939,
1359349443486472275,
1302116468992803334,
1605576288790412636,
1196300671105903952,
2161362054516186275]

def segment1_14 : List Nat := [
1420263447386473923,
1381799266050565556,
1199463200791858863,
1175798569600434498,
1279204830631607455,
1467253325809622061,
1581345152933375515,
1425511953328351244,
1585750080960768449,
1879503227072418131,
1772685976585640039,
1153048535200385492,
1771160966112863232,
1235116722555572226,
1230656432427793525,
1774510012270937256,
1175756742008989776,
1298530080128893073,
1365797050068762739,
1557271433690940488,
1320706043799565333,
1555041875466947591,
1228360223602888706,
1199096045176716336,
1683358956203314317,
1746292148160343547,
1742926597567136458,
1628112242395354281,
1359097609859801149,
1203710502383196654,
1312963322700819585,
1166850709754225689,
1733546615611262194,
1550495102735486982,
1185866545310834720,
1803164202076654937,
1854552442118689861,
1584418670158114042,
1635218044294327818,
1906430433187408980,
1791824253761647971,
1913099718206553282,
1405347694533385309,
1579942556317644016,
1892711489069446426,
1181141804242033792,
1599991042772331675,
1257684420334575763,
1758909158733178140,
1317329445948757286,
1408851765166673949,
1590968134347749492,
1200581354441047188,
1222086751967169770,
1880960568277634162,
1152921628222765289,
1236445983996452985,
1959572829107267769,
1168869934870770829,
1161195499425905829,
1165809027870983203,
1155752768023180329,
1228437067132830836,
1207462879904665233,
1158790821491796319,
1257876706033720832,
1271199371008992487,
1371864092510439713,
1678091466925665919,
1247581944305219027,
1292846835761961035,
1397365697047429303,
1350530164951857670,
1279063157606845772,
1298678649187244077]

def segment1_15 : List Nat := [
1580919760045026491,
1425399204650104844,
1958460300708754881,
1231175953274816003,
1287601952069263445,
1476437550028587361,
1305512962069638162,
1244616239602820391,
1245728309488384463,
1720865032306246090,
1879202051070866543,
1962686734845535335,
1512839157652768907,
1166580411374096611,
1633292796241331291,
1199664331962846738,
1467125799124507970,
1171119838478749703,
1282542190063626113,
1880535586546122752,
1161208904117598441,
1311718483524910115,
1156428947894831651,
1817810069665943619,
1293751385791229292,
1502235586628472851,
1298530383391940859,
1296200094256726131,
1442449516133561464,
1568768071368418950,
1199095767138077703,
1746291777457392781,
1285778917682615405,
1228360680064754692,
1735141583732597828,
1372585310272166963,
1561875129699959976,
1279312699838277505,
1206110942273214681,
1247531395575034445,
1312942467389270138,
1443465262913547574,
1774509532306250957,
1572000227411915901,
1153057139917697394,
1561875200140711103,
1194701140476008636,
1153048087307294153,
1442449690097476608,
1437843831550675975,
1285778917682178264,
1548165415899827203,
1595731670757238899,
1415966850904606050,
1733747605294546126,
1248698956488642566,
1563909337963908104,
1558280925154215031,
1430047187118852152,
1428950972998114465,
1458156950386666670,
1455832984312990843,
1402734245597033551,
1450224189691925748,
1196088578266983436,
1527945175984641089,
1587578593573477714,
1448023695446838855,
1176565526266388995,
1201499052690135197,
1532427893453386821,
1252061265462105349,
1174915187137850635,
1686079780849934863,
1361789164244266502]

def segment1_16 : List Nat := [
1233158479499404311,
1198126851722112151,
1403861972897987828,
1152921628222662147,
1176782136579055737,
1201499052690135197,
1532427893453386821,
1250348311363311877,
1360341174714473551,
1253494182400700681,
1311718483539615799,
1155777053894659619,
1284732062474962036,
2166483543137952287,
1397365143606948969,
1343250531673471494,
1290447395942029349,
1404153454231838922,
1384000394858882052,
1219956618931773991,
1361237291011501326,
1153048087201582671,
1568484180356103431,
1290519375237915659,
1735141583732882451,
1372585310272166963,
1561875129699959976,
1563909146787675013,
1294055381480351310,
2168721935138561054,
1530354467103641027,
1333493770222723072,
1338759921924410445,
1302984064062551433,
1281341209703460173,
1241899719336291619,
1225412364517645709,
1434410044113457444,
1475353678633570184,
1530354673345999302,
1260388986581881288,
1258148201598386229,
1232100778568688871,
1253446676670097775,
1333143710152630327,
2168796963071647821,
1439435759415281091,
1625153207600761307,
1243522545275336115,
1459170990280988120,
1335698966336007174,
1203910325941955877,
1415278294724860276,
1298479559034212231,
1428796798520000627,
1773651373123212450,
1480683787366250821,
1746292233718506507,
1285778917682615405,
1628112321598530564,
1776190697297175618,
1472748031097216135,
1633735822386749801,
1403449499331241132,
1289155393455523049,
1320706043799565333,
1400747261657822316,
1865942858462205119,
1476654307413961957,
1733893007204679685,
1248699351790865416,
1250961240400180255,
1568484180356635814,
1478422274537815234,
1566204093927864645]

def segment1_17 : List Nat := [
1192336397128752217,
1465128974860887177,
1285778917682730111,
1892711704100414468,
1196976123500628995,
1870571242284684457,
1157670460708772935,
1163082354654328974,
1661695935792833942,
1644074940106226769,
1467529877061166282,
1176821853394856211,
1873745235727224077,
1542618774093809709,
1904290375293053970,
1894026028604079678,
1819882597715153083,
1282542081309023421,
1818891304999845888,
1418725151217818115,
1325585545473103303,
1519365739275958739,
1307208282609454414,
1154174950562614729,
1282898173663120502,
1332181607208486106,
1411178491630779467,
1478662691090657643,
1397812463690196297,
1358198209716083825,
1335724482357365869,
1343212882898567532,
1160952510424454158,
1573454095530161328,
1231756877060274192,
1774844737145342171,
1289155393455949986,
1334208059465180173,
1283528682422942739,
1764413875270309889,
1236645262919112759,
1331962036455808144,
1253181750155585597,
1163082677127100501,
1335814144432576595,
1343212882635130089,
1403582840837411854,
1401811772470553612,
1595581650825409682,
1529329725193034845,
1221647998358205573,
1768943828824525938,
1183491253306982426,
1599991223437784284,
1596585858019138695,
1167833088961898660,
1330831597040213287,
1256651705777682496,
2176409948921334928,
1423564267179136347,
1418924574984639748,
1248699386113818959,
1692328808551920671,
1593266373622242404,
1453633595906571334,
1167833088962038888,
1699282424824165552,
1600492211827652079,
1517351625070481729,
1430362396889214246,
1416770791501335703,
1164556005191067702,
1658754604776668742,
1426859800800636130,
1267179710210043372]

def segment1_18 : List Nat := [
1645347006592203086,
1567821423052198338,
1153274807819993480,
1250960950357480517,
1593266373622242404,
1221647942779518022,
1453633595906493554,
1561864332698324119,
1571806173234270249,
1545322938909160497,
1431210404924641393,
1485438591148835218,
1454727864426708395,
1658716651554615639,
1748565907972058391,
1757727786388614636,
1537254809711777261,
1415298942765458765,
1274651735452929153,
1169991437837678029,
1226205067228093601,
1427906748384080261,
1818891305171962117,
1418725151217818115,
1241440055890875847,
1266038260823660631,
1261066272438928647,
1338759922295441777,
1360404959311525257,
1200576886793058569,
1362399456702704701,
1161333980020171403,
1165993708350481443,
1155590317447183401,
1228437067132830836,
1258829766743687825,
1575313231205919173,
1244616252267493001,
1420263447411762639,
2176783931059415476,
1621730349429157211,
1333143709984635263,
1504377119706341453,
1614163633100863965,
1318961011622953337,
1479925273697801600,
1334205943114655068,
1273024797169838103,
1363759520340523279,
1183998422559007372,
1773997545680291845,
1366367873243090552,
1174313726452671997,
1818574859735668239,
1220720285850802691,
1300457152262241501,
1359085665919203853,
1549358314243169803,
1152921628222650878,
1191401148747247737,
1177863948612963505,
1612545399498759321,
1519119571279450351,
1548542396194755918,
1165584647706385747,
1396717469033610281,
1499176525481659514,
1154174950611118641,
1284952254663626870,
1282673845373767199,
1502218071960509658,
1216213916790971643,
1871321716638252290,
1218494329407203552,
1364752346928967851]

def segment1_19 : List Nat := [
1349097648628561126,
1347725528662377499,
1610644994464528427,
1452933457504189721,
1462710081972182191,
1511127025729966362,
1404008588193676312,
1463679801816582148,
1460898230764345793,
1246952880862446041,
1720865032284647968,
1342663320531216495,
1285895584116745732,
1528315718826792451,
1243459756072527193,
1451764868535948758,
1708055428584446193,
1564307256089208933,
1632925649551534421,
1338002962994515469,
1853942223348542032,
1367534408286454410,
1364158881432402541,
1661364688008708744,
1921509204938600028,
1892238258470544048,
1652853185331660800,
1421638040097744539,
1310086097818565270,
1152921628222960209,
1274801436671351929,
1426615250645940685,
1512423784849666605,
1385203752588801251,
1381546301352908031,
1270731076761904815,
1307208282609454563,
1165584648325142985,
1174447975876918313,
1154174950598561295,
1157021655484076150,
1159049184101339203,
1397812463725208064,
1450734321636172913,
1442844536069267580,
1241309052436399659,
1256624338311848023,
1370720718499781087,
1216336116078444795,
1506814798083595522,
1478560958117982226,
1757799314812433730,
1387193519498740025,
1493468078860030517,
1771658704124664453,
1467541556253920266,
1820172613311471623,
1719286019952495210,
1639661682531102361,
1864018821632145718,
1244616256749203115,
1213097864552719823,
1625150936613893600,
1890007907127710611,
1676034666368821710,
1867255114415690372,
1153053055638973102,
1365797058657072236,
1892711489069048906,
1669970632607075331,
1684434709132041683,
1257960530754578737,
1922169540425376818,
1929013092067986671,
1847621738133301712]

def segment1_20 : List Nat := [
1875005576894787713,
1871493729122438294,
1833603403480478971,
1824445569663681930,
1830102563754718603,
1899008629902558530,
1883213031073419918,
1464384873130390174,
1228657259245019796,
1303890002443547281,
1225281870908079391,
1271451353081952544,
1347973072726366438,
1535757347225356331,
1455380982492561057,
1566837256419987111,
1645944921085499984,
1334207882403644932,
1374857008637973518,
1320706009416807544,
1356745840228721686,
1513238247893025826,
1453633595906537797,
1323010495771849297,
1230656429089095685,
1157670460708768797,
1403432323734819867,
1196975917499642940,
1285778917682324828,
1199096078579868676,
1746292231599852685,
1377246116654388333,
1380487635695385686,
1773517762850863234,
1179021192031936595,
1249859129140591722,
1239792065082365071,
1890683216958498070,
1863834957333896478,
1336485311664133282,
1339838652074761267,
1597832660447664423,
1584418548043375770,
1694828417486820654,
1908563167542912375,
1473963838991111233,
1467368974748722685,
1221647998358205573,
1886087165703273675,
1856721134158318696,
1579942843897894191,
1628112141222036547,
1899876991699576010,
1595582312377349583,
1185866545476534419,
1692863537150729351,
1237456876343828541,
1589051771528347848,
1598837255556836628,
1182282503741951357,
1200502036184086564,
1505918861408796177,
1823104731592317360,
1849364933572697654,
1298730636393685624,
1383863056827678835,
1325208548209267833,
1365797058656752663,
1194766181887829066,
1870571048994495559,
1884043145914653827,
1403432248788696311,
1868041070375425076,
1529329695274005564,
1214944593891619882]

def segment1_21 : List Nat := [
1192335984709741754,
1897281025041966217,
1771160966113299597,
1235116722555572226,
1729388098093612149,
1241962707157550248,
1372585310272166963,
1865943200213636398,
1326336695563602973,
1163082096088070274,
1773518467360871451,
1761008102652785704,
1179020632647554193,
1674909662665379085,
1447972854969941098,
1515506703703038052,
1359098258510656672,
1280028853535168402,
1657625289500876880,
1203751941371775227,
1965903901644488060,
1910243839399584181,
1856198449119738534,
1570693259104764564,
1421628044605841467,
1440679532775526034,
1591577186015573608,
1298517120552354437,
1442449434402095219,
1347740861485732897,
1255391829174648071,
1732890253733704947,
1784889468297719041,
1415816106042493959,
1285778917682314446,
1246380260400892931,
1173533226665503937,
1529330021654099069,
1405641307280709795,
1782934017093638332,
1161110145610598609,
1350247181382727012,
1257684419948642330,
1183512381402414214,
1469746043393056012,
1250961227536176290,
1401812075353349286,
1221647878293058706,
1886086912273583218,
1465128974861059174,
1235116727076541567,
1628112443952874770,
1471900854310167618,
1461720761675443644,
1202906497603108928,
1630370602552831026,
1345514878953139284,
1163082244147038244,
1636209012043834522,
1292823827511887222,
1298517620332537407,
1442449434402095219,
1352243365895681132,
1437843487859061795,
1283528366844257789,
1433345420145317889,
1435734676097995400,
1183512381402384440,
1762170812819479820,
1732890187803448528,
1250961154605956273,
1743545580607118502,
1403432551658331267,
1908563668148251660,
1886086912273627461]

def segment1_22 : List Nat := [
1667608745338178664,
1897281025042138214,
1235117198544485395,
1523660819322782787,
1201525663270666711,
1782934693726043402,
1758905254941346001,
1699202869560280340,
1674302707135559012,
1688908626240445641,
1219757973370753261,
1906430742223727700,
1353371996480777274,
1849873490740093183,
1901814984009065497,
1152921628222653138,
1168869934996025465,
1960347537920507045,
1156428947894831241,
1223891689422262339,
1252061265462105341,
1727411053997323531,
1820867384124174558,
1544913933426626060,
1162024445666795785,
1216248084316655699,
1293929623165659394,
1219645410945179165,
2185755621635238158,
1171110747014578498,
1961324551692440742,
1740108292777189508,
2188001637733277009,
1632669103019108463,
1963718645917629539,
1880314024781556634,
1153643476421327496,
1899803960957040537,
1849874053513978155,
1282656734611722598,
1167739638015605760,
1176733651708173481,
1153147033546253469,
1192522651601503353,
1157554847801673901,
1222869376918737993,
1264523139683004539,
1531799345783256169,
1342674513209813511,
1501428325295345185,
1250314052551316679,
1299510725046279247,
1246977247908226190,
1272292382708166184,
1185648514537168143,
1183325439744041107,
1382854981040775413,
1220719924771757280,
1360341174783824093,
1187917916387088649,
1261066272166352237,
1175517623001534833,
1306050805935128735,
1280171439905959259,
1524833587271087477,
1314281696465597766,
1252293230128631895,
1340246562616533046,
1509874753168568967,
1475649348671233505,
1326744573780054503,
1166957106219498137,
1549578481951638619,
1757962039880377452,
1228549407875988793]

def segment1_23 : List Nat := [
1213125844048862865,
1581901760564503012,
1247578523097403571,
1597749878478402985,
1435993395946569136,
1533521286791408050,
1242303062527311239,
2191352531193608218,
1651767291505307274,
1639970317415435860,
1432250696952379702,
1876477828063187868,
1153643469947396760,
1870540474069643163,
1847622225769376102,
1282656539274598747,
1289380922194395136,
1169991437837677765,
1178985451530245281,
1405542255805516949,
1155297630967888001,
1264523139688170612,
1377222095954801769,
1187917916275006692,
1317545948166124909,
1371751909459852573,
1623865537512699519,
1600265720178343343,
1521309908915966473,
1158028853708344471,
1297633853813361737,
1342648161423857015,
1250319904446356001,
1686673972997966927,
1410927427302039053,
1562910730709411179,
1180125638693087779,
1404004097805387930,
1183702478664786948,
1384462326500159733,
1335778517852483111,
1316770825667431717,
1203997240259261461,
1239974592907385198,
1324160597981648202,
1968525405966178627,
1658518106568599988,
1540551153546617260,
1305386865328718256,
1422395598682769436,
1479895897441895059,
2193297296817540481,
1681022853155870356,
1642222117333965396,
1432250700173605276,
1282656519739504541,
1222869376476119040,
1154174950128562299,
1473918533209524342,
1503327278195749091,
1257970405903233246,
1844883135164605671,
1515808397713665089,
1637712053670429272,
1415623888907526240,
1557271433690742899,
1352243365895681132,
1852314929670042659,
1550495102735487702,
1285778917682418846,
1746292023167618051,
1280231889099162848,
1408814257120867426,
1274905967660859596,
1742926597531904182]

def segment1_24 : List Nat := [
1558281036722375938,
1597832660489957508,
1701549244430011515,
1667609137444320523,
1566629287138280550,
1665465963766652035,
1250961227536403574,
1248680409990397020,
1590968134347895839,
1219412667584795743,
1663057704594580645,
1669970665287254042,
1183491709663131730,
1699203288109876715,
1232078001160024117,
1516745584810210476,
1589051771528586518,
1353371618379148507,
1257684471492515894,
1175564104152131965,
1203710409017306347,
1924572299919613161,
1927002530401025553,
1862450291169414595,
1146354983870843]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20 ++ segment1_21 ++ segment1_22 ++ segment1_23 ++ segment1_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 10 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
1152921628331817687,
1390725204836231289,
1222869376568611029,
1154174950128562299,
1473918533209524342,
1503327278195749091,
1330201426282991838,
1549551789627470459,
1295487689160752236,
1949250610590217687,
1174545879415556373,
1297337153638896143,
1423523462440291703,
1286345821525277053,
1352779928695742979,
1187268245700337263,
1557158331134682636,
1189340733062093269,
1351112061102461288,
1622055999138569563,
1649506253041203583,
1281581328479224893,
1657800021983309091,
1482908087631524266,
1513525179231481257,
1225490643497118073,
1340952315854752036,
1576965061830020343,
1439208239976759579,
1181096560944409026,
1318665415023726735,
1527085853994867066,
1572408635803418704,
1458789568350615213,
1173865409689460400,
1479861594621414952,
1327436299816432004,
1305354583003066395,
1337890215857019175,
1644833379717569882,
1274651735452929257,
1217415671142512077,
1222869376761500731,
1154174950128562299,
1473918533209524342,
1503327278195749091,
1166745821300977886,
1200577318596183131,
1273759075123972157,
1239974413589485959,
1303894399658480970,
1774843926657786143,
1174432728535352771,
1420257962297921039,
1357926556249051595,
1245815040963228170,
1443441211619703240,
1289155393455629732,
1298409009896869890,
1271249980797086782,
1408814497743158690,
1413106878401070156,
1409845543188884537,
1595581897836340408,
1403213628354026622,
1248680269016429628,
1590968317127193746,
1529771810394426521,
1221647637562071203,
1696845863237006469,
1566204048810716248,
1251032374814579819,
1449143478247322673,
1588811103115639900,
1701456245913136347]

def segment2_1 : List Nat := [
1643149128579378430,
1694666780591960513,
1631751579806122328,
1697915833190675627,
1157745068846047312,
1570765873071090824,
1456979750119814184,
2197933663262700040,
1178817326295290181,
1289328039369398421,
1155306345542574277,
1284732062474962036,
1222869376920887839,
1264523139683004539,
1531799345783256169,
1174915427090262535,
1158770139316991503,
1268976149311003136,
1181225272727431363,
1255985416246604809,
1521388855636452892,
1180104761791261847,
1198226910224809114,
1626086799941094669,
1314175086721757417,
1360377422162268247,
1254499179857015014,
1734686489249722701,
1288162534335040846,
1331208562945418445,
1405252827307051365,
1264523139693475969,
1239063169705646185,
1276224057690608753,
1156896364845601317,
1601592623220441155,
1531789029296742923,
1269466947652770311,
1299510725415645379,
1246977247908226190,
1476075803375660584,
1429155469433143657,
1561982794142351691,
1529326601468455244,
1513238192021569651,
1476202212338503721,
1415718400081398935,
1283528392704298377,
1291475501617108993,
1523560390107198562,
1183491253306887453,
1599990933244376284,
1412521936384466055,
1201525513836000316,
1590968342794174830,
1477787958651526482,
1883753737119674543,
1289155393455920585,
1298409009896869890,
1271249980797086782,
1746291767646797218,
1635357556712327704,
1737297005824718082,
1884957116929782262,
1289155393455860046,
1338710563875140716,
1285778917682217999,
1293766877237085408,
1280232110432560227,
1575274785548701172,
1582153738408233987,
1665465536093885144,
1659666019283052169,
1586749557227676738,
1331961929152928912]

def segment2_2 : List Nat := [
1339838886558641397,
1528209164983409741,
1584418653335462937,
1928264828484019347,
1289155393455734424,
1280231889099162848,
1293766871804399618,
1520144448101655651,
1257684420162562125,
1926638007011159275,
1892711489069473215,
1898529657335737702,
1823040405807645064,
1975183125133218235,
1289155393455837700,
1329711091379549304,
1356745831640884246,
1298409068988384290,
1283528214236490814,
1271249980797081601,
1529687249146684614,
1517982809188538531,
1449143826154347663,
1886086912273395971,
1454095582263467475,
1377315894997519645,
1746291834328603975,
1764413875270751341,
1742205214690639877,
1737633544075248808,
1230655953468210262,
1447152125199529434,
1865943200213636398,
1380488013926255645,
1157670447935023128,
1901814530542937113,
1774509801528138957,
1179020634816540763,
1458157437923757325,
1412081076850539790,
1870570785934972014,
1403213477064430951,
1678885668372173876,
1165610350114463824,
1929013079183471858,
1631521403509581860,
1639744667071719485,
1641838501570432239,
1849529900888794609,
1875005576895374354,
1831142743344816315,
1644494360902464068,
1672080238839857267,
1734689167019463986,
1298409479390891126,
1668171644960744868,
1285778917682523373,
1246380479471488003,
1659666019283049708,
1403427941011973186,
1746292244562930700,
1762170813153854771,
1293766877237531856,
1529687109519123555,
1412085432379054243,
1785907651009359021,
1888525577723865315,
1274803822473102412,
1742926597531904182,
1854552431323548930,
1881561356830052597,
1827827729704213593,
1857946644634000665,
1823040405889433989,
1822060737802621371]

def segment2_3 : List Nat := [
1274651735452929460,
1481940914855375309,
1154174950277593367,
1263395002115129462,
1238851849563507837,
1229556369325050993,
1679221691891415289,
1200567916855699927,
1429522564587271229,
1417610290023107908,
1162022236979948203,
1325758331324343379,
1359237372687135187,
1244695573850835462,
1227269658429793730,
1401113692068801561,
1511235919562513437,
1541877335311266075,
1310792126730134195,
1415502979333632246,
1477433768019120149,
1536237732273239515,
1247581944305415841,
2200744266841741387,
1580382213123361386,
1695231717442506417,
1529688005443795548,
1442449434402095219,
1285778917682420874,
1293766877237085408,
1280232220184912995,
1639688956395573842,
1454095582263095798,
1228360662782311630,
1568768174281974852,
1250961113223632030,
1740841456223999045,
1550495405554539620,
1742926597531626689,
1192611715252001923,
1437843844813301084,
1558280932526754913,
1428950974025947276,
1543802311192630505,
1458157328218207272,
1560547028142247035,
2201292993526307153,
1374856827282919018,
1320706009416807544,
1298409051793810454,
1318460750883347783,
1428796673126197272,
1454095582263260200,
1291475643469470771,
1285778917682168908,
1523560390107198562,
1524553486471346827,
1449143224835051765,
1635300814231092642,
1253182029781451096,
1582398504413029696,
1235117003330892933,
1241962369246420096,
1312942444914084967,
1585429108551066649,
1458156952458981666,
1201525663266512955,
1631751636341392724,
1694666744292406443,
1180299862864878681,
1697915856758443074,
1929012900797022408,
1901814994803109140,
1895153047131221241,
1827827755465633139]

def segment2_4 : List Nat := [
1905220164393803270,
1824474156079082197,
2202751244553505981,
1288162534335041028,
1168869934933075149,
1177863948600360101,
1222869376505502873,
1154174950128562299,
1375965241314216054,
1239974413595192649,
1323287696344601930,
1266223057646796163,
1721930981848519943,
1624263647510488443,
1540702146105264559,
1226205321918611888,
1513809096347797893,
1380785571088420217,
1725135294863719481,
1716444730154586379,
1174479980415210659,
1284732062927009295,
1601592623245689375,
1250319904446355979,
1686673972997966927,
1175726837334121997,
1186268912343627935,
1171158136035586195,
1485218247524507814,
1306053814390062086,
1384152369302891867,
1318724602904613415,
1479867942756765056,
1334220062302760284,
1272538660957471767,
1576967145079978255,
1360331722637503771,
1329728590112149734,
1173868201437981307,
1364169947413261929,
1806605776004023944,
1152921628667162204,
1390725204729294969,
1154174950229364949,
1229562966986198134,
1405702547161874681,
1263491971732797569,
1375965241301610621,
1385113523049630025,
1380833310954262783,
1571101443588787257,
1540760120589761595,
1657756948817430960,
1209319076766669226,
1304259699267593305,
1319982471031619871,
1336811125812145823,
1239982077671204166,
1722216939854602570,
1314281696529591675,
1340347654335520855,
1286346042747543175,
1352779928695742979,
1187268245593458287,
1268041539229321740,
1349098718852342385,
1214466956150783003,
1351087731184406922,
1480150841445073245,
1379647557673735553,
1400647042778526146,
1305229495421133853,
1811817585230173479,
1526767738652154086,
1591548934878482512]

def segment2_5 : List Nat := [
1355137722474675845,
1285677912507304612,
1629981261583393792,
1731313667317212160,
1515141867677197312,
1400301143404880896,
1287712296255661056,
1634335326558131200,
1632084943330569216,
1733788670461963264,
1736041497940946944,
1517304606392807424,
1519495989773956096,
1402463884066649088,
1404655348072806400,
1359998589895145472,
1346172318044093440,
1641468159137119232,
1666017883286227968,
1693043725551881216,
1679770714312887296,
1690793198122257408,
1663766885555589120,
1639215610172362752,
1677520074138275840,
1765007805264777216,
1767261142771473408,
1589459687602823168,
1549148274336346112,
1524153575792062464,
1591710517623926784,
1551399382662337536,
1526403974374708224,
1564934063710098432,
1409534893814797312,
1474522401417606144,
1434332866641802240,
1450091554769875968,
1476775482207328256,
1436587293903771648,
1411785357786699776,
1280060567317993472,
1641467969941799304,
1411785378726489824,
1666017896910000044,
1591710513675835107,
1636311212957662863,
1643239061209816141,
1415480841175750081,
1669970637365681518,
1478422339276643435,
1827425094084278354,
1551399197782049102,
1359998234332069806,
1346171867024782409,
1765008046116273894,
1555041916483569298,
1290365316079141808,
1526912825717758446,
1203710183305421835,
1552723211648539738,
1558281172244688001,
1173503636567947339,
1762170818027206805,
1775644731861115929,
1770006381920296141,
1153280960863724746,
1152982777855294039,
1152989590669572695,
1153288443034679895,
1153045357644823127,
1526403968363994033,
1215665136153325645,
1215665135926838376,
1222641537230025816]

def segment2_6 : List Nat := [
1528666409645572210,
1528666409670730822,
1279746872785687659,
1279746872464821622,
1279746872571793484,
1291322530888134023,
1297858027912613950,
1297858027906117643,
1200125738384866311,
1193150436310195341,
1193150436524087359,
1635850101728104585,
1666017896910235574,
1346171862687094499,
1476775143781090338,
1669970452805881581,
1201592982477129979,
1350246941666096278,
1353371301812929941,
1481754657286298759,
1152985198068225246,
1153400597683557012,
1152987398434902676,
1153525944333816468,
1153438203911399351,
1153451395355430638,
1153354637204967150,
1153178499516788664,
1474522481642839993,
1476775271231526628,
1690793212410990309,
1682021313164052411,
1765008033457852350,
1771867974332352146,
1450091197989502912,
1212698901406398403,
1661309798876218473,
1697915843929152713,
1157745068846047312,
1428797247636991112,
1455833151986584699,
2239515551758590035,
2244145264704094463,
1406183263920193766,
1441087009844046012,
1442449577150244806,
1152969826269130696,
1152942339674840009,
1153114964222020554,
1153517386500976587,
1153118264705960908,
1352243357307551693,
2251839590485896848,
2253026351065858601,
2254173851438022798,
1771867981010174502,
1765008119041658607,
1313873514249276499,
2255783294921560089,
1258505]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2 ++ segment2_3 ++ segment2_4 ++ segment2_5 ++ segment2_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → False :=
  checkLast_sound boundary2 10 segment2 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked2 a (checked1 a (checked0 a ha))
end PEqualNP.Outside.L_meta_138947.Certificate

namespace PEqualNP.Outside.L_meta_138947.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_138947.Certificate

def row (j : Fin 6) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[9,18,36,56,71,128] : Array Nat).getD j.val 0).testBit v.val)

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
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 2)) else ((selected C (row 0) 2 true) && (bare C 2 true 2)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 2)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 2)) else ((selected C (row 0) 0 false) && (bare C 0 false 2)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 2)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 104 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 106 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 107 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 110 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 112 then (selected C (row 1) 2 true) else (if n < 113 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 116 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 118 then (reach C (row 1) 0) else (if n < 119 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 122 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 124 then (selected C (row 1) 0 true) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 2)) else ((selected C (row 1) 2 true) && (bare C 2 true 2)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 2)) else ((selected C (row 1) 0 false) && (bare C 0 false 2)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 3)) else ((selected C (row 1) 2 true) && (bare C 2 true 3))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 3)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 3)) else ((selected C (row 1) 0 false) && (bare C 0 false 3)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 3)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 149 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 153 then (if n < 151 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 152 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 154 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 155 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 158 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 160 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 161 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 2 true) else (if n < 164 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 166 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 167 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then (reach C (row 2) 0) else (if n < 170 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 172 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 173 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 177 then (if n < 175 then (selected C (row 2) 0 true) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 0)) else ((selected C (row 2) 2 true) && (bare C 2 true 0)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 0)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 0)) else ((selected C (row 2) 0 false) && (bare C 0 false 0)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 0)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 194 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 196 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 197 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4))))) else (if n < 201 then (if n < 199 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 200 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 202 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 203 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 206 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 208 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 209 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7))))) else (if n < 213 then (if n < 211 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 212 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 214 then (selected C (row 3) 2 true) else (if n < 215 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 218 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 220 then (reach C (row 3) 0) else (if n < 221 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 224 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 226 then (selected C (row 3) 0 true) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 1)) else ((selected C (row 3) 2 true) && (bare C 2 true 1))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 1)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 1)) else ((selected C (row 3) 0 false) && (bare C 0 false 1)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 1)) else (if n < 239 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 242 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 244 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 245 then ((selected C (row 3) 2 false) && (bare C 2 false 6)) else ((selected C (row 3) 2 true) && (bare C 2 true 6))))) else (if n < 249 then (if n < 247 then ((selected C (row 3) 1 false) && (bare C 1 false 6)) else (if n < 248 then ((selected C (row 3) 1 true) && (bare C 1 true 6)) else ((selected C (row 3) 0 false) && (bare C 0 false 6)))) else (if n < 250 then ((selected C (row 3) 0 true) && (bare C 0 true 6)) else (if n < 251 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 254 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 256 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 257 then (reach C (row 4) 2) else (selected C (row 4) 2 false)))) else (if n < 261 then (if n < 259 then (selected C (row 4) 2 true) else (if n < 260 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 262 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 263 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then (reach C (row 4) 0) else (if n < 266 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 268 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 269 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false)))) else (if n < 273 then (if n < 271 then (selected C (row 4) 0 true) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 275 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 278 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else ((selected C (row 4) 2 true) && (bare C 2 true 4)))) else (if n < 280 then ((selected C (row 4) 1 false) && (bare C 1 false 4)) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))))) else (if n < 285 then (if n < 283 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 284 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 286 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 287 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5)))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 290 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 292 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 293 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7))))) else (if n < 297 then (if n < 295 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 296 then (reach C (row 5) 2) else (selected C (row 5) 2 false))) else (if n < 298 then (selected C (row 5) 2 true) else (if n < 299 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 302 then (selected C (row 5) 1 false) else (selected C (row 5) 1 true))) else (if n < 304 then (reach C (row 5) 0) else (if n < 305 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else ((selected C (row 5) 1 true) && (wire C 1 0 true))))) else (if n < 309 then (if n < 307 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else (if n < 308 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (selected C (row 5) 0 false))) else (if n < 310 then (selected C (row 5) 0 true) else (if n < 311 then ((selected C (row 5) 2 false) && (bare C 2 false 0)) else ((selected C (row 5) 2 true) && (bare C 2 true 0)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((selected C (row 5) 1 false) && (bare C 1 false 0)) else (if n < 314 then ((selected C (row 5) 1 true) && (bare C 1 true 0)) else ((selected C (row 5) 0 false) && (bare C 0 false 0)))) else (if n < 316 then ((selected C (row 5) 0 true) && (bare C 0 true 0)) else (if n < 317 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else ((selected C (row 5) 2 true) && (bare C 2 true 1))))) else (if n < 321 then (if n < 319 then ((selected C (row 5) 1 false) && (bare C 1 false 1)) else (if n < 320 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else ((selected C (row 5) 0 false) && (bare C 0 false 1)))) else (if n < 322 then ((selected C (row 5) 0 true) && (bare C 0 true 1)) else (if n < 323 then ((selected C (row 5) 2 false) && (bare C 2 false 2)) else ((selected C (row 5) 2 true) && (bare C 2 true 2)))))) else (if n < 330 then (if n < 327 then (if n < 325 then ((selected C (row 5) 1 false) && (bare C 1 false 2)) else (if n < 326 then ((selected C (row 5) 1 true) && (bare C 1 true 2)) else ((selected C (row 5) 0 false) && (bare C 0 false 2)))) else (if n < 328 then ((selected C (row 5) 0 true) && (bare C 0 true 2)) else (if n < 329 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else ((selected C (row 5) 2 true) && (bare C 2 true 3))))) else (if n < 333 then (if n < 331 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else (if n < 332 then ((selected C (row 5) 1 true) && (bare C 1 true 3)) else ((selected C (row 5) 0 false) && (bare C 0 false 3)))) else (if n < 334 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else (if n < 335 then ((selected C (row 5) 2 false) && (bare C 2 false 4)) else ((selected C (row 5) 2 true) && (bare C 2 true 4)))))))
def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 344 then (if n < 340 then (if n < 338 then (if n < 337 then ((selected C (row 5) 1 false) && (bare C 1 false 4)) else ((selected C (row 5) 1 true) && (bare C 1 true 4))) else (if n < 339 then ((selected C (row 5) 0 false) && (bare C 0 false 4)) else ((selected C (row 5) 0 true) && (bare C 0 true 4)))) else (if n < 342 then (if n < 341 then ((selected C (row 5) 2 false) && (bare C 2 false 5)) else ((selected C (row 5) 2 true) && (bare C 2 true 5))) else (if n < 343 then ((selected C (row 5) 1 false) && (bare C 1 false 5)) else ((selected C (row 5) 1 true) && (bare C 1 true 5))))) else (if n < 348 then (if n < 346 then (if n < 345 then ((selected C (row 5) 0 false) && (bare C 0 false 5)) else ((selected C (row 5) 0 true) && (bare C 0 true 5))) else (if n < 347 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else ((selected C (row 5) 2 true) && (bare C 2 true 6)))) else (if n < 350 then (if n < 349 then ((selected C (row 5) 1 false) && (bare C 1 false 6)) else ((selected C (row 5) 1 true) && (bare C 1 true 6))) else (if n < 351 then ((selected C (row 5) 0 false) && (bare C 0 false 6)) else ((selected C (row 5) 0 true) && (bare C 0 true 6))))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else part14 C n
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
    toClause (andRight (selected C (row 0) 1 false) (wire C 1 0 false))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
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
    toClause (fact16 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 1))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (fact18 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 2))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 2)),
    toClause (fact18 C (row 0) 2 h.1 (h.2 0).1 ((h.2 0).2 2 (by decide))),
    toClause (fact15 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact16 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact17 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact18 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide)))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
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
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact18 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact23 C (row 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact25 C (row 1)),
    toClause (fact13 C (row 1)),
    toClause (fact14 C (row 1)),
    toClause (fact26 C (row 1))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 1)),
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
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact18 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact15 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 2))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 1) 2 h.1 (h.2 1).1 ((h.2 1).2 2 (by decide))),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 1) 3 h.1 (h.2 1).1 ((h.2 1).2 3 (by decide))),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact16 C (row 1) 4 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact17 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact30 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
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
    toClause (fact18 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide)))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact18 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 2))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 2)),
    toClause (fact6 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 0 false))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact11 C (row 2)),
    toClause (fact24 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (fact13 C (row 2)),
    toClause (fact14 C (row 2)),
    toClause (fact26 C (row 2)),
    toClause (fact27 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 0))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (fact18 C (row 2) 0 h.1 (h.2 2).1 ((h.2 2).2 0 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact18 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact15 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 3))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 4))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (fact18 C (row 2) 4 h.1 (h.2 2).1 ((h.2 2).2 4 (by decide))),
    toClause (fact15 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact16 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact17 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact30 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 6))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (fact18 C (row 2) 6 h.1 (h.2 2).1 ((h.2 2).2 6 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3)),
    toClause (fact5 C (row 3)),
    toClause (fact6 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact22 C (row 3)),
    toClause (fact23 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 3)),
    toClause (fact10 C (row 3))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact11 C (row 3)),
    toClause (fact24 C (row 3)),
    toClause (fact12 C (row 3)),
    toClause (fact25 C (row 3)),
    toClause (fact13 C (row 3)),
    toClause (fact14 C (row 3)),
    toClause (fact27 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact18 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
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
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 1))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 3) 1 h.1 (h.2 3).1 ((h.2 3).2 1 (by decide))),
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
    toClause (fact18 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (fact28 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 4 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact16 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact17 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact30 C (row 3) 5 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (fact7 C (row 4))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact8 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (andLeft (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact25 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (fact14 C (row 4)),
    toClause (fact26 C (row 4)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 1 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact30 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact16 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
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
    toClause (fact18 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (fact15 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 6 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact17 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact30 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (fact18 C (row 4) 7 h.1 (h.2 4).1 ((h.2 4).2 7 (by decide))),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (fact20 C (row 5)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact22 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (andLeft (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 0 false))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (fact9 C (row 5)),
    toClause (fact14 C (row 5)),
    toClause (fact26 C (row 5)),
    toClause (fact27 C (row 5)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 0)),
    toClause (andIntro (selected C (row 5) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 0))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 0)),
    toClause (andIntro (selected C (row 5) 0 true) (bare C 0 true 0)),
    toClause (fact18 C (row 5) 0 h.1 (h.2 5).1 ((h.2 5).2 0 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 1))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (fact18 C (row 5) 1 h.1 (h.2 5).1 ((h.2 5).2 1 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 2)),
    toClause (andIntro (selected C (row 5) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 2))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 5) 2 h.1 (h.2 5).1 ((h.2 5).2 2 (by decide))),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andIntro (selected C (row 5) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 3)),
    toClause (fact18 C (row 5) 3 h.1 (h.2 5).1 ((h.2 5).2 3 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 4))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (fact18 C (row 5) 4 h.1 (h.2 5).1 ((h.2 5).2 4 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 5))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 5)),
    toClause (fact18 C (row 5) 5 h.1 (h.2 5).1 ((h.2 5).2 5 (by decide))),
    toClause (fact15 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact16 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact29 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact17 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact30 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc, satBlock26 C h hc, satBlock27 C h hc, satBlock28 C h hc, satBlock29 C h hc, satBlock30 C h hc, satBlock31 C h hc, satBlock32 C h hc, satBlock33 C h hc, satBlock34 C h hc, satBlock35 C h hc, satBlock36 C h hc, satBlock37 C h hc, satBlock38 C h hc, satBlock39 C h hc, satBlock40 C h hc⟩
end PEqualNP.Outside.L_meta_138947.Graph

namespace PEqualNP.Outside.L_meta_138947.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_138947.Graph

theorem PEqualNP.Outside.L_meta_138947 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138947.Graph.ruleOut C small sep
