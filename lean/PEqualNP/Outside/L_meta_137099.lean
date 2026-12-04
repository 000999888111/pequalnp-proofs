import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137099.Graph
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

end PEqualNP.Outside.L_meta_137099.Graph

namespace PEqualNP.Outside.L_meta_137099.Graph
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
end PEqualNP.Outside.L_meta_137099.Graph

namespace PEqualNP.Outside.L_meta_137099.Certificate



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

end PEqualNP.Outside.L_meta_137099.Certificate

namespace PEqualNP.Outside.L_meta_137099.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [121], [125,118], [125,104], [124,119,105], [127,120], [123,112,124,126], [122,113], [122,125], [123,128,130], [122,129], [131], [134,129,99]]
def block1 : List (List Nat) := [[138,119,103], [132,111], [132,135], [132,139], [133,142,144], [145], [119,67], [129,35], [143,3], [147,118], [147,68], [149,120], [151,128], [151,36], [153,130], [155,142]]
def block2 : List (List Nat) := [[157,144], [146,148,150,152,154,156], [119,71], [129,39], [143,7], [159,72], [161,120], [163,128], [163,40], [165,130], [167,142], [169,144], [158,160,162,164,166,168], [119,75], [129,43], [143,11]]
def block3 : List (List Nat) := [[119,77], [129,45], [143,13], [171,118], [171,78], [173,120], [175,128], [175,46], [177,130], [179,142], [181,144], [170,172,174,176,178,180], [183,118], [183,80], [185,120], [187,128]]
def block4 : List (List Nat) := [[187,48], [189,130], [191,142], [191,16], [193,144], [182,184,186,188,190,192], [195,114], [194,115], [195,196,198], [194,197], [194,199], [197,199], [203,196], [202,197,105], [205,108], [201,112,202,204]]
def block5 : List (List Nat) := [[200,113], [200,203], [201,206,208], [200,209], [207,209], [213,98], [215,100], [217,102], [219,106], [218,199,107], [211,110,212,214,216,218], [210,219], [211,220,222], [210,221], [210,223], [221,223]]
def block6 : List (List Nat) := [[225,66], [227,198], [227,82], [229,206], [229,34], [231,208], [231,50], [233,220], [233,2], [235,222], [235,18], [224,226,228,230,232,234], [197,69], [199,85], [207,37], [209,53]]
def block7 : List (List Nat) := [[221,5], [237,196], [237,70], [239,198], [239,86], [241,206], [241,38], [243,208], [243,54], [245,220], [245,6], [247,222], [247,22], [236,238,240,242,244,246], [199,89], [209,57]]
def block8 : List (List Nat) := [[221,9], [199,91], [209,59], [221,11], [223,27], [199,93], [221,13], [223,29], [261,196], [261,80], [263,198], [263,96], [265,206], [265,48], [267,208], [267,64]]
def block9 : List (List Nat) := [[269,220], [269,16], [271,222], [271,32], [260,262,264,266,268,270], [273,114], [272,115], [273,274,276], [272,275], [272,277], [275,277], [281,274], [281,104], [283,276], [283,108], [282,277,109]]
def block10 : List (List Nat) := [[279,112,280,282], [278,283], [279,284,286], [278,285], [278,287], [285,287], [291,98], [293,286], [293,100], [295,274], [295,102], [297,276], [297,106], [296,277,107], [289,110,290,292,294,296], [288,297]]
def block11 : List (List Nat) := [[289,298,300], [288,299], [288,301], [299,301], [303,274], [303,66], [305,276], [305,82], [304,277,83], [307,284], [307,34], [309,286], [309,50], [308,287,51], [311,298], [311,2]]
def block12 : List (List Nat) := [[313,300], [313,18], [302,304,306,308,310,312], [315,68], [317,84], [319,284], [321,52], [323,4], [325,300], [314,316,318,320,322,324], [277,87], [285,39], [287,55], [299,7], [301,23], [275,73]]
def block13 : List (List Nat) := [[277,89], [285,41], [277,91], [287,59], [301,27], [285,45], [287,61], [301,29], [327,274], [327,78], [329,276], [329,94], [331,284], [331,46], [333,286], [333,62]]
def block14 : List (List Nat) := [[335,298], [335,14], [337,300], [337,30], [326,328,330,332,334,336], [351,114], [350,115], [351,352,354], [350,353], [350,355], [353,355], [359,104], [358,353,105], [361,354], [360,355,109], [357,112,358,360]]
def block15 : List (List Nat) := [[356,113], [356,359], [356,361], [357,362,364], [356,363], [356,365], [363,365], [377,379], [381,352], [381,66], [383,354], [383,82], [385,362], [385,34], [387,364], [387,50]]
def block16 : List (List Nat) := [[389,376], [389,2], [391,378], [391,18], [380,382,384,386,388,390], [353,69], [355,85], [363,37], [365,53], [379,21], [393,70], [395,354], [395,86], [397,362], [397,38], [399,364]]
def block17 : List (List Nat) := [[399,54], [401,376], [401,6], [403,378], [403,22], [392,394,396,398,400,402], [405,352], [405,72], [407,88], [409,362], [411,364], [411,56], [413,8], [415,378], [415,24], [404,406,408,410,412,414]]
def block18 : List (List Nat) := [[417,74], [419,90], [421,42], [423,58], [425,10], [427,378], [416,418,420,422,424,426], [429,352], [429,76], [431,354], [431,92], [433,362], [433,44], [435,364], [435,60], [437,376]]
def block19 : List (List Nat) := [[437,12], [439,378], [439,28], [428,430,432,434,436,438], [353,79], [355,95], [363,47], [365,63], [377,15], [379,31], [441,352], [443,96], [445,362], [445,48], [447,364], [447,64]]
def block20 : List (List Nat) := [[449,376], [449,16], [451,32], [440,442,444,446,448,450], [453,114], [452,115], [453,454,456], [452,455], [452,457], [455,457], [461,454], [461,104], [460,455,105], [463,456], [463,108], [462,457,109]]
def block21 : List (List Nat) := [[459,112,460,462], [458,113], [458,461], [458,463], [459,464,466], [458,465], [458,467], [465,467], [471,464], [471,98], [470,465,99], [473,466], [472,467,101], [475,102], [477,456], [476,457,107]]
def block22 : List (List Nat) := [[469,110,470,472,474,476], [468,471], [468,473], [468,477], [469,478,480], [468,479], [468,481], [457,83], [465,35], [467,51], [479,3], [481,19], [483,454], [483,68], [482,455,69], [485,456]]
def block23 : List (List Nat) := [[485,84], [487,464], [487,36], [489,466], [489,52], [488,467,53], [491,478], [493,480], [493,20], [482,484,486,488,490,492], [457,87], [465,39], [467,55], [479,7], [481,23], [507,74]]
def block24 : List (List Nat) := [[509,456], [511,464], [511,42], [513,466], [513,58], [515,478], [515,10], [517,480], [517,26], [506,508,510,512,514,516], [519,454], [519,76], [521,456], [521,92], [523,44], [525,466]]
def block25 : List (List Nat) := [[525,60], [527,478], [529,480], [529,28], [518,520,522,524,526,528], [455,79], [457,95], [465,47], [467,63], [479,15], [481,31], [531,454], [533,96], [535,464], [535,48], [537,466]]
def block26 : List (List Nat) := [[537,64], [539,478], [539,16], [541,480], [541,32], [530,532,534,536,538,540], [543,114], [542,115], [543,544,546], [542,545], [542,547], [545,547], [551,544], [551,104], [550,545,105], [553,546]]
def block27 : List (List Nat) := [[553,108], [552,547,109], [549,112,550,552], [548,113], [548,551], [548,553], [549,554,556], [548,555], [548,557], [555,557], [561,554], [561,98], [560,555,99], [563,556], [563,100], [562,557,101]]
def block28 : List (List Nat) := [[565,102], [567,546], [567,106], [566,547,107], [559,110,560,562,564,566], [558,561], [558,563], [558,567], [559,568,570], [558,569], [558,571], [569,571], [547,83], [555,35], [557,51], [569,3]]
def block29 : List (List Nat) := [[571,19], [573,544], [575,84], [577,36], [579,556], [581,568], [583,570], [572,574,576,578,580,582], [585,544], [585,70], [587,546], [587,86], [589,554], [589,38], [588,555,39], [591,556]]
def block30 : List (List Nat) := [[591,54], [593,568], [593,6], [595,570], [595,22], [584,586,588,590,592,594], [609,74], [611,546], [611,90], [613,42], [615,556], [617,568], [617,10], [619,570], [619,26], [608,610,612,614,616,618]]
def block31 : List (List Nat) := [[633,544], [633,78], [632,545,79], [635,546], [635,94], [637,554], [637,46], [639,556], [639,62], [641,568], [641,14], [643,570], [643,30], [632,634,636,638,640,642], [545,81], [547,97]]
def block32 : List (List Nat) := [[555,49], [557,65], [569,17], [571,33], [644,115], [645,646,648], [647,649], [653,104], [652,647,105], [655,648], [651,112,652,654], [650,653], [651,656,658], [650,657], [650,659], [657,659]]
def block33 : List (List Nat) := [[663,98], [665,658], [667,102], [669,106], [661,110,662,664,666,668], [660,671], [671,673], [675,66], [677,648], [677,82], [679,656], [679,34], [681,658], [681,50], [683,670], [683,2]]
def block34 : List (List Nat) := [[685,672], [685,18], [674,676,678,680,682,684], [647,69], [649,85], [657,37], [659,53], [687,70], [689,86], [691,38], [693,658], [695,6], [697,22], [686,688,690,692,694,696], [649,89], [659,57]]
def block35 : List (List Nat) := [[673,25], [699,74], [701,648], [701,90], [703,42], [705,658], [705,58], [707,670], [707,10], [709,672], [709,26], [698,700,702,704,706,708], [723,646], [723,78], [725,94], [727,656]]
def block36 : List (List Nat) := [[729,62], [731,670], [731,14], [733,672], [733,30], [722,724,726,728,730,732], [647,81], [649,97], [657,49], [659,65], [671,17], [673,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36
def keys_0 : List Nat := [
1615788415547292676,
1274563217778128144,
1184471028711267367,
1179945306777736319,
1461715490748914700,
1167559853196095995,
1732275485931786313,
1593300182936063282,
1738472282140212467,
1745718859204272221,
1747459472016573718,
1321429931004232751,
1629868331383827606,
1855783666631429745,
1777053058149481869,
1370691158292344161,
1676530517583430705,
1209358539444857916,
1929310127562055885,
1509888534217236517,
1186796625830553664,
1648780612876032552,
1638585358018184486,
1639788046563184160,
1921097887437398566,
1931339090982391089,
1818460924802149546,
1376005148111023696,
1913323089899999676,
1502238869529725072,
1411260569732785845,
1833143863980701719,
1813334990516190298,
1503191357895290438,
1811108133771316262,
1591182049883565667,
1440468198928826624,
1439343510880042298,
1926864531145255077,
1698231415663463819,
1915888239977512207,
1299805837973454085,
1834723323543673496,
1533641946447442146,
1909614617447235859,
1596686778175291464,
1487716839610955855,
1570119495884138068,
1855053803810305642,
1662147869572522606,
1645261473381386602,
1292683857264630150,
1399903855736681636,
1332113918423982457,
1334694356120015303,
1340078368700424425,
1350078412995676257,
1404262788459067631,
1423632463742335190,
1171219140224149717,
1541461483049743533,
1279475394024925547,
1249044179532190932,
1351114132030617610,
1539698006273891509,
1893406498112064104,
1695261823886578365,
1293743715990051474,
1525811188124486791,
1523705816136486189,
1552684207044757880,
1452935699439715605,
1518236867324351732,
1468665066851432771,
1654155229649988014]

def keys_1 : List Nat := [
1792900404970317081,
1302743402024484190,
1626256211757255722,
1160449211541911968,
1181788120568315059,
1160838093707694149,
1417739070457125073,
1324148677267511754,
1402241343321038423,
1207060455695139907,
1310768797314044962,
1701838909350306007,
1515081560346890725,
1797566885183158842,
1267368680619071948,
1326661485534014711,
1678067417181899864,
1684861336159735255,
1647907740431457873,
1785164275999238440,
1436923657651081675,
1438126634244028667,
1579951247568655577]

def keys : List Nat := keys_0 ++ keys_1

def proof_0 : List Nat := [
1718256416860536311,
1719249291010239719,
1276770654880260223,
1170936067933070457,
1157425273346975875,
1326475173953006737,
1727299229066981376,
1276770667772509341,
1170936080825319545,
1157425286239224963,
1339999180001118353,
1735193730083195904,
1276770680664758441,
1170936093717568633,
1157425299131474051,
1353523185641333905,
1743088231099410432,
1276770693557007541,
1170936106609817721,
1157425312023723139,
1367047191509090449,
1750982732115624960,
1156320133075456193,
1212175382974947328,
1243619139114828257,
1165846362004194945,
1345647258366949519,
1302051750035872923,
1302858705694635563,
1348402656291419323,
1610236996333131922,
1189036143061183606,
1410969406229448784,
1156898474075151713,
1320250769159583858,
1246589060531701954,
1290385876858592610,
1206375452763061733,
1303860333200391806,
1753159313972917352,
1154432671739828576,
1384985748513907831,
1153460793651674649,
1564010735711243398,
1290534230449848412,
1555095869676956808,
1280445555184999517,
1292787575797685582,
1283528204777281946,
1281277771904392728,
1697949794391526494,
1324223307513694291,
1692299028243918911,
1354516015605066843,
1703609106421888123,
1286147312114122265,
1550488541092460618,
1672216570769120311,
1551581706990357598,
1700201739201893526,
1668775016050147421,
1280445445762821457,
1276017825064265042,
1174399488596929769,
1283752523234017283,
1838823326901983437,
1811578523904109743,
1354516015604762772,
1297138034640333898,
1728630849345203337,
1865782804363648012,
1224020853927674932,
1876974713986219074,
1809774788065471829,
1874711916801692849]

def proof_1 : List Nat := [
1807524085534139626,
1248788476768779329,
1867973016892308601,
1780156099787878447,
1845580379852443039,
1767859222015977478,
1766994447556499470,
1798520861499008009,
1373762260304346291,
1193915146571415970,
1386243432420690102,
1379526677897881838,
1670941233281877335,
1810949724777325990,
1793086451612246604,
1163706635237015552,
1260527424214478935,
1180642442850867835,
1282993835980432940,
1289276339617025102,
1345531944792898571,
1676601350264371254,
1196844932649163869,
1865782561805513762,
1224020853927674932,
1876974713986219074,
1705838928815803489,
1283753004174044331,
1232860524909525074,
1549329913024685061,
1697109549664769253,
1386243408520173741,
1699362788267730104,
1211700797196705876,
1564176461565733102,
1280525710111483152,
1271509825242897742,
1152924823625047223,
1224020853927674932,
1876974713986219074,
1313937974266225682,
1282994410009852974,
1286906375874663427,
1868173806470204692,
1207026955735722001,
1287415447364872265,
1226264432032615443,
1361728781237146079,
1155673641349193181,
1228853815321562228,
1163295769515715016,
1217189075483637847,
1175585751898795235,
1153160472400254091,
1207038369101517895,
1546488522680060129,
1631947092206723631,
1183975115903264803,
1293768102933187695,
1160324553127589927,
1199194909458850382,
1549492322578037811,
1308541341563978963,
1287499581683330281,
1629336598682274835,
1280679359605169230,
1546488522680060257,
1211995036214276655,
1392136951038069217,
1262385646047503833,
1167715445886747219,
1174435677764341893,
1154174950524939857,
1156412476648063043,
1545377892095017074]

def proof_2 : List Nat := [
1246868214078589145,
1169903623237340514,
1290399140793033811,
1544254200877213157,
1248032659290485979,
1184557981868604904,
1219586371051628595,
1265032115283628263,
1549472843706054186,
1308541341563978963,
1174398318092152041,
1793578472847704067,
1368019117905937488,
1708061140657341492,
1872444180652493914,
1359265878122815006,
1764587719453953230,
1769092804419567672,
1868174289448512552,
1241275544645530697,
1316181389148806782,
1305056673317141515,
1348887645712993333,
1784858222523449436,
1865782901069614103,
1878236462511673346,
1268912434027104404,
1912997472156308668,
1277926816753929293,
1368019652701643794,
1666711708029316267,
1259965647776993402,
1915267489444601239,
1373761996544666719,
1244356965875456215,
1447254366821174475,
1193754267661523117,
1777840155882733624,
1875801605896676708,
1781438667230341210,
1458433421589120139,
1273597816171091058,
1779231419220417816,
1919828736046320681,
1454974573814754735,
1643000242942671206,
1473803182185947691,
1216576797266715172,
1190276331473313979,
1706950538812227665,
1227300330899770487,
1212751442152555135,
1305109365215275187,
1257039858544799790,
1306520368140548224,
1155869457544092011,
1245953612356521076,
1476139700315115870,
1226809872001026477,
1345660445304909279,
1390998877066317979,
1461648249007093812,
1766830989062357357,
1529096608591068595,
1458176967216286055,
1289544709942099048,
1415954474904931423,
1414636162002439631,
1347864034742217158,
1641789917598336150,
1767884147916116625,
1628769833937442443,
1320967953708519621,
1427743646375173318,
1642977447478854753]

def proof_3 : List Nat := [
1254958433821599275,
1328598323239672378,
1472034332283868539,
1480800859997852940,
1457657811102445580,
1923778839994177800,
1641161333210010624,
1251169770201667851,
1473414135357480618,
1608269133871885754,
1943919404274421959,
1157425107580918372,
1418279210760515729,
1155621197662690915,
1165902403428420724,
1176718256381113487,
1565083415006605415,
1248696665680069307,
1184074131859125923,
1205391550848190575,
1469353298033215679,
1774623922633000499,
1537053502858283273,
1424351377473442362,
1190321707266747950,
1329986141551785505,
1230725447631828419,
1777414531046745171,
1647201853609913554,
1780825704872919051,
1569960064594665529,
1782714272452229498,
1331593845398503073,
1649513998221430206,
1287444637307673234,
1224020480202113027,
1281277517078592578,
1371509190151508182,
1309443724711967755,
1485237406335605781,
1232860942563355723,
1494078044415177764,
1505396365651575856,
1277926226167835776,
1692299716593247250,
1345531944793279830,
1297138034640807063,
1196844832718370951,
1561772810805750921,
1917517822177809466,
1843292210586698802,
1784858428696100135,
1696222563933775144,
1667633757269989470,
1881997049140024524,
1376013794021995700,
1551581804762649973,
1262402178540773591,
1651851576688110687,
1875801605896973754,
1781438667230341210,
1681094460552217702,
1677791480414470325,
1214892233761854677,
1413069859101906363,
1790388920563061803,
1408563544816388540,
1501958421469250570,
1404208610209394826,
1431291468167020842,
1463908736106274959,
1789132011310659613,
1916770398451028000,
1707348561989440164,
1325205163752820386]

def proof_4 : List Nat := [
1255971434978674349,
1370815425544353259,
1184958453209303576,
1248246030067135539,
1556051073135893992,
1576278866603035294,
1778212837934026175,
1316181389148806636,
1661866867816517634,
1666406018016426283,
1246388319850421257,
1550488792432546917,
1969472817595779155,
1699117717679854742,
1649598913380371651,
1763226007833214104,
1309443724711967755,
1232861114769972245,
1912997472156328965,
1820601651063536667,
1705838928815789469,
1192473735058357294,
1818355359961629736,
1654186857535806564,
1243028876965731628,
1798521342514463777,
1262262115630614589,
1189572098205871246,
1809774872111934603,
1978829060492053601,
1785022574689321378,
1195743123556851255,
1893115046934973869,
1906775976400340093,
1975106036542692603,
1211701016439267412,
1901148671450960443,
1287445153954988605,
1778212823508189187,
1281277517078513086,
1665266519425617955,
1422088641581621315,
1408563783124732943,
1551581710243952722,
1696835034597643414,
1309443724711967755,
1485237406335605781,
1228358152391564288,
1174398506874747912,
1277926333544195134,
1683483671311907905,
1273597816171095252,
1785885669055571324,
1210387587518738713,
1500872102917917909,
1675441837890315375,
1196969077688601840,
1498597211211336844,
1501958421469185074,
1404208610209394826,
1431291468167020842,
1475145744942141583,
1800383279368751133,
1157425107580727777,
1264996231685447825,
1192453349014768205,
1228857135293836740,
1170455431658612168,
1245580659153568851,
1289544709941871966,
1290374913136466015,
1227300331406326245,
1167715445719218815,
1332052862186836101,
1154690624259096871]

def proof_5 : List Nat := [
1399514557922156611,
1183469371781085575,
1226757029944641647,
1186908558440099295,
1438428423775164439,
1360735806443051345,
1244178844286476920,
1200524900313376288,
1315390886541034963,
1189488082304570755,
1257834723869282487,
1292571760780252624,
1284989367503420463,
1161122912509622657,
1799515878878979382,
1313941859281971576,
1337872787891862824,
1707083335680259398,
1155332737901530231,
1245742313924201588,
1175585751898795358,
1153160472400254091,
1207038369101517895,
1183579324783080673,
1226757029944641647,
1280234277550779871,
1259145412564016481,
1169903623237340643,
1217631193524085843,
1264996231901362403,
1422527376207183437,
1362954133255153111,
1544236852783259755,
1180591821297911003,
1632610984094929452,
1548366422935119973,
1258164649301490903,
1218332808589783504,
1549493411350149349,
1697223020571142355,
1316181389148806699,
1763225347223048194,
1208134785640315915,
1243028876965375032,
1262261925246960673,
1654186939385310350,
1371509543430818948,
1354516007135351821,
1241928143762561118,
1345532131808580812,
1609321297472656747,
1297138034640610445,
1264525279675594887,
1944754153436064904,
1822192472882201879,
1152924931499466881,
1283528611910009860,
1313937977627494403,
1363526412493061166,
1881616324778711057,
1510466284926148823,
1767730509176666172,
1408563783124732997,
1498597002983367761,
1872614035814585402,
1693424357125733400,
1178850878319262822,
1661867248186903583,
1309443724712100144,
1232860908251880469,
1494078044415534085,
1505396365651575856,
1277926226167835776,
1341282776845444114,
1816114039566146572]

def proof_6 : List Nat := [
1667660701392920130,
1664154242237159438,
1231007128665478247,
1508217093091510578,
1213231971203884289,
1500872102917602611,
1414184333333562949,
1400771260277118983,
1159193425559726241,
1517231831468258613,
1777937327738656331,
1656342816168610935,
1220600846685833699,
1198167557143539230,
1189150431191818289,
1231208997597512784,
1302236370381628499,
1401232017555777571,
1584163569845608063,
1268291129866375547,
1187849723372984351,
1495579993877548627,
1476139700315115792,
1154690624259097005,
1297057666317729859,
1497025849643256043,
1455923860442623143,
1347826475351802007,
1382086583358115986,
1382724093853617220,
1442778447520961733,
1228746114809877779,
1289257957443553736,
1816584701893337183,
1191900393780839706,
1206145098449066022,
1279533701597026940,
1184497763017637330,
1219748867924559923,
1208567173290974439,
1480800418689963240,
1156430642465320972,
1584163569845607424,
1268291129841142139,
1187849723372984351,
1393989432339597907,
1495692093692113540,
1154690624259096848,
1297057666317729859,
1165958434975140075,
1263456565167437967,
1179997021427339821,
1216223750500086351,
1190164197013472443,
1222297477436367393,
1819545583690669602,
1821028042750878809,
1191739300957401216,
1159734305700822605,
1461474184718901834,
1219848849420466541,
1215150675231067367,
1236539692707529807,
1213800640107653291,
1305363934199790766,
1568777839414984750,
1156430548053565848,
1265086063256592384,
1268291129921707597,
1187849723372984351,
1156426750246337107,
1158629069752156274,
1162002372626526793,
1173531916661503279,
1165958435050701369]

def proof_7 : List Nat := [
1200265406027449487,
1272606690062243895,
1160379563464790415,
1621390439458458186,
1244424072464504353,
1206140395299285625,
1498676232182826618,
1586571420709807263,
1166470811226603915,
1161239386628577319,
1316504818856015158,
1681488020302366726,
1316181389294922181,
1354515981261739021,
1682588629093283264,
1345532251379678263,
1661976883457211516,
1316181389148806222,
1232861034742080530,
1693424357125727237,
1778139639441284126,
1302680639425295459,
1687967063044402196,
1661866867816517634,
1685716753967436032,
1813840236511699203,
1210388076858783750,
1246388113760375851,
1876969736099906570,
1228358319904017486,
1505396365651655688,
1865782355581652021,
1297138532992858166,
1196844832718387266,
1599982162611123323,
1603331278234860767,
1663132289885055137,
1605867942070073473,
1192353290441243016,
1599982162610789388,
1488617127762253831,
1287599128211101841,
1300432140286033923,
1547076754365075458,
1551581710243674564,
1232861034742080530,
1693424357125727237,
1778139639441284126,
1302680639425295459,
1687967063044402196,
1679141675370745891,
1250885182005142750,
1213795499881606158,
1778948598974938149,
1770260232039091241,
1597739182697053260,
1187936879406828559,
1606745291088333910,
1494078044415337516,
1341282476242259021,
1773688862703912534,
1602401150574852162,
1336865533997483461,
1774588847460566055,
1462826669695902003,
1521371645851574611,
1560725361739010386,
1196969090536128624,
1529152819749530878,
1159836653539704877,
1157425107580839074,
1297380906414191761,
1175585751898795243,
1173309777853413515,
1155383361155386937]

def proof_8 : List Nat := [
1176643468046369908,
1162176145636985959,
1158983159703965999,
1192850506975968841,
1583543103837642180,
1584166490398261268,
1188267588915913083,
1264996159780670035,
1445049888339790413,
1217193466559217096,
1242130456008206563,
1180591821289437579,
1194635920333148716,
1375063581761006879,
1573270418878828837,
1190674423494565269,
1302870719825215569,
1295953686650969216,
1177943153414968419,
1404317292293048627,
1445996336750052716,
1486515704600602987,
1335634268849028505,
1282725603314089991,
1828727561954485493,
1645387657263771737,
1156648222390076473,
1226262240652539904,
1212764808178321887,
1243533455274326195,
1614669329515243137,
1464984156222412925,
1213885212198647991,
1463042545429791918,
1304957867715212831,
1666832628520640558,
1412480212965624265,
1292932577844507770,
1541888138097500625,
1413702872135189989,
1539805640454665328,
1386211776173193416,
1390555786309364076,
1206379850813737449,
1267796373298807426,
1830716887437386919,
1831842787344309273,
1832968687251231862,
1834094587158375554,
1678859194238023263,
1591026466437464183,
1638502223476814952,
1208135236810009836,
1845580343422413880,
1201486299002877214,
1424318399626450096,
1214892592484879383,
1588803153019784255,
1763225347223048194,
1237446921928389874,
1419799441183442128,
1183746337841381637,
1850174869644277124,
1792690599059971461,
1314354019283511753,
1302680691187873207,
1277926276519417033,
1420917717543820414,
1268912391189512224,
1480712894349924422,
1767730221487004831,
1481841596760892633,
1592138224293510273,
1643030318310028546,
1593815140637467838]

def proof_9 : List Nat := [
1287552936937343281,
1220600846685833216,
1448550499945021982,
1230704366372006164,
1160275104487193123,
1189574844716451408,
1405332009220513975,
1287417204546254433,
1209259394031852544,
1200461151170747633,
1219405704523217975,
1154308027498627303,
1836368091824570435,
1449283422340079815,
1379484724472345839,
1778227167853997276,
1503103863550856321,
1196845453501574281,
1192353548938589218,
1818403175441681430,
1500871909611654207,
1763225347223048194,
1232861052119624779,
1494078044415177764,
1845579797901128802,
1505426355818523704,
1245256588712001543,
1256049191746619783,
1422089160291290181,
1793807625408318699,
1358997034675291169,
1182516163609471186,
1160882208543750190,
1840878496712482040,
1287697942489379922,
1270442931887709184,
1668613765009115517,
1252443883371024069,
1167205576962352375,
1179082238869969959,
1218647137520291875,
1201011113172539621,
1184713951388215351,
1219775265443571763,
1153690456302890215,
1154308027836313671,
1217345241660609603,
1208835078263801059,
1364216946964407530,
1369833500380988638,
1669743814607304925,
1512524659698116255,
1186376668843291357,
1586610954850841838,
1646170247426978146,
1437422736435832509,
1513931024623920854,
1287697942489383524,
1166591737296086016,
1177729810778064935,
1185096586442615091,
1158629069790686259,
1161135964638152265,
1446801238388729144,
1188353322670673184,
1672562868696485459,
1160003692619024661,
1318586098391337552,
1183836595591067103,
1391765138590267503,
1392851457114504665,
1652019690298552421,
1790878579623607589,
1865004143451173258,
1224000688992813175]

def proof_10 : List Nat := [
1602272174770093122,
1792453964441132032,
1796059440674248850,
1876974615229774920,
1277926768324514829,
1268912300124941332,
1604592692065854627,
1265838481936533693,
1694512852176492622,
1678859257499832532,
1303951525604875342,
1229543217178937407,
1323727835007920719,
1203104320253330041,
1191638683832299913,
1235729503300756045,
1164484250524291709,
1242469104287325266,
1466545579158944139,
1262786912542365307,
1407988669836459578,
1206543673585596985,
1595817050438195842,
1233993051081323923,
1281420343494462607,
1391765138565000661,
1364701966582699481,
1678939065979020853,
1155317357623762376,
1228853815321562228,
1421394948601732550,
1196966881842010570,
1275024573105024113,
1287405524077436009,
1403384972903976960,
1192453349014768089,
1846487503190972868,
1168079650156845524,
1176718256348820613,
1153052836608752247,
1685716753774167044,
1661866867816517634,
1309444091115869197,
1847086755876018397,
1606186639477522856,
1815413102171828470,
1153052675766731148,
1237447194494426137,
1232860846390609104,
1419799786974422021,
1494078697338113025,
1818354790485767266,
1654186857535741137,
1475049055451399559,
1426584515200998437,
1420918023114865770,
1376139486939195437,
1255638467323726209,
1262261428112688522,
1649599050967060076,
1633238137459872869,
1579196295862134994,
1577595383476447573,
1658660639601624203,
1866916248604314781,
1430546254211360850,
1409963392239905080,
1503104113782554743,
1419799993091431424,
1406302085556800513,
1411932686752386105,
1209281594960171015,
1780093048096847981,
1771395230814231589,
1280583130392284223]

def proof_11 : List Nat := [
1767858822394193219,
1384417293642085700,
1519528585673774705,
1503103863550845057,
1922054486697055350,
1730708769583140104,
1661866867816517634,
1967456296021465155,
1237447043023631540,
1926926089750834351,
1419799786974422021,
1494078697338113025,
1201485875582635031,
1586521941263750202,
1599982091773844580,
1627616601134674978,
1734085526531079508,
1680124164563239089,
1187936576632540212,
1505396597633285413,
1431116274294201563,
1938187850515631182,
1313493374861014335,
1428893437840596040,
1935937148186674321,
1778492606743225976,
1814021050402425466,
1244156314459340861,
1210387760530632728,
1588803430060721434,
1495203060010099866,
1463958676882978921,
1250988742650726869,
1422088652565085305,
1969473455764417615,
1601079405429660962,
1562994485460914647,
1223988661348616664,
1973977699517613376,
1975105801592462587,
1600216748648317287,
1300431984714523179,
1726202803242902695,
1733050772271213643,
1298520484889447626,
1674410095430200358,
1672162685145445483,
1728615297266953312,
1178850703395262645,
1505396365625384024,
1281277517078178944,
1241928557936447523,
1353391249654197322,
1428893433212319797,
1232860699891899719,
1494078044415177764,
1192473725590799408,
1498597211211604123,
1408563544816388361,
1499706619508081674,
1386418499132539344,
1424962730646067427,
1463857056857745527,
1872448604417013789,
1170936031369988381,
1264996250857675907,
1350036532740936269,
1358348977018511867,
1196966881841714689,
1274656248875371633,
1349332867797408873,
1352773331001350609,
1252654939137669600,
1155431827111989495,
1228853815321562228]

def proof_12 : List Nat := [
1256692392064507334,
1234142485645678767,
1343468093314320391,
1194097120998588697,
1452658321553097965,
1209526690044500246,
1231830266482436337,
1159943017615866095,
1599389222169801294,
1219602071300383951,
1822352870941443303,
1408501410643075664,
1229792888384165142,
1269533515557546575,
1287405297912002647,
1153263479704010752,
1195847887646364743,
1274656248508226683,
1156426750118503529,
1215345250176896114,
1213912613074839631,
1317310665045628082,
1350036532740936273,
1358348977018511867,
1261514967504571905,
1357271588714756555,
1187849723202160132,
1871893364404008531,
1222748245710714143,
1161135964638151993,
1872677495225159986,
1344414710222675170,
1153052836144559380,
1723945252520332304,
1678939409174969523,
1298520487122961590,
1280191275962854438,
1672162685145445483,
1676656769260625223,
1693548627690519878,
1778233097929645086,
1245256619173426275,
1778948828500146567,
1453707792776471817,
1815599561967165753,
1250885181760340087,
1750989248628599822,
1763225347223048194,
1490789961338788864,
1694536559152351294,
1819461427766316063,
1368214695882317843,
1752112656230673737,
1766573341004611616,
1777814235571063924,
1286119668574182529,
1179568308892049797,
1162002372536326179,
1164271779724683567,
1263907344374313265,
1216025819029201453,
1371859979932577979,
1275983251878719001,
1233299217006499102,
1238913335843459469,
1241963265183179871,
1333486741877790091,
1156426750380674503,
1202539166401884274,
1523552821905020297,
1190164197013472795,
1577986169012183585,
1370806436880306899,
1186719448871281180,
1325614334582298647]

def proof_13 : List Nat := [
1271947279794780845,
1601469521212824962,
1291820790599375212,
1434413149701079103,
1437452713162174169,
1761277247158846084,
1653408778326260162,
1238991302746561932,
1241963264767891551,
1153505555138118027,
1374085122882580551,
1318954759614563861,
1494510236251850759,
1595758785301886287,
1280562914056879482,
1331298726384434529,
1181069130189024729,
1299707518503737655,
1167106493140575915,
1209653082918520871,
1285398469513600241,
1163556009309919617,
1170072862265981015,
1164601755851396179,
1220600846685833521,
1153591330605182494,
1154308028037600327,
1263592856798450755,
1180456995259458093,
1398573353747564111,
1454127426345152957,
1603596045030268217,
1224217567714907421,
1378119768995899635,
1160355554599652921,
1288053716567557714,
1399824592000920595,
1575630018712855943,
1251299321087150621,
1292130936322144936,
1431385243307513919,
1879728502036107711,
1190755925774890595,
1483011422326919249,
1204984746180887775,
1282407768040436878,
1340946916960587229,
1209259394113496297,
1218561272932490481,
1231830165739301093,
1217433161167813871,
1154308027498627299,
1184694143972024387,
1201589251195578419,
1161060142543863093,
1369424236004961592,
1252270292604079325,
1298501551013262583,
1415440135302938743,
1228358227538775063,
1246388179203046408,
1490789668209607690,
1196845060419771443,
1250884938054747186,
1232860641792080966,
1214886923055903780,
1413069515258908294,
1400840737256624157,
1499707068482025659,
1157767079194123393,
1179139571199909009,
1162002372536326179,
1164271779724683567,
1211488157871119665,
1234303237809595873]

def proof_14 : List Nat := [
1281420343494462607,
1175588072221339093,
1176674391167263883,
1332259698114750567,
1500219998282838311,
1286119668574182529,
1307920898272108933,
1677633755771345963,
1209653082918521523,
1285398469513600241,
1238991303068375425,
1682190128758645855,
1232168890619935409,
1298907070496521455,
1565083414733793663,
1159306867993739963,
1154308027836314185,
1161135965275771971,
1588670112397878584,
1188267588915912731,
1883284690490052179,
1317743951118191623,
1203853114096439889,
1509467243566602638,
1684957615253322960,
1199152802152485522,
1435172334562770995,
1436271314405049049,
1407001143424427735,
1669743814916766074,
1492595225977487007,
1578155826741506779,
1794276132867680902,
1333566894921342081,
1687208797767180743,
1516073746662731060,
1155781681288195621,
1688319960203398260,
1458176966965565991,
1518313473842835560,
1349332867799557229,
1373704664091273681,
1276347419269875221,
1690414579184604446,
1167132771342289363,
1259986531382271015,
1372906378450970235,
1407807038942085651,
1524049656589525563,
1514929318885637659,
1187113193219366926,
1204030187773272087,
1666360449554318467,
1250885374032575564,
1665382308292144142,
1283528588062641347,
1232860980023773187,
1290534602943308805,
1816114359482489868,
1679241912199458265,
1475049055941321922,
1780092891789576235,
1872614072290524266,
1773814743047902530,
1270313195956380995,
1767730603716281820,
1753241776610706548,
1676656769260535017,
1820601651728768330,
1875801559655908432,
1190229065951930465,
1607091856422071452,
1691513306970876097,
1817813380978710673,
1503103863550693964]

def proof_15 : List Nat := [
1363611160883209383,
1422088641581621274,
1408563783124732943,
1228358152391564288,
1192473378523757576,
1410816397508920360,
1424318932504071190,
1756697746495299591,
1431116039187356723,
1413069313373424668,
1427673219020868671,
1896226785789704379,
1817908914445389267,
1300431984714371660,
1870200606227225625,
1298307201122796660,
1363611143606758438,
1867972501142183962,
1246388113760148489,
1750989248628311050,
1595448622743762152,
1668845671060409345,
1224000592396371389,
1602272690467977312,
1873549238241721410,
1770269811181920580,
1604592682542687395,
1505622322339448090,
1693714428278108353,
1197172474306130148,
1898317147310279758,
1287242808436469783,
1170311408755172352,
1891596766056294483,
1210675560539227655,
1892981986609363245,
1410201142006128145,
1499016585762274588,
1300558445606460882,
1274656248518711425,
1182319189169448041,
1452448287142678984,
1279332484715294998,
1339204241474268619,
1287242875086125726,
1300756367515062272,
1182361217473320065,
1232379926534956488,
1333400851572604143,
1156426750330239431,
1320150691221821554,
1153393503340054722,
1154308028037600327,
1174964520480677955,
1378729549786925624,
1254779320282456081,
1168151193624740483,
1693893417973755013,
1175561577716270607,
1176653398093771915,
1396715153826983015,
1244336220204596871,
1321393305688274553,
1290383857150168262,
1896588996729144805,
1371924040395111891,
1606930840950561305,
1223057248209607987,
1590087608617413650,
1591407096603136029,
1294174786839183799,
1361731114483404839,
1423177506228324829,
1310946976249079907,
1314401764389548323]

def proof_16 : List Nat := [
1443464193740313892,
1186051223651941437,
1480800486335698164,
1287242878384713740,
1286119668711440384,
1301165498831053189,
1274656248518711425,
1182319189452725353,
1163416555794543048,
1266728671183453271,
1153256866792474277,
1248696665453408327,
1230094052824720035,
1470481398027839542,
1327949507495760961,
1431767714777678376,
1451622963057321407,
1283868949058145826,
1313129240914465889,
1210671486099167675,
1241110372451205143,
1292576108263420307,
1233607074165937199,
1251303719127218573,
1367581700567303852,
1342109378747199865,
1330058597527387537,
1404355801134446019,
1280547596056018284,
1331298726380425569,
1170936031215177373,
1270442931969352835,
1195847679443339645,
1694594924614364283,
1197140745580415629,
1375954221848881265,
1298907070496521545,
1248696665361099135,
1188451227817484963,
1210378833009696790,
1325614334877956397,
1161173771490588333,
1452923685261513010,
1286959698980258070,
1326735756228879642,
1251297121999694505,
1900917778139182758,
1446047620906876560,
1904612140190409069,
1439391966747397169,
1699472476861862219,
1597239073626558818,
1311780306107546977,
1368455623331712441,
1153052677626821057,
1591026644700761104,
1298307362115155048,
1271259876411173926,
1666360570803690823,
1250885045575580748,
1915266881350413391,
1232860725494807681,
1912997472156132396,
1823568157739367432,
1195743679419593374,
1208134618227183901,
1774589176907593014,
1917517906029366294,
1767954580153758938,
1262261673934303475,
1651851616205617317,
1178873598930528422,
1606745289005680752,
1224000592395947036,
1602272847049657488]

def proof_17 : List Nat := [
1923133117268571438,
1577595398584133857,
1604592121034079388,
1660875348035175615,
1561235393398321197,
1550488808724707727,
1913078138231258488,
1300431984714079825,
1491873968160916484,
1678747601160425876,
1291449113240870938,
1469485308750984299,
1466171575053173799,
1673268797298206839,
1463857294206249126,
1792454147226252329,
1314004955754928274,
1302681000344857762,
1277926584785077920,
1683483463615917076,
1264649593772153877,
1784858725195502780,
1170936030916417725,
1299707518503737475,
1184501724074103467,
1195847679205206483,
1343314153679465595,
1408815360942054681,
1338814092196044054,
1294169287096965582,
1265550163499321383,
1582193017263085223,
1229543211483266323,
1694843729016668751,
1375954221747636877,
1170455431658612041,
1153342756782969939,
1248696665654694983,
1913274909104066211,
1288656319831611985,
1325614334584433683,
1251299321206437549,
1914753584806116008,
1915225143222997348,
1572152612824062602,
1431738382242068925,
1700476272681391551,
1427656800753560200,
1313213982744654945,
1287349101284981179,
1193531966716133376,
1182838122267848941,
1231839033386083784,
1260527424529054959,
1302801473084722811,
1274656248508226747,
1275983678120567913,
1194885709184412958,
1287516066010918967,
1229921517483130138,
1338814092570489423,
1294169287096965582,
1233125434031468583,
1916982514154506637,
1188267588915912727,
1160116757273278035,
1174727199603936848,
1407391551397634616,
1254957628047538747,
1189645243631289987,
1285398398106682448,
1383864144653341696,
1531355150055288519,
1464927055551585984,
1384986257347693836]

def proof_18 : List Nat := [
1918660172860034535,
1919786072766957032,
1613541298105843177,
1664206793913865706,
1462670710589128171,
1921000168753403567,
1922126068660248241,
1923337731547876684,
1924463631454721357,
1612675120240101046,
1925675294342352364,
1665704567121583801,
1666830467028428475,
1552087633650812397,
1464267440917089774,
1927757981966120649,
1449252722728746696,
1930095162508469743,
1931221062415326913,
1932346962322177744,
1440328703031975637,
1344629411047304688,
1397546706668922562,
1448212202476848847,
1933475062326044375,
1935810812644341451,
1681359415825268436,
1936938694678593226,
1939300665772220100,
1941554666756646595,
1558845234262613491,
1942777102495983294,
1451886943209563636,
1353933651314290367,
1711677352670711505,
1178003808810189083,
1287045455508940834,
1492618962548070512,
1945073107186823758,
1946882905625072203,
1950632243657115943,
1589796012292314631,
1160259307605883933,
1378108240407055952,
1405649907799367697,
1172641761186559167,
1302814761694555322,
1310597276782165120,
1691422871566908707,
1443470413926700556,
1711677352670713550,
1954751018334961947,
1958414594411799791,
1408555805512414637,
1184514049290835222,
1503343624723750355,
1196209811170041267,
1474971772288876672,
1559636407015829549,
1212789970904948145,
1282415056351469710,
1429037493240761589,
1960222942057193910,
1962784057666626258,
1965037312718618929,
1965821559991967027,
1713619980021491000,
1966947497719158060,
1714746193466420523,
1285921747397759527,
1969620827809882501,
1180305622658931015,
1199686270371041836,
1327949507495760947,
1197198074832896112]

def proof_19 : List Nat := [
1279163072944522362,
1284703603934649808,
1337998011954100609,
1328595147476403536,
1714270251271139829,
1716997953554179372,
1716997399503801932,
1974829025780075084,
1975954475790399018,
1977080357445447718,
1328042357451903524,
1171078527169195742,
1292214235455068291,
1114751711]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15 ++ proof_16 ++ proof_17 ++ proof_18 ++ proof_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_137099.Certificate

namespace PEqualNP.Outside.L_meta_137099.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137099.Certificate

def row (j : Fin 7) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[53,58,60,66,69,129,138] : Array Nat).getD j.val 0).testBit v.val)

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
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 3)) else ((selected C (row 0) 2 true) && (bare C 2 true 3)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 3)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 3)) else ((selected C (row 0) 0 false) && (bare C 0 false 3)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 3)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 98 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 100 then (selected C (row 1) 2 true) else (if n < 101 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false))))) else (if n < 105 then (if n < 103 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 104 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 106 then (reach C (row 1) 0) else (if n < 107 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 110 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 112 then (selected C (row 1) 0 true) else (if n < 113 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 116 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 118 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 2)) else ((selected C (row 1) 2 true) && (bare C 2 true 2)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 2)) else ((selected C (row 1) 0 false) && (bare C 0 false 2)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 137 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 141 then (if n < 139 then (selected C (row 2) 2 true) else (if n < 140 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 142 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 143 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then (reach C (row 2) 0) else (if n < 146 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 148 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 149 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 0 true) else (if n < 152 then ((selected C (row 2) 2 false) && (bare C 2 false 0)) else ((selected C (row 2) 2 true) && (bare C 2 true 0)))) else (if n < 154 then ((selected C (row 2) 1 false) && (bare C 1 false 0)) else (if n < 155 then ((selected C (row 2) 1 true) && (bare C 1 true 0)) else ((selected C (row 2) 0 false) && (bare C 0 false 0)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((selected C (row 2) 0 true) && (bare C 0 true 0)) else (if n < 158 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 160 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 161 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1))))) else (if n < 165 then (if n < 163 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 176 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 178 then (selected C (row 3) 2 true) else (if n < 179 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 182 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 184 then (reach C (row 3) 0) else (if n < 185 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true))))) else (if n < 189 then (if n < 187 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 188 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 190 then (selected C (row 3) 0 true) else (if n < 191 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 194 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 196 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 197 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 200 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 202 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 203 then ((selected C (row 3) 2 false) && (bare C 2 false 3)) else ((selected C (row 3) 2 true) && (bare C 2 true 3)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 1 false) && (bare C 1 false 3)) else (if n < 206 then ((selected C (row 3) 1 true) && (bare C 1 true 3)) else ((selected C (row 3) 0 false) && (bare C 0 false 3)))) else (if n < 208 then ((selected C (row 3) 0 true) && (bare C 0 true 3)) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 227 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))) else (if n < 234 then (if n < 231 then (if n < 229 then (selected C (row 4) 2 true) else (if n < 230 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 232 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 233 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 237 then (if n < 235 then (reach C (row 4) 0) else (if n < 236 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 238 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 239 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 0 true) else (if n < 242 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 244 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 245 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1))))) else (if n < 249 then (if n < 247 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else (if n < 248 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 250 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 251 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else ((selected C (row 4) 2 true) && (bare C 2 true 4)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 4)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 276 then (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 266 then ((selected C (row 4) 2 false) && (bare C 2 false 7)) else ((selected C (row 4) 2 true) && (bare C 2 true 7)))) else (if n < 268 then ((selected C (row 4) 1 false) && (bare C 1 false 7)) else (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 7)) else ((selected C (row 4) 0 false) && (bare C 0 false 7))))) else (if n < 273 then (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 7)) else (if n < 272 then (reach C (row 5) 2) else (selected C (row 5) 2 false))) else (if n < 274 then (selected C (row 5) 2 true) else (if n < 275 then (reach C (row 5) 1) else ((selected C (row 5) 2 false) && (wire C 2 1 false)))))) else (if n < 282 then (if n < 279 then (if n < 277 then ((selected C (row 5) 2 true) && (wire C 2 1 true)) else (if n < 278 then (selected C (row 5) 1 false) else (selected C (row 5) 1 true))) else (if n < 280 then (reach C (row 5) 0) else (if n < 281 then ((selected C (row 5) 1 false) && (wire C 1 0 false)) else ((selected C (row 5) 1 true) && (wire C 1 0 true))))) else (if n < 285 then (if n < 283 then ((selected C (row 5) 2 false) && (wire C 2 0 false)) else (if n < 284 then ((selected C (row 5) 2 true) && (wire C 2 0 true)) else (selected C (row 5) 0 false))) else (if n < 286 then (selected C (row 5) 0 true) else (if n < 287 then ((selected C (row 5) 2 false) && (bare C 2 false 1)) else ((selected C (row 5) 2 true) && (bare C 2 true 1)))))))
def part12 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 300 then (if n < 294 then (if n < 291 then (if n < 289 then ((selected C (row 5) 1 false) && (bare C 1 false 1)) else (if n < 290 then ((selected C (row 5) 1 true) && (bare C 1 true 1)) else ((selected C (row 5) 0 false) && (bare C 0 false 1)))) else (if n < 292 then ((selected C (row 5) 0 true) && (bare C 0 true 1)) else (if n < 293 then ((selected C (row 5) 2 false) && (bare C 2 false 2)) else ((selected C (row 5) 2 true) && (bare C 2 true 2))))) else (if n < 297 then (if n < 295 then ((selected C (row 5) 1 false) && (bare C 1 false 2)) else (if n < 296 then ((selected C (row 5) 1 true) && (bare C 1 true 2)) else ((selected C (row 5) 0 false) && (bare C 0 false 2)))) else (if n < 298 then ((selected C (row 5) 0 true) && (bare C 0 true 2)) else (if n < 299 then ((selected C (row 5) 2 false) && (bare C 2 false 3)) else ((selected C (row 5) 2 true) && (bare C 2 true 3)))))) else (if n < 306 then (if n < 303 then (if n < 301 then ((selected C (row 5) 1 false) && (bare C 1 false 3)) else (if n < 302 then ((selected C (row 5) 1 true) && (bare C 1 true 3)) else ((selected C (row 5) 0 false) && (bare C 0 false 3)))) else (if n < 304 then ((selected C (row 5) 0 true) && (bare C 0 true 3)) else (if n < 305 then ((selected C (row 5) 2 false) && (bare C 2 false 4)) else ((selected C (row 5) 2 true) && (bare C 2 true 4))))) else (if n < 309 then (if n < 307 then ((selected C (row 5) 1 false) && (bare C 1 false 4)) else (if n < 308 then ((selected C (row 5) 1 true) && (bare C 1 true 4)) else ((selected C (row 5) 0 false) && (bare C 0 false 4)))) else (if n < 310 then ((selected C (row 5) 0 true) && (bare C 0 true 4)) else (if n < 311 then ((selected C (row 5) 2 false) && (bare C 2 false 5)) else ((selected C (row 5) 2 true) && (bare C 2 true 5)))))))
def part13 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 324 then (if n < 318 then (if n < 315 then (if n < 313 then ((selected C (row 5) 1 false) && (bare C 1 false 5)) else (if n < 314 then ((selected C (row 5) 1 true) && (bare C 1 true 5)) else ((selected C (row 5) 0 false) && (bare C 0 false 5)))) else (if n < 316 then ((selected C (row 5) 0 true) && (bare C 0 true 5)) else (if n < 317 then ((selected C (row 5) 2 false) && (bare C 2 false 6)) else ((selected C (row 5) 2 true) && (bare C 2 true 6))))) else (if n < 321 then (if n < 319 then ((selected C (row 5) 1 false) && (bare C 1 false 6)) else (if n < 320 then ((selected C (row 5) 1 true) && (bare C 1 true 6)) else ((selected C (row 5) 0 false) && (bare C 0 false 6)))) else (if n < 322 then ((selected C (row 5) 0 true) && (bare C 0 true 6)) else (if n < 323 then (reach C (row 6) 2) else (selected C (row 6) 2 false))))) else (if n < 330 then (if n < 327 then (if n < 325 then (selected C (row 6) 2 true) else (if n < 326 then (reach C (row 6) 1) else ((selected C (row 6) 2 false) && (wire C 2 1 false)))) else (if n < 328 then ((selected C (row 6) 2 true) && (wire C 2 1 true)) else (if n < 329 then (selected C (row 6) 1 false) else (selected C (row 6) 1 true)))) else (if n < 333 then (if n < 331 then (reach C (row 6) 0) else (if n < 332 then ((selected C (row 6) 1 false) && (wire C 1 0 false)) else ((selected C (row 6) 1 true) && (wire C 1 0 true)))) else (if n < 334 then ((selected C (row 6) 2 false) && (wire C 2 0 false)) else (if n < 335 then ((selected C (row 6) 2 true) && (wire C 2 0 true)) else (selected C (row 6) 0 false))))))
def part14 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 348 then (if n < 342 then (if n < 339 then (if n < 337 then (selected C (row 6) 0 true) else (if n < 338 then ((selected C (row 6) 2 false) && (bare C 2 false 0)) else ((selected C (row 6) 2 true) && (bare C 2 true 0)))) else (if n < 340 then ((selected C (row 6) 1 false) && (bare C 1 false 0)) else (if n < 341 then ((selected C (row 6) 1 true) && (bare C 1 true 0)) else ((selected C (row 6) 0 false) && (bare C 0 false 0))))) else (if n < 345 then (if n < 343 then ((selected C (row 6) 0 true) && (bare C 0 true 0)) else (if n < 344 then ((selected C (row 6) 2 false) && (bare C 2 false 2)) else ((selected C (row 6) 2 true) && (bare C 2 true 2)))) else (if n < 346 then ((selected C (row 6) 1 false) && (bare C 1 false 2)) else (if n < 347 then ((selected C (row 6) 1 true) && (bare C 1 true 2)) else ((selected C (row 6) 0 false) && (bare C 0 false 2)))))) else (if n < 354 then (if n < 351 then (if n < 349 then ((selected C (row 6) 0 true) && (bare C 0 true 2)) else (if n < 350 then ((selected C (row 6) 2 false) && (bare C 2 false 4)) else ((selected C (row 6) 2 true) && (bare C 2 true 4)))) else (if n < 352 then ((selected C (row 6) 1 false) && (bare C 1 false 4)) else (if n < 353 then ((selected C (row 6) 1 true) && (bare C 1 true 4)) else ((selected C (row 6) 0 false) && (bare C 0 false 4))))) else (if n < 357 then (if n < 355 then ((selected C (row 6) 0 true) && (bare C 0 true 4)) else (if n < 356 then ((selected C (row 6) 2 false) && (bare C 2 false 5)) else ((selected C (row 6) 2 true) && (bare C 2 true 5)))) else (if n < 358 then ((selected C (row 6) 1 false) && (bare C 1 false 5)) else (if n < 359 then ((selected C (row 6) 1 true) && (bare C 1 true 5)) else ((selected C (row 6) 0 false) && (bare C 0 false 5)))))))
def part15 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 363 then (if n < 361 then ((selected C (row 6) 0 true) && (bare C 0 true 5)) else (if n < 362 then ((selected C (row 6) 2 false) && (bare C 2 false 6)) else ((selected C (row 6) 2 true) && (bare C 2 true 6)))) else (if n < 365 then (if n < 364 then ((selected C (row 6) 1 false) && (bare C 1 false 6)) else ((selected C (row 6) 1 true) && (bare C 1 true 6))) else (if n < 366 then ((selected C (row 6) 0 false) && (bare C 0 false 6)) else ((selected C (row 6) 0 true) && (bare C 0 true 6)))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else if n < 288 then part11 C n else if n < 312 then part12 C n else if n < 336 then part13 C n else if n < 360 then part14 C n else part15 C n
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
    toClause (fact13 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 0) 3 h.1 (h.2 0).1 ((h.2 0).2 3 (by decide))),
    toClause (fact13 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 4 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 4 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact13 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact14 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (fact15 C (row 0) 5 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 1))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 1)),
    toClause (fact6 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact12 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (fact24 C (row 1)),
    toClause (fact25 C (row 1))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 0)),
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
    toClause (fact16 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact13 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact14 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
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
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 1) 2 h.1 (h.2 1).1 ((h.2 1).2 2 (by decide))),
    toClause (fact26 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 3 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact15 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact15 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 5 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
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
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact4 C (row 2)),
    toClause (fact29 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 2) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 2)),
    toClause (fact22 C (row 2))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact12 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (fact24 C (row 2)),
    toClause (fact25 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 0))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 2) 0 h.1 (h.2 2).1 ((h.2 2).2 0 (by decide))),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact26 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact15 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact13 C (row 2) 3 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact26 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 3 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact14 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 6))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 2) 6 h.1 (h.2 2).1 ((h.2 2).2 6 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 3))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact5 C (row 3)),
    toClause (fact6 C (row 3)),
    toClause (fact29 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact25 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact13 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 2))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 3)),
    toClause (fact16 C (row 3) 3 h.1 (h.2 3).1 ((h.2 3).2 3 (by decide)))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 5))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 3) 5 h.1 (h.2 3).1 ((h.2 3).2 5 (by decide))),
    toClause (fact13 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact14 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact15 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 7))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 3) 7 h.1 (h.2 3).1 ((h.2 3).2 7 (by decide))),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (fact6 C (row 4)),
    toClause (fact29 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (andLeft (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact21 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact30 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (fact24 C (row 4)),
    toClause (fact26 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 1))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 4) 1 h.1 (h.2 4).1 ((h.2 4).2 1 (by decide))),
    toClause (fact26 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 2 h.1 (h.2 4).1 (by decide)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 5))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (fact16 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (fact13 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact14 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact15 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 6 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 7))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 7)),
    toClause (fact16 C (row 4) 7 h.1 (h.2 4).1 ((h.2 4).2 7 (by decide))),
    toClause (fact0 C (row 5)),
    toClause (fact1 C (row 5)),
    toClause (fact2 C (row 5)),
    toClause (fact3 C (row 5)),
    toClause (fact17 C (row 5)),
    toClause (fact18 C (row 5)),
    toClause (andLeft (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 5) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 1 true))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 5)),
    toClause (fact5 C (row 5)),
    toClause (fact6 C (row 5)),
    toClause (fact29 C (row 5)),
    toClause (fact7 C (row 5)),
    toClause (fact8 C (row 5)),
    toClause (fact19 C (row 5)),
    toClause (fact20 C (row 5)),
    toClause (andLeft (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 5) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 5) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 5) 1 true) (wire C 1 0 true))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 5) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 5)),
    toClause (fact10 C (row 5)),
    toClause (fact30 C (row 5)),
    toClause (fact22 C (row 5)),
    toClause (fact12 C (row 5)),
    toClause (fact23 C (row 5)),
    toClause (fact24 C (row 5)),
    toClause (fact25 C (row 5)),
    toClause (fact26 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact14 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 0 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 5) 0 h.1 (h.2 5).1 (by decide)),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 1)),
    toClause (fact16 C (row 5) 1 h.1 (h.2 5).1 ((h.2 5).2 1 (by decide))),
    toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andIntro (selected C (row 5) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 2))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 5) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 5) 2 h.1 (h.2 5).1 ((h.2 5).2 2 (by decide))),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 5) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 5) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 5) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 5) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 5) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 5) 4 h.1 (h.2 5).1 ((h.2 5).2 4 (by decide)))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 5) 2 false) (bare C 2 false 6)),
    toClause (andIntro (selected C (row 5) 2 false) (bare C 2 false 6)),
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
    toClause (fact16 C (row 5) 6 h.1 (h.2 5).1 ((h.2 5).2 6 (by decide))),
    toClause (fact13 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact26 C (row 5) 7 h.1 (h.2 5).1 (by decide))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact27 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact15 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact28 C (row 5) 7 h.1 (h.2 5).1 (by decide)),
    toClause (fact1 C (row 6)),
    toClause (fact2 C (row 6)),
    toClause (fact18 C (row 6)),
    toClause (andRight (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 6) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 6) 2 true) (wire C 2 1 true)),
    toClause (fact4 C (row 6)),
    toClause (fact6 C (row 6)),
    toClause (fact7 C (row 6)),
    toClause (fact8 C (row 6)),
    toClause (fact19 C (row 6)),
    toClause (fact20 C (row 6))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 6) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 6) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 6) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 6) 2 true) (wire C 2 0 true)),
    toClause (fact21 C (row 6)),
    toClause (fact23 C (row 6)),
    toClause (fact25 C (row 6)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 0))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 0)),
    toClause (fact16 C (row 6) 0 h.1 (h.2 6).1 ((h.2 6).2 0 (by decide))),
    toClause (fact13 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact26 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact14 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 1 h.1 (h.2 6).1 (by decide)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 2)),
    toClause (fact16 C (row 6) 2 h.1 (h.2 6).1 ((h.2 6).2 2 (by decide))),
    toClause (fact26 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 3 h.1 (h.2 6).1 (by decide))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 6) 3 h.1 (h.2 6).1 (by decide)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 6) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 4)),
    toClause (fact16 C (row 6) 4 h.1 (h.2 6).1 ((h.2 6).2 4 (by decide))),
    toClause (andLeft (selected C (row 6) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 6) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 6) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 6) 1 false) (bare C 1 false 6))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 6) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 6) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 6) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 6) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 6) 0 true) (bare C 0 true 6)),
    toClause (fact16 C (row 6) 6 h.1 (h.2 6).1 ((h.2 6).2 6 (by decide))),
    toClause (fact13 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact26 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact14 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact27 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact15 C (row 6) 7 h.1 (h.2 6).1 (by decide)),
    toClause (fact28 C (row 6) 7 h.1 (h.2 6).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) (hc : ∀ i : Fin 3, selected C (row 0) i true = false) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h hc, satBlock1 C h hc, satBlock2 C h hc, satBlock3 C h hc, satBlock4 C h hc, satBlock5 C h hc, satBlock6 C h hc, satBlock7 C h hc, satBlock8 C h hc, satBlock9 C h hc, satBlock10 C h hc, satBlock11 C h hc, satBlock12 C h hc, satBlock13 C h hc, satBlock14 C h hc, satBlock15 C h hc, satBlock16 C h hc, satBlock17 C h hc, satBlock18 C h hc, satBlock19 C h hc, satBlock20 C h hc, satBlock21 C h hc, satBlock22 C h hc, satBlock23 C h hc, satBlock24 C h hc, satBlock25 C h hc, satBlock26 C h hc, satBlock27 C h hc, satBlock28 C h hc, satBlock29 C h hc, satBlock30 C h hc, satBlock31 C h hc, satBlock32 C h hc, satBlock33 C h hc, satBlock34 C h hc, satBlock35 C h hc, satBlock36 C h hc⟩
end PEqualNP.Outside.L_meta_137099.Graph

namespace PEqualNP.Outside.L_meta_137099.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_137099.Graph

theorem PEqualNP.Outside.L_meta_137099 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137099.Graph.ruleOut C small sep
