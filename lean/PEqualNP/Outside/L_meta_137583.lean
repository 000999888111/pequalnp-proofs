import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137583.Graph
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

end PEqualNP.Outside.L_meta_137583.Graph

namespace PEqualNP.Outside.L_meta_137583.Certificate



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

end PEqualNP.Outside.L_meta_137583.Certificate

namespace PEqualNP.Outside.L_meta_137583.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [116,121], [119,121], [125,118], [125,104], [124,119,105], [127,120], [127,108], [126,121,109], [123,112,124,126], [122,113], [122,125], [122,127]]
def block1 : List (List Nat) := [[123,128,130], [122,129], [122,131], [129,131], [135,128], [135,98], [134,129,99], [137,130], [137,100], [136,131,101], [139,118], [139,102], [138,119,103], [141,120], [141,106], [140,121,107]]
def block2 : List (List Nat) := [[133,110,134,136,138,140], [132,111], [132,135], [132,137], [132,139], [132,141], [133,142,144], [132,143], [132,145], [143,145], [119,67], [121,83], [129,35], [131,51], [143,3], [145,19]]
def block3 : List (List Nat) := [[119,69], [121,85], [129,37], [131,53], [143,5], [145,21], [119,71], [121,87], [129,39], [131,55], [143,7], [145,23], [119,73], [121,89], [129,41], [131,57]]
def block4 : List (List Nat) := [[143,9], [145,25], [147,118], [147,74], [146,119,75], [149,120], [149,90], [148,121,91], [151,128], [151,42], [150,129,43], [153,130], [153,58], [152,131,59], [155,142], [155,10]]
def block5 : List (List Nat) := [[154,143,11], [157,144], [157,26], [156,145,27], [146,148,150,152,154,156], [159,118], [159,76], [158,119,77], [161,120], [161,92], [160,121,93], [163,128], [163,44], [162,129,45], [165,130], [165,60]]
def block6 : List (List Nat) := [[164,131,61], [167,142], [167,12], [166,143,13], [169,144], [169,28], [168,145,29], [158,160,162,164,166,168], [171,118], [171,78], [170,119,79], [173,120], [173,94], [172,121,95], [175,128], [175,46]]
def block7 : List (List Nat) := [[174,129,47], [177,130], [177,62], [176,131,63], [179,142], [179,14], [178,143,15], [181,144], [181,30], [180,145,31], [170,172,174,176,178,180], [183,118], [183,80], [182,119,81], [185,120], [185,96]]
def block8 : List (List Nat) := [[184,121,97], [187,128], [187,48], [186,129,49], [189,130], [189,64], [188,131,65], [191,142], [191,16], [190,143,17], [193,144], [193,32], [192,145,33], [182,184,186,188,190,192], [195,114], [194,115]]
def block9 : List (List Nat) := [[195,196,198], [194,197], [194,199], [197,199], [203,196], [203,104], [202,197,105], [205,198], [205,108], [204,199,109], [201,112,202,204], [200,113], [200,203], [200,205], [201,206,208], [200,207]]
def block10 : List (List Nat) := [[200,209], [207,209], [213,206], [213,98], [212,207,99], [215,208], [215,100], [214,209,101], [217,196], [217,102], [216,197,103], [219,198], [219,106], [218,199,107], [211,110,212,214,216,218], [210,111]]
def block11 : List (List Nat) := [[210,213], [210,215], [210,217], [210,219], [211,220,222], [210,221], [210,223], [221,223], [225,196], [225,66], [224,197,67], [227,198], [227,82], [226,199,83], [229,206], [229,34]]
def block12 : List (List Nat) := [[228,207,35], [231,208], [231,50], [230,209,51], [233,220], [233,2], [232,221,3], [235,222], [235,18], [234,223,19], [224,226,228,230,232,234], [197,69], [199,85], [207,37], [209,53], [221,5]]
def block13 : List (List Nat) := [[223,21], [197,71], [199,87], [207,39], [209,55], [221,7], [223,23], [197,73], [199,89], [207,41], [209,57], [221,9], [223,25], [197,75], [199,91], [207,43]]
def block14 : List (List Nat) := [[209,59], [221,11], [223,27], [237,196], [237,76], [236,197,77], [239,198], [239,92], [238,199,93], [241,206], [241,44], [240,207,45], [243,208], [243,60], [242,209,61], [245,220]]
def block15 : List (List Nat) := [[245,12], [244,221,13], [247,222], [247,28], [246,223,29], [236,238,240,242,244,246], [249,196], [249,78], [248,197,79], [251,198], [251,94], [250,199,95], [253,206], [253,46], [252,207,47], [255,208]]
def block16 : List (List Nat) := [[255,62], [254,209,63], [257,220], [257,14], [256,221,15], [259,222], [259,30], [258,223,31], [248,250,252,254,256,258], [261,196], [261,80], [260,197,81], [263,198], [263,96], [262,199,97], [265,206]]
def block17 : List (List Nat) := [[265,48], [264,207,49], [267,208], [267,64], [266,209,65], [269,220], [269,16], [268,221,17], [271,222], [271,32], [270,223,33], [260,262,264,266,268,270], [273,114], [272,115], [273,274,276], [272,275]]
def block18 : List (List Nat) := [[272,277], [275,277], [281,274], [281,104], [280,275,105], [283,276], [283,108], [282,277,109], [279,112,280,282], [278,113], [278,281], [278,283], [279,284,286], [278,285], [278,287], [285,287]]
def block19 : List (List Nat) := [[291,284], [291,98], [290,285,99], [293,286], [293,100], [292,287,101], [295,274], [295,102], [294,275,103], [297,276], [297,106], [296,277,107], [289,110,290,292,294,296], [288,111], [288,291], [288,293]]
def block20 : List (List Nat) := [[288,295], [288,297], [289,298,300], [288,299], [288,301], [299,301], [275,67], [277,83], [285,35], [287,51], [299,3], [301,19], [303,274], [303,68], [302,275,69], [305,276]]
def block21 : List (List Nat) := [[305,84], [304,277,85], [307,284], [307,36], [306,285,37], [309,286], [309,52], [308,287,53], [311,298], [311,4], [310,299,5], [313,300], [313,20], [312,301,21], [302,304,306,308,310,312], [275,71]]
def block22 : List (List Nat) := [[277,87], [285,39], [287,55], [299,7], [301,23], [315,274], [315,72], [314,275,73], [317,276], [317,88], [316,277,89], [319,284], [319,40], [318,285,41], [321,286], [321,56]]
def block23 : List (List Nat) := [[320,287,57], [323,298], [323,8], [322,299,9], [325,300], [325,24], [324,301,25], [314,316,318,320,322,324], [327,274], [327,74], [326,275,75], [329,276], [329,90], [328,277,91], [331,284], [331,42]]
def block24 : List (List Nat) := [[330,285,43], [333,286], [333,58], [332,287,59], [335,298], [335,10], [334,299,11], [337,300], [337,26], [336,301,27], [326,328,330,332,334,336], [275,77], [277,93], [285,45], [287,61], [299,13]]
def block25 : List (List Nat) := [[301,29], [339,274], [339,78], [338,275,79], [341,276], [341,94], [340,277,95], [343,284], [343,46], [342,285,47], [345,286], [345,62], [344,287,63], [347,298], [347,14], [346,299,15]]
def block26 : List (List Nat) := [[349,300], [349,30], [348,301,31], [338,340,342,344,346,348], [351,274], [351,80], [350,275,81], [353,276], [353,96], [352,277,97], [355,284], [355,48], [354,285,49], [357,286], [357,64], [356,287,65]]
def block27 : List (List Nat) := [[359,298], [359,16], [358,299,17], [361,300], [361,32], [360,301,33], [350,352,354,356,358,360], [363,114], [362,115], [363,364,366], [362,365], [362,367], [365,367], [371,364], [371,104], [370,365,105]]
def block28 : List (List Nat) := [[373,366], [373,108], [372,367,109], [369,112,370,372], [368,113], [368,371], [368,373], [369,374,376], [368,375], [368,377], [375,377], [381,374], [381,98], [380,375,99], [383,376], [383,100]]
def block29 : List (List Nat) := [[382,377,101], [385,364], [385,102], [384,365,103], [387,366], [387,106], [386,367,107], [379,110,380,382,384,386], [378,111], [378,381], [378,383], [378,385], [378,387], [379,388,390], [378,389], [378,391]]
def block30 : List (List Nat) := [[389,391], [365,67], [367,83], [375,35], [377,51], [389,3], [391,19], [393,364], [393,68], [392,365,69], [395,366], [395,84], [394,367,85], [397,374], [397,36], [396,375,37]]
def block31 : List (List Nat) := [[399,376], [399,52], [398,377,53], [401,388], [401,4], [400,389,5], [403,390], [403,20], [402,391,21], [392,394,396,398,400,402], [405,364], [405,70], [404,365,71], [407,366], [407,86], [406,367,87]]
def block32 : List (List Nat) := [[409,374], [409,38], [408,375,39], [411,376], [411,54], [410,377,55], [413,388], [413,6], [412,389,7], [415,390], [415,22], [414,391,23], [404,406,408,410,412,414], [365,73], [367,89], [375,41]]
def block33 : List (List Nat) := [[377,57], [389,9], [391,25], [417,364], [417,74], [416,365,75], [419,366], [419,90], [418,367,91], [421,374], [421,42], [420,375,43], [423,376], [423,58], [422,377,59], [425,388]]
def block34 : List (List Nat) := [[425,10], [424,389,11], [427,390], [427,26], [426,391,27], [416,418,420,422,424,426], [429,364], [429,76], [428,365,77], [431,366], [431,92], [430,367,93], [433,374], [433,44], [432,375,45], [435,376]]
def block35 : List (List Nat) := [[435,60], [434,377,61], [437,388], [437,12], [436,389,13], [439,390], [439,28], [438,391,29], [428,430,432,434,436,438], [365,79], [367,95], [375,47], [377,63], [389,15], [391,31], [441,364]]
def block36 : List (List Nat) := [[441,80], [440,365,81], [443,366], [443,96], [442,367,97], [445,374], [445,48], [444,375,49], [447,376], [447,64], [446,377,65], [449,388], [449,16], [448,389,17], [451,390], [451,32]]
def block37 : List (List Nat) := [[450,391,33], [440,442,444,446,448,450], [453,114], [452,115], [453,454,456], [452,455], [452,457], [455,457], [461,454], [461,104], [460,455,105], [463,456], [463,108], [462,457,109], [459,112,460,462], [458,113]]
def block38 : List (List Nat) := [[458,461], [458,463], [459,464,466], [458,465], [458,467], [465,467], [471,464], [471,98], [470,465,99], [473,466], [473,100], [472,467,101], [475,454], [475,102], [474,455,103], [477,456]]
def block39 : List (List Nat) := [[477,106], [476,457,107], [469,110,470,472,474,476], [468,111], [468,471], [468,473], [468,475], [468,477], [469,478,480], [468,479], [468,481], [479,481], [483,454], [483,66], [482,455,67], [485,456]]
def block40 : List (List Nat) := [[485,82], [484,457,83], [487,464], [487,34], [486,465,35], [489,466], [489,50], [488,467,51], [491,478], [491,2], [490,479,3], [493,480], [493,18], [492,481,19], [482,484,486,488,490,492], [455,69]]
def block41 : List (List Nat) := [[457,85], [465,37], [467,53], [479,5], [481,21], [495,454], [495,70], [494,455,71], [497,456], [497,86], [496,457,87], [499,464], [499,38], [498,465,39], [501,466], [501,54]]
def block42 : List (List Nat) := [[500,467,55], [503,478], [503,6], [502,479,7], [505,480], [505,22], [504,481,23], [494,496,498,500,502,504], [507,454], [507,72], [506,455,73], [509,456], [509,88], [508,457,89], [511,464], [511,40]]
def block43 : List (List Nat) := [[510,465,41], [513,466], [513,56], [512,467,57], [515,478], [515,8], [514,479,9], [517,480], [517,24], [516,481,25], [506,508,510,512,514,516], [519,454], [519,74], [518,455,75], [521,456], [521,90]]
def block44 : List (List Nat) := [[520,457,91], [523,464], [523,42], [522,465,43], [525,466], [525,58], [524,467,59], [527,478], [527,10], [526,479,11], [529,480], [529,26], [528,481,27], [518,520,522,524,526,528], [531,454], [531,76]]
def block45 : List (List Nat) := [[530,455,77], [533,456], [533,92], [532,457,93], [535,464], [535,44], [534,465,45], [537,466], [537,60], [536,467,61], [539,478], [539,12], [538,479,13], [541,480], [541,28], [540,481,29]]
def block46 : List (List Nat) := [[530,532,534,536,538,540], [543,454], [543,78], [542,455,79], [545,456], [545,94], [544,457,95], [547,464], [547,46], [546,465,47], [549,466], [549,62], [548,467,63], [551,478], [551,14], [550,479,15]]
def block47 : List (List Nat) := [[553,480], [553,30], [552,481,31], [542,544,546,548,550,552], [455,81], [457,97], [465,49], [467,65], [479,17], [481,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47
def keys_0 : List Nat := [
1172101504687991822,
1325548257713412205,
1286921349038662787,
1291618658106412188,
1459364530793659959,
1349038166222445976,
1596888107910830227,
1409924807901893702,
1243026567378012392,
1220560230284496217,
1276921234903305374,
1153012844602676269,
1153130441881147480,
1153078790604294194,
1736746786463641624,
1666018501313597440,
1892036311319493632,
1673087778527024128,
1584141682710938131,
1620170467912450048,
1153265938859033334,
1153375802625435931,
1153452745890879670,
1156552292791670185,
1561958748778708994,
1274805929394905228,
1506764557486552203,
1426937816584618204,
1364998931382424973,
1342218037284178201,
1187987446648127513,
1250915478460862464,
1234042373072315392,
1240764787272491891,
1258944154316103818,
1249888606618837094,
1247601696547321948,
1153077741756863570,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1474095448425080832,
1472903578003949568,
1402158800856859192,
1721956605430522880,
1393360775953247559,
1153543412858749140,
1443863276736045488,
1406832464887142400,
1153144444799160320,
1550995029404336128,
1451654704923978027,
1336443214253902032,
1261007900136813579,
1214846008117166092,
1333261385312763910,
1153161198249775248,
1153162860294288912,
1153253984467943950,
1152921729019272530,
1152921504606846976,
1152921504606846976,
1871245645172441088,
1153642479768044039,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152922274480467968,
1152922266964271104,
1153701058350940873,
1446037411816715975,
1486647020063390287]

def keys_1 : List Nat := [
1630888651118558741,
1811922978675737996,
1686919712118994410,
1810881626350306783,
1580068940327380440,
1381776428879824194,
1394989984845995309,
1421449732127524864,
1512436518410881024,
1347529617906541568,
1222287573903212607,
1174313612594905103,
1405336526435385366,
1152921504716107869,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1693353459891306496,
1152997873420790244,
1973702537463726811,
1979332826503315456,
1980458719967707136,
1838866484913363121,
1615050038895129956,
1477435106655556969,
1526720612315650359,
1642230855540171104,
1755278609983743263,
1214035014542172767,
1153181550918195722,
1153211135726693890,
1153200201813868796,
1283615097212750024,
1480558377819963424,
1566605058220950528,
1644229479804334080,
1321806521974425600,
1280148208205430791,
1335317336787255361,
1152921504617332756,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
1152921504606846976,
2198882518063644672,
1152922495670550528,
2194378919408305042,
2072781804783271936,
1273807490160727206]

def keys : List Nat := keys_0 ++ keys_1

def proof_0 : List Nat := [
1508963408088012507,
1235251836166148416,
1406282041187953881,
1415334258103291082,
1511186618235817261,
1727179978298308644,
1308487150844643448,
1290476316969314414,
1606849877719137417,
1467204249498911922,
1153426674492238033,
1673483222277801016,
1286225237955949006,
1444624205435022336,
1217223328433146218,
1502287218576779381,
1520267781101379892,
1157760629544714517,
1297339188600950352,
1476345189752635851,
1671065559710690319,
1535222908979537460,
1312930361124210923,
1320762084526391446,
1173383654411496497,
1316426609377626544,
1324083722055742606,
1309582267639774273,
1269086116223518747,
1585575165516012927,
1454909122841680078,
1250875086691500264,
1424515209196956823,
1389576377216459017,
1493169027549318343,
1534763291668286683,
1237592790769094891,
1169954195135292466,
1445793044011999355,
1313246081904174282,
1297292067618282702,
1186772243179405376,
1361416699945959649,
1400827726955572411,
1585477251851538703,
1504308133791721734,
1271641450262761552,
1663286543608134557,
1153450871271694604,
1212682447585608870,
1458282307464254475,
1451550298308891679,
1503084077615561110,
1377126309366644740,
1664195793706755226,
1586680028422475960,
1317861608424728799,
1181172356910413974,
1329844475776756877,
1216042431367610377,
1377219922566973467,
1400868122069723364,
1245345439499294870,
1209464048112060565,
1175671525713419497,
1341183395693200614,
1363576097924538587,
1611314007584731243,
1178963679263257741,
1313223757780033692,
1409763171138459874,
1303957218815055054,
1350245617657479232,
1400827726955572493,
1337739566447251727]

def proof_1 : List Nat := [
1373703792918456511,
1446870618378184137,
1244337385179898117,
1311837306984042587,
1183487952719853595,
1364724994002842754,
1328686249989391569,
1524588581683857613,
1414377117067722235,
1727381302675737084,
1201603706178503170,
1416404235432729688,
1722967044689984897,
1414381214546524668,
1211480701580345858,
1413087347980946696,
1733896003419374704,
1908503721981212711,
1320115987741415690,
1502404795458355346,
1732787958799401441,
1415334251660185689,
1451550294436713508,
1455981231448528904,
1190192916246707276,
1505333695588089052,
1243280680521306296,
1665387455807949103,
1661957230727121125,
1496332062740127849,
1298213208782587908,
1363668359063936090,
1293777980066225536,
1417551060442164347,
1388858255211561346,
1396632983722161240,
1153450702883217518,
1680156357909566495,
1494093476361475149,
1689093178755869963,
1907444257062473738,
1320115987741462795,
1238490414321769618,
1188067464818246799,
1181595725584143381,
1471780097269986819,
1339885962252121152,
1525762802525995475,
1275671003673929177,
1189122979946133649,
1226269950213120133,
1251113531327314031,
1506494806781787264,
1319853996674911703,
1341164111376943218,
1307287640585798875,
1402080746303420501,
1178191023392690650,
1727689553023714372,
1618144908428855444,
1162180530679547190,
1238785854291380230,
1380779992026236047,
1158574127415630851,
1272833170566337849,
1908694631434313761,
1561729029057553670,
1411255270630368450,
1271638100028696690,
1157758279952221638,
1254394382652542258,
1409872288008985735,
1175569377432476810,
1791535544761997542,
1407535571696391840]

def proof_2 : List Nat := [
1234017084258655438,
1662193788040451157,
1375850993981442224,
1293777889597185181,
1410792362514400421,
1401818118268009548,
1305017447505593390,
1403122173560904791,
1678899309171507586,
1324084072303195278,
1218431646516233556,
1294928053989927067,
1383902625633870865,
1405283771883357427,
1153450702993045730,
1314008760620127268,
1156521722381495345,
1505333695588049991,
1234017571905242218,
1287076291053818188,
1494093488227292245,
1371348410172568684,
1248659493174239289,
1498576114975818762,
1211480701580660740,
1388340278995242248,
1379246241890933835,
1383902630768781332,
1183475950524004391,
1291550298386595146,
1792528447841654807,
1457368799182845136,
1320899491343112192,
1155298838198868424,
1218356776823424194,
1373737652223796340,
1227237504394227809,
1380779992145902813,
1383888297521126403,
1273533944655004939,
1309555858991097969,
1726630545582065769,
1502404795458355346,
1392979223735435745,
1455981231448528904,
1415334251660185689,
1458282307464084556,
1666496025446077471,
1248792807068491782,
1281467821803562018,
1399825857177240586,
1230862712126427194,
1378410672676977686,
1497451605945013344,
1676610235384500227,
1417880786302032983,
1669962696504069286,
1300573943278651467,
1270413250213914884,
1292664350637683828,
1153264885582581872,
1668899551419864196,
1494093478539367655,
1673483412176319692,
1913073756628144138,
1405283771838759121,
1153264885527974114,
1194725081744563287,
1314008760620207107,
1156521722381495345,
1212699990152160327,
1325392329849236668,
1281436989235937502,
1283589693541335091,
1404152235611588610]

def proof_3 : List Nat := [
1209299210302893234,
1280209898817326225,
1309556959769392244,
1248659494486007865,
1230693588076269569,
1499839039763953668,
1402871619258730700,
1287116901044080912,
1426608676005030008,
1157640609906829511,
1320299083886310702,
1502404795458355346,
1410792712823636449,
1314008760620111067,
1156521722381495345,
1505333695588049991,
1675513332534603425,
1298241797293645836,
1388976917712260099,
1416404288880745560,
1402914385160160363,
1324083747940756621,
1212680092735637531,
1292676166641308683,
1398740493070882924,
1495199687251377174,
1291448373305496713,
1414381214546522618,
1676610235384463874,
1210502377889728527,
1730578773674353763,
1402914718939850772,
1722762464717725715,
1409875414045999406,
1176599488015685864,
1732787958799721477,
1499703403602810320,
1300500702346399755,
1916360943738069004,
1502404795458355346,
1410792450486698465,
1455981231448528904,
1589868730253458508,
1190193000021494986,
1176599694932196572,
1320299607323108357,
1283564473430433866,
1377064737813158928,
1309556965919279117,
1384090853313797386,
1661957113668443401,
1235205730463846401,
1291783770541964310,
1300584955342079032,
1363668359063936090,
1360291665753076917,
1667673369737645222,
1447068439974189161,
1378410672296306872,
1500836887617655904,
1671236012556263786,
1676610588980056067,
1618144908429401318,
1162180530679547190,
1238785854291380230,
1380779992064102543,
1400655882056965123,
1158574127373799695,
1247626886552131897,
1413137441296070730,
1167774896383751237,
1184779877838252146,
1284865101323878907,
1255472001928136132,
1538538930927839321]

def proof_4 : List Nat := [
1285915257240346747,
1610242674239106177,
1362852537649255488,
1271641449867567286,
1585556545437110728,
1261228099929060618,
1496660737312165941,
1412386897201073260,
1502198165057989067,
1286979530721853752,
1281526090773500051,
1248659409481093178,
1494093439805211658,
1498757802427184471,
1467385859908359263,
1374860274064187888,
1494069692857530594,
1246868301878105282,
1497525041438478411,
1238732960703746543,
1272820390891148431,
1156611646509315105,
1301682178743237668,
1251023327732146641,
1588037155432883351,
1642082489074882624,
1536281937586657781,
1375874342981101681,
1390731711487208730,
1613646589368238188,
1640674899069568457,
1454058185650467293,
1694820652074371754,
1227237504396280832,
1337726401378434269,
1355881691747559615,
1917751693883243713,
1494141776565521632,
1230684547368306882,
1451410570421197943,
1291544748383820039,
1218532912345131147,
1190208204605346932,
1479767839466555477,
1157763385814327793,
1261152015493377332,
1383938988044271825,
1273678865441506571,
1339005264199947377,
1374099376506621383,
1614744229809382497,
1617302686777141706,
1470923689606564912,
1152956696711401656,
1455981231448794353,
1458282477176110156,
1211480701580543156,
1388340278995474720,
1453762382744996944,
1280266123337737233,
1667673567168397596,
1244301304068677880,
1668985180507287916,
1207418197383506106,
1694820652074538291,
1350197051247304704,
1232863913830343949,
1158574127321264361,
1272820390891148601,
1336692411833021473,
1389574180153878726,
1211564065811473605,
1559496961480208505,
1470972047320426757,
1284779399630246073]

def proof_5 : List Nat := [
1540307187021178308,
1922455728118847559,
1156611646339158325,
1204755952291896356,
1610585772683038849,
1526108024437346368,
1478811501007915481,
1643195230978396664,
1294944385699616790,
1180089371886608607,
1341068905110941907,
1401863233051550939,
1499822117213207004,
1176599488015686045,
1194640495898584069,
1281437113998691331,
1283589873783476341,
1388579280971146285,
1159685915298507981,
1314009043189331010,
1589868691478215844,
1190193000021494986,
1692286041521929436,
1228628675694955545,
1492947916143510690,
1374808576667750422,
1359253815538687089,
1447178522278879289,
1666447855436634113,
1382891054224722996,
1408529475121015889,
1320770866964329478,
1410184418454332745,
1191296943100737945,
1298284690377484698,
1677843949854082355,
1795129823683866810,
1153450702993150064,
1385284931526087711,
1459410700491330615,
1371348771011676308,
1728269595213680698,
1378530582414443833,
1455981231448528904,
1327490071494016076,
1415334251660185689,
1370418389935228010,
1463296597945711669,
1495199771119631488,
1408529460967329036,
1667627300643005473,
1285840564715148362,
1373599268531811655,
1228433152257029269,
1237455474253702301,
1723783785325085861,
1359304393115148650,
1671235929331995909,
1668985020282577080,
1676802649987531188,
1364795696861080761,
1364808026821821606,
1187824918514267444,
1215072916892292117,
1319853996674911269,
1427768687976371314,
1166477431942665259,
1162182785756358143,
1208300783006724102,
1232863913830343835,
1212806598721906921,
1239834826273482207,
1336525741991482437,
1248054579559422179,
1190168571565576339]

def proof_6 : List Nat := [
1470589185505257593,
1271700806355182777,
1338768730837353926,
1504449698116705361,
1249953605713154231,
1365218627552470050,
1187824918514267444,
1215072916892292117,
1319853996674911269,
1218437007081067634,
1203753289782644852,
1252230830956228649,
1337726401102487783,
1380779992026236095,
1355619885783260163,
1924729216628217025,
1307387496456408261,
1164280646299905109,
1157589020047317297,
1280279284069456174,
1217299295694270919,
1586894459318239352,
1196938464142086367,
1175643265893951723,
1361250463305099492,
1618257026887040128,
1535851230268982582,
1339891692950056394,
1643868070185507283,
1591240720898882825,
1403208837255716046,
1155670409423769872,
1162222493802751170,
1272562851496658950,
1154334764953727009,
1472770684016058566,
1157927791821334624,
1280222984969233710,
1153450702993150641,
1498576114328746373,
1159685987045164345,
1190193038785475650,
1505333695588089052,
1661957027922198750,
1365219000363106874,
1675592450667774357,
1374352436323468595,
1449324624856947922,
1495199753699638294,
1665387471843705093,
1374856086390514842,
1153163562738393240,
1201603639366462547,
1320762106268769525,
1182351187508359191,
1390513012822118728,
1397386049312898177,
1305284240128183456,
1286280546473880891,
1452411086185121980,
1523449437170544823,
1616933202551826617,
1412390085854353456,
1299798006733033931,
1375482803727524990,
1400947361142939800,
1215003230172736654,
1715000686887294318,
1710578485385391153,
1712812710332326222,
1316241886364033313,
1302701699892477054,
1277968173433572376,
1397386049312928901,
1269025649484666543]

def proof_7 : List Nat := [
1588943942186014384,
1582238325874754851,
1306211228285494521,
1201603481669101775,
1286921310298070261,
1318477318803539981,
1255467669173504002,
1315107333813195858,
1404152357050149006,
1392938415201405976,
1273598509781839015,
1725126199223655757,
1729597911628650641,
1301900932663474312,
1735032795577738349,
1235284945801435259,
1371348829974153229,
1252007506081214473,
1373751977110467675,
1313027036474204672,
1323201817315639777,
1327490414931911725,
1680156574826855477,
1399677431545183361,
1683565752685268128,
1302701545220097532,
1285826221529253911,
1688017654631210163,
1371348796890531853,
1288235314704394526,
1692285834605418909,
1589869065520286745,
1314009160453462024,
1327490187356501058,
1201603525509069189,
1500456401818352652,
1300500210156599391,
1325214024398752848,
1375483000225490251,
1320762106268738905,
1181172594766989885,
1329844475776756877,
1283646966827468823,
1723783666121909405,
1375851331143796738,
1386114243630292998,
1197032812181772484,
1498576114328953929,
1186775911207764015,
1176599933133134916,
1230862710034719749,
1494093488056245592,
1375850993981740080,
1496332064831657097,
1614540797129415742,
1931075628394903647,
1502082621331673295,
1296041833597501993,
1370418134265593903,
1194640610386007071,
1293777868595448835,
1362543522130091274,
1207417836558994490,
1676802642478908564,
1211480514786283742,
1645193153093249364,
1616924411829631094,
1296041833597501993,
1620190177060223046,
1370418134265593903,
1611206943930709100,
1282463965479294009,
1290411425562493113,
1279165622963444880,
1378219568712279113]

def proof_8 : List Nat := [
1213735716095682560,
1385189264464275556,
1290342866220275842,
1387127514382671979,
1498576131551433774,
1610179076377859083,
1153529867714056496,
1186775911207764015,
1176599933133134916,
1196989970425111557,
1499703513198152707,
1213735799929333760,
1377099032342859919,
1211480701580345550,
1470643206151756064,
1383902625509090321,
1288238540429906163,
1206046802273936694,
1229515759216091616,
1158574127606417799,
1276900706174553401,
1167636638161149044,
1155618658487130226,
1266731000996562114,
1434844049441826903,
1283661149972556913,
1481993506570527869,
1539417614665650485,
1235422472727330070,
1426965981850455449,
1265731565177026764,
1287242570247718097,
1319724155513753746,
1392811926132139318,
1288557309635620323,
1173617685022448029,
1212938352199761311,
1342409144324582879,
1530404005962845468,
1214987885916355619,
1251324575651965135,
1178941715842612375,
1325342574920192156,
1436957510206721129,
1454966372779104749,
1223260814391297107,
1448358080478911895,
1497083226982772786,
1398616608249156727,
1153529977111722172,
1406282487835987013,
1593223167258852516,
1190193265210981394,
1732787958799598772,
1247508388421020923,
1667627180425825548,
1726168821500712171,
1359304322333481065,
1192450184770152634,
1410847185372748944,
1728269990380412138,
1213735896529397760,
1388344597599538445,
1730579050896006219,
1733896280632155528,
1316426606028278012,
1417551006509792350,
1309582265510116417,
1269086114093965332,
1397686216399482930,
1394006668215535983,
1493388022609396200,
1153529867546093794,
1406282487835987013,
1706014850663546927]

def proof_9 : List Nat := [
1610418435017271414,
1565189410157466710,
1699241440423529765,
1414506844461200390,
1316426816514181372,
1277968005363616111,
1264595751508516030,
1397686216399363251,
1502082569731637528,
1327490071493870121,
1693405297003128090,
1593223167259079800,
1706014850663480338,
1374358951521575963,
1230693474469349679,
1237455335557504093,
1408680239321696485,
1723783978617715734,
1661957029975182420,
1696965427601725497,
1475033663008982709,
1210632969727823883,
1703774855612128399,
1298926984436804622,
1328587310927862871,
1315107300624679992,
1469572077952541849,
1463903278363817212,
1699241438259268876,
1612289188646247486,
1194962833051257066,
1207365052290687381,
1346707500214609990,
1495960398779704434,
1775885435636157742,
1241193611709709312,
1447963511309216821,
1288557309603245545,
1173617685022448029,
1212938352199761311,
1342409144324582879,
1331978432443059484,
1416633963529690151,
1153155936161965543,
1198052125836488086,
1266735459052328054,
1182275335181374663,
1493502934843108579,
1184977995057625307,
1436903735564639739,
1566286443574249490,
1347824304214016210,
1354568825583061129,
1468412506563542119,
1616924360230356670,
1615681818603815465,
1413087371794107537,
1608951811034711234,
1620190177060223046,
1706014850663546927,
1459524810263777442,
1377126312762756364,
1699241588424820884,
1283589900941548606,
1285840803863922690,
1195786367260626945,
1192710712010542149,
1696965597212130487,
1701492290937310292,
1707083314272359643,
1400674479285444628,
1302701602459763939,
1309582267639774273,
1395411208314655918,
1288362711243253140]

def proof_10 : List Nat := [
1720449848355979264,
1217223302661250320,
1288363897893480565,
1194913018682058038,
1301181499469005205,
1459412813069414632,
1465154220097591598,
1505333695588123810,
1410002773333895323,
1497691188910937099,
1288159681406080055,
1194913018682058038,
1229515758964782485,
1676617925978537351,
1218352403694264491,
1351380214004028531,
1520184067026632133,
1318931532344537365,
1369429811951471841,
1254394706344957435,
1595556769130083463,
1233059854129838225,
1727325480962155753,
1678006899832147054,
1466222347228102670,
1539105507986684208,
1260219726516486429,
1299598595014529333,
1153264885411470640,
1386043397024012561,
1293786657906093071,
1728529148790726854,
1414379318509015349,
1153529977342493178,
1620190177060223046,
1732787958799892527,
1215003777682405471,
1575379602088435724,
1725325808741277696,
1775885130863347910,
1646291415039380480,
1620426228394899598,
1231166080715748470,
1194913018917451843,
1232188725740486037,
1188280718781911070,
1181595725584143381,
1216107155561999875,
1560612884018483313,
1469527396306915531,
1175693584659157201,
1174341191792106730,
1588981223732542981,
1332501610185794001,
1225428877820568615,
1220890114115239992,
1153052646360344884,
1468391316164559928,
1376408989948028057,
1153529867523113090,
1176600002956594339,
1466222170791535621,
1415334251731237302,
1723783622249535903,
1610804567524576325,
1471784572320569406,
1410002853798471988,
1299848894550674543,
1646066257908326704,
1620611164319806606,
1222033779796974710,
1188352218190877999,
1160178441760602133,
1394267812760021080,
1544056457515139467]

def proof_11 : List Nat := [
1283650198873062529,
1385265099619591293,
1802980662269324657,
1300059465314730381,
1205839394332860720,
1221945551454502368,
1194709989426742575,
1229515759216091541,
1941611841795934599,
1799283817300838598,
1543733285957466319,
1499836239550889089,
1432263655429399834,
1328901952914050329,
1342301405949464776,
1168727155038851356,
1495968033390273947,
1286233991519983736,
1228433209084159133,
1608951974216303646,
1186775911207764015,
1176599933133134916,
1156596225397810181,
1290451857865679943,
1500836729571038286,
1472862124673231886,
1410847183316487503,
1565189322939196489,
1408529466527927589,
1496465768490464262,
1153529977044697594,
1726168875283861514,
1611231030014136482,
1608951892575079692,
1620190177060223046,
1732787958799892527,
1217206710069939345,
1615682007595104958,
1612288670103503936,
1192711033237775431,
1728269797120058591,
1402914718939850772,
1414272622604083219,
1608031901126646268,
1229515758783473052,
1213122016151882119,
1315089693824542175,
1235364078353981479,
1220926299320627609,
1237426768620828024,
1163311911502151911,
1258782504763039236,
1205839394332860725,
1400655882245759456,
1620615308040546575,
1329761531470133366,
1184694124446495817,
1944926244204186107,
1454755049644394800,
1326529040268575827,
1521538342186936777,
1320896096355230925,
1338777542204696061,
1945842291959746641,
1595556917282892931,
1233033076082489489,
1169976123016564969,
1283650198905576571,
1263375308491424893,
1445951437131851997,
1424493482025031881,
1385632238962685193,
1608040394717968585,
1191334374621619510,
1164273998130845785]

def proof_12 : List Nat := [
1171185520260206897,
1288557309901971575,
1173617685022448029,
1193798053783436703,
1265851793284285669,
1342524603588677687,
1235155249912611100,
1775885435804008002,
1164273997723259904,
1206286344535425329,
1229515759216091616,
1158574127606417799,
1156342281814465849,
1153260158912111923,
1313984580245618074,
1608040394717969090,
1191334374621619510,
1164273998130845785,
1171185520260206897,
1288557309901971575,
1173617685022448029,
1212938352199761311,
1193682121322948063,
1469639676416165093,
1342326770952573137,
1332196897028312348,
1235356331751378983,
1152949093865257369,
1163468085107117466,
1723263543481037312,
1775885141705728224,
1167685784451732480,
1159774797564073074,
1171185520260207101,
1288557309901971575,
1680140864918235549,
1323056695612554369,
1948032566327140479,
1280364880620181806,
1271428355194143175,
1592129331567792584,
1193743377973404879,
1383985067463001317,
1350211295781249291,
1567578441679674588,
1597652412771228052,
1220925471325536631,
1608040479620858267,
1461558817150261378,
1665330279233949718,
1949569900565726238,
1775885141705728112,
1198088360070272000,
1806278812448621975,
1323067646712048943,
1390896819656089727,
1158574127674604827,
1229515759074690361,
1486642104618731911,
1415663223688075632,
1295984725651191058,
1805375033364740169,
1775885141705728581,
1164273997723259904,
1158574127674604849,
1949160958592618809,
1299732817274726512,
1209472210491188534,
1183491330558494940,
1167685784451732633,
1164273997800540274,
1171469418672214321,
1206000476109185143,
1229515759216091616,
1436049104637544839]

def proof_13 : List Nat := [
1170030020553400811,
1543651807890357376,
1297486471832512814,
1431469581435689234,
1169097584305845315,
1456006284430234678,
1448007422950084659,
1377139501563921897,
1428787043620868588,
1210513948518091927,
1608225217566785226,
1288369243101124796,
1661957027780481059,
1248659621195899938,
1699241433833549014,
1359254094707022864,
1186775911207764015,
1190193195387329604,
1607008834343339188,
1461559344040999989,
1665330279233949718,
1262349789586492629,
1676980831229790558,
1701799008615322704,
1194630516328250605,
1600140206722292880,
1594494513167361097,
1576326231730055168,
1217199009409606783,
1514616275503213785,
1491062540568170704,
1687050729989097724,
1556115028204419424,
1560149860754129377,
1213735896529457437,
1685858397438711254,
1552271229775615685,
1961655240075198852,
1356709981849782676,
1167685784451732669,
1164273998071190642,
1452858424133959985,
1232188725740485815,
1272723211795107870,
1158574127373799457,
1807474289080038713,
1195707976556529896,
1386140305405910021,
1492258575342577963,
1531619362684965187,
1683639900768184699,
1956939048888525183,
1361355197252912431,
1323134900524563643,
1373717896425186431,
1640846599157665225,
1385164961749247453,
1546162088547882354,
1685777268946447724,
1960714292896149607,
1235523687239647643,
1506767606998704166,
1157944311341556183,
1243050684059036980,
1299507596274737044,
1386183996278626608,
1498757615556261023,
1493066973683438884,
1289298570895367448,
1245345439499650358,
1190420354062908565,
1183626759775463509,
1212027957717010585,
1202591959809550419,
1376415961995859091]

def proof_14 : List Nat := [
1323071092327402778,
1204751502548155514,
1156551084874997797,
1157680558687400243,
1481741464051435828,
1428154639717599438,
1429331151670051883,
1210909757683031191,
1299931823861681296,
1192460274528462134,
1191415408962319476,
1164273998130845785,
1182728417740640561,
1206000475807170787,
1212938352199761376,
1961485892505038303,
1423214499984434580,
1343415292588588099,
1184977995057625363,
1297345905839572475,
1731797972098827567,
1170036771168247920,
1277943935298231424,
1249915186239769635,
1538317927134243045,
1450401026558491880,
1262671738088556595,
1436819830157286555,
1499363568758344722,
1223996763389076790,
1447963511416174647,
1191334374749138409,
1417599298548275289,
1198088360182180325,
1232188725740486039,
1213050516732448798,
1474343108315473375,
1530137559336919508,
1250260311277206563,
1590220447611594981,
1423537834827973079,
1392985607169506371,
1377231171514036707,
1456934541248765420,
1531383546639493263,
1684468729621021051,
1685627334634419585,
1453654571465488487,
1402270158652014043,
1186775468206250098,
1693405582559943748,
1692286170187191327,
1618050634999139353,
1246428499271606581,
1611206842755666977,
1496332492321557530,
1210501969242223622,
1217206710069941326,
1500837195783838795,
1499363875764988942,
1229507181867743236,
1374808525063130359,
1696965597212384369,
1723964097026217008,
1195786367260844032,
1386184040208436572,
1728270074300830806,
1733896280632153307,
1316426606028278012,
1414152525597342814,
1389764008033349682,
1277968005363547406,
1266828861758383277,
1399900634763865222,
1289406625728905496]

def proof_15 : List Nat := [
1167685784326153347,
1159774797293422706,
1171185520260207101,
1264538559724957815,
1251016842346037305,
1161143775107573911,
1195876178132497412,
1206155837846889693,
1438340456872203744,
1331984909255910774,
1163375009938288925,
1258915642099125764,
1180162150137626847,
1302817011183715539,
1349066823286391949,
1441265263712540773,
1379551982642247973,
1775688319276411601,
1155298662826413056,
1212027957717010626,
1198088360182179923,
1224006163078623639,
1237420228836603959,
1254418616029481191,
1185577007793162375,
1228684497016374415,
1232863919225184263,
1229515759014680809,
1213122016151882119,
1153371978496763359,
1423214499984434580,
1599025290251695171,
1244376704464454873,
1245265279536304219,
1586552641887322261,
1226148992041124350,
1203742174505776239,
1399611375937042639,
1468414669079575765,
1153529675324297938,
1371348407977889827,
1286921429473905716,
1309556989474790440,
1210502270364474431,
1323028186768055371,
1157433133795253338,
1488484923304197149,
1156527246698093635,
1186775704963097671,
1723420050974972996,
1564014820197474332,
1375851027419587980,
1403122223854015609,
1389835493581414400,
1386184151881783369,
1277968091458966560,
1266828861758383277,
1399900634763865222,
1153529675324549400,
1514616301065135203,
1502076261376252991,
1617926969812625449,
1157433150135383337,
1186775621201785894,
1693405582559943748,
1680156574826855477,
1611206842755701776,
1410421077303424236,
1199132920878676004,
1728269893895611465,
1235252226752401408,
1515690517445536985,
1179964001998082057,
1404100693733020875,
1390512916071312720]

def proof_16 : List Nat := [
1307360421241535882,
1269409492909569157,
1264561632275698862,
1690290728744742155,
1722879275076902202,
1194713351021175939,
1224417316982328725,
1199424372229552183,
1161256910854360362,
1232051535541728260,
1206295117291393054,
1194020177087354336,
1203630077898741966,
1166882082427059241,
1345896790703375871,
1370349972039465326,
1733319614782424153,
1275671003673929001,
1347824304214016145,
1354568825583061129,
1379551982638071911,
1153529675728182995,
1320762085006874186,
1298376145958390929,
1157433133795269719,
1488484923304197149,
1693405387194109135,
1565189440003341365,
1560782171139037246,
1377086732508417317,
1408529493349436485,
1406282204461921286,
1373599237136386050,
1318521230507341863,
1197970923009341825,
1481815590708656347,
1409945793110091994,
1232863918792420582,
1354531329601274089,
1175764099428022375,
1421103561068192994,
1385175771247733866,
1153263593515536612,
1298376145958390929,
1157432931974798423,
1401787331942431773,
1404100693732927529,
1417551006509724723,
1307360126609607704,
1266828945545899154,
1293777868453876992,
1324083699609914412,
1387127439403196523,
1153529675728507068,
1320762389491213786,
1730578586868513911,
1210502270364474431,
1323028186768055371,
1160876791252179058,
1415334251665454088,
1186775621201563655,
1693405582559943748,
1411397450091428917,
1574286684294897363,
1386184040208439369,
1392979526505755807,
1735032674624769441,
1252007783261794313,
1281467821803901174,
1283589909385538862,
1373599112621131778,
1406282049613007941,
1396488870203378772,
1968206587022058627,
1526799469056819706]

def proof_17 : List Nat := [
1217223332725945796,
1776101858575706229,
1369310981854883840,
1155298838198956486,
1245345439706776770,
1185577007793162389,
1396358917519361167,
1329856044394997891,
1541488975187863671,
1289556851667725519,
1202908644918047125,
1161936472696202387,
1173617685022448029,
1639330246931029407,
1312958964332377298,
1226269950131339421,
1303932923175638127,
1235353388178358379,
1594725068081226137,
1724056330016143568,
1325214018054390313,
1157433133795255418,
1488484923304197149,
1156527246698093635,
1186775704963097671,
1664291614168063044,
1287076702526185500,
1281468000082531413,
1611206905043233915,
1283590100467549331,
1375850914582300674,
1255467679197776948,
1320770996604734490,
1387205689235189461,
1612289107921263716,
1305017086740830281,
1328587417451650135,
1329731450620112013,
1315107166865187990,
1182351587980371053,
1281288512229047437,
1253164188019658869,
1408529459938063366,
1359254094707022864,
1293777889597213740,
1365915739491921172,
1401787169763547250,
1368148860296508591,
1160876791252020273,
1593223167259079688,
1190193265210981394,
1692286041521929436,
1386184134615370777,
1410792366676253786,
1360291810542626033,
1373599268531667330,
1232963154185650505,
1608964294383707332,
1244301364097914985,
1575379441286160396,
1387334524539775160,
1971466189205301248,
1153529664617215387,
1735032674123399219,
1283564616299866254,
1253164188019312653,
1408529459938063366,
1309556989474495504,
1502075960940817684,
1327490019812708359,
1692286349546320934,
1213735896529505305,
1730578750078248028,
1197971193402488841,
1386032401935182111]

def proof_18 : List Nat := [
1410792297778519130,
1671065473598563345,
1270239605745200266,
1289412840282363019,
1281288512228819497,
1726011249858381826,
1286921429473905716,
1309556989474790440,
1325214018054909204,
1157433133795255418,
1488484923304197149,
1156527246698093635,
1186775704963097671,
1693405582559943748,
1315107719288945717,
1404152241930135694,
1613494873492034579,
1562882545396641495,
1374826113028659248,
1375851008299861022,
1411900617533920292,
1199162789055299674,
1730579074256004221,
1375138527760319497,
1292771827739305081,
1256626480838093927,
1248976214263136313,
1207042865649378377,
1570755728451341717,
1419193540576053610,
1171185520260206909,
1281831843161743479,
1161936472696202550,
1487570039387405725,
1185577007809119533,
1181595725759298703,
1474232960149428739,
1398614477457400276,
1387181285745635647,
1492218956549727554,
1381882006408809480,
1189367377462146437,
1367268629669174405,
1368086667098282119,
1506978849988377699,
1376301723651634647,
1213735493319124202,
1576326127181579364,
1210638513422263388,
1654747810811321419,
1620190177060223046,
1160876791252179058,
1611206874949383176,
1371348407977889827,
1608963819769630721,
1661957188032512296,
1246428712103142434,
1300652083688737818,
1401787169763423413,
1368148860296508591,
1693405486257583401,
1458282756941317226,
1291423886806811828,
1296076940423389370,
1667673383510311241,
1569731457123210535,
1270317851824178341,
1566775956564350213,
1450361884456130267,
1668985466564046556,
1676802991016952244,
1818511369085977311,
1153529664705337755,
1371348407977889827,
1726011249858383873]

def proof_19 : List Nat := [
1157433133795634452,
1692286349546320934,
1217199358156999705,
1199162703835825216,
1402898220899846881,
1820601067028090889,
1192328595252684950,
1624044770670163060,
1159774797293422864,
1171185520260207101,
1687925457027113079,
1274671658886541471,
1356853656228745341,
1281442348430756029,
1337726350634523958,
1985289234414617791,
1161936472559554573,
1195961963515166109,
1173617685022447837,
1355619886042234271,
1987779611411403969,
1244218441309641885,
1207042865524376775,
1153374038853460373,
1544776532405515672,
1359103179221072931,
1166684184292523215,
1361392657807534591,
1216042682727546043,
1324571940751563889,
1485564830286987373,
1385356176979404149,
1462944575982161266,
1562822995826816104,
1564122393110606284,
1735264665761911242,
1819759370429344860,
1289413113625867539,
1297132511877399081,
1253164418948177040,
1408529459938063366,
1724056659640310800,
1160876791252179058,
1415334251665454088,
1620190177060223046,
1373759954791662036,
1289413236548115023,
1726011249858183721,
1408529459937866988,
1488485089802710292,
1492144181776223439,
1401787169763562833,
1692286349546241053,
1593223167259184153,
1297132511877878045,
1410847185372744815,
1608601453294058714,
1235251907975819385,
1411900811869651998,
1514615811502981208,
1733896098105787456,
1591119795018801453,
1580007244750275693,
1278329828432548896,
1311819771672921560,
1264595713196776645,
1688017638663498886,
1685858601599982906,
1153529664665821405,
1313957081425172594,
1316426599752772103,
1273540280734323744,
1402914284133117298,
1181172525097315469,
1283564602646860819]

def proof_20 : List Nat := [
1253164188019312653,
1318477297216910342,
1325214018054909204,
1401787331942425722,
1732787958799892527,
1375851008299853196,
1394172045722604763,
1321832003150173266,
1730578663091528829,
1821719791028708424,
1374169632974431361,
1416953164258679901,
1735032674107750439,
1286921732248134690,
1502076364730555432,
1617926969812625449,
1620190177060223046,
1732787958799892527,
1613494874953260176,
1729392592749591564,
1989566350657708092,
1374169632974431289,
1291423824958590168,
1593223167258772536,
1488485089802615826,
1286921629170932803,
1608963819769846824,
1275811856744038696,
1270317858116982055,
1388372238983702667,
1615732558225859676,
1512164277325175991,
1396673633233446009,
1228684497178970243,
1229515759215976455,
1213122016151882119,
1191332961043113439,
1737823214545969241,
1174341191792106730,
1207042865524908549,
1169952478398292373,
1324198090677215355,
1462951019873082477,
1989685186104798312,
1166993064620785721,
1172474359545115688,
1152982085549683920,
1452637517102725530,
1488485089802191401,
1157433244279381059,
1300652092171631645,
1286258310453064885,
1661957027780481134,
1361523291275201605,
1156527092254602278,
1190193265210795079,
1363668404258749660,
1261320352582343040,
1665387872544440632,
1729734542155664489,
1476212066030191145,
1453762404134720885,
1413086901502861372,
1724056359075439935,
1502076023180758232,
1368148860296237063,
1617926969812625449,
1401787514780693801,
1732787958799892527,
1410792585596794950,
1283647055919700405,
1381631039745631389,
1371348624013903885,
1199162696744960421,
1728269893895319682]

def proof_21 : List Nat := [
1375850997346312533,
1726011494883222619,
1162260210922096848,
1316297255764910099,
1302701783889706078,
1278329828432653351,
1399677352050564286,
1990873921631653055,
1153530084628786295,
1728269595213773395,
1157433133795441882,
1401787331942431773,
1289506284774755544,
1576326052154860571,
1724056374267237450,
1519209833257281577,
1732787958799892527,
1283647259984033862,
1507818691705775261,
1253226864476096514,
1515690519569954028,
1179964001998082057,
1580007244750525643,
1684976692536495128,
1513662174381315542,
1470558661767636480,
1356853655853148345,
1161143775126383805,
1208300783006675972,
1355619886042234011,
1221015629238162625,
1823369891738301816,
1990757324665639118,
1217299295694270583,
1218428408246066293,
1351133107301960819,
1527231876244409797,
1740057686366738887,
1377511599569906147,
1512084169004836586,
1356853655891110009,
1185577007793162429,
1228684497054240911,
1532681045547163655,
1355619886042234181,
1438217625695976641,
1404412253807125878,
1729610052447387689,
1170015810860837263,
1362631809542050939,
1276908057985605814,
1383811418508467316,
1325272486358838480,
1397674165311386729,
1339208639617197371,
1271638099922102727,
1521184398203163080,
1255812933116806342,
1614889265486259289,
1492327797260239306,
1395417912609738760,
1512905125244798349,
1352300412690106775,
1741896941504254229,
1234292330467649820,
1664903612756971649,
1385296808578085262,
1281274687891317189,
1350197021180435766,
1232863919104632077,
1188352217916142825,
1473839376180246549,
1326811580804359636,
1803001372622411861,
1204822379075951990]

def proof_22 : List Nat := [
1401816189196626049,
1666028752816216536,
1161143774966490519,
1195876178132497412,
1512234339116736733,
1266732019930393721,
1346974590276119751,
1529187579048495218,
1470714734714275023,
1350161990482517177,
1272794710979809549,
1338907388537958433,
1362626140253249617,
1616933202635710650,
1498707043195055152,
1536232396220963281,
1562885550209610865,
1776107447191426153,
1287348935586020352,
1290449547649310847,
1185577007793162377,
1228684497016374415,
1532681045547163655,
1229515759014680901,
1993295534763297159,
1223129904122429849,
1817600751076155478,
1329906701336511853,
1419066615728877641,
1284865101441230141,
1994196692760528324,
1381488305323065663,
1596943144007861637,
1816502692497398895,
1996721616281958507,
1383960886573774222,
1273533984383452427,
1299422759829514353,
1298987592566582396,
1513785619469828320,
1615681818687994381,
1289506385657122056,
1502076364730553381,
1617926969812625449,
1186775717882367183,
1693405582559943748,
1192450600140766261,
1410847185372748944,
1610037415480026185,
1253338891488180395,
1416404619581688858,
1179964231504105481,
1153530084418370654,
1388372084487684620,
1215003537286900941,
1289506436346702862,
1502075960940712997,
1617926969812625449,
1620190177060223046,
1298987467933813829,
1470764149550214159,
1613495127429389495,
1824026454745242801,
1194713184591193600,
1281482096169410965,
1337726350634523958,
1161936472696202431,
1173617685022448029,
1314240215661425055,
1198089149575346231,
1359409788519634327,
1153529577201542183,
1226288017963483732,
1386184134615117083,
1186775468206767525]

def proof_23 : List Nat := [
1502076265675758660,
1160876475536418857,
1617927199562808349,
1307304073149705265,
1296041764916978715,
1677714556879000613,
1388372094057766976,
1615732624003032156,
1610037306021945072,
1560782136802654379,
1371348408144698469,
1379246300194869249,
1381631039745687973,
1292676142455711862,
1153057181760312661,
1565189100780214334,
1371348408144865539,
1296041764819505153,
1292676247681352811,
1729627920807339147,
1298721469085772084,
1205274763691368448,
1258779368452262949,
1157993572475081753,
1181073408379594038,
1388479230485056990,
1153063666187550917,
1194630710492714080,
1161976496136702979,
1401893971776509043,
1504206900173265927,
1397386051476110465,
1266903498492260406,
1316264162067848316,
1302701693578024192,
1263542415120435401,
1153148142941904063,
1194630927389598792,
1565189018120145923,
1560782171139037246,
1377086766902764737,
1281463288534946993,
1487880350835667974,
1371348829974348962,
1387127592302350337,
1500836731783533664,
1733588128792839232,
1179964508657422345,
1505333828813607967,
1157433120833984516,
1401787319036707168,
1277968089107010592,
1395206737772027070,
1266903587795078335,
1483091969277463809,
1298294561155070153,
1173617722572300494,
1275903021795080607,
1449172946283173009,
1199335227732908439,
1185580370431581482,
1189404408749791375,
1226555798540279941,
1341099778073884783,
1368027775868399835,
1314155096643482723,
1172315871045223711,
1647315923722687689,
1735673778538678391,
1153370326677184816,
1611452373154446397,
1693530810905302062,
1593261640461082643,
1503655164373165061,
1614540797129421944]

def proof_24 : List Nat := [
2002007322525988959,
1384998851555363865,
1591119777864090008,
1158677961253483609,
1496499250765552647,
1608951974216377859,
1194630815983729783,
1316296968987003907,
1620189899997453415,
1305127018493766992,
1584659479138544786,
1213735896529079487,
1388344849028191702,
1379246392454970511,
1504206795033597023,
1285896763049373826,
1484157189839159594,
1464011075823950048,
1510411217919935608,
1296041960067613858,
1194630721447175240,
1576325971397889027,
1388344597599541262,
1379246422518693007,
1504206795033597023,
1285896763049373826,
1517023759181327657,
1464236943645928665,
1335317727818155128,
1194913018978455857,
1205160684081503637,
1285921938265345061,
1628060108059599994,
1305075368227622356,
1253468552356375773,
1826567391784192413,
1219373811349062043,
1189281364381399185,
1226449203894444165,
1341099778073884783,
1434702439004508379,
1375906872681495665,
1261526102925510936,
1432446198361440465,
1525815393986392168,
1308409133934305753,
1309944146489921739,
1154571009548880069,
1505032607721879750,
1384999046976050486,
1205024290065516544,
1157569348885285925,
1165430917123294516,
1432374582807042100,
1308517942560834664,
1288333505497207540,
1494136247017486465,
1666495903129755654,
1371348408149151990,
1175445336101163009,
1490751141665012906,
1489892577331141734,
1285840490392259981,
1228433003123909789,
1608951989737325598,
1512323312523828487,
1616792610041917014,
1747534318307172607,
1587649865383823569,
1438976195281683850,
1261444632673302921,
1550804191540393013,
1185988637138110852,
1180089372009076879,
1317451529203025107]

def proof_25 : List Nat := [
1354566644893160587,
1480977631910545511,
1378430507715719553,
1280265841953339589,
1271293960222092426,
1288333505176787285,
1290411036041754753,
1377075736122358903,
1281468093623115925,
1378430450406721538,
1602416208702029841,
1230862712126427194,
1597887354727965950,
1503084498717283374,
1605753518168622354,
1827449217598120310,
1405310192086009223,
1490691721657495778,
2005486310477860883,
1237555745602425013,
1649858168293389362,
1287133823891840375,
1293659131806624130,
1419818160060890169,
1413350962328925583,
1398412841997039685,
1378538222984935743,
1491827490547926416,
1275671384651153731,
1726841852708092049,
1153370326677184788,
1296041820900619791,
1290411226066717890,
1252007783261508644,
1377075733056655606,
1597887385889520833,
1283590081514540195,
1285840754860820482,
1228433055899914241,
1345978395881717215,
1158258757404401963,
1355010879617383453,
1592374744436679730,
1571290198859695703,
1270390141756764290,
1184946086436004347,
1351210899146616904,
1464155925434655858,
1153370326677586040,
1728269595242392680,
1726841839312749730,
1495425692418446938,
1153370434341822979,
1618016440566161451,
1503084077706082329,
1212700187690318909,
1615682091279768676,
1490751294816968708,
1733095027537631253,
1612515305043649020,
1209459636982295552,
1319854108312004841,
1230738401876043890,
1454875987279902787,
1415559092150233171,
1287236811574321433,
1156339936076766335,
2011109060566440243,
1175660523076804817,
1197048525931785450,
1482023399640270046,
1452973959171011325,
1464155863462918273,
1661957027922198854,
1608952193304692738]

def proof_26 : List Nat := [
1199163002913422455,
1451550093343194124,
1161976496136914953,
1456276081097065848,
1247508419115906137,
1449325041549515913,
1378430727541166081,
1447068576183829669,
1615682049585241188,
1178956185458669943,
1495534166336686101,
1221601837332191352,
1294808165574022447,
1157881424436532247,
1162256402782093622,
1388479120974875654,
1298494773195581826,
1205052661281423360,
1162355410258103333,
1513538301124215814,
1157584001170449811,
1726667568092101944,
1384998851785722999,
1497525310793867762,
1287348935776597487,
1156339936076766335,
1160178441465747763,
1370439087241193560,
1154481941707237743,
1172282026803820740,
1165366984151498960,
1534026921865656629,
1177020600898285791,
1747727718093483030,
1157447436244933010,
1577713468479405366,
1601581932686151161,
1384999008568730372,
1286225477241299442,
1651014605502274682,
1319650538669021460,
1155300910567819378,
2014795232350102722,
1830739657709749764,
1164523016989809968,
1307624019430754388,
1168899609085345991,
1172291708537580598,
1594620058337076990,
1596874059513397510,
1153211914468720758,
1512323817119196232,
1300628124160005166,
1175445322481202357,
1694513600434318633,
1735188985493654925,
1180354871632924880,
1158677867919800345,
1604709066490267000,
1601249859157032418,
1243280525772460216,
1667843079829670992,
1725093548886873193,
1452973956801112380,
1234123852817315969,
1205063879142420521,
1371683640241773605,
1424397649474409603,
1256563685090980105,
1440341694453223481,
1273732645948245313,
1524607152131567729,
1154336860822293612,
1177771658246698180,
1184793281575516463]

def proof_27 : List Nat := [
2015659203786891771,
1161130502768300345,
1195862962684077060,
1337926792961445085,
1387674960844209343,
1492384734502904130,
1382007124233819144,
1272290018239616389,
1511459165448799265,
1547424292580544915,
1181912413650531794,
1409768956433426743,
1160876791251861912,
1415334251665454088,
1313957314459340807,
1408529459937837408,
1593261857423115373,
1390513025600066592,
1305127018493803538,
1607785298032473221,
1562882226635508927,
1487575773434943536,
1406282264451550448,
1481905526223969809,
1653087252701724760,
1298609544193534263,
1167685784326004964,
1159774797469961330,
1171185520260207101,
1234123852996887671,
1583159513885716521,
1161130502571284657,
1185580370430737412,
1162184966808915087,
2017053008675200413,
1185003065087904793,
1318830249228719176,
1153324325719368929,
1750077284195732894,
1750899116811574445,
1524588891995244917,
1725377290384250460,
1239616081436617216,
1369381647353496773,
1374163045466613243,
1576549346581701729,
1179663202854821905,
1725093548780949694,
1384999008568727856,
1166477460906291200,
1371683639864113663,
1424397649474409603,
1268008621641362697,
1214018470083469613,
1157758279952724281,
1299345679030937908,
1524982031913681022,
1329064742908609644,
1338914053445231821,
1446996885921604689,
1651775519236219141,
1163581674096717840,
1734341474819008002,
1407709474923637046,
1409963475910154752,
1174643874347352472,
1417704139333330023,
1562882545396553078,
1235251907975518256,
1507818810909150377,
1731644277807115292,
1415311395921076267,
1212699976216582164,
1514616081966228605,
1490751196250824708]

def proof_28 : List Nat := [
1493001276023417229,
1597085106756274682,
1153211914468720944,
1731644501023302728,
1604708638926534681,
1500837096950109230,
1594494410320919789,
2020528611179904375,
1663405516659247610,
1729631073369321667,
1449033618409260298,
1424825245525680535,
1201900359481594121,
1209644428173646856,
1289599596465579241,
1257704120993759596,
1154294827130725573,
2017945922819040454,
1172315884917719092,
1196955960923410633,
1378491185862316254,
1280265841953337543,
1275911911206237340,
1729515852017700170,
1193454339555984650,
1190207061023268069,
1191636638633044053,
1192887659539968089,
1284865101230257268,
1211810725051782596,
1234123853055158355,
1205063879142420521,
1286115247321734181,
1176591517325889658,
2020307880069658015,
1280227389458285050,
1178092760873391173,
1289373098123196719,
1288036099519676821,
1172282085685135841,
1420099543488364752,
1214160119302984079,
1488444369118696748,
1282645367674977568,
1631660987877720543,
1302814830414071253,
1368491305750172813,
1836454058692581475,
1441478691567961191,
1734735995157578021,
1612515304786100345,
1171383686983094272,
1394199446544221303,
1160025702730336651,
1155298662826413565,
1653273535302456514,
1166477460906291511,
1286115246944074239,
1306051670272904314,
1163620898860703753,
1280227389458285050,
1178092760873391173,
1551935503968765231,
1176794119756841160,
1165637466159415318,
1730054063138068789,
1153370640290546954,
1410792306556427527,
1286921310298039044,
1281288483236828193,
1510091684172841994,
1661957113668695046,
1734736113425608213,
1176599513301221537,
1505334092948206712]

def proof_29 : List Nat := [
1562882545396644882,
1235251907975518256,
1406282264451683421,
1469555777241345052,
2024643031208344704,
1493187886009752989,
1668126265238933703,
1597887354710234634,
1500837099120935946,
1498576501043401774,
1589869048154328175,
1156521725845837832,
1489639481398148172,
1390513300855737664,
1278038660973124649,
1694611636205350055,
1490750965373997330,
1692354533683908613,
1316264162068047086,
1302701880620064967,
1305127409902733574,
1264595713337359624,
1480841268975408501,
1412098825949816009,
1153370350299797971,
1212682282044961948,
1668924842343546093,
1498576501043401774,
1292922411583400054,
1597887590799881459,
1289173483147876460,
1671231360270928965,
1404369144171090981,
1664470811188628693,
1619044510306905127,
1591249535245883410,
1604795818158736443,
1501955305628820534,
1157433120833687870,
1401787319036904479,
1390512916071414899,
1305127018493859241,
1686059535077354642,
1480841060995402943,
1289612211885741312,
1248659280707931333,
1230693588076473558,
1212682485966972158,
1194630710493068525,
1592042589127062743,
1316242280307251221,
1604795818158816382,
1501955305628820534,
1157433120833687870,
1313957386729784351,
1302701891032151078,
1277968366552960024,
1397385971952131262,
1273540235698333206,
1480841060995406972,
1483091969277469934,
1678937103869421769,
1381630918728484246,
1602416208685155435,
1194630870794032139,
1192450376779314391,
1230693391695060202,
1271293962546650205,
1608964165683428374,
1246428866688442487,
1699241841104344097,
1666841360363471882,
1620703748250082912,
1159686116846497792,
1314008757602491713]

def proof_30 : List Nat := [
1607011331904599106,
1603501703646653839,
1157726887016194052,
1708522343788490806,
1316264162068233331,
1681436377552747690,
1209504798580282400,
1305127412227489377,
1274246324103111811,
1483220405874429119,
1485308580458702062,
1612515305045010633,
1193588168800345088,
1293720634821558501,
1172315885093875921,
2027870092358906057,
1155387710469056711,
1192458961464341619,
1299428258379575417,
1153370326677178978,
1460455032537744810,
2032735613758858275,
1388771580893584899,
1228432665095570838,
1699241434060131541,
1192450488459648100,
1161976496136887530,
1401893971776996405,
1618016552530351307,
1155612454089631943,
1489793199304480786,
1404135878052669818,
1390512916071232614,
1305127018493675068,
1488170527558347922,
1266903587795078335,
1586713336053083916,
2035901225790471484,
1153370640290546808,
1283589873783130722,
1225290546691966378,
1387334610621779110,
1611452379572526180,
1608952197503034440,
1285840662593793128,
1726668096655154353,
1693531035324124941,
1503655138692194323,
1756404298256120850,
1610375956925825541,
1174841541291041074,
1269343422184979480,
1157881421215307143,
1207266104183882030,
1734341571641517126,
1727577409003510268,
1618050621906092440,
1722637186866088985,
2034640846980493433,
1698191734529831317,
1677929938601236790,
1633680967202032012,
1423214499984434665,
1297567985794458691,
1435865433661185327,
1576265490639099358,
1696046458225114129,
1547417695511027903,
1280647485173529033,
1388747444087847697,
1153370350299798016,
1212700082427696174,
1615681818642928651,
1496332062613102012,
1726011249858713112]

def proof_31 : List Nat := [
1246428795832169708,
1286921429474317547,
1199162994296595883,
1600140505376095244,
1300628220816690287,
1607011431252948149,
1609772414345381646,
1159686116846497792,
1401818105411275978,
1664653425624198543,
1462815632567371989,
1504206990897101846,
1477508353722986550,
1302701616211838031,
1305127018493594648,
1264595833166378117,
1480841060688178310,
1700330176044639470,
1193454339862247553,
1204751502551484645,
1156834917944054821,
1841410854993796403,
1261078568495166730,
1165820053811204149,
1840258567885568309,
1171068686799328370,
1652914557253898359,
2037088293770997047,
1490715688872987038,
1436979343804918803,
1157769309558579693,
1431093572297425198,
1271672288125764675,
1435731664757267912,
1706602978750204382,
1303957149023780340,
1167685784326097124,
1239690588050163826,
1343499992695833797,
1479528378287835207,
1171185520260207089,
1435675345565036663,
1457443401458138590,
1478477055129937039,
1227237923108393462,
1297170179510738532,
1281288512228819150,
1374808521687894018,
1320770848475518977,
1461559311937772657,
1177714633925004535,
1592042428115862587,
1246428623995424044,
1318477297216621594,
1410792327918777452,
1668899258531004929,
1210993441955411279,
1387127625040994658,
1400674523241750548,
1326335390942127293,
1289399810775600225,
1153469306487576726,
1661957027780481059,
1666447799519088662,
1374808731342177476,
1691377928873710953,
1678068067890352914,
1452613259934053819,
1297170179511048475,
1491120305522329806,
1294809105190613011,
1251408312058040543,
1193745530747971735,
1431093572297425125,
1553147264836420675]

def proof_32 : List Nat := [
1377516291823866317,
1502005733118881256,
1169944368177628618,
1328905262297568684,
1190076422857811178,
1192633959030204501,
1211681607285486708,
1202591959809550419,
1260133822732786835,
1240798055955967262,
1183574870027501699,
1172186316401556633,
1324281639617060041,
1415564259054799981,
1309495524260569362,
1175657207355701445,
1245487243308647656,
1262303145068955797,
1729839102003738137,
1219373810915104889,
1269318024038501521,
1167685784867720217,
1159774797293422706,
1305079667609321981,
1262700090241419273,
1184609454946002075,
1244336092214282312,
1675585483809227975,
1153172354446655903,
1592042765624540318,
1174644011469661287,
1404135745942432946,
1726011249858331707,
1280210010497961012,
1275811861042953367,
1402336042200228891,
1411900699998135346,
1397386051476110465,
1378410557444669528,
1373932355051808095,
1723783654427141205,
1691129699781537035,
1314075227820400683,
1272581497899413725,
1498875991175607429,
1713870484431962527,
1416420925716471808,
1173699117608603111,
1353874017860497798,
1212015068518254827,
1251124414067747923,
1186776748670573719,
2040675218526262497,
1223909429659843706,
1565538813259885623,
1209755474564502005,
1212601967619337436,
1478862236384901601,
1729839101973329685,
1592042259700930681,
1283564931852035175,
1253164188019312653,
1293777868010550278,
1732807399402644615,
1388441836645836989,
1374817460583211036,
1675483947809840482,
1153148165190844831,
1592042765624540318,
1174644011469661287,
1404135745942432946,
1726011249858331707,
1410792409459149876,
1413086901372577947,
1390513023464208149]

def proof_33 : List Nat := [
1397385939735773204,
1269025612925964435,
1731644462636461084,
1680306663551629337,
1307360150197255304,
1273540237827650693,
2046003635278013791,
1384997753364839734,
1177714718473716210,
1316242198423188582,
1174643875103536179,
1496332062613023922,
1466222091308260439,
1193457528357574060,
1469555860747797636,
1280423204073115416,
1275812023223057559,
1297170283781092563,
1167685784326097102,
1159774797293422706,
1171185520260207101,
1251027760842846327,
1173439529889130647,
1269305216304436614,
1174558929373424665,
1185577007793858053,
1208617389823924367,
1181301025140670619,
1347824304283423235,
1300650999078327433,
1248740788519568601,
1184872505164296265,
1331374450885823995,
1404501068364132816,
1509126156372513143,
1172206026096887908,
1388457934302756041,
1503493309695405516,
1303957149225216152,
1167685784326004964,
1182286217687861362,
1202908644814897379,
1161130502589115539,
1195862962375560196,
1153091981955571933,
1154264108235800980,
1245489633457947846,
1312970839916950677,
1502287250799661669,
1289611031542350028,
1283564377135593622,
1248659488880314381,
1408529459937854474,
1318477606479322128,
1406410830144312356,
1255467672666314753,
1413101300184466713,
1176752558039083028,
1329844256718744717,
1468494701298765828,
1160886661288179761,
1608964186900077737,
1598893737551620096,
1384990371282737652,
1479528377768894962,
1171370440079214065,
1309499757268344951,
1308840278996598986,
1253355313420042440,
1514393752403304836,
1513648434942698887,
1616106386245322131,
1677340296029161950,
1713846287967086722,
1298697201165271448]

def proof_34 : List Nat := [
1325214039394098266,
1296076951117946235,
1280209987168220312,
1371348407977889827,
1286921513208992801,
1668899379664542760,
1671065299551997397,
1600140492265739698,
1230732954876451171,
1375597220734483478,
1255467706322458625,
1160875531795918898,
1327543086259121250,
1231787442172219392,
1176652559525494835,
1501145969303250153,
1470766337682598916,
1289611031542350028,
1283564377135593622,
1375850993981442061,
1248659440645794897,
1318477297216701450,
1467265607396517097,
1498757829255001431,
1316264102268522501,
1165414324352806962,
1470641360390481943,
1289611031542350028,
1193454339555989654,
1167685784652082405,
1182286217687861362,
1202908644814897379,
1244337101583019155,
1343500708830333019,
1162381703076954183,
1208333663128858630,
1311844940214669467,
1729833196908066843,
1700109297941428345,
1159774797525611649,
1251322340809130493,
1183572629050714263,
1323056695612554393,
1390712112440041599,
1331325817819884827,
1248701162078104063,
1153478987491622985,
1382008180044817820,
1163620898969912329,
1502498470812347165,
1248623127045865678,
1497525041815908425,
1438976030350033391,
1407934541507627401,
1393957579114448983,
1844671591715193227,
1223911557038080130,
1420288776877466679,
1381909439939197327,
1513778095710397449,
1163606869457022355,
1282910337441885694,
1395431182984941573,
1714068470999753101,
1297170178655861046,
1169097584529929216,
1265655599346335798,
1216192919609818321,
1324281639617059953,
1462954413689810029,
1377142720189118835,
1255467456705717476,
1408529459937694802,
1309556989474495504,
1314008899218725975]

def proof_35 : List Nat := [
1403122139058631746,
2053797589871128599,
1734240451722463609,
1279574552196145476,
1726011249858183289,
1712812710332527852,
1569731030834069872,
1235252226991391999,
1511186917818166489,
1675513089710618633,
1468391683754580311,
1709434111897621938,
1729795432011340969,
1153480177163440642,
1569731013791564171,
1722637144282364940,
1404560993882809471,
1153062372234170498,
1371348407977889827,
1320770848475518977,
1286921350018128983,
1329843949771312172,
1163204289872685079,
1181172703505681451,
1178956090288116755,
1291424131448300979,
1573206642986712215,
1410792386129587411,
1280210307240697630,
1510091806361084962,
1613693146438442074,
1567657694394214938,
1569731505096287324,
1563132841301443839,
1512658697987585183,
1299534162696662233,
1169810140775528644,
1390606395060149371,
1183445107250349339,
1155298662826413209,
1245345439706776770,
1171271264989381781,
1254418616048201847,
1311698815552759943,
1313255611580814363,
1185728785331281053,
1279586104519957509,
1243497406398530002,
1165812403738341429,
1759155214376562997,
1177733162454861208,
1342409144108481839,
1224979649903322914,
1359003047603336248,
1332162939042415823,
1315195233837949213,
1437940300838354049,
1252252576950612342,
1243505989992344807,
1192831910855846965,
1190167516957130868,
1202586459274691669,
1552951333557921939,
1280361501592596934,
1318761966764960837,
1244365067250566369,
1175603418269523035,
1263265234068490472,
1157595633015593995,
1210364395620687160,
1373941266993200272,
1459410371172682030,
1247508214459973636,
1580764782537148418,
1279428147321966711]

def proof_36 : List Nat := [
1167673816520964096,
1385070193209003122,
1426634246186861940,
1542482993020774939,
1621704159788273005,
1317637382827358581,
1391949059810617570,
1228432665205772438,
1388372084287308830,
1212682661081095256,
1176752557232804875,
1416404409127248946,
1157432953642735620,
1153485674760177693,
1413101364653908032,
1677714170808765539,
1668924842343191632,
1567687018297022717,
1386184134614879580,
1323028294029046943,
1379246306516659215,
1383902643663195304,
1494136406654707490,
1283589788062296603,
1271309292117547065,
1672185903656931708,
1673483166372011218,
1318521393799982382,
1496332062740128207,
1414152525597343523,
1165414161130418226,
1504206840120269831,
1315107187765440535,
1612531787669991503,
1608951974216073729,
1158593229046684738,
1577486984753241095,
1212682661081279548,
1176652404833440779,
1620193391777176635,
1285821766486611968,
1496499401169065137,
1635936191746446823,
1297132350732656791,
1845618449789790453,
1227231449716061333,
1160808342748143623,
1220890113744109879,
1165364764086485403,
1502094618271020341,
1192427045565573578,
1244212891107737716,
1164628047977002183,
1239831302989941041,
1207297875855373381,
1699007171664019861,
1213855355928418433,
1382941540938368313,
1215068250119867496,
1402340238273161423,
1613768609787658386,
1577486984753077677,
1325214017932127292,
1500836727441803376,
1165414163307041830,
1327543086259428359,
1315107333813196391,
1288623254464910415,
1286921631332361221,
1496332408365077537,
1462729871666335744,
1497451599625479401,
1470643020296902929,
1291423802008405038,
1297170597036554392]

def proof_37 : List Nat := [
1612583625740740753,
1300523304251032065,
1178882218699910159,
1505333695638567957,
1615732741914104136,
1226288017963099258,
1500836727441599771,
1286921310298384694,
1281288881778545697,
1496332408365132923,
1310795089989540195,
1272714483110843505,
1377181475263527958,
1450361600607526153,
1608963964879838301,
1498576516924085303,
1489639576896018440,
1400863731521197097,
1176590754769273968,
1595744320526302623,
1341178811911577743,
1575256154203884763,
1515717514788781327,
1220890113744109977,
1279173058400193947,
1243287370696137170,
1254756405732191285,
2058282593344830599,
1222046741010070649,
1507709849849529647,
1325257931842762854,
1186823860303032425,
1558458778957066465,
1267139269850301902,
1473124646056562775,
1162155616005783815,
1156628030283635718,
1288915861187372339,
1400789144344673586,
1515681595695563888,
1220890113744109977,
1290449547649191323,
1165364764086485129,
1529305291438462261,
1445996490264985797,
1228574853093696716,
1223181405814625287,
1400863731897860503,
1358067310375994480,
1225145585965009109,
1264837559483199544,
1279173058423188611,
1595739928955797970,
1208115952182443151,
2059727249817474203,
1632595596280970368,
1333403043232831694,
1190209008505795683,
1164522858945537109,
1178023359436371249,
1414387762124154663,
1249787498688152688,
1225429144773449957,
1294110957061107768,
1583159411586719953,
1171063484534866097,
1274644052917145719,
1182642446546715773,
1175578181175200995,
1186914164044802272,
1423594300413932610,
1153324325719294317,
1253536185972133276,
1679121951720229252,
1649640676862106639]

def proof_38 : List Nat := [
1298840404109970479,
1762033905155852510,
1210541856142106845,
1358074022556885149,
1209474927173960917,
1225145585965009129,
1294110957061107768,
1183464944657588433,
1243505989975664793,
1278030661710523445,
1249975853443495971,
1527955197357198565,
1458180145240906887,
1222046741018257549,
1274688044162746671,
1467121320132134006,
1186706280003171460,
1162270659638953185,
1336555678073901469,
1321902256799477958,
1153251416504072504,
1288917921396005278,
1224979649591920862,
1169952501771897912,
1762181885046411387,
1180115780610007261,
1515583459141225683,
1220890113844098457,
1279173058423188891,
1293998753921974738,
1236393420317317329,
1179150420410406037,
1185718037163066522,
1160954778158706693,
1507709850137665847,
1292648706180495462,
1155680398443820229,
1673304966428991682,
1222951860213748844,
1172517001046946199,
1267804036113913038,
1322150696076709165,
1414387811594998207,
1318652318190901360,
1592273178612469985,
1497865136970436815,
1730629257842178432,
1225314460517827584,
1279443932581818424,
1173527463889813970,
1268179316397593990,
1433611434638498093,
1185689442199805314,
1302812461770086543,
1153485674484300588,
1613768859484124701,
1615732741914026048,
1413101364654243305,
1668925011026644067,
1278038457851292711,
1316713785912939702,
1296076951117760104,
1246428499271607080,
1611206864354619601,
1270239883141811226,
1494093439842858289,
1269025610786869695,
1586713361540917387,
1194640495508398218,
1582238243941878944,
1589868967378714409,
1314009160453462024,
1272566104736532729,
1289498211322573957,
1217546561255798940]

def proof_39 : List Nat := [
1155298662826413056,
1256951840343343298,
1183464944846303609,
1228361204240524441,
1208544707084317703,
1207127452975890587,
1244336100804216902,
1328695257175426247,
1152984615013730718,
1371348407977889827,
1577487361611258896,
1325214017932127292,
1233046288495560832,
1375851220589286477,
1159685797936787456,
1326335532652975186,
1612449434868229169,
1329843949771162113,
1176752765252164734,
1677714169082995717,
1216042599932023888,
1668924651309581437,
1503967307555230753,
1193457528357568299,
1291423908145267758,
1671065470605927441,
1848880591035116682,
1613768609787658386,
1577486984753077677,
1325214017932127292,
1500836727441803376,
1178955763656391468,
1620193391777180813,
1320762085156746382,
1326335704436200485,
1160886372237719601,
1610037310249032711,
1464990519103936574,
1195115590984166612,
1318767005632088068,
1374815125264924729,
1281288512307583020,
1388372236692555778,
1193457504907037795,
1386043397024012631,
1470764143757880335,
2068545426381026460,
1613768609787658653,
1374815125265074794,
1281288512307583020,
1248773842383603714,
1677714136437670922,
1250986178974372944,
1577486984753339454,
1404369149051169852,
1300523468597886441,
1578941584891056217,
1316713790139677772,
1278038374107794456,
1305127134564668598,
1269086122679610514,
1581037661298494736,
1567687082977384804,
1291423908255368383,
1383902643663086609,
1224979649592181116,
1703938523151822904,
1165364764086485375,
1515605417153131829,
1247626886552070553,
1246504255083362378,
1222046740981494981,
1307387496423754031,
1223062660706309205,
2068523683210177943]

def proof_40 : List Nat := [
1176994231946838429,
1267922788038338582,
1161143813948889389,
1189193334647714820,
1366964602712121477,
1341181180593195143,
1480676226140130523,
1554159953629168001,
1368373431323915638,
1172197059276734593,
1580989036725653705,
1153485682056265518,
1279462239588376640,
1196990068102916152,
1496332062722253897,
1212682661080982544,
1498576114319414283,
1250986288547751004,
1417551103467609150,
1230862797112749270,
1600140488031479038,
1388372270067518575,
1592042688156507224,
1316242280307251221,
1505387980017415270,
1175789480458995912,
1694513448961222697,
1692354241158593565,
1390512916071404969,
1305127407679815265,
1267225869243526290,
1480841266861280447,
1153485682056475063,
1560905312118100078,
1289173227144285253,
1348209498255572029,
1279462503721525312,
1206324086879666657,
1290343006656970205,
1613494872881365007,
1192450376778945582,
1388372465461466198,
1677714196950916184,
1248773961579287632,
1611231263914548325,
1621065220781997394,
1159686116846497792,
1489639260627668170,
1503121648300303431,
1245274219282139156,
1316264246888124421,
1242394458098872692,
1766014582163417491,
1776440255640533542,
1153485682079745840,
1371348407977889902,
1237455467539799660,
1320762084526541908,
1279462323367501888,
1201603702647103595,
1290343006656945397,
1613494872881365007,
1316770739292103707,
1763184711514090593,
1264447236755424375,
1169944203875467395,
1205162679001563264,
1249787499009543205,
1172281820458382565,
1252452660507930830,
1279173058423188711,
1277110255319335378,
1167631944889942132,
1187031719758304370,
1336662658159479009]

def proof_41 : List Nat := [
1209460369471309027,
1208347907399694569,
1238495426456362126,
1160828228035848199,
1157769257175490871,
1176661250504034608,
1288712357146526111,
1611206875500511745,
1388372084287228972,
1384875791974777232,
1300523406446341364,
1196990068102916152,
1498576114319516745,
1577487170533362799,
1325214125294775356,
1500836727441803376,
1282463891255874634,
1375057231564967141,
1406410909624245611,
1404369146424298659,
1400674708822928423,
1327542799054154850,
1730752027231941683,
1164273997723579392,
1202908644815436081,
1603511399550615699,
1427867599735204976,
1216116041872299051,
1235155233512897658,
1256841849366165913,
1279190548874326393,
1196045462026666450,
1845362147177072645,
1262587902788902037,
1242025981846248603,
1176909555182922773,
1297480895696998815,
1730554517841297682,
1243055139013640192,
1256734228321766453,
1583183523614829945,
1603733431289733297,
1694699377142063216,
1629403682984443248,
1315091822551350646,
1249801047207301159,
1429216760744119525,
1202592524543685783,
1852552891118077075,
1190167516954004600,
1182320260703429717,
1570888797473745123,
1180199342500006250,
1318663182545342675,
1239724820952807620,
1423594300413932613,
1207297875922728301,
1157767459682767253,
1158655976795013432,
1242058382249124884,
1677790317345459345,
1315215363813035187,
1400956265813137712,
1254343207049757080,
1283564505634380881,
1373599194167756813,
1232963196990596181,
1494093439805314096,
1616792812766979106,
1163277811080106073,
1732807556749999180,
1277968196499018784,
1735601246214169773,
1727140467732439044,
1487575482186903606]

def proof_42 : List Nat := [
1477508375205331102,
1298242249501670570,
1714158645496986669,
1195961020904070341,
1485308573913291900,
1265793284011494817,
1379246218422732018,
1671065477799078927,
1315215501680551051,
1400956265813137712,
1288111408162013592,
1253164104302028882,
1726011276679912529,
1230693471028971522,
1723783869068551253,
1177714811080178483,
1404135749249788282,
1390513328374461542,
1395206707689612342,
1269025867317863555,
1313957490818289671,
1732787587263200371,
1727140504238433453,
1197971193402076294,
1298242249501838608,
1582281198140603437,
1388500774656801017,
1291423901662973102,
1271294321082182794,
1250875234747297996,
1427684117493044352,
1298425898230587599,
1700151894905086158,
1384998064783335922,
1377064743233126549,
1281288512228941898,
1576326050731984898,
1300484057158703118,
1379246209666073700,
1381631054824195128,
1573206638678095000,
1497786406366727443,
1153370341730838838,
1288111071048067154,
1371348407977889827,
1494093439805100033,
1286921513208992801,
1504206828776873000,
1385312964777628751,
1200209739011743893,
1254704979752762881,
1244218441394589831,
1167685784451492039,
1310762997121026162,
1657872746122964119,
1156340028472065488,
1240798884080177459,
1172197059278766211,
1382828435122111689,
1324222339733400680,
1245809391530565852,
1192460022407316570,
1154260712036512884,
1171271264989381828,
1765553147980324983,
1653971175391155611,
1476565432454409714,
1764622707352277450,
1261152015493377332,
1388455605356739793,
1309536160123595212,
1400783534039662390,
1199133429684240792,
1498576114329058316,
1288111071048067154]

def proof_43 : List Nat := [
1371348407977889827,
1723783622174117889,
1248659827113157666,
1611206874949272586,
1181182275620313106,
1735032886742107195,
1390513104511763880,
1278038287112996873,
1691129381007873206,
1264562018766163022,
1172475722348993660,
1683566115607999669,
1689093057924263179,
1727584832878749022,
1253690690878566906,
1228366911945843076,
1163396596448144683,
1615446637370532356,
1236238536030704847,
1245804954922289272,
1167685784534336602,
1248838502244681842,
1166477432315736137,
1207042865752181247,
2078858772338459029,
1482023482975846815,
1214846235833472207,
1177767251859737637,
1334526751481562415,
1275667717508058592,
1180287255113201809,
1357957472280645843,
1161130502670912725,
1549351654761070596,
1405443317724902688,
1302991863620337959,
1321594428881877133,
1730554336733524120,
1283564473430433866,
1377064742109140001,
1726011481761368077,
1230693471028971522,
1723783869068551253,
1199132918596975415,
1615447012688579587,
1483220603462801422,
1731644508318520415,
1158677456613767193,
1504207007529450632,
1477508353722986550,
1302701616211838031,
1311819745771867160,
1273540362336687286,
1487575571432049824,
2083136146485054721,
1326469742036570309,
1199132879238688920,
1498576114329058316,
1176652709694037051,
1232962726743303173,
1608964068803159125,
1463848326201338908,
1289191770819743754,
1306411565899523226,
1618201979847701653,
1766552787233070143,
1324227771147540788,
1166477431784497372,
1219687152440368639,
1158574179146028055,
1155298807945328953,
1322024195216697538,
1297134647019410734,
1222859305796000018,
1280226441401735575]

def proof_44 : List Nat := [
1369539640612447687,
1224307574202034683,
1374507197926473783,
1400786775400725813,
1211480945264165272,
1475033478799166542,
1182351474158525583,
1392938522465500301,
1199133024115068064,
1315107285606333452,
1301901377748884539,
1608951800490222937,
1285913485980608737,
1591119893898469419,
1371348729106384909,
1249817278918580224,
1326482936175587429,
1199132879238688920,
1178882228323089420,
1211480701580770325,
1615681900223978639,
1232962863894766714,
1608963872635561045,
1253164107503758364,
1616792812767304744,
1386436336224630018,
1153370341733722257,
1728269595214087210,
1178882628794737773,
1235205732628331541,
1724889097304429616,
1566339106120753158,
1299423070107345230,
2087433879571294208,
1727278234575507576,
1730554336733447278,
1178882628794737773,
1608951800490523669,
1724888699449633896,
1214915363211446394,
1611351224503090369,
1324227784032976896,
1313363385941123292,
1358067310609445914,
1275802979004450005,
1176590755310881817,
1166541326981838239,
1766877592129189375,
1228361204240524598,
1181523109672504327,
1171068735924794883,
1198107404996216951,
1163197671810275735,
1168763298262351354,
1289599596415286683,
1403122116664092270,
1192328162638456978,
1167649518820278388,
1155422921623202930,
1286317555106156738,
1302787368492865656,
1274658460445981696,
1290431068560813181,
1425523589016770690,
1273613814847375569,
1493500065828965922,
1219350037349470612,
1158574179146028055,
1165366944423033145,
1162381703083211061,
1331142516340426758,
1321847314623538640,
1292872186665635122,
1153265095673376880,
1489639791910721544]

def proof_45 : List Nat := [
2091221971983876254,
1326470774883825860,
1254394589847380188,
1374955809218269319,
1176590754885272791,
1522560826581532063,
1194713510092877956,
1706295923248788885,
1155298662826489974,
1255474162296685762,
1768222512030742617,
1283650198873062531,
1481993506570527869,
1486638677233274165,
1265736203741706608,
1288632044263469265,
1277006011179436170,
1410792165935813866,
1306291409270224143,
1406282108709702725,
2092004737267322001,
1504657694753154179,
1190640296095277208,
1177767251857647701,
1193602432095206703,
1223911556764545253,
1580089483935624247,
1657661118248102199,
1615458700393188816,
1619270808417461378,
1153370354618706232,
1291423824586736682,
1471783292394142871,
1496332062612898872,
1323086568092736602,
1195961122096138854,
1468391488008509713,
1210632965375424943,
1406282217108344055,
1400786775389839380,
1310712211077226728,
1312957675977333911,
1241888731846483994,
1353577030539602965,
1180399422573384939,
1300650999046866131,
1254394590064869593,
1239834825939813511,
1177941066824937541,
2092054556865522991,
1323056695612554371,
2093458361525887103,
1567312059379544474,
1172468843735519600,
1309644940804115657,
1153370263407183398,
1374815125265057007,
1281288512307583020,
1253226864476096514,
1611231029934683142,
1494136791085736976,
1178882096282096677,
1620193391777287714,
1293786657702669327,
1501145935198135449,
1567578566001325603,
1388344755741579278,
1290733782022955164,
1216109462897708238,
1202677793496846449,
1567312059379544182,
1172286511636386160,
1385014247452471497,
1306607986500067475,
1161936482587421705]

def proof_46 : List Nat := [
1247839052419331485,
1276900284182907978,
1154260712036512884,
1267197053152357574,
1270148153432143959,
1283650199168783867,
1481993506570527869,
1173642901175440693,
1267790893513987462,
1163398809432116525,
1314612556191895038,
1730554336733449422,
1374815125265057007,
1281288512307583020,
1253226864476096514,
1611231029934683142,
1494136791085736976,
1160886372237988901,
1617927296166929544,
1299305117044444203,
1500836729571038286,
1592042704014306318,
1491929553704081429,
1727140688839578643,
1193457698170259606,
1716223712354222212,
1153370341728714862,
1374815125265450026,
1281288512307583020,
1253226864476096514,
1250986187800704006,
1507818647833789730,
1289173517343989080,
1177714811080273000,
1404135749249788282,
1390513328374486390,
1588943950804380839,
1199328993833513209,
1728269893895233135,
1731644298292088040,
1160876984508918157,
1721916013956006965,
1318574044697184545,
1317432680623005916,
1348125813034372235,
1276987187348459657,
1154260712036512884,
1267197053152357574,
1164274109693098071,
1195137365351350577,
1264446136225184149,
1169023864312870969,
1509059092731509147,
1253579595542282623,
1331229725651372420,
1404038007538856400,
1533894969623842167,
1459398302396310751,
1618838658384829546,
1318679599953329460,
1408529460190249192,
1672185774936807468,
1283647051693893716,
1375850993981442061,
1228433211208590427,
1723867236525114398,
1675513119800555778,
1668899543957151756,
1673483106542542047,
1411900589862005938,
1567836564765397524,
1384978731935065357,
1202461538838081683,
1189108203029829750,
1480671819541399685]

def proof_47 : List Nat := [
1726146651004238209,
1247748923740743855,
1167685865062878282,
1266855099777419378,
1231007020173293655,
1194712859482814531,
1727265713270933909,
1771178117089517738,
1692343173070160283,
1482087098387521901,
2095549343778247989,
1176994231946838429,
1353577014429528086,
1374976695625343211,
1293719573694079191,
1440577229272893497,
1385782245112213825,
1772166891700449427,
2096571896097784977,
1725106376258159726,
1400786775660030358,
1199133429684240792,
1301612204292307980,
1178955979325393025,
1735033092790314078,
1213736044652292096,
1476212016668964889,
1500929183113548915,
2102654514565012487,
1608341856326990993,
1200209739011743898,
1443965543941977601,
1176593007503273373,
1163505404077952415,
1314450784743602690,
1161142655058562335,
1498007781461493047,
1374042413846649340,
1618202391006413208,
1503084082022585373,
1693531035324124203,
1593261640461082643,
1499864048280593413,
1213735799929333760,
1277094058411236495,
1153163607935229135,
1194640589297341535,
1179964508657208323,
1505333912549741599,
1392938628898049048,
1264561837262990503,
1480841261593242811,
1484251210991314158,
1373930482381831278,
1199133429684240604,
1498576114329058316,
1248774176322446427,
1500929344423642122,
1691129699781580615,
1504207007529309299,
1477508353722986550,
1392938522465500330,
1273598509781839015,
1662049583488077057,
1153176827955667098,
1285826229773534250,
1289173110190319700,
1608951771228738643,
1371348830054038589,
1250985938588473345,
1611231263914550363,
1194640496372741126,
1728269880784888877,
1317103999469909250,
1309582263196991308]

def proof_48 : List Nat := [
1688017846950534323,
1615681818687994483,
1177714811080177664,
1491929766329082983,
1505387775661708307,
1399677431545595913,
1273598509782104089,
1683565612870619558,
1684589586647840030,
1211480895101652996,
1277008117764011088,
1458040628609078506,
1594504169153113229,
1260032759983847639,
1477434745547923742,
1254480143583355158,
1406470003866221703,
1499822980982090890,
1391724773487309082,
1656290310400110868,
1391849909105223906,
1414287845189226606,
1240798884294338560,
1450473642488096899,
1201345242476915763,
1270170417180728835,
1163616467138983419,
1429989645634131452,
1336568722935082436,
1217311106821843171,
1292606834628101238,
1175592673324595303,
1528072711776208100,
1407589499662401634,
1501081979876239498,
1240798883756613765,
1450473642488096899,
1154294952712285235,
1193571750026170566,
1406358007244545230,
1314265386870715526,
1306607986499887324,
1160808333191457801,
1467220256854779191,
1490715688872986756,
1268008621515578387,
1180511570530322733,
1357957472283842771,
2105673798384749781,
1211599158947908728,
1291532551526058067,
1155732962519574667,
1248698945875295426,
1163612086546225225,
1203728914766115326,
1501270099880227023,
1289372097056915456,
1155298833809631596,
1415558730268804290,
1172291704087129369,
1609844567258206409,
1730554336548896053,
1163204278091829259,
1503084077615942699,
1288070250570821753,
1235251907975817562,
1246428666935841885,
1406282091582284834,
1494210215834807324,
1371348832098683930,
1199133100660168705,
1410075838171839500,
1279587479747788961,
1554884395079435375,
1153370354689916213]

def proof_49 : List Nat := [
1160886919860593800,
1211480701580768264,
1300500213516228896,
1609844898742561806,
1249817459485464576,
1253338891487926312,
1228432962279826658,
1723867653126458394,
1290620184446659796,
1199162603322081295,
1861561695449879638,
1414471683825622328,
1186772243303145472,
1335622044378790113,
1270148378788057393,
1370622791810872827,
1182286476789946457,
1342378646641316067,
1530232444567948572,
1611581773203324963,
1414372318685694260,
1223129904234670080,
1370311761078783062,
1346795199972739161,
1270574753017522290,
1861328051567069691,
1568400566147668280,
1353860586637797395,
1298731213194813675,
1163293338677482607,
1507623968720417278,
1770142300917276811,
1385004349484263558,
1610285608102639830,
1193454339583251868,
1153051774610871525,
1187111982679004570,
1237616906823021793,
1669850701042523986,
1252001134928091550,
1316237571665243344,
1170261917916476547,
1388678788221934715,
1383005438147649996,
1725435346910012520,
1153370354689916130,
1158583032005264426,
1732807245437393927,
1160886804251202917,
1175445322481431560,
1404184125612510577,
1620193308207186975,
1278038786559921176,
1675513331837000901,
1298242249501483020,
1305017350964329517,
1413939097480959012,
1232962863181824020,
1213735932973700144,
1291423910339939391,
1381631412441130001,
1375271871472312524,
1153062463611494521,
1773782080994935850,
1502289460443784389,
1298241979738489240,
1230693588076155937,
1472862124673121302,
1658992058540530847,
1252000826466183399,
1316397195198541008,
1323056695612554371,
1496440986384207999,
1725435345300924024,
1502404026745379042]

def proof_50 : List Nat := [
1164273997597532392,
1193681548613853489,
1318652318397799653,
1197088908412126433,
1176708818075252958,
1675399602295172511,
1153259058328778789,
1297113710352929172,
1398508633132803346,
1500145320428311662,
1254252934552753462,
1197076893023620231,
1155298662826413291,
1171271264989381826,
1318652318336543863,
1363719256690132193,
1193609369644716139,
1290322034370512078,
1756464395781672066,
1277010326226745754,
1500145320628184581,
1190076639862723894,
1239832215786891349,
1342409144127215685,
1214889051199376668,
1290094905069379791,
1414372329335026170,
1506022518159311256,
1503084077615550743,
1501217654494471304,
1617926969822174589,
1199778619637978145,
1179964547152739340,
1390513025600158814,
1297973711914253441,
1385119708472183919,
1388579061918569558,
1461559064697026564,
2115598982506053652,
1407933979100831873,
1153370354784667956,
1194630416392782890,
1410847362715264072,
1388579280971418627,
1413101694171234526,
1283589691264845972,
1417550990429879390,
2116725050752175173,
1504356641278138575,
1617357746341409274,
1200209739011724598,
1156344332661349889,
1163270269644583219,
1269134487061548548,
1298618909463699847,
1292983893050395759,
1224006369139505255,
1182011414882256003,
1400776957066614990,
1185718037014536424,
1201345242560732165,
1238937808179402243,
1269134487469432839,
1173419725899734407,
1862475052561335711,
1288177049383697017,
1196831850312635618,
1374845970779496683,
1292685414298160343,
1385368487783099495,
1400776957267927168,
1221749929631178984,
1185718037438829871,
1201345242560732165,
1238937808179402243]

def proof_51 : List Nat := [
1322105796599750663,
1217225405042413764,
1176590826942882934,
1223912587828134303,
1283650198873062531,
1612515666183982205,
1400776957267927168,
1194725266154324200,
1314174226905527299,
1730554336733536476,
1503084077615550743,
1501217654494471304,
1617926969822174589,
1311971489941350007,
1299103000439444517,
1182011506905193562,
1675513331837309971,
1407932473604172634,
1270015533248835990,
1495411771421257848,
1289556851686835403,
1175691329797246357,
1655098287350389994,
1152982045827290242,
1407932474288257434,
1184447140328599695,
1527219658322695240,
1154260712036680132,
1164273997723050182,
1330133222496009521,
1177767290338405495,
1160808332790095151,
1555434066018443575,
1161936482474521909,
1215073179772479901,
1214063151821098021,
1344349887080174892,
1153153527765292255,
1168925075780535706,
1611306870473157686,
1724698579111635085,
1153370354689916130,
1503084077615732069,
1288143919976487104,
1248659492188525681,
1496332213056486422,
1194630416392389467,
1498576320519682287,
1413101475122595129,
1174719573904371766,
1495527369452910770,
1153370354784456930,
1385119708472183919,
1388579061918569558,
1490751098414489604,
2124768858070034452,
1288246279895431481,
1153370341763346838,
1175445322481423397,
1620193295313427558,
1278038671500725272,
1269025592450442371,
2127385824536431679,
1153370354689916130,
1503084077615550743,
1501217654494471304,
1617926969822174589,
1724698532157474185,
1252007783261795165,
1289192868160147702,
1281468002299223131,
1494136681494004746,
1371348410172822944,
1373599112621304179,
1242394335330546036]

def proof_52 : List Nat := [
1299110555726087198,
1506277242422041690,
1386043297120962564,
1620193080519129721,
1213735888186927104,
1280423204073114687,
1271309617604981876,
1722937047851565331,
1610252698014601518,
1153370438643484980,
1193457528510874666,
1728430219938186372,
1615682313542229055,
1593262062409113619,
1287309532483677202,
1293786657702543556,
1723075761133783420,
1610252698014601518,
1200209633986742580,
1158880915939492353,
1177094301053720596,
1486638677341930911,
1166491692684027248,
1203816905856580648,
1868093513050113231,
1314421087270936698,
1301847056482279644,
1163204144945697821,
1732807679094873095,
1408326398524052837,
1371745297329494179,
1253226743285880018,
1281526179857294388,
1608952195349529610,
1471784819204865085,
2129571630833324090,
1276922454826416247,
1452626791570411790,
1414425104716636480,
1230736259875490816,
1167671645369955395,
1480904957169456242,
1255596100708993409,
1459515077969505369,
1510243375075550595,
1333110809159888994,
1585618047630289103,
1600009626020167942,
1740644777257537834,
1377930176351321573,
1734007030678943868,
1200209465400749380,
1440088759451282945,
1366267835372862785,
1266771702265868346,
1551607920256445527,
1160025703158417608,
1359187705614057981,
1414239306487215143,
1510393638737373683,
1296311608116766077,
1184793281238501449,
1163408870370232827,
1228882392079808002,
1577939251688952839,
1610490300281947641,
1318429229242872004,
1661998739565776097,
1383960985364264088,
1440088759451282699,
1316628905468165441,
1371600154763991091,
1173642901026159745,
1491107497952433542,
1294944385432132627]

def proof_53 : List Nat := [
1574550399828019423,
1575280239621197125,
1347824304295797007,
1341181180593195145,
2129498176201341147,
1336662924375208055,
1155424014750975203,
1333464797322186867,
1510235574325569635,
1433696606063468925,
1493162301719712613,
1339999221010561318,
1316537750166438108,
1222099659653413491,
1374044124262601124,
1400775747051882804,
1289339474023589888,
1542614853571625324,
1343329800190819690,
1346674181715035411,
1687861515806339186,
1164513793447314591,
1623760973604067633,
1551793980501394704,
1735238274191464648,
1156344332661349537,
1189096370778157363,
1158578608991714448,
1163395457210142009,
1282925587299573250,
1387324633088466790,
1293777740448807043,
1503121776730707976,
1212680367861272665,
1371745340414546955,
1281526097269318747,
1283589886684165126,
1288092209661383735,
1722911080164150275,
1230732920332163264,
1587000224527004799,
1316263873998020758,
1390512916071152810,
1311819773802298433,
1273540237827724470,
1588944247292267680,
1618048846143026493,
1153163549773873348,
1377932295515793563,
1284666210841201665,
1667728371854283952,
1726168928918568055,
1378219681598521474,
2137007722419232780,
1153370354689970582,
1324555436184190403,
1218431638060533787,
1336904023510566076,
1609868973303714894,
1305017389399727167,
1589868968292801676,
1283646967696976263,
1494136369009779728,
1375850993981844584,
1496332066968654985,
1727414287362159622,
1197971193402102816,
1309582267639774273,
1575379383077606532,
1269086116223536754,
1582281041178315779,
1404369232459070780,
1565526679974447353,
1400835583551555610,
1345897728848404888]

def proof_54 : List Nat := [
1267035696596580718,
1155387710381404359,
1153056880117176959,
1292676331879908988,
1405374712272496181,
1722787608964256048,
1414299855068825902,
1215407862852924416,
1176005196429397029,
1282644127852291306,
1158892959795685381,
1317603495275139385,
1335570508139510266,
1153176756834921680,
1249817459485574186,
1253339017434486824,
1228432962279826658,
1296042181200656401,
1496499270529995850,
1194640515923200413,
1498576157888521261,
1466624438033710092,
1474171351049933675,
1339194233488439727,
1176652419187253668,
1735032983251870829,
1157433352728664068,
1288333901503625241,
1314421071457525980,
1218431670584241201,
1299318390344860860,
1378430376442194075,
1498576114328746001,
1283589788121893167,
1406282041008445497,
1298376077611271721,
1413086901372620195,
1377206815308174414,
1494093439805131939,
1237455801501688917,
1611773288141442132,
1214915703631584349,
1461872505045543950,
1466624349985537362,
1409648844993702951,
1475403073843136598,
1342534661483591109,
1178882096281829852,
1501955319399769093,
1159686020159401984,
1714165439043318851,
1716302900896356748,
1617926962654099866,
1720693261045587342,
1591250027392931858,
1607009242702697503,
1599325722253311176,
1493374719341517106,
1153370436481214964,
1249586702828264625,
1489639251394309334,
1490751185299495977,
1721979690745355366,
1589869064318513152,
1158677868148390299,
2143933755812105536,
1200209739024396408,
1637228941615238657,
1327578955829940391,
1371576086388995194,
1237420228576971905,
1777009813957458151,
1239865561802033348,
1184527057933064261,
1494230894862487035]

def proof_55 : List Nat := [
1778095469011113154,
1497525041405946263,
1224285579962794479,
1420211697365661751,
1489695380461444495,
1359001928761099464,
1395327537912001575,
2142023486664843661,
1326402460294429972,
1443963492478928329,
1176994231946838429,
1294944385432132630,
1180089372319435999,
1347824304613500115,
1181303393821542537,
1333178931705199070,
1454057226108311651,
1621138873481751003,
1612530711765652601,
1173329748773873664,
1219765620403361158,
1180089372011264145,
1302817011183715539,
1349066823304403085,
1508819258123098213,
1433694206252302719,
1854465239478014332,
1654495868779397159,
1660702800923029827,
1662012342813115535,
1327499964915412120,
1240797928261617786,
1624903565425310773,
1169023864449084579,
1389574115849447835,
1248701161944462535,
1336568779713367113,
1184892056065038563,
1778095469045567995,
1159774797216727447,
1162381703088293373,
1166761129941403654,
1707091906324898856,
1213762130454027762,
1488753208405792044,
1622667139541450016,
1226337021414375715,
1300569566494241903,
1292650884786993369,
1405449894551093351,
1620718753097655591,
1730554336733536662,
1703956552447640000,
1298321144720431336,
1505387872379754517,
1592042428115862587,
1174644011469661287,
1157269210145469692,
1732807245436530063,
1158593229046684738,
1417551103421373447,
1408529466361203764,
1724450394289444075,
1500393610225907721,
1701907954695190956,
1873732158715137271,
1326481751729656117,
1475033331726000362,
1210632969727823883,
1413087070972415054,
1379246209666016283,
1383902630715213847,
1470764007462918188,
1407866661826139219,
1620719574685142284]

def proof_56 : List Nat := [
1177714392729624982,
1316242198423188582,
1165414392283690035,
1503084077625011297,
1323086574538423590,
1194724977740825024,
1498576296998995088,
1320762085435741220,
1459410703307029565,
1377206606072320150,
1408680128470395987,
1324083705975819348,
1406282108610088005,
2148299732609453201,
1178949388995889458,
1153086680704800922,
1491929686817946685,
1329744020828906550,
1281437032318779614,
1318521274504391763,
1228432827900614713,
1210502070665349147,
1499948115882645524,
1502515790496260324,
1730554336463003882,
1177714552367213672,
1592042428115862587,
1498419399524115559,
1728430579269013507,
1252007783261794313,
1281467821803901174,
1285840574085189690,
1237455329098403841,
1411900631341564958,
1218431730332098583,
1608241493362727100,
1723867107013403030,
1177714552367004733,
1400974794999088187,
1163203204369886306,
1617926969811799083,
1404320774192370726,
1410792327974464551,
1408348283801306351,
1371745297329494179,
1253226743285880018,
1496332093957100812,
1283589969566757894,
1620302860884499906,
1200209739024587156,
1214051162121065985,
1173360381168512313,
1517155642455989638,
1305088520497498332,
1160808342855134217,
1221765305772159287,
1215073450745504047,
1166769856822948901,
1160178441870386687,
1255472020448335960,
1155508666324140231,
1165521909257867458,
1247641216635456564,
1386594138644835475,
1200209461987671161,
1177125060604889601,
1173531908367292438,
1305486459969576326,
1160808342855134217,
1156344332661349687,
1758086117664502067,
1183399997469819032,
1240958392471766146,
1165645214542485557,
1612544189659512449]

def proof_57 : List Nat := [
1310789731479496704,
1779054748213566615,
1385834829204143311,
1414536142589761657,
1408529459937542552,
1417551103421280579,
1379246216343426084,
1280265973910437908,
1296077029639400586,
1570932852940448907,
1727347549656175911,
1153164827708354866,
1732807245436552234,
1230693594515379238,
1723783869068551253,
1175445554362376196,
1499832406196584609,
1612544149643542758,
1197077107977817088,
1191295595448422635,
1160012266069846105,
1203627741617710589,
1665767825868852265,
1249999606957362373,
1216107155561757730,
1324283070914911345,
1722842605347456109,
1502515764532662574,
1318992885475156202,
1249975434884436193,
1277941522600352802,
1170371866858097793,
1158675309411850363,
1521619672737709076,
1163152558556087494,
1610481280870259196,
1227473137835598056,
1486644863059369991,
1223912587828134256,
1456202060563320963,
1260197709381446707,
1222158963116214581,
1196271995735645487,
1197077108072913925,
1182412780744861931,
1255472001924312146,
1164306094178447449,
1218535089161378097,
1608766992183396468,
1730554336733536662,
1327542654709494083,
1160875924744316039,
1503084077625275400,
1323086574538423590,
1567578566001327745,
1210638226480816188,
1476212232550485055,
1500929193736903755,
1494136406654707330,
1371679449945730152,
1281525962767539410,
1283589823403363491,
1315107293046665239,
1181188871676824645,
1735032983252075550,
1194640495528349716,
1728269880784888877,
1247508637368500228,
1609139256362999957,
1207528794697652445,
1542883224736330822,
1154260712036675946,
1194743716534895814,
1343758246817597560,
1202592312076665107]

def proof_58 : List Nat := [
1263817178014153875,
1201345241323504651,
1215187955120904707,
1166769856822948901,
1174841541831697919,
1158710550386998296,
1179156013271534905,
1240884662897749144,
1516587612847363964,
1310805918907406556,
1194656818895381655,
1211685003481825400,
1182418429698668627,
1422263409377414371,
1389218030883459201,
1322061910729976215,
1345669300029028352,
1155298833809542510,
1247579649479804098,
1261171802480281747,
1366056347966304309,
1158722552978855065,
1414344772738403348,
1400974788649812376,
1163203043246964006,
1503084324586531938,
1609891897782307883,
1249817459485465469,
1246693742747965480,
1464990606140990657,
1408529493349436485,
1496499401169302534,
1373599194167870494,
1409648921726371710,
1194640310897162276,
1498576213171545133,
1475033662758583308,
1300500453112467467,
1611503207290366260,
1249817617189831064,
1560782437564488805,
1373599194167756972,
1464990550288575571,
1723867236745374932,
1726011250025059402,
1400674709006309416,
1163203204369886306,
1475033493850819627,
1300500453112467467,
1297053349668055348,
1315107210384273431,
1733895779100654604,
1153370542501133331,
1377086729150060164,
1281463598953380011,
1237455467539793922,
1496499394689780820,
1494136376749485268,
1414344814505382986,
1327542654709493810,
1323086656109024294,
1315107333813199899,
1497451610233656399,
1499858703177782759,
1153165042454620464,
1732807245436552234,
1176652598010188838,
1735032983251870829,
1193457747406145540,
1612736465396514974,
1263501641966095360,
1345616565419213835,
1370618488026102126,
1352424699506952281,
1287463251501822229]

def proof_59 : List Nat := [
1270348312596260991,
1154260712236943867,
1878162763095821508,
1489699883738594613,
1178989880703235272,
1172291802877850776,
1156344332661349582,
1728117208115065139,
1499870528612394492,
1175445551175434648,
1490751405581370399,
1611467777037589606,
1165414391997505731,
1732807245436185697,
1323086765631740994,
1664291711868933575,
1287076702526185500,
1318477292015826047,
1614540674720748665,
1255467514568316929,
1325214037241367615,
1612460234867610647,
1372613900967654400,
1262145995655923944,
1765470442747998363,
1169978257616993429,
1374212003473677435,
1328683064139933891,
1400674709006188952,
1389764172342897762,
1394172181344312460,
1255467680320919553,
1325392158124993724,
1328707470182187031,
1277968014059241880,
1400674709006605589,
1386032706810289218,
1607785508955706587,
1288070250570821753,
1273540257333487962,
1399900561393961132,
2164082086571608066,
1499870341783404857,
1414345125065130392,
1327542654709493810,
1323086765631740994,
1620193080494043190,
1725865467907712896,
1662098836856184981,
1281467821803562018,
1371348720461960266,
1213735703194003456,
1318521290615762003,
1497781727881487387,
1302666630626701444,
1372919785216607373,
1262145995655923944,
1196159807966480539,
2164145797857287173,
1319886747911551289,
1221676189624696946,
1413082630078859384,
1207082491967517815,
1569722174668845461,
1245478992676472027,
1779089003491060885,
1224303998641663391,
1612460518381991991,
1372919785638111232,
1262145995655923944,
1227797193127238811,
1335483466528071687,
1190375618823334164,
1320057333198496889,
1194743707982748786]

def proof_60 : List Nat := [
1155733116358336917,
1247579649479804098,
1365859552662150291,
1364651228006607930,
1172513717544594641,
1173232831659245774,
1163082202690367878,
1498733516909727236,
1332252031486156956,
1214885585646493735,
1209471796161591503,
1195876229533763804,
1707030435679181829,
1178981109286952057,
1327499964915412120,
1172282026616877178,
1499870341615444867,
1498061831070024088,
1193457433205479046,
1307360236292750391,
1414345125065243713,
1327542654709493810,
1160875924744316039,
1503084077625275400,
1296041796941597039,
1494136681493845066,
1299318342543731816,
1266828841380276413,
1379246308836197564,
1383902630768765208,
1275911909058746670,
1471783302011642971,
1301701787847750662,
1496822353924247708,
1386043297120963119,
1277968014059459803,
1283564506499454598,
1399900525927967878,
1328707720905426946,
1666895956689707316,
1209471796453332273,
1227797193127238876,
1160808342748143623,
1214885585444453687,
2166793441345933519,
1276851948538081426,
1167774896433938548,
1270348312864658546,
1255596100708993531,
1660143820883368025,
1269008168852147482,
1329018206941334919,
1168912820404748488,
1499870358513225782,
1155251619058680216,
1315086417976769806,
1496822689582568527,
1503084077625077810,
1289173207288502316,
1498576399950189623,
1329017244781254660,
1414345125065130392,
1327542654709493810,
1323086765631740994,
1324084014118753354,
1213735632354306048,
1317861652724325439,
1730554336733458948,
1165414391997505731,
1732807245436185697,
1199792643784203404,
1325214425862507583,
1234017243163518985,
1377064858126739538,
1153370436227702785]

def proof_61 : List Nat := [
1400674709006605589,
1155251813209873474,
1302252004302798094,
1181188873803415584,
1319420006034209813,
1253164104302060422,
1371348832098568205,
1562882545396641671,
1462729874970056752,
1884243297602890780,
1289155630954857877,
1296042773973090668,
1191295595649868873,
1164513793669099609,
1729250914122864945,
1209471796026695988,
1882958751140481244,
1176590754919795868,
1153367504101594527,
1242011700973025690,
1160808342643282965,
1476098771707394359,
1156441118675702218,
1216271205052464435,
1588770271925489777,
1773424355997444215,
1552948185591399621,
1724747936803346886,
1153262684251473026,
1288143919976487104,
1564014820197471345,
1571014424970482721,
1193457528510661642,
1291423908145267758,
1571982905871287546,
1612627845844153496,
1372919785638111232,
1201345241391614184,
1196159807966480899,
1210514619780570117,
1275669946593000592,
1174769923039171609,
1486638677224990213,
2170879124118190448,
1321239152829539839,
1326807333749135816,
1351483616337627221,
1621629083694671986,
1217434254271637877,
1214987885913050230,
1283650407178976463,
1462659592380168317,
1500240735575209866,
1325214017909739531,
1615681818687993951,
1400674709006605589,
1160875538253884514,
1666495851641861128,
1289193262319493126,
1320762077178174555,
1619044274348119077,
1237455280729690113,
1329744023002432571,
1200209738907659287,
1165645583052843521,
1240978513466589236,
1314239753776819331,
1465101752703399991,
1263501641966095767,
1201345241323504651,
1233314504892287491,
1310778783220119554,
1270460437012490391,
1176994231946838523,
1174473095399971862]

def proof_62 : List Nat := [
1163200873339342341,
1317425006742887934,
1354587377590349963,
1608012714331938919,
1172296234278337753,
1328872283294687433,
1426634155992856781,
1289026750902599564,
1661957027780481059,
1211480725620120592,
1678804925159705678,
1314222061647012035,
1158593021858741412,
1417551103421373447,
1386594137432808588,
1298425699171976251,
1505387756753417267,
1229507378595281324,
1153370803402119273,
1400674709006343308,
1611467774876458050,
1215003536836055533,
1607785513526651918,
1153333213314367107,
1152963816742871690,
1153326657538777738,
1153336996936407497,
1152960965160327625,
1152967563127675337,
1152974161140111817,
1153063640569862601,
1153149437598538222,
1153235466908113390,
1153361191313119726,
1153173678780180365,
1153483739538427790,
1153523926396086159,
1153070645082374032,
1153087961527616790,
1153101426246944022,
1153127818095363350,
1153156410521027862,
1153241954494135607,
1153259403006473776,
1328781224566879792,
1503242832461289626,
1244256952132874447,
1183487952711403611,
1364724994002842754,
1736017828047587537,
1498929017902127325,
1386324872244231526,
1404320606783024226,
1281288512229059623,
1726011249858381826,
1286921513208992801,
1176599513301221537,
1329744201160737901,
1230693471028977135,
1886353260305240519,
1728649982293367005,
1603160851043845162,
1281288512228858350,
1726011249858381826,
1496332395662627873,
1163203043246857232,
1732807666488585314,
1722637309157993569,
1230732920332163264,
1595679769316496469,
1315107334308173825,
1607009147848512591,
1211480819802361860,
1678804862774579415,
1669962751130682500]

def proof_63 : List Nat := [
1887408961478566136,
1411147308075374788,
1498929240365729046,
1402461716962868582,
1281288512229057586,
1726011249858381826,
1286921429473905716,
1375851027419573552,
1402914416156188097,
1183475860173247658,
1735032983251978686,
1326854405506626702,
1493108355740521483,
1732807308668314760,
2185583368737332337,
1728649982293366927,
1298468586801071146,
1235205867432000823,
1494093439805418524,
1248659827113157666,
1163204293454775306,
1733896305164579891,
1176599513301221537,
1417551199755009118,
1375064521491927044,
1386324872243708025,
1466238393904298079,
1291423910335745102,
1296076940423406609,
1271293944139033738,
1893981648593382611,
1668921559902971190,
1192507923135569187,
1190375717639042164,
1182286217804261461,
1886057676462375139,
1239832002036811997,
1637216679650940997,
1214063151824132263,
1568695549576615212,
1344484002812803091,
1189136822638397663,
1302788308022091909,
1292650884908584077,
1379551982642247783,
1663010521267688740,
1175621409883368509,
1735084356592373984,
1618223287340620892,
1728649982293251991,
1364186313078080554,
1481062099467787665,
1502674093183548727,
1732787958864416775,
1488484910398403622,
1281288512229114208,
1726011249858646133,
1286921429473905716,
1309556989474561290,
1723783622174045292,
1179964508657422345,
1316296873411563805,
1302701445713460318,
1277968364133895192,
1395206739905881261,
1273540637424313475,
1690290539647310972,
1481905789549714656,
1675765779536500957,
1668899362620785906,
1671065391770838033,
1518991918330227850,
1411147470503673977,
1286921310298054289,
1371348443443873805]

def proof_64 : List Nat := [
1313957081425173138,
1375734403922359334,
1329106387353147393,
1153061850328362125,
1153085935407195461,
1153099524636534085,
1153125902680450373,
1153255088570099013,
1153479490715903301,
1374158140244878661,
1429989645634130944,
1154172938026577348,
1153137066275506371,
1567798250683106582,
1388340278995313989,
1280209982571277327,
1561090127932028020,
1284714588457262460,
1373724555138198586,
1605871165246870528,
1154260712222566703,
1669839365544667334,
1201860794326723637,
1305075368227621896,
1214063308591602909,
1242184576592254252,
1180089372011309201,
1374876775253869779,
1425502724190018775,
1441476477319310437,
1300310154932369701,
1711501248274042995,
1713057853406026096,
1503282688878862843,
1466259576989305039,
1217225405497238657,
1165365171019961462,
1170018005788706101,
1868005509077983355,
1462764048928105676,
1621705105587848563,
2192727342549798254,
1213122138664347139,
2193289416251833823,
1322018889979139623,
1385987191198491958,
1233103431014577155,
1362634844012712169,
2195593114771420342,
2198353549294999077,
1894889753807427220,
1557440020977600639,
1605871165337033957,
1334531150568697135,
1813847872978832864,
1283423800608691511,
1728650112429719748,
1498929562683704362,
1213099188446084498,
1283590212598158347,
1375850912434817026,
1731644508145322913,
1158677456613767193,
1503084309654944904,
1175445322481328278,
1404184256585171242,
1277968089107010592,
1399677352050566317,
1273598514096608430,
1487575777695536384,
1567798028298340553,
1728650288769926422,
1498929562683704362,
1335214111127289234,
1500836727839258161]

def proof_65 : List Nat := [
1561812412432240547,
1332461978642406510,
1299305284338051128,
1222100033508506031,
1691129325512296457,
1314074730356023339,
1504367382052002823,
1185167204293976484,
1374145443343012494,
1374145443347877167,
1374145443218232530,
1372370831491897427,
1377594611330884837,
1377594611345283399,
1377594611353508142,
1238389842123410595,
1282301037969841236,
1284553937296764986,
1152996176968148293,
1153169432740223436,
1153176028695302056,
1286283690062775574,
1378410502508724312,
1280209898817326225,
1271309437272978548,
1318977447225370986,
1323373524103059916,
1411147556507053718,
1314074969132729845,
1415311411167589511,
1164085946216264724,
1296635371099675691,
1299318401901203954,
1388441424482068669,
1153266366876426539,
1406800085235506676,
1325913329118711286,
1490751008650974770,
1316263873305661445,
1414152441858075826,
1164287392578955287,
1323373294729997410,
1318977607791961751,
1406800085235506676,
1404100693732855286,
1326335631398433843,
1155251522269061140,
1182101444239470862,
1736045297907949587,
1730554890269748721,
1153423893383871846,
1153019274325389976,
1153015976714302104,
1153326040222213038,
1153257572041581487,
1153332642509313968,
1153264167197982641,
1393465089134317043,
1413554374745152913,
1409052980414748007,
1156526807536937001,
1417880967413120029,
1503807551191304212,
1498929343540553370,
1152979696049505947,
1153066257901474738,
1153057762526155699,
2221417147679248028,
1497054491810201713,
1506060775958199607,
1153059964951256729,
1153329346233102260,
1567798429594273717,
1294704628631266510,
2224779240431278540]

def proof_66 : List Nat := [
1394901706098]

def proof : List Nat := proof_0 ++ proof_1 ++ proof_2 ++ proof_3 ++ proof_4 ++ proof_5 ++ proof_6 ++ proof_7 ++ proof_8 ++ proof_9 ++ proof_10 ++ proof_11 ++ proof_12 ++ proof_13 ++ proof_14 ++ proof_15 ++ proof_16 ++ proof_17 ++ proof_18 ++ proof_19 ++ proof_20 ++ proof_21 ++ proof_22 ++ proof_23 ++ proof_24 ++ proof_25 ++ proof_26 ++ proof_27 ++ proof_28 ++ proof_29 ++ proof_30 ++ proof_31 ++ proof_32 ++ proof_33 ++ proof_34 ++ proof_35 ++ proof_36 ++ proof_37 ++ proof_38 ++ proof_39 ++ proof_40 ++ proof_41 ++ proof_42 ++ proof_43 ++ proof_44 ++ proof_45 ++ proof_46 ++ proof_47 ++ proof_48 ++ proof_49 ++ proof_50 ++ proof_51 ++ proof_52 ++ proof_53 ++ proof_54 ++ proof_55 ++ proof_56 ++ proof_57 ++ proof_58 ++ proof_59 ++ proof_60 ++ proof_61 ++ proof_62 ++ proof_63 ++ proof_64 ++ proof_65 ++ proof_66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F (unpack 10 keys) 10 proof (by decide +kernel)
end PEqualNP.Outside.L_meta_137583.Certificate

namespace PEqualNP.Outside.L_meta_137583.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137583.Certificate

def row (j : Fin 5) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[15,30,37,73,130] : Array Nat).getD j.val 0).testBit v.val)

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

theorem andLeft (x y : Bool) : (((x && y) == false) || ((x == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andRight (x y : Bool) : (((x && y) == false) || ((y == true) || false)) = true := by
  cases x <;> cases y <;> rfl
theorem andIntro (x y : Bool) : (((x && y) == true) || ((x == false) || ((y == false) || false))) = true := by
  cases x <;> cases y <;> rfl
theorem fact0 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((tap C 2) == true) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact1 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((tap C 2) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact2 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == false) || (((selected C U 2 false) == true) || (((selected C U 2 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact3 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact4 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact5 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact6 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((tap C 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == true) || false)))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact7 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact8 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact9 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact13 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact14 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact15 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact16 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact17 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact18 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact23 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 0 false) == false) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

theorem fact24 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 false) == false) || (((bare C 2 false v) == false) || false)) = true := by
  cases eq : selected C U 2 false <;> simp [eq]
  exact noSelectedVar C small U off 2 false v mem eq

theorem fact25 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 2 true) == false) || (((bare C 2 true v) == false) || false)) = true := by
  cases eq : selected C U 2 true <;> simp [eq]
  exact noSelectedVar C small U off 2 true v mem eq

theorem fact26 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 false) == false) || (((bare C 1 false v) == false) || false)) = true := by
  cases eq : selected C U 1 false <;> simp [eq]
  exact noSelectedVar C small U off 1 false v mem eq

theorem fact27 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 1 true) == false) || (((bare C 1 true v) == false) || false)) = true := by
  cases eq : selected C U 1 true <;> simp [eq]
  exact noSelectedVar C small U off 1 true v mem eq

theorem fact28 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 false) == false) || (((bare C 0 false v) == false) || false)) = true := by
  cases eq : selected C U 0 false <;> simp [eq]
  exact noSelectedVar C small U off 0 false v mem eq

theorem fact29 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (mem : v ∈ U) :
    (((selected C U 0 true) == false) || (((bare C 0 true v) == false) || false)) = true := by
  cases eq : selected C U 0 true <;> simp [eq]
  exact noSelectedVar C small U off 0 true v mem eq

theorem fact30 (C : AndCountCircuit 8) (U : Finset V) (v : V) (small : C.size ≤ 3) (off : eval3 C U = false) (on : eval3 C (insert v U) = true) :
    ((((selected C U 2 false) && (bare C 2 false v)) == true) || ((((selected C U 2 true) && (bare C 2 true v)) == true) || ((((selected C U 1 false) && (bare C 1 false v)) == true) || ((((selected C U 1 true) && (bare C 1 true v)) == true) || ((((selected C U 0 false) && (bare C 0 false v)) == true) || ((((selected C U 0 true) && (bare C 0 true v)) == true) || false)))))) = true := by
  obtain ⟨i,s,hs,hb⟩ := someSelectedVar C small U off v on
  fin_cases i <;> cases s <;> simp_all
def part0 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then false else (if n < 2 then (bare C 0 false 0) else (bare C 0 false 1))) else (if n < 4 then (bare C 0 false 2) else (if n < 5 then (bare C 0 false 3) else (bare C 0 false 4)))) else (if n < 9 then (if n < 7 then (bare C 0 false 5) else (if n < 8 then (bare C 0 false 6) else (bare C 0 false 7))) else (if n < 10 then (bare C 0 true 0) else (if n < 11 then (bare C 0 true 1) else (bare C 0 true 2))))) else (if n < 18 then (if n < 15 then (if n < 13 then (bare C 0 true 3) else (if n < 14 then (bare C 0 true 4) else (bare C 0 true 5))) else (if n < 16 then (bare C 0 true 6) else (if n < 17 then (bare C 0 true 7) else (bare C 1 false 0)))) else (if n < 21 then (if n < 19 then (bare C 1 false 1) else (if n < 20 then (bare C 1 false 2) else (bare C 1 false 3))) else (if n < 22 then (bare C 1 false 4) else (if n < 23 then (bare C 1 false 5) else (bare C 1 false 6))))))
def part1 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then (bare C 1 false 7) else (if n < 26 then (bare C 1 true 0) else (bare C 1 true 1))) else (if n < 28 then (bare C 1 true 2) else (if n < 29 then (bare C 1 true 3) else (bare C 1 true 4)))) else (if n < 33 then (if n < 31 then (bare C 1 true 5) else (if n < 32 then (bare C 1 true 6) else (bare C 1 true 7))) else (if n < 34 then (bare C 2 false 0) else (if n < 35 then (bare C 2 false 1) else (bare C 2 false 2))))) else (if n < 42 then (if n < 39 then (if n < 37 then (bare C 2 false 3) else (if n < 38 then (bare C 2 false 4) else (bare C 2 false 5))) else (if n < 40 then (bare C 2 false 6) else (if n < 41 then (bare C 2 false 7) else (bare C 2 true 0)))) else (if n < 45 then (if n < 43 then (bare C 2 true 1) else (if n < 44 then (bare C 2 true 2) else (bare C 2 true 3))) else (if n < 46 then (bare C 2 true 4) else (if n < 47 then (bare C 2 true 5) else (bare C 2 true 6))))))
def part2 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 60 then (if n < 54 then (if n < 51 then (if n < 49 then (bare C 2 true 7) else (if n < 50 then (wire C 1 0 false) else (wire C 1 0 true))) else (if n < 52 then (wire C 2 0 false) else (if n < 53 then (wire C 2 1 false) else (wire C 2 0 true)))) else (if n < 57 then (if n < 55 then (wire C 2 1 true) else (if n < 56 then (tap C 0) else (tap C 1))) else (if n < 58 then (tap C 2) else (if n < 59 then (reach C (row 0) 2) else (selected C (row 0) 2 false))))) else (if n < 66 then (if n < 63 then (if n < 61 then (selected C (row 0) 2 true) else (if n < 62 then (reach C (row 0) 1) else ((selected C (row 0) 2 false) && (wire C 2 1 false)))) else (if n < 64 then ((selected C (row 0) 2 true) && (wire C 2 1 true)) else (if n < 65 then (selected C (row 0) 1 false) else (selected C (row 0) 1 true)))) else (if n < 69 then (if n < 67 then (reach C (row 0) 0) else (if n < 68 then ((selected C (row 0) 1 false) && (wire C 1 0 false)) else ((selected C (row 0) 1 true) && (wire C 1 0 true)))) else (if n < 70 then ((selected C (row 0) 2 false) && (wire C 2 0 false)) else (if n < 71 then ((selected C (row 0) 2 true) && (wire C 2 0 true)) else (selected C (row 0) 0 false))))))
def part3 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 98 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 100 then (selected C (row 1) 2 true) else (if n < 101 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false))))) else (if n < 105 then (if n < 103 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 104 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 106 then (reach C (row 1) 0) else (if n < 107 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 110 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 112 then (selected C (row 1) 0 true) else (if n < 113 then ((selected C (row 1) 2 false) && (bare C 2 false 0)) else ((selected C (row 1) 2 true) && (bare C 2 true 0))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 1 false) && (bare C 1 false 0)) else (if n < 116 then ((selected C (row 1) 1 true) && (bare C 1 true 0)) else ((selected C (row 1) 0 false) && (bare C 0 false 0)))) else (if n < 118 then ((selected C (row 1) 0 true) && (bare C 0 true 0)) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 137 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 141 then (if n < 139 then (selected C (row 2) 2 true) else (if n < 140 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 142 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 143 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then (reach C (row 2) 0) else (if n < 146 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 148 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 149 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 0 true) else (if n < 152 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 154 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 155 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1)))))) else (if n < 162 then (if n < 159 then (if n < 157 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 158 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 160 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 161 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3))))) else (if n < 165 then (if n < 163 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 4)) else ((selected C (row 2) 2 true) && (bare C 2 true 4)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 4)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 4)) else ((selected C (row 2) 0 false) && (bare C 0 false 4)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 4)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 182 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 184 then (selected C (row 3) 2 true) else (if n < 185 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 189 then (if n < 187 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 188 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 190 then (reach C (row 3) 0) else (if n < 191 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 194 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 196 then (selected C (row 3) 0 true) else (if n < 197 then ((selected C (row 3) 2 false) && (bare C 2 false 1)) else ((selected C (row 3) 2 true) && (bare C 2 true 1))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 1 false) && (bare C 1 false 1)) else (if n < 200 then ((selected C (row 3) 1 true) && (bare C 1 true 1)) else ((selected C (row 3) 0 false) && (bare C 0 false 1)))) else (if n < 202 then ((selected C (row 3) 0 true) && (bare C 0 true 1)) else (if n < 203 then ((selected C (row 3) 2 false) && (bare C 2 false 2)) else ((selected C (row 3) 2 true) && (bare C 2 true 2)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 1 false) && (bare C 1 false 2)) else (if n < 206 then ((selected C (row 3) 1 true) && (bare C 1 true 2)) else ((selected C (row 3) 0 false) && (bare C 0 false 2)))) else (if n < 208 then ((selected C (row 3) 0 true) && (bare C 0 true 2)) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 227 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))) else (if n < 234 then (if n < 231 then (if n < 229 then (selected C (row 4) 2 true) else (if n < 230 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 232 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 233 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 237 then (if n < 235 then (reach C (row 4) 0) else (if n < 236 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 238 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 239 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 0 true) else (if n < 242 then ((selected C (row 4) 2 false) && (bare C 2 false 0)) else ((selected C (row 4) 2 true) && (bare C 2 true 0)))) else (if n < 244 then ((selected C (row 4) 1 false) && (bare C 1 false 0)) else (if n < 245 then ((selected C (row 4) 1 true) && (bare C 1 true 0)) else ((selected C (row 4) 0 false) && (bare C 0 false 0))))) else (if n < 249 then (if n < 247 then ((selected C (row 4) 0 true) && (bare C 0 true 0)) else (if n < 248 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 250 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 251 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2)))))) else (if n < 258 then (if n < 255 then (if n < 253 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 3)) else ((selected C (row 4) 2 true) && (bare C 2 true 3)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 3)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 3)) else ((selected C (row 4) 0 false) && (bare C 0 false 3))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 3)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 4)) else ((selected C (row 4) 2 true) && (bare C 2 true 4)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 4)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 270 then (if n < 267 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 266 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))) else (if n < 268 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 5)) else ((selected C (row 4) 0 false) && (bare C 0 false 5))))) else (if n < 273 then (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 6)) else ((selected C (row 4) 2 true) && (bare C 2 true 6)))) else (if n < 275 then (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 6)) else ((selected C (row 4) 1 true) && (bare C 1 true 6))) else (if n < 276 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else ((selected C (row 4) 0 true) && (bare C 0 true 6))))))
def model (C : AndCountCircuit 8) (n : Nat) : Bool :=
  if n < 24 then part0 C n else if n < 48 then part1 C n else if n < 72 then part2 C n else if n < 96 then part3 C n else if n < 120 then part4 C n else if n < 144 then part5 C n else if n < 168 then part6 C n else if n < 192 then part7 C n else if n < 216 then part8 C n else if n < 240 then part9 C n else if n < 264 then part10 C n else part11 C n
theorem satBlock0 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block0, ClauseSat (model C) c := by
  simp only [block0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact0 C (row 0)),
    toClause (fact1 C (row 0)),
    toClause (fact2 C (row 0)),
    toClause (fact3 C (row 0)),
    toClause (fact4 C (row 0)),
    toClause (fact5 C (row 0)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 0) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 0)),
    toClause (fact7 C (row 0)),
    toClause (fact8 C (row 0)),
    toClause (fact9 C (row 0))⟩
theorem satBlock1 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block1, ClauseSat (model C) c := by
  simp only [block1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact10 C (row 0)),
    toClause (fact11 C (row 0)),
    toClause (fact12 C (row 0)),
    toClause (fact13 C (row 0)),
    toClause (andLeft (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 0) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 0) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 0) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 0) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 0) 2 true) (wire C 2 0 true))⟩
theorem satBlock2 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block2, ClauseSat (model C) c := by
  simp only [block2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact14 C (row 0)),
    toClause (fact15 C (row 0)),
    toClause (fact16 C (row 0)),
    toClause (fact17 C (row 0)),
    toClause (fact18 C (row 0)),
    toClause (fact19 C (row 0)),
    toClause (fact20 C (row 0)),
    toClause (fact21 C (row 0)),
    toClause (fact22 C (row 0)),
    toClause (fact23 C (row 0)),
    toClause (fact24 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact28 C (row 0) 0 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 0 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock3 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block3, ClauseSat (model C) c := by
  simp only [block3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact28 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 1 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact28 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 3 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andIntro (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andIntro (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andIntro (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andIntro (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (andIntro (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andIntro (selected C (row 0) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andIntro (selected C (row 0) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andIntro (selected C (row 0) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 5))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andIntro (selected C (row 0) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (andIntro (selected C (row 0) 0 true) (bare C 0 true 5)),
    toClause (fact30 C (row 0) 5 h.1 (h.2 0).1 ((h.2 0).2 5 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andIntro (selected C (row 0) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andIntro (selected C (row 0) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 6))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andIntro (selected C (row 0) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andIntro (selected C (row 0) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (andIntro (selected C (row 0) 0 true) (bare C 0 true 6)),
    toClause (fact30 C (row 0) 6 h.1 (h.2 0).1 ((h.2 0).2 6 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andIntro (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 7))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andIntro (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andIntro (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andIntro (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (andIntro (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact2 C (row 1)),
    toClause (fact3 C (row 1)),
    toClause (fact4 C (row 1)),
    toClause (fact5 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 1)),
    toClause (fact7 C (row 1)),
    toClause (fact8 C (row 1)),
    toClause (fact9 C (row 1)),
    toClause (fact10 C (row 1)),
    toClause (fact11 C (row 1))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact12 C (row 1)),
    toClause (fact13 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 1)),
    toClause (fact15 C (row 1))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact16 C (row 1)),
    toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact23 C (row 1)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andIntro (selected C (row 1) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andIntro (selected C (row 1) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 0))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 1) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andIntro (selected C (row 1) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andIntro (selected C (row 1) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (andIntro (selected C (row 1) 0 true) (bare C 0 true 0)),
    toClause (fact30 C (row 1) 0 h.1 (h.2 1).1 ((h.2 1).2 0 (by decide))),
    toClause (fact24 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 1 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 1) 1 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 2 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 4 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andIntro (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andIntro (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andIntro (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andIntro (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andIntro (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andIntro (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact30 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andIntro (selected C (row 1) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andIntro (selected C (row 1) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andIntro (selected C (row 1) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 6))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andIntro (selected C (row 1) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andIntro (selected C (row 1) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (andIntro (selected C (row 1) 0 true) (bare C 0 true 6)),
    toClause (fact30 C (row 1) 6 h.1 (h.2 1).1 ((h.2 1).2 6 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andIntro (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andIntro (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andIntro (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andIntro (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andIntro (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andIntro (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2)),
    toClause (fact3 C (row 2))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact4 C (row 2)),
    toClause (fact5 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact9 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact11 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (fact13 C (row 2))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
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
    toClause (fact14 C (row 2)),
    toClause (fact15 C (row 2)),
    toClause (fact16 C (row 2)),
    toClause (fact17 C (row 2))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact18 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2)),
    toClause (fact21 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (fact23 C (row 2)),
    toClause (fact24 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 1))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andIntro (selected C (row 2) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (andIntro (selected C (row 2) 0 true) (bare C 0 true 1)),
    toClause (fact30 C (row 2) 1 h.1 (h.2 2).1 ((h.2 2).2 1 (by decide))),
    toClause (fact24 C (row 2) 2 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 2 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 3))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andIntro (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andIntro (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (fact30 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 4))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andIntro (selected C (row 2) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (andIntro (selected C (row 2) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 2) 4 h.1 (h.2 2).1 ((h.2 2).2 4 (by decide))),
    toClause (fact24 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 6)),
    toClause (andIntro (selected C (row 2) 0 false) (bare C 0 false 6))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (andIntro (selected C (row 2) 0 true) (bare C 0 true 6)),
    toClause (fact30 C (row 2) 6 h.1 (h.2 2).1 ((h.2 2).2 6 (by decide))),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andIntro (selected C (row 2) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andIntro (selected C (row 2) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andIntro (selected C (row 2) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 7)),
    toClause (andIntro (selected C (row 2) 1 true) (bare C 1 true 7))⟩
theorem satBlock27 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block27, ClauseSat (model C) c := by
  simp only [block27,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andIntro (selected C (row 2) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (andIntro (selected C (row 2) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 2) 7 h.1 (h.2 2).1 ((h.2 2).2 7 (by decide))),
    toClause (fact0 C (row 3)),
    toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact4 C (row 3)),
    toClause (fact5 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 1 false))⟩
theorem satBlock28 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block28, ClauseSat (model C) c := by
  simp only [block28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact8 C (row 3)),
    toClause (fact9 C (row 3)),
    toClause (fact10 C (row 3)),
    toClause (fact11 C (row 3)),
    toClause (fact12 C (row 3)),
    toClause (fact13 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true))⟩
theorem satBlock29 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block29, ClauseSat (model C) c := by
  simp only [block29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 3)),
    toClause (fact15 C (row 3)),
    toClause (fact16 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (fact19 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (fact22 C (row 3))⟩
theorem satBlock30 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block30, ClauseSat (model C) c := by
  simp only [block30,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact23 C (row 3)),
    toClause (fact24 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 0 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andIntro (selected C (row 3) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 1)),
    toClause (andIntro (selected C (row 3) 1 false) (bare C 1 false 1))⟩
theorem satBlock31 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block31, ClauseSat (model C) c := by
  simp only [block31,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andIntro (selected C (row 3) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andIntro (selected C (row 3) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (andIntro (selected C (row 3) 0 true) (bare C 0 true 1)),
    toClause (fact30 C (row 3) 1 h.1 (h.2 3).1 ((h.2 3).2 1 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andIntro (selected C (row 3) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 2)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 2))⟩
theorem satBlock32 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block32, ClauseSat (model C) c := by
  simp only [block32,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andIntro (selected C (row 3) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andIntro (selected C (row 3) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andIntro (selected C (row 3) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (andIntro (selected C (row 3) 0 true) (bare C 0 true 2)),
    toClause (fact30 C (row 3) 2 h.1 (h.2 3).1 ((h.2 3).2 2 (by decide))),
    toClause (fact24 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 3 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock33 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block33, ClauseSat (model C) c := by
  simp only [block33,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact27 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 3 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andIntro (selected C (row 3) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andIntro (selected C (row 3) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andIntro (selected C (row 3) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 4))⟩
theorem satBlock34 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block34, ClauseSat (model C) c := by
  simp only [block34,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andIntro (selected C (row 3) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (andIntro (selected C (row 3) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 3) 4 h.1 (h.2 3).1 ((h.2 3).2 4 (by decide))),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andIntro (selected C (row 3) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andIntro (selected C (row 3) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 5))⟩
theorem satBlock35 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block35, ClauseSat (model C) c := by
  simp only [block35,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andIntro (selected C (row 3) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andIntro (selected C (row 3) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (andIntro (selected C (row 3) 0 true) (bare C 0 true 5)),
    toClause (fact30 C (row 3) 5 h.1 (h.2 3).1 ((h.2 3).2 5 (by decide))),
    toClause (fact24 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact28 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 7))⟩
theorem satBlock36 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block36, ClauseSat (model C) c := by
  simp only [block36,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andIntro (selected C (row 3) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andIntro (selected C (row 3) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andIntro (selected C (row 3) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andIntro (selected C (row 3) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andIntro (selected C (row 3) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 7))⟩
theorem satBlock37 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block37, ClauseSat (model C) c := by
  simp only [block37,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 3) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 3) 7 h.1 (h.2 3).1 ((h.2 3).2 7 (by decide))),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 4)),
    toClause (fact7 C (row 4))⟩
theorem satBlock38 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block38, ClauseSat (model C) c := by
  simp only [block38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact8 C (row 4)),
    toClause (fact9 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (andLeft (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true))⟩
theorem satBlock39 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block39, ClauseSat (model C) c := by
  simp only [block39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 4)),
    toClause (fact15 C (row 4)),
    toClause (fact16 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact21 C (row 4)),
    toClause (fact22 C (row 4)),
    toClause (fact23 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 0)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 0))⟩
theorem satBlock40 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block40, ClauseSat (model C) c := by
  simp only [block40,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 0)),
    toClause (fact30 C (row 4) 0 h.1 (h.2 4).1 ((h.2 4).2 0 (by decide))),
    toClause (fact24 C (row 4) 1 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock41 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block41, ClauseSat (model C) c := by
  simp only [block41,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 1 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2))⟩
theorem satBlock42 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block42, ClauseSat (model C) c := by
  simp only [block42,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact30 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 3))⟩
theorem satBlock43 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block43, ClauseSat (model C) c := by
  simp only [block43,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 3)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 3)),
    toClause (fact30 C (row 4) 3 h.1 (h.2 4).1 ((h.2 4).2 3 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4))⟩
theorem satBlock44 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block44, ClauseSat (model C) c := by
  simp only [block44,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 5))⟩
theorem satBlock45 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block45, ClauseSat (model C) c := by
  simp only [block45,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 5)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 5))⟩
theorem satBlock46 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block46, ClauseSat (model C) c := by
  simp only [block46,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact30 C (row 4) 5 h.1 (h.2 4).1 ((h.2 4).2 5 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andIntro (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andIntro (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andIntro (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andIntro (selected C (row 4) 0 false) (bare C 0 false 6))⟩
theorem satBlock47 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block47, ClauseSat (model C) c := by
  simp only [block47,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (andIntro (selected C (row 4) 0 true) (bare C 0 true 6)),
    toClause (fact30 C (row 4) 6 h.1 (h.2 4).1 ((h.2 4).2 6 (by decide))),
    toClause (fact24 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 7 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 7 h.1 (h.2 4).1 (by decide))⟩
theorem impossible (C : AndCountCircuit 8) (h : Feasible C) : False := by
  apply unsat
  refine ⟨model C, ?_⟩
  simp only [F, List.forall_mem_append, and_assoc]
  exact ⟨satBlock0 C h, satBlock1 C h, satBlock2 C h, satBlock3 C h, satBlock4 C h, satBlock5 C h, satBlock6 C h, satBlock7 C h, satBlock8 C h, satBlock9 C h, satBlock10 C h, satBlock11 C h, satBlock12 C h, satBlock13 C h, satBlock14 C h, satBlock15 C h, satBlock16 C h, satBlock17 C h, satBlock18 C h, satBlock19 C h, satBlock20 C h, satBlock21 C h, satBlock22 C h, satBlock23 C h, satBlock24 C h, satBlock25 C h, satBlock26 C h, satBlock27 C h, satBlock28 C h, satBlock29 C h, satBlock30 C h, satBlock31 C h, satBlock32 C h, satBlock33 C h, satBlock34 C h, satBlock35 C h, satBlock36 C h, satBlock37 C h, satBlock38 C h, satBlock39 C h, satBlock40 C h, satBlock41 C h, satBlock42 C h, satBlock43 C h, satBlock44 C h, satBlock45 C h, satBlock46 C h, satBlock47 C h⟩
end PEqualNP.Outside.L_meta_137583.Graph

namespace PEqualNP.Outside.L_meta_137583.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
  apply impossible C
  refine ⟨small, ?_⟩
  intro j
  simpa only [eval3_eq C small empty] using sep _ (rowGood j)
end PEqualNP.Outside.L_meta_137583.Graph

theorem PEqualNP.Outside.L_meta_137583 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137583.Graph.ruleOut C small sep
