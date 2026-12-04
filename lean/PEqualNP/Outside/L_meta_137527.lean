import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137527.Graph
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

end PEqualNP.Outside.L_meta_137527.Graph

namespace PEqualNP.Outside.L_meta_137527.Certificate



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

end PEqualNP.Outside.L_meta_137527.Certificate

namespace PEqualNP.Outside.L_meta_137527.Certificate
def block0 : List (List Nat) := [[117,114], [116,115], [117,118,120], [116,119], [116,121], [119,121], [125,118], [125,104], [124,119,105], [127,120], [127,108], [126,121,109], [123,112,124,126], [122,113], [122,125], [122,127]]
def block1 : List (List Nat) := [[123,128,130], [122,129], [122,131], [129,131], [135,128], [135,98], [134,129,99], [137,130], [137,100], [136,131,101], [139,118], [139,102], [138,119,103], [141,120], [141,106], [140,121,107]]
def block2 : List (List Nat) := [[133,110,134,136,138,140], [132,111], [132,135], [132,137], [132,139], [132,141], [133,142,144], [132,143], [132,145], [143,145], [119,67], [121,83], [129,35], [131,51], [143,3], [145,19]]
def block3 : List (List Nat) := [[147,118], [147,68], [149,120], [149,84], [151,128], [151,36], [153,130], [153,52], [155,142], [157,144], [157,20], [146,148,150,152,154,156], [119,71], [121,87], [129,39], [131,55]]
def block4 : List (List Nat) := [[143,7], [145,23], [119,73], [121,89], [129,41], [131,57], [143,9], [145,25], [159,118], [159,74], [161,120], [161,90], [163,128], [163,42], [165,130], [165,58]]
def block5 : List (List Nat) := [[167,142], [167,10], [169,144], [169,26], [158,160,162,164,166,168], [195,118], [195,80], [197,120], [197,96], [199,128], [199,48], [201,130], [201,64], [203,142], [203,16], [205,144]]
def block6 : List (List Nat) := [[205,32], [194,196,198,200,202,204], [207,114], [206,115], [207,208,210], [206,209], [206,211], [209,211], [215,208], [215,104], [214,209,105], [217,210], [217,108], [216,211,109], [213,112,214,216], [212,113]]
def block7 : List (List Nat) := [[212,215], [212,217], [213,218,220], [212,219], [212,221], [219,221], [225,218], [225,98], [224,219,99], [227,220], [226,221,101], [229,208], [229,102], [228,209,103], [231,210], [231,106]]
def block8 : List (List Nat) := [[230,211,107], [223,110,224,226,228,230], [222,111], [222,225], [222,227], [222,229], [222,231], [223,232,234], [222,233], [222,235], [209,67], [211,83], [219,35], [221,51], [233,3], [235,19]]
def block9 : List (List Nat) := [[237,208], [237,68], [239,210], [239,84], [241,218], [243,220], [243,52], [245,232], [247,234], [247,20], [236,238,240,242,244,246], [249,208], [249,70], [251,210], [251,86], [253,218]]
def block10 : List (List Nat) := [[253,38], [252,219,39], [255,220], [255,54], [257,232], [257,6], [259,234], [259,22], [248,250,252,254,256,258], [209,73], [211,89], [219,41], [221,57], [233,9], [235,25], [209,75]]
def block11 : List (List Nat) := [[211,91], [219,43], [221,59], [233,11], [235,27], [261,208], [261,76], [263,210], [265,218], [267,220], [267,60], [269,232], [269,12], [271,234], [271,28], [260,262,264,266,268,270]]
def block12 : List (List Nat) := [[285,208], [285,80], [287,210], [287,96], [289,218], [289,48], [291,220], [291,64], [293,232], [293,16], [295,234], [295,32], [284,286,288,290,292,294], [297,114], [296,115], [297,298,300]]
def block13 : List (List Nat) := [[296,299], [296,301], [305,298], [305,104], [304,299,105], [307,300], [307,108], [303,112,304,306], [302,113], [302,305], [303,308,310], [302,309], [302,311], [315,308], [315,98], [314,309,99]]
def block14 : List (List Nat) := [[317,310], [317,100], [316,311,101], [319,298], [319,102], [318,299,103], [321,300], [321,106], [320,301,107], [313,110,314,316,318,320], [312,111], [312,315], [312,317], [312,319], [312,321], [313,322,324]]
def block15 : List (List Nat) := [[312,323], [312,325], [299,67], [301,83], [309,35], [311,51], [323,3], [325,19], [351,298], [351,72], [353,300], [353,88], [355,308], [355,40], [357,310], [357,56]]
def block16 : List (List Nat) := [[359,322], [359,8], [361,324], [361,24], [350,352,354,356,358,360], [299,75], [301,91], [309,43], [311,59], [323,11], [325,27], [299,77], [311,61], [323,13], [325,29], [387,114]]
def block17 : List (List Nat) := [[386,115], [387,388,390], [386,389], [386,391], [395,388], [395,104], [397,390], [397,108], [393,112,394,396], [392,113], [393,398,400], [392,399], [392,401], [405,398], [405,98], [404,399,99]]
def block18 : List (List Nat) := [[407,400], [407,100], [406,401,101], [409,102], [408,389,103], [411,106], [403,110,404,406,408,410], [402,111], [402,405], [402,407], [402,409], [403,412,414], [402,413], [402,415], [417,388], [417,66]]
def block19 : List (List Nat) := [[419,390], [419,82], [421,398], [421,34], [423,400], [423,50], [425,412], [425,2], [427,414], [427,18], [416,418,420,422,424,426], [389,69], [391,85], [399,37], [401,53], [415,21]]
def block20 : List (List Nat) := [[389,71], [391,87], [399,39], [401,55], [415,23], [389,79], [391,95], [401,63], [477,114], [476,115], [477,478,480], [476,479], [476,481], [479,481], [485,478], [485,104]]
def block21 : List (List Nat) := [[484,479,105], [487,480], [487,108], [486,481,109], [483,112,484,486], [482,113], [482,485], [482,487], [483,488,490], [482,489], [482,491], [489,491], [495,488], [495,98], [494,489,99], [497,490]]
def block22 : List (List Nat) := [[497,100], [496,491,101], [499,478], [499,102], [498,479,103], [501,480], [501,106], [500,481,107], [493,110,494,496,498,500], [492,111], [492,495], [492,497], [492,499], [492,501], [493,502,504], [492,503]]
def block23 : List (List Nat) := [[492,505], [479,67], [481,83], [489,35], [491,51], [503,3], [505,19], [507,478], [509,84], [511,488], [513,490], [515,502], [517,504], [506,508,510,512,514,516], [519,478], [519,70]]
def block24 : List (List Nat) := [[521,480], [521,86], [523,488], [523,38], [525,490], [525,54], [527,502], [527,6], [529,504], [529,22], [518,520,522,524,526,528], [479,73], [481,89], [489,41], [491,57], [503,9]]
def block25 : List (List Nat) := [[505,25], [531,478], [531,74], [533,480], [533,90], [532,481,91], [535,488], [535,42], [537,490], [537,58], [539,502], [539,10], [541,504], [541,26], [530,532,534,536,538,540], [555,478]]
def block26 : List (List Nat) := [[555,78], [557,480], [557,94], [559,488], [561,62], [563,502], [565,504], [554,556,558,560,562,564], [479,81], [481,97], [489,49], [491,65], [503,17], [505,33]]
def F : List (List Nat) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26
def keys_0 : List Nat := [
1275830527901874212,
1398764913215024387,
1415289401505852623,
1524698716624336140,
1504391728053072283,
1372678723900414393,
1532731725750342820,
1205849929688443074,
1722920869777863963,
1442963078399908122,
1238638444407697510,
1248732000912219316,
1276903622368635990,
1331967256927731886,
1296063861444670499,
1184767799276435602,
1310566226281423120,
1335582566132011205,
1434660501720395122,
1651967993807297607,
1300842422581048501,
1308531243012703561,
1542852324599400596,
1213728997793507420,
1548453897361094082,
1239975880364989034,
1967162683484663951,
1247607294935605289,
1298217657500254226,
1324105614579752006,
1666747884894694503,
1581484081717595611,
1379295725346859125,
1426643050744206395,
1577640244626554943,
1328765652602925401,
1590095268819914390,
1589124327892508850,
1316708210225789077,
1501355173316320973,
1399643548615435486,
1190478640096318517,
1188974500636531767,
1406574745105740824,
1959587441440728219,
1483152474717330062,
1857197941763800775,
1841132616408572530,
1391022073236925849,
1853765162203743458,
1159969389444202828,
1922299274196945244,
1724136896033983665,
1431345801881706997,
1230811440454688966,
1490981992742127695,
1351257222331839763,
1336686386623056124,
1509022855943439647,
1530385329593530685,
1529323141273545917,
1347800482289408119,
1729946860564533451,
1387189503092324866,
1329794540463252667,
1549292274658284582,
1294901605567675482,
1221727312419168323,
1263386401358016624,
1707530141503682591,
1203792039446556142,
1261848045626]

def keys : List Nat := keys_0

def boundaryWords1_0 : List Nat := [
1556385477870057473,
1152959340049596776,
1621300263919201283,
1153390352269742498,
1624680162696535045,
1152965866257645650,
1289168587533423625,
1152948280520343639,
1404013676576801806,
1234372243660974312,
1153152625604051968,
1441431427557351442,
1288159361447756034,
1176565406399221760,
1557143760570300549,
1153004192415088962,
1343226076994053144,
1153077814600138896,
1383761771951689755,
1153176867286548624,
1187824541439749150,
1761499567643709970,
1190076210499059712,
1255610429590298977,
1337747382177139712,
1281402775502233766,
1195705853751104512,
1398645902616812047,
1199083524483751936,
1201576038744944895,
1202461164090469376,
1694528838335701475,
1153048073046327393,
1759834330973226031,
1741213558274785782,
1401800360154642956,
1153051626063265849,
1417567356564227124,
1153260535424221203,
1380573400921212984,
1153016622086095052,
1480623248735970362,
1152985852943532252,
1478374747449875517,
1477495443111805146,
1338765358288638242,
1152964524141183034,
1750848022539091010,
1153476226547974218,
1417584948649881669,
1400859406428536857,
1235112290411421696,
1226644938218240519,
1238489977150581760,
1387382546303573137,
1241867846662830080,
1388322546570983901,
1153020633610715209,
1399584843765404754,
1152945972049870889,
1332034147821175893,
1153262736628514934,
1694577216553516120,
1153019877705908307,
1388335740247092315,
1153051456456097859,
1401849837760226398,
1152966723196944435,
1762141106862568545,
1152931553860386842,
1518950025250737252,
1152999697814650899,
1395104333815852135,
1152982118516654288,
1290398941012550762]

def boundaryWords1_1 : List Nat := [
1153052471157850225,
1336564135828249709,
1152967109759729706,
1399617829533672560,
1153458640852615203,
1485189521003279475,
1153150509164527850,
1708121000587576438,
1192469967195857398,
1290281430851642368,
1288206646870583647,
1293659218711277568,
1691685636043492483,
1297036830330452992,
1163310928490513620,
1300414638523025408,
1721646093205456100,
1153076677619744787,
1304918107047997574,
1192667896468216975,
1308296216285684736,
1261224648704754910,
1311673616099848192,
1217241987791680731,
1315051166615354368,
1277114797191702849,
1317303234937024826,
1225200258322055367,
1320680834698727424,
1183678304432003391,
1324058326410091520,
1163607822399712489,
1327436079415060480,
1279355613700222263,
1214297511758711088,
1331939693175142400,
1265860212275833001,
1700641143725917184,
1336443415135684608,
1309566903287000553,
1396351300455797760,
1340946792394692608,
1214000655430068391,
1344324618814661632,
1401994057256881363,
1269020185252069477,
1348828126491358208,
1217637847411067045,
1352205909956411392,
1263606232766642603,
1355583725357943808,
1399740069157348471,
1153162525478486115,
1498776185778697400,
1153011079566065772,
1301747000999945403,
1709237534419058823,
1689058767998011888,
1153459683536667105,
1287116898795248832,
1153072279638245443,
1385073489247204548,
1152947239184761043,
1753246057373060295,
1152974591687131616,
1705961559969462474,
1153036181521301555,
1291634792192935117,
1737492254808993904,
1264527576484806726,
1390486494901389312,
1390739500258404763,
1152992186033242219,
1290519887381493974,
1275777770879713407]

def boundaryWords1_2 : List Nat := [
1400619539199388672,
1706268560768229573,
1405123430885586944,
1201675191286090025,
1610481188016982016,
1501156872072620440,
1410753100246126592,
1159959725496867343,
1414130604353756160,
1298296983190389159,
1417508068913293312,
1300564179387781527,
1153163641152864357,
1409875413628583150,
1153158127491743974,
1425389395025025265,
1189274918475396218,
1429892892992983040,
1215287168860228907,
1434396715629404160,
1390724148971660500,
1153455285554118765,
1293943766881043714,
1153029691884437622,
1399781656363521285,
1632729036751274152,
1287040215357233576,
1153447592206532713,
1624966035678760201,
1153065671907606918,
1308445369329390861,
1153034190873165964,
1153054775431132431,
1710542125202093328,
1153036084957937762,
1463669992141066515,
1393998522516353511,
1288169436347585657,
1474928958808290304,
1702905225565831303,
1479432585486827520,
1695014034908618210,
1152939315068665965,
1588968025383897381,
1153263777302446194,
1602482122486232360,
1153150449224777767,
1699312813428163883,
1153468490482450536,
1505667924558648623,
1398632999461130562,
1504202693632384000,
1267916463302369421,
1507580061366413312,
1706284055936482796,
1153447607294492773,
1512083685987830078,
1414400013383486956,
1425653420651781120,
1491029378916931828,
1524468699593253888,
1693889279610194057,
1530098511860021248,
1403240719945532916,
1153081087691325673,
1403251715261908313,
1153081075890651371,
1300799221890717020,
1633015019564712454,
1400887042321693096,
1554867850235445248,
1710783302614876661,
1153030881836112896,
1296307716476997992,
1153359545486016620]

def boundaryWords1_3 : List Nat := [
1397648603805359473,
1153179055930998892,
1514745492760935796,
1153475087628763436,
1451700595631366521,
1153152684840190170,
1454955433476493692,
1152999988018544910,
1333514530845848959,
1340005725348530579,
1587519314672877568,
1488790836593786332,
1590896899411808256,
1511198886788700389,
1513553802440089824,
1301972400554016926,
1153035988448051343,
1458482383122904465,
1153176880563618026,
1490010879042000276,
1551881948092170317,
1228883901448296808,
1615666493166872576,
1388627554243547273,
1305373190289533049,
1279359128493359202,
1640436619983052194,
1507923494262889863,
1153030688373923840,
1406736067408836025,
1632680593040867426,
1153262694056329640,
1486685956017993154,
1491019450502086771,
1695605496208629760,
1492169738904995128,
1443537105332469867,
1620724120075805098,
1152943760583163925,
1691677804388947467,
1749649020575409193,
1594861407394301460,
1596649635746677137,
1152924958473585036,
1632179931460369065,
1153036278681305090,
1600684420992743104,
1153348539991982470,
1456574730780156616,
1152936145827397644,
1437443228154782413,
1073781979]

def boundaryWords1 : List Nat := boundaryWords1_0 ++ boundaryWords1_1 ++ boundaryWords1_2 ++ boundaryWords1_3

noncomputable def boundary1 := decodeF (unpack 10 boundaryWords1)
def boundaryWords2_0 : List Nat := [
1556385477870057473,
1152959340049596776,
1621300263919201283,
1153390352269742498,
1624680162696535045,
1152965866257645650,
1631441059701953545,
1153179039669697536,
1173187928634113041,
1443685428543875320,
1153079986892067840,
1388259874242403350,
1153080015769829451,
1301569979273092122,
1153080054427680879,
1291440178740855837,
1752483029495974016,
1188950882011079190,
1252388859447091559,
1337747382177139712,
1313022531967557798,
1196832140544743424,
1400899903600945405,
1201335247001659392,
1702891770506964189,
1152942551069622762,
1736191532948024368,
1153502612084501000,
1417567356402758706,
1153260535424221203,
1380573400921212984,
1152975905797177548,
1757595725509987387,
1152968258611052602,
1472746347611587646,
1153245074862407966,
1298234060906337344,
1153003438694465575,
1392816250618922052,
1226644938217976026,
1238489977150581760,
1414452523653160081,
1247497141034765312,
1502343094794737923,
1255378621916340224,
1299509595265341963,
1261007950656404480,
1705189806717314177,
1264385623868934144,
1416666963693806735,
1271141024062872576,
1280282449389083779,
1277896439534565376,
1705203016962975209,
1281274131797623808,
1720970016926966295,
1285777945179312128,
1718665444849637905,
1152960126152344056,
1435658720800574585,
1152977720491114706,
1391753022480260223,
1152931650528608369,
1314073625375532164,
1152960319442649095,
1399648615857138825,
1152984317578707165,
1505487604746093712,
1153273690109306990,
1379389014142033042,
1153033997472759872,
1415423308703720599,
1152931940464066571,
1494240700256279707,
1744191579345961072]

def boundaryWords2_1 : List Nat := [
1152950273538261046,
1696908181089088672,
1397419905785499760,
1153461890046755026,
1341130407637291172,
1152981152215072778,
1308484807838354602,
1192865848289762423,
1349954128063936512,
1280678347663271403,
1353332133001872384,
1401978672684042555,
1361213222744677376,
1305063329429041459,
1369094812285991936,
1153380208187819511,
1437989685460865219,
1152947239184760870,
1478527579615087815,
1153175730375360560,
1496545276619893963,
1153065679357739112,
1279157756368484558,
1298310151559837820,
1273625038775386211,
1396115953509684224,
1152977913863209166,
1504446367638456541,
1152969115628994883,
1746522543999989987,
1152928377869434886,
1306303376816990441,
1395223338741240963,
1153037177964446720,
1485329158582167794,
1152933078725820448,
1475246111253175541,
1434397050705048084,
1390724148971660500,
1153455285554118765,
1153507817035166973,
1342313763323608319,
1630771627151229344,
1271271970128789670,
1454662691790791680,
1189175993567415418,
1153037468157889536,
1475246111252827414,
1481684846792438292,
1503408744900346059,
1491817488744493056,
1291548254907385324,
1382818949758462152,
1171258385367570628,
1153033083008905216,
1153494695910317377,
1413366122727918920,
1153081087691325650,
1153136275520346452,
1392872693476562262,
1153466291518963928,
1560497377697577319,
1153035988448051687,
1602155792355774861,
1153013087688720545,
1556389875920833942,
1392226912118941696,
1783425764043544935,
1400872679432539625,
1749669870454752256,
1389980609906172190,
1559996993325474151,
1633014731514846208,
1703766103608019163,
1099645591552]

def boundaryWords2 : List Nat := boundaryWords2_0 ++ boundaryWords2_1

noncomputable def boundary2 := decodeF (unpack 10 boundaryWords2)
def segment0_0 : List Nat := [
1556389875920833941,
1481774443136295936,
1483141559935460738,
1153049096644572274,
1354536768998754654,
1491092798527865906,
1289795627324104736,
1809370753966131423,
1152924823579646303,
1437816197746949205,
1417566431977014391,
1343225132883381347,
1313935362871239687,
1234003110676044825,
1281519509575082214,
1384899890971403340,
1250887116632743954,
1334279620122471457,
1400663640706906129,
1192458253789882431,
1214059993624480787,
1287195369132900707,
1179174651288477825,
1205011298789676393,
1176920600918122641,
1163350804284841319,
1209391413740987535,
1250140323103448417,
1326642458511024438,
1223997386223215675,
1191337372788680869,
1290421163265206432,
1190196281396510840,
1327725567922069715,
1606987191169707312,
1174352465387475020,
1283643668744372227,
1232971669898905635,
1755402724821951630,
1721645265282362480,
1444638684515693682,
1415264458279214099,
1252036203286627356,
1753115442163051815,
1438918995997879419,
1750847159172934678,
1565066317254421546,
1518948925496642595,
1444638684515509271,
1516644517992875054,
1442308817180531733,
1298293601170766857,
1323225192561077360,
1286300342872699942,
1232971578703204459,
1321017163727840435,
1587856795617191054,
1215981077735507528,
1325493390469631117,
1434415330050178088,
1591314475203498460,
1551882011357355440,
1152925258428622966,
1192730593416545330,
1559397008815854593,
1316227846837087285,
1557143007780840472,
1313935362871239687,
1546986922324433945,
1486440842032097401,
1281519509574847733,
1283575639265674253,
1288049737759668263,
1209221327734654992,
1215116577088822283]

def segment0_1 : List Nat := [
1334279620122512508,
1436667150177926311,
1200329381577394210,
1174782378243597353,
1208152181283229096,
1326651031474446557,
1157481413966097467,
1300877287909341607,
1264644038092507641,
1161395491715435779,
1325311914360729833,
1158676386138827859,
1156525745861893539,
1581961951247074720,
1313326393606630471,
1172645778135466233,
1244359131493598460,
1221062670484022805,
1630324413367162333,
1318739062667870211,
1383760828064462082,
1381518921669178648,
1300569483680836863,
1379329805041249454,
1321017177946580553,
1375910320631125211,
1290536431631073546,
1696778559087420473,
1335594635102700719,
1417566256834301086,
1343225132883381347,
1313935362871239687,
1255414904478931993,
1438918945599120460,
1218293204701581346,
1174782121619302442,
1691494697903590824,
1306581671276976482,
1196023525655267851,
1275692114293872893,
1154086280576980131,
1213175913790967205,
1195132876219337963,
1342394928785792527,
1192423670756303988,
1216247953483633778,
1251107258601872905,
1167631968603488543,
1157865157362191777,
1328804983133689906,
1223296897699080717,
1361301198986092828,
1156765418105461143,
1468398907549595648,
1440249220516816029,
1256666227172182171,
1160066644787557571,
1452948659259931688,
1471684848571775127,
1441368719855241343,
1317446129448705176,
1385396824137018432,
1554269825435479152,
1152925258428623202,
1281312701560248727,
1548128943154083879,
1228569271620148325,
1334325660063532045,
1518949377539870062,
1444638684515509271,
1516644530609341486,
1442308817180531733,
1549238451156696073,
1628054658352582037,
1209221327734656198]

def segment0_2 : List Nat := [
1215116702698957947,
1440209679847394428,
1436667143631574189,
1200329381577394210,
1630324413617896489,
1283643668673069059,
1232971669898905635,
1622436131554714766,
1721645445632003438,
1444638684515693682,
1415264458279214099,
1215981028433462300,
1401799323601128666,
1440070537978485764,
1245251213563693059,
1694576343558217136,
1753245181123226695,
1398409546294358033,
1754185086424075330,
1630324413464915004,
1552018221038567427,
1741917214642053126,
1286225505222356050,
1228569561598598245,
1626926502864389133,
1417566824911332483,
1746311977555500147,
1388290974917305351,
1624679369270185129,
1209221327734872067,
1744190716908723446,
1474997606081137722,
1824006330841006266,
1212594203335347626,
1180102581220904171,
1163337208565865641,
1273522974199145615,
1192406175246823540,
1197105532009310322,
1214109842463489230,
1245292816528054580,
1814102967338513627,
1172290518884936915,
1236480033299650814,
1224033555214018719,
1432376947322909262,
1152924823965563288,
1404012829380682759,
1316227722188655763,
1277925126720066580,
1335793654031453283,
1400663602142378001,
1609195849015987408,
1553872248632663274,
1211468303004224866,
1815295128023175491,
1168942545687813439,
1204870140384126175,
1371501259547234449,
1180340050881177737,
1248806642350314665,
1289540222774724767,
1816402252215106858,
1388360169126181991,
1196959192902087065,
1165537318329665742,
1232960489096614999,
1817379557346593019,
1199192445940701436,
1406428321504562219,
1347812391080987030,
1614714426947251330,
1276918072006050200,
1344389405053458600,
1191649854100667493]

def segment0_3 : List Nat := [
1444670447240316066,
1607048776891187298,
1265866693381458963,
1161156263985598789,
1318673997284562153,
1204870140384126179,
1363617794462077073,
1228912192513927303,
1264710075173330449,
1195132876087124227,
1184768941959960079,
1273523171767641345,
1354535761832161396,
1290406675256355913,
1170380872270100641,
1229709239972480351,
1189280547399008732,
1253358805982873688,
1251150906422151649,
1241314742832742687,
1236327356875954654,
1198200903418750111,
1223004394320095487,
1355636479373646112,
1306489472758637667,
1612864862657152523,
1387759860311028112,
1152924823917328505,
1384899888813297832,
1215980965066791947,
1502045307574383665,
1417566434064657562,
1343225132883381347,
1313935362871239687,
1389378344671419417,
1398409563485761553,
1335354719124751440,
1607051862494233709,
1348889669638556691,
1218466744437408235,
1500056124906328355,
1643028905362639161,
1212850393821980773,
1307421718753589483,
1175598981471806689,
1300536466259185797,
1174638082802126329,
1165628643719812599,
1389933390843745367,
1299520544429392283,
1406698908615269479,
1486295907688627604,
1222176540372160551,
1234298626317009185,
1286431002247538142,
1161928707103149413,
1469520480262304824,
1183480281184778393,
1193611141244543181,
1470562994478120139,
1820794653082997907,
1399657740136377465,
1452628642342633669,
1217232188874048640,
1350485098709072361,
1743463041119502819,
1277017032347769122,
1719270048473061904,
1482895089896799269,
1273625017095320692,
1601433622325652690,
1399691538484791555,
1738442543099030618,
1261181034580703294,
1156320528141045804]

def segment0_4 : List Nat := [
1500056124906328064,
1212850393727813945,
1307423995086256363,
1175598981471806689,
1300536466257120389,
1264710075349536249,
1181351607008256259,
1326371671826847911,
1349071133186903099,
1198405253541723627,
1822283396260358399,
1266770552190774390,
1290406675256355911,
1388805454197569697,
1210571617107746201,
1236514207280683219,
1195883858722047135,
1289809646820898010,
1643813867231792286,
1276814481638741349,
1221842280566104553,
1405461791568337185,
1265866693552485419,
1647538380500947269,
1212850393819909219,
1318680717822015723,
1175598981471806691,
1300536466259185797,
1174638082802126329,
1342394929094104567,
1192445791989410932,
1389933390994676850,
1251107258601872795,
1388347974639173919,
1416822325971748249,
1328805064738068580,
1223296897699080717,
1361301198986092828,
1152924823965522517,
1197964478513518004,
1323225074439947359,
1383760828064834670,
1381518921669178648,
1318738987680165119,
1289809812229618773,
1374964739609853211,
1299597670069985536,
1705818754491941010,
1826402582096101582,
1477755179473517776,
1747517844606045588,
1195132875909893414,
1283848133629976079,
1389478359567712541,
1416822325971748251,
1328805064738068580,
1223299096722336269,
1202566822705162526,
1160802807620586677,
1181226242373873897,
1212753678586400935,
1180498496744165611,
1282684873845264553,
1228701276451125543,
1318581798165309969,
1824304665789146339,
1644256279342006698,
1160015611982959973,
1245292816590363688,
1276090175273941211,
1306361716561451171,
1274646352909391371,
1192441434728404089,
1386256716358871154,
1826436190599071239]

def segment0_5 : List Nat := [
1291489680364195024,
1191481395813361915,
1200273140245110948,
1387498294862901689,
1152925258777475193,
1384899888813297832,
1753115313141139472,
1250887137328620620,
1624679152413305927,
1719270506959490229,
1557143007781219375,
1313935362871239687,
1443422646116257004,
1403250639147083875,
1316259483569120325,
1302688763445879820,
1488572869289277440,
1237676331120045189,
1750847370671922544,
1192451380983595245,
1755344377511717929,
1209221473552996355,
1402004290228693103,
1630433256472414564,
1338764321863237635,
1550419601500720222,
1633682984442952789,
1313935472385657908,
1183432979193699353,
1546986653630178316,
1297168954180143138,
1622436097117195509,
1310707563925771265,
1277230470698277000,
1209216884793583734,
1247642603977336161,
1474199914780307481,
1289194004384055424,
1156373135114634538,
1551881735694726560,
1156765524381042899,
1698034166885549056,
1249011178096951705,
1211937793395315871,
1181226242480821571,
1200265476963310759,
1699164446933389371,
1379477133095614699,
1614658340822100199,
1314080695203822729,
1175625346131254593,
1288178128457336965,
1154156479539960960,
1442735181054264741,
1428880753388696964,
1315437150030942507,
1179174810408714553,
1551882071354445287,
1209216503294424596,
1206391875182883169,
1163449351330124315,
1610365884041302159,
1241325672600823263,
1178923902714249696,
1320897342718619972,
1183915742187311131,
1278116356209801421,
1554403855893154282,
1630433239251501410,
1281312701624090627,
1255414905516013607,
1688924858017666129,
1278319056634596505,
1633682984443151410,
1398409736785983064]

def segment0_6 : List Nat := [
1192451374472796355,
1626926603479067689,
1228892474335321148,
1209221351118111757,
1280264874413395068,
1275883420576251096,
1289384475351410033,
1215980695632115822,
1502045277715133489,
1283710788987579546,
1389378298461669411,
1411079311183670305,
1177782813382056985,
1316259483569322329,
1335354815739503774,
1297168785614183611,
1413409109885168773,
1387501735115982266,
1238489900913899641,
1232956067540999417,
1163337208565865723,
1208234787521699983,
1172347222121029853,
1357877278702344444,
1272402165936226516,
1397479455130345585,
1405400397357892717,
1152924921380442360,
1415264149066308619,
1408760421759058972,
1416491211502648360,
1316259693203576915,
1272671657840056557,
1289384623395189892,
1342072692622350738,
1325410731744595060,
1585717289220576339,
1155194389655540847,
1163647291529121195,
1487569970839708815,
1190307116415529189,
1702946785985642587,
1160015611983128933,
1245292816522943528,
1276107490434595035,
1195953356958396579,
1258998464595130621,
1224318296513357875,
1191659502061022373,
1330886272021169320,
1268290397222180890,
1169268078718235883,
1379477133428029663,
1390597618689755367,
1446202246344980587,
1747966343469265397,
1745611506389098912,
1157485689096499200,
1207426498790846887,
1486229755528572426,
1690433184261962336,
1152925258532424200,
1249006225442569819,
1789593155508786587,
1383760828104721475,
1318739062668031256,
1719270506959490229,
1313935652791307754,
1737342887792946212,
1262182689560637021,
1325493294147507338,
1375910320631129181,
1192458894921826570,
1782839864787969081,
1603536056341665795]

def segment0_7 : List Nat := [
1511199001123289581,
1605993310023024960,
1585715220754899370,
1154156449475182703,
1315515088650814885,
1836452870367714620,
1621323611644326385,
1624119827752007966,
1417583849020760182,
1415264145085078643,
1426900274447160397,
1472745501616278586,
1591314468930916796,
1841515269856918713,
1156765524380738921,
1167631968603978752,
1570946023519473057,
1229608080300482799,
1216067569117875676,
1839055248701941257,
1155194389605515669,
1178974442535001515,
1247840410722644292,
1168830360070460561,
1318676328279576799,
1299406283288478947,
1711718761860578407,
1712811582919333083,
1157536337498306780,
1315512889629638055,
1839828390390361402,
1630771587203831196,
1325642700731542528,
1162269645247353939,
1311729700957362232,
1156764302272676995,
1279164258984134052,
1272501165999813851,
1397478436149354609,
1381816933444468845,
1286219827733753137,
1357097569037061544,
1176920601188632595,
1710702659321881959,
1167638552640580816,
1617189846347955617,
1160015611982512485,
1259920623935916072,
1156762100026132609,
1258900265069711782,
1272501165999813853,
1397478436149354609,
1381816933444468845,
1286220085551328561,
1173321278560406952,
1366241250661938293,
1234513377906321889,
1451715202905314823,
1404455956541397411,
1412231826161131817,
1373825555383060779,
1283755841281940691,
1471715334247640349,
1443565611781288063,
1174783096469509245,
1239871991711831543,
1440249220516816165,
1432171083007548571,
1271399454298165560,
1282625422933385721,
1307751505669929255,
1469540704189773025,
1441469705328096409,
1452729804978707606,
1414200879422260352]

def segment0_8 : List Nat := [
1385396824521630842,
1555357242435349616,
1588966925906913394,
1591237867149335844,
1492231112074102017,
1496699529484094791,
1493266593030133846,
1279192859283606746,
1625802895123717124,
1851110325241380893,
1209216503614921106,
1211937793395316065,
1173321278936864067,
1483136971830244469,
1502281832768706947,
1289491114158756229,
1451743752542821727,
1153314508452237731,
1407418870783859042,
1327577929209748782,
1156433459004048496,
1292588073068033446,
1475386301875448421,
1152925258532119790,
1688924749498011816,
1739577022150478131,
1424603581152054425,
1511199004347892797,
1624005398700982592,
1355622091005010346,
1156645740983878755,
1655127843266511270,
1551881722649602358,
1325184194019711097,
1357097569476416595,
1176920601188632595,
1210499639926594919,
1570710719290240211,
1170268513817943279,
1166788570329907551,
1230768117886738456,
1182440108449616107,
1318676328279576687,
1299406283288478947,
1715096461581106279,
1344380665026155739,
1156647920681881701,
1588682153353429412,
1621480819230121268,
1340287539653019808,
1154094727573913600,
1191666098738673061,
1292676215376711844,
1289545003139704422,
1283710611757637750,
1388726288066398243,
1334279448284055568,
1550419597206834329,
1633682984442952789,
1517738542532541449,
1316269379223052300,
1277925124397507742,
1401104640436825349,
1629181626642648158,
1335355123885577279,
1457045458902878209,
1195705831214156029,
1225212390570921178,
1396240243244430465,
1568498650227839103,
1747530076805038695,
1342072692622350594,
1656425304356326516,
1243093588366082257,
1269163055310295201]

def segment0_9 : List Nat := [
1216067569212002519,
1158642428151930377,
1155194389858929059,
1212047782646402475,
1239871991535654211,
1153319087851467045,
1234513340928114014,
1202605511770454535,
1172340269676393569,
1258997039451119870,
1157742928839808051,
1223189097245429159,
1486258473827396898,
1261583037396755495,
1751974194628837901,
1152924930343799140,
1201380321584703526,
1377114699048551488,
1747530076805245415,
1342072692622350594,
1197355041642548340,
1211643213749733582,
1181226242480821571,
1171166181253455015,
1244296504427971794,
1428839563946204693,
1153307563445848363,
1432171083007548776,
1230768117587793208,
1168830360001345771,
1301688927285962975,
1314042982075354253,
1200451667038413121,
1332121076965222459,
1288374894867810621,
1555419949628048512,
1153203435297048697,
1215980965066791947,
1401799400897070492,
1438071316619156583,
1423367944843557928,
1328832819165040790,
1174512614445064338,
1429124573251939330,
1390542626741173257,
1622436316424768603,
1213144385222776835,
1319836427362657781,
1229970972060397894,
1854713806421630300,
1285949481839771769,
1356871318749842856,
1184702896171649043,
1165397827451527425,
1233321098852994135,
1849120712110165243,
1304961979261180258,
1154288285742365731,
1195971015313992101,
1238726403342052605,
1341188724823704825,
1185716749820151862,
1337708959352596603,
1286166217544131800,
1357177058144292252,
1195132876357634067,
1163337208565865999,
1470562994478120079,
1719705022778421395,
1720548348872823829,
1854938914120355063,
1173351858861010041,
1483037846132536437,
1373827834028678531,
1586823191728543955]

def segment0_10 : List Nat := [
1291681053652743647,
1234447278250657019,
1469443789735258631,
1721641980823601305,
1722669807270338596,
1855761432415779215,
1341387265055671688,
1389602612049074230,
1418914301036465271,
1266891734834605283,
1184702895985145927,
1195953356547302657,
1246628589166675197,
1175599012693500950,
1419912789781145733,
1400182295204375780,
1177691306210837922,
1370350308197214283,
1290414450549994563,
1357177058292456609,
1181226242552104979,
1446819983703153831,
1330972045773636776,
1267908802596834330,
1292778299233145067,
1298410129925035139,
1299397537565058277,
1454815846906360935,
1152925245742942835,
1390542630846278678,
1622436131554580833,
1312015512588379244,
1633682984443225440,
1415264058823818249,
1210445990543453810,
1338764712665476138,
1298293470981951491,
1342110247497637149,
1301920751416393752,
1278130829702442086,
1266824558197050515,
1309764786818489474,
1306290524222002444,
1333239556464615534,
1264583553691156646,
1337606811138821229,
1265686457408090256,
1389534551857365227,
1290414450112728183,
1160986449390085281,
1432171083007548649,
1230768117587793208,
1168830360001345771,
1371494721510205663,
1318676328277511305,
1591247471599856867,
1344389405284337883,
1191550817523530853,
1352346654784766114,
1752113944287461474,
1152924931137370642,
1433426788403637371,
1334325741783999596,
1415264458279214099,
1381518921669280796,
1215981028433370137,
1401799400896916634,
1379330217124992063,
1201380515024993320,
1342110646866709613,
1720500556625637406,
1444620875534982219,
1375910429902189839,
1619114572354984131,
1286165821222449361]

def segment0_11 : List Nat := [
1688924749498011755,
1289274408101289061,
1719270221470176475,
1557143007781219375,
1313935362871239687,
1390542639384964132,
1332021223293529110,
1245251244008164418,
1514744909591262608,
1244323320043164871,
1555558652742667577,
1197964428719786389,
1399583882771213536,
1377114699048586349,
1219396015193584678,
1342110649013146687,
1720500556625637406,
1444620875534982219,
1378162231863358735,
1865730634531526823,
1152925245754271769,
1480622408268547133,
1283643668616695134,
1388690004182681635,
1624679152430041104,
1688924882002539636,
1737491231507089715,
1289274588354645185,
1631816153416537307,
1719270506959490229,
1415264445383888362,
1313935350297826381,
1316269516773338148,
1329996195586878533,
1485188686565028891,
1421244730403472451,
1261180609843460158,
1590127426745539932,
1691188020719920314,
1300798207448651132,
1778491002592511161,
1372816349500433689,
1297329375434397952,
1703549268921467025,
1628055164566279169,
1223269787803107820,
1623671139909139950,
1228569004554496119,
1215981028433626125,
1300569478532479270,
1270238749976215707,
1191203334370267139,
1867899969926719729,
1550364175375757530,
1196956983001984118,
1376080601002965198,
1158642445438713945,
1370606131391679907,
1357177058581558339,
1176920601188632595,
1433394962813229415,
1865953893391001817,
1153314476239368217,
1407418870783859042,
1327577929209748782,
1156413771947705648,
1424318362162567590,
1400190705853395066,
1273522916041952668,
1619270607430519924,
1189048370981781713,
1354918288759629153,
1167632078275099721,
1155194389934735777,
1161197551516438955]

def segment0_12 : List Nat := [
1245283900283954409,
1156689537839137833,
1250091078839701926,
1166788570329907557,
1230768117886738456,
1182440108449616107,
1379474923247012975,
1319672565231430887,
1617155641197083967,
1557143007780667395,
1631816146662695943,
1286166279708757173,
1235309082530926699,
1548129312347113507,
1389378302076205095,
1624679158902770857,
1401317909810480160,
1629181624502504542,
1191203651926201352,
1552675683798668423,
1179956644427440128,
1417584004798144760,
1277925221027943444,
1413225628818353315,
1273624900218756267,
1514492945409309844,
1747966361775631504,
1174313606211707036,
1440183221230802423,
1721544156382750875,
1207132101329119383,
1270074636186707468,
1400859558125192832,
1501142400179899510,
1209484057389361393,
1526047727051630945,
1212047782646402450,
1239871991535654211,
1440183220935398693,
1242099649177857179,
1251137978259014729,
1498700368042802463,
1166564264589132162,
1230768117650566168,
1468746384740033771,
1282671970689765533,
1182776616010397991,
1222987133763063919,
1652938854037062940,
1389473874412020804,
1388761450257183131,
1545305396441584025,
1566566020101336149,
1716311701191886229,
1328730653355923509,
1452984876593840653,
1390059843198478464,
1283525897252726992,
1221853506237302045,
1218471354787222817,
1161052646752483619,
1174583332459066601,
1251137978381967863,
1569827793387460895,
1322050952689338602,
1506996261405046265,
1156429183151456894,
1198205156476360704,
1163337208565865727,
1869267705598878863,
1203712414749757650,
1651790832786753652,
1172206966738590830,
1237388276147441922,
1740762733210741186]

def segment0_13 : List Nat := [
1479749361897816588,
1476150661995298819,
1415264445383826451,
1404012893870265421,
1243249929385963582,
1715041841265613954,
1747449961530268744,
1298321606308259054,
1289744946836288020,
1371665254261671396,
1741866153875079171,
1237388746354154507,
1759833771554131010,
1383760890331020297,
1305123719917736980,
1273539136204190852,
1416877401258310928,
1754185621205707878,
1208153789948207217,
1693718711578892448,
1872523381883211831,
1279252419028575589,
1165306407007062304,
1227313385999229015,
1174629256310869523,
1161382286876261879,
1162269645115307241,
1311738428330907704,
1219686216613673091,
1261554673128666649,
1485180922264624653,
1396702011287888987,
1254295446029890682,
1284677163157157387,
1409026427870822929,
1415792001631315425,
1367165810404131101,
1268351655403965929,
1315755982864807963,
1754370289139470467,
1479749257418739833,
1328622474882976962,
1178264208336236045,
1206391875535177803,
1183544041756698139,
1371468160381767885,
1302777495368634505,
1660127597705854059,
1187293441784125674,
1235642399148064280,
1526941432791859265,
1308402391829241312,
1152924930074175843,
1719270257946037306,
1415264445383863343,
1392815460953920589,
1387810404753851519,
1237388413489068171,
1476150557857129712,
1699312041106885698,
1250887019998072877,
1552194143067317304,
1493191809057476662,
1703607643944299744,
1377114699048732827,
1491051578672004382,
1295023584912191672,
1299320509557134417,
1315756442023681128,
1736191001041591371,
1244323323420571720,
1696907387733515596,
1416509054083438654,
1760940468749231215,
1306494904684769377]

def segment0_14 : List Nat := [
1156512744951984238,
1199667312407369728,
1526047727458250795,
1163647291529121170,
1179073396402589839,
1230638445005648196,
1169279043775866091,
1298410130325493983,
1299397537942515941,
1406698908739177575,
1507724263719938454,
1215436556623508971,
1377081287919040708,
1388393052923539936,
1385009717535955164,
1288049409238616129,
1311818669835303945,
1307383538628275333,
1688924847200123930,
1235199629451144214,
1476150661995658255,
1201380515026003105,
1552622612715691068,
1550419459823587510,
1759833771553786972,
1415264264978238516,
1377114342541268045,
1502045415980508668,
1300569487055052808,
1379330217125325998,
1280264952823802909,
1694527968262586506,
1691187994497753361,
1244323386564776210,
1474059705552177403,
1208153307796185131,
1876943624948980978,
1306396176157043049,
1371625597856591982,
1281345783579279363,
1750847003461814579,
1201380550216207411,
1759833771554135100,
1442308817180691965,
1376408263851315223,
1417583878164766968,
1762140058528769129,
1735572746834021475,
1432163898321515638,
1728818741409715329,
1591315593030604942,
1508864623942892692,
1265686650967643484,
1706084768542094848,
1751933791763981371,
1691668424171186690,
1741184941102207203,
1392968541156135164,
1744124508818897186,
1385010251495376385,
1390542874830030913,
1719270281640668283,
1442308817180691965,
1477675697469394019,
1207184848483246097,
1703549341947467918,
1728818743524857213,
1708197285965827115,
1249006147763029167,
1726567737096398062,
1723192118401832446,
1388393607915339026,
1385009717535955164,
1288049409238616129,
1237388746354154507]

def segment0_15 : List Nat := [
1548128943049559106,
1755343971679431011,
1391812777158419538,
1550419421150088250,
1759833771553786972,
1557143007781207077,
1302688402595003401,
1307383242251418650,
1514492719896081540,
1297743117365439698,
1437988692324031552,
1710541364071509082,
1502045415980508803,
1705929737402114056,
1744125042778203195,
1762140035934824964,
1692477664729255966,
1708197424214297916,
1878075254382280752,
1738970561063131614,
1737343242135929358,
1703696026806226080,
1747935991771568264,
1393325556202227833,
1165883750265916706,
1206391875524681815,
1239871991711831579,
1337708959352596773,
1462658621443892438,
1361742096706965991,
1415842436781197393,
1201928969598004509,
1267817232405202408,
1223051778544836843,
1152924930074166723,
1755343971679431011,
1391812777158419538,
1550419421150088250,
1746312016239778835,
1415264264978238516,
1235199285838166155,
1397418928238570518,
1750847299807116375,
1250887019998072877,
1178899821131998264,
1559385133248701524,
1215981028433563648,
1705929814697897114,
1290992141568861243,
1437988627748618269,
1691181381163953242,
1753245496086332643,
1417620160920449054,
1406399736148360206,
1735310930096929284,
1716396496825858526,
1152925012007731398,
1277925124397480969,
1759833771553797147,
1750912330222480420,
1262182703634546766,
1762158910206633198,
1225140202899710007,
1711476305328318575,
1554193208581837206,
1152924930073051334,
1277925124397480969,
1199174135255706665,
1372573520594570246,
1516644781113373002,
1609196280502131733,
1267993531358100752,
1713968282152172037,
1558245999684975631,
1882620118744686710]

def segment0_16 : List Nat := [
1156429183073851513,
1301686548981359616,
1180065176222894221,
1199323475720211625,
1245424634962178091,
1256892477700315177,
1206391875145127107,
1181463749839606299,
1702488383127821479,
1389485867062662501,
1229709240069001627,
1243093588366082524,
1347882545463772321,
1476502530464918658,
1307416275825860081,
1267790857229056222,
1153516444928978971,
1472756259406079326,
1735595668488420427,
1278433263592962542,
1400777951906269674,
1468398907397508214,
1220522822269766813,
1209606833062365719,
1174475534045901153,
1176920601306119671,
1440249220516816231,
1882723582504872091,
1173404542026696825,
1203806961955766389,
1404067709479838835,
1235175021867097385,
1366243666774170091,
1289745950638612961,
1153507758535996767,
1262490062600305000,
1286019741472936986,
1433354369179320323,
1201380515026015529,
1313935257704238189,
1302688363937176601,
1297750420880473114,
1264614335746018508,
1406735239647237293,
1886016614767427618,
1754381030858793081,
1152925181365487970,
1395103501717369972,
1746312016239778835,
1415264264978238516,
1283710887735366733,
1435600568993274891,
1688924848286868536,
1299585586138705937,
1217252889601338401,
1554877131321267281,
1234003110676232192,
1750847437598174492,
1740694548015225928,
1476227925324956716,
1757651853045640354,
1484004826791838920,
1477345639135699058,
1550419147306948828,
1415264264978238516,
1480622423018832924,
1199173788565203299,
1755344306650000425,
1433354375257081283,
1181161386029499018,
1559385133248941139,
1282449597563790987,
1390702208365050945,
1435657854325664998,
1436667093260270713]

def segment0_17 : List Nat := [
1195920236942299136,
1298233102141808648,
1289385332304392221,
1313935086893258896,
1266895927736669204,
1214960689235778794,
1750847003461680295,
1587856541161214120,
1615897378790978692,
1739577022150411407,
1329995772449778759,
1757594689162408224,
1318739124888497292,
1719270480461328714,
1442308817180716079,
1504474980208152599,
1721616658684996757,
1404012855199036513,
1410894686580130883,
1591315593030604942,
1592379149422754964,
1249006060762884240,
1321132917739803011,
1755344482195254496,
1694729520200251464,
1711911578139891911,
1153499966380429836,
1708197424214297916,
1891586053264392240,
1156429101445366915,
1242451508867389440,
1175596742938213449,
1445773271085748357,
1371918992313167349,
1200451502606411913,
1161991429200866363,
1206391875348515173,
1176920601293526555,
1417568567767866727,
1887555009861808229,
1160015611982512489,
1221013278360305704,
1736712847480879639,
1187284755688951262,
1420914374419270172,
1169231862203259372,
1299540419279074527,
1749934899805361671,
1219395778602300678,
1451699731100623931,
1415264458279214099,
1186290612145763730,
1754185331879998561,
1220996712689314171,
1739109970711205088,
1152924929994384512,
1688924749498011816,
1383760893555548612,
1219396015124292632,
1217151852600648763,
1478373883190285320,
1372573520594423986,
1759833771553750101,
1415264264978238516,
1381518921669317709,
1377114299679546393,
1390522765555171362,
1449449028672861479,
1488937978968702039,
1240060080685130831,
1447225053705239567,
1291439294905454224,
1261159749712547895,
1270315778109036708,
1698158839035614407]

def segment0_18 : List Nat := [
1695881324290949777,
1519409927126563474,
1499758429647250455,
1703607551737765894,
1760940965829827644,
1480792015248622665,
1739781753630917782,
1285898983862233297,
1217151911891828739,
1516644728205317128,
1235199309414505493,
1517738749738712079,
1417584184284700684,
1410894664167554062,
1510006708156601514,
1289553024779615380,
1283710611757324432,
1313935308121819171,
1311818646219265044,
1297608783550327941,
1305123981889676383,
1388807769109400784,
1753115313141139472,
1196902501505467472,
1615897801978817626,
1343225536620616715,
1757594689162408224,
1605897648234200149,
1746312016239778835,
1517738613380652057,
1417583878164471820,
1404013157992096873,
1712823855690003574,
1267993531522731326,
1743463173104041277,
1702485430194690078,
1156429101445828770,
1301686548981359616,
1183442875941317773,
1219414515624739021,
1209609034249848345,
1206391875182883169,
1193848648814875163,
1302793916198689995,
1446008577283099755,
1738912896930323957,
1387153867349897344,
1352596121399161955,
1171166260985348411,
1895475669982282962,
1170137787964326249,
1227757941490479176,
1202988950364680723,
1316394753663838305,
1187286862378624048,
1420914374419270172,
1169229663180003820,
1344574235854798047,
1477180681122628000,
1208272087168362716,
1249011178354516025,
1176920600872224927,
1180126747806410087,
1290421235214864553,
1203765157928388769,
1404224852667261043,
1260016385783946537,
1412110690806803497,
1385385953949254955,
1578799202793691248,
1377559561328780551,
1737659380761515541,
1289200987108564293,
1306581671235566096,
1216067568848174603]

def segment0_19 : List Nat := [
1207535424488349193,
1400679025757749772,
1272402165938364898,
1397776318974877809,
1285910959483014253,
1181161516309676035,
1748651222962119692,
1757594689162408224,
1550419530637960241,
1746312016239778835,
1415264264978238516,
1548128945136804943,
1499758429647424578,
1703607551737765894,
1691677236461591612,
1753245496086332643,
1182302096098619422,
1404012829432328430,
1410894664167439573,
1712809428876629162,
1393998521640144141,
1396240243115644025,
1568498650227839103,
1152924929970503318,
1315508764010587143,
1250887169316248651,
1399647752358718535,
1433354369256125478,
1300528799769950225,
1290584989413626034,
1741866153875210269,
1384899888813297832,
1753115313141139472,
1739577439895712884,
1757594689162724469,
1759833771553883197,
1488573032440544293,
1692613569394319375,
1693439779146320962,
1742946140679144492,
1226185788130568288,
1760940752332414065,
1189216924725450814,
1152924929970822294,
1559384592048341408,
1400936421647211595,
1399647899167548465,
1550419375123854374,
1415264264978238516,
1435600539977253916,
1433354375257081356,
1300528799769950225,
1548840386075683092,
1338701966410294367,
1176920600740891766,
1209499104746413415,
1310780779386929505,
1162206921165423835,
1247522466231124325,
1899790079697701913,
1226231490829895801,
1373827833839975631,
1238726403436026067,
1289431503051326713,
1153044826269173087,
1159811158339919202,
1260022764521234472,
1152925027598182040,
1237388362010614844,
1390542630846745666,
1737491231506815141,
1719270221470098540,
1313935652791282735,
1179956644427242521,
1721616435430883776]

def segment0_20 : List Nat := [
1343372425667326324,
1708120469132571745,
1717363671436455207,
1694846736450212945,
1739719924400021534,
1703665243815127151,
1371505130390169648,
1152924882828808692,
1336563610704456745,
1285959283835948098,
1334325741783999596,
1313935665686633491,
1415264058823879716,
1302688402595030040,
1307383216312848418,
1269077351267970211,
1715041435443659980,
1378162493065731198,
1757652327655866514,
1182302096098619422,
1709323019209912558,
1406399722251582478,
1754737300502898868,
1237388186879214882,
1476150661995842626,
1415264458279214099,
1208153799582323789,
1760940750172349551,
1189216924725450814,
1553972049709001878,
1435657847767564291,
1285959193586787489,
1688924749498011755,
1232971825566262451,
1719270315980758223,
1557143007781207077,
1440070237298074631,
1391812630420950074,
1560102021212711977,
1252036203286724608,
1753115731959049511,
1691187981599626596,
1474059373974209721,
1444620864719045273,
1195920376435590261,
1741917215225152576,
1300528799758692400,
1293924096708570141,
1905322922069940388,
1219349602550999401,
1227313385625943577,
1338927041116973587,
1275089563419776118,
1206391875147262073,
1181226242656998939,
1657351064376073383,
1572311636095685952,
1262319782798179628,
1485604163614215709,
1244670610112546907,
1187227725669196309,
1280721239395074582,
1207504734839204328,
1388477715196248588,
1338764321863237635,
1285959283835481110,
1312015512588379244,
1415264058823818249,
1342110247497637149,
1301920751416393752,
1278130829702442086,
1266824558197050515,
1309764786818489474,
1716084901948323084,
1382605089379939860]

def segment0_21 : List Nat := [
1219414515604616323,
1399626741200360985,
1163647291529120965,
1183576996029960335,
1182412664682336461,
1316329998376954991,
1217211232708411440,
1280697139738198505,
1262688072403810839,
1364849182363596826,
1318539050473241072,
1553972050180352227,
1750847003461419011,
1285959421288205363,
1688924749498011755,
1232971825566262451,
1759833771554118863,
1557143007781207077,
1401353173055284231,
1478373711288691852,
1549238660137247803,
1255702846582862189,
1717389356464309337,
1244323320043152570,
1297614242548223289,
1315787226132552768,
1742946400482647115,
1226185788130568288,
1760940752332414065,
1189216924725450814,
1152925185613371542,
1552226971032869029,
1399583882771210246,
1754678342271071757,
1338694992675506537,
1196956983001984118,
1166688497434640590,
1379472592254080024,
1163407700658441447,
1336589446095655055,
1174664506068085899,
1491233663123301879,
1282522067837789681,
1262163642711825703,
1244219488380117533,
1206362241076679189,
1241325672539960859,
1278003094700980704,
1222838688035272170,
1315290850557852960,
1301153454373392698,
1338694992675506201,
1175599022273995894,
1388348018590387333,
1168942562867682713,
1371593623995622623,
1228912164596639881,
1192455659894984209,
1386060959312813170,
1270457454433741319,
1416959494022474807,
1479829915243613591,
1230634999342959824,
1339008474913295595,
1229608080300420214,
1241063937169956316,
1280254894513225184,
1222781236405237224,
1387427931774722336,
1283643668419313667,
1389378298461669411,
1289274698079738981,
1746311977555399899,
1415264097490058249,
1504474980208152599]

def segment0_22 : List Nat := [
1721616658685117524,
1404012719824385051,
1277925511047693379,
1413225534345845947,
1273624902367692076,
1301153609038494868,
1694729462892143709,
1372816693195261113,
1196902107289163831,
1507775150481837264,
1704718351529947184,
1750174745823907999,
1387428117282406886,
1283643668419313667,
1389378298461669411,
1473931093795236897,
1759833771554074692,
1699272445670958087,
1262182692867768398,
1757652108701052124,
1416509106497558590,
1553984329969854561,
1283643668419313667,
1388663615903615011,
1550399451865237520,
1232971825566262451,
1374964709337865423,
1516644915022912531,
1381518921669385237,
1551490459801783354,
1493191809057476662,
1399583882771213536,
1377114699048920174,
1741916918247621693,
1275919705622824063,
1495366023790251192,
1237676370804648280,
1290546845770182918,
1744190538678143005,
1244323323420572322,
1372816693195673874,
1704660304946235643,
1190241198147100739,
1664140755854369938,
1401198926743572841,
1281312701560248485,
1389378302051039271,
1289274698079738981,
1605897648234202234,
1313935652791245843,
1517738613380652057,
1504475266362138636,
1417584004797852821,
1343372380642731113,
1748596462064899092,
1277925508852986998,
1408662561090575547,
1744125040692272329,
1273624900218756267,
1510007036804660372,
1615897608582487274,
1331234040636133601,
1500124292413012335,
1703880226402019402,
1741866433278949602,
1738442560575605803,
1497617823618417839,
1747599082901700794,
1285959113036370398,
1384899888813297771,
1253344525120914822,
1548128943154234400,
1559870934751710260,
1703607548288272384,
1201581821975313694]

def segment0_23 : List Nat := [
1219396015375277116,
1753115313141474363,
1415264458279214099,
1760941009939189052,
1707125970560344178,
1278130829702442086,
1266824560420031635,
1717283764908960979,
1152925185545505980,
1372816220748216848,
1717389343689508067,
1281312701560248485,
1389378302051039271,
1235309389452240070,
1557143007781026831,
1197964478055294406,
1710556980529570926,
1232971662473954399,
1374964709337865423,
1313935652791245843,
1302688402595064868,
1307383216312885303,
1269077351184084131,
1715041435443584104,
1747449965929051292,
1557381796167398588,
1273522714178489700,
1354684129322503284,
1386060959464832073,
1212047782646402567,
1171166120182306115,
1664468224371267794,
1259925983035654505,
1747971846542833793,
1362874706429185502,
1284677163157196297,
1329100754400625169,
1185716750103310390,
1333203187545516155,
1388693402644912612,
1215981078111584259,
1502045181175794829,
1401799437322349722,
1334325660063226021,
1340974430394922295,
1237388413489095687,
1201380451380586850,
1315077659895696493,
1417620274997651614,
1406399736148360206,
1269032238012667009,
1914324660326112669,
1338694992595810845,
1388348018590387318,
1192455659701954969,
1171166149012921458,
1162320515773354194,
1250068916987806776,
1161245163470006582,
1281629292384564457,
1267799740077147640,
1169008719419299051,
1307486518093598943,
1221950410356630753,
1642805838491078874,
1416834207997758565,
1156444853820949911,
1192455659709436928,
1171166149012921458,
1557705697929495762,
1219414635977988452,
1229725743013962265,
1449625867867147740,
1202988950398039525,
1187294063753327713]

def segment0_24 : List Nat := [
1366888731331642902,
1296145064144184802,
1434931015995090033,
1152924958472817773,
1705929734028104039,
1300569957505447008,
1232971575541834845,
1374964709337865423,
1313935652791245843,
1302688402595064868,
1309600957204642842,
1691846565528968363,
1717388871242056931,
1375910369009607866,
1264614335746015358,
1747449963765836890,
1916543866450195644,
1285959113036495389,
1688924749498011755,
1476227505395826766,
1388693302717959484,
1554136902255462416,
1712821940162453512,
1415264192002487345,
1182302096098366541,
1417620168492167406,
1477249086957853938,
1413225626660355285,
1273624898081876029,
1918740687663643920,
1273522714178489822,
1622648307151047796,
1244219488272924881,
1326651031580679701,
1208152181846371387,
1449625867867147485,
1187294066156631525,
1366888731331642902,
1296145064144184802,
1434931015995090033,
1330285]

def segment0 : List Nat := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22 ++ segment0_23 ++ segment0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a boundary1 :=
  checkFirst_sound F (unpack 10 keys) 10 segment0 boundary1 (by decide +kernel)
def segment1_0 : List Nat := [
1195132875909893801,
1386060959220667919,
1311734973086408199,
1917984888551815299,
1919115208562912400,
1362874706429185502,
1254789204473332233,
1185714508130351142,
1333203187545516155,
1631440281290414564,
1379979084619752448,
1153379418043957674,
1624679152345326602,
1290574931718965341,
1295011919548173436,
1625802880357669892,
1695923055074187554,
1279491028695884972,
1153379418127849674,
1293942876438701066,
1246468165569971244,
1375910375839927301,
1290536431631073406,
1295011917383896183,
1628054680171353089,
1695923072257202466,
1277010923453131978,
1547313543639063067,
1153469297994242464,
1456230833562069235,
1381799162033985583,
1516877831092577432,
1262182383558832501,
1550399451750929546,
1392815435515440583,
1173190359701898367,
1458481632595127349,
1446072531697378327,
1514864578484602880,
1197964428719501715,
1298267367666716087,
1377114447131688208,
1717283445764369890,
1705819155988545682,
1333646572163608874,
1547160711459887624,
1631439960674767264,
1163221947810596031,
1343225197288070175,
1246468332962538585,
1199173598439705605,
1558245852255261697,
1633682984358187031,
1628054742344253759,
1603535607027591274,
1215116487000377348,
1744191045614308476,
1196902530261581853,
1285954182976288858,
1691343935162762384,
1203712414749699072,
1216067568838658164,
1241265138104823305,
1236320585018446304,
1255764340893629599,
1509276599450612803,
1367979643375762931,
1923260554450983953,
1296032474791483611,
1169152838012720241,
1297367702609856746,
1371918400064004219,
1377114125076992204,
1214960565646133277,
1160950702391048228]

def segment1_1 : List Nat := [
1757672329481566256,
1553972118566355065,
1326373925731444736,
1380892166004865335,
1169890352827469875,
1287362103898893663,
1160139799560027171,
1212613993472986467,
1153318453341425899,
1401754213735748966,
1175695826541971768,
1301688927403391109,
1302775267446621325,
1314271727608531051,
1182316003417280833,
1315638357661311664,
1153447307761686737,
1688924749529561227,
1334279448804425806,
1250887019998072877,
1383760881800193080,
1253224664522654764,
1624679152345252896,
1699272688331672701,
1760536400386081859,
1695847678513537054,
1741916759337182370,
1291738285381723282,
1700284917784626282,
1297270279062533337,
1553972186056874489,
1166459904468199424,
1309891085290573161,
1173315294716822734,
1252388858466755704,
1169890352823276627,
1296369303153634655,
1423359926347218033,
1263595264642420841,
1214109327069051913,
1327474618346473780,
1156418149593122098,
1396170864493553062,
1399923524527845498,
1623934874316876136,
1164180886363928734,
1159859703267805609,
1263653320789091683,
1754282369190231049,
1691343935162762384,
1309607435107855360,
1241265138009441486,
1252388858466756064,
1236320585146963027,
1255764340893629599,
1243094121159078979,
1271162026735616161,
1593545305212586009,
1666456243529652443,
1193499083447532672,
1152931505810446478,
1303915695252208998,
1621824950113935864,
1748596678956417542,
1624679152345034137,
1171256013509306687,
1719459172126429576,
1300798651440315620,
1307532069463768378,
1929150440778379532,
1286114423873870042,
1401011191791715532,
1281345783579279878,
1250887019998072877,
1550399451751261240]

def segment1_2 : List Nat := [
1228457230822614095,
1451699782970409997,
1395252889323263046,
1494239928386692336,
1632987354226808034,
1518949177878398978,
1455079782192790929,
1161963038252046336,
1513427413268875392,
1553972047535816898,
1183711135204984832,
1212980144433609933,
1153318453341425899,
1401754213735748966,
1193710225051453752,
1215091205748052171,
1307320633359624392,
1417651019324720353,
1332052979182915685,
1315401994645718333,
1497798999523066547,
1554030168405852278,
1309888894837725404,
1173315294716822734,
1257077201815219320,
1308402391838649539,
1252388858466755781,
1167631968824726611,
1928885478668662177,
1930255335834108122,
1156422772057966611,
1185627581909674406,
1741030637078442114,
1547446446365098404,
1631439960674767264,
1746521453930486918,
1558246033761606687,
1210564849121601632,
1633683418048908388,
1304328991071195139,
1286130078630381678,
1153491434101769420,
1283575494298777739,
1739577022150205458,
1550399451750855938,
1228457230822614095,
1295011850090873869,
1417566373172758530,
1559397181887419492,
1704660122359793953,
1504445276234254357,
1404013117247300736,
1712823857818612854,
1512246411388886146,
1446210379574473887,
1388763604972783936,
1164181060104589574,
1203712414749699497,
1216067568838658164,
1202686529587212809,
1189048253930416225,
1242328298075283809,
1167631968753433673,
1414271762993057185,
1225017709464596602,
1154268506251951143,
1623937999285873061,
1214992256217419919,
1316325626074917062,
1352743510611279920,
1201865353228636475,
1156764302094576106,
1265769937450830250,
1176959028191845701,
1297379977615932738]

def segment1_3 : List Nat := [
1286022900267245801,
1299835272138196461,
1332290493024103527,
1286333084981150013,
1153163779636692172,
1559384592070648842,
1372573600000789635,
1253224664522654764,
1624679152345252896,
1228457230822614095,
1392113875966919693,
1199173598439499846,
1628054945014387713,
1161962842413701120,
1379329794111573116,
1754282548910042148,
1691343935162762384,
1309647020978350080,
1241265138009441486,
1253343348384641504,
1158642358465626201,
1169890352694759843,
1234444808277290335,
1244705081554727431,
1572094171451530330,
1606744263564399937,
1271162026735622405,
1750045392263710745,
1259920606576717952,
1160139799727797289,
1157818729839463779,
1263799772590930994,
1512301337460641935,
1217627951856764016,
1287300670246923753,
1400850828396759184,
1230634999788611584,
1265867762026253547,
1312877465599739923,
1180120254866632953,
1198211840517205161,
1175623148267352319,
1336565263360070789,
1345728606157134987,
1184698907041481831,
1560135891495924968,
1389590731949202566,
1232971905017839836,
1334325660063360142,
1237388368363533623,
1622436131447667786,
1517738637037661307,
1417583869523157004,
1313383410256227330,
1442529576484999560,
1192451380764471313,
1164363474652010757,
1209221148336101379,
1278130731033525262,
1308590508315219073,
1335712585747635330,
1621470105311501816,
1267104698377435386,
1290414450373965895,
1158642358272680097,
1401754213735749027,
1297194028083978552,
1175623299954270441,
1191744287643037829,
1336594030937532580,
1417651105509487755,
1292651099537452133,
1320002443640208435,
1389713582250476863,
1588990170268438939]

def segment1_4 : List Nat := [
1156762099833249076,
1375166201606619562,
1566411633474110487,
1372515185486480782,
1694637817776439992,
1164180740271982801,
1274792625487058345,
1180083044385679481,
1252388858466755753,
1236320585146963027,
1255764340893629599,
1198233610806637635,
1935601289248666879,
1214109327069565289,
1305250287249791284,
1154585184040994851,
1296145064179833253,
1596641774547483761,
1327571451608509565,
1347821133452553522,
1478489133631703205,
1304330899141191138,
1157707924663117831,
1264853990829475239,
1560137787508787434,
1621470037665766652,
1312877465152221394,
1166712722167033081,
1304050551593913368,
1172344623670070279,
1388763604974035642,
1232971448898130130,
1550399451750982798,
1237388636779007064,
1548128943049178186,
1435658068918602843,
1408760542050622792,
1199187896335205048,
1560138111766492355,
1335902238324135936,
1200329397777874018,
1399538940163265556,
1443422521691061274,
1416491045234115831,
1940186362478302596,
1553972993801207927,
1343225433493078236,
1246468332962538585,
1332021034209414149,
1228457230822614095,
1296222084602954765,
1174458180758045818,
1559385023606449257,
1280288060837424519,
1294092313538288879,
1298417811573753035,
1338885379893366027,
1163162508405676066,
1499758429647248415,
1192476759923138566,
1626926793627247726,
1700428170826723512,
1705960978062034948,
1703719787723158571,
1736529307407368310,
1159722102254861312,
1203712414749699427,
1216067568838658164,
1189048253938691593,
1255764340893629793,
1666480602650522691,
1351548702281463289,
1213036614605867422,
1153318453341425899,
1297194028080594278]

def segment1_5 : List Nat := [
1168830360351564009,
1371468160759355615,
1555119698173104265,
1299406283154370031,
1389808237636065383,
1406694564383901083,
1401011135956796097,
1281345783579279838,
1262182689560555588,
1550399451750929546,
1283575821726993496,
1228457230822614095,
1737343003886257165,
1287672372294817031,
1754921841868344412,
1200275795496492043,
1192517635089638456,
1399538716855280750,
1377135396439626753,
1700284902659019846,
1290518923272368403,
1196902110592107197,
1380414320590136413,
1747856261046745124,
1558246012306693151,
1720927588030899305,
1303135151251267718,
1631439960674828769,
1746311887346289752,
1278241781944136822,
1310842308129183053,
1297427594223922510,
1153163622015740025,
1622436131447940106,
1192476478372368438,
1392815602624851026,
1395252889323476995,
1271404931307684071,
1598423965762986517,
1275291783321235990,
1285919187244547288,
1388763593484812648,
1385009718076076388,
1288049409238616129,
1309871851392031755,
1246468332962538585,
1548128943049444357,
1305231800608558171,
1161963173121986071,
1190241670005251224,
1558375971788370450,
1553972185982741008,
1253593899495594204,
1158642358465626201,
1203712414749699491,
1255764340893629556,
1165438364742071363,
1287045087470084183,
1154092586536861731,
1156689537946184101,
1188264454779830694,
1329115107689748488,
1553393378349061645,
1164180740118119850,
1255839096957395369,
1160015612048585795,
1245283925146961960,
1232197394067732699,
1422135963963886805,
1380468992260444375,
1327967100774591979,
1479551422926456114,
1691343935108237005,
1198233610815023104,
1255605045319246079]

def segment1_6 : List Nat := [
1226187485622647875,
1236624042837947506,
1252528546241384607,
1189411002459972691,
1531369380507223393,
1247522466099673231,
1246840690662466585,
1948203775975085315,
1503154549535387766,
1949206669780183181,
1297045522437112163,
1195982796520190185,
1154232402750587098,
1268227292260366757,
1292778299233145067,
1298410129925035139,
1299397537565058277,
1454811557311864935,
1409886473080236740,
1230608834643605790,
1271412971791305963,
1418901440062089721,
1221866713248947427,
1519160098554190113,
1368212838115752168,
1506996261405046263,
1621756020236068552,
1418946313944465758,
1396369028009908452,
1631439960674627940,
1174423579782352919,
1748596681096029289,
1192451374472981188,
1279202792595039314,
1312827160354264065,
1741101304961427562,
1300550772741687300,
1558714439653524544,
1164180740271884456,
1451715202905314729,
1442705823965582755,
1412205277993441697,
1342201369765995819,
1209347456892004473,
1231975711132177761,
1953869019938421973,
1413467650492224911,
1473146804438568359,
1400872627637293292,
1282658436053469184,
1720398687926141223,
1547306492692139255,
1501072231389966579,
1222995930011202801,
1530115890098804004,
1285898894897773790,
1472802577847740909,
1412140474262851820,
1358961743988363480,
1483383223090345437,
1502411456051974531,
1576586664415069573,
1289484394609103149,
1342201369732712799,
1209347456892004473,
1954748081680504161,
1212613993473533289,
1159722072300791019,
1188178467387081059,
1263272073900553224,
1175623299671130255,
1371468160476133509,
1399158651080549513,
1409886447623985422,
1665206198684858630]

def segment1_7 : List Nat := [
1431268624394713355,
1520256649872594145,
1957069474037624052,
1420115692742851596,
1389795561264435310,
1631439960632684900,
1413365256072731720,
1476150718173003123,
1411079369189967565,
1473930802200032705,
1284690400135822352,
1690177386644284639,
1591237738263338091,
1550419663972080932,
1624965384175451257,
1174364335743968442,
1633682990783552587,
1342663514334446709,
1519003053999548574,
1399158524563676530,
1199173598439493814,
1552623020652216484,
1555994124378826858,
1161962842413744359,
1719416424306367734,
1746311574913037468,
1963668435523610672,
1400870478210426074,
1271465474482312192,
1218539427720114681,
1221849054492995875,
1493198446155331873,
1286330953280863248,
1420310995526805997,
1705073549581301990,
1153447297970368731,
1255415254528076841,
1715093574084219985,
1758689216553272618,
1707274387603314735,
1278130829702440087,
1264583755722622089,
1717283762745748691,
1400851636063512764,
1383761128674296286,
1281345783639221272,
1262182689560555588,
1255414804614681738,
1624679152429990992,
1433354450432640051,
1440070192279557417,
1179956644427603016,
1417583878164466788,
1762140465326974057,
1399159900750482531,
1201380318276440246,
1705073329466414081,
1226185317873591458,
1379388368777391240,
1287115870146297859,
1288049494113549397,
1435600577835916299,
1300638830530405432,
1339858544478033069,
1159928844708478993,
1756861709049865350,
1285180878108082710,
1173188272279773716,
1193549570788097144,
1304068145795075214,
1206121621131295751,
1264979364146071067,
1501416222625989866,
1279359191854734464,
1493192222451958178]

def segment1_8 : List Nat := [
1626926791479299207,
1292821618224111819,
1300550863094335492,
1477768392889061405,
1153504557453037854,
1165596683274618901,
1482895418708960384,
1720500717726756894,
1621765032131985650,
1436771755558986086,
1549823338133795176,
1153504518873538978,
1548128943153994185,
1197964428719785984,
1756425042921652762,
1479745310424334870,
1721645245970514450,
1481753028139981939,
1164447934190217246,
1756986980684033175,
1383001180489435670,
1432604655879312865,
1168016374401071460,
1289491114062238786,
1407764110987390303,
1553900435759225141,
1668814983511111900,
1226331708615322985,
1202988950340309106,
1190203793500959841,
1189048371320538203,
1210803100683773281,
1218497559502377169,
1449617155265962275,
1232052322709838309,
1434635342821063893,
1333601247465496685,
1280688291025451491,
1465190766032829975,
1548907898010077203,
1390671322177513888,
1279489597352933596,
1158642445509985315,
1380408266107915683,
1430332934938803691,
1199227570505281591,
1226331708961386539,
1202988950340309106,
1190203793500959841,
1210519507686212699,
1269163055310295249,
1293939411682126039,
1170137788141609491,
1236369131875627080,
1165489202884790431,
1339977046902978647,
1667501418775371786,
1254508844574447728,
1240195485380296203,
1217678393487699237,
1322124464770583601,
1695976055277418529,
1280340608839812309,
1275963684925447457,
1553900658968188273,
1598119270989396188,
1373834392162585810,
1241265138009441486,
1532583065328054752,
1245833600158442978,
1154086008051996713,
1180168531624798629,
1190391930049048745,
1189048371320538203,
1283986594628543841]

def segment1_9 : List Nat := [
1156883179524647197,
1152976484851994022,
1201925758045596006,
1378155423550657000,
1373756602799165140,
1750040259498365045,
1276232897643193344,
1183711135204984995,
1428898031076401357,
1173402206648489259,
1153307563445848184,
1401754213735748966,
1297194028083978552,
1194046799115098345,
1182375258738413771,
1347857361507911791,
1314067247440991362,
1215092707982178625,
1168754629046052040,
1277926191116920042,
1548910650130007577,
1392916583227599048,
1432320729197748428,
1488572718296332502,
1287100486930997263,
1288049494113549386,
1435600577835916299,
1300638830530405432,
1339858544478033069,
1159928844708478993,
1691343935039370374,
1226331708620942336,
1202988950340309106,
1190203793406568545,
1376026793992078427,
1238719750588104793,
1293939411602480377,
1183506645870780947,
1358075561386649805,
1159724227114387668,
1167632648234972515,
1155628691660428705,
1300672834568393746,
1281855861537459705,
1235650033452748317,
1970545996126625857,
1188178467387081055,
1263272073900553224,
1340374106944700559,
1168830360036872359,
1336565263647234271,
1490945679903827083,
1507697849669964273,
1332292686902903909,
1319882760082571581,
1236369123285692518,
1215026356101935263,
1382745958519059654,
1153447307761642199,
1559384592048341533,
1174364458557922379,
1385072615595879426,
1693439732970801217,
1283575680152470572,
1253344872007560225,
1624679152430187552,
1433354450432640051,
1750912067940158522,
1478373919590683911,
1397515684253226054,
1701537454768633082,
1705980776684162208,
1557388428716825713,
1721665918950650395,
1164448262705935474]

def segment1_10 : List Nat := [
1434415448996422807,
1285797614757959751,
1622436137982299329,
1499758429647240207,
1972681228396044294,
1340043448283262368,
1164181017228316883,
1245833600158442921,
1154086008051996713,
1373834392162586021,
1241265138009441486,
1202991427185990112,
1190292953800799329,
1376026793992078427,
1158642445438713945,
1156883179518415267,
1380497455008715174,
1201925757741397483,
1378320444533302760,
1289540222781215009,
1354540356321951018,
1446995884011235447,
1458069136528694440,
1625228980253726752,
1691343935242357276,
1293939411682125824,
1373829208462139923,
1190174270887611598,
1238726403241870427,
1244507559324406009,
1241265138011518485,
1762349082725102048,
1237384937883386000,
1193637546564866071,
1284936656787343563,
1245485771491652113,
1220865832132846633,
1370292768790503959,
1289287354371265655,
1233254023246654815,
1297045522608087291,
1194862406240723177,
1270158321604642319,
1306617889097412663,
1277950332054440424,
1286373891212780057,
1382820715624077840,
1261547942704584761,
1256725397869049357,
1165528564112574659,
1216128068828226647,
1185580442496229897,
1207007650361086080,
1394022931580938762,
1494533346601201776,
1631439960674662457,
1435657802642306075,
1246468465197821102,
1624679185730602028,
1384899890971350154,
1237388258912190480,
1332021401419359472,
1497617628107240842,
1255702868217082183,
1695923191522236706,
1208153309966737451,
1632558377283785729,
1444620864847247536,
1289274267861009525,
1433426848723836005,
1298417954183048398,
1165472604983894044,
1398896232811894818,
1631439960632684830,
1478373769359873094]

def segment1_11 : List Nat := [
1219519256851747154,
1750912106613990459,
1753245481028785415,
1282475279469999182,
1633044369929381054,
1173190126511610993,
1389600761742389525,
1251342099681867996,
1326651031580657951,
1157481413576031291,
1484476124317622695,
1196276425178521902,
1422135963744803069,
1252524267385087191,
1158676545113122899,
1196959192660883875,
1617020982272198862,
1167687965165579385,
1360548885892070817,
1347110962655659116,
1704290348729402857,
1217322310245564534,
1250887019997954526,
1705929883366466616,
1379329781272163424,
1695814687955360840,
1276240743581664313,
1312839396997933111,
1290397849131008160,
1740694170006732004,
1747526890733739072,
1365717100308672993,
1202588692294852060,
1261547942910765153,
1234207399732196877,
1173402206613015047,
1976527242287656056,
1207495810970952169,
1195115573752806926,
1558264367967144438,
1214981460817382527,
1695285437248282822,
1153447454711180432,
1343225197288137738,
1192451321782905897,
1300569483681108993,
1219519256851522889,
1629181618237379647,
1281475393828122813,
1387126498648296453,
1622436139965156443,
1619238037503507530,
1417566281733785602,
1289274267773977717,
1339858445538571575,
1301971311779788825,
1278130829702440087,
1264583753499640969,
1309764784674151554,
1691343778625581324,
1199323677809715200,
1251108088949305387,
1250140685887243551,
1162519205018495286,
1293979013637912632,
1230007249629552147,
1309890461643637875,
1283762399414847697,
1350270945197199645,
1217634407192666594,
1164181017154767268,
1398708625618586025,
1279262571193438259,
1366245139001902115,
1359120304373326300]

def segment1_12 : List Nat := [
1196852541526119538,
1156527920373565646,
1398965832653041056,
1631439960632684748,
1281345783639263652,
1262182689560555588,
1255414804614773917,
1624679152430371921,
1433354450432640051,
1219519256851747154,
1480622473751323707,
1699272701271866408,
1392815460953879590,
1275919705622824063,
1495366023790251192,
1703695786598436000,
1622436633981816053,
1286280628918045973,
1153447307539678623,
1385072615622091786,
1693439732970801217,
1255414988341871660,
1246557187296744529,
1473930745871764485,
1502045416334777447,
1338764835129715866,
1215981149680094426,
1750912106613943470,
1398966038769607704,
1201380318276440246,
1336563488236472657,
1208153796236565564,
1633682984543749320,
1287115870146297859,
1339858839955209301,
1190241139188817987,
1482895156714906775,
1153447307617466430,
1178899821027042314,
1633682984301497427,
1281345783639263652,
1753115313141043245,
1554113956276161705,
1757594689279940694,
1392815671619374205,
1397515684253217312,
1721666001606574351,
1762159221735214264,
1288049803422457247,
1755402474986382526,
1165473007542706204,
1164181017154771187,
1162269645181634985,
1348893124993443896,
1625980952988619243,
1190167642676334802,
1243454198014608475,
1767064803668463777,
1237384937883386000,
1285121287495115799,
1199122004182792721,
1156478542202012715,
1248754045873567136,
1458225134036266143,
1268318709565519904,
1279830885684857067,
1691326477139093622,
1359484758476728320,
1165438364426482802,
1258998218735280215,
1158642358538997811,
1156757714705149347,
1214059993660130724,
1242016337468972387,
1189048254091770953]

def segment1_13 : List Nat := [
1234378832200385889,
1194008477306256903,
1166442304346629262,
1286378027339513193,
1153447290712835498,
1210445990396863498,
1624679152345324548,
1625803211779673179,
1552675677091694593,
1601411411871925367,
1703676236714253608,
1689058044860769359,
1262182298683558071,
1550399451750929546,
1737343104429646897,
1250887019998153820,
1290397962504512568,
1226185789079521455,
1747727825373439122,
1163162897144231972,
1559384950622413929,
1315580181144439808,
1237388643226616286,
1548128943049178186,
1253224900614753371,
1624679152345252896,
1400854961088312347,
1217151852600159274,
1629181618107552776,
1298293470981951491,
1336575276071834759,
1289274267865025590,
1339858445538571575,
1301971311779788825,
1557153906363999330,
1417583874799935488,
1408662531078323214,
1269032240149664897,
1981878654736672154,
1388492412401342953,
1689057668335026657,
1288049409238616247,
1548128943049215068,
1253224664522654764,
1199204567212196896,
1377135396439245881,
1161963134489303040,
1415397074037694685,
1302688400457325720,
1378162488593579022,
1311818674312690714,
1299391278954550401,
1269032246553187563,
1514492945409084774,
1982868404038859924,
1315631763772942826,
1739577022150083038,
1712821948901760072,
1718164504611140704,
1314073054515566820,
1311818646219265044,
1984121623910273212,
1416778115427016846,
1241867834695845073,
1308402391991729225,
1183708964149355717,
1193846435554051277,
1182412664682336459,
1294940065884204143,
1387153867324658816,
1352596121525042275,
1188178467387081019,
1168940427278251016,
1344576415683726559,
1319903406838646885]

def segment1_14 : List Nat := [
1694709285204934975,
1155642283711232144,
1351476836945727506,
1300996159706437022,
1169890352630388217,
1203712541734401375,
1394252246728926324,
1256896830337238236,
1475467329549650115,
1235651750400238063,
1303949015407282241,
1188404089169479687,
1160066131207662951,
1416936623340758758,
1253126833764271454,
1161991429007900761,
1153311837720263013,
1401754213735748966,
1324314614245198136,
1286022899879137783,
1318581798165309933,
1346001602077889763,
1529081309649086567,
1352554504363593835,
1313613084938616123,
1331257044858413175,
1274518931994281310,
1189048253892651129,
1223918115198361953,
1181461536578782373,
1182373059715158183,
1288182500705889391,
1388279767227346048,
1188218027253963161,
1169237321104621576,
1528095921082063071,
1389478491848047093,
1153447226288327077,
1384899888968855741,
1400855158665077849,
1399647899167548465,
1397419033583940646,
1235199282580286587,
1332021330554465302,
1173190346667371043,
1417566281734179199,
1444621382321509476,
1232971576143881239,
1160950291760407694,
1557153932215592034,
1213904098123053073,
1298267186963456006,
1293924096708570141,
1770214933248825508,
1691416425904055787,
1282658453239640064,
1262163642711825703,
1219414515624663581,
1293976817550635545,
1280219741231942163,
1223318868604441111,
1367986303796296996,
1373773935117744588,
1248837500240302224,
1181254845727796383,
1215024157087010983,
1382748122106683592,
1691260506345940517,
1203712541734401024,
1216067568838658164,
1353573810626960905,
1269119047923307732,
1190606528116445399,
1283703001630983259,
1329794490114847005]

def segment1_15 : List Nat := [
1223918115227838751,
1234264515373314213,
1271399454171214343,
1770496367420083705,
1217634407692730859,
1303948716904956977,
1172641490733863943,
1254312049712873726,
1185714507762212902,
1691260506346071781,
1366114100627646464,
1173315294716943836,
1233433303771524216,
1627158653209630971,
1463906384709995730,
1238667004893758586,
1253343348384641273,
1158642358465626201,
1208272087168362915,
1157481280633315385,
1234264515373314471,
1276809162465118727,
1154624751248925737,
1671054420633196965,
1410762584112633998,
1153316263120048385,
1167632134054208862,
1375179173494001057,
1172643570573724695,
1254312049712873726,
1185714507762212902,
1694875568830547494,
1253224909201473757,
1624679152345252896,
1210446137283109937,
1199187892098210820,
1621299545573331969,
1488572788633860096,
1691260506346331381,
1627158653209630720,
1532586279027395794,
1243579623920403938,
1359484758330036385,
1329794489975354482,
1180168531452504351,
1224443699894724777,
1293976817550635173,
1256679210197525011,
1463765548344035523,
1987610849305485434,
1201923561203311081,
1391833443529205226,
1155568291108115747,
1491996725946653099,
1340375115117922832,
1425645630441805834,
1559977268763243815,
1623862431493623200,
1400855235951329758,
1517738817388334174,
1702407958652497444,
1625802801777388546,
1694610588742426625,
1354924891111126160,
1167632078275099721,
1259216796677923233,
1154086072547807283,
1212613993472986533,
1695299293206940907,
1394331387850881168,
1208681101198928092,
1157481280633315385,
1353649512613294503,
1253217950827148500,
1189411002468315225]

def segment1_16 : List Nat := [
1210573749644064097,
1283762399491425489,
1989995462405473565,
1167638660014867574,
1990988550995197345,
1235651005235971561,
1427662270329212993,
1156688431891351911,
1304955376822704548,
1333281370168338154,
1550419147535564918,
1217151852600159274,
1208153316344042504,
1555993885083536390,
1574115830528096716,
1394331387850881168,
1208681101198928092,
1157481280633315385,
1353649512613294503,
1377505251656070356,
1192454518698228245,
1483136971926733941,
1309554813078449539,
1502279476886835409,
1290669474943635845,
1283762399602764961,
1289471046815221021,
1338030069680178527,
1993240350946409584,
1235651005235971561,
1427662270329212993,
1156688431891351911,
1304955376822704548,
1153447587762120427,
1739577022150517770,
1550399451750984775,
1315462758444125272,
1178900053469717588,
1174364458558440565,
1217151911814671362,
1629181618107552776,
1391808269623979148,
1192517644723952712,
1626927028714382446,
1590053689630231558,
1388334717330327565,
1395103501786590453,
1555993802542775417,
1719416533832179743,
1438919338543547420,
1195804715271071792,
1995126659342273640,
1164181017428351185,
1203712541734401449,
1216067568838658164,
1189048253869876745,
1574468770593857889,
1237760934228873360,
1155194245088400407,
1208332722519763371,
1157481280633315385,
1241941362781266343,
1170268513731381321,
1322268288771964255,
1305059956841514489,
1756794239426262325,
1187834460907766262,
1365717100753181224,
1203813541805743580,
1308611420267524212,
1166459881625344197,
1246952964177866089,
1394333578303682819,
1311137992721606876,
1353609905571951835]

def segment1_17 : List Nat := [
1257075020437517524,
1232956067441297603,
1306582355754934523,
1269119796661831179,
1171249388745470167,
1190210638809744594,
1235698324990897243,
1427961267604310081,
1185797225609468263,
1321867075475750018,
1172656761487924729,
1426770299296184576,
1691630751441902602,
1354587923454896128,
1189048254091770953,
1161991428868626785,
1166459881625344357,
1252465794176088425,
1155194244972942419,
1156757714705253803,
1214059993660130724,
1297045522437112163,
1266779360242725097,
1246396566434101319,
1353609905498632451,
1172337912739693780,
1185716749654465790,
1337706787172886651,
1695304286760868054,
1315462764891734494,
1174364568005141588,
1219396015046962178,
1554876628697900091,
1399647970030308446,
1750912021913961533,
1262182269738634328,
1476227780261088261,
1235309082530929192,
1625803140915168269,
1703676006980683777,
1555994245827234870,
1255414904478976749,
1753115521534090343,
1704660049601202513,
1153447291358609620,
1400855349888984074,
1210445989245309106,
1478373711288525873,
1757595009102027780,
1181161381704122742,
1695304381152799746,
1282475272941622471,
1487559190364935203,
1388387545141087525,
1591237738263432388,
1395103613359365412,
1476150668553385076,
1624965384175451257,
1695798125214679204,
1703676006980683777,
1704660312530455606,
1479700828298516480,
1691327060461206740,
1691327060466112897,
1691327060032340195,
1691327060038632854,
1691327060046816607,
1689675593616500921,
1694943354216096951,
1694943354230879564,
1694943354251707748,
1694943354264220858,
1229183631546843335,
1235940130430384141,
1244727427196080143]

def segment1_18 : List Nat := [
1244727427290362169,
1281883223550556393,
1281883223644920877,
1623944815363796007,
1437106984084056064,
1522532327805367581,
1282658453239640295,
1155194302855404839,
1217136467417081259,
1156617178377618481,
1418876975675609510,
1239936921706227939,
1368212838115752168,
1554990154812348919,
1509941011650247151,
1420011987539519591,
1475512143417158188,
1384317296864240856,
1167020663841747422,
1179141682121217048,
1278491334238426436,
1350545558278811161,
1461970084893551729,
1493179964622830697,
1358152013796512037,
1559601405921129691,
1622633328343515554,
1704097014619807081,
1476151005608487958,
1174423901916325025,
1705224099944901634,
1629181618220927196,
1399616766016393219,
1395252889323263046,
1673416128539889824,
1753304331834467537,
1183484977241118157,
1417583874800120929,
1750847003461635123,
1755402731384186411,
1757594689162408690,
1164448224069052446,
1404012827336225141,
1410894664167439573,
1712809428876629162,
1559837062667422989,
1385093405203234934,
1288049732589364234,
1388743009412140185,
1334279448284055568,
1395103480474231884,
1444638684531941388,
1343372340848037911,
1316269808565636196,
1332033317866920971,
1215116533035319527,
1440209836689198204,
1441170816443348238,
1403239627004026908,
1341129461665377431,
1277925216991974420,
1273539271536555140,
1559614074596333805,
1622633093409013878,
1517738819542175966,
1288049743127137380,
1629790043081100441,
1298293470981951491,
1197157484128799864,
1388742794776147139,
1334279448284055568,
1417583874799821900,
1343372340847971427,
1332033317866920971,
1392815424424506626]

def segment1_19 : List Nat := [
1397515684253270033,
1165472547138150428,
1291633872032890216,
1466112035161018402,
1395117766297639273,
1173646405882882254,
1325460244099247224,
1178992116520457299,
1320701588846686532,
1331283183747011611,
1269119489282247849,
1190307116415529175,
1156764895989022811,
1486225261919038884,
1288307879384833063,
1200442588516830371,
1185754089097809979,
1181129587260688514,
1172069643753528462,
1388626537129153792,
1438160382349924572,
1178227152640012821,
1251106848773310539,
1209613722452027679,
1277310529020557665,
1160267461028799529,
1428034707342434659,
1231975335199830550,
1333302141444553941,
1553448622997357028,
1325184320507430314,
1755321942114571347,
1754547007753649280,
1437234592485771473,
1227313385963889949,
1296226446249872915,
1423378470942260337,
1428174666367825001,
1401158364501803544,
1153051483421715190,
1631440337281077470,
1390542973507634368,
1559677347729466529,
1624679152413171730,
1704318173601694770,
1555994053229173873,
1192451380797985326,
1209221351118115841,
1280341127277817034,
1271442490964546811,
1475511640040979729,
1437234592485699814,
1282658436536022301,
1418953903312080167,
1277950332054440163,
1465116903072801305,
1220493415716828694,
1199636660453981226,
1506701731202980059,
1510082718727469167,
1174850691232305255,
1437774492649945618,
1280673981054317077,
1465326889652567575,
1222134931691584800,
1460525471171365082,
1388765877301842135,
1422135964032410624,
1489681283679420631,
1416936764105662199,
1515484364481447056,
1314033278664056863,
1302688722701231232,
1277925511047379982,
1410894662009500804]

def segment1_20 : List Nat := [
1264583622507611436,
1514492713644432514,
1510006940103929009,
1153051483421649040,
1480622526322299102,
1550419276171945238,
1397418886317689907,
1750847231163080008,
1316227587963792118,
1704101728430042165,
1217289632094857776,
1199173794890207628,
1554876953712233478,
1286020111679610880,
1164407234046949376,
1277156696108761513,
1154086072476506153,
1190307116373879205,
1487587637107703899,
1418914301262011621,
1165438364683622627,
1158642428151929943,
1156474118314445219,
1398511853518197158,
1153314122865326391,
1297194028080594278,
1264669287907356905,
1268007757150244074,
1175625490012122139,
1301662366248082565,
1302919334604299405,
1401089203799179371,
1385093405203234934,
1343225132883134466,
1444620864847247536,
1255414905516017002,
1440070228758398032,
1435600539977113618,
1280287966545214549,
1275919707700159737,
1441170709199189030,
1298417928424778958,
1336575142787157259,
1785714815136863405,
1285953995755653353,
1209613722515142656,
1322942423750497633,
1153105301666298891,
1224194139856341348,
1286020112030263354,
1439126811316549632,
1171166090242504031,
1238667004893758674,
1466202097349401849,
1232956067441297769,
1276945408346605819,
1351549096580618281,
1204738400635062686,
1246926591153460369,
1231968197097316611,
1785856589730718938,
1172307009418064105,
1379474923217704188,
1311791265911945447,
1153314039184636985,
1401754213735748966,
1324215625848201528,
1285923950310889975,
1591445566264642029,
1501662562703701310,
1153381624900075826,
1691327507913417738,
1495365538312141026,
1628054675711759361,
1695881290815344914]

def segment1_21 : List Nat := [
1392007828842458314,
1395117766297639132,
1560634986981358798,
1434635342922662097,
1453672240988397677,
1288171579709240451,
1190354419006494883,
1198231361049149531,
1232956067441297663,
1188178467178501371,
1340077212802752520,
1172246557753372839,
1237388276147446018,
1153051483649037052,
1548391869278441694,
1388633134204418253,
1288049672549779472,
1550419597206834329,
1275919705622824063,
1552675677749431480,
1502045415980506875,
1705929998468177928,
1270238814441619611,
1401088697765958907,
1385093405203234934,
1548392095814165514,
1255414905516017002,
1395103501717242960,
1288049672549825576,
1246539691737570315,
1332033427366906885,
1192451380797985532,
1552623020652143698,
1300550785536792579,
1554962601289768154,
1315077863870996871,
1415396945164247071,
1599922735302315091,
1395117766297639132,
1466447465752557774,
1232956067441297769,
1198132414867622139,
1238726403341789439,
1243093588366082297,
1155628691660469409,
1204738400839058450,
1232289892364506257,
1245431140474506458,
1276034927568135209,
1168966708100647075,
1307292066606236895,
1390629611614971105,
1162281800699098219,
1188178467387081061,
1263272073900553224,
1175623299954270351,
1511108516898789509,
1319668281227220467,
1153165021039249971,
1474080627557087447,
1219396353169782989,
1478373883190469691,
1476150668553310386,
1750847003461632016,
1705818692157475060,
1699259058360912939,
1629477444906080420,
1439027862664501283,
1223918115252221279,
1310940025865684133,
1466154966565558491,
1232956067441297769,
1287078507508189435,
1288567339621686401,
1176959028185585827]

def segment1_22 : List Nat := [
1297049070786870594,
1787085756887636201,
1268989286222449874,
1463846986428002519,
1180086070197389434,
1340972158405419152,
1704328803485043967,
1283770433333624950,
1691327437111469066,
1629181618107412877,
1624679152413171730,
1632558615503080871,
1417566799208138754,
1554876628697498670,
1199204726150112534,
1515484748754291718,
1314033278664056863,
1302688722701231232,
1277925511047379982,
1710634728038741124,
1266824427205020990,
1514492715794009446,
1512246641025152159,
1369094413642944656,
1395457287879096737,
1672274993617302734,
1475517238531062261,
1157481280490059247,
1158642428014512551,
1156762099833544099,
1281829488037988778,
1219414515640227357,
1251192621090615833,
1227313385670983967,
1206157956591155731,
1572952766247325174,
1169224042139508204,
1298284867608684767,
1455901969353994469,
1622632872116850431,
1401056115015721994,
1389980738469974194,
1290584989413622835,
1433354317250784289,
1246539876350872670,
1626926502924160005,
1316227587963791363,
1179034250968736792,
1338764321863502931,
1250887162826812556,
1499758220356611143,
1298267092600004614,
1299320556610554989,
1160950197677864985,
1534620540916202663,
1631440084918075510,
1691327437111461056,
1288049663720717397,
1559677485112708249,
1217151730226262413,
1192793478099540996,
1619238037503775745,
1316228000679741442,
1343225519519542325,
1334279448284056116,
1515484748754292479,
1314032955512856607,
1341129848231535744,
1708120140511581204,
1311818672157867034,
1273539565816351891,
1613644805963881789,
1286150428183404926,
1286150428131120236,
1289621586398944357]

def segment1_23 : List Nat := [
1289621586413617435,
1289621586434210103,
1289621586471900282,
1233481622323897563,
1233481622606905486,
1559613788815677647,
1438087812651113472,
1335635263175583253,
1218753868382453227,
1282658453239640355,
1262163642711825703,
1222956014730567197,
1239849319179245860,
1323172159793727720,
1221068396749169675,
1549628024799918615,
1631439960510001508,
1737615611863960916,
1622633249143006529,
1179956448713996493,
1316269918155957353,
1174423901916312603,
1208153309966674946,
1389983022452216833,
1628055013732469929,
1307531671960078340,
1312839090750825565,
1741100993984086307,
1708119941949414591,
1715095322333676608,
1308590471795318045,
1153159227953731896,
1293924096708565331,
2019038812661045412,
1394990372429996242,
1536300663369454798,
1631606414280818883,
1198277521589805305,
1228912164505399551,
1247781976840148497,
1321036857404845201,
1291645960221521947,
1177920018456861947,
1779505764519454795,
1598849414861124074,
1199323169695090900,
1491951884375798827,
1347745138301153408,
1172244358726093989,
1303798935229326592,
1514335402059082191,
1535152923891532297,
1271685560719777910,
1488599196781055481,
1195158196366442993,
1304333452356850166,
1336565263269646479,
1455902013377409163,
1164180891527258882,
1514552345077416361,
1559942361314054665,
1271167396113370599,
1183480322026704377,
1155194302855404749,
1343430312561090987,
1401158742391657555,
1157496650926860770,
1154509202829494695,
1272402457994058786,
1448439615757468785,
1153318665014520937,
1517738811143398410,
1703207741589310564,
1389982852763913388,
1246557395524948993]

def segment1_24 : List Nat := [
1550399805997540550,
1209221281056462851,
1291550958817695830,
1372845820421353670,
1737615959735342421,
1316269918155957353,
1297068794439742491,
1312838915740346423,
1745197639821438042,
1164180891809406180,
1601256398217478569,
1200451691730085025,
1157481280432045115,
1353609905498632615,
1264644054730158292,
1330843537029225731,
1335786783147921577,
1261061832973660651,
1156518163275318797,
1639400430094263714,
1334467443484173399,
1177825810413797593,
1382748851209840715,
1341126138351689857,
1181350495682332927,
1390210551419999374,
1474080276403454313,
1704110007928771837,
1480791543833405903,
1219396015309216881,
1478373883190469691,
1517738680065961029,
1476151016378363029,
1237388500473692176,
1165473000064262221,
1153319038445185054,
1375099167672017930,
1737615609715762497,
1517738490248797545,
1316269370581737484,
1383761130813908073,
1210445990659114051,
1741917215121644548,
1226185780675193295,
1246557240636417170,
1191203651926264837,
1280264874698605687,
1271429586730743025,
1633014731514845483,
1703766103608019163,
1369561590069082112,
1631645935156416929,
1154086072663405817,
1292588073374191013,
1220522822251672707,
1335536248073283095,
1193637547101765099,
1180167461975364811,
1321831859965148304,
1172656761492033017,
1426770299296184576,
1203210]

def segment1 : List Nat := segment1_0 ++ segment1_1 ++ segment1_2 ++ segment1_3 ++ segment1_4 ++ segment1_5 ++ segment1_6 ++ segment1_7 ++ segment1_8 ++ segment1_9 ++ segment1_10 ++ segment1_11 ++ segment1_12 ++ segment1_13 ++ segment1_14 ++ segment1_15 ++ segment1_16 ++ segment1_17 ++ segment1_18 ++ segment1_19 ++ segment1_20 ++ segment1_21 ++ segment1_22 ++ segment1_23 ++ segment1_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked1 : ∀ a, EntriesSat a boundary1 → EntriesSat a boundary2 :=
  checkSeg_sound boundary1 10 segment1 boundary2 (by decide +kernel)
def segment2_0 : List Nat := [
1153459402236660489,
1631440133421218007,
1737615959735567552,
1476150683760882940,
1750847003461632016,
1397419264253644335,
1290657554267343038,
1435657791957329990,
1208153546051324986,
1626926502660834504,
1628055127644941474,
1297068719310161924,
1741866383793232960,
1160950294557899526,
1340108427778761752,
1720448735846613040,
1482894875298079895,
1271277833622428914,
1293164494174112768,
1384997355543194736,
1286150428200902202,
1337747390775737515,
1515498831295283358,
1536853587796373706,
1387442996025577669,
1575151783275135186,
1153198850239105280,
1484257593119729065,
1474080055289477410,
1556383280994365502,
1153307706297737216,
1153390347974773041,
1678720515988423872,
1461943865757372521,
1559371889712272139,
1743474163058901479,
1739868856911921674,
1750238373851227184,
1632588422840320534,
1792433036464591267,
1382825125970597225,
1737615400526540304,
1375099279476198740,
1756718888755405101,
1474080055291824416,
1174897188217050365,
1153508955501396504,
2029176769421276412,
1335904605028216974,
1153459438785559058,
1705916693576991801,
1381518947456148591,
1315077698852397359,
1721665909081276687,
1441564778633104467,
1164447934138837561,
1153459402236818583,
1208153546051324986,
1552622612744799432,
1744125085531745442,
1435657854325852350,
1237388410533215319,
1750847093710475660,
1201380411933157446,
1557973366701460589,
1502045416427260681,
1300569487055052808,
1297068794439701567,
1741866383793232960,
1160950294557899530,
1340154607267128344,
1720448735846613315,
1482894875298079895,
1291550743214726386,
1195133018718053385]

def segment2_1 : List Nat := [
1217321038962067983,
1261547930027967537,
1515602043447899661,
1254410854929072332,
1285232682689703435,
1153459392728928012,
1415397460641062943,
1504445613378518114,
1192517567249468585,
1629181618139075585,
1316227587963791665,
1302688724826696757,
1277925511047379982,
1413225534345848002,
1269516025334316389,
1510006704100715731,
1507774933641788564,
1272267413477764240,
1676997961492710513,
1703718942298909801,
1187958932411447296,
1391115918846472200,
1290680933705318889,
1199204560893166649,
1626926502660901894,
1246557578155502754,
1550399805997540550,
1502045416429297421,
1300569478532227080,
1297068794439965700,
1619237622029658417,
1179034367916263426,
1383761240455791662,
1718164157006100803,
1633825640718287139,
1316227587963355625,
1179034250968736792,
1401249731434515539,
1399647693066791978,
1237388410533180454,
1298387162599947338,
1440209774439357544,
1312827054440487215,
1703956891398314213,
1217232329989355520,
1261547930027967537,
1374743580045918733,
1183902569522575383,
1185793703738620109,
1193496851138283648,
1516595015528310926,
1366843012259484174,
1154092602638905826,
1797070781879949733,
1798291176327081171,
1258997039299057884,
1236303014056215603,
1162393801840433311,
1496791308571835749,
1188178467387517346,
1796066675074015240,
1382887690331134082,
1341126138351689857,
1180227179200691455,
1742167458671840400,
1755792672751377408,
1392124779121892352,
1422135963521598587,
1596641774452406487,
1153152638710320704,
1480622711121618199,
1750847003461632304,
1290575096017353815,
1629181618138776780,
1192451380797985234]

def segment2_2 : List Nat := [
1619238037820445697,
1316227593536555010,
1383761240456145456,
1539265916702884937,
1435646813943229922,
1596642018191800805,
1153152638710312720,
1338885346012144919,
1237388410533182504,
1392124926914362442,
1192459077379293213,
1626926511113149504,
1695982567327790275,
1629181618220935211,
1173190346667370801,
1444620995685014725,
1340154316437234712,
1681134598083551260,
1378279820022247568,
1755792526429911204,
1750847003461632304,
1343225246780652618,
1380707507092272155,
1160950155998017561,
1759833507633814719,
1416491514876660087,
1401079584738273377,
1480622711121117394,
1237388410533182504,
1397419114019060810,
1379329817812536896,
1697130421088808720,
1377114299679593814,
1744124744156294364,
1478373919590737007,
1178899819733860821,
1342406409111903257,
1718163967855573315,
1485188439416745062,
1378245983081895214,
1383180521026300430,
1328780828237471873,
1183901691263912461,
1401482681293853840,
1755792526430015842,
1237388410533422359,
1397419075402103882,
1624064748652067880,
1161963134489303466,
1314032955513066030,
1398445190364243072,
1381518947603573078,
1201380846478820380,
1704659913094433111,
1300886298866811977,
1342405978449155245,
1437988740449475648,
2040222168082570315,
1703793323017605474,
1237388410533469652,
1476150606185385026,
1391808234973783201,
1219395833458551948,
1437816093835370035,
1338764712665711677,
1695982842538386491,
1379387984450136107,
1633682985077476564,
1298293470981951793,
1299320592140504184,
1315567036124945512,
1381518947455745360,
1182369190260154671,
1172272062180874277,
2039474537680378995]

def segment2_3 : List Nat := [
1703793323017604227,
1478373883129143302,
1377114263146198054,
1336563082595717174,
1332021034209198384,
1214960479969246295,
1440210117196992978,
1219396304777736262,
1757594803000902729,
1315567074826986642,
1381518947455745360,
1182369190260154671,
1172272062180874277,
2041726337494064243,
1213958866472225123,
1260214290976086324,
1272402165939063937,
1676699524616406129,
1682430030070859881,
1521180939787595170,
1153152782982070572,
1502045416806917399,
1401799584667197448,
1696778887929244846,
1699259058360502277,
1498932429542700432,
1153152830634509515,
1153013614230474517,
1153020211722668431,
1153382661895702927,
1153310137949179671,
1300425139518793496,
1539239600274562048,
1317374438158675426,
1194007118960756937,
1300888743102682315,
1637447098399218688,
1382739513259176355,
1539167996267851905,
1201727735285682658,
2045981289404769770,
1214109786630552585,
1496783871699721524,
1374743580045918634,
1183902569522575383,
1638184580773641421,
1153316362184127619,
1625146880926289327,
1719416292138764687,
1515484518002435200,
1297069096423448797,
1210564538910877739,
1632890670165693441,
1417566412571953154,
1404012719824692355,
1305123719918105718,
1712823860041231523,
1273624902785666256,
1512246641024931131,
1802724421072651407,
1742167594435084647,
1719416437163958303,
1292280771281890340,
1377114643531695336,
1744124728196967644,
1178900233110831131,
1638184601052277877,
1160015611831925891,
1245387236290299944,
1272501165999813851,
1676703822804927601,
1360422656596502633,
1802565987684478259,
1602693528567635303,
1684921696499710162]

def segment2_4 : List Nat := [
1250140782669360329,
1398700052548952374,
1261472993892284467,
1435646814449610253,
1414246233282010597,
1327654928592874625,
1433508344471150898,
1154086007908407508,
1155628691659998629,
1284811272309904402,
1516039964759977489,
1367986291985126602,
1258998609030991644,
1208333113223079709,
1157482034026159907,
1161992231796971294,
1683613743227177539,
1500577645643498849,
1198837168536620032,
1193208716974427136,
1298800454612581376,
1627807275761303552,
1377870589644801024,
1292291335924551680,
1185717100847108096,
2057482885338147397,
1697616594403244455,
1619930662309761024,
1174075198239478784,
1706626766856590336,
1179706944101585920,
1317067807479601152,
1744911808552803328,
1749414362851614720,
1384625014115705856,
1746040986726606848,
1563327186736032768,
2068278346621718027,
1515682783462996173,
1195159019376335665,
1480781355020206898,
1171835843502932787,
1215]

def segment2 : List Nat := segment2_0 ++ segment2_1 ++ segment2_2 ++ segment2_3 ++ segment2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked2 : ∀ a, EntriesSat a boundary2 → False :=
  checkLast_sound boundary2 10 segment2 (by decide +kernel)
theorem unsat : ¬ FormulaSat F := fun ⟨a,ha⟩ => checked2 a (checked1 a (checked0 a ha))
end PEqualNP.Outside.L_meta_137527.Certificate

namespace PEqualNP.Outside.L_meta_137527.Graph
open PEqualNP.AndCount PEqualNP.Outside.L_meta_137527.Certificate

def row (j : Fin 5) : Finset V :=
  Finset.univ.filter (fun v : V => ((#[13,25,49,70,137] : Array Nat).getD j.val 0).testBit v.val)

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
    (((reach C U 2) == true) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact5 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 2 false) == false) || (((selected C U 2 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact6 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((tap C 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == true) || false)))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact7 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((tap C 1) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact8 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 false) && (wire C 2 1 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact9 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || ((((selected C U 2 true) && (wire C 2 1 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact10 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == false) || (((selected C U 1 false) == true) || (((selected C U 1 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact11 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact12 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 1) == true) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact13 (C : AndCountCircuit 8) (U : Finset V) :
    (((selected C U 1 false) == false) || (((selected C U 1 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact14 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((tap C 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == true) || false)))))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact15 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((tap C 0) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact16 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 false) && (wire C 1 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact17 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 1 true) && (wire C 1 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact18 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 false) && (wire C 2 0 false)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact19 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || ((((selected C U 2 true) && (wire C 2 0 true)) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact20 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == false) || (((selected C U 0 false) == true) || (((selected C U 0 true) == true) || false))) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact21 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 false) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
theorem fact22 (C : AndCountCircuit 8) (U : Finset V) :
    (((reach C U 0) == true) || (((selected C U 0 true) == false) || false)) = true := by
  cases h2 : pick C U 2 <;> cases h1 : pick C U 1 <;> cases h0 : pick C U 0 <;>
    simp [selected,reach,reach0,reach1,reach2,h2,h1,h0,Bool.or_eq_true,Bool.and_eq_true] <;> simp only [Bool.eq_false_iff,Bool.or_eq_true,Bool.and_eq_true] at * <;> tauto

set_option maxHeartbeats 3000000 in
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
  (if n < 84 then (if n < 78 then (if n < 75 then (if n < 73 then (selected C (row 0) 0 true) else (if n < 74 then ((selected C (row 0) 2 false) && (bare C 2 false 1)) else ((selected C (row 0) 2 true) && (bare C 2 true 1)))) else (if n < 76 then ((selected C (row 0) 1 false) && (bare C 1 false 1)) else (if n < 77 then ((selected C (row 0) 1 true) && (bare C 1 true 1)) else ((selected C (row 0) 0 false) && (bare C 0 false 1))))) else (if n < 81 then (if n < 79 then ((selected C (row 0) 0 true) && (bare C 0 true 1)) else (if n < 80 then ((selected C (row 0) 2 false) && (bare C 2 false 4)) else ((selected C (row 0) 2 true) && (bare C 2 true 4)))) else (if n < 82 then ((selected C (row 0) 1 false) && (bare C 1 false 4)) else (if n < 83 then ((selected C (row 0) 1 true) && (bare C 1 true 4)) else ((selected C (row 0) 0 false) && (bare C 0 false 4)))))) else (if n < 90 then (if n < 87 then (if n < 85 then ((selected C (row 0) 0 true) && (bare C 0 true 4)) else (if n < 86 then ((selected C (row 0) 2 false) && (bare C 2 false 5)) else ((selected C (row 0) 2 true) && (bare C 2 true 5)))) else (if n < 88 then ((selected C (row 0) 1 false) && (bare C 1 false 5)) else (if n < 89 then ((selected C (row 0) 1 true) && (bare C 1 true 5)) else ((selected C (row 0) 0 false) && (bare C 0 false 5))))) else (if n < 93 then (if n < 91 then ((selected C (row 0) 0 true) && (bare C 0 true 5)) else (if n < 92 then ((selected C (row 0) 2 false) && (bare C 2 false 6)) else ((selected C (row 0) 2 true) && (bare C 2 true 6)))) else (if n < 94 then ((selected C (row 0) 1 false) && (bare C 1 false 6)) else (if n < 95 then ((selected C (row 0) 1 true) && (bare C 1 true 6)) else ((selected C (row 0) 0 false) && (bare C 0 false 6)))))))
def part4 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 108 then (if n < 102 then (if n < 99 then (if n < 97 then ((selected C (row 0) 0 true) && (bare C 0 true 6)) else (if n < 98 then ((selected C (row 0) 2 false) && (bare C 2 false 7)) else ((selected C (row 0) 2 true) && (bare C 2 true 7)))) else (if n < 100 then ((selected C (row 0) 1 false) && (bare C 1 false 7)) else (if n < 101 then ((selected C (row 0) 1 true) && (bare C 1 true 7)) else ((selected C (row 0) 0 false) && (bare C 0 false 7))))) else (if n < 105 then (if n < 103 then ((selected C (row 0) 0 true) && (bare C 0 true 7)) else (if n < 104 then (reach C (row 1) 2) else (selected C (row 1) 2 false))) else (if n < 106 then (selected C (row 1) 2 true) else (if n < 107 then (reach C (row 1) 1) else ((selected C (row 1) 2 false) && (wire C 2 1 false)))))) else (if n < 114 then (if n < 111 then (if n < 109 then ((selected C (row 1) 2 true) && (wire C 2 1 true)) else (if n < 110 then (selected C (row 1) 1 false) else (selected C (row 1) 1 true))) else (if n < 112 then (reach C (row 1) 0) else (if n < 113 then ((selected C (row 1) 1 false) && (wire C 1 0 false)) else ((selected C (row 1) 1 true) && (wire C 1 0 true))))) else (if n < 117 then (if n < 115 then ((selected C (row 1) 2 false) && (wire C 2 0 false)) else (if n < 116 then ((selected C (row 1) 2 true) && (wire C 2 0 true)) else (selected C (row 1) 0 false))) else (if n < 118 then (selected C (row 1) 0 true) else (if n < 119 then ((selected C (row 1) 2 false) && (bare C 2 false 1)) else ((selected C (row 1) 2 true) && (bare C 2 true 1)))))))
def part5 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 132 then (if n < 126 then (if n < 123 then (if n < 121 then ((selected C (row 1) 1 false) && (bare C 1 false 1)) else (if n < 122 then ((selected C (row 1) 1 true) && (bare C 1 true 1)) else ((selected C (row 1) 0 false) && (bare C 0 false 1)))) else (if n < 124 then ((selected C (row 1) 0 true) && (bare C 0 true 1)) else (if n < 125 then ((selected C (row 1) 2 false) && (bare C 2 false 2)) else ((selected C (row 1) 2 true) && (bare C 2 true 2))))) else (if n < 129 then (if n < 127 then ((selected C (row 1) 1 false) && (bare C 1 false 2)) else (if n < 128 then ((selected C (row 1) 1 true) && (bare C 1 true 2)) else ((selected C (row 1) 0 false) && (bare C 0 false 2)))) else (if n < 130 then ((selected C (row 1) 0 true) && (bare C 0 true 2)) else (if n < 131 then ((selected C (row 1) 2 false) && (bare C 2 false 5)) else ((selected C (row 1) 2 true) && (bare C 2 true 5)))))) else (if n < 138 then (if n < 135 then (if n < 133 then ((selected C (row 1) 1 false) && (bare C 1 false 5)) else (if n < 134 then ((selected C (row 1) 1 true) && (bare C 1 true 5)) else ((selected C (row 1) 0 false) && (bare C 0 false 5)))) else (if n < 136 then ((selected C (row 1) 0 true) && (bare C 0 true 5)) else (if n < 137 then ((selected C (row 1) 2 false) && (bare C 2 false 6)) else ((selected C (row 1) 2 true) && (bare C 2 true 6))))) else (if n < 141 then (if n < 139 then ((selected C (row 1) 1 false) && (bare C 1 false 6)) else (if n < 140 then ((selected C (row 1) 1 true) && (bare C 1 true 6)) else ((selected C (row 1) 0 false) && (bare C 0 false 6)))) else (if n < 142 then ((selected C (row 1) 0 true) && (bare C 0 true 6)) else (if n < 143 then ((selected C (row 1) 2 false) && (bare C 2 false 7)) else ((selected C (row 1) 2 true) && (bare C 2 true 7)))))))
def part6 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 156 then (if n < 150 then (if n < 147 then (if n < 145 then ((selected C (row 1) 1 false) && (bare C 1 false 7)) else (if n < 146 then ((selected C (row 1) 1 true) && (bare C 1 true 7)) else ((selected C (row 1) 0 false) && (bare C 0 false 7)))) else (if n < 148 then ((selected C (row 1) 0 true) && (bare C 0 true 7)) else (if n < 149 then (reach C (row 2) 2) else (selected C (row 2) 2 false)))) else (if n < 153 then (if n < 151 then (selected C (row 2) 2 true) else (if n < 152 then (reach C (row 2) 1) else ((selected C (row 2) 2 false) && (wire C 2 1 false)))) else (if n < 154 then ((selected C (row 2) 2 true) && (wire C 2 1 true)) else (if n < 155 then (selected C (row 2) 1 false) else (selected C (row 2) 1 true))))) else (if n < 162 then (if n < 159 then (if n < 157 then (reach C (row 2) 0) else (if n < 158 then ((selected C (row 2) 1 false) && (wire C 1 0 false)) else ((selected C (row 2) 1 true) && (wire C 1 0 true)))) else (if n < 160 then ((selected C (row 2) 2 false) && (wire C 2 0 false)) else (if n < 161 then ((selected C (row 2) 2 true) && (wire C 2 0 true)) else (selected C (row 2) 0 false)))) else (if n < 165 then (if n < 163 then (selected C (row 2) 0 true) else (if n < 164 then ((selected C (row 2) 2 false) && (bare C 2 false 1)) else ((selected C (row 2) 2 true) && (bare C 2 true 1)))) else (if n < 166 then ((selected C (row 2) 1 false) && (bare C 1 false 1)) else (if n < 167 then ((selected C (row 2) 1 true) && (bare C 1 true 1)) else ((selected C (row 2) 0 false) && (bare C 0 false 1)))))))
def part7 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 180 then (if n < 174 then (if n < 171 then (if n < 169 then ((selected C (row 2) 0 true) && (bare C 0 true 1)) else (if n < 170 then ((selected C (row 2) 2 false) && (bare C 2 false 2)) else ((selected C (row 2) 2 true) && (bare C 2 true 2)))) else (if n < 172 then ((selected C (row 2) 1 false) && (bare C 1 false 2)) else (if n < 173 then ((selected C (row 2) 1 true) && (bare C 1 true 2)) else ((selected C (row 2) 0 false) && (bare C 0 false 2))))) else (if n < 177 then (if n < 175 then ((selected C (row 2) 0 true) && (bare C 0 true 2)) else (if n < 176 then ((selected C (row 2) 2 false) && (bare C 2 false 3)) else ((selected C (row 2) 2 true) && (bare C 2 true 3)))) else (if n < 178 then ((selected C (row 2) 1 false) && (bare C 1 false 3)) else (if n < 179 then ((selected C (row 2) 1 true) && (bare C 1 true 3)) else ((selected C (row 2) 0 false) && (bare C 0 false 3)))))) else (if n < 186 then (if n < 183 then (if n < 181 then ((selected C (row 2) 0 true) && (bare C 0 true 3)) else (if n < 182 then ((selected C (row 2) 2 false) && (bare C 2 false 6)) else ((selected C (row 2) 2 true) && (bare C 2 true 6)))) else (if n < 184 then ((selected C (row 2) 1 false) && (bare C 1 false 6)) else (if n < 185 then ((selected C (row 2) 1 true) && (bare C 1 true 6)) else ((selected C (row 2) 0 false) && (bare C 0 false 6))))) else (if n < 189 then (if n < 187 then ((selected C (row 2) 0 true) && (bare C 0 true 6)) else (if n < 188 then ((selected C (row 2) 2 false) && (bare C 2 false 7)) else ((selected C (row 2) 2 true) && (bare C 2 true 7)))) else (if n < 190 then ((selected C (row 2) 1 false) && (bare C 1 false 7)) else (if n < 191 then ((selected C (row 2) 1 true) && (bare C 1 true 7)) else ((selected C (row 2) 0 false) && (bare C 0 false 7)))))))
def part8 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 204 then (if n < 198 then (if n < 195 then (if n < 193 then ((selected C (row 2) 0 true) && (bare C 0 true 7)) else (if n < 194 then (reach C (row 3) 2) else (selected C (row 3) 2 false))) else (if n < 196 then (selected C (row 3) 2 true) else (if n < 197 then (reach C (row 3) 1) else ((selected C (row 3) 2 false) && (wire C 2 1 false))))) else (if n < 201 then (if n < 199 then ((selected C (row 3) 2 true) && (wire C 2 1 true)) else (if n < 200 then (selected C (row 3) 1 false) else (selected C (row 3) 1 true))) else (if n < 202 then (reach C (row 3) 0) else (if n < 203 then ((selected C (row 3) 1 false) && (wire C 1 0 false)) else ((selected C (row 3) 1 true) && (wire C 1 0 true)))))) else (if n < 210 then (if n < 207 then (if n < 205 then ((selected C (row 3) 2 false) && (wire C 2 0 false)) else (if n < 206 then ((selected C (row 3) 2 true) && (wire C 2 0 true)) else (selected C (row 3) 0 false))) else (if n < 208 then (selected C (row 3) 0 true) else (if n < 209 then ((selected C (row 3) 2 false) && (bare C 2 false 0)) else ((selected C (row 3) 2 true) && (bare C 2 true 0))))) else (if n < 213 then (if n < 211 then ((selected C (row 3) 1 false) && (bare C 1 false 0)) else (if n < 212 then ((selected C (row 3) 1 true) && (bare C 1 true 0)) else ((selected C (row 3) 0 false) && (bare C 0 false 0)))) else (if n < 214 then ((selected C (row 3) 0 true) && (bare C 0 true 0)) else (if n < 215 then ((selected C (row 3) 2 false) && (bare C 2 false 3)) else ((selected C (row 3) 2 true) && (bare C 2 true 3)))))))
def part9 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 228 then (if n < 222 then (if n < 219 then (if n < 217 then ((selected C (row 3) 1 false) && (bare C 1 false 3)) else (if n < 218 then ((selected C (row 3) 1 true) && (bare C 1 true 3)) else ((selected C (row 3) 0 false) && (bare C 0 false 3)))) else (if n < 220 then ((selected C (row 3) 0 true) && (bare C 0 true 3)) else (if n < 221 then ((selected C (row 3) 2 false) && (bare C 2 false 4)) else ((selected C (row 3) 2 true) && (bare C 2 true 4))))) else (if n < 225 then (if n < 223 then ((selected C (row 3) 1 false) && (bare C 1 false 4)) else (if n < 224 then ((selected C (row 3) 1 true) && (bare C 1 true 4)) else ((selected C (row 3) 0 false) && (bare C 0 false 4)))) else (if n < 226 then ((selected C (row 3) 0 true) && (bare C 0 true 4)) else (if n < 227 then ((selected C (row 3) 2 false) && (bare C 2 false 5)) else ((selected C (row 3) 2 true) && (bare C 2 true 5)))))) else (if n < 234 then (if n < 231 then (if n < 229 then ((selected C (row 3) 1 false) && (bare C 1 false 5)) else (if n < 230 then ((selected C (row 3) 1 true) && (bare C 1 true 5)) else ((selected C (row 3) 0 false) && (bare C 0 false 5)))) else (if n < 232 then ((selected C (row 3) 0 true) && (bare C 0 true 5)) else (if n < 233 then ((selected C (row 3) 2 false) && (bare C 2 false 7)) else ((selected C (row 3) 2 true) && (bare C 2 true 7))))) else (if n < 237 then (if n < 235 then ((selected C (row 3) 1 false) && (bare C 1 false 7)) else (if n < 236 then ((selected C (row 3) 1 true) && (bare C 1 true 7)) else ((selected C (row 3) 0 false) && (bare C 0 false 7)))) else (if n < 238 then ((selected C (row 3) 0 true) && (bare C 0 true 7)) else (if n < 239 then (reach C (row 4) 2) else (selected C (row 4) 2 false))))))
def part10 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 252 then (if n < 246 then (if n < 243 then (if n < 241 then (selected C (row 4) 2 true) else (if n < 242 then (reach C (row 4) 1) else ((selected C (row 4) 2 false) && (wire C 2 1 false)))) else (if n < 244 then ((selected C (row 4) 2 true) && (wire C 2 1 true)) else (if n < 245 then (selected C (row 4) 1 false) else (selected C (row 4) 1 true)))) else (if n < 249 then (if n < 247 then (reach C (row 4) 0) else (if n < 248 then ((selected C (row 4) 1 false) && (wire C 1 0 false)) else ((selected C (row 4) 1 true) && (wire C 1 0 true)))) else (if n < 250 then ((selected C (row 4) 2 false) && (wire C 2 0 false)) else (if n < 251 then ((selected C (row 4) 2 true) && (wire C 2 0 true)) else (selected C (row 4) 0 false))))) else (if n < 258 then (if n < 255 then (if n < 253 then (selected C (row 4) 0 true) else (if n < 254 then ((selected C (row 4) 2 false) && (bare C 2 false 1)) else ((selected C (row 4) 2 true) && (bare C 2 true 1)))) else (if n < 256 then ((selected C (row 4) 1 false) && (bare C 1 false 1)) else (if n < 257 then ((selected C (row 4) 1 true) && (bare C 1 true 1)) else ((selected C (row 4) 0 false) && (bare C 0 false 1))))) else (if n < 261 then (if n < 259 then ((selected C (row 4) 0 true) && (bare C 0 true 1)) else (if n < 260 then ((selected C (row 4) 2 false) && (bare C 2 false 2)) else ((selected C (row 4) 2 true) && (bare C 2 true 2)))) else (if n < 262 then ((selected C (row 4) 1 false) && (bare C 1 false 2)) else (if n < 263 then ((selected C (row 4) 1 true) && (bare C 1 true 2)) else ((selected C (row 4) 0 false) && (bare C 0 false 2)))))))
def part11 (C : AndCountCircuit 8) (n : Nat) : Bool :=
  (if n < 273 then (if n < 268 then (if n < 266 then (if n < 265 then ((selected C (row 4) 0 true) && (bare C 0 true 2)) else ((selected C (row 4) 2 false) && (bare C 2 false 4))) else (if n < 267 then ((selected C (row 4) 2 true) && (bare C 2 true 4)) else ((selected C (row 4) 1 false) && (bare C 1 false 4)))) else (if n < 270 then (if n < 269 then ((selected C (row 4) 1 true) && (bare C 1 true 4)) else ((selected C (row 4) 0 false) && (bare C 0 false 4))) else (if n < 271 then ((selected C (row 4) 0 true) && (bare C 0 true 4)) else (if n < 272 then ((selected C (row 4) 2 false) && (bare C 2 false 5)) else ((selected C (row 4) 2 true) && (bare C 2 true 5)))))) else (if n < 278 then (if n < 275 then (if n < 274 then ((selected C (row 4) 1 false) && (bare C 1 false 5)) else ((selected C (row 4) 1 true) && (bare C 1 true 5))) else (if n < 276 then ((selected C (row 4) 0 false) && (bare C 0 false 5)) else (if n < 277 then ((selected C (row 4) 0 true) && (bare C 0 true 5)) else ((selected C (row 4) 2 false) && (bare C 2 false 6))))) else (if n < 280 then (if n < 279 then ((selected C (row 4) 2 true) && (bare C 2 true 6)) else ((selected C (row 4) 1 false) && (bare C 1 false 6))) else (if n < 281 then ((selected C (row 4) 1 true) && (bare C 1 true 6)) else (if n < 282 then ((selected C (row 4) 0 false) && (bare C 0 false 6)) else ((selected C (row 4) 0 true) && (bare C 0 true 6)))))))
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
  exact ⟨toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 1)),
    toClause (fact30 C (row 0) 1 h.1 (h.2 0).1 ((h.2 0).2 1 (by decide))),
    toClause (fact24 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 2 h.1 (h.2 0).1 (by decide))⟩
theorem satBlock4 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block4, ClauseSat (model C) c := by
  simp only [block4,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact28 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 2 h.1 (h.2 0).1 (by decide)),
    toClause (fact24 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact25 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact26 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact27 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact28 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (fact29 C (row 0) 3 h.1 (h.2 0).1 (by decide)),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 4))⟩
theorem satBlock5 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block5, ClauseSat (model C) c := by
  simp only [block5,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 0) 4 h.1 (h.2 0).1 ((h.2 0).2 4 (by decide))),
    toClause (andLeft (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 0) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 0) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 0) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 0) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 0) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 0) 0 true) (bare C 0 true 7))⟩
theorem satBlock6 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block6, ClauseSat (model C) c := by
  simp only [block6,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 0) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 0) 7 h.1 (h.2 0).1 ((h.2 0).2 7 (by decide))),
    toClause (fact0 C (row 1)),
    toClause (fact1 C (row 1)),
    toClause (fact2 C (row 1)),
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
    toClause (fact7 C (row 1))⟩
theorem satBlock7 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block7, ClauseSat (model C) c := by
  simp only [block7,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact8 C (row 1)),
    toClause (fact9 C (row 1)),
    toClause (fact10 C (row 1)),
    toClause (fact11 C (row 1)),
    toClause (fact12 C (row 1)),
    toClause (fact13 C (row 1)),
    toClause (andLeft (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 1) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 1) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 1) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 1) 2 true) (wire C 2 0 true))⟩
theorem satBlock8 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block8, ClauseSat (model C) c := by
  simp only [block8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 1) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 1)),
    toClause (fact15 C (row 1)),
    toClause (fact16 C (row 1)),
    toClause (fact17 C (row 1)),
    toClause (fact18 C (row 1)),
    toClause (fact19 C (row 1)),
    toClause (fact20 C (row 1)),
    toClause (fact21 C (row 1)),
    toClause (fact22 C (row 1)),
    toClause (fact24 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 0 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 0 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock9 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block9, ClauseSat (model C) c := by
  simp only [block9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 1)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 1)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 1)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 1)),
    toClause (fact30 C (row 1) 1 h.1 (h.2 1).1 ((h.2 1).2 1 (by decide))),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 2)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 2))⟩
theorem satBlock10 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block10, ClauseSat (model C) c := by
  simp only [block10,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andIntro (selected C (row 1) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 2)),
    toClause (fact30 C (row 1) 2 h.1 (h.2 1).1 ((h.2 1).2 2 (by decide))),
    toClause (fact24 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact25 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 3 h.1 (h.2 1).1 (by decide)),
    toClause (fact24 C (row 1) 4 h.1 (h.2 1).1 (by decide))⟩
theorem satBlock11 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block11, ClauseSat (model C) c := by
  simp only [block11,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact25 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact26 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact27 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact28 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (fact29 C (row 1) 4 h.1 (h.2 1).1 (by decide)),
    toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 5)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 5)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 5)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 5)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 5)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 5)),
    toClause (fact30 C (row 1) 5 h.1 (h.2 1).1 ((h.2 1).2 5 (by decide)))⟩
theorem satBlock12 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block12, ClauseSat (model C) c := by
  simp only [block12,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andRight (selected C (row 1) 2 false) (bare C 2 false 7)),
    toClause (andLeft (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andRight (selected C (row 1) 2 true) (bare C 2 true 7)),
    toClause (andLeft (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andRight (selected C (row 1) 1 false) (bare C 1 false 7)),
    toClause (andLeft (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andRight (selected C (row 1) 1 true) (bare C 1 true 7)),
    toClause (andLeft (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andRight (selected C (row 1) 0 false) (bare C 0 false 7)),
    toClause (andLeft (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (andRight (selected C (row 1) 0 true) (bare C 0 true 7)),
    toClause (fact30 C (row 1) 7 h.1 (h.2 1).1 ((h.2 1).2 7 (by decide))),
    toClause (fact0 C (row 2)),
    toClause (fact1 C (row 2)),
    toClause (fact2 C (row 2))⟩
theorem satBlock13 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block13, ClauseSat (model C) c := by
  simp only [block13,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact3 C (row 2)),
    toClause (fact4 C (row 2)),
    toClause (andLeft (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andIntro (selected C (row 2) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 2) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 2)),
    toClause (fact7 C (row 2)),
    toClause (fact8 C (row 2)),
    toClause (fact10 C (row 2)),
    toClause (fact11 C (row 2)),
    toClause (fact12 C (row 2)),
    toClause (andLeft (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 2) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 2) 1 false) (wire C 1 0 false))⟩
theorem satBlock14 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block14, ClauseSat (model C) c := by
  simp only [block14,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 1 true) (wire C 1 0 true)),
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
    toClause (fact17 C (row 2)),
    toClause (fact18 C (row 2)),
    toClause (fact19 C (row 2)),
    toClause (fact20 C (row 2))⟩
theorem satBlock15 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block15, ClauseSat (model C) c := by
  simp only [block15,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact21 C (row 2)),
    toClause (fact22 C (row 2)),
    toClause (fact24 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 0 h.1 (h.2 2).1 (by decide)),
    toClause (andLeft (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andRight (selected C (row 2) 2 false) (bare C 2 false 3)),
    toClause (andLeft (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andRight (selected C (row 2) 2 true) (bare C 2 true 3)),
    toClause (andLeft (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andRight (selected C (row 2) 1 false) (bare C 1 false 3)),
    toClause (andLeft (selected C (row 2) 1 true) (bare C 1 true 3)),
    toClause (andRight (selected C (row 2) 1 true) (bare C 1 true 3))⟩
theorem satBlock16 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block16, ClauseSat (model C) c := by
  simp only [block16,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andRight (selected C (row 2) 0 false) (bare C 0 false 3)),
    toClause (andLeft (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (andRight (selected C (row 2) 0 true) (bare C 0 true 3)),
    toClause (fact30 C (row 2) 3 h.1 (h.2 2).1 ((h.2 2).2 3 (by decide))),
    toClause (fact24 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact25 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact26 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 4 h.1 (h.2 2).1 (by decide)),
    toClause (fact24 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact27 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact28 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact29 C (row 2) 5 h.1 (h.2 2).1 (by decide)),
    toClause (fact0 C (row 3))⟩
theorem satBlock17 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block17, ClauseSat (model C) c := by
  simp only [block17,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact1 C (row 3)),
    toClause (fact2 C (row 3)),
    toClause (fact3 C (row 3)),
    toClause (fact4 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 3)),
    toClause (fact7 C (row 3)),
    toClause (fact10 C (row 3)),
    toClause (fact11 C (row 3)),
    toClause (fact12 C (row 3)),
    toClause (andLeft (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 3) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 3) 1 false) (wire C 1 0 false))⟩
theorem satBlock18 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block18, ClauseSat (model C) c := by
  simp only [block18,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 3) 1 true) (wire C 1 0 true)),
    toClause (andRight (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 3) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 3) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 3)),
    toClause (fact15 C (row 3)),
    toClause (fact16 C (row 3)),
    toClause (fact17 C (row 3)),
    toClause (fact18 C (row 3)),
    toClause (fact20 C (row 3)),
    toClause (fact21 C (row 3)),
    toClause (fact22 C (row 3)),
    toClause (andLeft (selected C (row 3) 2 false) (bare C 2 false 0)),
    toClause (andRight (selected C (row 3) 2 false) (bare C 2 false 0))⟩
theorem satBlock19 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block19, ClauseSat (model C) c := by
  simp only [block19,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andRight (selected C (row 3) 2 true) (bare C 2 true 0)),
    toClause (andLeft (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andRight (selected C (row 3) 1 false) (bare C 1 false 0)),
    toClause (andLeft (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andRight (selected C (row 3) 1 true) (bare C 1 true 0)),
    toClause (andLeft (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andRight (selected C (row 3) 0 false) (bare C 0 false 0)),
    toClause (andLeft (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (andRight (selected C (row 3) 0 true) (bare C 0 true 0)),
    toClause (fact30 C (row 3) 0 h.1 (h.2 3).1 ((h.2 3).2 0 (by decide))),
    toClause (fact24 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 1 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 1 h.1 (h.2 3).1 (by decide))⟩
theorem satBlock20 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block20, ClauseSat (model C) c := by
  simp only [block20,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact24 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact26 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact29 C (row 3) 2 h.1 (h.2 3).1 (by decide)),
    toClause (fact24 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact25 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact27 C (row 3) 6 h.1 (h.2 3).1 (by decide)),
    toClause (fact0 C (row 4)),
    toClause (fact1 C (row 4)),
    toClause (fact2 C (row 4)),
    toClause (fact3 C (row 4)),
    toClause (fact4 C (row 4)),
    toClause (fact5 C (row 4)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 1 false))⟩
theorem satBlock21 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block21, ClauseSat (model C) c := by
  simp only [block21,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andIntro (selected C (row 4) 2 false) (wire C 2 1 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 1 true)),
    toClause (fact6 C (row 4)),
    toClause (fact7 C (row 4)),
    toClause (fact8 C (row 4)),
    toClause (fact9 C (row 4)),
    toClause (fact10 C (row 4)),
    toClause (fact11 C (row 4)),
    toClause (fact12 C (row 4)),
    toClause (fact13 C (row 4)),
    toClause (andLeft (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andRight (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andIntro (selected C (row 4) 1 false) (wire C 1 0 false)),
    toClause (andLeft (selected C (row 4) 1 true) (wire C 1 0 true))⟩
theorem satBlock22 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block22, ClauseSat (model C) c := by
  simp only [block22,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andIntro (selected C (row 4) 1 true) (wire C 1 0 true)),
    toClause (andLeft (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andRight (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andIntro (selected C (row 4) 2 false) (wire C 2 0 false)),
    toClause (andLeft (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andRight (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (andIntro (selected C (row 4) 2 true) (wire C 2 0 true)),
    toClause (fact14 C (row 4)),
    toClause (fact15 C (row 4)),
    toClause (fact16 C (row 4)),
    toClause (fact17 C (row 4)),
    toClause (fact18 C (row 4)),
    toClause (fact19 C (row 4)),
    toClause (fact20 C (row 4)),
    toClause (fact21 C (row 4))⟩
theorem satBlock23 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block23, ClauseSat (model C) c := by
  simp only [block23,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact22 C (row 4)),
    toClause (fact24 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (fact29 C (row 4) 0 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 1)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 1)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 1)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 1)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 1)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 1)),
    toClause (fact30 C (row 4) 1 h.1 (h.2 4).1 ((h.2 4).2 1 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 2)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 2))⟩
theorem satBlock24 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block24, ClauseSat (model C) c := by
  simp only [block24,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 2)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 2)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 2)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 2)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 2)),
    toClause (fact30 C (row 4) 2 h.1 (h.2 4).1 ((h.2 4).2 2 (by decide))),
    toClause (fact24 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact25 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact26 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact27 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (fact28 C (row 4) 3 h.1 (h.2 4).1 (by decide))⟩
theorem satBlock25 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block25, ClauseSat (model C) c := by
  simp only [block25,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (fact29 C (row 4) 3 h.1 (h.2 4).1 (by decide)),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 4)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andIntro (selected C (row 4) 2 true) (bare C 2 true 4)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andRight (selected C (row 4) 1 false) (bare C 1 false 4)),
    toClause (andLeft (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 4)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andRight (selected C (row 4) 0 false) (bare C 0 false 4)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (andRight (selected C (row 4) 0 true) (bare C 0 true 4)),
    toClause (fact30 C (row 4) 4 h.1 (h.2 4).1 ((h.2 4).2 4 (by decide))),
    toClause (andLeft (selected C (row 4) 2 false) (bare C 2 false 6))⟩
theorem satBlock26 (C : AndCountCircuit 8) (h : Feasible C) :
    ∀ c ∈ block26, ClauseSat (model C) c := by
  simp only [block26,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨toClause (andRight (selected C (row 4) 2 false) (bare C 2 false 6)),
    toClause (andLeft (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andRight (selected C (row 4) 2 true) (bare C 2 true 6)),
    toClause (andLeft (selected C (row 4) 1 false) (bare C 1 false 6)),
    toClause (andRight (selected C (row 4) 1 true) (bare C 1 true 6)),
    toClause (andLeft (selected C (row 4) 0 false) (bare C 0 false 6)),
    toClause (andLeft (selected C (row 4) 0 true) (bare C 0 true 6)),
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
  exact ⟨satBlock0 C h, satBlock1 C h, satBlock2 C h, satBlock3 C h, satBlock4 C h, satBlock5 C h, satBlock6 C h, satBlock7 C h, satBlock8 C h, satBlock9 C h, satBlock10 C h, satBlock11 C h, satBlock12 C h, satBlock13 C h, satBlock14 C h, satBlock15 C h, satBlock16 C h, satBlock17 C h, satBlock18 C h, satBlock19 C h, satBlock20 C h, satBlock21 C h, satBlock22 C h, satBlock23 C h, satBlock24 C h, satBlock25 C h, satBlock26 C h⟩
end PEqualNP.Outside.L_meta_137527.Graph

namespace PEqualNP.Outside.L_meta_137527.Graph
open PEqualNP.AndCount
def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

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
end PEqualNP.Outside.L_meta_137527.Graph

theorem PEqualNP.Outside.L_meta_137527 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137527.Graph.ruleOut C small sep
