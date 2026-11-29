import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_79510.Helpers
-- Pasted from PEqualNP.MetaComplexity.Helpers.Shannon (comments removed; the local tactic wdt written out).

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.Outside.L_meta_79510.Helpers

namespace PEqualNP.Outside.L_meta_79510.LRAT
-- Pasted from PEqualNP.Library.LRAT.Checker (comments removed; the local tactic wdt written out).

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

end PEqualNP.Outside.L_meta_79510.LRAT

namespace PEqualNP.Outside.L_meta_79510.LRAT.LinkN
-- Pasted from PEqualNP.Library.LRAT.LinkN (comments removed; the local tactic wdt written out).

open PEqualNP.Outside.L_meta_79510.LRAT

structure Model where
  op : ℕ → ℕ
  s1 : ℕ → ℕ
  s2 : ℕ → ℕ
  so : ℕ
  w : ℕ → ℕ → Bool

def Model.sv (n : ℕ) (M : Model) (j k r : ℕ) : Bool :=
  if k < n then r.testBit k else if k < n + j then M.w (k - n) r else false

def gfun (t : ℕ) (a b : Bool) : Bool :=
  if t = 0 then a && b else if t = 1 then a || b else if t = 3 then !a else true

structure Valid (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (M : Model) : Prop where
  op_lt : ∀ j < s, M.op j < 4
  not_eq : ∀ j < s, M.op j = 3 → M.s1 j = M.s2 j
  s1_le : ∀ j < s, M.s1 j ≤ n + j
  s2_le : ∀ j < s, M.s2 j ≤ n + j
  so_le : M.so ≤ n + s
  w_eq : ∀ j < s, ∀ r, R r →
    M.w j r = gfun (M.op j) (M.sv n j (M.s1 j) r) (M.sv n j (M.s2 j) r)
  out_eq : ∀ r, R r → M.sv n s M.so r = g r

def Model.pad (n : ℕ) (M : Model) (j : ℕ) : Prop :=
  M.op j = 2 ∧ M.s1 j = n + j ∧ M.s2 j = n + j

instance (n : ℕ) (M : Model) (j : ℕ) : Decidable (M.pad n j) := by
  unfold Model.pad; infer_instance

structure NF (n s : ℕ) (M : Model) : Prop where
  pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j
  padOp : ∀ j < s, M.op j = 2 → M.pad n j
  noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j
  noPadRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i
  ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j)
  notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i
  used : ∀ j, j + 1 < s → ¬ M.pad n j → ∃ i, j < i ∧ i < s ∧ (M.s1 i = n + j ∨ M.s2 i = n + j)
  out : 0 < s → M.so = n + s - 1 ∨ M.pad n (s - 1)

section formula
variable (n s : ℕ)

def wd : ℕ := 2 ^ n + n + s + 2

def ix (kd j a : ℕ) : ℕ := (kd * (s + 1) + j) * wd n s + a

def P (v : ℕ) : ℕ := 2 * v + 2

def Q (v : ℕ) : ℕ := 2 * v + 3

def L (v : ℕ) (b : Bool) : ℕ := if b then P v else Q v

def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun b => (List.range b).map fun a => (a, b)

def fOp : List (List ℕ) :=
  (List.range s).map fun j => [P (ix n s 0 j 0), P (ix n s 0 j 1), P (ix n s 0 j 2),
    P (ix n s 0 j 3)]

def fSrcAlo : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).map fun j =>
    (List.range (n + j + 1)).map fun k => P (ix n s e j k)

def srcEq (e j k r : ℕ) : List (List ℕ) :=
  if k < n then [[Q (ix n s e j k), L (ix n s (e + 3) j r) (r.testBit k)]]
  else if k < n + j then
    [[Q (ix n s e j k), Q (ix n s (e + 3) j r), P (ix n s 3 (k - n) r)],
     [Q (ix n s e j k), P (ix n s (e + 3) j r), Q (ix n s 3 (k - n) r)]]
  else [[Q (ix n s e j k), Q (ix n s (e + 3) j r)]]

def fSrcEq (rows : List ℕ) : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).flatMap fun j => rows.flatMap fun r =>
    (List.range (n + j + 1)).flatMap fun k => srcEq n s e j k r

def gateCl (j r : ℕ) : List (List ℕ) :=
  [[Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 0), P (ix n s 3 j r), Q (ix n s 4 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 4 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), Q (ix n s 3 j r), P (ix n s 4 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 2), P (ix n s 3 j r)],
   [Q (ix n s 0 j 3), P (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 3), Q (ix n s 3 j r), Q (ix n s 4 j r)]]

def fGate (rows : List ℕ) : List (List ℕ) :=
  (List.range s).flatMap fun j => rows.flatMap fun r => gateCl n s j r

def fOutAlo : List (List ℕ) := [(List.range (n + s + 1)).map fun k => P (ix n s 6 0 k)]

def outEq (g : ℕ → Bool) (k r : ℕ) : List (List ℕ) :=
  if k < n then (if r.testBit k = g r then [] else [[Q (ix n s 6 0 k)]])
  else if k < n + s then [[Q (ix n s 6 0 k), L (ix n s 3 (k - n) r) (g r)]]
  else if g r = true then [[Q (ix n s 6 0 k)]] else []

def fOutEq (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  rows.flatMap fun r => (List.range (n + s + 1)).flatMap fun k => outEq n s g k r

def fOut : List (List ℕ) :=
  if s = 0 then [] else [[P (ix n s 6 0 (n + s - 1)), P (ix n s 7 (s - 1) 0)]]

def fPad : List (List ℕ) :=
  (List.range s).flatMap fun j =>
    [[Q (ix n s 7 j 0), P (ix n s 0 j 2)], [Q (ix n s 7 j 0), P (ix n s 1 j (n + j))],
     [Q (ix n s 7 j 0), P (ix n s 2 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 0 j 2)],
     [P (ix n s 7 j 0), Q (ix n s 1 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 2 j (n + j))]]

def fPre : List (List ℕ) :=
  (List.range (s - 1)).map fun j => [Q (ix n s 7 (j + 1) 0), P (ix n s 7 j 0)]

def fPadRd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).flatMap fun i =>
    [[Q (ix n s 7 i 0), Q (ix n s 1 j (n + i))], [Q (ix n s 7 i 0), Q (ix n s 2 j (n + i))]]

def fNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).map fun k =>
    [Q (ix n s 0 j 3), Q (ix n s 1 j k), P (ix n s 2 j k)]

def fNotNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).map fun i =>
    [Q (ix n s 0 j 3), Q (ix n s 0 i 3), Q (ix n s 1 j (n + i))]

def fOrd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).flatMap fun k =>
    (List.range (k + 1)).map fun l =>
      [Q (ix n s 1 j k), Q (ix n s 2 j l), P (ix n s 7 j 0)] ++
        if l = k then [P (ix n s 0 j 3)] else []

def fUsed : List (List ℕ) :=
  (List.range (s - 1)).map fun j =>
    ((List.range (s - 1 - j)).map fun t => P (ix n s 1 (j + 1 + t) (n + j))) ++
    ((List.range (s - 1 - j)).map fun t => P (ix n s 2 (j + 1 + t) (n + j))) ++
      [P (ix n s 7 j 0)]

def enc (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  fOp n s ++ fSrcAlo n s ++ fSrcEq n s rows ++ fGate n s rows ++ fOutAlo n s ++
    fOutEq n s g rows ++ fOut n s ++ fPad n s ++ fPre n s ++ fPadRd n s ++ fOrd n s ++
    fUsed n s ++ fNot n s ++ fNotNot n s

end formula

def rowFun (n : ℕ) (f : (Fin n → Bool) → Bool) (r : ℕ) : Bool := f fun i => r.testBit i

def meaning (n : ℕ) (M : Model) (kd j a : ℕ) : Bool :=
  if kd = 0 then M.op j == a else if kd = 1 then M.s1 j == a else if kd = 2 then M.s2 j == a
  else if kd = 3 then M.w j a else if kd = 4 then M.sv n j (M.s1 j) a
  else if kd = 5 then M.sv n j (M.s2 j) a else if kd = 6 then M.so == a
  else if kd = 7 then decide (M.pad n j) else false

def val (n s : ℕ) (M : Model) (x : ℕ) : Bool :=
  meaning n M ((x - 1) / wd n s / (s + 1)) ((x - 1) / wd n s % (s + 1)) ((x - 1) % wd n s)

theorem val_ix (n s : ℕ) (M : Model) {kd j a : ℕ} (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s kd j a + 1) = meaning n M kd j a := by
  have hw : 0 < wd n s := Nat.succ_pos _
  unfold val ix
  rw [Nat.add_sub_cancel]
  have h1 : ((kd * (s + 1) + j) * wd n s + a) / wd n s = kd * (s + 1) + j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : ((kd * (s + 1) + j) * wd n s + a) % wd n s = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h3 : (kd * (s + 1) + j) / (s + 1) = kd := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have h4 : (kd * (s + 1) + j) % (s + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]

theorem litVal_P (a : ℕ → Bool) (v : ℕ) : litVal a (P v) = a (v + 1) := by
  unfold litVal P
  rw [show (2 * v + 2) / 2 = v + 1 by omega, show (2 * v + 2) % 2 = 0 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_Q (a : ℕ → Bool) (v : ℕ) : litVal a (Q v) = !a (v + 1) := by
  unfold litVal Q
  rw [show (2 * v + 3) / 2 = v + 1 by omega, show (2 * v + 3) % 2 = 1 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_L (a : ℕ → Bool) (v : ℕ) (b : Bool) : litVal a (L v b) = (a (v + 1) == b) := by
  cases b <;> simp [L, litVal_P, litVal_Q]

theorem cs_cons (a : ℕ → Bool) (l : ℕ) (c : List ℕ) :
    ClauseSat a (l :: c) ↔ litVal a l = true ∨ ClauseSat a c := by
  simp [ClauseSat]

theorem cs_nil (a : ℕ → Bool) : ClauseSat a [] ↔ False := by simp [ClauseSat]

theorem cs_of_mem {a : ℕ → Bool} {c : List ℕ} {l : ℕ} (h : l ∈ c) (hl : litVal a l = true) :
    ClauseSat a c := ⟨l, h, hl⟩

section vlemmas
variable {n s : ℕ} (M : Model) {j a : ℕ}

theorem wd_lt1 (h : a ≤ n + s + 2) : a < wd n s := by
  have := Nat.one_le_two_pow (n := n); unfold wd; omega
theorem wd_lt2 (h : a < 2 ^ n) : a < wd n s := by unfold wd; omega

theorem v_op (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 0 j a + 1) = (M.op j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s1 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 1 j a + 1) = (M.s1 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s2 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 2 j a + 1) = (M.s2 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_w (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 3 j a + 1) = M.w j a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u1 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 4 j a + 1) = M.sv n j (M.s1 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u2 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 5 j a + 1) = M.sv n j (M.s2 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_so (ha : a < wd n s) : val n s M (ix n s 6 0 a + 1) = (M.so == a) := by
  rw [val_ix n s M (Nat.zero_le _) ha]; simp [meaning]
theorem v_pad (hj : j ≤ s) : val n s M (ix n s 7 j 0 + 1) = decide (M.pad n j) := by
  rw [val_ix n s M hj (wd_lt1 (by omega))]; simp [meaning]

end vlemmas

def Model.src (M : Model) (e j : ℕ) : ℕ := if e = 1 then M.s1 j else M.s2 j

theorem v_src {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s e j a + 1) = (M.src e j == a) := by
  rcases he with rfl | rfl
  · exact v_s1 M hj ha
  · exact v_s2 M hj ha

theorem v_u {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s (e + 3) j a + 1) = M.sv n j (M.src e j) a := by
  rcases he with rfl | rfl
  · exact v_u1 M hj ha
  · exact v_u2 M hj ha


section sound
variable {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
  (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
include hv

theorem src_le {e j : ℕ} (he : e = 1 ∨ e = 2) (hj : j < s) : M.src e j ≤ n + j := by
  rcases he with rfl | rfl
  · simpa [Model.src] using hv.s1_le j hj
  · simpa [Model.src] using hv.s2_le j hj

theorem s_fOp : ∀ c ∈ fOp n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOp, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  have := hv.op_lt j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_op, beq_iff_eq, or_false]
  omega

theorem s_fSrcAlo : ∀ c ∈ fSrcAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcAlo, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨e, he, j, hj, rfl⟩ := hc
  have hle := src_le hv he hj
  apply cs_of_mem (List.mem_map.2 ⟨M.src e j, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_src M he (by omega) (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fSrcEq : ∀ c ∈ fSrcEq n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcEq, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨e, he, j, hj, r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  unfold srcEq at hc
  split_ifs at hc with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_src M he, v_u M he,
      or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1]
    · left; simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
    · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_src M he, v_u M he, v_w,
        or_false]
      by_cases hs : M.src e j = k
      · rw [hs]
        have : M.sv n j k r = M.w (k - n) r := by simp [Model.sv, h1, h2]
        rw [this]
        cases M.w (k - n) r <;> simp
      · simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_src M he, v_u M he, or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1, h2]
    · left; simp [hs]

omit hv in
theorem gate_fact (t : ℕ) (ht : t < 4) (x a b : Bool) (hw : x = gfun t a b) :
    ((!(t == 0) || !x || a) = true) ∧ ((!(t == 0) || !x || b) = true) ∧
    ((!(t == 0) || x || !a || !b) = true) ∧ ((!(t == 1) || x || !a) = true) ∧
    ((!(t == 1) || x || !b) = true) ∧ ((!(t == 1) || !x || a || b) = true) ∧
    ((!(t == 2) || x) = true) ∧ ((!(t == 3) || x || a) = true) ∧
    ((!(t == 3) || !x || !a) = true) := by
  interval_cases t <;> cases x <;> cases a <;> cases b <;> simp_all [gfun]

include hrows in
theorem s_fGate : ∀ c ∈ fGate n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fGate, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨j, hj, r, hr, hc⟩ := hc
  have hr' := hrows r hr
  have G := gate_fact _ (hv.op_lt j hj) _ _ _ (hv.w_eq j hj r hr)
  simp only [gateCl, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9⟩ := G
  simp only [Bool.or_eq_true, or_assoc] at G1 G2 G3 G4 G5 G6 G7 G8 G9
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_w, v_u1, v_u2,
      or_false, or_assoc] <;> assumption

theorem s_fOutAlo : ∀ c ∈ fOutAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutAlo, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  have := hv.so_le
  apply cs_of_mem (List.mem_map.2 ⟨M.so, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_so M (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fOutEq : ∀ c ∈ fOutEq n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutEq, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  have ho := hv.out_eq r hr
  unfold outEq at hc
  by_cases h1 : k < n
  · rw [if_pos h1] at hc
    by_cases h2 : r.testBit k = g r
    · rw [if_pos h2] at hc; simp at hc
    · rw [if_neg h2] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_pos h1] at ho
        exact absurd ho h2
      · simp [e]
  · rw [if_neg h1] at hc
    by_cases h3 : k < n + s
    · rw [if_pos h3] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_so, v_w, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_neg h1, if_pos h3] at ho
        right; rw [ho]; simp
      · simp [e]
    · rw [if_neg h3] at hc
      by_cases h4 : g r = true
      · rw [if_pos h4] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
        by_cases e : M.so = k
        · rw [e] at ho
          simp only [Model.sv, if_neg h1, if_neg h3] at ho
          rw [h4] at ho
          exact absurd ho Bool.false_ne_true
        · simp [e]
      · rw [if_neg h4] at hc; simp at hc

include hn

theorem s_fOut : ∀ c ∈ fOut n s, ClauseSat (val n s M) c := by
  intro c hc
  unfold fOut at hc
  split_ifs at hc with hs
  · simp at hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_so, v_pad, or_false, beq_iff_eq,
      decide_eq_true_eq]
    exact hn.out (by omega)

theorem s_fPad : ∀ c ∈ fPad n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPad, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, hc⟩ := hc
  have h1 := hn.padOp j hj
  have h2 := hn.noF j hj
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, v_pad,
      or_false, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    unfold Model.pad at *
    tauto

theorem s_fPre : ∀ c ∈ fPre n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPre, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_pad, or_false,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h : M.pad n (j + 1)
  · exact Or.inr (hn.pre j (by omega) h)
  · exact Or.inl h

theorem s_fPadRd : ∀ c ∈ fPadRd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPadRd, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, i, hi, hc⟩ := hc
  have h1 := hn.noPadRd j hj i hi
  rcases hc with rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_s1, v_s2, v_pad, or_false,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
    tauto

theorem s_fOrd : ∀ c ∈ fOrd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOrd, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, l, hl, rfl⟩ := hc
  by_cases hlk : l = k
  · rw [if_pos hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.cons_append, List.nil_append, cs_cons, cs_nil, litVal_Q,
      litVal_P, v_s1, v_s2, v_op, v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      decide_eq_true_eq, beq_iff_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr (Or.inl hp))
    · have := hn.ord j hj hp
      omega
  · rw [if_neg hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.append_nil, cs_cons, cs_nil, litVal_Q, litVal_P, v_s1, v_s2,
      v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr hp)
    · have := hn.ord j hj hp
      omega

theorem s_fNot : ∀ c ∈ fNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, rfl⟩ := hc
  have := hv.not_eq j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq]
  omega

theorem s_fNotNot : ∀ c ∈ fNotNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNotNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, i, hi, rfl⟩ := hc
  have := hn.notNot j hj i hi
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_op, v_s1, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  tauto

theorem s_fUsed : ∀ c ∈ fUsed n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fUsed, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  by_cases hp : M.pad n j
  · apply cs_of_mem (l := P (ix n s 7 j 0)) (by simp)
    rw [litVal_P, v_pad M (by omega)]
    simpa using hp
  · obtain ⟨i, hji, hi, h | h⟩ := hn.used j (by omega) hp
    · apply cs_of_mem (l := P (ix n s 1 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h
    · apply cs_of_mem (l := P (ix n s 2 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h

include hrows in

theorem enc_sat : ∀ c ∈ enc n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [enc, List.append_assoc, List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact s_fOp hv c h
  · exact s_fSrcAlo hv c h
  · exact s_fSrcEq hrows hv c h
  · exact s_fGate hrows hv c h
  · exact s_fOutAlo hv c h
  · exact s_fOutEq hrows hv c h
  · exact s_fOut hv hn c h
  · exact s_fPad hv hn c h
  · exact s_fPre hv hn c h
  · exact s_fPadRd hv hn c h
  · exact s_fOrd hv hn c h
  · exact s_fUsed hv hn c h
  · exact s_fNot hv hn c h
  · exact s_fNotNot hv hn c h

end sound

section circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_79510.Helpers

def xr (n r : ℕ) : List Bool := List.ofFn fun i : Fin n => r.testBit i

def nm (n j a : ℕ) : ℕ := if a < n + j then a else n + j

def code (n : ℕ) (g : Gate) (j : ℕ) : ℕ × ℕ × ℕ :=
  match g.op, g.inputs with
  | .and, [] => (2, n + j, n + j)
  | .and, [a] => (0, nm n j a, nm n j a)
  | .and, a :: b :: _ => (0, nm n j a, nm n j b)
  | .or, [] => (1, n + j, n + j)
  | .or, [a] => (1, nm n j a, nm n j a)
  | .or, a :: b :: _ => (1, nm n j a, nm n j b)
  | .not, a :: _ => (3, nm n j a, nm n j a)
  | _, _ => (2, n + j, n + j)

def gateAt (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨.and, []⟩

def ofCirc (n s : ℕ) (C : Circuit) : Model where
  op j := (code n (gateAt C j) j).1
  s1 j := (code n (gateAt C j) j).2.1
  s2 j := (code n (gateAt C j) j).2.2
  so := if C.output < n + C.gates.length then C.output else n + s
  w j r := if j < C.gates.length then (C.wires (xr n r)).getD (n + j) false else true

theorem xr_length (n r : ℕ) : (xr n r).length = n := by simp [xr]

theorem xr_getD (n r a : ℕ) (ha : a < n) : (xr n r).getD a false = r.testBit a := by
  simp [xr, List.getD_eq_getElem?_getD, ha]

theorem code_le (n : ℕ) (g : Gate) (j : ℕ) :
    (code n g j).1 < 4 ∧ (code n g j).2.1 ≤ n + j ∧ (code n g j).2.2 ≤ n + j := by
  have h : ∀ a, nm n j a ≤ n + j := fun a => by unfold nm; split_ifs <;> omega
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [code, h]

theorem code_not (n : ℕ) (g : Gate) (j : ℕ) (h : (code n g j).1 = 3) :
    (code n g j).2.1 = (code n g j).2.2 := by
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all [code]

theorem code_eval (n : ℕ) (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (j : ℕ) (S : ℕ → Bool) (hS : S (n + j) = false) :
    g.op.eval (g.inputs.map fun i => S (nm n j i)) =
      gfun (code n g j).1 (S (code n g j).2.1) (S (code n g j).2.2) := by
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp_all [code, GateOp.eval, gfun]

theorem wire_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        (wiresFrom (C.gates.take j) x).getD i false) ∧
    ∀ i, (wiresFrom (C.gates.take j) x).getD i false =
      if i < x.length + j then (C.wires x).getD i false else false := by
  have hsplit : C.gates = C.gates.take j ++ (gateAt C j :: C.gates.drop (j + 1)) := by
    rw [gateAt, List.getD_eq_getElem _ _ hj, List.cons_getElem_drop_succ, List.take_append_drop]
  set V := wiresFrom (C.gates.take j) x with hV
  have hVl : V.length = x.length + j := by
    rw [hV, length_wiresFrom, List.length_take]; omega
  set e := (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => V.getD i false)
  have hw : C.wires x = wiresFrom (C.gates.drop (j + 1)) (V ++ [e]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append]; rfl
  have hpre : ∀ i < x.length + j + 1, (C.wires x).getD i false = (V ++ [e]).getD i false := by
    intro i hi
    rw [hw, getD_wiresFrom _ _ _ (by simp [hVl]; omega)]
  refine ⟨?_, ?_⟩
  · rw [hpre _ (by omega), ← hVl, getD_snoc_eq]
  · intro i
    split_ifs with hi
    · rw [hpre i (by omega), List.getD_append _ _ _ _ (by omega)]
    · exact List.getD_eq_default _ _ (by omega)
  where
    getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rw [wires_eq, length_wiresFrom]

theorem ofCirc_sv (n s : ℕ) (C : Circuit) (j r k : ℕ) (hj : k < n + C.gates.length)
    (hk : k < n + j) : (ofCirc n s C).sv n j k r = (C.wires (xr n r)).getD k false := by
  unfold Model.sv
  by_cases h6 : k < n
  · rw [if_pos h6, wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6),
      xr_getD n r k h6]
  · rw [if_neg h6, if_pos hk]
    simp only [ofCirc, show k - n < C.gates.length by omega, if_true]
    congr 1
    omega

theorem valid_ofCirc (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (C : Circuit) (hC : FanInTwo C)
    (hsz : C.gates.length ≤ s) (hev : ∀ r, R r → C.eval (xr n r) = g r) :
    Valid n s g R (ofCirc n s C) where
  op_lt j _ := (code_le n _ j).1
  not_eq j _ h := code_not n _ j h
  s1_le j _ := (code_le n _ j).2.1
  s2_le j _ := (code_le n _ j).2.2
  so_le := by simp only [ofCirc]; split_ifs <;> omega
  w_eq j hj r _ := by
    by_cases hjl : j < C.gates.length
    · have hmem : gateAt C j ∈ C.gates := by
        rw [gateAt, List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
      have hg := hC (gateAt C j) hmem
      obtain ⟨h1, h2⟩ := wire_gate C (xr n r) j hjl
      rw [xr_length] at h1 h2
      have hS : ∀ i, (wiresFrom (C.gates.take j) (xr n r)).getD i false =
          (ofCirc n s C).sv n j (nm n j i) r := by
        intro i
        rw [h2 i]
        unfold nm
        split_ifs with hi
        · rw [ofCirc_sv n s C j r i (by omega) hi]
        · simp [Model.sv]
      simp only [hS] at h1
      have hw : (ofCirc n s C).w j r = if j < C.gates.length then
          (C.wires (xr n r)).getD (n + j) false else true := rfl
      rw [hw, if_pos hjl, h1, code_eval n _ hg.1 hg.2 j (fun k => (ofCirc n s C).sv n j k r)
        (by simp [Model.sv])]
      rfl
    · have hga : gateAt C j = ⟨.and, []⟩ := by
        rw [gateAt, List.getD_eq_default _ _ (by omega)]
      simp [ofCirc, hjl, hga, code, gfun]
  out_eq r hr := by
    rw [← hev r hr, Circuit.eval]
    have hso : (ofCirc n s C).so =
        if C.output < n + C.gates.length then C.output else n + s := rfl
    rw [hso]
    split_ifs with ho
    · by_cases h6 : C.output < n
      · simp only [Model.sv, if_pos h6]
        rw [wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6), xr_getD n r _ h6]
      · rw [ofCirc_sv n s C s r _ ho (by omega)]
    · rw [List.getD_eq_default _ _ (by rw [wires_length, xr_length]; omega)]
      simp [Model.sv]

end circuit

def phi (n d k : ℕ) : ℕ := if k < n then k else if k < n + d then k + 1 else k

def rd (n d t j k : ℕ) : ℕ :=
  if k = n + d then (if t = 0 then n + j else if t = 1 then n else phi n d (t - 2)) else phi n d k

def tval (n : ℕ) (M : Model) (d t r : ℕ) : Bool :=
  if t = 0 then false else if t = 1 then true else M.sv n d (t - 2) r

def mv (n s : ℕ) (M : Model) (d t : ℕ) : Model where
  op j := if j = 0 then 2 else if j ≤ d then M.op (j - 1) else M.op j
  s1 j := if j = 0 then n else if j ≤ d then phi n d (M.s1 (j - 1)) else rd n d t j (M.s1 j)
  s2 j := if j = 0 then n else if j ≤ d then phi n d (M.s2 (j - 1)) else rd n d t j (M.s2 j)
  so := rd n d t s M.so
  w j r := if j = 0 then true else if j ≤ d then M.w (j - 1) r else M.w j r

def Model.Read (n s : ℕ) (M : Model) (d : ℕ) : Prop :=
  (∃ j, d < j ∧ j < s ∧ (M.s1 j = n + d ∨ M.s2 j = n + d)) ∨ M.so = n + d

def TgtOk (n d t : ℕ) : Prop := t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t - 2 < n + d)

section move
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}

theorem sv_shift (hd : d < s) {i k r : ℕ} (hi : i < d) (hk : k ≤ n + i) :
    (mv n s M d t).sv n (i + 1) (phi n d k) r = M.sv n i k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + (i + 1) by omega), if_pos h7, mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_neg (show ¬ k + 1 < n + (i + 1) by omega), if_neg h7]

theorem sv_later {j k r : ℕ} (hj : d < j) (hkd : k ≠ n + d) :
    (mv n s M d t).sv n j (phi n d k) r = M.sv n j k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + d
    · simp only [if_neg h6, if_pos h7, if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + j by omega), if_pos (show k < n + j by omega), mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_neg h7]
      by_cases h8 : k < n + j
      · simp only [if_pos h8, mv, if_neg (show ¬ k - n = 0 by omega),
          if_neg (show ¬ k - n ≤ d by omega)]
      · simp only [if_neg h8]

theorem sv_rd (ht : TgtOk n d t) {j k r : ℕ} (hj : d < j)
    (htr : k = n + d → M.w d r = tval n M d t r) :
    (mv n s M d t).sv n j (rd n d t j k) r = M.sv n j k r := by
  unfold rd
  by_cases hkd : k = n + d
  · rw [if_pos hkd]
    have hw := htr hkd
    have hold : M.sv n j k r = M.w d r := by
      unfold Model.sv
      simp only [if_neg (show ¬ k < n by omega), if_pos (show k < n + j by omega)]
      congr 1; omega
    rw [hold, hw]
    unfold tval
    rcases ht with rfl | rfl | ⟨h2, hc⟩
    · simp [Model.sv]
    · simp [Model.sv, mv, show 0 < j by omega]
    · simp only [if_neg (show ¬ t = 0 by omega), if_neg (show ¬ t = 1 by omega)]
      rw [sv_later hj (by omega)]
      unfold Model.sv
      by_cases h6 : t - 2 < n
      · simp [h6]
      · simp only [if_neg h6, if_pos (show t - 2 < n + j by omega), if_pos hc]
  · rw [if_neg hkd]
    exact sv_later hj hkd

theorem valid_mv (hv : Valid n s g R M) (hd : d < s) (ht : TgtOk n d t)
    (htr : M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) :
    Valid n s g R (mv n s M d t) where
  op_lt j hj := by
    simp only [mv]; split_ifs
    · omega
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hj
  not_eq j hj h3 := by
    simp only [mv] at h3 ⊢
    by_cases h0 : j = 0
    · rw [if_pos h0] at h3; omega
    · by_cases h1 : j ≤ d
      · simp only [if_neg h0, if_pos h1] at h3 ⊢
        rw [hv.not_eq (j - 1) (by omega) h3]
      · simp only [if_neg h0, if_neg h1] at h3 ⊢
        rw [hv.not_eq j hj h3]
  s1_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s1_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s1_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  s2_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s2_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s2_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  so_le := by
    have := hv.so_le
    simp only [mv]; unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  w_eq j hj r hr := by
    by_cases h0 : j = 0
    · subst h0; simp [mv, gfun]
    · by_cases h1 : j ≤ d
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have e1 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s1_le i (by omega))
        have e2 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s2_le i (by omega))
        simp only [mv, if_neg h0, if_pos h1, Nat.add_sub_cancel] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq i (by omega) r hr
      · have e1 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s1 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inl h⟩) r hr)
        have e2 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s2 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inr h⟩) r hr)
        simp only [mv, if_neg h0, if_neg h1] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq j hj r hr
  out_eq r hr := by
    have e := sv_rd (s := s) (M := M) ht (j := s) (k := M.so) (r := r) hd
      (fun h => htr (Or.inr h) r hr)
    simp only [mv] at e ⊢
    rw [e]
    exact hv.out_eq r hr

theorem pad_mv0 : (mv n s M d t).pad n 0 := by simp [Model.pad, mv]

theorem pad_mv_shift (hv : Valid n s g R M) {i : ℕ} (hi : i < d) (hd : d < s) :
    (mv n s M d t).pad n (i + 1) ↔ M.pad n i := by
  have h1 := hv.s1_le i (by omega)
  have h2 := hv.s2_le i (by omega)
  simp only [Model.pad, mv, if_neg (show ¬ i + 1 = 0 by omega), if_pos (show i + 1 ≤ d by omega),
    Nat.add_sub_cancel]
  unfold phi
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs at b c <;> omega
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs <;> omega

theorem pad_mv_later {j : ℕ} (hj : d < j) (h : M.pad n j) : (mv n s M d t).pad n j := by
  obtain ⟨a, b, c⟩ := h
  simp only [Model.pad, mv, if_neg (show ¬ j = 0 by omega), if_neg (show ¬ j ≤ d by omega)]
  refine ⟨a, ?_, ?_⟩ <;> unfold rd phi <;> split_ifs <;> omega

end move

def ind (n : ℕ) (M : Model) (j : ℕ) : ℕ := if M.pad n j then 0 else 1

def muf (s : ℕ) (a : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range s, (s - j) * a j

def ssum (s : ℕ) (M : Model) : ℕ := ∑ j ∈ Finset.range s, M.s1 j

def meas (n s : ℕ) (M : Model) : ℕ := (s * (n + s) + 1) * muf s (ind n M) + ssum s M

theorem muf_lt (s : ℕ) (a b : ℕ → ℕ) (d : ℕ) (hd : d < s) (hb0 : b 0 = 0)
    (hsh : ∀ i < d, b (i + 1) = a i) (hle : ∀ j, d < j → j < s → b j ≤ a j)
    (hpos : 0 < a d ∨ ∃ i < d, 0 < a i) : muf s b < muf s a := by
  have base : ∑ j ∈ Finset.range (d + 1), (s - j) * b j <
      ∑ j ∈ Finset.range (d + 1), (s - j) * a j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hb0, Nat.mul_zero, Nat.add_zero]
    have e1 : ∑ i ∈ Finset.range d, (s - (i + 1)) * b (i + 1) =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i :=
      Finset.sum_congr rfl fun i hi => by rw [hsh i (Finset.mem_range.1 hi)]
    have e2 : ∑ i ∈ Finset.range d, (s - i) * a i =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i + ∑ i ∈ Finset.range d, a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show s - i = (s - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [e1, e2]
    have : 0 < ∑ i ∈ Finset.range d, a i + (s - d) * a d := by
      rcases hpos with h | ⟨i, hi, h⟩
      · have : 0 < (s - d) * a d := Nat.mul_pos (by omega) h
        omega
      · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
        omega
    omega
  have step : ∀ m, d + 1 ≤ m → m ≤ s → ∑ j ∈ Finset.range m, (s - j) * b j <
      ∑ j ∈ Finset.range m, (s - j) * a j := by
    intro m hm hms
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m + 1 = d + 1
      · rw [h]; exact base
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih (by omega) (by omega)
        have : (s - m) * b m ≤ (s - m) * a m :=
          Nat.mul_le_mul_left _ (hle m (by omega) (by omega))
        omega
  exact step s (by omega) le_rfl

theorem ssum_le {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) :
    ssum s M ≤ s * (n + s) := by
  calc ssum s M ≤ ∑ j ∈ Finset.range s, (n + s) :=
        Finset.sum_le_sum fun j hj => by
          have := hv.s1_le j (Finset.mem_range.1 hj); have := Finset.mem_range.1 hj; omega
    _ = s * (n + s) := by simp

theorem meas_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas n s (mv n s M d t) < meas n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := ssum_le hv'
  unfold meas
  have : (s * (n + s) + 1) * muf s (ind n (mv n s M d t)) + (s * (n + s) + 1) ≤
      (s * (n + s) + 1) * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  omega

def sw (M : Model) (j : ℕ) : Model :=
  { M with s1 := fun i => if i = j then M.s2 j else M.s1 i,
           s2 := fun i => if i = j then M.s1 j else M.s2 i }

theorem valid_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (j : ℕ) : Valid n s g R (sw M j) where
  op_lt := hv.op_lt
  not_eq i hi h3 := by
    have := hv.not_eq i hi h3
    simp only [sw]; split_ifs with h
    · subst h; exact this.symm
    · exact this
  s1_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s2_le i hi
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s1_le i hi
    · exact hv.s2_le i hi
  so_le := hv.so_le
  w_eq i hi r hr := by
    have := hv.w_eq i hi r hr
    have hsv : ∀ k, (sw M j).sv n i k r = M.sv n i k r := fun k => rfl
    simp only [hsv]
    simp only [sw]
    split_ifs with h1
    · subst h1
      by_cases h3 : M.op i = 3
      · rw [this, hv.not_eq i hi h3]
      · rw [this]; unfold gfun
        simp only [if_neg h3]
        split_ifs <;> simp [Bool.and_comm, Bool.or_comm]
    · exact this
  out_eq r hr := hv.out_eq r hr

theorem pad_sw {n : ℕ} {M : Model} {j : ℕ} (i : ℕ) : (sw M j).pad n i ↔ M.pad n i := by
  simp only [Model.pad, sw]
  split_ifs with h
  · subst h; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, c, b⟩
  · rfl

theorem meas_sw {n s : ℕ} {M : Model} {j : ℕ} (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas n s (sw M j) < meas n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas
  rw [hind]
  have : ssum s (sw M j) < ssum s M := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [sw]; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · exact ⟨j, Finset.mem_range.2 hj, by simp [sw, hlt]⟩
  omega

section triv
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) {j : ℕ}
  (hj : j < s)
include hv hj

theorem copy_tgt {k : ℕ} (hk : k ≤ n + j) (hw : ∀ r, R r → M.w j r = M.sv n j k r) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  by_cases hk' : k < n + j
  · refine ⟨k + 2, Or.inr (Or.inr ⟨by omega, by omega⟩), fun r hr => ?_⟩
    rw [hw r hr]; simp [tval]
  · refine ⟨0, Or.inl rfl, fun r hr => ?_⟩
    rw [hw r hr]; simp [tval, Model.sv, show ¬ k < n by omega, hk']

omit hv hj in
theorem const_tgt (c : Bool) (hw : ∀ r, R r → M.w j r = c) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  cases c
  · exact ⟨0, Or.inl rfl, fun r hr => by rw [hw r hr]; simp [tval]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), fun r hr => by rw [hw r hr]; simp [tval]⟩

theorem op2_triv (h2 : M.op j = 2) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r :=
  const_tgt true fun r hr => by rw [hv.w_eq j hj r hr, h2]; simp [gfun]

theorem false_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = false) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = false)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · refine const_tgt false fun r hr => ?_
    rw [hw r hr, h0]
    rcases h with h | h <;> simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · rcases h with h | h
      · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
      · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt true fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem true_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = true) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = true)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · rcases h with h | h
    · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
    · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · refine const_tgt true fun r hr => ?_
      rw [hw r hr, h1]
      rcases h with h | h <;> simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt false fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem notnot_triv {i : ℕ} (hi : i < j) (h3 : M.op j = 3) (hi3 : M.op i = 3)
    (he : M.s1 j = n + i) : ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hle := hv.s1_le i (by omega)
  refine copy_tgt hv hj (k := if M.s1 i < n + i then M.s1 i else n + j) (by split_ifs <;> omega)
    fun r hr => ?_
  have e1 : M.sv n j (n + i) r = M.w i r := by
    unfold Model.sv
    simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
      show n + i - n = i by omega]
  rw [hv.w_eq j hj r hr, h3, he, e1, hv.w_eq i (by omega) r hr, hi3]
  simp only [gfun, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega, if_true, if_false,
    Bool.not_not]
  unfold Model.sv
  by_cases h6 : M.s1 i < n + i
  · simp only [if_pos h6]
    by_cases h7 : M.s1 i < n
    · simp [h7]
    · simp only [if_neg h7, if_pos (show M.s1 i < n + j by omega)]
  · simp only [if_neg h6, if_neg (show ¬ M.s1 i < n by omega), if_neg (show ¬ n + j < n by omega),
      if_neg (show ¬ n + j < n + j by omega)]

theorem same_src (h3 : M.op j ≠ 3) (he : M.s1 j = M.s2 j) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have := hv.op_lt j hj
  by_cases h2 : M.op j = 2
  · exact op2_triv hv hj h2
  refine copy_tgt hv hj (hv.s1_le j hj) fun r hr => ?_
  rw [hv.w_eq j hj r hr, ← he]
  unfold gfun
  simp only [if_neg h3]
  split_ifs <;> first | omega | cases M.sv n j (M.s1 j) r <;> rfl

end triv

theorem pad_w {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    {i : ℕ} (hi : i < s) (hp : M.pad n i) {r : ℕ} (hr : R r) : M.w i r = true := by
  rw [hv.w_eq i hi r hr, hp.1]
  simp [gfun]

theorem exists_nf {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas n s M' < meas n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas_sw hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine ⟨M, hv, {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }⟩
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by have := hall (s - 1 - j) (by omega); rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf⟩ := exists_nf ⟨_, hv⟩
  exact ⟨val n s M, enc_sat hrows hM hnf⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link n s f rows hrows C hC (by omega) hev)

theorem sat_of_check (a : ℕ → Bool) (F : List (List ℕ))
    (h : F.all (fun c => c.any fun l => litVal a l) = true) : FormulaSat F := by
  refine ⟨a, fun c hc => ?_⟩
  have := List.all_eq_true.1 h c hc
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.1 this
  exact ⟨l, hl, hv⟩

end PEqualNP.Outside.L_meta_79510.LRAT.LinkN

namespace PEqualNP.Outside.L_meta_79510.LRAT.LinkN
-- Pasted from PEqualNP.Library.LRAT.LinkN2 (comments removed; the local tactic wdt written out).

open PEqualNP.Outside.L_meta_79510.LRAT

def lexWord (B : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => lexWord B a m * B + a m

theorem lexWord_lt {B : ℕ} {a : ℕ → ℕ} : ∀ m, (∀ i < m, a i < B) → lexWord B a m < B ^ m
  | 0, _ => by simp [lexWord]
  | m + 1, h => by
    have ih := lexWord_lt m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    have h2 : (lexWord B a m + 1) * B ≤ B ^ m * B := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at h2
    simp only [lexWord, pow_succ]
    omega

theorem lexWord_congr {B : ℕ} {a b : ℕ → ℕ} :
    ∀ m, (∀ i < m, a i = b i) → lexWord B a m = lexWord B b m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [lexWord, lexWord_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem lexWord_lt_of {B : ℕ} {a b : ℕ → ℕ} {j : ℕ} (hab : ∀ i < j, a i = b i) (hj : b j < a j) :
    ∀ m, j < m → (∀ i < m, b i < B) → lexWord B b m < lexWord B a m
  | 0, h, _ => by omega
  | m + 1, hjm, hb => by
    by_cases h : m = j
    · subst h
      simp only [lexWord, lexWord_congr m hab]
      omega
    · have ih := lexWord_lt_of hab hj m (by omega) (fun i hi => hb i (by omega))
      have hm := hb m (by omega)
      have h2 : (lexWord B b m + 1) * B ≤ lexWord B a m * B := Nat.mul_le_mul_right _ ih
      rw [Nat.add_mul, Nat.one_mul] at h2
      simp only [lexWord]
      omega

def lexKey (n s : ℕ) (M : Model) (j : ℕ) : ℕ := M.s1 j * (4 * (n + s + 1)) + M.s2 j * 4 + M.op j

def lexB (n s : ℕ) : ℕ := 4 * (n + s + 1) * (n + s + 1)

theorem lex3 (K x1 y1 z1 x2 y2 z2 : ℕ) (hy : y1 * 4 + z1 < K) (hz : z1 < 4)
    (h : x1 < x2 ∨ (x1 = x2 ∧ (y1 < y2 ∨ (y1 = y2 ∧ z1 < z2)))) :
    x1 * K + y1 * 4 + z1 < x2 * K + y2 * 4 + z2 := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · have : (x1 + 1) * K ≤ x2 * K := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · omega

section keys
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}

theorem lexKey_lt (hv : Valid n s g R M) {j : ℕ} (hj : j < s) : lexKey n s M j < lexB n s := by
  have h1 := hv.s1_le j hj
  have h2 := hv.s2_le j hj
  have h3 := hv.op_lt j hj
  have : M.s1 j * (4 * (n + s + 1)) ≤ (n + s) * (4 * (n + s + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : (n + s) * (4 * (n + s + 1)) + 4 * (n + s + 1) = 4 * (n + s + 1) * (n + s + 1) := by
    ring
  unfold lexKey lexB
  omega

def meas2 (n s : ℕ) (M : Model) : ℕ :=
  lexB n s ^ s * muf s (ind n M) + lexWord (lexB n s) (lexKey n s M) s

theorem lexWord_lt_pow (hv : Valid n s g R M) :
    lexWord (lexB n s) (lexKey n s M) s < lexB n s ^ s :=
  lexWord_lt s fun _ hi => lexKey_lt hv hi

end keys

theorem meas2_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas2 n s (mv n s M d t) < meas2 n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := lexWord_lt_pow hv'
  have : lexB n s ^ s * muf s (ind n (mv n s M d t)) + lexB n s ^ s ≤
      lexB n s ^ s * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  unfold meas2
  omega

theorem meas2_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}
    (hv : Valid n s g R M) (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas2 n s (sw M j) < meas2 n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas2
  rw [hind]
  have hk : lexKey n s (sw M j) j < lexKey n s M j := by
    have h1 := hv.s1_le j hj
    have : (M.s2 j + 1) * (4 * (n + s + 1)) ≤ M.s1 j * (4 * (n + s + 1)) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [lexKey, sw, if_pos rfl, ↓reduceIte]
    omega
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (sw M j)) (j := j)
    (fun i hi => by simp [lexKey, sw, show i ≠ j by omega]) hk s hj
    (fun i hi => lexKey_lt (valid_sw hv j) hi)
  omega

def tsw (n j k : ℕ) : ℕ := if k = n + j then n + j + 1 else if k = n + j + 1 then n + j else k

def xsw (n : ℕ) (M : Model) (j : ℕ) : Model where
  op i := if i = j then M.op (j + 1) else if i = j + 1 then M.op j else M.op i
  s1 i := if i = j then M.s1 (j + 1) else if i = j + 1 then M.s1 j
    else if j + 1 < i then tsw n j (M.s1 i) else M.s1 i
  s2 i := if i = j then M.s2 (j + 1) else if i = j + 1 then M.s2 j
    else if j + 1 < i then tsw n j (M.s2 i) else M.s2 i
  so := tsw n j M.so
  w i r := if i = j then M.w (j + 1) r else if i = j + 1 then M.w j r else M.w i r

section xsw
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}

theorem sv_xsw_low {i i' k r : ℕ} (hk : k < n + j) (hi : j ≤ i) (hi' : j ≤ i') :
    (xsw n M j).sv n i k r = M.sv n i' k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · simp only [if_neg h6, if_pos (show k < n + i by omega), if_pos (show k < n + i' by omega),
      xsw, if_neg (show k - n ≠ j by omega), if_neg (show k - n ≠ j + 1 by omega)]

theorem sv_xsw_early {i k r : ℕ} (hi : i < j) : (xsw n M j).sv n i k r = M.sv n i k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
        if_neg (show k - n ≠ j + 1 by omega)]
    · simp only [if_neg h6, if_neg h7]

theorem sv_xsw_late {i k r : ℕ} (hi : j + 1 < i) :
    (xsw n M j).sv n i (tsw n j k) r = M.sv n i k r := by
  unfold tsw
  by_cases h1 : k = n + j
  · subst h1
    simp only [if_pos rfl, ↓reduceIte]
    unfold Model.sv
    simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
      if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
      show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega,
      if_neg (show j + 1 ≠ j by omega), if_pos rfl, ↓reduceIte]
  · by_cases h2 : k = n + j + 1
    · subst h2
      simp only [if_neg h1, if_pos rfl, ↓reduceIte]
      unfold Model.sv
      simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
        if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
        show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega, if_pos rfl, ↓reduceIte]
    · simp only [if_neg h1, if_neg h2]
      unfold Model.sv
      by_cases h6 : k < n
      · simp [h6]
      · by_cases h7 : k < n + i
        · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
            if_neg (show k - n ≠ j + 1 by omega)]
        · simp only [if_neg h6, if_neg h7]

theorem tsw_le {i k : ℕ} (hi : j + 1 ≤ i) (hk : k ≤ n + i) : tsw n j k ≤ n + i := by
  unfold tsw; split_ifs <;> omega

theorem tsw_eq_iff {i k : ℕ} (hi : j + 1 < i) : tsw n j k = n + i ↔ k = n + i := by
  unfold tsw; split_ifs <;> omega

variable (hv : Valid n s g R M) (hj : j + 1 < s) (h1 : M.s1 j < n + j) (h2 : M.s2 j < n + j)
  (h3 : M.s1 (j + 1) < n + j) (h4 : M.s2 (j + 1) < n + j)
include hv hj h1 h2 h3 h4

theorem valid_xsw : Valid n s g R (xsw n M j) where
  op_lt i hi := by
    simp only [xsw]; split_ifs
    · exact hv.op_lt _ hj
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hi
  not_eq i hi h := by
    simp only [xsw] at h ⊢
    split_ifs at h ⊢ with a b c
    · exact hv.not_eq _ hj h
    · exact hv.not_eq _ (by omega) h
    · rw [hv.not_eq i hi h]
    · exact hv.not_eq i hi h
  s1_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s1_le i hi)
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s2_le i hi)
    · exact hv.s2_le i hi
  so_le := tsw_le (by omega) hv.so_le
  w_eq i hi r hr := by
    by_cases a : i = j
    · subst a
      have e1 : (xsw n M i).s1 i = M.s1 (i + 1) := by simp [xsw]
      have e2 : (xsw n M i).s2 i = M.s2 (i + 1) := by simp [xsw]
      have e3 : (xsw n M i).op i = M.op (i + 1) := by simp [xsw]
      have e4 : (xsw n M i).w i r = M.w (i + 1) r := by simp [xsw]
      rw [e1, e2, e3, e4, sv_xsw_low h3 le_rfl (Nat.le_succ i),
        sv_xsw_low h4 le_rfl (Nat.le_succ i)]
      exact hv.w_eq (i + 1) hj r hr
    · by_cases b : i = j + 1
      · subst b
        have e1 : (xsw n M j).s1 (j + 1) = M.s1 j := by simp [xsw]
        have e2 : (xsw n M j).s2 (j + 1) = M.s2 j := by simp [xsw]
        have e3 : (xsw n M j).op (j + 1) = M.op j := by simp [xsw]
        have e4 : (xsw n M j).w (j + 1) r = M.w j r := by simp [xsw]
        rw [e1, e2, e3, e4, sv_xsw_low h1 (Nat.le_succ j) le_rfl,
          sv_xsw_low h2 (Nat.le_succ j) le_rfl]
        exact hv.w_eq j (by omega) r hr
      · by_cases c : j + 1 < i
        · have e1 : (xsw n M j).s1 i = tsw n j (M.s1 i) := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = tsw n j (M.s2 i) := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_late c, sv_xsw_late c]
          exact hv.w_eq i hi r hr
        · have e1 : (xsw n M j).s1 i = M.s1 i := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = M.s2 i := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_early (by omega), sv_xsw_early (by omega)]
          exact hv.w_eq i hi r hr
  out_eq r hr := by
    have e : (xsw n M j).so = tsw n j M.so := rfl
    rw [e, sv_xsw_late hj]
    exact hv.out_eq r hr

omit hv hj in
theorem ind_xsw : ind n (xsw n M j) = ind n M := by
  funext i
  unfold ind
  have hp : (xsw n M j).pad n i ↔ M.pad n i := by
    by_cases a : i = j
    · subst a
      simp only [Model.pad, xsw, if_pos rfl, ↓reduceIte]
      omega
    · by_cases b : i = j + 1
      · subst b
        simp only [Model.pad, xsw, if_neg a, if_pos rfl, ↓reduceIte]
        omega
      · by_cases c : j + 1 < i
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_pos c, tsw_eq_iff c]
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_neg c]
  by_cases h : M.pad n i
  · simp [h, hp.2 h]
  · have h' : ¬ (xsw n M j).pad n i := fun h' => h (hp.1 h')
    simp [h, h']

theorem meas2_xsw (hlt : lexKey n s M (j + 1) < lexKey n s M j) :
    meas2 n s (xsw n M j) < meas2 n s M := by
  unfold meas2
  rw [ind_xsw h1 h2 h3 h4]
  have hk : lexKey n s (xsw n M j) j = lexKey n s M (j + 1) := by simp [lexKey, xsw]
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (xsw n M j))
    (j := j)
    (fun i hi => by
      simp [lexKey, xsw, show i ≠ j by omega, show i ≠ j + 1 by omega,
        show ¬ j + 1 < i by omega])
    (by rw [hk]; exact hlt) s (by omega)
    (fun i hi => lexKey_lt (valid_xsw hv hj h1 h2 h3 h4) hi)
  omega

end xsw

def LexNF (n s : ℕ) (M : Model) : Prop :=
  ∀ j, j + 1 < s → ¬ M.pad n j → M.s1 (j + 1) ≠ n + j → M.s2 (j + 1) ≠ n + j →
    M.s1 j < M.s1 (j + 1) ∨ (M.s1 j = M.s1 (j + 1) ∧ (M.s2 j < M.s2 (j + 1) ∨
      (M.s2 j = M.s2 (j + 1) ∧ M.op j = 0 ∧ M.op (j + 1) = 1)))

theorem nf_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : NF n s M := by
  classical
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas2_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas2_sw hv hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by
          have := hall (s - 1 - j) (by omega)
          rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

theorem lex_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : LexNF n s M := by
  have hnf := nf_of_min2 hv hmin
  intro j hj hnp ha hb
  have hnp1 : ¬ M.pad n (j + 1) := fun h => hnp (hnf.pre j hj h)
  have f0 := hnf.noF j (by omega) hnp
  have f1 := hnf.noF (j + 1) hj hnp1
  have l1 := hv.s1_le j (by omega)
  have l2 := hv.s2_le j (by omega)
  have l3 := hv.s1_le (j + 1) hj
  have l4 := hv.s2_le (j + 1) hj
  have h1 : M.s1 j < n + j := by omega
  have h2 : M.s2 j < n + j := by omega
  have h3 : M.s1 (j + 1) < n + j := by omega
  have h4 : M.s2 (j + 1) < n + j := by omega
  have o0 := hv.op_lt j (by omega)
  have o1 := hv.op_lt (j + 1) hj
  have o0' : M.op j ≠ 2 := fun h => hnp (hnf.padOp j (by omega) h)
  have o1' : M.op (j + 1) ≠ 2 := fun h => hnp1 (hnf.padOp (j + 1) hj h)

  have hx : lexKey n s M (j + 1) < lexKey n s M j → False := fun hlt =>
    hmin _ (valid_xsw hv hj h1 h2 h3 h4) (meas2_xsw hv hj h1 h2 h3 h4 hlt)
  have hK : ∀ y z : ℕ, y < n + j → z < 4 → y * 4 + z < 4 * (n + s + 1) := by
    intro y z hy hz; omega
  by_contra hc
  rcases lt_trichotomy (M.s1 j) (M.s1 (j + 1)) with e1 | e1 | e1
  · exact hc (Or.inl e1)
  · rcases lt_trichotomy (M.s2 j) (M.s2 (j + 1)) with e2 | e2 | e2
    · exact hc (Or.inr ⟨e1, Or.inl e2⟩)
    · by_cases e3 : M.op j = M.op (j + 1)
      ·
        have hw : ∀ r, R r → M.w (j + 1) r = M.sv n (j + 1) (n + j) r := by
          intro r hr
          have hs : ∀ k, k < n + j → M.sv n (j + 1) k r = M.sv n j k r := by
            intro k hk
            unfold Model.sv
            by_cases h6 : k < n
            · simp [h6]
            · simp only [if_neg h6, if_pos hk, if_pos (show k < n + (j + 1) by omega)]
          rw [hv.w_eq (j + 1) hj r hr, hs _ h3, hs _ h4, ← e1, ← e2, ← e3,
            ← hv.w_eq j (by omega) r hr]
          unfold Model.sv
          simp only [if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + (j + 1) by omega),
            show n + j - n = j by omega]
        obtain ⟨t, ht, htw⟩ := copy_tgt hv hj (k := n + j) (by omega) hw
        have hv' := valid_mv hv hj ht (fun _ => htw)
        exact hmin _ hv' (meas2_mv hv hv' hj (Or.inl hnp1))
      · have q0 := hnf.ord j (by omega) hnp
        have q1 := hnf.ord (j + 1) hj hnp1
        have n0 := hv.not_eq j (by omega)
        have n1 := hv.not_eq (j + 1) hj
        have : M.op j = 0 ∧ M.op (j + 1) = 1 ∨ M.op (j + 1) < M.op j := by omega
        rcases this with h | h
        · exact hc (Or.inr ⟨e1, Or.inr ⟨e2, h⟩⟩)
        · apply hx
          unfold lexKey
          exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h⟩⟩)
    · apply hx
      unfold lexKey
      exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inl e2⟩)
  · apply hx
    unfold lexKey
    exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inl e1)

theorem exists_nf2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M ∧ LexNF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  exact ⟨M, hv, nf_of_min2 hv hmin, lex_of_min2 hv hmin⟩

section formula
variable (n s : ℕ)

def lexBase (j : ℕ) : List ℕ :=
  [P (ix n s 7 j 0), P (ix n s 1 (j + 1) (n + j)), P (ix n s 2 (j + 1) (n + j))]

def fLex : List (List ℕ) :=
  (List.range (s - 1)).flatMap fun j =>
    (List.range (n + j + 1)).flatMap fun a =>
      ((List.range a).map fun b => [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) b)] ++ lexBase n s j) ++
      (List.range (n + j + 1)).flatMap fun c =>
        ((List.range c).map fun d =>
          [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) d)] ++
            lexBase n s j) ++
        [[Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 j 1)] ++ lexBase n s j,
         [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 (j + 1) 0)] ++ lexBase n s j]

def enc2 (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) := enc n s g rows ++ fLex n s

end formula


theorem s_fLex {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hn : NF n s M) (hl : LexNF n s M) : ∀ c ∈ fLex n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fLex, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, a, ha, hc⟩ := hc
  have hj1 : j + 1 < s := Nat.add_lt_of_lt_sub hj
  have hj0 : j < s := Nat.lt_of_succ_lt hj1
  have hb1 : ClauseSat (val n s M) (lexBase n s j) ↔
      M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j := by
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [lexBase, cs_cons, cs_nil, litVal_P, v_pad, v_s1, v_s2, or_false,
      beq_iff_eq, decide_eq_true_eq]
  have happ : ∀ c', ClauseSat (val n s M) (lexBase n s j) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_right _ hl', hv'⟩
  have hfront : ∀ c', (∃ l ∈ c', litVal (val n s M) l = true) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_left _ hl', hv'⟩
  by_cases hesc : M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j
  · rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;>
      exact happ _ (hb1.2 hesc)
  have hnp : ¬ M.pad n j := fun h => hesc (Or.inl h)
  have L := hl j hj1 hnp (fun h => hesc (Or.inr (Or.inl h)))
    (fun h => hesc (Or.inr (Or.inr h)))
  have hop0 := hn.padOp j hj0
  rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;> apply hfront <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, litVal_Q, v_s1, v_s2, v_op, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] <;> omega

theorem enc2_sat {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
    (hl : LexNF n s M) : ∀ c ∈ enc2 n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact enc_sat hrows hv hn c h
  · exact s_fLex hv hn hl c h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc2 n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link2 n s f rows hrows C hC (by omega) hev)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem size_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ t : ℕ, HasCircuitSize n f t → s + 1 ≤ t := by
  rintro t ⟨C, hC, hs, hev⟩
  exact (lower_of_unsat2 n s f rows hrows hU C hC hev).trans hs

end PEqualNP.Outside.L_meta_79510.LRAT.LinkN

namespace PEqualNP.Outside.L_meta_79510
open PEqualNP.Outside.L_meta_79510.LRAT PEqualNP.Outside.L_meta_79510.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := (3937061000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

def F : List (List ℕ) := enc2 5 4 (rowFun 5 fn) rows

def c_Kw : List Nat := [
0x103900000000003800003700000000003600000003500003403303203103000000002f02e02d02c00000000002b02a00002902802702602502400002302202102001f00001e01d01c01b01a00001901801701601501400000000000001301201101000f00e00d00c00b00a009008007006005004003002001,
0x105405305205100000005000000000000000004f00004e00000000000000004d00000000000004c00000000000000000000000000004b00000004a00004904804704604504400004300000000004200000000000000000000000004104003f03e00000000003d00000000000003c03b00000000000003a000,
0x107b07a07907807707607507407307207107000000006f06e00006d06c06b00000000006a06906806706606500006406306206106005f00005e05d05c05b05a000059000000000058000000000000000000000000000057000000000000000000000000000000000000000000000000000056055000000000,
0x109b09a09909800000000000000000000009700000009600009509400000000000000000009300009209100000000000009000008f08e00000000008d08c00000008b00000000000008a00000000000000000008908808708608500000008400000008308200000000008108000007f00007e00000007d07c,
0x10b30000000000000000000000000000000000000000000000000b20b10000000000000000000b00af0000000000ae0ad0000ac0000000000000000ab0000000000000000000000aa0000000a90000a80a70000a60a50a40a30a20000000000a10a000009f00000000000000000000000000009e09d00009c,
0x10000000000d00cf0ce0000cd0000cc0000cb0ca0c90c80c70c60c50c40c30000c20000c10c00bf0be0bd0000000000bc0000000000bb0000000000000000000000000000000000000ba0b90000000000000000000000000000000000000000b80b70000b60000000000000000b50000000000000000000b4,
0x10000000000ec0000000eb0000000ea0000000000000e90000e80000000000000000e70000000e60e50e40000000000000000000000000000e30e20000000000000e10000000000e00000df0000de0000000dd0000000dc0000000000000000db0da0d90d80d70d60d50000000000d40d30000000d20d1000,
0x10001050001041031021011000ff0000000000000fe0fd0fc0000000000000000fb0000000000000000000000000000000000fa0f90f80000000000f70000000000000000000000f60000000000000000000000000f50f40000000000000000000000f30f20f10000000000000000f00000ef0ee0000ed000,
0x100000000011b00000000011a11900000000000011800011711600000000000000000011500000000000000000000000000000000011400011311200000000000000011100000000000000000000000011010f10e10d10c10b10a000000000000000000000109000000000000000108000107000000106000,
0x113913813700000000000013600000013513413313213113012f12e12d12c00012b00012a00012912812712612500000000000000000000000000012400000000000000000000000012300000000012200000000012112000000000000000000000000000000000000000000011f00000011e11d00011c000,
0x115800000000000015700015615515415300000000000000000000000015200015100000000000000000000000000015000014f00000000000000000000000014e14d14c14b14a00000014900000000014800014714600014514414314200000000000014114013f13e13d00000000013c00000000013b13a,
0x100016d00016c16b16a16900000000000016800000000016700000000000000000000000000000000016600016500000000000000000000016400016316200016100000000000000000000000016000015f00000000000000000000000000015e00015d00000000000000000000000015c15b15a159000000,
0x100000017e00000000000000000000000017d00017c00000000000000000000000000000017b00000000000000000000000000000017a00017900000000000000000000017800017717600017500000000000000000000017417317217100017000000000000000000000016f16e000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000018700000000000000000000000000018600000018500018400000000000000000000000018300018200000000000000000000018100000000000000000000000000000000000000018000017f000000000000000000000000000000,
0x10000000001a80001a70001a61a51a41a30001a21a11a019f19e00000019d00000019c00000019b00000019a19919819719619519419300019200019119018f18e00000000000000000000000018d18c00018b00000000000000000000000000000000000000000000018a000000000000189000188000000,
0x10000000001c20000001c10001c01bf1be1bd1bc0000001bb0000000000000000000000000000000001ba0000001b91b80000000001b70000000000001b61b50000000001b40000000000000000001b30001b20000000001b10000001b00001af1ae0000000000001ad1ac0001ab0000000000001aa1a9000,
0x11d81d71d61d50001d41d31d21d11d00000000000000001cf0000000000000000000001ce1cd1cc0000000000000000000000000000000000001cb0000000000000000000000001ca1c90000000000000000000000000000001c80001c71c60000000000000001c50000001c40001c3000000000000000000,
0x12010002000000001ff0000001fe0000000000000000000001fd0000000000001fc1fb1fa1f90001f80000001f71f60000001f51f40000001f30000000001f20000001f10001f01ef1ee1ed1ec1eb1ea1e91e81e71e61e50000001e41e31e20001e11e01df0000001de1dd0000001dc0001db0000001da1d9,
0x100021800000000000000000000000000000000021700021600000021500000021421300021221121000020f20e20d20c00000000000000000000000000000000000000020b20a209000000000208000207000000000000000000000000000000206205000000000000000204000203000000000202000000,
0x100000000000000000000000000000000000000022800022722600000000000000000000000000000000000000000022522422322200000000000000000022122000000021f00021e21d00000000000000000000000000000000000000000000000021c00000000000000000021b00000000000021a000219,
0x100024b00000000000000000000024a00024900000000000000000000024800024724600000024500000000024424324224124023f23e23d00000023c00023b00000000000000000000023a23923800000000000000023700023600000023523423323223123000022f00022e22d22c22b22a000000229000,
0x126326226126025f25e25d25c00000000000000000025b00000000000025a00000000000025900000000000000025800025700000000000000000025600025525400000000025300000025200025100000000000000000000025000024f00000000000000000000000024e00024d00000000000000000024c,
0x100027200000000027100000000000027000000000000000000000000026f00026e00026d00000000000000000000000000000000000000000000026c00000000026b00000000000000000026a000269000268267266000000265000000000264000000000000000000000000000000000000000000000000,
0x128200000000000000000028100000000000000000000000000000000028000027f00027e00000000000000000000000000000000000000000000027d27c27b00027a279000278000000000277000000000000000000000000276000275000274000000000000000000000000000000000000000000000273,
0x100029e00000000000000000000029d00029c00000000000000029b00000000029a29900029829700029629529400000000029329229100000000000000000029000000028f28e28d00000000000000000000028c00028b28a289288000000000000000000000000000000000000287286285284283000000,
0x10000000000000002b12b00002af0000000000000000000000002ae2ad2ac0000000000000000000000000002ab0000000000000000000000000000000002aa0002a90000000000002a80000000000002a72a60002a50002a40000000000000000002a30002a20000000000000000000000000002a12a029f,
0x10002c50002c40000000000000000000000000002c32c20002c10000000000000002c00000002bf0002be0000000002bd0000000000000002bc2bb0002ba0000000000000000000000002b92b80002b70002b60000000000002b50002b40000000000000000000000000000000002b30002b2000000000000,
0x10000000000000000000000000002cc0000000000000000000000000000000000000000000000000000000000000000000002cb0000000000000000000000000000000000002ca0000000000000000000000000000002c92c82c70000000000000000000000000000002c6000000000000000000000000000,
0x10000002d72d60002d52d40002d30000000000000000000000000002d20000000000000000000000000000000002d10000000000000000000000000000002d00002cf0000000000000000000000000000000000000000000000000000000000000002ce0000000000000000000000000000000000002cd000,
0x10000000002ff2fe0000002fd0000000000002fc0000002fb0002fa2f92f82f70000000000002f62f52f40000000000000000002f32f20000000002f12f02ef2ee2ed2ec0000002eb2ea2e90002e80002e72e62e52e42e32e20000002e12e00000000002df0002de0002dd2dc0002db0000002da2d92d8000,
0x100000031c31b00031a31900000031831731631531400031300000000000000000000000000000000000000031231131030f30e00000030d30c00000000000030b30a000000000000000000000309308307000000306000000000000000000305000000000000000304303302000000000000000000301300,
0x100000000000000032d00000000000000032c00000000000000000032b00032a00000032932832700000000032600000000000000000000000032500000032432300000000000000000000000000000032232100000000000032031f00000000000000000000000000000000000000000000000031e31d000,
0x134d00034c34b00034a34934834700034600034534434334200000000034134000033f33e33d00000000033c33b33a00000000033933833700033600033533433300000033200000000000000000033133000000000000000000000000000000000000000032f00032e000000000000000000000000000000,
0x136f00000036e36d36c00000036b00000000000000000036a00000000000000036936836700000000036600000036536436300000000000000000036236100000000036000000035f00000035e35d35c00035b00000035a35935835700000035600000035535435300000000035235100035034f00000034e,
0x100038f00000000000000000038e38d00038c38b38a00000038900000000000000000000000000000000000038838738600000038538438338238138037f37e37d00037c37b00037a379378377000000000000000000000000000000376000000375000000374373372000000000000000371370000000000,
0x13a10000000000003a000000000000000000000000000000000000000039f39e39d00000000000000000000000000000000000000000000039c39b39a399000398000000000000000000397000000000000000396395394000000000000000000000000000000000000000000000393392391000000390000,
0x10003ce0003cd3cc0000000000003cb3ca3c90000000000000000003c83c73c60000000003c50000003c43c33c20003c13c03bf0003be3bd3bc3bb3ba3b93b80000000003b73b63b50003b43b30000003b23b13b03af0003ae0003ad3ac3ab3aa3a90003a83a73a60000000003a53a43a30000003a2000000,
0x13ef3ee0003ed3ec0000000000000000000000003eb0000003ea3e93e80003e73e60000000000000003e53e40000000000000000000003e33e20000000000000003e10003e00003df3de0003dd0003dc3db3da3d90000000003d80000003d73d63d50000000000000000003d43d33d20003d10003d00003cf,
0x100040a4090004080000004074064050000000000000000000004040000000000000000000004034024010000000000000000000000000004003ff0000000000003fe3fd3fc0003fb0000000000000000000000003fa0000000000003f93f83f70000003f63f50003f40003f30003f23f10000000000003f0,
0x100000000042600000042542442300000000042242100042041f41e00000041d41c00000041b41a41900000000000000000000000000041841700000000000000000000000041600041500000041441341200000000000000000000000000000000000041100041040f40e40d00000000000000040c00040b,
0x144700000000000044644544400000000000000000044344244100000000044000000043f43e43d00000043c00000043b00000000043a43900000000000043843743600000000000000000043543443300000000043200000043143042f00000042e00000042d00000000042c42b00042a000000429428427,
0x100000000046300000000000000000000000000046246146000000045f00000045e00000000045d45c00045b00000045a45945800000045700000000000000000045645545400000045300000000045245100000000000045044f44e00000000000000000044d44c44b00000044a000000449000000000448,
0x100000000047647547400000000000000000000000000000000000000000000047300047200000047100000047000000000046f00000000000000046e46d46c00000046b00000000000000000000000000000000000046a000469000000000000000468000000000467000000000000000466465464000000,
0x149100000000000000049000000000000000048f00000000000000048e00000000000000048d00000000000048c48b00000000048a48948848700000000048648500000000048448348248148047f47e00000000000000000047d47c00000000047b00000000047a479000000000000000000000478477000,
0x100000000049d00000000000000000049c00000000000000049b00000000000000000049a000000000000000000499000000000000000498000000000000000497000000000000000496000000000000000000495000000000000000000494000000000000000493000000000000000492000000000000000,
0x14b34b24b14b00004af4ae4ad4ac4ab4aa4a94a80004a70000000000004a60000000000000004a50000000000004a40000000000000000000000000000000000004a30000000000000000000004a20000000000000004a10000000000000000004a000000000000049f00000000000000000000049e000000,
0x14f54f44f34f20000000000004f10000004f04ef4ee4ed4ec4eb0004ea4e94e84e74e64e54e44e34e24e14e04df4de4dd0004dc4db4da4d90004d84d74d64d54d44d34d24d14d04cf4ce4cd4cc4cb4ca4c94c84c74c64c54c44c30004c24c14c04bf4be4bd4bc4bb4ba4b90000004b84b74b64b50000004b4,
0x152c52b52a00000000000000000000000000052952852752652552452352200052152051f51e51d51c00000051b51a51951800051751651551400051351251100051050f00050e00000000000000000000000000050d50c50b50a5095085075065055045035025015004ff4fe4fd4fc4fb4fa4f94f84f74f6,
0x100000000000000000000000000000000000000000000000055500000000000000000000055400000055355255100000055054f54e00054d54c54b54a54954800000054754654554454354200000054154053f53e53d53c53b00053a53953853753653553400000000000053353253100000053052f52e52d,
0x100000000000000000000000000055b00000000000000000000000000000000000000000000000000000000000000000000000000000000055a559558000000000000000000000000000000000000000000000000000000000000000000000000000000000000557000000000000000000000000000000556,
0x100055f00055e55d55c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000564563000000000000000000000000000562561000000000000000000000000000000000000000000000000000000000000000000000000560000000000000000000000000,
0x156e00000000000000000000000000000056d00000000000000000000000000000000000000000000000000000000000000000000000000056c56b56a569000000000000000000000000000568000000000000000000000000000000000000000000000000000000000000000000000000000567566565000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057056f,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_P0 : List Nat := [
0x1420000611482482a2642000060f4ba4bacc75700004714b94b9cc75700002c34b84b8cc75700001094a74a7cc7570000a2642047fa2047e50c2d8a234800064a856233aa25481bc44bb05c4ae5b83aba27482c1a4bc0b24b360e420c704bd1084b7a2948ba1f489a1d488a1b487a19485a17483000cc7570,
0x1496a2642000062a495495a26420000629494494a26420000627493493a26420000624492492a26420000623491491a26420000621490490a2642000061f48f48fa2642000061c48e48ea2642000061b48d48da2642000061948c48ca2642000061748a48aa26420000614486486a26420000613484484a26,
0x16484a34a3a264200006474a24a2a264200006434a14a1a264200006404a04a0a2642000063f49f49fa2642000063c49e49ea2642000063b49d49da2642000063849c49ca2642000063749b49ba2642000063449a49aa26420000633499499a26420000630498498a2642000062f497497a2642000062c496,
0x12bf96e28f63049861348460f4ba2c34b81094a7cc7570000c7146351b4217bd12b10a0032b20071054511074242bf51b2bd5172bb5132b95102b750e2b550d2c15219872b496c28b62a49561148260f4ba2c34b81094a7cc7570000c714614204a6a2642000064c4a54a5a2642000064a4a44a4a26420000,
0x1c714675190072b712d2b353a2b553b7bc42110a00310743010542b46351b4614202c15232bf51d2bd5192bb5152b951297229a97129361748a61448660f4ba2c34b81094a7cc7570000c714655180072b512c2b353a7bc42110a00310545c1074284614202c15222bf51c2bd5182bb5142b95112b750f98d,
0x14c5bc44bb46751946551846351b46142046f4c82c14c7c1a4bc62f49761448660f4ba4714b92c34b81094a7000c712a70072b912e2b353a2b553b2b753c7bc42110a00310743e10542b46551846351b4614202c15242bf51e2bd51a2bb51697a2a797129461f48f61448660f4ba2c34b81094a7cc7570000,
0x126025ebc552b00b46152146352246552346752446952546b52646d5272c052bc712a74714b9cc757000046e4b64b6c712a70004194b54b5c712a700026b4b44b4c712a70000b34c80072bb12f2b353a2b553b2b753c2b953d7bc42110a00310745910542b98a2bc97129546800b46b4c42bd4c346d4c62bf,
0x14cf1b54cc1b34ca1b94d3869192000bc450d00450f35f1d20083671d33651d23631d13611d035f1cf0003688a652700a40b50640d50740f50841150941350a41550b41750c4194b5c712a70009152690b452350c26800641600a4154c12674c04194b526b4b4c712a700026441040e26240c25c41240a0b4,
0x136551d2f00041b50201b352d1b152c6c32f00080000074ab0032d61b94d51b74d11bb4d9869194000bc450d36035e0043635154d80041b30151b152c6bf2e20080000074ab0032d61b94d41b74d01b54cd1bb4d8869193000bc436135e00451150d1d10126bd2de1b00040080001bb4ac0074ab0032d61b7,
0x123140d23040b22f2650c62630c52610c425f0c325d0c27683ad76a3b376e3c07763d07863ec7a54189143a77663a60ae0020b141a26b4b40b34c80005b95f65bb5bd9535d90b45c95c10320041b70321b352d1b552e1b152c6cb2fe0080000074ab0032d61b94d61bb4da869195000bc450d36036235e004,
0x14b60b34c862f497614486cc75700001ba0092673672c14180421b80046db3151b352d1b552e1b752f1b152c0080000032d68691963660083652f03634d83611d135f1d20053348a652752c0fc54b12951c0e85140dc5100d250e0ce50c0c73694ad1bb4ac0074ab266006bc552b26952341323341123240f,
0x12d70040001b94d70094180032d60074ab1bb4db86919650c0c7000767bc42673672c10fc0020af3ec0b13bb7870fc76c0da52d3155122e86da0426c101d1b80045d81735bf1471b752f1b552e1b352d1b152c7dc45a7c342d3651ad3631a336119b35f19810a5288791ae8711a586d19c86b19a0b554246e,
0x11ae0020b13cd0af3a67740e37670c40b34c80002610b45b95c63ec0020b13bb0af3a676c0d57670c30b34c800025f0b45b95be0d40020b13bb0af3a676c0d47670c20b34c80005b90b425d5be50c00a41550b41750c4194b5c712a700041240a40c40e4102690b40420041b700f1b500e1b300d1b100c6ba,
0x15467c04297be42510a5280074ab1bb4db8a61d346e4b626b4b40b34c864c4a563049862f49762449261f48f61c48e61748a614486613484611482cc7570000bc45b93672c13df0020b13f20af3a67881017670c60b34c80002650b45b95da0f10020b13df0af3a677c0f17670c50b34c80000b42635b95ce,
0x100000533454b1297a54190b00021b94d70af3a60094187670fc26600626904241328641128540f28440d28340b2822650f12631ae9530322613ec25f0d425d50c5db1775d81735cf1635f71915c815b5c71565c014d5bf1475bc1405ba13a7df45e7dc45a7d34497fb47d7cc43f7cb43b7c44317c342d0b5,
0x10020008a65270053330092d93694ad0073356f805b6bb00e000bc450c54a1b54183320020008a65270053330092d93694ad0073356f805a6bb00d000bc450c54a1b30fc3320020008a65270053330092d93694ad0073356f80596bb00c000bc450c54a1b11d30041b705c1b505b1b305a1b10596f9332002,
0x15bd5be2e60000032e50052e60000060085126c186f2de0020b13e70af3ad7820f97690ce52831050f2de6d703d6bc0120b34c80000b45bb2671b15d40094d60083694ad3654d63634d53614d435f4d3000bc43661b94db4d23640080092d93694ad3634d13614d035f4cf6bb00f000bc450c3661b7333332,
0x11552be0072c11562b312b7cb43b7bc4219782a646e4b661c48e60f4ba2c34b80002ba2b42b62b85c72bc10b2de0083671a036519f36319e00036835e36086f19d1d10052d75100d250c0c776a3b37663a60ae0020b13bb76c0da5122de0074ab86e19d8691930b34c80005b90b436135e267bc46c10086ba,
0x150d2d52b312b6f80596c301e6bb00c7fb47d7c44317bc4210b34c864c4a561748a60f4ba2c34b80008a72672ba0b42b62b42b80031b110b2890020b14190af3a65f72d45b82899a92d296a2885a11905621327fb47d7bc42146c54046e4b60b34c864c4a560f4ba0007a50b47662bf10b2e52a446c540571,
0x17c04297be4257bc4211bb0130032d50b554610a5286c00196bc0126bb00c46e4b626b4b464c4a563049862f49762a49562449261f48f61c48e61748a61448661348461148260f4bacc75700002c150d1b10590020b14190af3c05f71915c014d2c00072bf2e57a412976f0dc2bd1307670c754a3325152ea,
0x135f4c90094d626600626904241328641128540f28440d28340b2822650f12631ae95303225f0d425d50c3673df2613ec3694ad0074ab5db1775d81735d516c5cf1635f71915c815b5c71565c014d5bf1475bc1405ba13a5b8134bc54a97df45e7dc45a7d94537d34497fb47d7cc43f7cb43b7c44317c342d,
0x17bc4218691730b554610a52846e4b626b4b463049862449261f48f61c48e61748a61448661348461148260f4bacc75700000af2c10110041bb0111b90101b700f1b500e1b300d0001b06bb2c119700836919736719636519536319436119335f1920008692c11730083651953631948682d73612e6004000,
0x150e0ce50c0c73673df3694ad266006bc552b26952341323341123240f23140d23040b22f2650f12631ae7763d076e3c025f0d425d50c76a3b37683ad7663a69143a72613ec5db1775cf1635c815b5c71565c014d5bf1475bc1405ba13a5b81347df45e7d34497cc43f7cb43b7c44317c342d7c04297be425,
0x10020032d67eb46a7df45e7d34497fb47d7ef4707cb43b7c342d7bc4216bb1970af0118691730b554610a5281b105946e4b626b4b40b34c864c4a56404a063c49e63049862449261c48e61448660f4bacc757000050d2c115b0083652f03634d83611d135f1d20052d76bb1971b105951c0e85140dc5100d2,
0x15700002c149e0041b704f1b50551b30546e83256ec32b53b11453f11a1b94db0080002660063673df1bb4ac0074ab269042bc552b41328641128540f28440d28340b2822650f12631ae25f0d425d50c2613ec79940a79540395341a5e71805db1775cf1635f71915eb1855c71565bf1475b81340052d70b0,
0x128641128540f28440d28340b2822650f12631ae25f0d425d50c2613ecbc54a87a541995341a5db1775cf1635f71915c71565bf1475b81340072d80b00027df45e7d34497fb47d7cb43b7c342d7bc42150d15b0af0110b554610a52846e4b626b4b40b34c864c4a563049862449261c48e61448660f4bacc7,
0x12fb61c48e1094a70001062bd6c90091560083671963651953631948682d70040003614cb35f4ca3694ad0074ab6bb00d0001b3008bc400250d1670031054501074237d91677be13562a4956114821094a700010a2b35280041b54181b30fc1b11d354b1292660061b73331b94db2690423673df1bb4ac413,
0x13c054b8fc17717736319400036035e36886918e00310b47d10542a7fa18e7c314454a3345132e786f19d8a65270040003614cd35f4cc3694ad0074ab009156bc54c36c802d6c101b64c4a56144861094a70001062bd1b500219500836719636519500036835e3608693621774381040037cb15210b54451b,
0x17c542f7c14277bf4237bd41e2c149e62f49761f48f61748a61348461148260f4ba2c34b80002bc56310722d41e1061567bc13160f4ba0000092bd50d6c954d00520754d20b4df20d4e220f4e62114ea2094dd2134b1c1b4bb000bc43be1b13653b522e0093bf22e3bd22d3bb22c3b922b3b722a3b5229000,
0x112d2b512c2b312b7bc22c10722d2c149e6144862c34b81094a70005635682bc05f22a0072b51892bb1432b91422b71417f64767c242a1040032b35282bf13310722d10b4212c149e6484a361448660f4ba2c34b81094a70002bc7bc56322c0072bb16f2b91572b71482b513b2b31352bf1337dd4587cd43d,
0x154d50c2d90084c935e00836755036354a36154736522e6c802b6bb00c1b00041b955a1b55561b75571b35543694ad1bb4acbc54c32bc22a56233b56934c05e4dc71606f71105e20600520f4e620d4e220b4df2134b12094dd2114ea000c1a3be3b522900310542a10b5457c31452be0072bb12f2b912e2b7,
0x140f50841150941350ac712a70002690b433600520b08620d09220909120f0a52070a171f35f72736a73338400021256957958521057105f54d0041b905d1b705c6f933654a18d7fa47b1040031b502d1b302c1b102b10741e1bb4ac6c954d7bc13110b544bc54c364c4a560f4ba1094a700050d2bd00922e,
0x112f2b912e2b712d2b512c2b312b7bc42110a53e2c149e60f4ba2c34b80001062bc2be53d0072b51892bb1432b91422b71417f64767c242a1040032b35282c149e6484a36144862c34b81094a70002bc1062be10a53e2de2b553b2b753c2b953d2bb53e0004684644624665c72bc10b50a04240b50640d507,
0x10b541b26512826312726112625f12525d12441328640b28241125e40f25d40d25c7bc42176d3bb7833e77893f27a541995341a9313e826b4b460f4ba00010b5c65bb5be5ce5d45d65da0b15f62e80041b901d1b70461b50451b30441b14d66c02e86dc31a0005bb5d40b452e1ba26752851200912b0072bb,
0x10001052bf0b14177bd2d553d2bf2e52bd53f0007a510646a7660b410b1672d50021676bb00d000bc400850d1b31030041b905d1b705c1b505b1b305a6f93321b128900200000533400912b8a65275130da52f10354b1295290f93694ad1bb4ac0074ab266006269042bc552b2bb12f2b912e2b712d2b512c,
0x10000b12bf1054177c51593d392424f5c92a957215997b43c46e4b661f48f0000b12bf1054177cd1713ef9342645d92be58217198b45746e4b662f4970000b12bf1054177dd41b3b691823b5bd29256613e96f42646e4b66134840000b12bf1054177c141d3a99142355b928a56213296b41d46e4b660f4ba,
0x156435000520d08920b07920906b20f0a020706572136071934e71534273137871333d05a00105914b2134b105d350000c1a56957f58556456658257256a05e2103bb00520f09b20709720d0a420b0a32090a272c37173237c00021257f58521056905914b3c391c2475c129c56a14b97342e46e4b661748a,
0x157015457816157e16a5841757de45b7d84507d24467ca43897042b7c242a2134b12be53d10400346e4b60b34c863049862a49562449261c48e6144861094a7000c1a0b410a50c2bc10676c5ba4173bb0093b74eb3b94ec3bb4ed3bd4ee3bf4ef3b54ea3c14b22103bb000c1a58257256905e56657f58556a,
0x10093f20041b90101b700f1b500e1b100c6ba2d70040000032d68693f23694ad1bb4ac0074ab1b3103000bc400850d19318e36119335f1920003688693f206371033b21054d05e35056523956b14c57315a58317256713f5631339173b07c51597cd1717dd41b7c141d7bd2d50b00020af3b85be298568145,
0x12671022650d82630d72610d625f12225d1237883f076c3b87a04157a24165da2c15be2985f22d05f42d198c45c97042b9a44779a64790ae00226933646e4b626b4b40b34c864a4a46484a363049861448600010552e0b00b42d74ef3be0093c14b205f5413bd4ee3bb4ed3b94ec3b74eb3b54ea000c1a211,
0x146751e46551d46351c26953926754246e4b626b4b461448661348461148260f4ba1094a7cc75700004160b52bf0090c20062650c62630c52610c425f0c325d0c226b4b40002682667672d600626512826312726112625f12525d1247a541c5f62d39a847c46e4b626b4b464c4a50002681050b5266103006,
0x1c1b4c50007be25d7df7d37c37d92684167cb2bf0093be0062610d625f0d025d0cb76c3be76b3b77693b25bf2995bc2915ba28d2650e52630e497129796e29096c28c7743cf56914656613e56413846c5405c750a2bd53f7c342d7c04297be42510a00310741f96a28a5b83ac7672d610510346b52046951f,
0x13367a31237680cb2b35281040032c149e46e4b60b34c864a4a46484a363049862a49562449261c48e6144866114822c34b81094a70000b410a41625d1060093b733d71206505a00120600505f54d05914b20b56220d56420f56820955f2113f22134b105d4b056814557015457816157e16a584175565139,
0x11b700f1b500e1b300d1b100c6ba2d91bb4ac50d22ebc54c30002bd0094760041b90101b700f1b502d1b302c1b102b6ba2d91bb4ac6c915650d22ebc54c32bc0072bf3be7bf42296c28e5ba3af0b00020af4162b51892bb1432b91422b71415f42d17de45b7d84507d24467ca4387f64767c242a9a6479269,
0x13f22134b105d4b010b2e5c1b4c52be22e2bd4762693367a41247830f67680cb46e4b60b34c862a49561148200076641625d0b40091570072bb16f2b91572b71482b513b2b31357dd4587cd43d7c542f7c14277bf42310653d2c149e62f49761f48f61748a6134846114822c34b80002bc2be22e0041b9010,
0x12a76434a163b49d63049862f49762a49562449261f48f61c48e61748a61448661348460f4ba00000956410741625f3b74529872b77d916a5d53e557f3710ae0020580010b13af05b33d05f33b5bb28e56513972d09771206571105e56322d96d4247bf4232060051063b720b56220d56420f56820955f211,
0x12789193b49414005db3f094940c0ae00240d4f358317257315a56b14c56713f2113f22134b10b13b50b53ac2be22ec1b4ae5ed2cd5e52ca5bd2925b928a2bd47605d33f99f4729974697dd4587cd43d7c542f96f4287c142796b41f40b4f279a11b7921117890fe76a0d07670c346e4b64194b50b34c8c71,
0x11457d84527d24487ca43a7c242c9872b79812af9792a59712985d53e65cf3de5c73cc5bf3b993126092b25692324c91b24052931152330551b2fb5132e96d603e6d00386c802c6c001a1b20041b90181b70171b50161b10141bb4ac6be2e1bc54c151123a58417541400a7de45d40f27098d2c1413279411,
0x145898544f7cd43d9734307c542f7c142796b41f40d4f540b4f479e11f7890ff7800f577d0f076e0db76d0d67670c446e4b64194b50b34c8c712a76474a263049862f49762a49562949462449261f48f61c48e61748a61448661348460f4ba0000095641074162610c335005f54d57e16a578161570154568,
0x12ef584175578161bc54c15152465681457de45d7d244841400a7c242c98d2c19812af41327d97129841125a91d3c15db3f05cf3dd94d4115bf3b892f3e30ae00240f4f658317257315a56b14c56713f2113f22134b10b13c20b53ac2be22ec1b4ae5f12cf5d32b35c129c5b928a2bd47605d33f9a34757dd,
0x14b64194b50b34c8c712a76434a163049862f49762a49562449261f48f61c48e61748a61448661348460f4ba0000095641074162633e335005f54d57e16a5701547d84527ca43a9872b79792a55d53e65c73cc93126092324c52931151b2fb6d603f6c802d1b40041b90221b70211b301f1b101e1bb4ac6c2,
0x12799712989253d15db3f05c73cb94940c5bf3b80ae0024114fa58317257315a56b14c56713f2113f22134b10b13d20b53ac2be22ec1b4ae5ed2cd5c92a95b928a2bd47605d33f99f4727dd45897b43e7cd43d7c542f7c142796b41f40f4f940d4f840b4f779a11c7891007760e77750e476d0d77670c546e,
0x148661348460f4ba0000095641074162650c535005f54d57e16a5781617d84527d24489872b79812af5d53e65cf3de93126092b2565293115233056d60406d00391b60041b90331b50311b30301b102f1bb4ac6ca2fd584175570154bc54c151d24e5681457de45d7ca43a41400a7c242c98d2c19792a5413,
0x14ae5e92cb5e52ca5d92be5b928a2bd47605d33f99b46d99746998b4597dd4587cd43d7c542f7c142796b41f4114fe40f4fd40d4fc40b4fb7961167921137860fb7830f777d0f27750e576d0d87670c646e4b64194b50b34c8c712a763f49f63b49d63049862f49762a49562449261f48f61c48e61748a614,
0x116157e16a5701545681451b704e1b50521b30511b10507d24487d84527ca43a7c242c6e63246ea3291bb4ac9812af9872b79792a597129853927153d274bc54c15cf3dd5d53e55c73cb9454045bf3b894140041400a0ae0024134ff58317257315a56b14c56713f2113f22134b10b13ee0b53ac2be22ec1b,
0x10c500a4155050b554241350441150340f50240d50140b5002663292650c52633e32610c325f3b74194b5c712a700000910756441615715725c0067672d62693360b50c22be22e2bd47626b4b400026626026225e41626400932954d05e3505841757de45d98d2c15db3f193726852f31b6dc0471b8004578,
0x10642b79864525d53e67d916a93126246e4b662a4950000af1074172bf57e54100521306420f06220d06120b06020907020706f71033b21154171734c00056956205f00900f2985bf3b997042c91b2427c314546e4b66144860002bf5680af4171070100041b90101b700f1b500e1b300d1b100c0001ba6bb,
0x12bd47696b41f26754246e4b660f4ba0000091070b51572c198c45d5db3f17df17593726958535005f00f57e54156801041615756513958317257315a56b14c56713fc1b4c556322d2be22e2bd4767dd4587cd43d7c542f7c14277bf42346e4b663049862f49761f48f61748a6134846114820000091070af,
0x140d7673a879f4127693af7974057873ee0b00022693365ed2cd5e92cb5f12cf5d92be5c129c5bb28e5b928a0b51570af06499f47299b46d9a347598b45997343096d42496b41f46e4b626b4b40b34c86474a26434a163f49f62f49761748a61148260f4ba00010700900e2d62690c97663ac56322d5b928a,
0x12d57dd41b7de45b7d84507c242a10400310b4257bf1382be53d2bd476c1b4c210741f63049862a49561448661148260f4ba1094a70005644170b196b0092442d96bb0c550d0c81bb4ac266006bc552b40f24440b23641327941127840d27725f11b26111f25d0cb2631152650fb91d3c39173b094940e79b,
0x12be22e41600a1bb4ac10700e2bd47641550541350441150340f50240d50140b500bc54c046e4b64194b5c712a764c4a563049862c49662a4956244926144866114821094a7cc75700000090b10b426753d35005f00f56713f56b14c57315a56322c58317258417557e16a5681457c141d7c51597cd1717bd,
0x15cf2b05f72d45bf2995d52b898d2c09892b99812ae9a92d29712979872b658517658116e57f16b5791625a119056914646c5405c750a7df45e7db4567d94537d34497fb47d7c342d10a00310542296c28e5ba3b09162397be13956424496a28a5b83a87660c850c2d946951f46751e46551d46351c6bb0c5,
0x157e16a5681457bd2d55ba3af7cd1717c51597c141d7dd41bc1b4c22be22e7680cb4163292bd47625c0067de45b7d84507c242a46e4b626b4b463049862a49561448661148200025e2681052622660b126026400912800626512826312726112625f12525d12426b4b40002687a42664562e85db2c25d72bb,
0x12cd9962ca96e2922be22e5ec40d5e44015bc3b52bd4767de45b7d84507d24467ca4387c242a7f847879a11b79211176a0d046e4b664a4a46434a163b49d63049862a49562449261c48e6144866134840001050b125f00900f1397bf42256435005f00f56322c96c28e57315a56b14c56713f583172584175,
0x10098fa3a08da3743b54dc74d0ba72d0972060053b921b3bd2243bb2233b722120b0b120f0b720d0b62090b58eb3928c33438f339b73d39174539a05a00159718658f17f56713f05914b05f54d2113f23c14b22134b105d4b07f14717e94687c142658417557e16a57816157015456814559e18bc1b4c599e,
0x15c03c22bd4767de45b7d84507d24467ca4387c242a79211278e10b77e0f37700df76e0db46e4b663b49d63749b63049862a49562749362449261c48e61948c61748a6144860001050b12610090b70041b10141b90581b70401b503f1b303e6be2e16f73316d73111bb4ac5111e2548228528209bc54bf3be,
0x120d09420707d20b07973d39173938a72936c71b35371934e05a00158f17f58b17c57b16556d14f56b14c05914b05f54d2113f22134b105d4b07e94687e54637d544a7c74327c542e58417557e16a578161570154568145c1b4c59962ca9922c89822b29742a097229c2be22e5e44015e03fc5d03e25c23c6,
0x1145c1b4c599a2cb9822b297e2ad97c2aa97a2a92be22e5e84055d03e25cc3d95ca3d55c83d22bd4767de45b7d84507d24467ca4387c242a79611577e0f477a0ed7780ea7760e746e4b663f49f63049862a49562749362449262349162149061f48f61c48e6144860001050b12630090b60052090b020f0ac,
0x149862f49762a49562449261c48e6144861094a70000b10b40090b100520f0b320b09320908e20708a20d08974139472936c72536772336372136005a00159318257b16557715f57515d57315a05914b05f54d2113f22134b105d4b07ed46b7d544a7d14437cf4407cd43c58417557e16a578161570154568,
0x110d78a1067860fb05914b05f54d26412858417557e16a57816157015456814559e18b2630b62610b725f00f7de45b7d84507d24467ca4387c242a7f84781040032113f23c14b22134b105d4b010b2e5c1b4c52be22e7672d67a445610700e2bd47626753d26933646e4b664a4a463f49f63749b633499630,
0x13a08da3743b54dc74d0ba72d0972060053bb21c20d0b23b921720b0ab3b72142090a820f0a03bd20b8ef3957413948e738b73938a8e33877353867313788df37959318258b17c5871795831727ed46b7e54637e145f7dd45799a2cb9922c898e2c498a2be5e84055e03fc5dc3f75d83ee05a00179611678e,
0x12630d72610d625f1222650f725d0f676c3b87a04157823e55d42b75be2985f22d00ae00298645197042b9a44770b510346e4b626b4b40b34c86484a362a4956144860002681050b02663140041b10411b90581b70401b503f1b303e6da3146f73316d73111bb4ac52d20d548228528209bc54bf3be0098fa,
0x13674d7000bc40081b90470041b70401b503f1b303e6d73111b90471b10435280f86dd31b7823e552e2d70ae0021bb4ac0b5542bc54c02663142690b75841752be22e5d42b75da2c12bd4767de45b98645198c45c46e4b60b34c863049862a4950001050b00091043f57881040b43360005db2695850b7006,
0x14747c542f10630610b4217bd1303694ad0074ab50d19335f4cc3614cd3634ce6f20566c20206474a261748a60f4ba000bc40082bd1b51951445132e37c242a0021956c101b1040036144861094a700010610a2bd1b53060000033060053086d203a5251647d544b6274930000060081078812bd1b54d74db,
0x17dd45898344c7cd43d7c542f7c14277bf4235db3f026510126310c25f10a25d10946e4b64194b526b4b4c712a763749b63449a62f49762749362449261f48f61748a613484611482000c1a5852bf1075620af26626850c78878f53530632d8a01cd0020003660080052eb3651b554518751514a8814d77f5,
0x120d09220909120709071033b73738872736a05e35058817a57816157e5415680107e24627d244841600a9912c54112589812af41526d41326c5df3f992d3e15cf3dd93d3fb40f4f640d4f540b4f478d10877e0f377d0f05e12c85d12b20b53f42600062134b158317257315a56b14c56713f565139993465,
0x136000105b36005934672008971707200005c56905e57220d3f900105b34e05934671807971707100005c56905e56a20b2c500105937c05b3427330a271406b00005c05e58556620910100521106320f06220d06120b06020907020706f71033b71734c00056921250c56205f17a00521106320b06020f0aa,
0x15bb28e5b928a99f47299746996d42496b41f76708946e4b626b4b40b34c86434a163b49d61148260f4ba0000ae2665621070c92d62690c900056226676708900a41526041325f40b25b9303e65d42b741126740f26640d2659864529363f17d916a41754146e4b64194b562a4950002bf1070af5db52857e,
0x17670c741350441150340f50240d50140b5002660c90af3605d42b752920a5b928a9864528db37396b41f7d916a46e4b64194b50b34c8c712a762a49560f4ba0005622bf5db10705950c3bf57e72d11d00625d0cb26111226511d26311c25f11b7693af79340179b40d0b00022693360b53ac5ed2cd5e52ca,
0x10450041b70461b50451b30440001ba1b81b06dd0250041b50251b70351b10121b30156c52f16cd2ff6bd2db6bf2df0001ba51650e1b851051e00519f00835f1b73611bb3691a13671a036519f36319e88430c88a31786e2e40001ba1b851352900352f37326241600a9303e94155050b00020b53ac7830f8,
0x12bd19550d19341323f41123e46929546729446529386f19d0090b191a3bd970299c1b4bb3694ad0074ab3614cd35f4cc6c101b46e4b64194b56114821094a70000b440e5c710676840a40c5bf462bc476c0b11b52e70000052e70032e30000085130066c086e1ab0083671ac3651ab00036835e360362877,
0x10b40b12614642bcbc40cc1395642387bf4229163b196c28e1040035ba3bb10743097229c50d1935c03c20090b176e0db76d0d67690cc2be22ec1b4c246e4b661748a6114821094a70000b40b12614172bc10abc450a1395642387bf4229163b196c28e5ba3bb41600a10400341524010b50a2be22e5131ab,
0x144d7e94687de45b7d84507d24467ca4387c242a10400310743021156e20f56a20d5669962ca9842b397229c41750a5e44015d23e45c03c22134b105d4b010b2e52693367a41267921127800f576e0db7670c4c1b4bb2be22e46e4b663b49d63049862a49562949462449261c48e61748a6144861094a7000,
0x10f37720e27700df76e0db9702993694ad1bb4ac0074ab46e4b663b49d63049862a49562749361b48d61948c61748a61448660f4ba1094a70000b40b12615bfbc43910052070962090b072b37073d39105a00120b2c505914b05f54d56b14c57d16658f17f58417557e16a5781615701545681457c542e7d7,
0x12f58712ec00400000337351714e51514a51915052516453917e52e1745281685121447c74327c542e7c94357d544a7e94687de45b7d84507c242a10400310b4211074307bd1309962ca9822b29762a29742a097229c2bc0cc1b904750d1935e44015d03e25c43c95c23c65c03c24652930090b179211277e,
0x11074302be22e41600a97229c2bd4c34154c12114be5c03c2bc439140d4f540b4f47a412676e0db7670c45be3bc41323f41123e40f23d46e4b64194b5c712a763049862a49562449261c48e61748a6114821094a70000b40b126191b1b50083671c735f1a63651b53611a83631a38953238732f2881308875,
0x17a41267740e376e0db76d0d67670c446e4b661c48e61748a6144861094a70000b10b42613bc28e5ba3b096d4229162397be13956435005f54d58317257315a56713f56b14c58417557e16a5781615701547dd41b7cd1717c141d7c542e7de45b7d84507d24467ca4382134b110400310b2e5568242c1b4c2,
0x134973938a72936c71934e00021258a20821056a05b57a5681a119d3691a135f4ca3614cb000008bc41b386f2a61aa36019d8772f83691a135f4c96c802b000008bc486f00351a1b13c21532bc22e51a2a32bf2e546a1677cb43b10a00310542b1074309712989782a697229c5bf3bd5c63cd5c03c291b1b5,
0x191d15342f1060037c414c10b2e561748a1094a70007a556b0b47662bf10409422e2bd1682bf1457d84507c242a62a49561448600010552856806300521106320f06220d06120b06020905f20705e00021250c71108700520f08820d08700021221020a20871f20634e00520706f20f0ac20d09420b079717,
0x143010600310b4257e717d7911107bf1362bc22e53732150f2da2bf0948931c486b1991050637a412936019d52930b54a1d335f4c96d703d1b00047670c71b501b1b32a650d1931b90473694ad1bb4ac6c02e386e2e446e4b60b34c863849c61748a6114821094a7000bc400856b5130031b62670b452e568,
0x17c14277bf42326933646e4b626b4b40b34c863049862149061948c61748a6144866134846114820005d52bd0b42662be56810756b0dd24791d3c341652a0b00022690dd0b53c40af3e576f0dc7830f80b34c8000c1a50c5b851446c2be2675d55285c056b4250020af3fe0b13c35e22c95c129c994467973,
0x136019d35f4c91b00041b701c1b32a66c02e386e2e45121447c242c9712982650f725d0f62610db5bf3b97823e576f3c10ae0020b13c300200091b24291c24700519f41652ac1b4bb3694ad1bb4ac0074ab1b904751f15c51714e46d29b5c129c51113d50f1371b5195bc54c300900e7cf4417c7433973430,
0x198344c9774379754342610db10600376f3c11053140ae0022693360b13c346e4b626b4b40b34c863749b62749361b48d61948c1094a700010a0b493d91d5c091f26692192d1d90093bf1d93bd1d83bb1d73b91d60003b43c03b650c8bf32100626310025f0fe7883f05da2c198c45d7df17452f31788b1bb,
0x145b7c242a1040031b90471bb4ac10b45310744c0072d81b5195009476bc54c37d816997429e9762a19822b163049862a49562749361b48d61948c6144861094a700050c56b56d46d5292bd56f57b0db00626510d2630f425f0e125d0de78f3fb77f3e17733c87713c55e12c85d12b25c52a25c32a0993465,
0x15191505141491b5195009476bc54c363049862a49561c48e6144860001052bd7c87c51a50083671a53651a43694ad8702ed35f4c96c301e000bc40083601b13620055153070041b703b1b30291b10236d33076c72f46c52f100400000337352516451915051714e52e1745121447d544a7c94357c74327de,
0x156b07a00521107c20f07b20d07a00021220620820a5147191a40093bf1ef3bb1ed0003c03bc3b43b83b65148c73070458762fa35f4cf6c902e1b60041b13073631a93611a81b30298752f56c72f400400000337352e17452816851a1525121441b90473694ad1bb4ac0074ab7de45b7d84507ca4387c242a,
0x142f46e4b64194b50b34c8c712a764c4a563049861948c61748a6114821094a70008c750f56d5a15175655855147c529f52941524846b29d91f3c797529f0b031446e4b60005c23be210105268bc42bc26651734d00520953120753005e0012134b105d4b005934d20b079000c1a20e20c2103b63b471805a,
0x15050ae0020b53c40b13af7700e076f0dc7680cf41350441150340f50240d50140b50026634d2690b75c32a05bb28e5c129c5da2c197543296d42297342e98c45c10400310b47d2114ec7be1397fa1907c614fbc54a8c1b4af3b80092be22e0072ee3c11f03bf1ef3bd1ee3bb1ed3b71eb3b51ea2bd149107,
0x14ad1bb4ac2114ec8fc22b8d62048ca1f48c81f10092ef1b50203631a3bc54a8c1b4af3b800920f06920d0686c32eb8712ec0072ee3c11f03bf1ef3bd1ee3bb1ed3b71eb3b51ea7320a171907771206546e4b60b34c863049861b48d61748a6114821094a70002075140058c756b0dc24941600a91f3c5415,
0x10b75c52a25bb28e5da2c197743596d42298c45c10400310743646d0db7be1377c81502bc22e52830d5182f52bf14c10b4318841b88741a87c529f3600085162f150e2db35f4c936554f3675526c40236bc01258437f56433d57a36d56e35956c3545a03a41b000405a07a50d1931b75571b35541b955a369,
0x13b99363f191f3c54155050ae0020b13c60b53ea05d4b02114ec2134f08e12108c81f17700e07820f941350441150340f50240d50140b5004194b50b34c8c712a7000c1a5175bf50f3b95295d55cf2675c75db5ba5c230d0020af3ae0b55387680cf2663140b13ca41524591623992024b91c24741652a269,
0x152a46d29e4172492bf14c56a34f56c354000c1a8c797405b26891e7c48c929f52a41723946d28c56434071306720a0052bf1332134b120953120753056233b000c1a7103b420e20c96c3b62687bc21091605f1ed00105b35405f54d05937d56d24957024d57825756824258426941600a9223cc92a3de91a,
0x12cc5be2981b00043b83073c11f03bd1ee3b71eb3b51ea1b5195009476bc54c37de45b9864517d845098c45c98044797843999c46e97042b5c32a05162f11bb0281b90271b70261b302446e4b626b4b46404a063049862a49562449262149061c48e6144866114820007c49745141050052682bd6c58c729e,
0x100105f1ed2630ea25d0e905b29f9173b07793d591f3c72613bc0b03140b510326730d5cb2aa5bb28e97d44096d4227ce15c7be13751e2ff50e2db7bd13071108705d4b06cc0346bc0122114ec20f4e820d4e42134f08f12208e12108d52028c81f150d193c1b4bb5d42b75281685da2c15ce2af5c62a55ea,
0x13471b904750d1931bb4ac0074ab91f3c7c1b4c28ea21b8ca1f48c81f18c51e41b5195009476bc54c35c32a046e4b663b49d63049861b48d61448660f4ba1094a70008c70b14173b920a0592682bd9743e000625f1182650f279840b77c3e094727692b25741652a46d2c02bf17557936959539658537d058,
0x10231b304d6c529e6e73220040001b755851514a0033733bf1e87c51a553917e52e1745121445280637c94357e94687de45b7c242a1040031074379962ca9762a25e44025c43ca94027292024b58e39056e35773c0b071c08120800520707d10b42171b3527bd13056d24920d4e420f4e82114ec2134b1569,
0x10033733bf1e851714e52e1745121445280637c74327de45b7c242a10400310b4217bd13020d4e420f4e82114ec2134b15693471074341b904750d1933694ad1bb4ac0074abc1b4c28c51e49743e01b5195009476bc54c363049861948c61448660f4ba1094a70008c70b14172bd26820a0593b921b0041b1,
0x171d35771b35256f15156d14f7c94367c743310600310545b10b4217df1757bd13263049861b48d61948c60f4ba1094a700021258456220c20e21020a0592bf8c98cb5550052095552075541b20041b701c6c01ab36600886f19d3651bd3611bb88a3196dd0253631a735f1a61b10238732f26c52f1004000,
0x148661348461148260f4ba1094a70008c42105675654170b12bd56320b11e40f5ec41079b11e0b433626821b2bc22e94927b2bf55559739858537d56333805800120b4e120d4e420f4e82114ec2134b105d4b0c1b4c28f32228e12108ca1f48c81f18bf1d60000b105e41705a8c73b93e000520908120707d,
0x157027b0041b10121b30156bd2db6bf2df0040001b75590033733bf1e851113d50f13752e1745281685121447c14267bf4227de45b7d84507c242a10400310742810b42196c28e96e2927bd1305ba3b05bc3b61b904750d1931bb4ac0074ab91623991823b1b5195009476bc54c346e4b663049862a495614,
0x171506c71306710b42156233b20a0057bd13071108720953120753050d1933b71de3b51da009476bc54c32134b12114ec20d4e420f4e88c51e48c31df8c11db2bc22e46e4b660f4ba1094a7000c1a0b13b92be05f1d60b726852a5da2c146d2a498c45c97843946e4b663049861c48e000c1a2be416105585,
0x17fa47b9a847c10400310741f96a28810b42156233b7bd13071108750d193009476bc54c364c4a563049862449261c48e61448660f4ba1094a700021246d2bd05f5435430b433600026905f35f0ca26852a7673a846d2885b928a96b41f10600310527b41711e58438357135f5663455643407330a371e086,
0x14ad1bb4ac52e1745281685121441b5195009476bc54c37de45b7d84507c242a0072dd63049862a4956144860002bd10536650e2882be98b4575d83ee7dc1707860fd46e4b662f4970000b12671052bd52d2ae0c121054d74f3a55842c05782ae5702a456829754a18d5a02d298c45c98044797843997042b,
0x12b75281685da2c15be298512144009476bc54c37de45b9864517d845098c45c97042b7c242a46e4b626b4b40b34c863049862a4956144866114820002682bd93693010591a0b42dd0083651bd3631bc3614cb88a3191b20046dd0251b101235f1986bd2db86b2dc0040001b73330033731b904750d193369,
0x152e17452816851214426935f7de45b7d84507c242a63049862a4956144860004142112bd10541705f2d228e96d4225ba3af7be1377680cf50e2883671ba88931252d2ae26600625f0fe2630d72650f725d0f67883f376c3bd7823e92613bc0040000b00020033730af3b91b90471bb4ac0074ab52e1745d4,
0x196f4287c14277bf42396b41f7bd41e7672d693726973238346e4b626b4b40b34c864a4a463049862a49562149061948c61448661348461148260f4ba0002681074172bd26658405f0c72d62670c700026850c7670751032675380b42dd93726993126291b24258538457f37556934c7320a672c09c716075,
0x152930b86f19d35f4c96f70576d703d3611bb1b002588a3176dc31652e1747de45d98d2c15db3f10ae0020b13a991423500200056233b00519f0b53ac7110871b90473694ad1bb4ac0074ab51f15c51714e5bd29251113d50f1375b928a50d1312130a720d0a420b0a32090a2bc54c300900e7cf4417c7433,
0x10957390ad00010a5145c05165185244170b421153426605f0a734571506e56723b2100059193b420706f20f0bb76a0d071734c74d3a125e0062630d72610d656824259e2812650f725d0f676c3b891a3b99504177823e55be2985f42d15d42b797042c9a647a9864527c31447f918a7d91685132e454932f,
0x157f37557936a1b5195bc54c300900e7cf4417c74337c14277bf4237bd41e7420b472c09a72609246e4b66404a062a49562449262149061948c61348461148260f4ba0004170af10720d2bd05f36e1d991c24791e24992024b92c25993c26e56a35156c35556e35a57a36e58a38d71907c71b08071d083729,
0x160f4ba0002be0b42664172101070af20905f32a0041b73331b30541b103d3671b36ec32a6d630b87e30453e1835281685221607ee46f7d84527d244899d2cc9872b79812af0020005eb4095d53e65cf3de00519f94727693126292b2571b90471bb4ac0074ab51f15c51714e51113d50f13750d131595397,
0x100519f9872b75bf3b91b75581b90471bb4ac0072d83bf1f55d50dd91b2421b5195bc54c351f15c51915051714e51113d50f13750d1318ca1f356a35156934c2bc22e00900e7cf4417c94367c74337c14277bf4237bd41e3b653171907871607046e4b662a49562149061b48d61948c614486613484611482,
0x146d5437bd1302134b11b904750d193c1b4bb1bb4ac0074ab1b5195009476bc54c32bc22e1053140ae00246e4b60b34c863849c62a49562149061948c61748a61348461148260f4ba1094a70002be2680b405f2100b02660dd0041b32a61b103d86e2e46d630b5121445281687c242c0020007d8452971298,
0x153617d5281687e64677d84529952c99872b71b75595e33ff5d53e63bf1ef93f26f9312628c61ec58d38f57f3753b853273a0af72c09920a00500200020f0a52070a100519f73338451f15c51714e51514a51113d50f1375840c720932a7cf4417c74337c542f7c14277bf42320d36e10600341652a10b421,
0x10005d83ef5ba3b00033739342649162391b90471bb4ac0074ab52e17452816851214458237b564340009476bc54c37de45b7d84507c242a73109f71306846e4b663049862f49762a4956144866114820002bd0b110541720d05f20a20a3be2298db207000c1a5293b50c70041b304c1b103d6e43206d630b,
0x11b90471bb4ac0074ab52e17452816851214457436556c355566345564340009476bc54c37de45b7d84507c242a72308c71b07f71506d71306946e4b663049862a49562149061948c6144866134846114820002bd0b110541720f05f0681ba88931236628852d17050f1377dd4577bf42298a2be96c28e004,
0x11685121443b91d62bc22ec1b4c27de45b7d84507c242a46e4b663049862f49762a4956144866114820000b12101054172be05f07f19f51f15c51714e51113d50f1377cf4407c74327c14267bf42297c2aa9742a096e29296c28e0040005ca3d65c23c75bc3b65ba3b000337392625191e24991823b916239,
0x163049862449261c48e6144860001050b44172102be05f0681ba88931236628852d17050f1377dd4577bf42298a2be96c28e5d83ef5ba3b093426491623958237b56434073109e7130660040002080050033732075301b90471bb4ac0074ab3b50c720b53220f06820d20a009476bc54c32134b152e174528,
0x17c14277bf4233b853273a0af72c09946e4b663849c62a49562149061948c61748a6134846114820002bd0af41710721020b05f07f54d58426957825756824257024d9363f192a3de91a3b99223cc2134b10ae0025da2c15ce2af5c62a55be298c1b4c20b107f98c45c98044797843997042b46e4b60b34c8,
0x12bd2104170b410726720905f5590041b304c1b103d6e43206d630b53617d5281687e64677d84529952c99872b70020001b75595e33ff5d53e600519f3bf1ef93f26f9312621b90471bb4ac0074ab51f15c51714e51514a51113d50f1378c61ec58d38f57f3751b5195bc54c300900e7cf4417c74337c542f,
0x119f3bf1e193126291c24791b24291423551f15c51714e51113d50f1375b928a1b90471bb4ac0074ab8c21de57f37556a35156934c56233b00900e7cf4417c74337c14277bf42396b41fbc54c03b653172c09871907871607071105f46e4b60b34c862a49562149061948c61448661348461148260f4ba000,
0x10074ab51f15c51714e51113d50f13759f3a1585384bc54c300900e7cf4417c74337c14277bf42374c0bb7320a546e4b664a4a463049862149061948c6134846114820002bd0af10741720f05f24715352f3735281685121447d84527c242c9872b79712985d53e65bf3b90ae0020020001b75580b13a9005,
0x110506891423541652a10b42156233b46d5437bd1307110872134b150d193c1b4bb009476bc54c32bc22e46e4b60b34c861148260f4ba1094a70002be26805f0b42100a50571b00256f632f6dc31654818a52e1747f847a7de45d9a72d198d2c10020005f54175db3f100519f9512819372691b90471bb4ac,
0x17c542f96b41fbc54c046e4b662a49561748a60f4ba0002be52846c26756b10753700625f53425d53326753826153526353626553726b4b400041041240c40e40a2680b54145591dc3be2298c01da3b453020600520955920b07f20f24720d36e2660dd0ae0020b13a950f1375b928a7bf42396b41f106003,
0x156233b46d5437bd1307110872134b11b904750d193c1b4bb1bb4ac0074ab009476bc54c32bc22e46e4b60b34c863749b63049862749362149061b48d61948c61748a61348461148260f4ba1094a70002682be05f4252b79864525d54257d91685c129c51514a5b928a50d193c1b4bb2bc22e00900e973430,
0x10b13a953517b52516451f15c51915051714e5c129c51514a51113d50f1375b928a7e54647d544b7cf4417c94367c74339734307c542f7c14277bf42396b41f20753020b5321060032095313b54ea3b94ec1052d23b74eb2100a50b555941523441323341123240f23140d23040b22f91423541652a10b421,
0x17c94367c74337c14277bf4237bd41e62349162149061b48d61948c61348461148260f4ba0005292bd1074ea0093c14b23bf4ef3b74eb3b94ec3bd4ee3b54ea3bb4ed000c1a05e21129c2c15db3f098c45d7891027df17452f3166dd0251b103d6d630b52853700200056a3510ae0022660a700519f7191a4,
0x14a162a49562149061f48f0000b405e2bd2673bb1071b70083651b23631a987d3018752f33614cb6ce0366c60291b20041b73331b103d3671b935f1b76d630b88430c00200000519f1b90473694ad1bb4ac0074ab52115e51f15c51915051714e51113d50f13750d1311b5195bc54c300900e7d14447cf441,
0x13d69253d30b00020af3e55d42b720f4e92114ed20d4e52134b105d4b098645241600ac1b4bb7d91687830f85ed2cd5f12cf5cb2aa5c92a98f62258f22238d01fd8ce1fc41550541350441150340f50240d50140b500bc54c05294ea99f4729a347597d44297b43e46e4b64194b50b34c8c712a76474a2643,
0x150e2883671ba8893120040000033731b90471bb4ac52e174528168512144007313009476bc54c07de45b7d84507c242a52d2ae46e4b663049862a4956144866114820002671050b12bd24f00520b0b820708a2090b574939c72336274539905800105b36159b27f59727c57525157324f94d41394940e927,
0x14b041600a1b904750d193c1b4bb1bb4ac0074ab1b51950094768e921a8cd1f88c51e51071b741550541350441150340f50240d50140b500bc54c046e4b64194b50b34c8c712a763849c63049862a49561c48e61448661148260f4ba1094a70000b405e2bd2673be3bb2ae28e96d4225ba3af7be1377680cf,
0x135e73a38e71634a05a00105914b58c26f57024d58426956824257e26200400093e3ff9223cc9363f191a3b99303e60033730ae00252e1745d42b75281685da2c15e22c95c62a55be2985121440b124f7de45b9864517d845098c45c99446697843997042b7c242a10400310b4217bd1302114ed2134b105d,
0x12607892664790062650d82630d725f12225d12376c3b87a04157a24165be2985f22d05f42d197042b9a44779a647946e4b626b4b464a4a46484a36144860001052662682600af21a28e96d4225ba3ae7be1377680cf50e2db6bc0129162391b000456433d1b75571b355471206520634e2090ae20b07171e,
0x10033731b90473694ad1bb4ac0074ab5dc3f75cc3d95c43c95bc3b552e1745281685121441b5195bc54c37de45b7d84507c242a00900f78a10577a0ec7720e176a0d046e4b663349963049862a49562349161b48d6144866134840000b11052bd25f1230062650f725d0f626310025f0fe26b4b4000268783,
0x10e746e4b663f49f63049862a49562749362349162149061f48f6144860000b11052bd26300f4c935e0081b00043671c11b70373651b23631a936119b1b301588d31d6cf30287d3038752f586d2e06bf2df53117852115e51915051113d7e145f7d14437c94357c142600400098e2c497e2ad9762a296e292,
0x13008792fc53d18152516452115e51f15c51d1587ed46b7d544a7d14437cf4407cd43c00400099a2cb9822b297e2ad97c2aa97a2a90033731b90473694ad1bb4ac0074ab5e84055d03e25cc3d95ca3d55c83d252e174528168512144bc54c37de45b7d84507c242a0090b679611577e0f477a0ed7780ea776,
0x1bc54bfc1b4c205d37a9864517c242a3691bf3651bd3631bc3611bb6de0496ce0366c602946e4b626b4b463349962a4956234916144860002682be3bf4170b156e58210588b1b33e035905a3e08ca1f48c61ec00005e4170b156e3b90b60083671c93631b43611b135f1af3651ad89932888130887d30387b,
0x120b08220908178b3f79293da73137771d3575dd2c45cd2ad05800198f45f97f44305b3598de20d7e01787d015e8d22018ca1f652c31253031c5203025182f42613bc0040008881ba0b51030032e436600886f2a621129c26724f25f12326300f51214435f4ca0074ab2134b15d42b700952d05f4252bc22e,
0x10040006dd0250033731b904752e17452816851a1525121441b51950094763694ad1bb4ac0074ab2bc22ebc54bf7de45b7d84507ca4387c242a63049862a49561c48e6144860002682be3bf4170b156e5821051b037a37157e26272d0979303e92060057830f620d08f25c00672536626510657725520f0a0,
0x130e50e2db2613bc0040000b510335f4c900330b26724f25f12326300f5281680094763694ad0074ab6d703d6bc0122bc22ebc54bf1b037a7d845046e4b626b4b463f49f63749b63349962a4956114820002682be3bf4170b110558256e3e00458762fa35f4cf6c902e1b60041b33e03631bc3611bb88a319,
0x162f49762a49561f48f61948c61348461148260f4ba0002680b13bf4172be10737a0083651c83631c23611c089932889131f88d31d53d18153517b5311787ed46b7e54637e145f99a2cb9922c898e2c45e84055e03fc5dc3f779611678e10d78a10626400625d0cb7693af5bb28e96d4223671b97be137884,
0x193d3fd7873ee7773d291f3c776b3b57693af0b53ac76707521129c5294ea2134b105d4b05ed2cd5e92cb5e12c85d92be5c92a95c32a05bd2925bb28e5b928a50d13105f4252bc22ec1b4c299f47299b46d99346598b45997b43e97543496f42896d42496b41f7bd41e46e4b626b4b46434a163f49f63749b,
0x163049862f49762a4956144866114820003bf05e2bd0b11054175830b500520707d2090b520b0ab20f0b320d0b271b35374539a73938a74139405a00105937257e2629303e97830f85d42b726600698645259727c59327558b26e2650fb2630e756d24925f0d025d0cb2613bc7d91688db20994940e945406,
0x161148260f4ba1094a70002684173bf2be0b120c3b05bb28e91623996d42256433e7be1378c01dd05a00150e2880593763671ba8df20c88931252d1700040007dd45700337398a2be1b90471bb4ac0074ab05d4b052e1745281685121445d83ef009476bc54bfc1b4c27de45b7d84507c242a93426446e4b6,
0x188931252d20d8df37905a0010593568cb1f55191507c94359762a25c43ca00400092024b00337356e3e052e1745281685121445830b57de45b7d84507c242a10400310b4217bd13050d1931b90470094761bb4ac0074ab05d4b010737a05f4252bc22ebc54bfc1b4c246e4b663049862a49561b48d614486,
0x14a563049862a4956144866114820002682be3bf4171053ed3ed9342645d92be58237998b4578de20d7dc1707860fd46e4b662f4970002bd0af41710505b2673bf52d37a2399173ae56433e7680cf8c01dd00050f4172673bf05b5ba0af0b53b05bb28e91623996d42256433e7be1378c01dd50e2883671ba,
0x12429303e69363f191a3b90040000ae0020033730b541c1b90477a412926631421129c0094761bb4ac0074ab2134b105d4b052e1745d42b75281685da2c15be29851214454a18d5f62d30b120c05f4252bc22ebc54bfc1b4c27de45b9864517d845098c45c97042b7c242a7fa47b9a847c46e4b60b34c864c,
0x160f4ba1094a70002be2683bf4174794792610ff0002662687897830484c91b000435e0081b94db1bb0481b70461b30443691bf3651bd3631bc3611bb1b5195009476bc54c36dc31688a31700052f0032bd36637a42296c28e7be1375ba0b550e2883671ba88931252d37a05a00105914b57e262584269568,
0x15bd29251113d50f1375b928a5294ea7cf4417c743396f4287c14277bf42396b41f10600310b4217670757bd13050d1931b904721129c0094761bb4ac0074ab2134b105d4b00b120c05f4252bc22ebc54bf1053edc1b4c246e4b626b4b40b34c863049862a49562149061c48e61948c614486613484611482,
0x15c62a55be29897843a97042c8cd1fa7cb1528c51e77c314451b2f75132e45843808771ac86f1a08e021336637a52e1747de45d20709798d2c172c3745db3f005a0017890480593722670f82650f725d0f657e2627823e59303e65d42b70020000ae00298645200519f0b53ac7d91688db20951f15c51714e,
0x149061c48e61b48d61948c6144866134846114821094a70002685d52bd2602665280af20c0093b91f43bb2003bd2153b72148cb3598d33688e33870003c056656e05b3b43be5865763ed23b5661019193b420834e20b07176a0d071e35e71634a25e00657024d5682422630d72610d69223cc91a3b976c3b8,
0x14419774377c743396f4287c14277bf42398d2c11060033c14b22134b105d4b05db3f041526041325f40b25b10b53f0b53ea2650f725d0f61b9047c1b4bb1bb4ac78904810521a9303e646b2b500730f7823e59862b8009476bc54c346e4b64194b526b4b4c712a764a4a4633499630498624492623491621,
0x13de9223cc91a3b976c3b89a647a5ce2af5c62a55be2987f918a98044897843a97042c54932f7d31607cb1527c31446f705752330451b2f75132e41b002587f1b38771ac86f1a06dc31636637a00200000519f52e1745dd2c45cd2ad51f15c5c52a251714e5bd29251113d50f1377de45d98f46197f4457cf,
0x10ba3bb1f83bd2033b920271e35b71634674c39f8cc35c8d436905800105b3ed3b522921129c3bf47905f4252bf18c56824257024d57825759e28158726b57725556f24b56723b41600a9393f69293d89213c89193b440d4f378a10577a0ec7720e176a0d025e00695041741123e40f23d2630d75f42d192a,
0x10002bf4165682085d505e0af5851073cc00a41550541150340f50240d5014194b5c712a700040a4122674160b491b38c00520f09b20709720d0a420b0a372c37173237c05800105b1a12134b120910156935005d38c21129c000c1a56658256a57257a57f58505e58a5643f64de3b600920834e20b071207,
0x126933605b1a197042c21129c3c14b22134b141325f40b25b0b53ea2650f725d0f65cd2ad5c52a25bd29256b14c57b16558b17c7c3145c1b4c59303e67823e500900e7e54647d544b97f4459774377c542f96f42805d34b46e4b64194b526b4b4c712a763749b62749362349161b48d61748a614486613484,
0x18c53481b90473694ad1bb4ac0074ab3b54dc71606f51924a52125451123a528260512240bc54c120600541400a9293d89213c89193b420f56940d4f377a0ec7720e176a0d025e00620d0a420b0a33bb2113b92103b720f26738c41123e40f23d2630d72610d673237c8e037d91a3b976c3b80580015be298,
0x121a7a44567672d62610d1bc54c126950bc1b4c546e4b6c712a763049862149061948c61348461148260f4ba1094a700041676b5d526620c20e2102bf20a4155130af38c0083651b23631a936119b87d3038752f586d2e000400000330b36755335f4c96d703d1b00041b75571b35541b55563bc0093bf1e8,
0x10652060055683cc20910105f33b51123a7110879193b458417550d1931b904757515d56d14f5bd29256713f5651395631337de45d00900e7cf4417c743396f4287c14277bf4237bd41e98d2c11060033b50c75db3f010b2e55282607890480b53ea1bb4ac0074ab3c14b22134b105d4b09303e67823e5105,
0x12693360b53bf5be3ba2610d19303e641323f41123e40f23d40b4f276c0d576a0d04194b5c712a762a4951094a70004165d525f26691b0af23a00000337300519f52e21250f1dd5171f251f1fe3be0093bd1e63bb2113b92103b720f8d13628c93528c133c8c43478e037d05800105b33d72208a71a07d712,
0x146e4b64194b526b4b4c712a76474a26434a163f49f63049861f48f6144866134846114821094a70002664165d526091b0af0d500310b53f1074ea1094a700046a2bd52910445345310a0037d81691074ea2bc22e2bf38c20f56920d56520b56321156dc1b4bbbc54c151224052826041400a10521a40d4f3,
0x120f56b3b50c73c14b22134b105d4b02bd453c1b4bb3694ad1bb4ac0074ab46b296bc54c151224052826097129841400a5bf3b898d2c140d4f879e12079a11c79611576d0d75db3f02620067890487a44567672d610521a26933640b25b0b53ea2650f725d0f69303e67823e525f23a41323f41123e40f23d,
0x18e037d05800105b33d71206520600520b2c520910154127a53d27454527e20d3f905f17a94940c94540494d41156814558417550d1931b90475ed2cd5e92cb5f12cf57315a56713f5651397c242c56322d7de45d00900e99f47299b46d9a34757cd43d7c14277bf42310600310b2e556b0942be22e21156f,
0x141e46e4b6c712a76474a26404a063b49d63749b62f49762a49562749362449261f48f61748a61348461148260f4ba0004152bf10752951358532c0083611ca35f1983631cb3671c93651c889d32c86b2dc8a132e89932800400000337352e21250f1dd3be0093bd1e63bb2113b92103b720f8c133c8c4347,
0x13ac05f33b7670757110873694ad1bb4ac0074ab3b50c73c14b22134b105d4b050d1931b90475e52ca5f12cf58b17c58317257b16557315a56b14c56713f5651395b928a563133bc54c126950b93026191a241c1b4c500900e9974699a34757e54647dd4587d544b7cd43d7c542f7c14277bf42396b41f7bd,
0x12033b92028c133c8e037d8f03968d436905800159418457816105b33d7ee46f7d244871206554527e99d2cc5392719812af20600594d4115eb4089414005cf3dd20f56a79e11f79911979211277d0f020b2c520d3f92600d55683cc5d42b79864520ae0c94172627d916a26750520910157f3f621129c0b5,
0x106b20800521129c2070973c11e93bd1e63bb1e53b91e4213076c1b4bb3694ad1bb4ac1b904772c3718c4347716346000bc400856656e57620e20a3b420c57f00505e56958605932300835f1983651cc3671c73631c63611c586b2dc8a132e89532300400000337352e21250f1dd3be0093bb2113b721f3bd,
0x125e0050593802138e13803be3ed0003c056656e58652f3b405b5765841c14c91b000435e0083671c13651b21b70373631a91b502a36119b1b301588d31d87d3036cf3028752f56c72f486d2e06bf2df5312165212015191f65111e23be0098e33858d33668cb3578c33413b74de7340a872408e71c081714,
0x120800556932376707521129c50d19358717957715f56f15156713f5b928a56313321309d05f37520709726950bbc54c1c1b4c500900e7e14607d14447c94367c142796b41f7bd41e72c37146e4b626b4b4c712a763349962349161b48d61448661348460f4ba0004152bf1073b441626026220e20c20a57f,
0x10b53ac5da2c15693f976707550d19357315a5b928a56313398c45d05f383bc54c126950bc1b4c500900e7cd43d96b41f7bd41e7df17505d3827330a446e4b626b4b4c712a763049861f48f61448660f4ba00020d5844152bf10709d3b876d0d85be2982640060ae0c997042c26750525d55f7c31450b53ac,
0x1c1b4c500900e7e14607d14447c94367c542f7c142796b41f2bd4ea91a24158532c46e4b626b4b4c712a763349963049862a49562349161b48d61748a61448661348460f4ba0004152bf1075295133830062650d825d5642631002610ff25f0fe76c3b84170107883f05be2980ae0c997042c2675057c3145,
0x10580010040009872b705b1c10033735d50d552e2684172692631002610ff25f0fe9363f17883f00ae0c926750505f33b5da2c10b53ac71108798c45d1bb4ac0074ab7670753b50c73c14b22134b150d1931b904758717957715f56f15156b14c56713f5b928a56322d20d09d7df17505d382bc54c126950b,
0x135f4c91b00041b55561b35541b75572060052094de3b600921307620f0733c11e93bd1e63bb1e53b91e4c1b4bb3694ad1bb4ac1b90473bf1e72110747163468c4347000bc400805e3b420a20c5125690592412985bf3b897042c76d0d87c31452640065692c525d56220a38020f09b72c37157e16a7d8452,
0x10c72134b105d4b050d19358717957315a56b14c56713f5651395b928a56322d91b240bc54c126950bc1b4c500900e7e14607cd43d7c542f7c14277bf42396b41f5133832bd4ea46e4b6c712a763349961f48f61748a61448661348461148260f4ba0002bf41552910707600836554e36755136354b361549,
0x14152bf05e05910a3b45840810093bb2003b91f48d33668cb3573c14b23b74de72408e71c081000c1a05e0593b45763bc3be56e20938300520706520f0a920906b71333d73538671534205a00105924120d3f920b2c55681457c242c9712985bf3b90ae0c921129c26750505f33b0b53ac7110877670753b5,
0x137272c37157e3600ae0c92675050b53ac7670755da2c150d19357b16557715f56f1515b928a56313398c45d20d09d52907600900e7d544b7d14447c943696b41f7bd41e10600310545b21129c3c14b22134b1bc54c126950b7df175c1b4c546e4b6c712a763049862749362349161b48d60f4ba1094a7000,
0x12660c90b53ac0af3e67670755d42b750d1935b928a98645200900e96b41f1060031054507d916a57f371563337bc54c126950b72d09771105e46e4b6c712a762a49560f4ba1094a70009302bf10a41520705909d2053ba0098d736b3b94e13b74e072809320a0052093833bf2093bd20820f09b2070978da,
0x109d5052660c90b53ac0af3e67670755d42b750d1935b928a98645200900e96b41f1060037d916a10543857f3715633377cb15472d09b71106257135b20e00571f34e2134b120709dbc54c126950bc1b4c593126046e4b6c712a762a49561c48e60f4ba1094a70002082bf21020a10a41520c528059366505,
0x14b1c1b4c560f4ba00005e4152bf05906200520f06220d06120b06020905f20705e00021221071107607610600352836610509d20d0a420b0a32090a221129c2134b173237cc1b4c55840811094a70004152bf05e05910a3b435714b57e16a5681457d84507c242a62a4956144860002122bf105210585059,
0x138b56e3590b51030b03148e62178ca1f446e4b626b4b463749b61b48d00005b2bf2681052663b925c2624dc41c7a41290b4505c712a70002675f741554b4e60052134b12074dc20f4e600021020a20cc1a05e2083b53573665290c720d4e220b4df2094dd3b435710b4217bd13256333771107621129c213,
0x13745743635d42b757e16a5f62d326950bbc54c172d09772208a9864517d84509a847c93126046e4b626b4b4c712a764c4a563349962a49562349162149061b48d6134840002103c02bf52805b4151053b42071f400626510d25f0e178f3fc7733c95e12c85c52a29934639774357e417c7c81512613bc58a,
0x145f7d14437c94357c142698e2c497e2ad9762a296e2925dc3f75cc3d95c43c95bc3b578a10577a0ec7720e176a0d025e0062630ea2650f725d0f67793d57823e92613bc0b51030b03142674e654a1d350d1930093106d703d1b00045cb2aa1b75571b55561b35541b955a97d4403bf2097ce15d1bb4ac8da,
0x140577b3d97793d57773d25e92cb5cd2ad5cb2aa5c92a999b46b97f44397d44097b43c7ec1827d015f7ce15d7cc15a5923955763685743645723610b03148ee21c8d22008d01fd8ce1fc46e4b626b4b463f49f62349162149061f48f0002681052602bf05b2663bb3103ed58717957715f56f15156713f7e1,
0x13bd1e354800400036000800330b36755136354b36554e35f4c96d703d1b00045281f41b35541b55561b75572060051b90473694ad1bb4ac0074ab2094de20d4e320b4e020f4e72134b13c11e3bc54c121129cc1b4c58c21de0002bf05e3b400841510505b3be3b70e700626511625f0ec25d0e92630e7797,
0x198b45772c37471e35e71634a7ec1827e01797dc1720b03142134b157e16a57015456814559239558638758237926950b21129cc1b4c57d84507ca4387c242a8ee21d8e22158de20b8db2088cd1f98c51e646e4b626b4b4c712a763f49f63349962f49762a49561c48e6144860001052602bf05e41505b266,
0x10b41f14dc2630f425d0de77f3e27713c65d12b25c32a098344a9754327d41657c614f57a36d56c3540b03148d62048c81f146e4b662749361948c0002682bf05b1052663b921500626311525f1052650fb25d55f79740578b3f77873ee20834e5e92cb5dd2c45d92be20709720b07199b46b98f45f41741b,
0x12a246e4b60005c59762a02a046e4b60005c397429829846e4b60009715be29229246e4b60005bd96e28e28e46e4b60005bb96c28a28a46e4b60005b996a00a00a4194b500040c40a41040e4164124144b400626b4b400026026426225c26825e2664a70031094a700010a1061044c80020b34c80000b00ae,
0x15dd98e2c12c146e4b600098d5da2be2be46e4b60005d998a2ba2ba46e4b60009895d62b72b746e4b60009875d42b22b246e4b60009825d12af2af46e4b60009815ce2ad2ad46e4b60005cd97e2ac2ac46e4b600097f5cc2aa2aa46e4b60005cb97c2a92a946e4b600097a5c92a52a546e4b60009795c62a2,
0x160f4ba0007bc10b41f41f60f4ba00096b10741e41e60f4ba0001077bd2d32d346e4b60009a95f62d12d146e4b60009a75f42cf2cf46e4b60005f19a22cd2cd46e4b60005ed99e2cb2cb46e4b60005e999a2ca2ca46e4b60005e59962c82c846e4b60005e19922c72c746e4b60009935e02c42c446e4b6000,
0x161748a0001077c542d42d6144860007c310b42c42c6144860001079707c242b42b61448600010597042a42a6144860001057c242842861348400096f1074274276134840007c110742642661348400010596f7c142442461148200096d1074234236114820007bf10742242261148200010596d7bf421421,
0x148f00010597b7cd48e43b61c48e0007cb10b43a43a61c48e0001079787ca43943961c48e00010597843843861c48e0001057ca48d43761b48d00097710743643661b48d0007c910743543561b48d0001059777c948c43361948c0007c710743243261948c0001059757c748a43061748a00010797342f42f,
0x14920001079807d24474476244920001059804464466244920001057d249144562349100097f1074444446234910007d110744344362349100010597f7d144244262149000097d1074414416214900007cf10744044062149000010597d7cf43e43e61f48f00097b10743d43d61f48f0007cd10743c43c61f,
0x14970007dd10745745762f49700010598b7dd49645562c49600010598845445462c4960001057da45245262a4950001077d898645145162a49500010598645045062a4950001057d849444e6294940007d710749344c62749300098310744b44b6274930007d510744a44a6274930001059837d5448448624,
0x149d00099710746546563749b00099310746446463749b0007e510746346363749b0001059937e546146163349900098f1074604606334990007e110745f45f63349900010598f7e145d45d6304980001077de98c45c45c63049800010598c45b45b6304980001057de45945962f49700098b10745845862f,
0x14a50001059a847b47b64c4a50001057fa47a47a64a4a40001077f89a647847864a4a40001057f84a24756474a20009a31074744746474a20007f51074734736474a20001059a37f54724726434a100099f10746d46d63f49f00099b10746c46c63f49f0007ed10746b46b63f49f00010599b7ed49d46963b,
0x12a700026540f4fc4fcc712a700026540d4fb4fbc712a700040b2654fa4fac712a70000b42634114f94f9c712a700026340f4f84f8c712a700026340d4f74f7c712a700040b2634f34f3c712a700040d0b425f4f24f2c712a700040b25f4f14f1c712a70000b425d40b4a547d64c4a50007fb10b47c47c64c,
0x1cc75700002bf46b51c51ccc75700002bf46350b50bc712a7000269415505505c712a70002674150b4504504c712a7000267413503503c712a7000267411502502c712a700026740f501501c712a700026740d500500c712a700026740b4ff4ffc712a70000b44132654fe4fec712a70002654114fd4fdc71,
0x15f62d159239557a36d576368574364572361269505bc54c121129cc1b4c57de4599a847b8ee21c8e12118d62058d22008d01fd8ce1fc00010505e2bf05b4153be3bb1154a726750425d0e925f0ec2610f30b54072651162631152695057793d577b3d977f3e27974050005d05c85ca4150b15cc5e8570520,
0x12675420b40b10b01040001052680093611d350d19354b4e61b00040091042663141b75571b35541b55561b955a0b15702060055e92ca5d12af5cd2ac5cb2a95c92a520b0a32090a299b49d98344897f44297d43e97b48e7323817ec1827d41657d015f7ce15d7cc15a1bb4ac20f4e920d4e52134b1584175,
0x10093611bb4ac0074ab05a0013c14b22134b105d4b05da2be58417551f2500b53d725d0e9269505bc54c105906221129cc1b4c598c45b7de4599273d67793d50003b40b12642622bf41510505e2665ca0e70e73b600905a0013c14b205d4b0059062c1b4c50003b410505e3ba0082bf3be4153b83bc542103,
0x120600520f0a920d08f20b0825111e273538672536771d3588c334320910158717957715f56f15156713f7e145d7d14427c948c7c142498e2c152e26897e2ac9762a096e28e5dc3f79363f35cc3d95c43c95bc3b578a1057890fe77a0ec7720e176a0d03be54225e4a73bb3101b90473b92153bd1e32613bc,
0x120908e7700de7680cb00005b0b12102bf10541525d7242aa2015202538d33689283db57715f5cc2aa7d14420004150b105b77a2bf1053bf97f3d703d1b00256d630b6dc31600200000519f51724850f23791f3c79173b05c32985bb28a97548a96d4217c614f7be13956c35356433d5281f471a07d712065,
0x12ff6e331e6eb3276df31c00036853053453c51e00502e0041b32a61b702e1bb4ac1b904786e2e46c82f6000bc40081b451b1b00035130de1727dd41b5823784165687300a020e00520b07e20706571b35371333d56d14f5651397c748a7bf42197429896c28a2134b15c23c65ba3af269505c1b4c520d08f,
0x12644a72134b15c62a25be2925d42b23694ad0074ab2675042613bc0090b12630ed25f0ec40d252269505c1b4c546350b97843897042a986450bc54bf0b53dc77b3d99293da25d2aa20d08f20908e0003bf0b12102bf05b1064151057245cc04a0041bb4ac1b10341b504b1b70531b904a1b3049bc54aa6cd,
0x153121620f0a08ef3958e738b73938a8e338773137859318258b17c5871795831727ed49d7e54617e145d7dd49699a2ca9922c798e2c198a2ba52826051a24c5122405e84055e03fc5dc3f75d83ee9303e99223ce1b52e791a3bd40f4fc40b4fa79611678e10d78a1067860fb7830f77750e576d0d87690cd,
0x10b40af0cd00520d56420b5622134b1c1b4c52be22e2bd4c32114be000bc526820825d41620e2060874bebc419321007650c08700021200871113019350c130bc54c30000082bd7bd21603d6d630b1b00de00200000502e51f2509273d65cb2a997d43e7ce15d57436372208a20600553d21e53521920b0ab,
0x11750580015853f605b3ed3b50c73c14b256f15157315a57715f57b16558317258717958b17c56b14c56713f565139c1b4c505d33a2be22e52830f56322c2bd4c34154c12674c03bf4bf0064a87bd2d37bf4227c14267c542d7c94357cd43c7d14437d544a7dd4577e145f7e5463269336000bc505e57f107,
0x10ae0c976708952830fc1b4ae5b900a2bd4c32674c03bf4bf0064a805d33a96b41e7c14267c94357d14437e145f000bc505e1075624fa4b44134fe40b4fa2644a725d0872631002610ff25f0fe41726941126740f26640d2657883f09363f12093835da2be20f09b2070973bd20898c45c72c3718da3727df,
0x14c32114be8de20b8db2088cd1f98c51e6000bc505e10a05b2083bd4ae1e68c43473bc0095683cc3bb2113b92103b720f2091018e037d5841757de45c98d2be5db3f07890487823e55d42b29864510580014175417d916a05b3ed57f0cd26933656f15157715f58717956713f3b50c73c14b20b53ac2be22e,
0x13b82084164fa22c2bd4c35624fa7bd2d3000bc505e1070942151040942be22e7672d67a445656a34f2bd4c32674c08c61ec00005b2680b43b9bc535e34e20709720b07171e35e72c37471634a57015457e16a5681457ca48d7d84947c24281044c81074572134b17dc172c1b4af2be22e3c120e5823792bd,
0x14247120657e01797d015f7c013f2060055863875763685663432613bc20d4e320b4e020f4e78e22148d21ff8c21de0b51033b60092690b73b50c73c14b22134b15da2be584175c1b4c598c45b7de4592be22e52830f1044c82bd4c32674c03bf4bf2114be0064a81070943bd4ae000bc505e10a0b13ba05b,
0x10a872408e2084fa3bb3102613bc0b031405d4b01044c8c1b4c510b1672be22e7a44567672d646b4c42bd4c32674c01070943b935e000bc505e2680b458505b4162140cb7693af25c4a75bb28a2651062630ed25f0d096d42178b3f777b3d976b3b57be1395dd2c15cd2ac5bd28e56433d98f45d97f44296f,
0x14b22134b105d4b01044c8c1b4c510b1672be22e7a44567672d652830f46b4c42bd4c32674c03bf4bf2114be0064a8107094000bc505e2680b45854fa4a72651062630ed25f0d078b3f777b3d976b3b55dd2c15cd2ac5bd28e98f45d97f44296f4247e01797d015f7c013f58638657636725d55f566101734,
0x110510354a3352bd4c32674c02114be0064a81070940b44bf000bc505e2684fa4591044c87df17510b1672be22e7a44567672d646b4c42bd4c32674c01070945854fa000bc505e2680b44bf0093bd4ae3b71de2091018c334356713f7c141d4162143b935e3bb31005a0012613bc05909d0b03143b50c73c1,
0x116d9884547da4521044c82be22e10b4c00b43362bd4c32684fa10709400005ebc50e63cf7750e65c72de5711552bb12f2b912e2b712d2b512c2be22e0b43367cb43a7bc41f0002692bc10b4c000105b3a40593378fc1777110765a11905621323c14b22134b105d4b07fb47c7bc41fc1b4c510a4c82be22e,
0x14ad00005d5275273694ac0008a64bb4bbbc54fa000c1b4ad4adbc54fa0003694ac4acbc54fa0001bb4ab4abbc54fa0000074c554d5781615701545841757d24917ca48d7de4591044c856822a10722d56233b7110762134b110b545c1b4c52be22e05e0e62bd4c32114be000bc54fa3eb7840fa5d62b7580,
0x10c105c6f93321b60040020001b30fc1b11d31b541800533454b0c150d1931b904721054d74f3a50093615781615701545681455841755a018f2be42526935f7d24917ca48d7c24287de4597fa47a2134b08a64bb1bb4ab0074c5bc54fa00010505f4b24b2c1b4ad0003c14b14b1c1b4ad0002134b04b0c1b,
0x12413660085132e33654d23634d13614d035f4cf6ea0536c101c05f0c13c14b105d5273694acbc54fa00056900856620a57658659256e3b400320c1b707607621133b2134b000071129c29c05f0c1c1b4ad00021133b33b5631337111307bd2d300900e1064c810b5451054b22be42526935f2134b000005f,
0x12d37d916a0002bf10757e5bf2662600254c935e19d1b00253611bb1b904786e2e46dc31688a3173694ac1bb4abbc54fa00056900856600357656e3b420a58652f51359220c05300520706520f0a071333d73137821133b2134b000020a20c20805b58256432621e8ef3953be3ed53c32605a0018981c9059,
0x199f46d79a11b79211100040a4140af40c41241625f1070250c90af3b856313376d0d67bd2d326002500057e5bf2662bf1073171f10b14050af5415e92ca4164b499b46c79611741350341150240f50140d50040b4ff0002bf1070b457e26741453d1bb3b991b0d54175410ae0c95d42b25631339864517bd,
0x117c5931825631337bd2d396b41e7bf4227c14267c542d7c94357cd43c7cf4407d14437d544a7d74937dd4577e145f7e54637ed46b00900e21133b05f0c13c14b12134b005d527c1b4ad3694ac1bb4ab0074c5bc54fa0002bf26856910757158540c4b440f27041127894140094940c5e52c85ed2cb997465,
0x10ba72a09672208a3be0093bd1e620634e3bb2113b92103b720f8c434771e35b8e037d5122414150625d42b20580019864510b53ac3b535705b3267d916a76707520910120b2c520d3f957f3f65b900a1b904750d19356513956713f56b14c56f15157315a57515d57715f57b16557d16658317258717958b,
0x13067890482650f725d0f641325f40b2807823e59303e69504174175410ae0c92671bb53c32853431f8981c98901c33660083614cb1b20043631b61b503c1b70351b10343651b035f1af5f42cf88330a6d53096cd2ff87b3009a64780040007f918b52720651f1fe00305359f39f8d936f8d136252e21274d,
0x130b1b00de1b501b52820951a1fa6c02e33be38300200020834e5122410053232070973b520720f0733bd1f972c3718da37271e35b7163468cc35c21133b05f0c12134b0c1b4ad0074c5bc54fa00057f00856656e57620c20a5715695860592cf4b44114f940f4f82624a725f02540d23c91b0d526110b78f,
0x140d50040b4ff9864510b01f12660c95631337bd2d37d916a0af3600002bf4140b457e5db52810709811d3be38350d19356f15157715f7c94357d144300900e5633373b54dd72c09871129c05f0c1c1b4adbc54fa0002bf1073bc0595db57e20932606b71534220832600020c58220a05b56656420703d6d6,
0x188b3185171f251f1fe52f2133be5543614cb35f4ca21133b3694acbc54fa0000082078c81b38e00058d02e30041b103d1b501b1b32a61b90476d630b1b70766c02e386e2e41bb4abbc54fa00052900856656e57620a5863b459200356951320c1332629303e94164b45d42b27830f841350341150240f501,
0x158540c21133b05f0c13c14b12134b005d527c1b4ad3694ac1bb4ab0074c5bc54fa0005695712682bf1074cc19d86e1ab3614cd35f4cc6c101b3694ac0074c5bc54fa0000085131b54d019d86e1ab3614d035f4cf6c101c3694ac0074c5bc54fa0000085131b74ca0083631a73651b03671be8732f287b300,
0x14150628c434771e35b57f2cf0580010b53ac5da2be05b20776707598c45c20b2c520d3f95b900a1b904750d1937df17556513956713f56b14c56d14f56f15157315a57515d57715f58317258717959318296b41e7bf4227c14267c542d7c74327c94357cd43c7cf4407d14437dd4577e145f7ed46b00900e,
0x10005640593b83ba20750f3b43bc5700a100836154836354b36554e3b60093671b93bf1dd88430e50e2db35f4c96d703d6bc0121b00041b32e38e137e8d13628c93528c133c0040007320a172208a71a07d7120650031331b54d01b74ca2060055122412093263b50c73bd1e63bb1e53b91e420f088528098,
0x13b50881fb8cd35d3be38371e0852080052070a151a2f950e2db0040003bd1e63bb1e53b91e40032e420f0738c43475122417163466c802b6bc01221133b05f0c12134b0c1b4ad0074c5bc54fa00056900856456e57620a20c0595701b13b486e33c0093bf1dd3b71f78c133c8cd35d71e0847120653c14b1,
0x135f4c96c802b21133b05f0c12134b0c1b4ad3694ac0074c5bc54fa00057600856456e05920a20c5691b15703c21fb51a3c23be0090020003b71f70052db8cd35d6bc01250f0a171e0843c14b10074c5bc54fa0000085640593b83ba1b12073b43bc57086f4dd3572094dd21133b05f0c1c1b4ad00020c20a,
0x17c214621133b05f0c12134b005d5271bb4ab0074c5bc54fa0002682bf1045690851fb8cd35d3be38371e08505f0c1c1b4ad00056e5760593b43bc51b5702094dd0000052f90032f851b1fb8cd35d3be38371e0858761aa20800536019d2074dd3bd1e63bb1e53b91e486e33c20f0738c43473b5088716346,
0x12060052094dd51a2f90040000032e486f2a66c802c1b20041b54d01b74ca3bd1e620f0735122411b13c28c434771634605800105b2073b508820b2c520d3f956513956713f56b14c56f15157315a57715f5831721b90475714cc7bf4227c14267c542d7c94357cd43c7d14437dd45700900e1064c810b42c,
0x153d1bb41350341150240f50140d50040b4ff2663175be2925d42b297042b5cb2a95dd2c15e12c71b90479864517c314597d44198f46099346400900e7d916a3694ac1bb4ab0074c5bc54fa0002bf57e4140b456810709700520f09b20709721133b2134b000020c20a20872d42c1fb8cd35d3be55471e084,
0x120a2bf0593173bd0b01f191b2420af3b84164b476d0d941350341150240f50140d50040b4ff0004145bf0b42675125681bb0041b103d1b32a66d630b86e2e40020001b54d01b74ca00502e5280f85120d951f0eb53110753510f7823e976c3bd7793d578b3f778f3fc0b01f191b2429312620af0104164b4,
0x13f672c3718da37257e0970b53ac5be29276707597042b5b900a56513956713f56b14c56f15157315a57715f57b16558317258b17c50d1937c314541506256333796b41e7bf4227c14267c542d7c94357cd43c7d14437d544a7dd4577e546300900e3b508871129c05f0c1c1b4adbc54fa00010726856820c,
0x105920d1e80d876c3b82644a75be29225d5642631002610ff25f0fe97042b4170107883f07c31450ae0c9c1b4ad0002bf2685685625db26610720d0d64a725f0fe25d55f2650d82630d72610d67883f041701076c3b80ae0c92671bb5131e85da2be8c534898c45c3be3837160707df17520842c3bd208585,
0x107597042b7df1755b900a57515d5dd2c15e12c759318259b1881b904750d1937c314558537c41506256333796b41e7cf44098f4609934647ed46b7f547300900e3b54e23bb4e53b94e43b74e37480b97400b27330a472208b71129c05f0c13c14b1c1b4ad3694ac1bb4ab0074c5bc54fa0005682681072bf,
0x1bc54fa0002bf5684145290b426751610736200000502e00337353110753510f52e10278b3f778f3fc7883f30b01f19372690af0104164b45121bb41350341150240f50140d50040b4ff53d21e51f1fe5282092660d68da3723be0095da2be57e0973bd2265be29298c45c0b53ac8d13628ef3938f739c767,
0x15853f60af01097042b56513956713f56b14c57315a5cb2a957b1655831725dd2c158b17c5e12c75e92ca1b90474164b47c31457bf4227c14267c542d7cd43c97d4417d544a7dd45798f4607e546399346499b46c00900e57e09741350341150240f50140d50040b4ff05f0c1c1b4ad3694ac1bb4ab0074c5,
0x141e7c74327d544a7e546300900e97042b1064c87c314510b41f5690857bd13241506256333771129c05f0c13c14b1c1b4adbc54fa0001042bf26805942637352e1020020007883f300502e5da2be51f0eb53110753510f53d11798c45c7793d578b3f778f3fc7974055121bb9372697df1750b01f15be292,
0x15622631002610ff25f0fe76c3b84170107883f00ae0c92673625171f25282095da2be3be00998c45c3bd2187df1753bb2058da3728e738958537c8d736b8c935257e0973b94e13b54df3b74e07380ab7330a372809371a07e0b53ac76707520a3175b900a56d14f57b16558b17c50d1935be29220d1e896b,
0x13367f54739a34740002692bf10742d1a156b14c57b16558b17c7c542d7d544a7e54631064c810b1f220907020706f71734905a00156908505942621133b05f0c12134b005d5270001042bf26819000520f0c020d0bf20b0be74f3a35a11907fb47c21133b2134b00002bf05b20820610b1f24a72650d825d,
0x108996b41e5631d51064c88bf4c010b41f50d1317bd2160094762bc22e2675382bf4734155050b433600026910433900105b33905933771129c05f0c105d5270008be5631d53213b71d53b51d43c14b100050c8bf4c053f2bc4c010a4c810742d26819046b51c0002bf10447312179e41459b1885f12cd0b4,
0x141f46c52a7bd21600947641726e2bc22e93d0892693392bf473c1b4ad00058b10410b20c2670f826110b7823e578f3fb5d42b20ae1f19864510b53ac0b13fd7d91685b900a5e12c75294ea96b41e9934641064c876707510b41f50d1317bd2160094762bc22e2693392bf47300093d1040893ac5b900a767,
0x12a851f15c5772ab57b2b15832bd5311785872c353517b53d1815294ea96d42396f42797342f97743697b43d7cf44097f44498344b98b4587e145f98f4607e54637ed46b1064c810b41f7bd2160094762bc22e58b10b2bf47305f0c105d527c1b4ad3694ac0074c500010405946d4644641064c89922c610b,
0x14ad3694ac0074c500010405991a3bb1e60093bd1e63bb1e53b91e43c14b10003b43be8c53b642f2cf20d3f920b2c55702a456829797843997042b7cb1527c314451b2f75132e48771ac86f1a036637a52e1747de45c98d2c05853f657e2b600200098645100502e7d916856528c56729056b29b56f2a1573,
0x11447de45c7c242b98d2be9712925db3f15bf3b90ae0c92672ae0020000b53ac00502e5b900a51f15c53117853517b53d18196b41e7cf4407e145f7e54637ed46b1064c876707510b41f50d1317bd2160094769372693bf4792bc22e41652a58537d2693392bf47346d4645633378e121171129c05f0c1c1b,
0x102e3b80095b900a51f15c53117853517b53d1813bb1e696b41e7cf4407e145f7e54637ed46b91b2421064c856934776707510b41f8c542f50d1317bd2160094763bf4792bc22e41652a2693392bf47346d46405f0c13c14b1c1b4ad3694ac0074c50001040593b43b63bc42b1a036637a86e2e452e174512,
0x17d91685b900a5294ea96b41e5631d51064c87670758bf4c010b41f50d1317bd2160094762bc22e2693392bf4730009301041e61b336637a87e30452e1745221607de45c7d244798d2be9812ad5db3f15cf3de0ae1f193726992b2570b121b58537d57936900200020b4e18e12108d52028c61ec0b53ac005,
0x11b358b10b2693392bf47305f0c13c14b105d5270004173b43b610446442b3bd2083b73043b52298da37272c3713bf47957e26241652a9301e62693392bf47346d464c1b4ad0000591041b342c2094de20d4e320b4e005f0c1c1b4ad00072d3b73043e97830f80b01f12660c90af3e65d42b29864510b53ac,
0x12bc22e0591b358b10b2bf47305f0c105d52700046d1042590f377f3e126020c0ae0c95d42b22672ae92c2599864510b53ac57a36d7d91685b900a5d12af8d62055294ea96b41e98344b3ba0095631d51064c83bd2183b92177670758bf4c010b41f8e738b50d1317bd21600947605a0013bf4792bc22e059,
0x127c92024b76707510b41f59639b56e35950d1317bd21600947641652a05a0012bc22e46d2590591b32693392bf4738f22218ca1f305f0c105d527c1b4ad0003b710410b0b920c20774939d56528c5672905832bd59b2ce96d42396f42798b4589a34741064c820b0ab10b41f73938a7bd21600947605a001,
0x11f300097848d48d1041f30007ca42a42a1041f30009704284281041f30007c23392293bf4793b446441652a3b710b46d2592693392bf473c1b4ad0001041f320c2610e22670f87733c87823e55d42b20ae1f19864510b53ac0b140e7d91685b900a5c52a05ed2cb5294ea96b41e97743699f46d1064c8948,
0x12b29864940005d44382ad9804380005ce48d2a297848d0005c62922929704280005be47c47c7fa4a200010b47b47b1041f30009a847a47a1041f30007fa4a24a21041f30007f845b45b1041f300098c4594591041f30007de4504501041f30009864944941041f30007d84464461041f3000980438438104,
0x101536119b6bf2df86d2e00040000033731b74ca52e17452816851214426300f1b519525f12351113d2bc22e2bf13f7c142496e28e5bc3b62613bc1b90470b03140093617de4507d84467c23391041f33694ac1bb4ab0074c5bc54fa0002682660b456791947a2d19a847a0005f62be2be98c4590005da2b2,
0x11f30002672bd9930af3b313d5100d27c142476a3b396e28e1041f30002672bd5bd0af3b60083651c83631c289932889131f53d18153517b7ed49d7e546199a2ca9922c75e84055e03fc79611678e10d2644a725d0cb7693af5bb28a96d4213671b97be13788430e50e2db35f4c96d703d6bc0121b00041b3,
0x13b60ae1f10b124f00400026647a0033731b74ca1b904791823b52e1745121441b51950094765da2b25d44385ce48d5c62925be47c7de4507c23391041f321133b05f0c13c14b12134b0c1b4ad3694ac1bb4ab0074c5bc54fa00041705b2685293b43b65670b42bd10e10e78e3fa53517b5e02c47e5461104,
0x133d3bc0095652393b930d9173ae5c32985bb28a97548a96d4213671b97c614e7be1377680cf20f07320d07220b07188430e5162f150e2db71634a35f4c96d703d6c40236bc0128c542f3bb2ae1b00043bf4791b301536119b2bf13f6bf2df86d2e07c113c5110d35e12c756824276b3b49933b391a3b95bd,
0x17c233921133b3c14b12134b0bc54fa00041705b3b43b62670af1b12bf0053653d844297e2ac7d015f5cc3d89282551041f300041777b2bf0af57714e2ac5cc3d897f44277a0ef7d015e52030387c1b23640083631c289131f92825553510f57636778f3fb72408e93c26e20800558a38b2070658e6218713,
0x13ba00920f0ac20b0ab3bd2183b92173bf21973938a8e738b21133b05f0c13c14b12134b0c1b4ad00005b58a3b43b658553556714e0093bd2083b954f8da37420600572d42c20f07320b07171634a8c542f3bf2013bb20020d08f20908e8d336872536757714e77a0ef52030356814557e16a87c1b27d8446,
0x10000033731b54d01b74ca5110d35120d976b3b476c3b85bd28e52e2d70ae1f196f4240b141d7c013f58417526647a1b90472be22e91823b0093612bd10e5be47c7de4501041f33694ac1bb4ab0074c5bc54fa00041705b2685673b43b60b45292190052090a220706a73238171434420d4e58e12118c31e0,
0x11f30002680b54172191f10b141d0af3e57c013f7830f82be22e26647a2bd16891823b5292195d44387d84461041f300041705b2685670b43b63b414e2c75e03fb99346193c26e7e417c78e10f58a14e53431f8901c23620083671b988430e35f4c93653d86d703d1b00041b301536119b6bf2df86d2e0004,
0x12397be13991e2497c614f7ce15d9262517c013f5be47c1041f31bb4ab0074c5bc54fa00041726856d5652bf57556724341d0b01f17c013f0af3e52be22e7830f82bd1685d44387d84461041f30004175282670b45670f924356806391b2405290f95130da4145387833ea76d3bf2661035d44385be47c104,
0x10c12134b0c1b4ad3694ac1bb4ab0074c5bc54fa00041705b2685673b748a00000519f00337350f0cf5170e051f0eb5110d35120d97693ae7713c57793d476b3b476c3b85280f95bb28a5c32985cb2a95bd28e52e2d70ae1f11b904726647a96d42197548a97d43e96f4240b141d0b521900936191823b916,
0x105b26856755700836154836554e36755135f4c936354b0040001b00040033731b75571b355452e1745121441b51953bf4792bc22e2bf24357436356c35356433d5280f972208a71a07d7120651b904726647a2060050b521900936191823b2094de20d4e320b4e020f4e77de4507c23391041f321133b05f,
0x13428c33431b90473bb2ae0b124f52e1745121441b51955675570b52190093613b50c73bf4792bc22e5d44385be47c7de4507c23391041f321133b05f0c13c14b12134b0c1b4ad3694ac1bb4ab0074c5bc54fa00041705b2685292672be47a0c75280f93b414e26647a0b52193b748a91823bc1b4ad000417,
0x14219162397be1391041f30004172bf7695650af1ec2ed8711a25140dc36000856a34f36554f36354c3675528c61ec35f4c96c301e3b80091b00043bd2081b35548da37420600572d42c20f07320d07220b07171634a56824257e2628c542f91a3b99303e600400020906b3b71de0ae1f10033731b74ca715,
0x18c20050cf3af5bb28a0b01f196d4210af1ec7be1395643ae5675570b52197680cf5681457c23391041f300041705b2682672bf3b450f1dd00520f07320d07220b07171634a8c542f20906b3b71de2070653bf1dd7153428c334371333d8c133e21133b2134b000005b5663b456950f5643ae28a5ba3ae96d,
0x11b103d86e2e46d630b0020000050cf1b90473b50c71b54d01b74cac1b4ad1bb4ab0074c5bc54fa00005b0082085695295138c250e1de00520f07320d07220b07171634a2075548c542f3bf1e25102df6be0151b20041b10123b71de6bd2db21133b2134b01bb4abbc54fa00005b1b82081b63b450e1b4569,
0x10d91395642387bf4219163b196c28a0b01f15ba3bb0af3b876d0d92bd1447690ce5131de2091011074cc50d19350f1dd5841755681455701548c33435675570b52190093613b50c72be47a5be47c10b47b7de4507ca42a7c23391041f305f0c105d527c1b4adbc54fa00041705b2685292674d00041b32a6,
0x11442bc22e2bf0d920906b0b03147153428c33435675570093612674d03b50c77c23391041f3c1b4ad00041705b26852956915a28a5ba3b096d4219162397be13956435056b14c57315a5831727c51597cd1717dd41b58417556814557e16a7de4507d84467c23391041f305f0c1c1b4ad0002bf0b1566417,
0x125f12352e1745121442650d82630d72bc22e20706f76c3bd20906b2613bc1b90472bf14571734991b2420b03147153425675570b521900936156915a2674d05be47c7de4507c23391041f321133b2134b01bb4ab0074c5bc54fa00041705b26852923928a5ba3b096d4219162397be1375643ae50e1de512,
0x11041f300041705b26826400520d0b220b0ab20f0a074139473938a73137859327558b26e58326494540693d3fd9353ef5e92ca5e12c75d92ba99b49d99346198b4967ec1817e417b7dc17053c32853431f52c3128981c98901c38881ba36628850f1377bf42196c28a5ba3af0040007680cb00337325c4a7,
0x13c14b10002690590c000520f0c020d0bf20b0be2090bd2070bc21133b2134b000074e26417754a18d8fd3a42bc22e5a112a2bf1757a541c5850b70b43362682645f62be5da2b27fa4a27de4503c14b100005b4170f83e57830f80ae1f12663140b10d92be22e2bd1685292395675570b52195d44387d8446,
0x14ca1b904705b0f852e1745281685121441b51950094763b52290af3f15da2b25d44385be47c7de4507d84467c23391041f305f0c13c14b105d527c1b4ad1bb4ab0074c5bc54fa0004172bd3be93617717754a18d8fd3a22bc22e5a112a2bf1757a541c5850b70b433674e2645f62be5da2b27fa4a27de450,
0x12f49a34726ce0366c60297f41871b200454432e1b10128a01cd6bd2db36628850f1377bf42196c28a5ba3af7680cb25c4a72650d876c3bd91b2425693478c542f3bd2083b73048da37272c37157e2629303e97830487883f326724f26300f25f1232613bc0b01f10b52192690c00040000580010033731b7,
0x137d73237c2690b705800158426905b0f89361773b52295da2b25d44385c62921041f305f0c13c14b105d527c1b4ad0002bd3be4170d80b820a42c74939c20d4e58f62253ba0092093833b90b657725556f24b9293da9213ca5cd2ac5c52a059b27f97f44297748c94d4137d015e7c81505f12cd520302518,
0x12bf2692690c005800105b0f805f0c105d52700041717509d5841757de4501041f321133b2134b00002bf0592694a725d0f62650e57823e926724f26300f25f1232613bc7743ce0b01f192324d0af3e657135c9312628cd1f957f3713bc00972d42c3bb2113b92103b720f20d0a420b0a32090a20b52198e0,
0x100400099a2ca9922c798e2c198a2ba0033731b74ca5e84055e03fc5dc3f75d83ee1b904752e1745281685121441b519579611678e10d78a1067860fb7de4507d84467c23391041f33694ac1bb4ab0074c5bc54fa0000b10082bd2650f74a72650f725d0f600026826226026625e7830d80d82bc22e3bf479,
0x11745281685121441b51950093612bc22e4171757de4507d84467c23391041f321133b2134b0c1b4ad1bb4ab0074c5bc54fa0002682be0b13be0494c935e0081b00043651c83631c23611c01b30493671ba89932889131f88d31d6df31c88931253d18153517b53117852d1707ed49d7e54617e145d7dd496,
0x1c1b4ad0002682be1744b441550441350341150240f50140d50040b4ff2663144171751041f30002680b00b44ca2db6bc01250f1371b00047bf4211b355496c28a2060055ba3af20955f20f56820d56420b5627680cb25c4a72613bc0040000b51030033731b74ca1b904726724f26300f25f1232650f752e,
0x120f56820d56440b4a520b5629303e925c4a77830d825f12326300f2650f726724f2613bc3be0490b04ca0b53ac5b900a96b28705a0015631d505914b7670758bf4c056829757e2b65842c050d1317bd21600936146c52a2bc22e4171755d443898c4599864949704281041f321133b05f0c12134b005d527,
0x14b005d527c1b4ad0002680b141240a3bf26555d2aa4144b405a00141155d40d55b40f55c72508d0592690b04ca2060052be1740b553320955f20f56820d56420b5624171751041f321133b05f0c12134b005d527c1b4ad00026840a41225d3bf52a4b441555e40d55b41155d40f55c20600541325f20955f,
0x10a872404a74139473938a7353865cd2ac59318258b17c58717920f56c97f3d77ed49d7e54617e145d05a00199a2ca9922c798e2c11074cc0592695681455701544144b45e84055e03fc5dc3f72be1744114fd40f4fc40d4fb79611678e10d78a10677b0ee4171757ca42a7c23391041f321133b05f0c1213,
0x143e72208a97c2a92060055ca0e72095614144b441126740f2663b50889363f305a00120f56920d56520b56340d4f27890fe05926925e4a72be1742613bc0b510325d52a26555d4171755da2b21041f321133b05f0c12134b005d527c1b4ad0002680b12663bf40a4122624fd00520708d20d0b220b0ab209,
0x172336357b16557715f57515d7d54487d14427cf43e20d5679822af97e2ac97c2a905a0014144b45d03e25cc3d95ca3d505926920f56b4114f940f4f840d4f777e0f477a0ed7780ea2be1740b51032624fd4171751041f321133b05f0c12134b005d527c1b4ad0002680b12663bf41240a26715d5743637cf,
0x13631a987d3018752f33614cb6ce0366c60293694acbc54fa00000851852000335e3661b34c94c91b000435e0081b502a3671ba3631a91b70371b30363651b23611b11b90476c72f48893128752f56cf30287d3033694ac1bb4abbc54fa00000852c5185200054f900520b09320908e20708a72936c725367,
0x157e16a59e18b1b90475f04135e84065dc3f85d83ef7823e976c3bd2be1740093612613bc0b510394c27d94427393826a93426393125f91b23f4171755d44385be47c7f845b7d84467c23391041f321133b05f0c12134b005d527c1b4ad3694ac1bb4ab0074c5bc54fa0002680b12663bf4134cb0083651b2,
0x17c142454522752d20d74d0ba8da37497e2ac9762a096e28e8f739e8df3793b535720600572d42c5cc3d95c43c95bc3b559b18859318258717958317220d56520b56320f56920956077a0ec7720e176a0d07f54727ed49d7e145d7dd49625e0d805a0019a22cd99a2ca98e2c198a2ba2630d7059269568145,
0x13bf0d80d87823e90b03142634f325f4f193125b5d44381041f300026826626040b4241cc3640088a132d3634ce3614cd6f20561b40041b34c91b103d3671b935f1ce6d630b1b707688430c8a43300020000054f95212015191f68d33688cb35954822857715f56f15156713f8fa3a05282097d14427c948c,
0x15ba3af2be17420f56820955f20d56420b5627680cb4171751041f321133b05f0c12134b005d527c1b4ad0002680b125d5425423bd1e33bb1153b921505a0010592692be1740093613b52291041f305f0c105d527c1b4ad0002682604152663be42442440a2672613bc0b51034134cb1041f30002680b1266,
0x10754144b450d19341350341150240f50140d50040b4ff00936126655f4171751041f3bc54fa0002680b10f74a725f1232650f726300f2bc52946b51c4154242613bc2be17400936125d5423bf0d80b51031041f321133bbc54fa0002680b126655f13956433d7bf42105a00171206596c28a059269206005,
0x15390b40f72685044171750003363362685040000b40f705c6f93321b60040020001b30fc1b11d31b541800533454b1297a541c0b44ca2663141b904750d1930b10f70093615f62be1041f38a64bb1bb4ab0074c5bc54fa0002685043aa5b83ac9152340b4504767]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P0 (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3937061000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 5 4 fn rows (by decide) unsat

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 8]] 9

end PEqualNP.Outside.L_meta_79510

theorem PEqualNP.Outside.L_meta_79510 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3937061000 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3937061000 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates o hops _ heval
  have hl := PEqualNP.Outside.L_meta_79510.lower gates.length
    ⟨⟨gates, o⟩, fun g hg => ⟨by rcases (hops g hg).1 with h | h | h <;> simp [h], (hops g hg).2⟩,
      le_refl _, heval⟩
  refine ⟨PEqualNP.Outside.L_meta_79510.wit.gates, PEqualNP.Outside.L_meta_79510.wit.output, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_79510.wit]
  · simp only [PEqualNP.Outside.L_meta_79510.wit, List.length_cons, List.length_nil]
    omega
  · decide
