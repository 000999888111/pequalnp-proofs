import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61439

open Classical

-- The LRAT checker below is copied from the merged file lean/PEqualNP/Library/LRAT/Checker.lean
namespace LRAT
noncomputable section LRATBody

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

abbrev Trie := BinaryTree (Option Nat)

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  BinaryTree.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := BinaryTree.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := BinaryTree.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := BinaryTree.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node (Trie.root t) (Trie.left t) (ih (Trie.right t) (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node (Trie.root t) (ih (Trie.left t) (Nat.div k (nat_lit 2)) o) (Trie.right t))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o (Trie.left t) (Trie.right t)) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → (Trie.get t) k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec ((Trie.get r) _) ((Trie.get l) _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, (Trie.root t) = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P (Trie.left t) := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P (Trie.right t) := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node (Trie.root t) (Trie.left t) (Trie.set fuel (Trie.right t) _ o))
      (.node (Trie.root t) (Trie.set fuel (Trie.left t) _ o) (Trie.right t)) _) (.node o (Trie.left t) (Trie.right t)) _)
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
    (Bool.rec (k ((Trie.set 64 db) (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) ((Trie.get db) x)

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
      Option.rec false (fun D => Nat.beq D (mask lits)) ((Trie.get db) (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec ((Trie.set 64 t) (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es ((Trie.set 64 t) (Nat.sub q 1) (some (mask lits)))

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
  ∀ db id mode C F P, (Trie.All (MaskSat a) db) → (mode = true → HintInv a C F P) →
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
    · -- unit literal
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
    · -- hint key
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) ((Trie.get db) x) = true at h
      cases hg : (Trie.get db) x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k ((Trie.set 64 db) (Nat.sub id 1) (some C)) 0 false 0 0 0) true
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
          change Option.rec false (fun D => Nat.beq D (mask lits)) ((Trie.get db) (Nat.sub q 1)) = true
            at he
          cases hg : (Trie.get db) (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, (Trie.All (MaskSat a) t) →
    (∀ c ∈ F, ClauseSat a c) → Trie.All (MaskSat a) (loadF F fk t)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, (Trie.All (MaskSat a) t) →
    EntriesSat a B → Trie.All (MaskSat a) (loadB B t)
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

end LRATBody
end LRAT

abbrev Cell := Fin 5 × Fin 5

-- The next four lemmas are copied from the merged file lean/PEqualNP/Outside/L_lib_3082.lean.
def stepOp {α : Type} (A : Set (Set α)) (g : Set α × Set α × Bool) : Set (Set α) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

lemma foldl_stepOp_mono_init {α : Type} (gs : List (Set α × Set α × Bool)) :
    ∀ {A B : Set (Set α)}, A ⊆ B → gs.foldl stepOp A ⊆ gs.foldl stepOp B := by
  induction gs with
  | nil => intro A B h; exact h
  | cons g gs ih =>
    intro A B h
    apply ih
    intro u hu
    rcases hu with huA | ⟨h1, h2, rfl⟩
    · exact Or.inl (h huA)
    · exact Or.inr ⟨h h1, h h2, rfl⟩

lemma foldl_stepOp_sub_self {α : Type} (gs : List (Set α × Set α × Bool)) (A : Set (Set α)) :
    A ⊆ gs.foldl stepOp A := by
  induction gs generalizing A with
  | nil => exact Set.Subset.rfl
  | cons g gs ih =>
    exact Set.Subset.trans Set.subset_union_left (ih (stepOp A g))

lemma foldl_stepOp_preserves_imp {α : Type} (p1 p2 : α) (gs : List (Set α × Set α × Bool)) :
    ∀ {A : Set (Set α)}, (∀ u ∈ A, p1 ∈ u → p2 ∈ u) →
      ∀ u ∈ gs.foldl stepOp A, p1 ∈ u → p2 ∈ u := by
  induction gs with
  | nil => intro A h; exact h
  | cons g gs ih =>
    intro A h
    apply ih
    intro u hu hp1
    rcases g with ⟨g1, g2, b⟩
    rcases hu with huA | ⟨h1, h2, rfl⟩
    · exact h u huA hp1
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union] at hp1 ⊢
        rcases hp1 with h1p | h2p
        · exact Or.inl (h g1 h1 h1p)
        · exact Or.inr (h g2 h2 h2p)
      · simp only [↓reduceIte, Set.mem_inter_iff] at hp1 ⊢
        exact ⟨h g1 h1 hp1.1, h g2 h2 hp1.2⟩

def A0 : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Lat (L : Set (Set Cell)) (u : Set Cell) : Prop :=
  ∃ gs : List (Set Cell × Set Cell × Bool), u ∈ gs.foldl stepOp L

lemma lat_base {L : Set (Set Cell)} {u : Set Cell} (h : u ∈ L) : Lat L u := ⟨[], h⟩

lemma lat_mono {L L' : Set (Set Cell)} {u : Set Cell} (h : L ⊆ L') : Lat L u → Lat L' u :=
  fun ⟨gs, hg⟩ => ⟨gs, foldl_stepOp_mono_init gs h hg⟩

lemma lat_op {L : Set (Set Cell)} {v w : Set Cell} (hv : Lat L v) (hw : Lat L w) (b : Bool) :
    Lat L (if b then v ∩ w else v ∪ w) := by
  obtain ⟨g1, h1⟩ := hv
  obtain ⟨g2, h2⟩ := hw
  refine ⟨g1 ++ g2 ++ [(v, w, b)], ?_⟩
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Or.inr ⟨foldl_stepOp_sub_self g2 _ h1,
    foldl_stepOp_mono_init g2 (foldl_stepOp_sub_self g1 L) h2, rfl⟩

lemma lat_sep {L : Set (Set Cell)} {u : Set Cell} (h : Lat L u) (p q : Cell) (hp : p ∈ u)
    (hq : q ∉ u) : ∃ v ∈ L, p ∈ v ∧ q ∉ v := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  obtain ⟨gs, hgs⟩ := h
  exact hq (foldl_stepOp_preserves_imp p q gs hne u hgs hp)

-- Karchmer-Wigderson style partitions of P x Q into leaf rectangles.
def KWP (u : Set Cell) (n : ℕ) : Prop :=
  ∀ P Q : Set Cell, P ⊆ u → (∀ q ∈ Q, q ∉ u) →
    ∃ l : List (Set Cell × Set Cell × Set Cell), l.length ≤ n ∧
      (∀ e ∈ l, e.1 ∈ A0 ∧ e.2.1 ⊆ e.1 ∧ (∀ q ∈ e.2.2, q ∉ e.1) ∧ e.2.1 ⊆ P ∧ e.2.2 ⊆ Q) ∧
      ∀ p ∈ P, ∀ q ∈ Q, l.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 1

lemma kwp_leaf {u : Set Cell} (hu : u ∈ A0) : KWP u 1 := by
  intro P Q hP hQ
  refine ⟨[(u, P, Q)], by simp, ?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨hu, hP, hQ, subset_rfl, subset_rfl⟩
  · intro p hp q hq
    simp [hp, hq]

lemma kwp_inter {v w : Set Cell} {n1 n2 : ℕ} (hv : KWP v n1) (hw : KWP w n2) :
    KWP (v ∩ w) (n1 + n2) := by
  intro P Q hP hQ
  obtain ⟨l1, hl1, he1, hc1⟩ :=
    hv P {q | q ∈ Q ∧ q ∉ v} (fun p hp => (hP hp).1) (fun q hq => hq.2)
  obtain ⟨l2, hl2, he2, hc2⟩ :=
    hw P {q | q ∈ Q ∧ q ∈ v} (fun p hp => (hP hp).2) (fun q hq hqw => hQ q hq.1 ⟨hq.2, hqw⟩)
  refine ⟨l1 ++ l2, by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨a1, a2, a3, a4, a5⟩ := he1 e h
      exact ⟨a1, a2, a3, a4, fun q hq => (a5 hq).1⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := he2 e h
      exact ⟨a1, a2, a3, a4, fun q hq => (a5 hq).1⟩
  · intro p hp q hq
    rw [List.countP_append]
    by_cases hqv : q ∈ v
    · have h1 : l1.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hd
        simp only [decide_eq_true_eq] at hd
        exact ((he1 e he).2.2.2.2 hd.2).2 hqv
      rw [h1, hc2 p hp q ⟨hq, hqv⟩]
    · have h2 : l2.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hd
        simp only [decide_eq_true_eq] at hd
        exact hqv ((he2 e he).2.2.2.2 hd.2).2
      rw [h2, hc1 p hp q ⟨hq, hqv⟩]

lemma kwp_union {v w : Set Cell} {n1 n2 : ℕ} (hv : KWP v n1) (hw : KWP w n2) :
    KWP (v ∪ w) (n1 + n2) := by
  intro P Q hP hQ
  obtain ⟨l1, hl1, he1, hc1⟩ :=
    hv {p | p ∈ P ∧ p ∈ v} Q (fun p hp => hp.2) (fun q hq hqv => hQ q hq (Or.inl hqv))
  obtain ⟨l2, hl2, he2, hc2⟩ :=
    hw {p | p ∈ P ∧ p ∉ v} Q
      (fun p hp => ((hP hp.1).resolve_left hp.2)) (fun q hq hqw => hQ q hq (Or.inr hqw))
  refine ⟨l1 ++ l2, by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨a1, a2, a3, a4, a5⟩ := he1 e h
      exact ⟨a1, a2, a3, fun p hp => (a4 hp).1, a5⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := he2 e h
      exact ⟨a1, a2, a3, fun p hp => (a4 hp).1, a5⟩
  · intro p hp q hq
    rw [List.countP_append]
    by_cases hpv : p ∈ v
    · have h2 : l2.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hd
        simp only [decide_eq_true_eq] at hd
        exact ((he2 e he).2.2.2.1 hd.1).2 hpv
      rw [h2, hc1 p ⟨hp, hpv⟩ q hq]
    · have h1 : l1.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hd
        simp only [decide_eq_true_eq] at hd
        exact hpv ((he1 e he).2.2.2.1 hd.1).2
      rw [h1, hc2 p ⟨hp, hpv⟩ q hq]

lemma kwp_op {v w : Set Cell} {n1 n2 : ℕ} (hv : KWP v n1) (hw : KWP w n2) (b : Bool) :
    KWP (if b then v ∩ w else v ∪ w) (n1 + n2) := by
  cases b
  · exact kwp_union hv hw
  · exact kwp_inter hv hw

def Good (Out : Finset (Set Cell)) (k : ℕ) : Prop :=
  (∃ L : Finset (Set Cell), (∀ u ∈ L, u ∈ A0) ∧ L.card + 1 ≤ Out.card + k ∧
      ∀ u ∈ Out, Lat ↑L u) ∨
  (∃ f : Set Cell → ℕ, ∃ Lf : Set Cell → Finset (Set Cell),
    (∀ u ∈ Out, KWP u (f u) ∧ (∀ v ∈ Lf u, v ∈ A0) ∧ (Lf u).card ≤ f u ∧ Lat ↑(Lf u) u) ∧
    Out.sum f ≤ Out.card + k)

theorem good_main (gs : List (Set Cell × Set Cell × Bool)) :
    ∀ Out : Finset (Set Cell), (∀ u ∈ Out, u ∈ gs.foldl stepOp A0) → Good Out gs.length := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro Out hOut
    right
    refine ⟨fun _ => 1, fun u => {u}, ?_, ?_⟩
    · intro u hu
      refine ⟨kwp_leaf (hOut u hu), ?_, by simp, lat_base (by simp)⟩
      intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      exact hOut _ hu
    · simp
  | append_singleton gs g ih =>
    intro Out hOut
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hOut
    rw [List.length_append, List.length_singleton]
    by_cases hcase : (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) ∈ Out ∧
        g.1 ∈ gs.foldl stepOp A0 ∧ g.2.1 ∈ gs.foldl stepOp A0 ∧
        (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) ∉ gs.foldl stepOp A0
    · obtain ⟨hwOut, hg1P, hg2P, hwnP⟩ := hcase
      generalize hw : (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) = w at hwOut hwnP
      have hOut'_P : ∀ u ∈ insert g.1 (insert g.2.1 (Out.erase w)),
          u ∈ gs.foldl stepOp A0 := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_erase] at hu
        rcases hu with rfl | rfl | ⟨hne, huOut⟩
        · exact hg1P
        · exact hg2P
        · rcases hOut u huOut with huP | ⟨_, _, heq⟩
          · exact huP
          · exact absurd (heq.trans hw) hne
      have hlat_w : ∀ L : Set (Set Cell), Lat L g.1 → Lat L g.2.1 → Lat L w := by
        intro L h1 h2
        rw [← hw]
        exact lat_op h1 h2 g.2.2
      have hm1 : g.1 ∈ insert g.1 (insert g.2.1 (Out.erase w)) := Finset.mem_insert_self _ _
      have hm2 : g.2.1 ∈ insert g.1 (insert g.2.1 (Out.erase w)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hm3 : ∀ u ∈ Out, u ≠ w → u ∈ insert g.1 (insert g.2.1 (Out.erase w)) :=
        fun u hu huw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨huw, hu⟩))
      have hce : (Out.erase w).card + 1 = Out.card := Finset.card_erase_add_one hwOut
      rcases ih _ hOut'_P with ⟨L, hLA, hLc, hLl⟩ | ⟨f, Lf, hf, hsum⟩
      · left
        refine ⟨L, hLA, ?_, ?_⟩
        · have ha := Finset.card_insert_le g.1 (insert g.2.1 (Out.erase w))
          have hb := Finset.card_insert_le g.2.1 (Out.erase w)
          omega
        · intro u hu
          by_cases huw : u = w
          · subst huw
            exact hlat_w _ (hLl _ hm1) (hLl _ hm2)
          · exact hLl u (hm3 u hu huw)
      · by_cases ht : g.1 ∉ insert g.2.1 (Out.erase w) ∧ g.2.1 ∉ Out.erase w
        · right
          refine ⟨fun u => if u = w then f g.1 + f g.2.1 else f u,
            fun u => if u = w then Lf g.1 ∪ Lf g.2.1 else Lf u, ?_, ?_⟩
          · intro u hu
            by_cases huw : u = w
            · subst huw
              simp only [ite_true]
              obtain ⟨k1, a1, c1, l1⟩ := hf g.1 hm1
              obtain ⟨k2, a2, c2, l2⟩ := hf g.2.1 hm2
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [← hw]
                exact kwp_op k1 k2 g.2.2
              · intro v hv
                rcases Finset.mem_union.1 hv with h | h
                · exact a1 v h
                · exact a2 v h
              · have := Finset.card_union_le (Lf g.1) (Lf g.2.1)
                omega
              · exact hlat_w _ (lat_mono (by simp) l1) (lat_mono (by simp) l2)
            · simp only [huw, ite_false]
              exact hf u (hm3 u hu huw)
          · have hs1 : Out.sum (fun u => if u = w then f g.1 + f g.2.1 else f u) =
                (f g.1 + f g.2.1) + (Out.erase w).sum f := by
              rw [← Finset.add_sum_erase Out _ hwOut]
              simp only [ite_true]
              congr 1
              apply Finset.sum_congr rfl
              intro u hu
              simp only [(Finset.mem_erase.1 hu).1, ite_false]
            have hs2 : (insert g.1 (insert g.2.1 (Out.erase w))).sum f =
                f g.1 + (f g.2.1 + (Out.erase w).sum f) := by
              rw [Finset.sum_insert ht.1, Finset.sum_insert ht.2]
            have hc2 : (insert g.1 (insert g.2.1 (Out.erase w))).card = Out.card + 1 := by
              rw [Finset.card_insert_of_notMem ht.1, Finset.card_insert_of_notMem ht.2]
              omega
            rw [hs1]
            omega
        · left
          refine ⟨(insert g.1 (insert g.2.1 (Out.erase w))).biUnion Lf, ?_, ?_, ?_⟩
          · intro v hv
            obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.1 hv
            exact (hf u hu).2.1 v hvu
          · have h1 := Finset.card_biUnion_le (s := insert g.1 (insert g.2.1 (Out.erase w)))
              (t := Lf)
            have h2 : (insert g.1 (insert g.2.1 (Out.erase w))).sum (fun u => (Lf u).card) ≤
                (insert g.1 (insert g.2.1 (Out.erase w))).sum f :=
              Finset.sum_le_sum (fun u hu => (hf u hu).2.2.1)
            have h3 : (insert g.1 (insert g.2.1 (Out.erase w))).card ≤ Out.card := by
              by_cases h1' : g.1 ∈ insert g.2.1 (Out.erase w)
              · rw [Finset.insert_eq_of_mem h1']
                have := Finset.card_insert_le g.2.1 (Out.erase w)
                omega
              · have h2' : g.2.1 ∈ Out.erase w := by
                  by_contra h2'
                  exact ht ⟨h1', h2'⟩
                rw [Finset.insert_eq_of_mem h2']
                have := Finset.card_insert_le g.1 (Out.erase w)
                omega
            omega
          · have hsub : ∀ u ∈ insert g.1 (insert g.2.1 (Out.erase w)),
                Lat ↑((insert g.1 (insert g.2.1 (Out.erase w))).biUnion Lf) u := by
              intro u hu
              refine lat_mono ?_ (hf u hu).2.2.2
              intro v hv
              exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨u, hu, hv⟩)
            intro u hu
            by_cases huw : u = w
            · subst huw
              exact hlat_w _ (hsub _ hm1) (hsub _ hm2)
            · exact hsub u (hm3 u hu huw)
    · have hOut_P : ∀ u ∈ Out, u ∈ gs.foldl stepOp A0 := by
        intro u hu
        rcases hOut u hu with huP | ⟨hg1, hg2, rfl⟩
        · exact huP
        · by_contra hwnP
          exact hcase ⟨hu, hg1, hg2, hwnP⟩
      rcases ih Out hOut_P with ⟨L, a, b, c⟩ | ⟨f, Lf, a, b⟩
      · left
        exact ⟨L, a, by omega, c⟩
      · right
        exact ⟨f, Lf, a, by omega⟩


def cv (k i : Nat) : Nat := 1 + 6 * k + i
def xv (p k : Nat) : Nat := 49 + 25 * k + p
def yv (q k : Nat) : Nat := 249 + 25 * k + q
def zv (p q k : Nat) : Nat := 449 + 8 * (25 * p + q) + k
def pl (v : Nat) : Nat := 2 * v
def nl (v : Nat) : Nat := 2 * v + 1
def ones : List Nat := (List.range 25).filter (fun p => Nat.testBit 19310785 p)
def zeros : List Nat := (List.range 25).filter (fun p => !Nat.testBit 19310785 p)
def lexCl (k : Nat) : List (List Nat) :=
  (List.range 6).flatMap (fun i => (List.range (2 ^ (5 - i))).map (fun sg =>
    ((List.range (5 - i)).flatMap (fun t => if Nat.testBit sg t
      then [nl (cv k (i + 1 + t)), nl (cv (k + 1) (i + 1 + t))]
      else [pl (cv k (i + 1 + t)), pl (cv (k + 1) (i + 1 + t))])) ++ [nl (cv k i), pl (cv (k + 1) i)]))
def lexF (K : Nat) : List (List Nat) := (List.range (K - 1)).flatMap lexCl
def partF1 : List (List Nat) :=
  (List.range 8).flatMap (fun k =>
    ones.flatMap (fun p => [[nl (xv p k), pl (cv k 5), pl (cv k (p / 5))],
      [nl (xv p k), nl (cv k 5), pl (cv k (p % 5))]]) ++
    zeros.flatMap (fun q => [[nl (yv q k), pl (cv k 5), nl (cv k (q / 5))],
      [nl (yv q k), nl (cv k 5), nl (cv k (q % 5))]]))
def partF2 : List (List Nat) :=
  ones.flatMap (fun p => zeros.flatMap (fun q =>
    (List.range 8).flatMap (fun k => [[nl (zv p q k), pl (xv p k)], [nl (zv p q k), pl (yv q k)]]) ++
    [(List.range 8).map (fun k => pl (zv p q k))] ++
    (List.range 8).flatMap (fun k => ((List.range 8).filter (fun k2 => k < k2)).map (fun k2 =>
      [nl (xv p k), nl (yv q k), nl (xv p k2), nl (yv q k2)]))))
def partF : List (List Nat) := partF1 ++ partF2 ++ lexF 8
def coverF1 : List (List Nat) :=
  ones.flatMap (fun p => zeros.flatMap (fun q =>
    (List.range 7).flatMap (fun k => [[nl (zv p q k), pl (cv k 5), pl (cv k (p / 5))],
      [nl (zv p q k), nl (cv k 5), pl (cv k (p % 5))],
      [nl (zv p q k), pl (cv k 5), nl (cv k (q / 5))],
      [nl (zv p q k), nl (cv k 5), nl (cv k (q % 5))]]) ++
    [(List.range 7).map (fun k => pl (zv p q k))]))
def coverF : List (List Nat) := coverF1 ++ lexF 7

def Tset : Set Cell := {p | Nat.testBit 19310785 (5 * p.1.val + p.2.val) = true}

def cyl (m : ℕ) : Set Cell :=
  {p | Nat.testBit m (if Nat.testBit m 5 then p.2.val else p.1.val) = true}

def cellOf (n : ℕ) : Cell := (⟨n / 5 % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩)

lemma cellOf_fst (p : ℕ) (hp : p < 25) : (cellOf p).1.val = p / 5 := by
  simp only [cellOf]
  omega

lemma cellOf_snd (p : ℕ) : (cellOf p).2.val = p % 5 := rfl

lemma bits_key : ∀ b0 b1 b2 b3 b4 : Bool, ∃ m, m < 32 ∧
    Nat.testBit m 0 = b0 ∧ Nat.testBit m 1 = b1 ∧ Nat.testBit m 2 = b2 ∧ Nat.testBit m 3 = b3 ∧
    Nat.testBit m 4 = b4 ∧ Nat.testBit m 5 = false ∧
    Nat.testBit (m + 32) 0 = b0 ∧ Nat.testBit (m + 32) 1 = b1 ∧ Nat.testBit (m + 32) 2 = b2 ∧
    Nat.testBit (m + 32) 3 = b3 ∧ Nat.testBit (m + 32) 4 = b4 ∧ Nat.testBit (m + 32) 5 = true := by
  intro b0 b1 b2 b3 b4
  refine ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma code_exists (u : Set Cell) (hu : u ∈ A0) : ∃ m, m < 64 ∧ u = cyl m := by
  rcases hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨m, hm, h0, h1, h2, h3, h4, h5, -⟩ := bits_key (decide ((0 : Fin 5) ∈ a))
      (decide ((1 : Fin 5) ∈ a)) (decide ((2 : Fin 5) ∈ a)) (decide ((3 : Fin 5) ∈ a))
      (decide ((4 : Fin 5) ∈ a))
    refine ⟨m, by omega, ?_⟩
    ext ⟨i, j⟩
    simp only [cyl, Set.mem_setOf_eq, h5]
    fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · obtain ⟨m, hm, -, -, -, -, -, -, h0, h1, h2, h3, h4, h5⟩ := bits_key
      (decide ((0 : Fin 5) ∈ a)) (decide ((1 : Fin 5) ∈ a)) (decide ((2 : Fin 5) ∈ a))
      (decide ((3 : Fin 5) ∈ a)) (decide ((4 : Fin 5) ∈ a))
    refine ⟨m + 32, by omega, ?_⟩
    ext ⟨i, j⟩
    simp only [cyl, Set.mem_setOf_eq, h5, ite_true]
    fin_cases j <;> simp [h0, h1, h2, h3, h4]

noncomputable def code (u : Set Cell) : ℕ :=
  if h : ∃ m, m < 64 ∧ u = cyl m then Classical.choose h else 0

lemma code_spec (u : Set Cell) (hu : u ∈ A0) : code u < 64 ∧ u = cyl (code u) := by
  have h := code_exists u hu
  simp only [code, h, dite_true]
  exact Classical.choose_spec h

lemma mem_ones (p : ℕ) : p ∈ ones ↔ p < 25 ∧ Nat.testBit 19310785 p = true := by
  simp [ones]

lemma mem_zeros (p : ℕ) : p ∈ zeros ↔ p < 25 ∧ Nat.testBit 19310785 p = false := by
  simp [zeros]

lemma cellOf_T (p : ℕ) (hp : p < 25) : cellOf p ∈ Tset ↔ Nat.testBit 19310785 p = true := by
  simp only [Tset, Set.mem_setOf_eq, cellOf_fst p hp, cellOf_snd]
  have : 5 * (p / 5) + p % 5 = p := by omega
  rw [this]

lemma mem_cyl (m p : ℕ) (hp : p < 25) :
    cellOf p ∈ cyl m ↔ Nat.testBit m (if Nat.testBit m 5 then p % 5 else p / 5) = true := by
  simp only [cyl, Set.mem_setOf_eq, cellOf_fst p hp, cellOf_snd]

lemma litVal_pl (a : ℕ → Bool) (v : ℕ) : LRAT.litVal a (pl v) = a v := by
  have h1 : 2 * v / 2 = v := by omega
  have h2 : 2 * v % 2 = 0 := by omega
  simp only [LRAT.litVal, pl, h1, h2]
  cases a v <;> rfl

lemma litVal_nl (a : ℕ → Bool) (v : ℕ) : LRAT.litVal a (nl v) = !a v := by
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  simp only [LRAT.litVal, nl, h1, h2]
  cases a v <;> rfl

lemma sat_of {a : ℕ → Bool} {c : List ℕ} {l : ℕ} (h : l ∈ c) (hl : LRAT.litVal a l = true) :
    LRAT.ClauseSat a c := ⟨l, h, hl⟩

-- lexicographic order clauses, for any assignment that reads sorted codes
lemma lex_sat (a : ℕ → Bool) (K : ℕ) (m : ℕ → ℕ)
    (hc : ∀ k i, k < K → i < 6 → a (cv k i) = Nat.testBit (m k) i)
    (hm : ∀ k, k < K → m k < 64) (hs : ∀ k, k + 1 < K → m k ≤ m (k + 1)) :
    ∀ c ∈ lexF K, LRAT.ClauseSat a c := by
  intro c hcl
  simp only [lexF, lexCl, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
  obtain ⟨k, hk, i, hi, sg, hsg, rfl⟩ := hcl
  by_contra hno
  have hall : ∀ l, l ∈ ((List.range (5 - i)).flatMap (fun t => if Nat.testBit sg t
      then [nl (cv k (i + 1 + t)), nl (cv (k + 1) (i + 1 + t))]
      else [pl (cv k (i + 1 + t)), pl (cv (k + 1) (i + 1 + t))])) ++
      [nl (cv k i), pl (cv (k + 1) i)] → LRAT.litVal a l = false := by
    intro l hl
    by_contra hl'
    exact hno ⟨l, hl, by simpa using hl'⟩
  have hk1 : k < K := by omega
  have hk2 : k + 1 < K := by omega
  have e1 := hall (nl (cv k i)) (List.mem_append_right _ (by simp))
  have e2 := hall (pl (cv (k + 1) i)) (List.mem_append_right _ (by simp))
  rw [litVal_nl, hc k i hk1 hi] at e1
  rw [litVal_pl, hc (k + 1) i hk2 hi] at e2
  have heq : ∀ j, i < j → Nat.testBit (m (k + 1)) j = Nat.testBit (m k) j := by
    intro j hj
    by_cases hj6 : j < 6
    · have ht : j = i + 1 + (j - i - 1) := by omega
      have hmem : ∀ l, l ∈ (if Nat.testBit sg (j - i - 1)
          then [nl (cv k j), nl (cv (k + 1) j)] else [pl (cv k j), pl (cv (k + 1) j)]) →
          LRAT.litVal a l = false := by
        intro l hl
        apply hall l
        apply List.mem_append_left
        simp only [List.mem_flatMap, List.mem_range]
        refine ⟨j - i - 1, by omega, ?_⟩
        rw [← ht]
        exact hl
      by_cases hb : Nat.testBit sg (j - i - 1)
      · simp only [hb, ite_true] at hmem
        have f1 := hmem (nl (cv k j)) (by simp)
        have f2 := hmem (nl (cv (k + 1) j)) (by simp)
        rw [litVal_nl, hc k j hk1 hj6] at f1
        rw [litVal_nl, hc (k + 1) j hk2 hj6] at f2
        simp only [Bool.not_eq_false'] at f1 f2
        rw [f1, f2]
      · simp only [hb, Bool.false_eq_true, ite_false] at hmem
        have f1 := hmem (pl (cv k j)) (by simp)
        have f2 := hmem (pl (cv (k + 1) j)) (by simp)
        rw [litVal_pl, hc k j hk1 hj6] at f1
        rw [litVal_pl, hc (k + 1) j hk2 hj6] at f2
        rw [f1, f2]
    · have h64 : ∀ n, n < 64 → Nat.testBit n j = false := by
        intro n hn
        apply Nat.testBit_eq_false_of_lt
        calc n < 64 := hn
          _ = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h64 _ (hm _ hk2), h64 _ (hm _ hk1)]
  simp only [Bool.not_eq_false'] at e1
  have hlt := Nat.lt_of_testBit i e2 e1 heq
  have := hs k hk2
  omega

-- a list with count one has exactly one matching index
lemma countP_one {β : Type} (f : β → Bool) (d : β) :
    ∀ l : List β, l.countP f = 1 →
      (∃ k, k < l.length ∧ f (l.getD k d) = true) ∧
      ∀ k1 k2, k1 < k2 → k2 < l.length → f (l.getD k1 d) = true → f (l.getD k2 d) = false := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rw [List.countP_cons] at h
    by_cases hx : f x = true
    · simp only [hx, ite_true] at h
      have h0 : xs.countP f = 0 := by omega
      rw [List.countP_eq_zero] at h0
      refine ⟨⟨0, by simp, by simpa using hx⟩, ?_⟩
      intro k1 k2 hk12 hk2 _
      obtain ⟨k2', rfl⟩ : ∃ k2', k2 = k2' + 1 := ⟨k2 - 1, by omega⟩
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hk2
      rw [List.getD_eq_getElem _ _ (by omega)]
      have := h0 _ (List.getElem_mem (show k2' < xs.length by omega))
      simpa using this
    · simp only [hx, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨⟨k, hk, hfk⟩, hu⟩ := ih h
      refine ⟨⟨k + 1, by simp; omega, by simpa using hfk⟩, ?_⟩
      intro k1 k2 hk12 hk2 hf1
      obtain ⟨k2', rfl⟩ : ∃ k2', k2 = k2' + 1 := ⟨k2 - 1, by omega⟩
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hk2
      cases k1 with
      | zero => simp at hf1; exact absurd hf1 hx
      | succ k1' =>
        simp only [List.getD_cons_succ] at hf1
        exact hu k1' k2' (by omega) (by omega) hf1

-- the partition side (tight case)
abbrev Ent := ℕ × Set Cell × Set Cell

def dE : Ent := (0, ∅, ∅)

noncomputable def aP (s : List Ent) (v : ℕ) : Bool :=
  if v < 49 then Nat.testBit (s.getD ((v - 1) / 6) dE).1 ((v - 1) % 6)
  else if v < 249 then decide (cellOf ((v - 49) % 25) ∈ (s.getD ((v - 49) / 25) dE).2.1)
  else if v < 449 then decide (cellOf ((v - 249) % 25) ∈ (s.getD ((v - 249) / 25) dE).2.2)
  else decide (cellOf ((v - 449) / 8 / 25) ∈ (s.getD ((v - 449) % 8) dE).2.1 ∧
    cellOf ((v - 449) / 8 % 25) ∈ (s.getD ((v - 449) % 8) dE).2.2)

lemma aP_c (s : List Ent) (k i : ℕ) (hk : k < 8) (hi : i < 6) :
    aP s (cv k i) = Nat.testBit (s.getD k dE).1 i := by
  have h1 : cv k i < 49 := by simp only [cv]; omega
  have h2 : (cv k i - 1) / 6 = k := by simp only [cv]; omega
  have h3 : (cv k i - 1) % 6 = i := by simp only [cv]; omega
  simp only [aP, h1, ite_true, h2, h3]

lemma aP_x (s : List Ent) (p k : ℕ) (hp : p < 25) (hk : k < 8) :
    aP s (xv p k) = decide (cellOf p ∈ (s.getD k dE).2.1) := by
  have h1 : ¬ xv p k < 49 := by simp only [xv]; omega
  have h1' : xv p k < 249 := by simp only [xv]; omega
  have h2 : (xv p k - 49) / 25 = k := by simp only [xv]; omega
  have h3 : (xv p k - 49) % 25 = p := by simp only [xv]; omega
  simp only [aP, h1, h1', ite_true, ite_false, h2, h3]

lemma aP_y (s : List Ent) (q k : ℕ) (hq : q < 25) (hk : k < 8) :
    aP s (yv q k) = decide (cellOf q ∈ (s.getD k dE).2.2) := by
  have h1 : ¬ yv q k < 49 := by simp only [yv]; omega
  have h1' : ¬ yv q k < 249 := by simp only [yv]; omega
  have h1'' : yv q k < 449 := by simp only [yv]; omega
  have h2 : (yv q k - 249) / 25 = k := by simp only [yv]; omega
  have h3 : (yv q k - 249) % 25 = q := by simp only [yv]; omega
  simp only [aP, h1, h1', h1'', ite_true, ite_false, h2, h3]

lemma aP_z (s : List Ent) (p q k : ℕ) (hp : p < 25) (hq : q < 25) (hk : k < 8) :
    aP s (zv p q k) = decide (cellOf p ∈ (s.getD k dE).2.1 ∧ cellOf q ∈ (s.getD k dE).2.2) := by
  have h1 : ¬ zv p q k < 49 := by simp only [zv]; omega
  have h1' : ¬ zv p q k < 249 := by simp only [zv]; omega
  have h1'' : ¬ zv p q k < 449 := by simp only [zv]; omega
  have h2 : (zv p q k - 449) % 8 = k := by simp only [zv]; omega
  have h3 : (zv p q k - 449) / 8 / 25 = p := by simp only [zv]; omega
  have h4 : (zv p q k - 449) / 8 % 25 = q := by simp only [zv]; omega
  simp only [aP, h1, h1', h1'', ite_false, h2, h3, h4]

lemma part_sat (s : List Ent) (hlen : s.length = 8)
    (hent : ∀ e ∈ s, e.1 < 64 ∧ e.2.1 ⊆ cyl e.1 ∧ ∀ q ∈ e.2.2, q ∉ cyl e.1)
    (hsort : ∀ k, k + 1 < 8 → (s.getD k dE).1 ≤ (s.getD (k + 1) dE).1)
    (hcnt : ∀ p ∈ ones, ∀ q ∈ zeros,
      s.countP (fun e => decide (cellOf p ∈ e.2.1 ∧ cellOf q ∈ e.2.2)) = 1) :
    ∀ c ∈ partF, LRAT.ClauseSat (aP s) c := by
  have hE : ∀ k, (s.getD k dE).1 < 64 ∧ (s.getD k dE).2.1 ⊆ cyl (s.getD k dE).1 ∧
      ∀ q ∈ (s.getD k dE).2.2, q ∉ cyl (s.getD k dE).1 := by
    intro k
    by_cases hk : k < s.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hent _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]
      refine ⟨by simp [dE], by simp [dE], by simp [dE]⟩
  intro c hc
  simp only [partF, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [partF1, List.mem_flatMap, List.mem_range, List.mem_append] at hc
    obtain ⟨k, hk, hc⟩ := hc
    rcases hc with ⟨p, hp, hc⟩ | ⟨q, hq, hc⟩
    · have hp25 := ((mem_ones p).1 hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      by_cases hx : cellOf p ∈ (s.getD k dE).2.1
      · have hcy := (mem_cyl _ p hp25).1 ((hE k).2.1 hx)
        by_cases hs5 : Nat.testBit (s.getD k dE).1 5
        · rcases hc with rfl | rfl
          · exact sat_of (l := pl (cv k 5)) (by simp) (by rw [litVal_pl, aP_c s k 5 hk (by norm_num), hs5])
          · simp only [hs5, ite_true] at hcy
            exact sat_of (l := pl (cv k (p % 5))) (by simp)
              (by rw [litVal_pl, aP_c s k _ hk (by omega), hcy])
        · simp only [hs5, Bool.false_eq_true, ite_false] at hcy
          rcases hc with rfl | rfl
          · exact sat_of (l := pl (cv k (p / 5))) (by simp)
              (by rw [litVal_pl, aP_c s k _ hk (by omega), hcy])
          · exact sat_of (l := nl (cv k 5)) (by simp)
              (by rw [litVal_nl, aP_c s k 5 hk (by norm_num)]; simpa using hs5)
      · rcases hc with rfl | rfl <;>
        exact sat_of (l := nl (xv p k)) (by simp)
          (by rw [litVal_nl, aP_x s p k hp25 hk]; simpa using hx)
    · have hq25 := ((mem_zeros q).1 hq).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      by_cases hy : cellOf q ∈ (s.getD k dE).2.2
      · have hcy : ¬ (Nat.testBit (s.getD k dE).1
            (if Nat.testBit (s.getD k dE).1 5 then q % 5 else q / 5) = true) :=
          fun h => (hE k).2.2 _ hy ((mem_cyl _ q hq25).2 h)
        by_cases hs5 : Nat.testBit (s.getD k dE).1 5
        · rcases hc with rfl | rfl
          · exact sat_of (l := pl (cv k 5)) (by simp) (by rw [litVal_pl, aP_c s k 5 hk (by norm_num), hs5])
          · simp only [hs5, ite_true] at hcy
            exact sat_of (l := nl (cv k (q % 5))) (by simp)
              (by rw [litVal_nl, aP_c s k _ hk (by omega)]; simpa using hcy)
        · simp only [hs5, Bool.false_eq_true, ite_false] at hcy
          rcases hc with rfl | rfl
          · exact sat_of (l := nl (cv k (q / 5))) (by simp)
              (by rw [litVal_nl, aP_c s k _ hk (by omega)]; simpa using hcy)
          · exact sat_of (l := nl (cv k 5)) (by simp)
              (by rw [litVal_nl, aP_c s k 5 hk (by norm_num)]; simpa using hs5)
      · rcases hc with rfl | rfl <;>
        exact sat_of (l := nl (yv q k)) (by simp)
          (by rw [litVal_nl, aP_y s q k hq25 hk]; simpa using hy)
  · simp only [partF2, List.mem_flatMap, List.mem_append, List.mem_range] at hc
    obtain ⟨p, hp, q, hq, hc⟩ := hc
    have hp25 := ((mem_ones p).1 hp).1
    have hq25 := ((mem_zeros q).1 hq).1
    obtain ⟨⟨k0, hk0, hf0⟩, huniq⟩ := countP_one _ dE s (hcnt p hp q hq)
    rcases hc with (⟨k, hk, hc⟩ | hc) | ⟨k, hk, hc⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      by_cases hz : cellOf p ∈ (s.getD k dE).2.1 ∧ cellOf q ∈ (s.getD k dE).2.2
      · rcases hc with rfl | rfl
        · exact sat_of (l := pl (xv p k)) (by simp)
            (by rw [litVal_pl, aP_x s p k hp25 hk]; simpa using hz.1)
        · exact sat_of (l := pl (yv q k)) (by simp)
            (by rw [litVal_pl, aP_y s q k hq25 hk]; simpa using hz.2)
      · rcases hc with rfl | rfl <;>
        exact sat_of (l := nl (zv p q k)) (by simp)
          (by rw [litVal_nl, aP_z s p q k hp25 hq25 hk, decide_eq_false hz]; rfl)
    · simp only [List.mem_singleton] at hc
      subst hc
      refine sat_of (l := pl (zv p q k0)) ?_ ?_
      · simp only [List.mem_map, List.mem_range]
        exact ⟨k0, by omega, rfl⟩
      · rw [litVal_pl, aP_z s p q k0 hp25 hq25 (by omega)]
        simpa using hf0
    · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hc
      obtain ⟨k2, ⟨hk2, hkk⟩, rfl⟩ := hc
      by_cases h1 : cellOf p ∈ (s.getD k dE).2.1 ∧ cellOf q ∈ (s.getD k dE).2.2
      · have h2 := huniq k k2 hkk (by omega) (by simpa using h1)
        simp only [decide_eq_false_iff_not, not_and] at h2
        by_cases h3 : cellOf p ∈ (s.getD k2 dE).2.1
        · exact sat_of (l := nl (yv q k2)) (by simp)
            (by rw [litVal_nl, aP_y s q k2 hq25 (by omega)]; simpa using h2 h3)
        · exact sat_of (l := nl (xv p k2)) (by simp)
            (by rw [litVal_nl, aP_x s p k2 hp25 (by omega)]; simpa using h3)
      · simp only [not_and] at h1
        by_cases h3 : cellOf p ∈ (s.getD k dE).2.1
        · exact sat_of (l := nl (yv q k)) (by simp)
            (by rw [litVal_nl, aP_y s q k hq25 hk]; simpa using h1 h3)
        · exact sat_of (l := nl (xv p k)) (by simp)
            (by rw [litVal_nl, aP_x s p k hp25 hk]; simpa using h3)
  · exact lex_sat (aP s) 8 (fun k => (s.getD k dE).1) (fun k i hk hi => aP_c s k i hk hi)
      (fun k _ => (hE k).1) hsort c hc

def cp_Kw : List Nat := [
45065766163555405414240869973154392014655675281725050467516516497181676841339592804316353331687801386222355842594902464593247649413881017026761357463426369409381438895053089611061256407459839994591198927340562787660078441951178637310251100393002190624175180798154245040478481670821777411944434698017998667777,
45189218855320237253617793198417350290859138051590737610857526603680304427517774770575805852621167498949873805715530415121352738642896647753821961699979688583228085820103325426257784142392274866946898262736481720481848191107297880546727044873410858382901592153662599613378672238694349417828286073572575379456,
45342839704946808343793564691687978998916513401007260176358173183758606760555324077211144111018415145977874773900684577466043997126249830881099364029767896473302878033413746794074626161253210736716018445461674120170717347429844545009835604991594909501030228793506529447377887112272194178386296941334566535259,
45496426904560144177185115115997997462699779623613703982574918674351653198410588176395795938773782911651520985207834966424690509524216520757890940022347312910850439366665967326735866268643893485119563553252176015079899274207630906123320857311635045276296428567903258492728580280492872975090967868669243162771,
45628135568539011796977140287161732775287263779977396808359225215074323939038318038326034300677762722743468627601807908559714646812181920401689964318126440576723456260273138500743311257549129701541298379416516956303670304349521014097611228711117885724933431360243940087830244383685315243013199513391482470603,
44942328371557897693233305897726191832435791038334434406620462726618268207451145593440275070795474872979524745931410083855210657668594006927932325525845377837219435875578985287750916870782044654927620284795723041652296519412387204482673431120855604342717807671741953394387968564597899836936792884696804491515,
44942328371557897705681503209304615958788749952043128839541015900824997443403577668005154032044748590123855038052276511823675463650848907811564887744745628222141615859546562093068507406850929199798202108477834003828114680703006287339821385506213939187606861612708339236150552401160250660413934955464212086784,
45907944976792525779354034347988530231367845845125883679542119328144885742073655322652298817728596036618602103113639616441378621814967713640308837231471165342330685263674991938695946542356684320628146729941305125139695924853399092251339357002825947607429902969635376446951850172973057279799912790593057587200,
44942328371557897693232629769725618340449424473557664318357520290056628303166005151695071713097347403279572839392233808344692996680050226683697432369386552601890403696563516068390543723906515659718848910398055059241935729967260948431306224078321323852581107488840583212425539710549815696498738542203945648481,
46017674155505967510586488857120489337204983503302317896249141633231084310873098293829677898539463672071931081380897394647942897879309871906604206850439922049061746579299315760132539199959077863995500670459947691446913695687362199350928531823799792019256298229155160293120181661555176130656587176408388730880,
44942396345385166072065802435439668084314281962675406888145742502348431195520046521312961855700678540029160633824949600096687245380479706022111047075591219060061941945371058589832465113401885436882694617887609332944303728095110894018940076763786613494118307707312813736587215931204291071492230347917592002953,
44942328371557897708878426873965460830586276619714409056293899442984462364503853652965544621444685362909171456027799382402623153173744369990716312835030090900275994814289029920444549534289619830707904951774544584655525146328229403854228669691192300565371594310843754804479688445295319854193045742079986106368,
46127403334219409258112882298517881767244095655709556432507466227951426701573284351318855401127736050027429215889683113270260246612384905431192709961453795536452198799868909195095539091833365184460497447266142910349163456940687501339330810265119476690423016061803263228026259195375135978132386290031613378560,
44942328371558178981976254819299073898211207114042430308523373170325776749803900795738176896927522159184985489260021645087595402944134817092467652175368962373991243810047087578508251358038855959791832650962473984988300651207407539260555666852832878701724662449545348449453664537967781536785649984854381330865,
44942328371558197711252733485680480067158990261925169528770970452211325414418275990696076984628473516387074451001745414566829738160508695417254969956312732201620329225854031891653930776519443519515936602892858939200751824769085414843932938826545744753499291763274262582502753773186035184562880873223862353920,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094442067789110018377840554193627724773144019633115067057838726584485450923458498361020352532974755643272781116786772713009836666995166130491141430181888,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629841057548974406800090294172502584097279220924086147850862043603898767531848608784301366595241555544100815292806610343145171586152426445523778765882319284649486744246530167108427404100885231649708372217050729659291017400952498591905285782314463883132377206523666986666695460787322880,
44942328371557897712494851995383429022710406849592216214073812437648301016200087140012088227194898098434720748625259242414714190692247851329580380196407353684363166329544767739313255528185243057918071109422192581179302177707906843806853047604412846161973018027101102765466832098193630993159683288635805794304,
46357834609517636896898912995011622079994405653182348508374757699277359251769820695598715710712907668729797509922011951883102351905936991080109269501937146933578651998987167478570499261959818313233888782341449473983899438018087480743313235242897345484742030410739107967480940811554602165924189150204760424448,
44942328371557897693232629769725618618877603009700793086444720895934618324541479949763393420787135385295428930395591791959174759146702654683060812793292657468288997737587363109325525719144908234988193061196605889113515307003378006141954266021152944779569598918137782404547664485332719059105592765990767264261,
44942328377137309216091253569061477081841520696088205645086056820465852184152182618292400646249696195681030365251619732616989986006696220244128600587154560104862839958160419170333225666199943617238018150425948354713237509704990055588102670439259363384914851469071339706814306142601792596757854760534733226512,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442765889665944722338272981930962561480649127778804311587088964881119024098445415739363379035848028680981262939650503562917768764596928835408618947857456779408948509390512536420352000,
44942328371557897693232629769725618340449424473557664318613048579225994535728980688554909609800124441392533510609340493048885014251646834256235092569135259109626698014683584146005168639801706869474217508265219699233774708848552453532820200059644148996772855576411594275643652254336621044747705748823119757312,
44942328371557897693232629769725618340449424473557664318357520289433168954983292829683966895888112336466884408384851443193900366490761091995754271703008414927403395473990786101740983551643987366698053374898221672063293606927348865996157683328737934496284143343070803564632347947534774147628545854270206902272,
44942328371557897693234028495005155255142868901094986568571910170684812185620080625379669435178143594168938639354705936235050164505094819107566269874581011982185725157363622554571823137550804208203478994509727224030379370987725768374194006190985956732517260848603269048377530635402656690797581185887189860352,
44942328371557897693232629769731166903798324897997315246634095944538182581582825269702866588861310912444781929071038127756271676262571697842913532345354970240102416977014961663477410984633614707949516328386845673939298585508469470019870160297957609631218653365036230424353608497214261368584532898053441454080,
46722684128739830658310128264454487715692794351565154029142271404247422478679594428049108815293248688191986634637740791396451142750674022976271796795193404927559177649861850572017974722739496593035352907612207849131552940893580535371499906045695332407419789062448140169385254586576256050796835587470296875008,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478295455731556281456320173929493722093659600231037138675254467581408625290,
44942443398319980206176678423176213586798291434421464424808468935063650729714419736660072492120110482367827592395201153412535295927190893379458661134038817826836192221414165359985712498158083591653852772831111147219850872383199100167833330884493803131081437537783443445296127422191273615743241930242445542038,
46870700981738879265397091362023998614354458456228241537749085196227955823656608200858602598320530649233025245827783867592419641948812529198803338233725167331587016704171355828027147037507446990536294946860122728492049940875599131753650316574562223895979174223735155755563363134666726409969746490351725576192,
46914589974289228774863138852027420073041168626175337697562785004283171910117843207682999994585206429584004328726813363587009909302260856544420922946577849567153385639121618571176099576417723811721894496605069788580915697023058207120488524317279082086602061919253075381095501940562121967495536645461096022720,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216906304985219631961793938422259172045273381714280593877200802581064165733032068189076966185186987824121076352644183393668716731767422189568,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203649726249683277170269178683939843350980344270147453181815689647948387051747129938735668467481149751407811648595450282964113116678717593470423331863697452892397473880174453850112,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075555022441613763861701086989583201936762847669201630959595848339033742428776876920231183312775993523807160342377455978228180058112,
47013466444635768978081937265887822757261431863367815099817729133230967954399303975798911182460384870701533804256098244858909076539444934353453933260240072780980699113318800445424410449662332466274033863771758834321468960905022455880110583898673997371868590225981233516611346891971363360452914606290782650368,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339624106049179657892205635585503801850735907004565042955117720790825460417650640605747791364953754987249601031868439510899346058154435615000700385136191631298795403097584013606188835149971456,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693234484006965214580057388789625391938851244379914328115181137580314657921068298948818952688775516966522027110702350049310708886699815223712912649696774717745174252066178050505068445724096329350749930207697284938310603587510710930869751927740369866857910168169484189463806793490425939230720,
44942328371557897693232629769725618340449424473557664318715059105540379795161656538849091142384488217757596460140093938041987131895431818487538140916022875968942883479122320949379353208825611467107889110008909240909378085774293696457715374633983434950521799023914769133944131989804043596656833940188446064640,
44942328371557897693232629769725618340449424473557664318357520289433251879278490934807461724120191558088114565561346810533112709126953965942371300310592219011356826303378525504720268237425521464230919495775449451088850049178525893468064882872383934310536913666334787219973341024852854596640629506897002627072,
47232924809757334715622053378124756221948642235534229428600974219529400792925368537740088890935492553476467840928896821134952620116003127856456534176007978591458319747673200467413495012112855368000708297455358064646902328440613534852519475895156491464005858827390364499777881657438961926742015756718825275392,
44942328371557897693234632595624224354539893162282455655195305807939430151015791775237664893026353488847433213013574292750401959514849508125085326007284146238350573592488924573860878448320069248268804040543320730405244613860107068702546944844965566173013806243192587158655112232194357096438644488948850623300,
44942328371557897693234688358765952457551327705694210097452375906926707418791447713636271725756313767403903163739630490166169954698225486123287731163404907658870450461249337406810620867294790251523474010392888420204160430286771647036050866795431270201291277745649221969367323568230870006581864552324996251648,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478301602599396387756405130122986920438480348041321763143133980576805028727,
44942328371557897693232629769725618340449424473557664318357544979650322787973569177667052462450865940424627961736216566223886261092794041477809298438556388294218396176161322441484515807748796375997684429269882732151627354839010128772952374319816426274304720699198942042258699048002052363630874809070124007424,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021259303121100311987397008353305086299424249671681165423310360467906785819857186418887421827297251950592,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
47488045140803568924462373627396213338818407337017085160819509874540755491617304937848951678762750986700306412939512824426398908658145357851053837428075399780568459840555665232259222196763226344389315442391524278690736551844114346901620570956720535591312894238912044641492984287564700987161467844264760180736,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028470036325623015372344765810620400732833249179000573721583775251470715275538917926701746059926011724514943032990162838011134827264717557919421944186816107179547444167511920364175044253664163479301931008,
44942328371557897693232629769725618340480475964974719105998328701285099201877123915754276491302021292242299806770850537461346653853512773784999045023296448815638368570325829925918121000912187422873151361499398974447337882194223928991677331651815243244609752939909987128287376321742678753535140884311600791552,
44942328381439985393647091882254244331666384901734178949267007524754104771897002411463665270519449298871648759673458481774917701055567259989280233988208530492829288067286967671712083861159626547218773261052040696781669376843091534794378848921092444004588493558312188618119119806571713379688575718526847811584,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783178507418093378821104103274870861610483390321228339428870505768700062126135184480193202375248241465816123416240396693943672189052028989241851050044688771609396199308109245354035150486218734267370072233203498893987143827325896,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738160535568882103798498073266939246171431049145787122772236032257808716526257548082975151622501122093088768,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328381878787101898572859763052914105524066405668276321385887728384482412519439172196894718239501859071450953675066106441784268527524401967834364587520265174540205096854827448982300240565938654163173957992265648709914657166455238063423701547288982919653745427362567235606415446283907792699484831154700288,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319078319615519171891699750936859637311614622892169253330620858231688014197524747018336748342217489158676644046530196696158077991256064,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942502334891005480699636679664749941169152295274974181105931407990625896507219279860684364256830681630721535985354359567981429411566566970355912704882104703986614782335298331772298852205275072111386828518468820671391489411662703109681954019798568500843154192405416481482022953068646330441582636835893411840,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559992248150941661472734668285575166182416,
44942328382656085197752193437292481541448738100579325816994938735457508746952855864760453488189954947577406469410229623063222020308268307946273888242481396631839089038514093775400055638649282495418176406195161569506286294157931136053158991502420074141396223305502366148138509011796973886390262979393467973632,
44942512704523663775891642725255123015109152576432305504674800934024596780366752244671941036880321206660389048645296171878995974028395565362956435380222074352190579121822633210046861134715111380180907465264784824482784856247085697137556142653606682716790404688685628122768719570709126593152369773111895130112,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206920678522840609529210509375028696932451960197106022023987167232,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005302094385999592369855953473812810509456757892509527061933707369869466033665351280925357776166632030507586255465074293400863310794370738398826349011439664075272509921260788242153378722355937115654577509629952,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857660846824418918834600097380205366250356720059148104796034314195542549489628512918474913901877913844607871640123253053448165623088547325675240808350062710347530240,
44942328371557897693232629769725618340449424473557664318357551479950856652033748555862410865660436179110189201173968470082917999640636962989153832599817158304682089788940749624375349571500699270001990541400846723367292076676535877984690519828752882571812932658097336527809442341829802822325584372334363410432,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
48127023393492634018021154877696039154578873343775830118715440392209369387606932063252677579218110883769858520304342087397327807936876474096663486025083587324458180661120453731734868815521301754726732349016016370879463649656670376504607090661580327646711332806749156038132263914512561128114821433746127847424,
44942328371557897693232629769725618340449424473557672991592326476712123439524611936745902768393346366810214538377260828765689424802218743925517787392178919695858753055232288223322613375604080566540311529497877943445156756998989497667111240483320174145087251216766223406158962708424545399449301585839729591434,
48212257729774802180459925886682267428394950926488050012243634156231416911881114948196378342460364111504707252930636916885563001550217539356960168658377412743916974744812927053146029817671094479973241791844252399853853657450299673769284041767016223851224635731567558799037077251284214978013952602852489691136,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884394099185871070634196533580369057482509761527603553303298134185234909931319006449407564702231409302049772235724617285155203241797178023463787073818880939076355687283259373210373892181367741794198123107307914409,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168958951529101807037702966436717822349941456237831114512223740101758646570643482962410765107342525448431125664318697822472089208995586216454690916163438393609154355467685940684873576675852660105290390482809237121379604923268288791288217600,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339748914963151689305944840568126446920988369091633169789872352994007222920480119664390736784244794584309462119252393049115641264969041625875160132629295669156644640330856096872188398830354432,
44942328371557897693232629769725618340449424473707343302204730335591997362961164464962796991045981797835493098888738088789039241018649876648653066502768969684577645780874998682344250686154907570351019044551286357943411147808956039288769418746803961182243721549051640601416561408778714652984153904026249854976,
48393310874651981039508850814039664148336367716206922657179672792249563419801087419614903931805994046670401924460908397713251263732777575230486643849283336661309374912501873172845473344585906481300018809732073561988736324654477690909375231822641873683488628771241866189092229201115323024075529129544761999360,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330608596348058221651673599490930976206117745913656516360949409303988723854763243095945655253315020920847142110295803523839597174673088343912891915242206169292536139329272228617599403916876873574903626245031105769702635,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442883332487171480503025582421266336868209292800983636464535493701568660942616896998873577107226624,
48508309029547889784642066615076585360022689406255202544979793887409130939046430216570030459441871983145552003247406797182835010047596759396909826034874525230546231277116445284334537037501932418763977496170826711779852663899091480333519634100534734135968929043345851447767725781254528459401098950754890153984,
44942328371557897693232629769725618340449424473557664318357520289433303467560317872895976523276655765695364722387326109863659951775011889016295706004352494309349816150929706591075982989870432869113154994245651201524203762352488973579091144763992572106098089306115367737683166533409856352207458818940746416128,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330608848425213678516491435410019630732556792805522149739849844255010104974728505706327554049394343050639287796188786831402461575398884859076683259504391549899536178343811720635207992574300058772353876037166319764766720,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967854327983249329361699961467597220573743676904182334503565085133240520270415530947583055772027005102423624684214655406970825550551052391786331197656688545837795610931089951696485240445420915654656,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623521670859415953770147838280009658773804757722666266716885121169773593025364899011287266138176336617621978962880704410592911188593632370938403811465623937726126053392384,
44942557755358527068399719672063166313039265750605693861873533019492301089510638377981190943604113909394844282764154123879769369012656001015973074991147069383739690119678374924752168792968914423445411740534196240964970462967179001479265541024792592789409901764017332424746992015634483765417705958805149319168,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119450833200004282325740253517919006262754995671760368629659959676738463723963155231686539820761242843639613288758440563496380749930643868160365138447993397880943819534322935223920412493007884927893601438004322894251820379,
44942328371557897747672665187742553765070015258890771422897767937751327194405503455857796683165162431617353649233204845107624390299718340655267405058023415142243334932453504143840180151953037141282863916245825264326342746950719990774870148218027163915580144500348706525335248115085309740490649970539059216384,
44942328371557897693232629975354444223626746962074531223317753232999233061761323015735293083206745539645333573316967146199013348271275888823703650383750758085202957212216263642017961386789695738181450843008719852825535928969319066436937683738087006797934990470977249990269958311115150629487077415137377779712,
44942328371557897693232629769725618340449424473557664318357560001353385016394015593745121266481508013309683065557652694604578601133579767560062996139060899349213351442295177202552140608614971706031851907246219924898992266003466196328434143077343511034076694151853233327248772114020970067675793920949613494272,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005308637948608592833024269615182583132528122638214068102560306475337624511632977972103361870526886118090462917555143382905069969697917245621864412503659973907849400727189140536143423606537580417345719743021056,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211878271774545092873419387701306467178228149940511028259240538312591812909594674048042063258204940290251688501537091783443318993314742051941242449434126494522234896384,
48974629562121258875425742914348217153954103060967928389889841750948474026968600399343523469761110658585792743091184341547241707342721471832081573892779098764658629901238225923509213695703413617871665470580806741787083820317337704368433309957888866686844817011953045074650167763456649913847522067555771482112,
48993830996362036785817138691227372386399363435193691552135233757908070717804759254658601584709487928363439239629866893938349060986241078099742858255792958610707280646690710945435088261380866807061027749743504150958529805562114413850281276524263492068325936851048519533004990016457916130214471778761858613248,
2992370415144171572642028015052455809825610238462618778007242411167680441954665037088155737013628227377002053626358365702676627799816150305926953381544151923339028823125101447342838546474723390669048935876958884054109312531556518998014568711638603664356135317398926444969437064815737206673051279326971334]

noncomputable def cp_K : List Nat := LRAT.unpack 14 cp_Kw

def cp_P : List Nat := [
46028638868638013403685793450243614276066432604728122930711386241275356200165496735530499537031708084670424783383215751636528116301084283151928505835119733612140644007418144374141730052117572988711062360508991058034867570765121649566519083388525376643471803133479329867057482187116349636268201817443963258321,
45170041864869784720146986738794092702097929897610171845318787273146678335476292023534096162386857050252553734185109141212595849893132765909341598614174963256417492579273932029503141532383610339697644371789816879324019438439992385011420950570523123541939842949035477913864749408318890195531230861988189716926,
45844795780997684590693093800401855197253403861302951134354975939412893514385590812449076375500225279266117432320164394233715254966238361822917530094248835380832735078228005622729541732162070183051924399058301427566360923608924226790945835668176150920155400471179124346175006666324575797193314698063659876573,
45178272232009716452761566536191112927909804151017333542456249199177072610332254849310480452335868009928123562515050493499502851681216867833233682904174682100856136078287274848649958082206664601253249916901233134749972223704661892172096171023987970205640593973543288167325865510471418617416509729144610914402,
46985919648089643665743161099213319987415681631551064571768677867781030022165653348392433520368657786607839280215346285567441972540114065151399119599239624287741831277087530333517681140848002989197120304289723340681647990822922713743874065925463621379482123720851080930033255558746191479262897425802675732749,
46168514106543731899275728564095627056077106055230170515789216158655019132082758559253257394631905773303367417104568580124313120991632925480240101851378631106229306502779788551371667366353612294407755554740635723923707603739448048762646637722576391619796769289803002646375165284929823306012763333029373149231,
47636155424976526262232651038139224174777026725096883533875939915543986901264591419462271584296219103826698907345610931787891196950337733171686364315834038862315289830544210474078917543306031202271724754856871221079652019062506286995632678405544601984809510361437850963088906920112115520112878630969275434441,
45002682606737447289458617426285376846915673512838567887518772598608666762350192025560712493950743056090496342232802348412814814442665983704426057369112833665713183237339405331214215029981997009568886661804292776451817846655078534914496974465783529066822094651189975711320294290520681118140913433278575615022,
48955432328370093884617478835731146672333511780883355883304640611573206606157739735876434363156435904750143366196784479765289122194948297202974820278074995323136631432856504094112968243155615363606099464976042286254855188306469159040786917557773191325844530835378889429054165372351962978771817192610368274491,
45177299939529076011722840056228891122502615831964476639189347804268329553008762329004584223295183727431875967348973533502507689804203378036180822033056159261226653580547411640780532011191402233327594138103244893038325386514806593484960310556427434293097766868525957718500140946926546797644110492745801072675,
48678378863404310544765763017992847641562574825538371328636472264435199005763207378152547495935187801398823769596754058121264746068181563501975526262298527397093669302552946046922317491465586266913770201867269449693969659681515974797608299891419694056242621809817518981611361394993175583208113410701134135296,
44978247852911850762583554382481711110061098842914165781747628574551293343067159681385320457837564651375371999271401903737061381665596312264439042607197336865095946077069197230036638147259842438925399636182450276473910678421512907573001176098832224125280045984931832144152752144014946058408161534724617322992,
48302836860708390346640180762325453723067699425083726126294691365186810679555651276096349083428616359719203214290582977238003720822994349548679189871388729410879204899325085460142832060537750058837173618108573794589862706855525853081494700925029782796996850323996890859248058190518037919311205403973570953227,
45076984189133938582099155221734453001853749931822569016842730110133811143886475588438381858400196735010481382017762007338632831954447925096480686727826356640550602506860363782405787249003277487785215351330824378652515280477571650932638335927848930758403060089317166238235634682462832801729927456692060210704,
45042132549916802248686609227879499367516476299918678880931360917501115978518579428181921107975287165368717126830627962965102787750682086157397714780238777206122257278060657153833751444818579110319358637604861259578443587924033773299386662022242489178899190557148869300824780515347740725506415223858156750158,
45090476833157214489884730240832820663129426666831261481258723950428615870629085297064293931114652164145060176806340095317112925522339239029918546284133776935452850491737786657605493249811769537603082969467265974846284539246143444575255581430645804900580600449893934764659555038515150782888270590965921824768,
45117913983640277607420970123902566953528879731387554932104752553042976873153420509365639131904709965071121050439784686561782377184596589312379605254710698761340913161404277118706169867443840457221819510200138214898632025582118023797276375064097746574410275556552476241319326212283710610644944335406994292894,
45759810917350936748219144619299166087116495088140921204696022010734798903771762964034551016765761951025992405861990085280254102121080594586298908862586336515337713369833382397293857525241962649105810816550540506443386862605194783823906746661880513065115140108027847315373680388425253029727517058952495448265,
45419747572015545367331797816587845209372195911025653161844512497957115219804504746071758268374122716013237299930066198988036373441184699458230545571760825111882460843998372583255176940411220741318642246550673830248814397992083089753313940911795450481442184507923226294647534474049518379660592326058397630764,
74770397266527439756064270802050966732871400410976661789583933344752242961373401609381666049122562094630395020191291105754632566857465431301125698913999260834458864297798106457717918986942813881836026572629870936744897010627470137912875493541160627522532877784587165226945877303850152887082872117454097629533,
49301285935818612094439903069375517407833102494822981090421585678957548089341068383812227686188640911317335810594101501817949562224636909252737122718390403382207710823471770944591493049044440804974873753981566893011660714341237926991937955607664695716910666251453659384436539801199786853295526579352993901176,
47257501868843458305539044388388363295419585683819432577852589291129782187940308230171256302308387742078066295785003185456401695451266946293804704444223215235003193844557684454494915246958135344514814256715776356207689426392191534002386349996636797752165115107876921674602931685422349999703941482513795940396,
74358933941773261337116491106181863151377444610071770232114432149242400224341497554607301486328003859355846263049314533264200994900746735563262128715878707312627522098960271299140425257753645045302734717062004804878434092620040866580840895054362256100413429669172239040138712480914301469079894910711624172092,
49344945448133568378315997186168990981888906221605642156306834376499656795622529833283897921742348587611978390872253341771554148091487250177990799011074836558754770209296789961433194328659805827647776719501209100147925578336908933293133355144529104054386702364774296085198884717390754060716440803411207651401,
49207789835294072763906485254465375608730765427395865230227082366475058867525130382808397898307732314663331572668796611242982407798048415806619154354555508422765762453885966258669791089359372580246867893804006948576381061794491871281868945117158385734169398875758678541926652596559880240214998219422648827974,
62131403149386053186838175535007619331943907339229495708499471795652550255124660392015681602018047078782266987544879791139233672765739777894741751757716951949256611103197016047408532230105926830970409696222079647247481308824154056758787693074788153172211541776630663645307319506914242318892435258162816117219,
54730169737286809499287496223300264773280543132600684947532837925987292897972233286756264149848121716335629834221822268665511561097311582482126762409170533402207268743837086793024396394862104098286115413649738061342396349714265624060136891867876057596555871675978743119077061615140122282374458934594859319367,
49380623671523283317559381363860056689033084431210378779982149563479300432335490984184280984428286978444777108628930101830275782450661251646413992780708974412346860408100950652903134031804021112558492172415704622543836405241780859045262253077470743462670391410746880304621314317405961143631772466431049498668,
45104197158913967216238003170833262881521177059084879785595716349867751351487853853121136538333479236429693037577436201077987447018811850040566157647509032348102874387452401652641747203770051295660321876981777634077415392616195776923245256128721548061407149777809804931650296110770175903015417441219112615948,
47550048934067472651129419001574445097099404076497969040086099954413355314486192611611932419104657451979729978209022081792473360512537289443674658773103369729129910104105183721339306162210908580706221174368265350001329470918756806953661427159601604050185365631593001867150324109235097209219075158115692873138,
47504509818725956561217175991534724444500965785797987051493792306645736638983065322797006457683318404326252526720334065789137813357464068691365315111075219412390962308352721936334828512591940814616387485085379475067054778112582108881184330935356991428091410661712994150731754343130361195941503844739646358470,
45779037469595257044745117314858904451921281749842628584180150505587975281463045059064525911764307563503617978480291846352424035236374961753433707283374589220343834935714505128763316341107332372664894537406971328834979198886778972494639017250834390650695458630171085153893932236283072000284800196417588134838,
47598671939330255814808472057138784214764700984913473307142371297886702034078737026544587374041034720995064904960064224995612154218582721268449993776871394225487786762630486406035799778208982221369807218644909298507155765802072717727900428773311426520064780973905663370642144838892645240334429623012121707441,
45685859079914875987607517639429164967544174525637252409456977377773476076585654561586758760747489600457407379164731301419197695565981204840852263665188862520843678024998326676088663293903982983737384761132601572882736659996217691583592036748165797936218601302419175693785078066143103868060729439896821825609,
49279271026732412045539876379476345458708214460459608162285116812266210059380713210586587509318974731921200362757283988517762776210642672913879811123905444013890934197695703149284268320724561473186909391028140006731835548236774128746213433076055640517321766315049799508979130704879460928835462336673082606463,
47611384655759641332304025632021286545699470228631088759963270217923924292192178994134047997666106096501946208906079645578137126130203160028499010561812917659426008692974234690300399483274980185461337383313073142965762767192175856378961864203009264832626717544647613408132869224041935006639716067217798497191,
45304588019632715684834303670215302950071001735645326846464897647827466127219438684661546588180540614257658827233883255271149572226537047489471528369537044441476359491111172743014573589739040583784699246985165594514337961691203282857484501363141280487671941287045929072774181910091612193058066001861706105058,
70521656586080881871744260387310363630848739271953901433981169338709871168683140459508020838135228314405599908129594997953147781539274457155399401150676456275015816643252775299865946557359986643837247411062356364694094044275433144208358529064466218266471012185829578413578916508860703951329424403417232868377,
45208962757613424137535794267450805196220471180956763393940688809113107318032691484533693910280222416800174080928623198427460054232171736964681204005467940145968696732669236163032601083723142973829073635849224313018729575593414196009721140705176500772252564049090977072824081830600355002896577213411528540233,
45447182388669852125799467298655574038286002743057980036227197756748178964209787363629241155036089604443748552661357725732990212336801471688867747040879556242855474070274807608196799620926711407946299967397925387790510135106090355041368297187950810573867844887482503350988821252169703837170080798382644232192,
48316499277508550622491226963157655922457702655731724312401880476419870511141485562964419101005430232594899297104994198026543486469989746406379978167094331778341026377529566831075193702264376957103055676854288133400571668434461029514996659793571265777207642268255713858809569322543956280150779546819676487744,
49346739236939433839043130979490671631977599662420659918409307514890128804673162920703393824337277853589014314183219127306648484726364962431305542099164277304931267550523109909585797119371021171505298169411438693883330658298885754988694025024181193111540596531641277702654166659055260902845291510573544146124,
45238690588769125850391222181015593574230038918952904529700241021550078658914126355748377632159172245910570542337158206417295914463849762013290208452272184143452979546002833548891913016425403884402398869871287370376579021489701857938129799119580334298424321884399277473721168859980076237494550568884602273862,
49439989952833752860590535916963410896295901399364599897489099885787828482288671231410060225955753860709784880726147548976973476897755602866928642993600473856180657156887201638768809754403164682480748019820839020783089667036219127123263983229177812102435270368782810307160404865014476494464516796848604561454,
45647310719889323270499948695979285495397130448441965084220526652803892298161202414149400727071625269558757179150077024644506972347216165784817266830840197742660090890585517433800703354494701719433893751430436005760381280096659980464131130889007003528058163597867198679165434582330650352770742126346822225393,
49542694546614917713069676250298878902458602103583933426855066230277376478761296192111348380371073090236092374303413853351320748618195653659757499028056625482192956944737033390250346226237427050593256356831766333494197317305848277450432651493336709262701074988131190591391623920081500008423818410601399371400,
45449801460720226255410362623647886098412140887017238235143201133526150151564052231687104237113563804227524426048586941864873029853012637299409322735550515112771555921223851431315890300539535573673536036769663872798111176747771297851680885158619739257713475828925888345163220279516652987451076888527727569462,
45117913983333695330073069356660886246834025798063698089377339194706173173038952400017859649491903488158313991832519038304402172645729424919194257478316250937163319879568683591153619218097401270716671226749504113504976384433760427436735079855790619877058331682939958779614460857277904173884961141526208250981,
47998138666289586176609791092143197053142000539236488320698889571372729443880619389688380533346607401725601809442127407971396848413120361844966006056352965436924326455401937831706185973324255549394512841146215511327976330016781339061739840727712977203336675773486196092379923485941951801863880790602741514427,
48319296132866660441151538437943374926172244912486804330403026968115154562039871626126870133536810554490455337114737618546254226503369005157613407554817807866321768838031324480589082261668098254880054380312229566529061928405841156672870680960799707893087793922506752230388052524190117011053962365960482538076,
46344038596990330435287870706244004204348849122780668272965059496615846148228114396847847647636364344249502088717345723401078356785966435027315183514628374335779780758086139249631465868110925290812174696045971736743314748531349637950072918447137126070385995675971523996828526570855886327921434930095926527481,
49324363458917072867469035151574169292251545640620859365558185034277845204832415970928238929969672111878985537415844543457180273727755916970348194489415060845778717314851976670008866888623677857941414897567233646534486238767043556018598742778031809771002140757397461846212553992282990818155013704706163494373,
45655603189414448151293565740957863278243777548093250453525650279648816388284177422298928873005676662798735144201895306216245632507028596420547962071190053737842807738409213956937263604451129554006283882594330734241017527807269541053231814400954283636370648245947371192795678500517237744187798087178220083209,
45556905757336464247934908856237294322290811849371248205992413209207892309533173874796047150771045988102911975602842906232246830440939871258385449657079302489438267556575617953880570839197560362758137950124426890344849553548943321852684733189308378008507431508317143013059164214843087602064763260164569727447,
45002682770093557515029944860427998277401593252422116110216360832180848863413880053383214147055617396925882293915625242785403896133294677935480331785869966238288393527937399326529020232631664910224730550145426342818393756940981569286225725923661411084142114547467767928683891835399928168002011766844058730561,
74147993835499370430208028659097640961837836481988999923607714329129233335836677244934193205917423225295674135392748989932267203960992158154126501273615746726386583433620366386906534131051221806924111116528603866926852947455574588658769055816200405944051677938899048131103097374859460140896989819980615303218,
45899821602195050790083656524897951947981613261003958125528536046502040556316324350929034715330644572260517767185122888078017309194662996423693393279986602636762692706602190568049603805820000736641089638278085329632970270358707320561838109111682654420208279273176391556496325408600201118894437254199746299199,
45077023030717711390281409107195289480579971593173781412610057779430521377842054448197843748280533632683772751228375395685153368539169179347479961721872499748480744361843883227177910373434671233967588306819726828069055315572164315515422279967320714446898447498399643099077701725178787100053948624307589153747,
49270886473877266152710849462743515903184110136321541080556921317027546657985817047943839620384287127558966363100834848944839972105022723254255958404757908862331882410065270530758346424188566379355200585606214605093908776085241117338032204584864006852175481052921952894063158803480918011878850461334093137454,
49699063640108499959245009444321151657286168218288389261784728026295634797343339120409700077336175651160939476524712118152160166564796167238510593437835113860860784568422889478539412443590689853327269533222853247334911243425602144221900326267675725376516201592145075641059178335807557049233159764436767590074,
45109947493315808477031356934123811071934136922705450293387568899019420862248430345504130412127263711425437110913912487913238689245027764038645680180766450883889944233720111783127444661213817720098885107082355900587382837552851303440835291189286306796769023361998564701135959404479407361760329577747682695317,
48330015691326934919522171896545920083098404388812403195743610491447347353606382020200159677671293205907133245026482582433374744036947892288069847138341496209778010820778461055429469715680035500246442447657579458604131301536090722065051099412283614704007797769498958767369352020146370632512052350381462986706,
47606094918913331369480462708745278251326305955790452019026233146766616226156277328160152520994928626978252555541049844636639837631866241476569280621843387444081714034710093111466827937530810719907470606765108255545274553185777545510525876704249071441628603402925168255563614691763201141864542293019097448738,
47103933916841812560208790671122823080478563485648541813748019287082446646644660201121683482847450703963932592122095424484626599416067425375799511044187350271340107269373360551739026714823205236286902076795209767716048470592258211876732340226527844981670499538810249922239253234626539535206586651145126462999,
48283582538521787642110748014731875358125421031267223542609085955306897362560168900475567003562727005581731096918745577262550609277933814905864455017712077014297666776886738120731286621354746913104700457226215488049248850634642611886073799323313357472297391374872814344150896198026656272083488368874176529926,
45293646092974377930016493495411397868223338652836887606072668544902510585667723502746605111674957351201843587058184634519178408530644952560842946486568261415960960314769732578760998530186351096401019526787948812050225179684103046406127118549908631512710402997343145558842240665299707357839811088173100679240,
47614128562635338714493085269695593177048528933436067246575979056689262914768692075528263394919181252914006648113865766596478785313851436833747569303978452965628707247996802229559138072977392915972806746195397017098037691768329087860815673547903212420400119815900102765124346004772136372401678018323662078641,
62226624110152068581420865166647194049630025059426322462647503894051340005071074019408282353526901489883093762063324932528440103010522971169578676297545850967719750269866792771465126522186642013362875354135755745357703036345356081339248174721157935333717229801914574526041205352755261381540210127755370807739,
46163139820664749901951451604911305172104163241146231265018155928440960851776985261436177537621769448666403893881714556003886318302955778353268365690685333913250417781530490202961092218834395584109579703418092717465046909175148010819229325197635757722926654881780725770947617618227055018103105888837061002776,
47606094928069289000845261800832363909902429390497214952776635210575774927495590718535144098852944884020811049607165201191791789543189150333027249399062449505590039783739530816480783176661429107443225980087368459353629615244552313323339215452531877305250761445593201712856055850029366011800863616207425340231,
45636471910019742143493824470954112560255867119396465647327828170817426325145867125355361660727834238792417285218662912446387116019343321956026572722422842100213389734675779440905913748573820317941208216042268685558519974535119851075548401386735309118111586144639495438972706187478341169674401170087304152599,
49025337552472752545126052101342285274422027235460322778450470297291555768017050199444980348329823907277242244425476078134566743998272348180570054801738135430112511024001388522125664607290839078628397076172510765953936407889594983038095119007864862106386528487906386731833951709566107084390994111650839887966,
44977988512851808275823387459718620180896620221310279578070977709839054368086437846949421181950446525005420280882256235309748728236635943633079401342025000473647227292772208013724613342136679992267423321151628481374678303107906542114505474301041565626441781664315349980405171132379041122857621771791212593248,
48313809779173503295065241731621714689592539728700171657896827517854483241138045857254992543813443087383059353380543210832137449614140963746142265998691595990218866839394499950706292752083970532438607107440034911622958729354651379685171613862597129584930523508869996311711031709407267293597861603690485761761,
49173214444999855100598155759759558972655062627376786623227885972847252107168488719932257668499200814690570219954553564443537918871474533750813357248878192008790015025489687185716023005155262219816277953220266199658451759886123824533812076782459746417476129223107863738241132748058208557772946819782286755335,
74147932692322689686572222050083818171058500583106242460965237842190505490077766094801245706239191395649801576537756908341182373718006271425072851221693552441467330353445608185115179660106033419358220258662329845958892467695225664027834573661511552335064123483838037560649486671272123078368348689590892217549,
45205911516959397498983072843856641814191960399864086127091558280301292690138358837563452547250293174460253487636625142815225482044574757160492289497454730821899523476870103862511656925221054567245255178743132338612479144406790379980474417826077855629193423819655092091455513528033769199036363249498561103276,
45107175123021766949367798714014529617247304365072648426414236876281745780837637620711448656265476278452166929086072737931846530805596218044477605723952039529951343879915899136175866865206583184609532034481512256906317657704375856636345046430937649025427893223624881399730392504990760963836180090918928826614,
74158961204533464543099648473340815571585454240802779541504086701276475803706142841169953734899751184957949015176240446693203916647099893509339661609421928610953017726750544548060669591659105655419354248709817565753370076453729857000080045680135372434460703393581481902524075166749881669749980941142354986400,
45267792260239829430720935425638210656961562741930427095627415231762941247051756849705101227008051907531042078718204351182616787516866629821825338740052296811740474974218890878663776642761562101172619237269119259610791838675197332900298712178079593810717850190413336977835744621264709988374363040422276286054,
62215675301060978544841009854698642696082320440526469552918473736917863770219152361876011072396875024295519909748501790205752480692500942499859046707850748312698056191275093027501794147698936258860837713638762811190030090849281351781360517685356859279097236168020074334555864779707117373510807422329204753051,
49827882431875871364417030564637684545195626372832792357999564132124026595376496829693031070574143445807049609876086123756899245213367579148890242385110034079046482214217893054529530813071899256393453507812806312938384029244460298439222245918766635391108678270008037990988852158639624307565870019116798428854,
44943359549471783507639209045280337095754036595256789497841409531703144422369792004281234263079113201089357448600933076129983170428288891306624688908390250497094444943571978342849102570373634836618349678580901655257137532892029375317881836985100250099317386721315042237539779283827300878341505914194004853161,
49835951150641200094612459559882339301152840043793767242184772392294016690038155301457386478694230916298879313717396414760612784617163898091515828975341805945589383322634220534336430908628785079138521295517552873656726691877656969752198393880716672927425405991816424616395825575953559775186945012828854355703,
49715256320145442362188335378415174383783116982436039325240557398305879259984193505308578447950691711959784532977886128742452599402775214537813941382478247508980552919087515113125450324848371587710273887220325703949325805606659219644046852576404959035892899843642443428252532539732275553841485970575422865504,
66933638269991315445677198036678904545676809705206841621108518159802770489838514404886706698644260185694075291985666257118454445832919701955093384938195171129298104454432132284885198524711555134674158385393190142084261115871913757228062130384641971668365133503655368812111794723927725045758083559326412282003,
45101450246544177187874585942764480951769612505382626331793393461973843819969081337927873910965880240467111605534024368007562894858782911562716132731227541898423393558118730193693492355613024742097269518203157240130177947847637821584832283889310754939053326989958816026300786669243962902775436803881584231485,
46303129298697108476113758872176595860285797958933944331844400146465632414316599846816045417644150497859678358252346132024877363654751805049799074243643835840983945075133097894620297011575531933618167353248788605945231449628542397552532066951621571532478765305217234362680451902524063381659951560718362788008,
45537586061827391303763739338180898188394375764196796424330321855827058206546893425412293890734451209495502343072988301530331437572123342986688307743826380290025365004296041724839589417968773885569185249229748955070256455562622088411966354643727970497119990022832387190139637916897605499754617086054808125693,
74608845411045934266099894722141401858298179185090843651059117290467728278111700444443852929210966836548774354943662480068841557433810985532555856126468860943388415334250839303095182772446251284559473265146506036601794214722007661602262198291445465339015777336497836067713604398379510113686298383079637829404,
48947204146826793464014262866446271312730738207109121428308618805228221393876431357090464203305816422308557051315193811859602225299420684417156302512584566276928798008681490583312417786041117288695362017977520080735751345441581929637329631026313459743552728324625495075898500395483468751364037645712258516644,
49641201857589283016147338914562680391769977307266112984327407015236029105915582518957329061083315799698820185889999031713686610822594530961627378264065183088511340697682535403992182847588533048944546934328004434774027249205563284180383471218963682016386141916986606965699521718947947300941607254487092723741,
45042162685558703783129493517361181713705351576174199516875562014883055545507241847866599606011879832463674147541733234745860514736177519562786146287625217178939787566066747565953873018698961047642113794094111471323838690464260972406437373167237219882700430047615179856032453481920904019204086660557471465497,
44972592141893954219111306001389968699050150391305645985932180202078776688367144306517640428440375192841804202139680536135528859551681948842774333474886268991930370903389830669840718237985798405754324767684990284272292183626004912934165311945941027676096505554561874529323735451736764545056208006815101305007,
49973289987577251311713627209535885216136852617212984820980201024529627027268136344772439075190115918216641122926897633158229494325601111635367353365213957523014942173663571418984746682112364604180690718458728468954718799989915004494831780488977475170612108896970072326778493878297524418012367123191364517898,
49835951078406357465349100308547754119708487298338243618624840252078859414719586661078344046813028785564616708640742375514458571446995306894360416052818776353858863316569783398226469045492379282706266244741051502561746372057679383448091109064547891008954011356407273872286199380077277053746874832081542715729,
45213981764992933303778882261049660280728213041482325605059929071282454283402293364760120641900090751011928211582708016980515303578132386324655192525010283464908460003868614599991975951499869466111334390348679666868726653011107712914780698636487895395085349173468838919880928395581919104633639675146040705120,
45205961010743731391575898876322162547919148620447526466261910316817733816876699689223676530318347043943528360843209074372545439161076372263194407836289127892158162212308647930256481014897761625267709325425411703239343041001999400205046664458746969061050517295495148535341422956392046377891340388513384442442,
45886105119978994896087836485145601385257706961667355925553977214652900405252953755987959616310355577055821824245995541591360273025014188683038156139943148523208981506825937487707687042259581556937375203375028252361364861300822741004782164886010525488684540386481741956351920106537393682358011183810898609866,
49655962558697489842886031073498212603899112868749115370436721784040471566425565883863424209392278836345536494771632663461406166345681414388924931781058311489095395916369660366220064453503511554670596531668976435298315394433090433809707121813607775801734110904064042288897803620298348461887548367728548890417,
47016140203389462717647775547927346502845393682211226951888114215493595343292501509955242064087996087328529547717342650765988326324469571263094926666511688345655099724437296987343099688457828414328969241106419241443564595041395678222291096269872093761225679919004946690836042983301931961682194402416981055639,
47280070349519879017698963339778462696099631479319035239518949042691587700893269339909118843344885974406003169652394196176464313333722731681781814140183934032566137619727941976693089001786697229169188188026100172933187444537965441417455659304239205334317346624284665381914688196929560357233041820174288797888,
47595156490501211177913834332703355598390105919453420352186371230581410856325027274073041292140350978200876834666150555747024875458354878004932132864137573771516543473955334138731283029946052692589893471482577290520698608192664906962185851245772619589562232316817391290425013601477635893764972954458654562461,
47900690315716377241285162312078732086446884939202564305168714792878408304929631222746009040646334986812122752496694239536513266777057105311099039182528416739283293548482225469548387651017218528064759983678401250213978967391813317743948270585043347543370035741328721210075133278759756418288501623188123371201,
45107174509583302329500916220621982099638259144131301931994927272659022910064437591781398202419575384780090426598496056993637864049259648664785732929006809585650409677558572139636080750861781836823448924634462644426359786719976078554892155078705344831896032033592249484413616670089505989609924255503590721332,
46623953479391183688969404315467331865368072048352103857312973230523106749471832642620550362307878840296654707183157372828465902119615447291514646685440488228263809511415140031004824515622418459528879310364360376031059133550499243285917253242207821555547322832724678038674796156628227236171627757960531510076,
45246892816923825418187213284022253362575591597824894280243954586255079634413115197974048594285520920709692070940993787004135670718739346366141646298555815271389557131558720652968136219045134870769252031631315728761252895482303616436138232602064602064470447552655719476236508931043433230112815752867839741693,
48627304240922486325279597683617752036242585085564187106736075088604512675815145491733076137862090234018603381744080336947917844817803829747767869487717281782951452909726218654780524584659150025238744926356402920767220557768925672713207218012112126009711797396344686443443058448766202189802191743955540689360,
49674686836854887004339258399779430613681008037464771448443641631714940574802579408998176864359245637849685904467971545528208653312763252184153341281558817741141279270545856148445241068234576934143434326977975174373820747789994938961862385302535076211647692001908079963794814227575740950931427017941811177878,
47142315029429217361166380595591496823840385533297094903132886518008634670671265113312899658516693935506250275133017962924404261772445807417704545003429922164859842108827658232936078888380433853433023261109668448238723321123939634803615531218720392447132511675677857279992178144917635789917836751062442954103,
48804700186492006477980510556098236561661139739833563906993970233256561519191263477461787192659012420646126340625297519080502873333615442757403456952447611903161510365343803343725891589850737052064329123786030275520424279859427331011540855558375303949776431919144107842304713938175414364247571686985225715935,
55484020581943254503045241262912179913232721348458325268810841924288020684411753836671952140395546194981117149867209892746793633299004635500316643804029979245103213745910767537753155343564030017279669553523789911275135680673459532841991945890449704557792372723873170871053294759553279514317394444893194086991,
46322191880105759308912498064032162126195908670794135108407157263355856112586136174649939708255403114842637718083567846210920683051694807346218578959453796968913091523581506080674881349244711084438195640048633641105512125283065853656485269360490778221635916250796046776382521818956529077896932725255625818715,
49608279086217255126951901131937655551121062655087436638414456215187216669610440034386543099415425955564811283275068763027430544568380731607739118072543568629476279037221316225372975259274130448491289111926596136386942866570561585578265271706767702837424399078102037145355282256277967009821122007941715837547,
47578465241720390725745022790990632771278270248386012065346557477455127172356914648444036512759249981098379527445597352100003642319323572884031855006620328771011794884587249158631573088465614020995378185805463561853464603890546478097487141838345402126616718348450486758383449928709719974524345904571748253733,
46596413535851487600416765910803147743341103071545626490427771217665892398326396348415726163776846910524298849919241973681196649744471499140813508163082774767041062264723085967009104181906904886360909074646021441442356704402990736335935023057982890199290192095603403400828810348345816378663019121898975168293,
46121960408116985361595025996248669562495317655013363384123235195657224461118957610594159569467779899462792467968314161970493661222461959747553558892705426100225684277006853215482604251913377450165111478482559637917788431229812803184004220232932096036482489913945171250366272987562917652448968724842268377602,
49690727320678815932121599379573726420032217705337720317254147725216460703378926407389522942487832489683212252264789041518286955245556195284589436744597072818804955160102032270453086467200092592328969865844751374716487452972221246301068147332602762070570247288107477506637670515294148204798658968955977008329,
54727130838341209682994180780582952835450891976959238492610301708462389021102452311036402054013627591912014112169106438714420885607862567176582047811867984264301520325685812348861601719656301053811285124968298662559969459835147400573108466992470313799029345011199580472613574490376054915084657595221122368437,
45781848181316038331937741072759568091098604506294719791037486205045258200048557007947184319575576629766018204757518951681081780617544960479370465973273962576462198678239583206507791515141507630270883253048991403285069971317138364133011574579138798999246448005437078550721109041416913143561069950844211578637,
55494993368525136550038678856615358715319795292785528948977764551420417429513280206960901247748413374719172875904756653165590455726158565514530893453352801673851794149965392320782502269502221965083317851241313581573861100006775950963076567958185718816248463393141192160415378046492948507288357669166870479793,
45653426861499331924140088088494815506243647927187951652242809422890027585798026088732906995669239519670386319250222749454073783170159866646694651555163932697968598871451922193557810573036167024403240604430931965223697397610104576163740035256764920609741893653446663332475212878790970037033754940920849777341,
74584164213060800853941063353619230052754013750218885780517386359845832594643105307505059223772725864699850269785115462522669357479302563741194618169190831913420414596534347726084557452233616025006247573377840507054333010879657079351650455789783630770150373078423722073095692842357554205237933428456157986903,
49690727320678815932121599379573726420074648068950566702579622080309294637938491932114586716514918409788289831215873702118299246501739032480296067095717376991922975755017984535363737874147944370208774906560281325466171723299229932205325948166691557063076717408114463280078891547965136953581324156877778224098,
54727130919436830003055437407739607808840566478445015094779053818953708707578845239111423512576474966975926097240048763988814725510460754832754459589797512638337173804502302510313804817001479017677970048409145069638788372937851976652336597904393257604851483340034346109657774075966517641852927560900892574645,
45523870751563669500011689935877133941563577494067952087904658727269652440607103824136855197623428517336286746010092700832085027609420066353038025978304769398332185767617072227338248688541471072302427746182355147699909795415467688408860141636519521505170819170857204912690800450079921912231891421529806489357,
62237477821627303648949148819631116017806381159733410892670877764066126116579292780744909515930080805848652879431233615715525505616844921687459015117184405202174323335571540590899575597005530204875399052830504523787774999658288025655345128550949975028583809523296374773763083089638970460020510102263571251613,
45654131048340515652167339058935689162600596209420571304340866083068961594809663083418037853534905831423337740112008917436051321253504402728604858091897537849422144240163719569406721461713345909339208116474481720813037555476816693683119441813385898680899159231169411900967012481197199988647652225766716948678,
48286191984441914374358421368874466298504424691003478515508825282053090368374222975129240432256036310929356969842235910006299062263252432700862214937559903430031342089060990325034307781394187723135260165356386118129041308454065520643012632942865303063321410811099067128402316235055346307800727699292552020055,
46168563330227119607391796355322319983516864060508654407926863787406542329582448682339292486968223597290223959949105714651300632364362968781803011391470054194320744383164991031614223171854066560353649381670705827533545756656296730478386388215101117376352498541546590109521481208897282523138108047870439244760,
55346806719298124065503622646433000538902366848507657608373192918301103374024866376224876593204699613194835518851627120591235502515728357390377399599700102136200625366637418402657834333463163863054964976383862871215756101768504454523502367253799149346075305852135918223727831780967805429898140348611629219939,
49966686995977556695886759660696214805025703368981242531200070439597648268361053431403803247149512456163961632937197379341043439798565741685331001260867672425678732717026601372969716605809563525230519167896533349306135632474363539811983324997102397349312349223409351507361662081569198685583434156686190756152,
55451100485980074217872754295203762701541351284682603284818787323841507381878687029098061923701650946450463743449175994574952769625530961636805659449983410145299571050461708906616985120883861049949986395730700146929268562207694872694516253470056773791201862409679339492830162417874177073505510181292672100931,
49646693842325653033754382961502908803415223741891993886583505486068719747607726920754177661524134682778472011407453988495743849820557259341491418386896263281519203144790387883996619341852603669650763255275018724601967608911074195500753339956983614568465184082019983742817965843988281121625475025293761692277,
70505124045582249080934013603287953931286232637332149941522833252810348154865428961048438641396891020215358821272157577382804100973074258029113648337679785131970854491801178058164790867432173569329262124553131963114365284907948427807844449069641406368194714486712434496648994130118907502494262914429723100103,
45817483195443560393076578151844356799443090597876442746393960123211055775494138662543967870204349229820765089238356639495155636754680342227752814143863119106829521798679079300442049400813267433805890506162778207441977385840473581452955923834174554797392022041270408240378599381296168048086953545762696314920,
66933638197151896500932534196763846523335929969823131503056573513991940428290322887169832059180834475131775131514548236313285601948453971845010423927290936529368057748608668510764537727107061588038713929829425558819362018037117571232935941316862864310572320058099154585489120019881439912566649828838040732603,
45902430732213731760345555672591329007012697246930591936693891959233914292863769434155932246516241896398375083248865433123668596420814937386209419621774192618307203172526818692975574255641864828536224919925392178708945465687823671307251027736733605808860492791909739249038725456742442833316156530200153243883,
47551268511329326068431193183420899962721679476744557644811608256404691642534236890623182347078651809230894352448302884573817503542780226317363869024965599038553674523025803336898756654801881055958739381534235043909182517631136330093965252782406995021992150239482573850286483259182506723675242634334604936149,
49443705239553347180326320151115285041663633546978822744798785907585259502712418070683347109897760373361113013493243499020885240407579948447807207162402357469823515042648067220865725915441910120474427487691172605590423835542151124295388408460862852791617316958291018101631724901008300678352485333560642651820,
47622357415250601243191782934662703553697333047212670554271250386909960290049851377794064897649065328747249324707796549608401858478070355291422833751322459593670501615204820947112398654436489375070496243161322301090322781560993824215077990639202171789417950991735051417425629494628170384782092655337595937901,
48603355861618850838176144280630856972013556719532162099044734814647486689631596279902392041674734076988846660760391806985741210397273485207788226777665109156217817328315392259488136344167420647602439065620314993451754515461383009854863545442379481382342442205182333627906497985198109299119248825309883303717,
55467560035789800108842632620490216716474472427137396253140130083963242860863058122151994727151120056520137546584341462627252674502759213330597223881722818773305615017306703532103998019781856645977911712304572730024971261599360771547632238351361234090996397299998307556860471888453590463717206069187291480730,
47721214793024164626542304569311746287119306287205293978435142886412842160814195410873378655530665104516312067230419509602277609484700506071753659491367479428354891795997557020265655250403943767687650990178476162395358468502655034778434029000123412762064289560492869308022069695311996123211664676290983838066,
44943377614399645200462952930458563787439904124682220481835382844781648293450600191002139263067804073853298806151204039184897614811928181255547659246792808508106653107768671499955431781378697413793896394057396614479672871787102101717368744595636890693065350615923819488647662048773282975556488955633770110535,
49830469119938216490415575743263876861114301752078788601042559925298944399605077647554736273502369927166254278998766502585397276238310122439523917300418790902669318613132595691004519404765612930142281348146802072972047983939234365860797231349794998415508589323737450875271796357937273108521993128140281005799,
47156017271802916722216022936801158061115686606473136236106262965187505434058202069319495477247829896066928034424620916578435668899552004954468110020909001671887789981848008358393571032652121258912704623267646620412097468633927720177076687050894535180763446549223427927542314257571002811416484741943942027359,
45574443286909334675652454282346290080792420851802413109851623995553130098746636280558956258340457422754343114015621843320901242501311273690111477326157458010362174524006769213015511567066857739528658424662727739807183982704847929196789129510251508845059535709495432974706428551387453900738273005378431336790,
45664064463452969601034494692905185667170071686757857723062971964880333566558318352329030072558735697991987819831893107014403609467082436569443945919682167859434447689230598640831507347829019370329861353346129223996876761795886866331000214328584397577102546129054945580131095676546692099788441169186189837107,
48601608624888529742919454479987058450185319839528096603947231965473999660459862439841521455540528892144321075277309723869041432293808564665535560801705889419279042279647908856266157357955118856826924487103433368711549567779011611564251328726743388266648372514129303483801467801123368096859289607660884116512,
44942969788940962367471342920745271651885537182526923596988886652258227131860464348660058613018824509973470829958452009240441734344399274633814539209009052864277660335714443722171766412833403845522076138945686534923897870406307723024829866550851604338172318625260792834022277519440446686264014570608158491290,
55308666519864487784945502468434605310372391446760873535275950558694262382450977240578059423822305912832141878191339455781103990829425146456988268483606327931032389776222727423431931592660657529607788911703486999413122997676590694075135958283834099802031980074574767703485909102035613203531033358754996897445,
49469746416413205062483995237550719591980008554143953301312135022118913785008755802146184494106214859025249774249315700048874259426969166602921939704459926646182305402974857005318476968352143128458066178174121919828565591348472243357236902832783358332164101618514850212948750626062960038958690919430908692284,
45329101887930475058908174760932120698183912043028829569964552520244911612635163674199180916953397207447970174737607834591525258490125402223615310885125530729504939745262526439930379950890937500244577257167554142351307439918098386808403009737464368022961074518554091879532407672525453728382862044913314784605,
48053080427760831505246325292154534145723084484613524754429162665368226816311099848789336907225208094050819068423489272231376856100415806651742404041340986862079983487864401145603762917849888128237420283809452959585934518561581627125949566462597067474966975785419678488589039646944547622149014780933725275308,
46135596864408666389583448347866622241008764940473622284567778045280161729399402305201852535320716425549013836897680560801939959044184060073657726575505509257567342109949936669445646040702625321324815967954460943128851995546606173551356793724562929245691663872806954423950907536687780083085464023476874043435,
45049324201933532903093579260355310762856127135762701120557025384868764784698365693080865837434340438193845936004839197014921637542397078308861405469990491994174244296372951565990711923103895733101414666963613335344133003476756573923368174544008192998099952813396993602189077425971060832428142143126622470448,
49610060804813674099719346007865505409697592691230613992679810981938513705827280203318154407034980463224178082676483129096682037529186269982710584188284040308236125193083482154695570845507110386957465554329713106234353819893094572987104821947971633305370318317334066797164176967193012442785490361289129164985,
45754506557920548548550787154248204266986359876354792957336747472829734340436727671909484849793524401692514601496951905688269216997191594562916484622539070350275555020695979093090819279460706836427089927855139847613047932290525829893754109843968419634853148813883866616707539289910405974264404627732011171877,
48595127515411381440868463138725116139519299660379542787647366183016603863883096828248967837464715160805014569078737245975168152692075023082273353936019795871110726491306594850449874855992325903477986416636408825290477868433003930889344341092703730586389052353702582325373115889530246565293858522660959274474,
46036845282925976661319833817970244210605447120242716230709685702391918474948240268461043820842894922457318315948149910487217204786172249404357824135112538522261835560369568682725240246033490083067440935432674699169874895278156650922385374936059928539982443555272675311021820260380912717309085251564721219991,
49961202378874526905135904246300388868071967744732309959873075374666899048984528544271818415656823818104920523324460374330373783494227344594015770303703559023687791795826708349870197023761497809312446662561105237381039877110062257964331165916971962983504506298260481205467974182213101292925743722358016557359,
66900830183187328041442333617168747058162014902490093115844082533146232572832078430178735563973844474361852146513932420647897400890066351203348917879470236746028683564058376446967875032125070352098089440546911041426267731026392036009011307883558667395632267761014396376557879904435125691487257601823299634112,
49348282544475686010509813349676893202333486572560059602836580822732597425638295307183878002767940407570423319317267087583175088950385969452773826985361046382243910097844602457681211905447274030780422627639763038715108007594786611612307338750363905429828747931161847168825340664439057012837749041196596446976,
73917511906696158937059738019960971349565612069562794763356404080025161682585128059769040441106921979414979927101506978877339010948895385533150977817151480618188356337475943086677816433963595972572887253928677409506136038192057870436384341606499737127808877678985674796689082401890517250306251782790809889259,
45913477976665326066599061250191040979855196012641156886012932755833940453604149519805522775909232203913521296506654261050218042246675007020171444987489965935781169230109441394941857379874420588496579231580812135819889203230580173155402307267026933874264687111384406219364158734609008963581674597503739938200,
62050941799102250834346152181457445657306634106522262256478545770955107722369794968466412997620669305922247578662767041868909227623110556693833052854925899257133070374983460295396025851879444746839967651872140648200935334100467069867884406492411802414009897093229605882831972800143585787113432458469360813017,
45986013594215797493896397203076169146822083388341960152169900757509251027482184015260672902253902089866873557549711175849778368985322714591813084939708339510903121851013754639416033911062650588860321425726594243792390828388351562742100232456269924372146436069936352094893486236868549560599607733258130490326,
61837147296774007179286941304462517153449207921763875140336449886098140562282992815168873596401268528001472119429487027743668052296775748086107294102784073923391299306256320787011365856662488075689723420551599761389765480249779662477702462478247722498988271876084137945587132151104343823669831045965360087558,
47428572068101789963846740822692045206602243636660725605930913719930810452373102705908826272204161775764120067527910557519680675081916029951288229088151273028267347101880099893354476217896646887345666906264982653638425654278471349698284494339175937615535666588061117189927513940832645809520408514653749266186,
47213746977173160391204054779230461728468259541903119505755668682335057026089553461394243290105604811069875241652179854776146831020257358183001069247605580774297397374389332684419917311089356545394370849650438774855072384982511006131156553601788348909218365791756186379522339912881958106918129799197918353733,
74756959376676162776404579872427429370563019888879769002864236985841865722789244428102329711076373797917004131510190049539315723847646295353331661372878380071225986597389227298642026832170554331783909021530113915122075764033770354209517614285935440972619946379606329991655971280777154407730937650046791303886,
45880590700170091958524972464742300866573659005007680894029815149542948418567130312995498580726520066085151580153629432913835315060781022084438044437979163873115128435910124316893046990661039042576557844379490159088052277848744150641891025911091681881719259272480225472820068096404995323652733115583391909578,
47397414272772809755947024133308896699342042446851427739643258320900139407949087998858549625217549456370945551091042836709931314950748061089573278417980492273553040463149365931057688460991739215131332129919691340416752796548972061847332244641847541961071789780455412680650611221504216145171940414464738657231,
49974288010494663832009754276956676888010790449687206461828647573825817534142990549077242867628087529810445813149635860927373951711814370440490062089195905490510311521407927562208959471465779581002360721471583325553133550766042371459971365570543215673495175000883718017306052960061590583646085497018720993605,
45033094191900366641465137939437491825116711761018576774147429066791009893274520311805883839217462783869002650298131221600101397548651364648420717229092800455120912816787167601775528715188833676106430334131908099386865516078489835456132118165019415041303023928488491811150296871372066625431881574409103726929,
45458035103070811360852071622635341419215051464029788157182834488932201577880114398174262568682358041390883656942505780447654771677408657877158381395677879966010963068227650823079209630094287560292320771451537759753140807887009488445777354661412602137016120385925876251151696788943116773263875084841188507717,
46418166745956038438095415709289150268206591994686808941670844073294821868334984526672894042696486173585406508272600059264524070862303646145367985743363047135382088686665750647942444146070333375957440938157372408406884014542010940636944491973364788497849560205293350249203053106107525280458348412171741479665,
47825865022023065167127341286225788004913303786865368377514274242727968222455169623786578280249493802202509624455538430821843191073921389297909289489578231360095016439752272273243648421003047895313238086850634781063273801815614256531537931412772676758797618061236554191419670236976610613817921912802766669295,
45189244810855580121309950992259767314686198640955756782631574111465988431451614297207964018015841948608119314540096512180755724181089600185935476348231483028744051022994162093432820353101754246663209079939990885982332618374220127206745758785438429177218484122860504198670538175954648471969502540203959607061,
46297512534046294024765795692263431444653390442274628017091291868629324856499566318221224603391797792656653763791181956559227571052613890570211141543960149446061294395656437971479675611878195840029116068843525431522937637647657425104707928822154329466768918952975042485573339870930080519783795194683794932409,
49476621983960358196179364251110653543862561135971133710575460082161883484717890920605209931759025056959357806901254969695004534984534765785657766467336786710050887677633614945541939060180245184729202477744885860546771827424464521936852429417459665837557491401816747734804498241582501992769054769211908031180,
46911985548644334815207666239475870492660812154516657751840044708056722091627512436778069916165716818282669118490183118453865624674397235078233715720242122982895676331323615249613292983685432334779959295142364610434771073875071696169729116579499891669386312018037969563102970996687833253944256020372591075293,
48843020681826207094211766701995545470611230011184457374593528441766241982533326896834110534361651537135349064350532227774425156081810095317800890811507304359413319478293882426592738649396154558371376646416678723189771705437201633815657777849919507224289985207131903050194666215319630490397986406114544894111,
74762443055634278534188032159094288614222193847507121982247917081489659382459199832299820273444269592780011107094582998831976856661820343125814497472079198615419093255760457399031609856336317596244590450593019243096326985279573032760899198289025667757346268686713149377760512499120793063308332263220184722027,
45301677214481994974768224487697992697281112197981055303818986890350497610802655496785725597767403033959334657061456758192061028567020357731705308180327660347323230456363376800232044583072802754700751943925676132749365656584479240142531627521315733813736952836488533029580547024127591059974512540010688628418,
45123683558173286531545104221168790300022675072561115477380423794966583868010378676013472910940597705255788060657547108545316414376673105683713666294263180127086546263557498851627586300293037169190613017490245580016057394644810636820233019010513070538951371861531490793458887978178498955708259205863875003063,
47622346691278973481389505643994911154768756588760759826241889832258098337881811668672786496507286676645600812754560153377213804418730845698703859687331294986144014122051367543362539218121265733366794110262016956868942852911842234200466306022098709156715231274146944310440171503236434752801119990192640442566,
66610043033221825058347220791464903344231422992339509509480940603195817093680106085398521306174537650023163056391971193253989719004498883703317159905905437433584339505918756966135527279543712814765157837868490470721725468745034709770732615334443408621780612529633022685688558925375349447033503873753876618281,
47101167763322945335036666659768236785436487514197438107392230648898132529502310416694702661339312812947800090531255038087899333349719489717667782251191106189254763893414728839532708979321388742043282680168068156535822754128488225153728167638500161380759231721240371758748363650300503350124553574242144405001,
46632277599792123701949909977632526227433832912887940330291294801056640405931696777241227349091966922425859550555767077860519697217999651407825226975725974179203635561016159645855772271221431633984972464377106979934886558946149910006734693827153072717939288507325259528801217436618504050097756511368846311698,
49908302166691765741271006086523635909373366791154107694580179332245961159242221863811760247473497737551426968235009178257448971200809568199310353714222997719352369891953212611953960149006578430267994312089719803428818284236071236394152395650581135766046135666772670161546392415557175313085543778849682129696,
46711618685444395504630645397384727631064513034016232332721388620429594433211846781079493803620796203049023497313057890267300887405896066377634971401166458430941714961720738255553520300396369697684337376206164628536055287145539325644761233636966370263606483376991612103794202684646428673403025688356444034257,
44953301791885097813549550874131581036305695370100056245332196439121660834759851835252778802611699037243840847919506597237852024964433418621043729829337319912280864485114800568370589739838109881877317876435411895852898897623155392531192365638801533278766830766356031091599470254326823008526215801696047711117,
47605898031637805667957201256986590767129735752433067203978870180418506254410335743239226743287516676229582819300591422620875540852715608948417501416347075481142861847019824545100238638796301108786295477256934269981172358903250316674663998863626295413226496508343463402972061473060894125776110151317773877369,
48549513044141234116722828667826827852900904269271465877120663812477975461579721464766883108772385620578234235120624429546452094092445570081780180533498984027824550321771011533569232648263331229934505126596682875139495892473062854710321232036998530449295458840345623271053295380063513104014993033435406336345,
45820233290367316317110546642585329713357766689293939184989118648367450650904654435294536484856258522823533927173003445314158531374989749098587522697496072671737135813142591009058952226473567891372302422708224268720383429430329639055392566380387521783923399364350196835083816275820852268621781268419602819403,
49923877869806066563200987083831176876623884130392288908756885945239423341202539722778268541875990425788382299821099507797372391799851479933950639670255155051062691793366310535538724240947042269347990752554834255195947340966830447329599077863621188104767346700925143594573468366553305498379598204199036911710,
46034121070422047713835909200564637647113436128994189654920636786812313154585294449040548946076877024601300453738606807010628467784368038306126218712634544999068169525355217464781748887645673951118022877252846716352432223756197013298635455687567659526028406250522358720894357705751447847309813046901849047132,
67301213358371732773256208149499357050328245494216233327625020827746674171327915511021338461539464384918719251445876236336902460501403527549125816175740368642245771444934494914473450429028219859935345622363568386637568234160474085838911510785784865182169297536899833293915499140110730911213789711853742654728,
45562268931540606641691297691539790642522146438669146827671799981156179031181636834578110655285281087326209573776525106815278336108970240316308598661820379240109305908312648689688074442759676276070615207888466828218796828565904494388720043642491110065246487946949594638971136252928494402190285976700222652519,
46464735334836121755003697139773983818469916350085360820902393061017883783595518013146441333548494216536891045127156725797039346070965032853893535731079562646342032049600863790725168120973311251228213317932041721848471179373824877653857666846136537670254318758950586587638180428761514584629656169848063099687,
45518446587022854070143692286346269121795302960713598019304655664267786923897993759712386649055740534538874191144673585139934316642738637571665560166868347301260648529385879614206764289372897835462462388953669292146989355901433870762414446803597074131604810246824961182844071873828753661982177848282297222232,
66917178815256489123386667992063236338117201290091123296762370405634500724014901809595936258050551715522719406009483397855754206436266239552914913798596877838078551580825092663062746238324437977442314462694800246024150579599814769301497538635823737366236795815768769374835787850197272965431368628710609633354,
62692834984317714659934608573875390391788149319701035006029385928105813891733037546270938810145032672147138930369287857470920497457586826796687270940674867767178173101241598609998653851994690812246462604215697028201464768937325201203406502154187335495924392457945871989574686580505034949270588896971762910264,
46083492073236333837550225092546909868645288274795091500301724353459160003240508781642527952096456923721053939772158225813338286633600480648372714891357639691086560849330693920393510146140382546014978492614230010640174655344373346850404596589928284301842417431471393674948406058159394016300958510692761976963,
45200425161957223445901464620899742500975446277929979138790609345823472465219041259330791699963367778400148824171171550769388050784351241856479524533851595725960896304544315841445713902140492991743694052740679079021499473713354170955024185373693495980210189066937125378139478825912140028511960068824461346656,
47348140608589534619183542455605925724988120807172641667972136021823304702472103957865269310968521273665559165378355586505607775110603085194961304113796749060595358683751047412475336425432389959468351920844930067381155690337627763221516859481470410476993026799674172978879948610352278077897942510296005477827,
49697394783002244976453327025000130712116548348230068575365841702422633824067103591662642659130791869026688109091939701816461764277272997687428703565240482734418833761218325991839628637798765080189064582637551106275079337339989171633491287822181771419248002658499911080335679133741793682065766802493409761473,
47238522511101878832334077484552646923558051042505974730535894986867051712080882061909067381152530109517810537515077807085376296292248396797677699064348241699126793885828195646360298969845934113719596215616794716116486814869148107696461550982498487036744220359674183347547543529947232194258285299450902126405,
48812946785301426035178635614709851700725769146953803914451666108780207484357709211457131728794866581231582242502318015915465493848251756382186608036655214685736241662528282523115869954307616514522908548439078918018847964971950451812872626670916486971628268132731840305620391716999203869562611515814304793659,
62702523696564222505603325158557935754847462854598480103219601108571611710593124884566624064926995702755248781547107118629206527176024849841872901149786183987724993312907416875232142780083887230400055338252651119883628239657956657715102245327805620010491227253198020868509289454639806433789918145136317753936,
50014891490540279569278931539265251793043692960461314022998606883201908659857677348703136718384068193867185937814018178293793273168357745649773961627160068671663115623477974612838988617456059547175103003451554209004442260922594432064396163645413726959765919232186299872983444285308505817554729631067911749705,
45929913689093803158022572309192874621199347127643961595330302119614725067561676620828638107389033146161558231967121451823463525136051387013449589619366066948691558899372585465939383345203908419071212924420495326042770035733938473969247855624642775951684262127820046146147415241374896801247531177230850559731,
45680360745045022251500754679097196552437609908449348437721395200206164671427997484220862294146235128948485597324035486093430547869629625153497019393985095166173387969918013805060652775736174949193367108295709272369773834272434505222905797436069348482153622872658245245789869851754474689049523265594566115503,
62223762734008795659234210292637318594413985846104393205021222847855719908666857869834934001065733472064992183139445860111392508592753027951517416709448268380279998898133980433868674669349704651749753830730753940788162744897678421511786530550751477598479605745277720145470623701765115740075490394395043987543,
45135743042717995301416648654366876985102053090596381399604290035616723177344160240937120703768023089941473024447691288061645964500990586939581166900755969399061425584034111439738163012178665030109975756189480730992659850420337726971527782620423312850600006379921210157129802596527856440494351183174963299134,
54397952044382702591916283300675527509376573027784543080464812117971627666412171745180574553769936394196864849810782541690962032984429440202568429267965246176969484776041915516968878455111429650072839370026961718938473682486191437103140472776794813597852379958248164699204304896416639699611095350175274582071,
45458150440497103107751111635290779671625542226512941530476215863525081372626331595480911144981744287957221724799474640103361557760182440884239882773411459834541132115454670780342601218494725879833789193219957738345037282634719646066082941277630485657222556450186793688177765561890333203576086089759478040271,
45433399100913823059892278896464376512617179923997113693175261706623309878609336165339768597191250256433972356272332549585435514817848430350001374998466752906047890223926129206020432497013653202692219295962632964130595966822101517651040883337498731127034550506073128329372186173643241913327610724908287410929,
71348856377124725483489515047208283709760678743543818738787855819885564819810252857227115182275400496166441006712757154839172105053112999751824275052738049217872837949372274502087664394198180646184744974440861576712675726658618163986816102116727167715396948491461251173354471097837303191847051319683415244868,
45447246331924945266658306527679607378713607555433922854397899642124056860034142168048419173162703326456175036886394737862575980887251862063601505020866087574010718151781216594176897516736148539759863658020335898583141208752536476675472808451729112644010226799027274399524049239662710778488724460303289592394,
50023111970331806413318885670309388292438023045169004767094172981234237986134522663928536309209401640712215402740515988879625687494168806404955599558600613959039729969735901048253011046557387862762255340722962112331368730702784275279370793792516310845032733047935306821509782122129866884700623684183753131147,
73931229215799562220539252023913188332628992283809924290615553165671696217002157134163366246458351431692159096540089671565369601138154445797980510488840081780205366024830056612489129466550815428968013595651048487506189498361645296889399206001567762009393233059061037312269865348627791166082888830497298763465,
46566378493032564025335244892557242135184593178554038007923079840771324328822221108714858949333638703742889871008285989703927360467689297479028506117177854045021686095994751980154255296447567415793578201841070447835887227375389899568786738809516219626668840564040162654283001999849447637824979016056776296236,
66922665368664165798905526657368736064188631890176857118395985228256237844280729872790507178407803153056582355295763300598221837270795158982020734394625148658472108566212320196325514950555344071109753892837108245049042790741456236006831962990860554063191880663949151085536942201866858149113163658387174146806,
49697395787173688433819159624410768011627913011280308386808535151493928506543826706256509290883619139848990644665011392669762600612279210050548190223182171621601168188660171682024542529901945213200221747407759969137776044926710749876780873024091067888109555790722110048264339910404849630071735804038806078700,
48313809889402439441859515799914871665667144492710757129367660782645110504223535297773029382615281715790055071024807826255276664449456357458744991183900616241932498135320759052012570088487731131390418107785637495290154128068503665232239142381795890520148707066499805257966184894986229935946471465308596870981,
45833905740103263484778421215166525577923591664354973922987114595872192498526457555789730773050683068819194058652039031012775293816208658491511933936987889593020008738867122551639161650956232074190496621912919167308245880011999951085198205963416813204610785476706786464833027041541599371366565282445190678021,
74737707501346194773573178487087132672561875226572126128547164091176023170058524046801936696569009189897824684691792052057731373346033936735178771838656634102987053612825977414863091355490462982659473670768760566384928985495125054030544548082775426554988248650661762016087134661306426250777414416851379651521,
45077023030973662876140947167605850845263182083032556344632121397227921522437380011779099602287916443820739557758401769291858698244725411605386395324079029769378766407161784973485489432832934244846930661577600367201518012264317507571808418266481639166990673746491783753278155998986939849426857154898290967385,
45394943500725603393116640912763180454966928463766300875004153923487463467696988125614461127668372869281574415350875817283483370406019664444691084354951112129672667966207183149514688774437853783862737603266614529910583637211037162735699359151289392336987172702773093713198801623982187593538221811159606806223,
47515371968550575106310081450628532925863626103220924730176741526680287959233211233656180218028531489886347543081733796736554459919082644191061216853680160212846943854382176009777538649579024973735926117950253649085837135169041220255832063397031976520712545069407922608875087024206012068210474677328887054389,
47156017335372855505859300448653897896503903903190378928125791977225952627087666918497847743409971352600795137663290891306354183301351022048936846022085249809541490234598920883924644572455025803968133331010101114601771083160654383974477283396822751267496482232412659228089651885869020068744550692905821405510,
49667221435378352359864392353179900439399635186743750761425534817692955992637608927496999394597686659149668115702105498326816329533660179325036758888041548784866670669498129724545513036595029099247490852990901012518106897989761408451856295793900660539324128246161734605901632827794203507398281959434553114966,
62231991190710841735357466209232670704579092922331364268335364163289244104375172885224749225643590768716736884573004599250967542682971753689407973064604366277911250969225187532338000423792756003862667659406802273096627168642543519398686732635943557410446114758261697359841649372403145542825657470630692455335,
66788196800094095818301008300200850620492743562223852756613226339734248752500958841590907396950367833804497562035869767595549068470498103983807579122679874537080968169630481267275094628861885836295137196092065232290730870645565877364739051967879168840607556165718369669865122513062996012660224240778849895900,
45548619766671514791970055281714629114677459668025975962297239088372189151858474542463603701957466553057340544695132291061950369238262172616745488404203043306841174468700596083620968297135267215033860358697116621736146774372969476794479518677780077496312293329434136430816695619539092162460709034844551094036,
45482718542677201768479225614706315813706487938924127843860957288327508844260171573095756751491252972866902759593094252632168062467770232163427629760010948587677648388522031526082693942794026004024383599460346915564432303571301352207703827124903913895956852061500813357201792022040973234469667971323657797714,
45672109279183925753698422400366832763779637681741644377070392083699156734478462080932459884344015945357866301516949000571369629152089349714786031527078630913663531858699637981130286000847577486338812907417006426240856409748379094850003254493255146835582971350724073444582397219417540862717274495601244194097,
47320606853801834150129796150578818862574833770720727099914630642539613428578273109530846976879734559138939635283789731135406848878927860251683404196988782287565839624327367443341780473424833764350480639690474553618529013867028828456940975587297064927715183732999296072689366861141391415552478227342312439897,
45836726487196391776015169709830109757824160580401332668204507817582846829437470068692208261971342880493092456193773912257085323753127120283582242983467611819500157456334071733205639471719007676898481258637248811819527677783200630588158191058944998955089486997370830833109541923185810881856583208960465584627,
45167296463468472752662044183843277770075957685470639479434404056363295505515881349910792706218806286587666815480728314227819533756233609728806118967031497545697255187047261006832714991427250937194165275046767650129501051921026722508781372287042548610721596842002884748343330932588144881880976296758878848888,
46117442327224373525121670242516510025012582276825835252704728147028852789256977591688071595367373123927309803743692780037057234743428429090175026979096952953068972639655529568969162001839265764908122387787548151840328422692708262321605187054824393937860334121962139178985077993424284862032371185938750473679,
47578465232308837955276804190981410615260129848048760255563092579003011841399818244566493718232119143728330730190647229944755550758266153660809625208244714039505865260451552868865294220214334952396955494803333425532632243752549083323122871906907308303778358802635390421098243827157223475411773981854443553991,
49755470550422962768100806152098792843542472056005334493896263800253059229657431910842898970735572121563867809998245418253135197145782282168031894082138037288294873483702474139414079533519231652292474390219847668462708736861678582515818053697900832297550397266962151823109531913525217853035711706918038814871,
74647182379646719729428664003617741707592764306951750268558943296122642505516636102325494979108185228677401092404844129442648188275692514381517929230000065522389838808495245501833581153186219861488304174004461252570582998543639790705552298784253427495190404180677904281095753514264786636318636728623466916423,
45786261958854568889319930262173862027029974948528310098383476814034041465698893159486552425015084404152349617871771294536697591852801619363898264852009096112045611351676811574068486079109679083366193227107008335882717306206595973243106271553255844861272485610347389906072987222028040405540694461517263552700,
48120194714411063506609562036145459568691730692712562627010083368799263950897253920533495980132458543393782785892269944757978774673716442105674639806515112249909406268775051077853893351278311035111245901733074498721571854787696191081667794458912801603550122288700138662039448019883325872422574435447129277354,
45548619766672059237655279860534055357675459971200503685551086810143448985585632773689882534373639171613166835923901919322242864168041573508930973392064110995610953294882539868051642057461830452550287494007324275003944446134728894920165185435505584224714179173360840491829090370937273756734647352704394807163,
74647182375088600932110764858708142991344255871306019096103840944530424182621318872111601919028800230561596340735955214932968891590127374542166690112425653372892680860777078898814140903095279237579511098592373352595695407982765384786055649546677940337135675043512491831060325535936746986544266963079180566610,
47290535636160120321118069102967342803670920141883118224537632014139561715155345310982059221138029323233091590539961218001057610540828580225100346489185785486794596766303967813104404997328002474916143839591669083358629275543009178237769726144994933540634368894154133324514181100010967571029967205094120670352,
47351796810098249035587514301988476427417753122882280868930107326200152142837361544746879512753463663294171815935289569719414158098152341014084029859050036130725044975784512016467685909952871308718599977440143958409136136686858834017473125986728861393812334392744437582235618052638547076111798884833589532833,
47501895236222534132874453529074139178091617435883306283581202196166921847723891608038659176105915529422804959241642444279044980619256687310200896440779332589759330077581975481776665896837478994822907166071488825346767456954235242658644797201379045815997703170544001343426798935640819255834788367730412242814,
47900691152812353597331477704813339632356874987445867138220979236798605373372331005367361669874889846774149994231442056634904977573174442164773732700158693127317721593599349055516269231578936468503181964500842966134064616761414026407577813403828979828128871803873337886912529262053434117233800926729144518317,
55198731921882475509996962038204877142544366715154192993882183234813694280799437483779485155532240115663347634810491508376529373880297470890081461896127288888760799732326206253915143783605901141477822914735809358528500332326268990905043129632124458894255530472397131792190832603807589743962551547678872788811,
45084990206716425717710103732167377038728388587125484895771365958913460603044182814788201601645749642169767599409874708578748360360268368702963692190787003765734318509334112000618285131790385720037595556523434007219985916655386588122230823070527963454245043992533600087677518220491492267377030795418456473937,
74640531494036294908330339283007578232101991445180226829999094542344271422335240357088876252856828974263968047701208677815720927163942937636160603747297705868832665884481168823683739832886065461699575437777497626304481987489346713379374633348267426136546371185138590150686441397016190924118820775200097845402,
50223004059496634623937886474684241967755375623934778334305141419280460163323864616631525072523793255787962562979502184807788341614448848682102318173557438529994540565030402702810133843259903491668157824096512192469400083875736131153653429133966654747175228718193889227459565623071540549967511529119501260986,
46034120981447944715189355215512823905163060868179441028725067527481367829109147767602277565192860748251864243569809178460923637210499056071918377245382732979878168999589352873126168135526812391848908539783655262045358336555999268600901652318160865585800277141184899212487036040596446372919823061773700285375,
44972593146811365445883679127368791582003072421961733136620547986631399424695735668193392098139019470688928955965682130814514133504707172309782252191098661140619625069773658320217062599649798901187703600723503916524501432845791721480488435160483095458361812768162498122378743694922175234573602459348328055107,
47622357581508839738867327517391516114068658057621235748076306630477717031633768453073352356171107220422688230721722939027041286164751231318204721343347331995537848756936632379930914391920295426350140942114231783549918371794953906657254003597017779930520267098896879575815347153681377165279580895284627472394,
62297968891199532701982219429270819425124218631009023857524004249073936951507578385049074400681342700636664339101463003238696931384384536747450311802455972666565182886881918102545384766059466227445344183649267303980041932092706160930356912761577566613125335954586800975049782180357089265304062272974657406853,
49834267283118406312742061438981009130400713257559082847993421406967646002350486103899495381434761841236982958954025157825611201136072663350367289042935258951513660738887545095451801686085519489585361936506144328482469888816426304508784584943428274082255030735191733396070339292242837914794192575504903489415,
45107235387864568767384069960032418016783926265888528603441691802500139404025796248499127062346638390645955849394320148273064572976941870740519748292025886849126195238627945611808679556520053700307826093482216461707116545571544418247077078982208783670898799572506800168312450480453120235455988212617588359252,
47655542880886545766786252141259041136057716578988933587953594983060799707331093269766287505625213291775058953800149482453393489841025621490490732814557799148936743368546299199198324965232869681140317629780334959158787649795009739672022658328294112979420428160835167029589436645969119789371033251571204130400,
44944098557291371512776693573034941919118537376264398645666830724583274318714929587043991121934638140609400458566354725193792382234565313882258472691480026874564447886348049293402731578294848134354993844190367203993567915659161198250267191380789204951625932665200683782859020700300575035056021579629204799488,
48843020700366382017467548753500398034359373291201076538022730790579315097828913552741890885280133311461771649164542898362733745560404416800512104648509177586595841956636619156945556978462646060162687873722378481500316898061443208935975043381489931614171352434149229779653242206169710037575713992939505059724,
62297968891342744223316768894250403180323102077755849699883840404507671592987922483110911062072754437447146135903690470064391600014858259719538861809661817659133607549429440852120696416550632382712817979625275561752892941062788495108545120256265307070208761746568022118196503328729463858113956683178284337075,
50243264462601689671606298221517259829136618843646869884192823868944783065350035197898753420627199276441616272089302902508004121747482899549440324091852343035681752488621585102730608481953834609806325585873715153186609265397924411036638600920309179623345169590597125138315675074884071496387184626089337700567,
46289213952071606232914042259910022092040299171426371486899866449474876935378263286504784140694743376526843340298572210358380316039811821471509749822165925948643614786800683606221107609363916162057286347454391274097138162466654587344720021917153454466950196409804196563324685137610089680307010959160200052808,
45044106454229361412718252832782536850769937182933617875143452167970024071006219625806030497380474220941123375960920982802655947164410097830488123210143984005141595205265795693357844735182500412717696706073955408820309966140390835016674158660117212151119498080923204011236125346205275813699690600618682484587,
45161809334635179971480138238805830795973843805384926412924528535164973562063383165301049209046739884714859446952631398815109744923050819242549257721369187974466137045905095391267605623747680492932336621537040334225794956667849689142018211188936041906447088216154123269973704090739327206080997889925880104625,
47382254675766146792419121138150847070452882013603175289682623424874505259514873723721338554780175522798425977245350583337284260351010528577174123734143376402686051025495246968974301383439645738209517641758556126019475998001720729971016084815763655612028232049502600751050464744583145906510624735181506035952,
74164495202037669125259758606738535121673709765317124147195146497169915143506429771409364089007764345120031122296731477102175942336220557057436482923556742555403243086432481407305331010721775804036963610857743544373700462661870222570943119067249174078312631401727943450783838551867576739883125676763884830720,
45071258152486151094273749693543221633504181663265668336935480867276754399464585034026796881047020126691076856251340506024021680404455410013464778230888855167717860593111646621095215037400136047301601904205899238728310363817952666767053987897107269697530257692027447438589427911047607151823320192619223959298,
48195707933260037791945850511587549919409955823619081198783681686904100552669478993044092562889049898556143403249819288788275276786521865127195692979891790661580252785080484735566640590228383684770544417555376722694674341988967095671446949290887340093018685739242385682098111253098266108797866485628487811094,
44997195808693798516580760673603406591182034908272872902665515045916820908516999364521031065959915405656345806935861824709910861736050767766597989826702976970033946450628550380842552548408042784664419122092163351391036632535229545642224019230847393235957742688606270712315502734320962162770524934302700101911,
64344319461907942951280029208610161984262482105525754590678639249339907870580455879170350765490155527912558984419771694313028479685162936481149647933748092452371900035221749179292939844893369483343142054863470229507889972990112895716464777939313784956801561444025934049203665427680595091459328571010832221066,
54708994084461094593373650821476859047285169059772877442888079185998439802429803628682057932555916911439266697537154082220664432955878551599370745499841647515362977695809675860152016727529742493599427216545217495258196382524449702665112967876228843938249447329308709906624122485753707029955280878924840748943,
44943528465036745212643571893282183799653795522141993208706608246780036143980974304482075125119104012249922232662902164419483566962405562107603818309234886624285272737889891740706460917339942013697132878441475529672758120372057761563852033017307909725768880285030225325859685551547607804645124996586149353560,
49630377611905621801763770278772275461095524853090890263384330062537329749347199033477031708928574573122709053631664889637426948608748163914282202073091340059007539083117859242330007900242117366416164487339457772536714911259202783805607580786176422856627688145146141659864961128364326024992974212818578163457,
45194703995297429982656202391347830654717778039603139151235232021818046176015330908081488391713954941017448952157927149291552471903674240983038691786802500536924939184185473860828549064074541537358659996716825679904700706378784930582856951079561747081920538756402952471624826398072313291334042794414797603753,
47458011601072181689159095774130708057171608612216942844373334586990286741278086081548195745696790733922139355287346205092761598198189557834412615709206583363010952141952924370787095112078987621384788898112421812686853236555419578867924735190854863194214792851237871051326602998200853041975668207424064888650,
49727560766354736045433992280000073747379281079907460245210539391443026398149582307675786356527344554054359323484763587502596535671232451890747028229807130349677835364334644917151889899509069117556317384213511258338552583996358975492441391159334214005995770333628310946003740233210278180158887016410639909039,
49728987712444629259482341846041614341303544854192677707635567874017013748437585562758496033827438708235615295714281756610299807108343534354622484158008123321520539620950989433900268929377803207047245087399626069036020244180284949334907107810353109255851888663340561527257851066691832824331845393460698521363,
50442191862942373845688832375239535299430939414029363828307281118172855114829056894178389849557775159875257164235534799245608114136406176161514012577456424628317232779678583171321629050065472316350329054629762432249068856193231893838909226370440637289573402040321395933701302225292252020691994587737073918115,
47913204690446159960148552731732917088054502098238135141309998134151974938245272530153126222618599047360399948939923855024098043254664729140216883526546961947313836110663988800793001141902410713559409058517924545294149452270329755930781555250654524060714649516905668329451449997890800682611048040130467529484,
45090477606672496905415400807456290014622205073752083869689405770701166054490037679054182974387466052846911236190741058970809200990645851419751340936191040350173402284070866137675199190408411185644981889131103843347615782358612742716394243855327158382496097796010847109154573060759577682685800646416436469583,
46067072547692536627709836239034987056321685715860763485822568853476763423149515019351753496187103647159572650761051646370326285791689588109220071225217772765329363031883599521690872201313834788081329873972542634428089939602530927244856593531335572245582746594890047412905794365345988573501007448241177855396,
56071049755250426921219081004949276307226159974848968389739854561168629272158219381831170655457474793723704701080529074031278784394746060462949965650208930273368068702090394304249183302664358025758138440524767465070054477065329870482518851977469383876299471125965980671897664162884583857681513973841576609751,
48493633045393366405826055711849471772292197434200631807500218523242758235352387060995496308735003604340284904654527137296118699165693853471669080087432053042027165141579972292369805438279494043250417686628930004096953005519870783570856853912816797822361987861656827311836549584962409492538448914419351928963,
62703978674098430839589854983190048370308210329602556610243322503597261113952845064455685621957302641651248476191872161801993009004394386717745309609300238466089005682973382195260019678824435032641364716949867590197719430784163667007065591724995890496332377232023189324372520079327605810201065874808638341723,
74378451303743440614754146372608367689522978522200625506759877028298765053316685391774416239589049432838075265893645953320800196361171248240194005012881356987077448701430139864961531560881413582621082461528417322752497849618274426897140262804938142818273495527003264355055313842544042939765597778961049831376,
49664470671773621918441674984394205751017168950135902007925966464123487035165928996601352614795141659691994459316377335521304139314441359088287691165433556278016741370786478467752413442152417432776648540391976936256809747798134915519207527198917905408954739251579979333569354072920097874633615105266202134428,
64404513564541831381054433160384145269674512523945121343732623206536818236999387937094763350825556807899452264460369419922495267170287284825405925082122913833517921783746754732051609453008387862726779842209426580568087343220989138043175805569379770916522056270948283742003746713285706889022316290757045715895,
48807966617932798471352193264473154057611939694470078915517877322423825706436959630614204509453317610586349667854132631095847836190837424549475055081655872377617173317889277602495163359077923730244858394196378396199773263622326058614304865319962779811515610520433296010930308887915886669293022406305171342775,
55209704535154957431139436187940735503506481374316114561345650393410701235990961036531365778922826689026537508973132503470875827536977422708854322826468933741307492932998845789116669725497681494886819816265048968336373683043723804208757679178358911920576683119306324177657082792652876949722200339840005423600,
46026041813553049564249328777980341420943208483124011513757704116995721045569054910157004641426056871268200770466234951541485907142662639841110934399347567028970118552703594519884628723037285464992895289497452616321303112423875098648398546081937639389317828670277402866333287455563725180879196327665789419757,
47038670755208795161508272905558841954861498290998406413795586386164777279505945327636206991248944763475594917448271906368723946184331234288528455647338265658049394333731820719094814951252835887484511862969991155128096375205294220313194528999550864329257403874631019637503749061700889348310886373214069489762,
54386982809883414280729471060773619785749197787337009231660018961378558099253745740444216297487971158677701120692418127003956259327882198967015787069058648493006224950441859027001971399773429388016691951873446318008190242317112503087418539368235869938301387776783696743940476794306261555930441010936239588208,
45394942314610309883394152980740109615669643070699566084362440150063834570130959982189623082256675578791666759963825561756093946577390691794601361433591364464056781640665852135125388802115584018582634001371226429640530706710816686077990362625583470411310841123598604315670801812378821815648734689326096860846,
45896970725932330353257013433704218891870583714416468616527707039165364110413027725141270586691860788764201712678401809823305605323016379642314094299555335531228028289222526371985600641074730151982316141529440266187477851314718843795643694974260190065394962754126075131006013766718234914485973915288012866267,
47292171706764487687735125008407451712980280944847580538910069605179668205036408686540858277596638565333866569276049714033981842314938841556132486045934355705784607983773065774294991382936081910142760672940350115557642841493041240099553749214282613597376343641033683463408447923509137568793827102670032191905,
46807839596821225861303523372994868336264712585863811372689537472444889747178826026160030560954835892508022947359260736114759937381411192972230443307910536724943313687090880395146235881249310860887903940441177802280628155912737005318303743307165494638516365369471088797173953252055942751183535525509124342632,
47123097513628105949865130799664846286175419072751501101293627145414037856383780696144526277821840938574441360489017618459518788978933893333043969302862775540531624161917528163390032241249265842149000309364832432526099241842564970235590926391371098355063598297023651270238518841464694797454881343566907064438,
49790651525355876758156561518171511564026026846039587013911892084982604532561894423039849403209928488862848730850082286752833140816539175116878398273030966161606373763030282092597211815349540011220214866935631208602602381872900758102468189946138694338114887113020029483672894916710438124784814076145973544355,
74781599721739749511756266136670027767784853051197788424648756001753507963356226831342234614162110988757418157621932497857701844965104903952549896045457149723155285154570030199464971347537331524187066560137916294441145570080347516596603991988067722888685129447543386358458294172435723345247209965077431796643,
47762333264885784991958409935373788073339237980668428465957758902316739480555967619744487452588353328676404377107527702046543173476087202467437425455844790673342802961152340495482395268387313758812255746639414931074848136635145479453955218024958405418475553873572280270270510412298399211056239527065239389604,
50466955768467320765463414664791713169190411327499115537037089338315081674562973402240686787982667020792777540059015742994760073604767007864110883717403187171125044069764272369668424339821084373036407014568768825656012476223520010099053386934156188922330964364370447215293024033421184991151169656120675442367,
49727561433275530561697816884811458337641446560828805327675704385264926425751550256265717866379834253874335948028128240837118228049915699041142571469578669366934415334798876906297565476794815545868509403398437538862869493661949165539570849079612541618043533501558968641853542612794060270573015463699257081890,
67317812975854415259876189784963676599655027485775113896941118241984456195583320084423889315488989912113473573893322495806581191955450255273264103630016685632068976538160107124646221572498824024360529363738426117085356298088011706539153286789618796767431316270699639953700607481019170920777518403410855943955,
48393112299922064990430010898169001537690703599568911458513887536856114757351084926327869306291966952738888938312285178159755853480245918910560071010602739316822422449784501218035110003893167223481690723595744360339989031490401358500074887692945455498315109467583404567708238319811242266705051877750617851796,
46267268856061243427074377828624412653290092921960706091729671536269975714765940394079996978277465730327878172092140948681366112181166828749375400671091344541496995460754965826549858152036275671202134388890978190746250988350536399805813659476116034874950295290933302499733826553891407427865769797509310948765,
45618942709128161827967935677073691633925252497265559057337111787994711912616971760683599599538611305520114024080226110450495877452400364720586248148802406830259736126882559315189865602046528328172007379745618639718843291495144812964722466829129905212903521106963915938734554902238246702491863899996188853319,
64569098536537476290162948577168739341923235850557665074119226812840017425416673327385811797559369896694541381654425284793639045740952756380080937733899912928431798787148382954215284339333733940118242785346187787883494751621491550880438971810103796432673846743125682286673401264667735905818336006825031483484,
62314298287766612656452606795301889781266157694066332851630591094026286600246292414856937833293233297545743401972384975717573526553380131458645130371021555792021919056989125612501300013516400273666849432708090801021883230268745963844260973129381953287479065041552817954665103856503136609634450465424993944866,
46996943951144457804329225714629652019782071087631775783676775161662620796068712100419752419542250550193978710161184405379403186670448237028137448434854596216139740337056076628728003846040362071623125488973951623456786564320315322173987357294113915895490873492722451164500761155918628383455727454410629972317,
62031926169728206544342445756273226622545380133009566580147727626925214312120432414038048284898241085736087449232354770144345771621197813714956467872048507584204703303170832454608819330061395114299351467622455207348853478657888270736624065064346393280735039316752821902312204738236218996213641091985935472029,
55319641986740088253839191415905120362496896091644638019656324902123593460228044281747900037470090512460786237939391159221382926853229776647946843438750082239232500171518022102743529783502715973666949100660650658679562973190076766141101580035388169244368193919087353959680738714345140651175574348600956258013,
46575130864719464216700848295535439505360020738303482962669165930263119383132531272046621412407733580838671849223126349815996280510302445341439994894953218599641666843248263985823478397207213640943002259593604055627445999131772365098317661791749457115026123897848906354301505045608795203491944757150776117050,
47013372057148834629607603502491293483849358535986347180070701409684284134549631752269905136349145950911160814020515964912181492433558291761645295594859927194656208272042174316905709463044319752649659449717438511849930123237500524231548419824270542667693893976750975307618761503154778432970152571086535839441,
47664080617180983546305072466645294276600657658419019410072482478157661463359724202613150448693743128886408953786037841332168612792975278981992976514150202597167004634185183514054662578360193714051518490904688074107201318197428543589665962999742178027064749495552637287414521178211233201547967101551814590785,
64741916566962286150845759929665169914099861915743551887125156744241193264023920703674713906550592358461093115723207583374287559870341430330690445871502525755877239735342237327863999580487503706681483188224045332143205751229848710310755190979858843601729320530222351028765100620440426988446167492064870800447,
44944149850194482527873732610186010479750389082956561019809580928167184414195108090559284742047747671087238864873060663069579432649894485662718506702193889123806035154469549036193935268448557115131757924091809917513254797169411763397742286700731849959574355412026451144045300297632618785607943603578199064799,
74781599721698872203609698489193390688402731868611008323146229831790011824780745298757962647097913856283939095177104568619239584323975541712629172027465742006733474206640402820461665198287259103910148672400388500197691855095123695913407283385603344308512749798213158796829086064786686383321202210763966891707,
47904846587988334238252717918471061581120705949969054161800048621209123204239375003226447115156350705647894880854891331035747973119290123328815157227661374488534480700580329125668860556733756941333311201370996998138474296749293098575489364633523906925852087277023505123663099154129717709449165225809253959077,
49755470550422964021312236136384108444387391781519472086202022635579702749717447849726552373264534979780105305829126450288048827245538758172819126546549817943120782291517982316626600071408193148654136386773883783284115294604847178988791224790533551365250299789543271189547130777527295228967913550883645653374,
47051775973006809635526468550594058974759070668149188150119741593357627762721252324150184877252330703668754129180707358869504720026305482011777665102657898020917468773737062439314075777291905419937408418977507163235754843072451868725088486106975917721575802071657250621165308186112088549832906884949576624711,
46058763326934605683008311481578371282986708525324261282778137203689332620655287913964175820318243834401993029777023145527811651879007620378462685386386881994015093741761257461254319958367183399475829913997407265968361730815387747064984006942516143894785299107500201985600361974020005608962397402262467986238,
62226504904491733168781714080782657949685298893303986038296125307061550517455999138254415973844565776314599843469147545029945217227857105379739822891706348996511120887083029480573211966619839204415088949550577087265181988928044520100776794972841069949310723069196185235146014515168291546694476699342317846827,
47238475387585888600537469354177290359797295876634562079999856608760959488977670600145218496274217207564130374800120196850014318867616229050587977834386442453778810347677635167109127911769535685696267876155552902941983160324939511263145013605866076296950191095996420604752346246367561157347061929485102171011,
60111587668680168287431618676879865763843089757952021818550603215386720578018001710012358332915018413076913930131769133358884043597706383484796374144969085123578326960124110708430804976212719875786106325865694899376511978297009097433853675142501170766868316420733623504579942142683791699650883259918924513799,
47572978829382257213556982320113098477189362507340762885537877598827169616005114506971084164715734574541526587315137954620054736793592229264916408851732155506335060786343264668533102777995642370726189734302027334048311081978596791798062186461100877076398863287498458924592821728376314529045648997274146996550,
47335204825881541947504546730647361037748493947337645446382911644891410830576173361634226410332204439140308908757812491999365132314591473063702698023817839424912451430099809031120593556562841082602496746434481052382877753575419820855876452155518093149859051776515614106056617935552099975505955226889067332338,
45189210166694761974732897436876718297970490594760380778287257565966806423890319830736187865037184177617591983876830771894986980604481289611386886694292007846392942701025148809630483442070165457809788141989331474766632103470602888327690330175117652835816018452567549501410445044712024993967652175997725983094,
45776234313259163406323416314372043396021917109603422271877011282903021115955419610760536486556559867087262146004332018239607040631983593729782546420585940932419864864910496511309363060691811516478574326627902464634456755854786359660827134776660697057006137592635822992768942823469130578119351195732490092579,
71152491874797812389066731004175963768111119784529020875384105075593085656375180508693435452079829814429472777933302223191289841890146976833348935203659784641568351378797629566959427072662706082671397246541647160872874403158877053262211728824936465528218752976773317639677054648664075177719374199392191890351,
50360519317610679739735795445026217711949676026483343044525554229869169854268778190273978815558233473560783029495873494229083086957365918935601730914712826534709468589601391811204381941179975137200829898004115761182656698359899063606665013674934801590623498161024257397549003595414257552585657479008864944168,
67312324146465891949126634173183261634121018554553055478901348213956584208351172381287177174584916818973162101323859119601245551264804630831618473081958066709757577938534849842889054184593312450088877489107327013383169492236013280402521273927762753893499984430500235081171390966897461643225388319326881828625,
48800685722959636258597851027007497652197908248313085740092990873811593074388030478984406314493995310808401793064635559930879643287697243076461377549946510632646167816363024097169089061962663326569225595392933448422233159785952817328230263044566774938886909404571043184050612461627155980159044856238361085687,
46303123044493963788106786609179885328585987969314819737811129681586089724283987094714096582385342395982949797453271155625207743352459581565392237256569889776518037222806857148693220043826244256142424959079530933833798590234962360605762187790897837608407269479227356061651556202967228518453222274498412898893,
46016044463371224470210096013029962533013480029387517038326661039165573993546205401576187361478341732644873662211550176852150825578626249741200499953551039028698782212657287278582086725635306837403483248122664921929968878433719279955956245764382110232291334719351415416017489524203340647616197959625767600322,
44986223059165117309109461752405949673857120800275627947941351296920683722110058736731839840310961571975654073123136656545355432210232236118713313969674444567926329612394403300346937853317197075262175052121460754609862985627718476097317357007315873082633303806305704385251865277670283841043943407864398840881,
55308666557561323292393884562231415887068819998408981743934842019037226461108991412233441375021087002387514437603928349226313860945786191658055939793920531852074809590560667179426373047481023603995352855736432931907930162809013231041863101628193759848285647186966497137517478195612113288337653000672205685358,
49680681593590381509011102862698815415414266047025401223843997277207421219392701583157144189302565837408042192240497446299038565172539279006763372971899710297973793837594434836556059060222871038509765817722938173887704426023968852694972555362016506609787639290811668803782931142160741565817234703732559365837,
74652669006577338856818284122550602768161151043618474713662060287566788606847991210418814735915439260634649942264724820623876991448485056094471317160371543131898376441291341639918256342139839574052869621600262759492816212303214610517238547444630441846204172336257867487371832374904867199916724281484577259533,
45422375112141082930296622109760179616806797812456424799372644714605288342269629758503443335838466764411508794227695958597944693030300475683372792414886693619800575813147250143491434850944941339137235433057913462308062840749735698832573032726003296259117174450134805797941165705048879430945435533717422736771,
71169058903704020471123178302063688493007446920024035560461106563501615197176239049149386461114247307490100085815511925899308774723522956794255520228710445229027363206458513293897431854685327615852729818700177207075281246144304088254774472905048812639934479340101421478869297736764607624063448814856202600809,
49627488224123003541732935058461719272757563280196081765174835347859113257097824515131579152064987690276952112854771937371823914213416106152308165513142707592520265785444087059995405184638524531523871981279156882165218621530123551612030112185708911060069127089981212948492818078652984042662808185710155252140,
45044106453984120935005644859562872018544070468737101923849150813167187838108920759247849266749910856671916515938789524702533984242791863606286244825115384183994737242207821039261957453609882045000768912494227666704925766758487210143453898597405456615158699824395465588133614430038738825949967892103337755577,
48980182155109512838011803730157711074764814803250100485006785512630947613193740843484971815152232685695717434961639582298380296828720420791504607620738940439894249665000109284619949649679359011693945320320454053066012861028457829385884333413688043425195527638724096226834723004583099211098972648529076176548,
46922961581156403443546328761686385134127615395973484789383860932285528797377352206838105881037339324351673402159072846310074175099664756368037423647257914262326343830289738015762688547016791363901148503237223136472632755238123166614145952626243816677644506810690258814813636817051917291268591474975882608708,
45185127713528872486584962458909347809566522139640515761819544876578201615282922815095238788219978441430389227737198710466412789076288970406788183839076274247423378429105299045839698556824066912848835610987898367671268720535336749812219006289111375378675769518807384715109486817017927333315579195537215668436,
74641790784911047645637555578993079762621874653570807182354985846316060788881851898731511872030919795029542502056463009054215622779255170229225918697964152828920823888942944902009932228181330649622661254051176539034868057732188472262216795241207211009765202359370073322957335756164116057394712103207322894975,
45316439258231985907575271930514431375263745368012012150778249063118176482422117095291454756627105782366246894543621282398865522924731198082827777164351823729923729367898092427574691269682539496852049404661753648217272901094630231129442087491066427842226104718730619663016770741650677184762265952923344226087,
45167565685269026767074819725842202181079990954308396899968809050525697794223406705142197424475682329298454489430050780378552362387593485377972799322319293427044875864606445736160315269989820756311222954214801799911964061408066524750456265021677353081493546469468189704004628354591069369689377885744977444918,
45384082247350362998961776406185095188678098935665916735587590787242543921945499270529180810103888738064115735778817196877696580586155766375629216134625168967150263182257455136395370106627379256572019825458208941762229193824053036278007410043683671598587601583169063785811183056978477561848997223302904776686,
45129103147862750091803828778128971793160577375433568134031494955295432060079082811539466161376182730786477301355398381431118522684894832217930196453379634431632976618572134221133693753345873340392265020574681162048752944538283677699798881896859156882003336884285222390371750820326155278338102447820037554231,
47397414264977048386544434043205914097995461330816169671661606077947136077198943226642719122149481213476704612747655269498176062583867671119351494892665346405816626945220669289523183221437962770464846321075301195324883235027253634814491531928770330332818843273098048148604888892613888909569060475753373417662,
62303453109613295512937182938266166215360960956833346120790744266695000767954770042478489524544318544148110995310624461024993988098823711360642968918131407180922098539722146089860567399591264981389134174124907702833946599487155183430719058949452058772023620434630287667385628217508491812892538816972346901927,
45680360745038311258268154946452223660645395160005359926095039004338282902797879958839573542847604634561637424610452555159368645342491763096823462681870883961667317456548642846913044034478948086467868372777052167812354439147023422146153480015943320224058355898526990458522581064069775403745947147276659803840,
47521147397838172930176881817709404559333135456645365184713375752333094745378918854993241638767510858126646286327724437465136887630577327158149404145435667451963220712319464450075329378034970931253939836994914374651203955151348486291974569805598871666331377937884851754493899821130247445788151295855537455191,
67882748954824944556874712028199872536717059389982040981875716896545990898762847713731033052997246497798080257986680689964390030143724844142377425406159141695790923814935345069140037701960854156374229351263954586282047029996590087976612071213232491080688019037438179930116498712958752779146176970001479483694,
55516939338520834190608907205183742361426745148960933311543970338526395227493226223499848775282240369701250328879567128708318423089566358143853283498374787109714112079830090335385520302857571239257885341610579241363538928761959043331380295169271117860153932052072771156321872308416919395538986483125795570822,
47533390587127524921026361412832742027730896508976249674865519759499902647336046835223322521623699368234143794804832008454508631247374138363509217192640846680542548365901343469178882067115204129341368916298424489826366428950944662600493647144436360867554109088190354549088363302797672800885208170248860992898,
47855617633056138182070244089515709322813790526554789430120045422512885744985120150609745920019281477260792708480273133878517464397186672807405995960038177937434361577477164084876512998881953971408972240468624962853855838016515382124405216509679053528721077261783873510388353886521036102696773032556070175217,
49639849413285747627256978435547536592921516797266465653996490090972549594609410010976167803326279810702506639272029953733900152479954334530549271467304830982939163347802818357224757295752647464241463873675299345392797933582037891727607880312242220227811751256271370102730434827749061985945846096778859610594,
47024344768980206212602516488165446929371595808814822612986592952323441841383787206377496212249458599299013153490084572248150673588782660873686805566094432550691253487149322008072380735950047347317256673655585854219060508216469210351867330831595295231970645279137699546110745425551904036243117005187524272297,
47858350834860477480354450400613386193298666277137231363913100989328937024830269778378049891750723150889967310851576641043701366034744612956230389109861988204301314239846731551020272013748260802505739721993305346802219177960819145578599395395379626851534532933101174455904946790233517311751910723799824220356,
45452670858738124368490967425672278293402456549297285632846137133073205430871936294779082671601499436966537153945534553865480743078791442059190598523896132517680937082738976061439502456815099214837438218266759996258392024529342274246868659377629387456215313921186508326739961821198361118292212142791958028065,
50377666800711876085679208490416064279980696958485611407004406230199379544534247201192569292310656782848582793523042928743254851861284818812110967749336301694199189681677629029579974076521113633078353563912736937783112477641681349442019201178544166920359180711690451200373242601124773867350733573854544003142,
47595156489641780296152864266667532285411716067096925800673101591392396911218114707332164840893456302989971398270541989491715324654023921617578922856559769241876392810278240772753810576305426644760043808369954404279482288990237672824350434471492486499346503716208847766190989218779737816370904948804701921045,
50549308066890484963709564702839752984389631143298833060749880045762864423358507770689280861701583097695143019869501910889822186520430586895648392191397932794906993047124588794197374805491735193527576333676563472454204027985314274177552050262087541507690138883984193599141134768406084375925451633818567001793,
47123097520750550964924072875237451545121227568136437813447790345172322835429029711691431492402325182222130463401973811071746288764912285378697088695075609495331377146733607612603977817288517180296013841997330001555146458471637459632232649921314468821790942274549920463640963273916164236381555089943974379869,
44942342378384385944341780524265491917311181831449836200158037043991747364419310997655923563763794900415544215807905790845768875153445729253322084867003585024321020450996752037043836340654404849449163800245943597832183722597049322954871972863550628969088513670682591841233168211371808144007204189335711597157,
45559651940867203832332193848095746178540088543550004577287793369050793706570295777214959495142909006476561433501890051913813559911345726072532004315473799833458527820100612298410430584785571036399947674145873653589896399131825401064662829975108743602121496769497015031780706693762110350477266865550139705011,
67897605524575950091208994979954852970710593035392687256668982804321151936725251991874437571833913380132737508649264672068199971012651882701536966594275443019193485955756599646212412549653343110721288888502648982752892854793327895988549869091690551602341974521093269196397295325300832487975809541897914269777,
48860470386203639458351988606016655706030164918966264452266096332958358129647104334944925927393798836845446245179694433472143032790600778002366806182711952026590411848272661949823994021143081056863428713121903061338510113889072835286240585621725093701387489364445827784202451691192285615196516697194030710841,
49709933779977314470650469837076379582155716443597528603652197068695336535155139243693519502818961558379805224803823386681691600693633049733352178732179598574234305296365025309143590312069085486727067395331695547854675257952210946366704356420933740643637259535659110558019802843544417987801043110423862094449,
47616871122082651589881959199413551509206451200228908950391887177700886144687334696434336166724508733313808816006712125640815577042117110521593173049339577209568410113319659291256371778071208378162660546024231865862988374224713132026909279941869475571436715751465716047705193737453744507984127039708918399939,
49663297704536986804078006819589889797385454263492345484883457778310164868118237743253520551877373773679342975302013529729375303413447722230700153210694426588642463398736114722825789091942211960046637143176562021939843064726553628695188529678074285047459622847760306140664757084360420833018151616232515913718,
46034120981314361047593567640453573616148728166572024810175404367700895108894790663020856289697322177907760990190861538167770049287814659530887778447623067677833080257937516319237592067041834675773525005235190388520125702952997869444489231398867653440088891363990556986461072439875854228485582438166145582007,
50159632361835604884295147048089415758373488018143059474057796727949721173224499273887578756159961306340922181267174214252521990321523863380963152373866864534176689752500845686999338344874642489560772817743081126077013702568829523778814858959936181847340665690059508880042579452943606495153250992535503012050,
74778855719522648253969317427536717175114304758649821727856760277556337750109469544047576037596600905173202354685550588843771776009744202396987835760702222088494400580369618547885017920023090922262781568531760217794830462845493696497430962528126913365536695633009005087360177512018914654916537930159406112985,
68003569084718855512635264054441685055669800062797080794684921742748489504459066517016445307923718788623254625203069454466385288498320637581111157726458931753010784870951718129223169940880831952120052977220718210753356938781175399949871826505030863729200184431257725329068321717272242612295873502078374592747,
45628252098216872903849149971184271681883777378125552909716351304181696164366800190634267985149925235058787879074301531823244645836615430450024429566571637376770023841385397851355661700045139690372698109507947173068790017291596142012606485796672109223081320447333463502506020876142698465292690408058945619821,
49614821985663280853090762825528671236036938929114668814160347029380695491881203317295739332501469545053817021769419700358199115013022192723846447942927373310770033672144503995392273213446151775995674577844895727749348535996978918793385337921753909850598138058398791648054548079153281756959455159749488886245,
74789828638375024655258760808585994736859667470346993630248572693381970315089600187784214281586883427988842892972130845599927787777026709075437603232010093725418437200112556180964109640250281188785845574987335654385315119942289666721604866287535685544342302974498993292592463468497459935530270730289361574073,
45140152385094043731778693001495454519925419219670098679903615121600608037059846932607064388093697305181594116850268069165640556109804913644655084070681000191502034733066054095614415962353730140112149967577936856110887696108137548066143619885211639547851024976151659903178649302195694845985322206465336772008,
45540329458790234491174215385889042873681073655269851043645814373386250014219069677819269809091541284761740313492089770138427356600944555075920350317786631288334387327882773097697369068846123547519390431727471600228656692907986263484530483484310196157589290850234791728956566516259204993041938778651316520695,
45140152309209978874286958523497909704730580250628924167638885315930634883190362223822639219566183829134050524701134385454213682263149948755574187625516042247515788618740825293453686873617219233787984672829846711036412264737716794609197089314182815489682227084004145895881639562696479740400562735962570916275,
49015791065766485728531894316909617375542729974559133563857395754020457784199440848494879590505661096311867253549282903832071199647148666042638304256945368257403615666277398376950347817571404528222355307372803472674335086178231698435036682866484788266832017836084556353479337091264149456678277797304638162639,
49644997679664741508919492929813194807274260520845715876166129406541934783553978721660643497764210928303017114974474624031798065289077530323681099329853565240439731823953014763723083236247684073473083983578204203381796495550028871141189614833278302461968755221149523896718388732856459603916875128242082955345,
66769204725983883163562957492800261382844117223439347536937686814389442424013058278723777126072188046085372325126047692547708807032600188189439172867162997875505879530956542570846848242717665410477393738577514412064576585428392875732415385716672161247439159070638301329113876549408992745721824989070615582903,
47841825822576921475511123218230816671132043645248314655794117830903006433476798602627904031242119369127795894913616139276565911563219334462765158357005771637753008313999290254538465656010347237060835398156574831826814685128300811870258507339784050754375294547146900934891515453758134063890602729299337594576,
62204708130167440608201933017688769021545538573958129162087552468634113618797882203449255147519374476565956816444489727904909171972626428134409766614061800052301343772648349139268845641420660502909238256523836769509454732732307620604543668330076432040013113143096449047747838620188012436211076039844320960283,
74636279212451530175792556191134532337208303435259178156319383933693385034480200308114348840725425159554103308174024055668068439844348023991388372382808987857793136460613103164564861885486213537239851946393560562141811742264051798632713072765902336771022870987429452077818428848653635224975452561146651199158,
48806372923885223224522178456690219623066978452590931891292618087848816164309755603338116089168530990099741744288763000011937441694704061995568217647591796638670062043709690198097093464323404092262922837868701354568867031190760068250295881885362165022864462336085198720416718787284053479227766199004190132118,
45197476173021343530507831670595233306716145162857542628310006644368861445750831658677095646150651452965976721731990571752482331101031890437794547157073717808866659994284309575611134114946652512762567292572740995128472957871636524815263897960464450675734531074449465957841507343183750680379997385703215022918,
49708088106455871422687071416768655113244480685483331973907072442105320847523517995507061967362394252414009994973794677314350047561615738497460119203825986129134804380860192877063452945235439570072332367595963159025867360766317636759471441154064040324569202897964762162687872034695323632152324597557925332438,
45084990537598107057661827490889851412911037889382875937905055834308915006880188193142151358925617021587995784482287032056746650591010437007729148606370773305352355989124913937707454717454096387128998381912168947486889685911687762651611898114249795701447922062207967072017776819008431627796211188191344990387,
44942475881045589592779117232761906882864800037856942113048526043550041910994800057626974568121867444653215406066407169195639676363007550763302847643955727662059757894371472368662227903999786748505761997462215290173615169328947189790196480828959705833258588006503617062950442914508059986090054807797020147877,
47283493823656345404756797563147440745570858807866171104811586043381486262038549519541659884224939394357256390438815187556962405731956473886828283155919170078330998869513239729454267352996344482790440729794773252681697250320666772990212575120728978119942157634372231579549215613210464914962956403665430759098,
45938089360863911641491120280834125288820170265655400629791802019663938971198872256112869672661490716516116416950408214131576773884572145719945356333022147926870538692288859411541455651574242115822487116662232507653441937975652851659922697052531012538651524281269330992096182296520927646622709530221959846047,
50239343075757497693371261445198777859077545725717336204241648500988611857141960680090678051839449031353564148961808618338424786157882767176523354023965242324217817724909746039558089438255420035241735893545636667166982237040110858736749926263613209403485146672413801492736777446037175900619057637953228767447,
55462073578816198098301023507342103803760538653919579621177576296328859819530583672867352857405129667530404725377444536558878621214272049218439841754445524028514090991894206829686270428631885108243710197342828390193749072032585410201362846448782873277439131353748232449472441901674835597413596050355155484732,
47856794123722417970127941281314994743398023072233404224210160754629291656157549453333959364300184307714267505908856858976494385123596567281658659283253292313444810414722081680558854558494957617260456795373701646790217171618680046985232503109692634124591748211163049095088758454781937367849950633824527500548,
49835963115140159356063187525574410312792069769215454473096147668799511441601291887982674619474632627856701074279984380404662936853416836299426787541735257444141138213599676988482651026189213076711482621900153898510934175356071224557614291066562143123963065554935308324051958993210112498215440762571252342561,
47523600149051661098049249254890811970037049388878376705980363190982099846052314371406786237723874418773757529989293807799786983310477811012505453536519384225208952499789295835602614118407414446235304363346189250612815668737317671614214019617112305342315838350809825921085057154146538665918515072732018671712,
48391412291203175622374067673893016732216204048504292814502463667385409259083697371191587322725983314051663171279496406408444611431627772841867482152689558794393577852000330701056107329466944685149491003355902015680073732435997747158573943285662446073534956472254045981662630755781697187905233811435686936896,
55445809949163596514817015766511699958308820185363729060176113968407099964020709970850508553252912340190670011169920125398538544391244858559888973403073339386885685832286018128952744642291261052760533675887379393568924882528382900574146430569403516153866793797970160023967649131694173867780410158697453502854,
46621214280473768831258858221024962718708000336842326584991145576019130403784558913903798007574942994248083852988702979044290654690278536341096311513658782240156499113390833622352951464384912595352318019791520719386321099214995482300538371569593157130527559409042484215760980896054109933136626578369139328858,
47234598545565549815882644477364849032039627594923394996341484097443233728024074252527611872683345183398303971829443682031642332608943353385393305442981046759926976630849341730762453639956409506287608268685241498014383939413974123962523332054116546036513836865970856934790320677017083006582665821000595751274,
49646841341624403897031110707047921320369448904685747199063259944438895155619209431079345313249023477232814857416971347263221768822255852722690564872086885718842151887497826303605279844186176109485316697294449092239502049516667703467306105059312618359436146201404343317375327492850347764790880577410436225152,
47397414272772809993410737606090387443603836094509508824264896388645288186416627320266600305690766496091648265063199175537948033658984128710984380143915415025355761866067872707199117789757878843387914267215451815000831663752976372720072332409198363457957363750921193928172649588124280853248131866563139847111,
45866881764579478338189203473340469462520954090793293793044660696679382474750578846377455783356892867743133184542498701208226597161495329910623899158305603806149068629233159941442102321437432866173852910854292512317261781197074430644838699358887438892233383072292123554816138773710457979025069080114413765478,
74751505966148077327446693040547950970287457429128297644078542769145666303772576642527718054919717660092548089244377229673692787304859596893028932539175905718782247017135439276788969172111135484920472588917536717293592449680871791945574549327416508611464677519509148720439896271266299711159782485811965673770,
48914400066577871385910695268224440397013326945936257081320742320906826429071418329680908885572084479294381110038665373753817543816980779917250217478824710366370137729621860836192337716526003906307618772722354261570943938390125274092753303861471818885059596931285347719953453108198153540790589179891699009204,
45011191718400045181373306479217063585860731839881043433996631402032439549342725967748013931979172584940247673109670419658150247306981488057362806713976291218426580155681623750568155647018135293994613170100176813933451520657041849662970296254862055371886532243117426925163276013624102077735872773923999984254,
48448595523032173597805933906113594394329110829880810284199523661016053718099982092866986955134471323488536509765188823587501827767568473034040954818336370104770894651404920821982161623552412621822155217853645060041859753137222356210848764149722360240406291269119782694936374705985853047369036083617385891519,
48855552656181903182829798392093625919874154021034319805710370859645897113017503424865152470655244335611127052112569683611971036681196005989350993652495658573636596176279211076619972930814164803932498185095586197319309430994075544599721483134621902385220157858219713330068406512627698579459259472803774070853,
45298934152451605468087018324812192960739139674908611930865115479786225376084357319507248936417398000017198675500447807065117915310304043013572727921763360344213292104726701065927350221026905953530052483043961097624191319440465576031142586004552281778988554474230375187781586304741942923754557122577706297967,
45329101891281974575635232610024184790038657116758113090332109121659216053538950577019406465774322671053905333796782259858665113135264724383389293664432414420575320092290258769078200193657835928363517697976113051357238598144377927199265517235890227359027321301024440256181657105898904035160614052753842832053,
60092564754271678642195747982292187991362354011275273227708957710349813274426064729630677378864129870373391232745855175673248490537573104045410838206535812029641131018506158033004639890424215527098427569484240505576854572894004791989569035196816586816692288521657147874037325642933719973145917193525348041979,
47338081660390547089006498172260233355156297148784123563089158584901748974444808781553136542745467441811643122489718102237479578784215503988004157917163154763359133956811800961619428478128391509360087040553911128874628846697691830393110566679634191471263249158274582085510109592715383124818858966662821332651,
74781599721739749526450809762361039927787395757593853712268304495157383715451970530678657928824893871111135527000132188715548602706027836850030041340078016335677706402174582923822083823956134728844048682017472959680644503212895402787726571352400262506986237347619083482263883679261674124097208341679196881672,
47841818620997908451771517952068553279353885993264913712505547670243341909759641556744697369372502369552991099667586138019549926111802108873505866185596691314444780170773595611251109495695018241073289431725426002576448502209595450425139703160043259883401329867808021066723276247306354143321915782002371659173,
70987907089764997972044995282947787907765107620305976729713005327450786517460367321324874049257095244817703164655615982195163911227953694694529910142824721112770753728191379363954776190009970511696549303459702826920981306877699530399643172760949195780545573769994665774830183290745747440291234691514533076763,
47603156315876701707385426374696974377222891372456584719937320442544113642245076882666171871245613024579513168076778990972166178928632636701498031519499370457936578018935835267031275399139673715029255590059103324273454915045329827335514217183394650013786116375512813850419338292224726792630732785250271739944,
49619255352249570400258812131907764304718942026341426187452624473074278646067422631257161060859046664407067041805198085327426869449684449584348930773517592128608140326317187046593255607244987859202934310422370234748846872329140087310303774363019595115203958676957964595666346685565516766109855894640765075793,
55333147348745389704808473491741182849685861748420675859059299571313052568951341095219866127847208151220948206367158863170519752288211639272456706999108206531845426262672435189138620981048822734395379452153080198548048191292893735154006281674596805694746736571361286565942543328096208926351914735660457138297,
49685244879522939244719900333319028899481600265482930140897471053924435231406807566025149122203488736308831646078886053322695927712808071467478422334894575754759573095603286333684527870799235521412379056371006139537790940965383380803790516039069581212684836874200156261398914762711891414449954350143526044239,
55346862453214672147588244267965098619027657917729604107486854708403323083946620083575412679526096631435172639214112410667914612782570234375468122063388016864843894647648828190053800671186596601859267439851607331031381034325914151260299128219841668094298340179128837288084945920221749140361743711706498778053,
46031355140659168696767950369621376778190482832986131166562891683681974502566514618794719377822314143018768367864702651954090004503982747559461197119859476337359882301592322201539915900370854340012939403602686075490186664813376996993034156129298995273017838592933206134193819009783259412236796025898420946381,
50667098846480935930220290415608197213604486185991575190465063823806118523839023678674097453195259210638184038568721687945000048280085771408329070097140744593004677049609385882604362613989855719230012685257707349116636787885663933710384253066801765135097294069533432871412156387052098978715719244267331470717,
44942477734530179116847649871594655170253080630687222371791494669810286243650216163920585549426018742925078230665311050906959180266010572900273132911964355551206364784534200679310679251194791737448545539895108468851463489579177910818345471529060162526185803551936453196766937218291588726877195510669176859264,
45779037486595245387400924942846985306544735620645240494983324936887882479743422784712718022282188106382394019161398459460348695392668064068963793223559711396250201594561930628975219831942294074103359168959244881326682807112128698246033210776378031923993671266300605295618552224403898880677791825369197447216,
62309008881127279775026950929256475837414495897999815359246504066234640287175769546825741113289167803799244578718154580656481470573128182541582511128997182127099342374565795020038635876827066912386188355901744975516485414210029015129494750067402269839776172931305031789820005634210032844104449135017005697087,
45173044136665884992289808251057371012252737923638242142439490520140525168920188861070917629397212715200078588940814832605432216647643083073293645590748296966449806211069665829268829710179482301693952844909863967960126719500320764309429307559680190129731434833843140363193201494978350053834297286209052133412,
45836726822073361636479870432102819492089164110642947885766983833816656830191775603943543877230198658330696492249259999795898353997026679986286386232198742199364092957032342576752220138356568300795724830747126925159289452504567890562675617776967329352963220001470910941240306190624232679678775498435617490828,
49655964571536615798738564336480367643876710641240506498269347317455277542700569990666683947567507673509819479881019578422995175295691933031731770499422924483020339617175422018621229172681495848139676860390360838761527113201447691649169715449768063915105552023800194146047199681202532249573136821867735122874,
45126376057066795575750128724639911935085952824475545675906252316286095997465240782704271742554492548100410575579131993837638677231513298558656265775231991398521913529616707760620172869119036538886227877979790686001347809123403974368204407483492223179340794199572379675216648277912362429296441554464977033367,
50659924271750044570411803086121506374984918522371878594830832950342105432089257399494005577754109351307251416525002805614162573694625071472274716369888687582816403629589104559814880776259435940205032907392292475150937387595969683372574525979431382993698808786093726667931993665569045562849493156068561961136,
60109004207613401636259045064320375774375767941961314219760736328322286608765963958554284623762635900568317506430032152356006151601801008804100242237277051418763167959767535051475103646614244085434790935478452476377628681246367183952301815025078383139096769235600707646107441011978955739136044649819954348115,
46295235569735608148609135138056230636109942550528135143678167972389489162169989511296690209406391931333778200308631940856655879547405547742328756354279005841530833079953798057039367484935606220240643595849629655357294343889583243374075422947859950741786806471964229514546010526694583913472665184188561377208,
62149908333474198194777377240353238873283761223082164021490406664956260702951626274654900990225601275389648605752217690248888095221733815079537080940517889696875744080108448809197326682091426333253507038953332002287865441306953945135348217501458109199311272174363475752298204530815703228628488373438932681014,
45159388727739350184403651896693512954770248776101773847299646316901383794352349802840468858497889123943122392034017645341536465203771572214794407943913242145559609885906162448450905974081792731563724511762204735285365423584332234080790683680526459389165622297036987449190901366851955028786790745423719810741,
50842754093736555772601779779215171589559270171077804971875903635226901936365717238785035523518169566674573370411881032517751292282517111246513323293459161323556662398499786799682043220600823993857769766491644482128598026521004151998119203826382817751918355564999517359160628684814307750557840252357353832448,
50379711528995891282699016677433205792073922440613378473177555834621752586774829386381680363653550576473288581383390718384971853048421555081988270601596522817235301349037001316756969708734337821406644678013827149927136436644741256971164212892036308122277509844046852479016387172523815088183743345873941171983,
45140152300422093750251696586012589737725406410578824770487825530801665878527413351274028679292751419270344616521372123739008092933003898945420727520726450657407471272830438677167752842420473645017560798714923665884125146273313493580749173080235723810183589480512344604156903536978678282478400218121716891996,
282449542965920086542323596202659587238647525051882033267762103059836816844179804198265127843069258090146944389422635699895507130258332931860965646232521473934156128046636520058043385923]

set_option maxRecDepth 100000 in
theorem cp_unsat : ¬ LRAT.FormulaSat partF :=
  LRAT.checkW_sound partF cp_K 14 cp_P (by decide +kernel)

def cc_Kw : List Nat := [
45079489677506011396433635679101116435642553552006780120743113916468298115102256138014371846190368003376616536918185265335989921311349102383657541249762475677071728429280284805926682986064765497878472875774699818701826725633737421138271595536524576019063257290361320724887798552919771360570129230779721449473,
44942345617191852244318569290622130011752600766219876295835398998081889373752267214305518087003108650385216728262568712242977112203606560737678705668390747410784201722024419516156024139291426527022675657844124165281486476269178892308882011242717338365885331245851362273125043300785362428479392703509309489203,
45249551320544620228397173792884638894150304714600891575050096514433611052262037403190150537707717722565299766581175206168822515511896998022057498248870603199978827764720598352206715649954011022830460667498814287301712656545981311686596076744383041322659127625341792626531258341620806954125836775565962510336,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837672197027097862395423166312034454065793492888888033280,
44942349468161016809784726109139548884249422288051607570359886477831432417498042820897162903231659830541669050869216390034651357363088597197422303298699034169288818470496919889011989261731388158491734674752816140922013466244376918914476574526669143014952327687322199199103476715834775227860789114471438090240,
45312641747570777798917986035061959157139760179890653693849639133728029886735341041884227556574332454814112690731530772888345706751324029611756561399610044827033209159367446234029988099607631356455121392802735543380266957849161424212372365590392098407742042360035274040317325340075765932223273681198535147647,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863271075185985663598037116518904435623127120321104801605944320202489501117279304873686735481538823461159299055616,
44942356163812499503800697766664021415765681748379856059013477026527086730062951677363676159460173265863631788709827153884259401572272722748647946436130291087806018722473313133491485791700641387359101923795123321378064336782416147003224985504531520493976392255224098854708170652726989002790262425722057392128,
44942328371557897693232629769725618340449424473557664318357520289433168951375240787827400524295036091770049918685208461482478677315709122801050626186492482494123616710213462033421344113210481655166344427017832682482048312977834052114161324726181942388309854104898499777490917682322666782922227189624132862119,
45499169966604634976316295917228606996093195244674396815066656098985067445642109614360942059502259755062880417084283890980948344146798791650505294494953347670510949022490199622118848155468903046391002236823168369100961564860262356926097201614000951769221768799159153510082970630619445510451025975392100941824,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021253228003167792134303317728246836977906145571669421428608778784501857513554011900537698306753887731712,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119349303392459864436789900350361659130143650239384385818947943182749267299425716277977626033697567767696877667857732919665668977322800410811608947343701377278052454492133329508491553634324410556524175011035337636710449152,
45589691014076948027196831246340401560708486510797434707720089071535926138414757459501343199729468036897605567577391357471286891687505449624004116567307260782297180439729797290218475264842785022717834081147132707221131605580829883766076887549076829161275412627284798698028774825776212430707031154867897892864,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330603256984224168923735533818182533023901200273740347130970540064834124185383411405647845111949298532639473116833166142666737546414629637392146166061117732149112636241651947012388871309843130590591006097577823748964352,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094442026035723157913378029872551513518497076234598916628469435766044966111420655634316384228596753940274070987717006930725689484949879666422612972535808,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473591780549658919932952175921998646340860360435315207560704624808775334275155817828808523917067269762840698740756727908178872631828992884578338668684189480541973838912003200109826413226088081337515670976362408747728675159283501945246652880392771283033148580954112,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942377761407943553071074013506359292877363704702812346690799096544684160140697091047918411448475648910931469350280396917145342367563074158122119158929672051974136577810063630101367970707052946004383953907005193301184267844065958494948526418936904514772003211722455599746601831005518271095029177577537273856,
44942328371557897704729054935234762907722423167051591314967702774597557150348594222218117524924744537168145845163898308311738663091021733955592750076558133046832907105109140702563190755005090841332148779935847182713662694343023591251262947379320455440513327950499660717774252123318981230545282751766261809448,
45844795784226193876296574336429410669616488981869778775564924446591158625388974111099722525510518001461721056360348784459836646662903377899648443106230565205046000203104314311218442381505779256272148174429820736622064452357440926016978198019706188355281923008840544246689794805509692666902886939945110339887,
44942328371557897693233473187131528902120877129335634830528807466645891160420384697417429297874485101743252899682192781322724494068062301975602504719398852491572103802188077052141079670028028643866483478973982250193455878045203385881395486878831468410189682868722207457259619686289897617863692435592177697098,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206846252662349081914036900320825340482310375328783303300569825280,
44942328371557897693232629769725618340449424473557664318357520290075004410937139581992397452118411553423693050512927449757631238548179412667032314913129374687671790645886407220011627407825745980805631566877617504839296206623126853899209632749607988789251677237002640414242188626918168739544083782135544020992,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328375625188851329422156018681600341154474477358581694214066519246682086353458696395501742938462192768173169203255184987413446770769834810179449480466509125554434657766283615797543836420378591365211672541073313679716894985188379658461669791544517666550011510251453234762443249731152790851933581464305664,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371558161534438087515871173870926439483065047327114704195416077526878209057616787526909821818848245178442831142339085026707669721255509234080011144053251322839540843080860580595263415559840248164490609248490650125629659362889207654395886562838437383277316368841676183096690955204388430026324735688704,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
46138376252090753431388407508799914042950047956864529804711783278939630741198350426783379010524515299725687512220846296650102663710851042552493660191011880739516515139917036308061703932845181954990740899215885408937874499446462426512672822417090028068385780803556960862454079184982037816041873800266040475648,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857660255557630944213331119940071590801352325409926107742307026335737580019435840797797757813282179184121530541298899693333023681526354053335370880383447372810502144,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769729652085267109425376081673797558599509380648404005577271676979021348271207477512359842925948682325559977388075281950062052463084098738337176204310312627186222979068543368830540506494473781886611799113390091431191578693039373477325537878922994255152791789834051432055122782322688,
44942328371557897711162484845387335646741772485068907504079252678249992214997774134120059906437108281464335410670485966770909583993609518678655066090083075637714554199804608991038159013811055611080119048725024426314563643649538450987382282900061336086060202150920860073569185511931624727073085202539621646336,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484629097569624798510343035158528,
44942410241512719903157391503720879483158734209318305734389759161320353142164598390764185659785870477011522289415408637374186402531320509461377707007051024243403374826107395018997710296821273363209955195742822040694707694583868977881085161390662416160551196086095124563447137356906476731070984488341016150016,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094442073648497996047418337357795276962272822103567144548118351933106231742263473791341778411547942264607182804114948850214081693574311887088615946191338,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967850678699113606524813524237745856409971651652157454738465867080371909030944505310209973035686590873391377759020151642551396333584946578380201862989739175213481854924212303738801730609365292941312,
46409955969406521719956426597768742621854115547345154228411129835373680343640003340529201469889731364023323139619378964616812613730801498429121079935473120262491660058956323206348291196840197556474591363025959854960244456784301113942358233190843084532711591315145206306838489920621611295726610621795636609024,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277636103663910471392930210758723090970024655064086274755455918836957720,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554992038627349637061293296713872279060201646638170846435182980915455054155754032299223031803061403683020553712207228273255022592,
44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414706837279234010496387374584784874496882508884826864021312905866155507602125431373273461214607512741261665712874060766822538565116096066950049003911878076881299143135924255363608239669248,
46615698173280875333020570188064270823804229139922097148652761817704813877188691069723647332071102008382389222469519180228398982791432019300783424154006333330507571636268952861572848911931205019141658921052581560362742761713271794516351904891653677160623308252778238023990602876385803517198479289374312759863,
44942328371557897693232629769725618340449424473557664318357537659984175411636896600539505859758836004015564568958297028648487525622730438756810830971663177657675322142733818902654526703070403400375698487966251581377228266126647173874860516297704267177305387432771355478478935436130206164629398423950822735872,
46717089507812655982265925146984680539318490491281773743038752932698748804374494981585053669401897369026584793089388540421264660120423885957990302139015907080194409468689099011763284400244705326886500931588876672454990544268774448288931406299053792898414808858842666544822270219094648020176091619941958025216,
44942328371557897693232629769725618340449425760662685805254806743388861508627665229395398437604334053034911131387702921136040900904102164827334600601291995655802522548311342931528744134009656337990089230089621858348522861560398197374234762565710317722078290493121594147884727927782369128262355328338965299200,
44942439379917454374362269989059341665279931203199951420508867354462101439304628578244269132986320339856797474509421148088618488014880579443489317576506173883529771642946738136199159098441417870390402086060014403304445683914406022713185390718737525142958604169460824156974313311193953392380022953549196673024,
44942328371557897693232629769731435243080997353137505518877437851946258258373215098814512736005005513767128308847544547687931105251339147423108922304501926236936401352296861614875981456148856171675040265104111017459228365202143311079758186723814752003086931871473297840201245739154111583729006814699375182488,
105950300917101001272488762594926059675578829060140670315762695327043843355738494383705220374569407085435375067173082699254466023838727360996544380179887120692927838335803471580708167736225612092911197348357265996135332369627242221797376]

noncomputable def cc_K : List Nat := LRAT.unpack 14 cc_Kw

def cc_P : List Nat := [
46826912108989694615003900213537212033693956797222040175823293454355607247867007032362276591241057738797441565658554030533038971076150712811810159718486025448871925016641612767497107093648319418413151628834621203318394953455436460051860929708686627404223760926511910443956832679981938822934428676801846133413,
44943736568873805150969685724175521278351181871156742386172470762706014719480092336772738188766239110321279262963402994658224024360528176953417701997673927122127062590572032370984831530123023764183230088223820242637556981438219540790760756347708787079946750338185646982660983592037772672070718861487339126844,
45641815889843219764399842717880855818095333112430931764702905536011850932383518413757105716291874782779716509743499054085046896636613211582018253365251119400640490523413141293096348195129498996749696099224747725541605360834570831766903175463125253258233360229225899119242399501569210846155965323382440722934,
47550986400842257238066093938425951574913540827970879995350831300955977932230521076513088908887734196116239521222121642116724233808697361999645297979081944759235137454885146731479501516600464026922530718131277278333908774885814653164217938358265462383788256565823668723044012262509994784207567092782274970308,
45024676151949166750288319950313043668624874180459117375291620888823105668105223659171595760259064866966200577460920934714618020449511920697883585434185276132284656597026460522872982313351128035300716009765269921648487432995379919519684960539032938728104794390596470798283990532840658657099603350329110511616,
45008285586398384289071838439366411722272689583917041560495610794400880086800597477756334417938093965801973526199339741877593206965353934199608058241554769466175675683682532073725703440328719265116305957783916329097937698324479961908333784394659840141354513837491858116190189026360169717985713513779908985167,
45853025031283959119627018841379846846205524616498884035288617866482307711450799396087641996485478246882975882483799390310735336052719476208135072286273129811560837255513761770726643852913601065021043622679808037259558944286123833873227086428312590302409668852614208357366015160647437975384934594764343346101,
47594881079058574176334898836212149678899258749340422221647966558439970579624630760817790210168293133277793178995299201921645736238685202130177616713042149632860698056319080718711166448070846040356589960178779750289276603122404176909514377638962140138904972842099857944418570339277406026099435646579092176914,
45068619222809145938667137147399862862313032471544483304501854684623816492475793366824696203931479287926008964648973981955741443122980198676748477889695539792991459986528468344251655335676992806793912101958772413801306274785263361920023822485334449745136033056358330180092353656978726100036973523231220400785,
45137098005681826133866882372624191801718380787008121882558806425685081471298674435478461152017703389790039525221786807361054243108581152205457011474367187549124228274050124736367716536036687666527660211922474578184200285515858217635592583647720178947165915970706101329937800706995195842624946754546859901599,
46869778318767590552304917555368327555019621308566960562705619283126342849120639798159386146076205435379870076723762722953600115107646443869835607101239117221348727217497765813825678851651174584300165589824508390186825463668049469644496874092231604326880627434608083000265506193920943090147731116266584409034,
46916410038475239805759643724206427785387262838341781686263836399251861372460702942583208527407055507688726028476369065542806275558182894454879907375857288665496503010303883288960679279296017755565133733535776434181138672042736856821674998749770804476477350276880305551977661073757971286930505151603791512521,
45011031829219052523843169422642680426387488267484574090518263590328351881724916952824199268977183719084835866703191360291217267036885007739119648866060074510098483653866928379959124797270552293601696220915395212268608744227171983248108553864113709328565071869826500268624909262934867555233938791923778978759,
46415362736217632963941681366587829155766736941037400046448803754968233232106687729933716983398079137041905091522858598032503856281610669125871608193749354320879238976230416675645948053957803811739040771414392599410373573889937198158903666158201622606966055098994396666160469165691399059759188317559835410961,
46526895899328157391335112351859371420603859289663674864781457775353679879772504128640510917347882142754243591634288511555244346450506658371025553729922561401862401218563189803969241858956848292667607960184141731164970085802266134309793406656884144155118707396443311914109111975831687350392999633834213779785,
46654006957777635379645146200581651356814186109097642609578990674394241305867170900767352355190146891925818163167125124236336911226509825113711862931449540341137815059298782045957046247838349023477472152412693063301285589162950833174374266821150082244683558582351132728351730886085553767507998731744269740603,
45109782574097438325164471029456785653622105562124881987413487314748202980294010784531970852496802871011910489561394745027628997962376155005248295522015351149453474138347209067346817598092920164495280817321905273652458434113457725651812323607291538156359264140234191413863131179471454321570761741318958869113,
62291264281710065208642543526075466339930681584777792684263504344356769544234113314143684697913134650381114638777629985741233694087472027662268613667753487641890173135059039805754488245203877701250984752354471164465429074969549772855195081802243722796943294735410129719845964165977378968297210784383771263663,
44990773458311689838006418644336769774766247717482525299663566893518026934552474067138342812963521266302078176751606925521720270278168441216119262685966698910298529065608881787597852133567146462575379301362494546332047032798033675666059454769314940170638462516385513503134156923373870946511766228296831405428,
47449645463195141763382627407853728327576345760628350053930282041468490666839514504130785369262649741900731993997981405333490030595325744847966881812037240442137024277774085325692466971094378852394799876633501702429905597072410574724022127443633011746873467823015927909093399499418999198595737371847211516829,
45107023095819870030900433258747584602051452817967764908902210290660124820507610830979182150224980786135239044171298390537984629987508439133508419165372110163407608769482939553728664177679459427679568053445871834317701699417652385375419004566542861473657963719622937673164636073262929874414325479493064294400,
45105568690523430019152566841523792985883354663676818616019176962274368880435921901046447901269634084471049839868661208778052624319671049586675809591430011437953945348133368584032046000175304776778650429636411041972054095187465978286738320322651864964200265266959653191492045318623586323067304754184074478195,
45390631001934146993081834726844762125221009303435603390267642852544087289060713631218627635211902264429244769971988925267785704514648156801181343167883793322603998313056459166334867799553969646970307529505666839396103330127143737449419621018760911532867731903244733951313623124109120167653184249032889811015,
46272723008204051979684485366581336315439667914055647105439223104548169092903653819836107286569695150319509216310015872086528277780143201673546960565988715345501747355525578259461554260431512957817971855157037613565966950837805359846475531179868999460429020818848993052219370515184763459428330245117431729466,
47501728889297103532088922948642677999294958223005123107190630260195159731103927138808577681115991397852867421935450041671382215761697928884855444519970039820003318360296106971241453206779870430577423361711204030906671111649343425120018655052293737818866730458405237206800992869537260488740124487222000017579,
67871706638679851760428577867231937686967483231808383848037273210150926687885051411118811503770173241558457217974679056794618215938791594041399086015686889638678038412538248743404330528857705479612314494582028172885899688796537474438060725543732721800002283129314971775464741203840998320679335602582168207521,
45907893242036396922399883082279978885924512174100533995799142719057391552345993952784258856296986475754808741274032536227558017942715352885178470447639394459859391234539941507116686108264583764289579113232228573663209749233637465303778321213717088861216992601218828982021109902520161736953446750720650232539,
47526299586290977638539539449009038036391050337235231770778916262983743534605866172505009928100963379855164021357183396089657510265761264918103132186446146042796451246649268971263773227577478426488820432358677370163711533212499341161823419498913941713685652319899716398721743065990754344829965383679500959788,
67879942752511168081425385075637241551494139215880311679825199970793282059293135678266419032178483283340011714071713777555457811331726017323293396155552784557016899360535320252305315508980069125429220217291081264902271577922218325886942433438807775117880034589338499958497364641377117179444373814106261782966,
61836896664662910981335084613034067731519986791530439994761271475869845051800804114533372643772260535214187085441333033128096544798916329756665477137436369135871322963413732733339806726797228809228462720587830778211437143889892790897455035362259946771512219549116397922915816326487182856031491937520279945526,
47474176480332613410787201531774492731931389416572474751601368345015802288537683950164217285511292798301961724810908770366415772556934041189527795677501497869976497932761180955483747586857820241818967645358904857220368437758895671520667558918357287029430971683992901870770111282385438658590957989937083302351,
47845053594597980652753206896489043794805897379341150071441259197696914480909946427894664497078276593590328181223386329637712194584675651918931242409089337313286631950715469065790959885031274959862423309970762600904242227730124954565070295761121134240487647922692638050058908388681432250692957862667036836231,
46622900559053263285970443458542041675115934091330593038488140632997721983656460175358674674764404636708161961893477697250639484208932609740515873632756428925815234246312890897582883677390657759829873148982882093827861933477901933060408422819216833185274693512176464528695816834117591719329161459614470898578,
45107023430063583910501536774155834636464871767489822849129779478601683502499609029191076185144619749123184551307829317900946318728423819039117393033827185607520164936093355752648230812171374269166637816153504899903771692279735328687634521119977241031476284906538897327605614382531064293156939404502809509955,
44942481407194355594526319430990732914161306038733727893107238769762436230554194665330331399070178440252512220074440738330919614129850915702225975749990197580458144234304264611157717277107631254159874244404804903207956336470640258126116040413594545594312587707968484828311865415561649505351747595950135313055,
74764911032147750080575941704009403861201468832872335423896139732228511595844265296159531196579211424833293033892404239722240723849588721212607563591603339144868759127715357494257511140218344045107211801132782808819114132958052381765631174360301560170876350285840617814251899823514145383723898550435036152198,
46962429656701992504017125589577659149171438966312830483205577701845549829386862220896081413656426049286589194348919983882156258319785701400209198037651381871531123012850585249754238317404830873966383424425791301489109003207478046656303409154457167524231804353249008039524700375965084257766838314019302746742,
64304224040125180639640628698695764849297664489811606004078218958769133116461411482193001765579312216675784696972157150509838590529658844474807262453263395516811839454897694313743122040055257521260462009914647770411359305049830038967929536908007855890346136276542967989756025117786276125299840855181331180103,
46782933048826809739639384067426532349679203877534094330032556286602908941792078814921862512770565052474022433831410343752811802850292502974166140578845859480530115528627610586351454203380970456523772907292546452552438864222700263531662100174993450102368956776250182183322368189790373789138114518993590589442,
46796650368138782061214108744970506145489484949469903888186341750343113672727929719381507094532471647458568052062986277649273067279094490286749124105387626809501016279976752217615858449863411314351293075715739892131222174889260281020467150012403560091002215275131817065827270711975309669902111981215859949640,
55462011657567137600675455530125272275847861401364920936267898827935616932823934755922686303533408538768202276697222759764057074350136310551134935750334313749450351409912631114703574849251450964541877480617825793379627708566399364063857126620813899373224368699579460828964852573687830929622186437976785928276,
45825604398822311266638575603850100149378684636497580981102522247314468649087809906619539024304204750085045573064462227033226653083160866690796726306450491631554721752122671162261048295704207667166972611440714505697974451755886969112708988992560246310837123248255491984012499562576841907527577169951618941219,
45576132577379730087959435288444372507571326800753593124299499667363595835507537450084200287143768263840775770850353280757291558369364116600529117172353389094506165636986299716681291826820972257699924629495725078755708405662200830061162157605364021337112659565926754844474981740294099612149931764084279449723,
47659337427126460748088544338473248264020533276735782972261841975455943967636396044862441210036296256424691357875234203411099757358432557521627190301876189371425541774806525737188530149708720668140954501444402505055805110659012038285199023667045331218720094218646361500928296521842280523486118921177807752906,
67298361804374286009815570081736465673096088851150230516479999241328952558013684967920800592861485696032126300077935804459371535111540222595506859060394300349866950364263495583510586598207190316930435380453129453609743997074311053166121944517505124077887261673426024038738660133747557081738723290679145104302,
74712882032982334701651271392459415793322496964169544973155930380139648285450497929836962715014986571500395657573186016807385313577227209155660971457530598278196986112882133900829201170348080701150149149489795538318045834854951543253248340943114728736113030359477386753315444014338080246560338681423429468633,
46677756776926359818383446049690387845761376377538581430080805657935091553583333358236324519941032214677116924272695991172265127645845361920553350536383094161377936107890227441141487002242397492079794829447069075875093664835273925513282969407992929547225775261450344647170996791999317221298317718707231605323,
61831410411552003696846616179423892735845444294054274063204624185435461932871919164839655298046377761496635611313147369908758060224450158453530980488542818839240794729757535051405340219090801871699221940943410412046894052226607384413498865725116637074565763410934994729189048020624260422695670195023205253202,
46654013151479885626254364443099439189574020064330208292507386951586366424814764102678306128322400596219913203073423477735101090191418682519795988476123984279216712584379386525198003002930352852116754731748041512896377084643964101113524934068517434050056653545546276152461199684477699736787735362222150861262,
46640287964175817604544908081434424187852094598979942295839140426977066755777023015489006450715371395718589732239378110391535776423926611761740698382630150776436010522347791702356709579793927950152455860163856159612750090520007186547117957823458336505699626375821719991807307560129234969882269502833158384249,
45011013924938119081256823301468055190153456353250477977070523280527955457023332403568689929476668061395186633216026871930920025971047762450856375184652947763365152813091457269367895846528114650445978506835816075174954619843981107124083577863274037397225238706531753020785924639336567337720459047356577950325,
46766628532639232571586501148420289677304680295064405795073785791025745354476518813740905848527493127784310722543847372727839693865696489682535938511004398870917767233832919725973362828395760090911083640256619976516293087448384868760932002642505508784837935766225441431426744098725471360551702315994066010729,
46978257181668760021082184906647761327814208338468087188705542321083242113477909147125217368764065894560289869650320759602372925835939716168532107263268744017672703228546230907206860063200828811372974379704696829542397585299025948520980156594534390277730855919055414968775592416185271637745786143423892930620,
47567448123628299671867601550635237126512520981668887619940528521444118617992841308199000985813945398450063664544742448325197611670262780975570219000258728879072492773278553814250628985486382618951459225915195904149201199722289866310306343753975163835537488362296412958224874421598077835589650575946772188517,
46839596935660940430132489680144480932412716390473526830608946664880358540579682924359104962510817952242061338127896196273162038560948424776174499357653401876467125751215977097535370540938215350317546842570977497069882941362152345621366249630586816861868844980495733341356908424933013526432787061266234900502,
74723854840215809148727875546395247330074359740618439065674055765739345828199185917011419080881765866509764958920788725680589436204964958282268008494773174202406246890082045323666486657531750178231004480355595429865079362346335657571880667658340758273946706633313836356367497625663137955820298525308682620219,
46546085278480314947343911705075204159607290946543469745210999695203480170558879641813737793404674931837775428792736512283363265126896750732313379909939038093588539977652478568924871774682440835993202116211444179722307775761251350445185630291906172150355917519694423140853530581611865403068068679942454264433,
74597668739258309708964403016416865891651735011353191041714800172840818763154181517583153513214473941228028323896056550109779245505063331420600712665161018976278837722024607229156203395303864268806469693088976162493349199697650536201062230143291200826968822055697615294328065764857409763098690574072130497091,
47202680968925712944018807540321063242487537757359552811811795922467201322499694058863594100874300069761442629104054537777368013208431463731088930868377430278376244535591961081438939416155990157312891395875067448994245065015300370297199980773295594892548504065001771556640378169005975365835937655179430707975,
45078547362774395872762197288807707130492788326603438731905508954636345312658152312150427139009352443369889681578466109334971897216038017890222949841295387012181407049636116094903728312583579263820369006354051693051358570098020868513724662070527588327829660479644748072236871078239520548019537377962503789631,
74378221051791609337674676852396883605562234981537828593672333384470847313015682352686636420166538275765184510311719681794788611866517027115487616029023598371489081555264775518752095991016346096381550505474237101457456186859818668156247791354267069486421226286025328283290294798744695174299287529826160246820,
74354846279621296623596499587370919206761039780742763450539235993068448625391219516894855395854388390931814240880232692364149409942794554349575470915547759338626085943215051266906423011655195222717468842977141277984197241779024577858798401215033222517250903386859257744188781591552139285488058096984049762883,
68023481982347930300414051322264717786672678486306160484796644975134801662040583374872427160427051123183320159275068753336988241503863943767038898832460138547201933733298056088866825352941590082388614340598607332670612572628227497910292143693736933444598691139529595321949390776386233988370350964617223379122,
46766625853640148884650044160243668412482802896863916064642374957627945285777873894211708308702568730198533754835503222398001408540685155079240346073824408764657700783749821601675227817402320918266560783929235428342971673654449122526918296745830000543248804372980662831533907542305989176837879934545750458426,
74389193823494729896230563740473574991994105171918145862571307990037991812026379134157447890016745520613241934892413182184193439160302323933645473579003567046244748180675666760445727673983404126935400117153963222433808799570566915981948769936748607105810880297190319556445202732321066835805632077098344103996,
46865377097945812635882169084126914453736161789190225017565372210633851016150908943209872773111834810633999105532399486397533738550665225831265763870039586486748849862969330370194079449240073551130375981466042376733429500178373596837848173713425720561668815506303376938365501754163420074369775228290801959477,
73922867108064892613425221351204477096708253348079231251849132859953240011655623201816225501220113046635004735909455874415626181311787408271174135213419120536839728858515004842761732761534090409914240815428528707890627028686606755869207206783120991863306004686626173381573661596659479213821585482825212019641,
45172858770057492968832865757033391497471758225710911999750467497752174005601279349370910617921076118372128741033461272101226576724617000540145586305012227997889582927244032695648914415791905300237760894191876940782656963710982647935716221395152683341172931907885990997029717735829733092491940364976093446728,
45109795039483714048374751735816824524845241353669822839107331906816071859466610676634448915847839194485505735490372853433612976597030116157693958841952940851264025645092496469382419438999954654033980641897319354958113084127619935951963222271868877024963276138843734825478180746084834829099716690976726565648,
47589507128076674491312052447361930509568281897399893437567173430219695757563759789412884050649992928662516257717275138164230199372106409208511264701629774087702135656236954985651917083514911985541447056535262459378051969615741418372146663342200373775103335027050174899573743992729538757834417317324878430895,
45035701138652961718217921360607241828284051676463543795727632155565352595884935034699147770191571215099255395992643864619468591751773852047265921122109995196363274441010745195183491298455233109698314763216629332768188460581581169237168199972825899535110329872901252917750599930783541638709008851372382175761,
46502183226826946826944612312531359051736556747417642432204011560034987981123412813353306083816959319425580641877523785284593614820164404436306844185830031649667394478336067779559848196743022867309626953352769203749257555748377122341232668967839136420496594549244880889229770184121136870572548340680399864179,
46466536479481300846695156325082010743418467018353208249312962380834060556999236700525314722949666643987063960719440776779642094998086752693381488941591365228720177936005448379375825254456017649644900617760240085001492118604457524708247129873257182390033099868548815361925722694828950683600206325773191506485,
46386585867633292179065381634332240623277294178876126278565560684975429166917524604350629111412940178229012180357166598873745935637454436929324090601098439826977860560776543903267720652041199206426581941817936137669224086821090541125635219563614400668875190282399017320758490316651901770586144140841569708515,
44980745915465736659753338468791776859500819488774276208537665502033946281379041256431189653514591327805390075154775792895147942803012498736960187964717278936438186102298561368489913759298664674531829789577953817905665744968684037517080489959685085134131819152284950905466103250327614803840020889847476988227,
62297803949284338688364946209420202685226489923609353189858380545904216367658492429517145261810286751903223902409552943212184204593631978299398004376502276541040140763574586812515820083402785480016486019294281034270832017727639684938418050889208155088588094089629520677106516892404063004356208048550279889454,
45389460884933563792000897718517623241093523369309088754497686141457620364012039510855161335114181803763019303245126570225226159424619227843490170879297971285992632401138236829471713049885104280827382277875501379330658034407152676682445101178467366347013909787642212359214565797727804474591302189293729071829,
46600957569621918511665866611968328028000669754526824349221653693869940931883839651664052090550006404473391668776591684458553444677383121332545543203157294653563389842254874478289957834472895890250468889933793483100295784727577196252867371134365071891958842876656724970847215341695955674029923085912462265660,
45068598737131151134995783339870510166101015626684110954897901426060599917942760193167616700932499801297889057995279811993221040063998484685319347616444017584780116521387623391126450566673070777253392187371620092183209145775155102927855045551194914457401690342599059918187341637549100843505860816824607877733,
47540015184436031646142057476483136569890906350981510480527759886977111536181454667537105568672699052030506958883613282952898813948596482879075742127580222469492756734502109446118309758485373667053821009591448009481453707818990655014592513627124616986410704964310910191584445058023693732015636207825684415073,
45153547699226085008849488891309555123730682854610776106030074098039661135780817204643879356902855466391983048048655291161624203141902257432332385197217700277300856796108949654467324164816190821448405887653660299921109509133203547792961683925989452159591366921797297013605383803686051938591055620815798714391,
45737995338132291133507298211528550139151708163721418858899735497936442227920563671780924675248887877393362831086487695098229026894744947631089620189128290559332231661715246953726006267824855115621484672589537029170433487646818427301189382162777050777721096858213548136907877745274784469440039473743341682869,
46970025316782775024557151919431003886008815812412670874887572107848768130392681653107107189831562098952122068676103513623884225350381784413303467087278652499754165358384828071836242998132745731474174034606136469147781181191468510810809798810255685948422568643902976475523956049226861006728467964367549421579,
67310305336815792588826920942676732337689008083985032134688885219516327797969027852770467940107117108589607311076725085785369925618446968155850017430364162202681309281965707883259854589120894841133891843021919667773307910335443267827400130856413826151547410539229885593495970302613379614569108945925895013301,
45139941179628542074697672248649699109064766774079246734984000466759262696799523496374839773922354315607627247991531470941579938738719309594728026550751566741983153091603560659470701491399426557236949480217087253745232319835860765328531514062176757584556533474716640078555249821153138951125762010293376785304,
45826959687682699778059792957106772829984093769756873654626076341111033469581838592068068560939091320338347157822455108349580391410128960348570706168148332222579034035250568939759129345466492455802747789420381519905711731135304140054575292611797156943141116722926298289535849888161737118094462116837947933348,
47194382301828393977375038423963533609718408151654756275503632446735406363613528405179037784727142662653266033382337527435579197376970413735895626478425092010804448351127831404415272610734385804049322209960410718404923611263716946564591453974063553963727641865517804253302974035066758362601699667827556391035,
54386721761910312531170222095590401314769679329553921757212813288023041520529737907084283812441234041492730742137343018048320020302990804936160324696582644490006980722875565979162018034613291999084085990847627665479978006069837670868277309067851299807066841226513838983711293253900050497596521463111515799565,
46728222985154767307891689261114286534556639586535239488606691045007357817425103054513823705566305704494493082885287267976482052198405373197433442902974612606076177260902811124436457378673385587060725645132062936996888288860525813013986984347844197018141788170283108309970177206241317032078944099628717490423,
46767039390105630150877940529137136463144444223536999864752713785332406719165886732319933500207373948607625634949996134248754829188245321556820710033604771888595354998659677162815413865761296401572343619170979452152598160552399201151675854754439581891395900798434149842788912319915611453874652364582587793433,
47463322291254844322763543280547369580731051694298662979236771284206484799560344804156127718693725699238963277175306089999589030075189094723800023139377553659077636042077555482642063382330940313618674867688236624166338281196343941762875268037936857479632911838774438417833648047422373900456926185543412039740,
64308525214624899037633467199698581239149514872489546975875196040096852756938997778060329063685793764624985930132297741027199234341332969397691205919305290726934892311684407269165836436878588389911976351891612248541750099385778055228183152439666170375876347951460556238772562849222358300238651784931626271569,
47013344399765628229229035270490077593532537872665728908651085047616899671273501009802979707126639224293740346090941545147091509197449791880045141621327660134994261322237344421422455746556935312562600884642507737381257051010717496771551070064429381312008001051096951124545553669273640595923585038070639402964,
67303776614326404771917543497884655052101110207342934088695345259243335696964676178536151483634902032124557642483541891258464193908220080723496102441339152097878893267785647598612710491493800511832429137265403742097343947332740952616941420976835231737141089528397403194051603111775679790611498784309382717653,
45077944193640784931268927188320793930888871959187956880895087361774845047556206785373892936299584832627675542929300254481740804092709635050697269346788855024555894547759884322703711836647109833567665908768830961440379802390074857131413122989247624838236939466289926445354316376819720378656080175275778481054,
46586606048931420608699303751448110289781958443829767179498124461201662514263032538101739906727657814147651944719833789134809210150526843970416361361527848332507166671212009812909602675656489678418918951502087999406410942934668038549662449488464591308849034145293116640729167336645347799809161859948481609731,
68019794428429436080766939028355771673901711193350868818922525301047207319211746892545954238635934051988784398750592713885157912278459557222773430067904785145053446994631120275961499903870022978019864767811931545715123344372971694581066578732942057590964355750385236631522800157118359682581910508250118662733,
46662238153909990821936111345554875294846870341676731046039804432275679886148227791455236052040560250394752330042510460626183621225901903007926936270479719810243082100762820473702610553122833312156107819997425481894948721356390789052284462436550487741316314994664065427722363691959769160676157053005403472277,
45176854659423337359673689720329359803730384893822124980358482301154151356599646440589890531303517802634249162787045958525726866696674838498019945724603306480592532458728414542733000421799922476463618646760340869635182845022977016601361941577170310093173888405753708636756399326526920103079528712620251048571,
45077416557053907064042405439158700861577623875211957115080309135414357848662969941530725296992669342405984888999463931859832624706228226047863404432591564813363263864453288690831367295490929678447045150700352247454993035404632435996207677803690966434966548807043841904138413340326849384875259591021185712128,
74723854782939941739566827394559302993347796702056351666644080025341679234279364675356871570217606171179275486332619001173456212562492340532452682643240550764805297361825210269682586405373288683791709837595618786875206585711425748183412362932935752387742925039014557733075492093496438362394801048956096742306,
45665571071858784251558470508112437551996066337667060480080632077197376099669315027812721200170392964951518348058066427639060660538960203642359406260014897312533118583975696873721075058993161867283248194280790989549529326697386834779176633877697273049178166264070783699277662621804591153746061718468861772400,
45115275457878515640674352263744943077872342997431312071197971474160438007969207871642589892500465495609483456214152322547745360535839983447528821775873865677903314256433413630828894099778895763457035612058763389780686893661394047350247523125227623064555414098272699203011455541453356025719919551128598368215,
44942328874328279343322865883800105984923295102902198244393054311268402305708141856805560010825816220287727081925034485707532663086956492571401131664777977608982344278432117797167640311723246885142175656266749274636166016699308727501250140290010882488643881048594673865807186296817950706093318852674853486985,
45104735630436145240839648124956881206368618942053728816354093468298994643038532708868304131134695995992694149770327568858925467666997401226615940819142474559607779289793795000600864040274008111647712854607552920492004006387459857736257918191079337609164653978339298352009160378765396969672511008323406086965,
47361715290160654890403029235279972301963884901595881583679777975860923962884348568174428285518474416787464366958196409707148988445636909804724828681241218328370261485604890830000735277783828280710898750446292413619402276024977295672496134309051086710297402918828037837130934637534151930027699733674036854855,
45084996729497759173237867041512842164990714682692627474359414213874902226921912814829487098159808561379749350738421204125547586996688504744648176669713547867898389230008426449535980328872875350127648739363338598561361487708088892195707765972508865167191190382705134803141611690472976864722391191541383102533,
46931693765655461742472122512550680169459525685457955137054054768598128781914574555674470165092897013906824142293919442472027405705476754106460684764168623759510968770511932944841397892214626706190661179061884069030070446908428078453208783740081346840893077182494692753467277335079432898312523769027977117936,
47367250188852295540388259531426311928360077341802031140539898702438913408564382266941520871551113286679659282659977801403199584637304102318931174354288799591606503973510261469945276465876794130269191720915388379813657734724699549921207711896450314361226703184330366349049060400839799960067722504169479376647,
54244078719333709032980843767716339906089077311389158612971016443066429323803855213736440538866762275932037033438558476845939600240420128976716324632784047187574763964631555089118291927459023024573088867981508586283991603485498010284039348343153026612459673205973702904454384349287078502787945332970983161924,
47027217423300965356395334001601285920606377629071829462280431309959073644303720411633245409635134222230445609010036842455422363499035314231776257542299643914598015314894291509848845716517882771626144852730477155511455674681810390103243813612847406872776499727243436044741533449058368448723963996823301373971,
45046576892942963199101165007718851683600205326589333286720094555223010710004689763910285682558631264647605597366991363503062869019923632222907235068357054297618324381678451545868040614036878155917904382514618343226241725957313509336038283734427276784245035117989399370704642032404819773154162457625219366959,
47368239096851069480174474510640195063131441296408301697850085220556576600633314288849023294317798552330106346114260591079437448927154470231049568157928234315001404495012646174769987809249296453245881378015511514803373098845232802545527433061307436982906083683812364155486911444570174957131915947693329481919,
45063073662883791244835833219504790193346179298616274383172606113167586448239654342788988097988069014164666107553917113458263252524185837097318712046486721778612760124903444386767840495189072557954273541504530634619228535962908651902307302534692759614301786078882705589345637448537902708299738693541280153668,
45167372578729537350816941192270191630897966742928727475228693794470085138707915933785496183718387415744783786481326181128070181951092233477225789472074553656226392683811235887459491317166909052486136667462746597425752659737255863140663154615619851629119270887294731311088896682087200644923465478371113107759,
47378723814550250682220692111267295538489669126304657058763617825230145507897154791530221614964920104904545563163930844502546530290078452743846015464168725330707174941012565527192743632168635191365598560869432527147345473981370274958000587867486404396957912504408898700656776863526930611166532667177515795317,
45137235181144245454951064294135641466218198059543750922785620816177450874493899489812733787218211217998882148301159323223634060229780173404480862891273721234921434316216473018589529681402739725174381492401623887250615406372591037284083847377947275468796574623317438067639467917312001275410699265867767467257,
74751333618493892588706415027741044813099252909661549900976601998498242615227866764799823879506590676365106762106122085277402381250676979762998874650066987610666070595907763723781329417232475998220933104302087946606044708960086439383304454275134389701508312514731937973986734217590137079127661460773026054814,
47269843806447159933036841242146995745182043504214858897632580390174453387080631422803942950503586828109565927425804689952452430958146239792253314746734555478147055381924719680221033226781649746047644319781270600278744093039559599200725317579334227753776200768887495613491926182834376646426651805441912619659,
64766575389902141604083386176217990470573576869353760662894976361088464331848951008774413611313858264589933595635571912704231962963898467723754238693010775770203397987773471840872534798051292855198253098387226317339021342666798016151833117023178621432749607852334247791321935774552505469785662024745874464979,
45796473927107651865534149232967727269780003539199374316489241174960726571634940439241116688954045866582976030935951195476712767689048391338554683904252654760166207031405012110190169833373941123129511058604765047667643553865403386616457904183716564570590078465737093381611296450197507542695679607079170884407,
46782933048827472730913334522505026145022476304527254966378285638741166437582394233076044935117714862861103906251818670323478696297739160458672856989172917433114285224447704018891533457437148369712996625401618398225682944410783978735546017697290298027025971580305967800041265630866985011351993127234888685683,
46637544567294995982762039783775107792683740689989617291302935986162797378684558722731997538761943368599521731585335070788584221500804275922397885503066534035487284895539456589952584611944935224724717462596119007320582135451954500362501669614771346109813579389508831456788889986554582977087273054709286158408,
44942328874450902557546973546611741550955001860073508592313544935318469724197050410839465387536877650818770058922720124322522354105298318386609849131228691749353631232470253194012507937781558706449950836114737565976993473092543855811613121681075482164055151112851244682021588667009263905844626380672393816693,
46904251430257171542701138253693344314320953544873016861216313648303244421571443086840300179257846799238901708485111025977941098395240610749967299742668274701792288621059059614357685347276830762819019725642810372554045522128787364647772309067913805934445874100282553396254750462159797259621700773380312220469,
46895550445649886890280492505345699317887009026622201127657078480903033502034070038217208966536485654404462556556050786055457905684891415408410766462383909031755134958246650836154080716544137201894435053547182007269841839904318495863566748336457982594073643016093281950128994541212353249581327478967346768457,
44961681099849736871699819586195323335657233726578289416802795895628789795543222637794864326930104413833205896227496600137654186470545401625307990194019490862225015472822521691522575353536450997056980656936733453610958161491428180802392222910671925846674075352930243979422243657654886183543618333957094989993,
47545618002509884255715788667135197256958614566695940210878979634092922663229031249268765265133567211719061096733565049301164341637282268551614083064224620041768987849930983257290835643389926150544395477385932877503822648519385594220852719646806366051985765274457995449881653861859946192865200201539196338521,
68003373818436372353397642524795704844274826853449527804103293145898009632192890773203263022911114420722285788501760050467413504188839001268317370225332262998153782428353767975610600159920406575937242221633116347034890952704529202760552494757126267916035526650063411789899194678539040019246386798107011171037,
47430285637256574382026424204118501071000370221670716148339158340111090711950083116872183033992703945477850869636246642911491040359388301522915770884823708898472664879381012858991260537511579810696363381502673762889803040421284983601593860889315511245092326151763471135256710226283190580131857924978177819361,
74751333621641431091019603030475104198723929962304662672416688639005876523498169305782135086805966598373019343509423035033693556924872332195514729491083318896209379467913466640668730385785975195398847323197725631210436846849162872856985650607270499207410337764934074041094398682575666330931735826829754417155,
45112559788660122256937467626271832407655711451300493389523866879857674318549447977870645377676932118971426952144212056572488374834827451314972863020917041028698928928201970273309514291238398459733739607321326916574914747240285615895164100817728409839198395329801332422099704304147780469144082640075772576386,
47449539035826819856621541297917792129107464709375090220475940082421959685856229283223100472088560451573347963588712147717368510675424083130536202420821763379155929450112777986561127405406432515800718452162101077069667850538220470972639703516449963156229130649012068085039057952995127672856566715773219636163,
62679031842589340879383774592494861293615867307426915505439592237698631715559586728979626246180678092750626898334344094821670347930338078675775705113512359415272629627544501665719603973429792497884507628406511554549552446915188908132247331438951327158069013222743890285427158862948835116651227589826067587033,
46205946088651938709530538902193107235109616730721779304044345403299523671818400402606584439550365881908813655489487798727774657056852436871170384029047895178994977268429265503821128573956535782627210049810065962808173666802000684091255523988707280966918924113697956100596014928135471810181213044506999488880,
44972609625532085791893894940828328939341461543833672224744368320663057022220721998775902883199297467531411901562971842607815906963716343798716443980359282295720660883454635354553645944279603326595770290904149639093679172114731440684628941914494189510840703389692080218957148881443203397523769379457101684699,
45995669723587900635887739136821996545211099944780094979329601935209251560471239302552667718710454298476210721534388733896679626604258828562745610667479774499016876102782942848000159680812637617746464711704291952507645435624773569834332993247140862819034093096674957264157603672687074004143472704562259640888,
45233095292018084144414106465598625185313025457553400043688882364353437058023260064605876064793452513340036962427778657580319030055851176888251935135744762521005851281629470351247439780104218266044331007393412631609864877578774120248140690335245612203493151236023474316907053832534646167457498508064640440642,
45076892273183000640337682556952330268084056115502778559578718644795330984459508054340056734272414858031038675913156916113437589853232765788164135130178391764177728173820545678574684052894648348814227791244783955342224209447901275687842064845144265152942880722975865530355235703439530852240128110943991824403,
46914596178349570301317003475807980819918030954840300776511510977920612618728294882875162106034283585842984925728240008377820522820150794501673419854431977207870670296166266564820747419920566603269716843949155374873033054867655486063916492561964344738483212194347883173999753853374272218375014726014935155389,
47540132011570463421326041916590071883952923210828999352367840447912286787211197401325058929479507264908380532929484934500946873845631973187487329259081378617197092007193272373498600984671366232762003525694879727508816955955753679905923456604113714993523472384259363145130119872161056126236166149972368409511,
47268447162864516710806337692044501667223594624066183465942123837291629564217277502551812029027494779664865521699718048763760052488164981160385181842428291537848068451858496099308532681206664062736755924978720153246708882554626232273059686407009393172818492310603154520303734084128774931560841038716165166485,
60108873115252134105949865208945274624608941949289964406664713792847106443874234735679416967345429705958688245752261274437142933561940272807328883390591324816274935022605461935124364181198506870707882362794211526716583851807013922273654896816970939164754584000094430769931908055926931608681088619724789040062,
45708691923788368050184333569624537924678433905961431827563697797011929672805689941440085256432766965903481233764099729960280841242453526431303090001671482462114893464838258679388944821718874283211840929299494800925624288005920362247740651365932716022713705863113226353073502947793253039645167508088630920104,
47529040065088831308559857338212307228367953787582543575941159905246946501870519179895589458372927496076691631963029751041677355412037533107533550450205973575332710450648420600806270220696713537754915283817306607872982132065176759416122676680753069681738750075842671350417362814575594285950668138939426570292,
74778719597047020743623715255691338259618425095068245009709798054686981982783730438075917694870374601354793734502626019010938129980788743943126432835490852631262998177214827332727842856504339036053535995992065522049419786433602152040090046529552596028092421333829811838227686408637985095195633882959956377613,
44978146058357444995660005484675041187868275666133381904401096921823908929703702276313716800145479185332522664155701278316131348208369864923317670654069445928827925438701451995165173644133960038208224728754912970826331835677574636756660130326258457399032384673750441849317283367400461668989095486554314588757,
45919784811350238568197804685357417174204351603649831454387102603008252211467504171437039124480166550834858819641373621487970162641822448841728420078603309898500138794316742797220558214105440653344617914005675591513746284289610626423882598047538234121941894461887324876151907446951566942880674249065016378299,
47556620965144415099797795323586658518756166402342281729183952367524562243687385266622159406219278258724840678440475908052330293657705072951781675269615338880978427127499231818711272336705389235221064373378107460852869557733231634782784690004698931373325574722922415328825992060573401635778747249507193903293,
46678700374500104337727582278087299448923834451120634313870989539177439053149092750591017308740173523048895362771098015413971253507894626574741162162347788234989930884086933133831809997527321286018505894416040058732102417815450909183584067898467057130377078199608840246488162935075386966564825296996907434929,
47605957799295768649597887935586039606120783452320737323767833598777009100122943885667855731272296382619730020329128118551843508091065359900605073747094843482381012570284649114766157738352155903971783231920045962153247244876610337323380176022793289016913658861707353032099412526011787287156986792100598759505,
47529035933953588265044291934268935073876595199085076092876439950124579129415011361298513305985271708750853742138975904998848879067793026057786832441050705756839669142948117487154062432958517595406318541795035305535287683981088431473438842774002248442819311025231325114818511414596641432134411740258953592916,
67992438956566109461829005134114499278190115690221887153229840201132364284414837503906120118088615045822121802349301260656906928336436340826517076975143112876725633974511421042429504095622698659327252790388975955215123813336279018741348386361462145958324966017349657239676595007949807860051422539268706140173,
144341503774735055760424018329479084630471928785538671499046350027535475422560677840241805723451081654]

set_option maxRecDepth 100000 in
theorem cc_unsat : ¬ LRAT.FormulaSat coverF :=
  LRAT.checkW_sound coverF cc_K 14 cc_P (by decide +kernel)


-- the cover side (shared leaves)
noncomputable def aC (s : List ℕ) (v : ℕ) : Bool :=
  if v < 49 then Nat.testBit (s.getD ((v - 1) / 6) 0) ((v - 1) % 6)
  else decide (cellOf ((v - 449) / 8 / 25) ∈ cyl (s.getD ((v - 449) % 8) 0) ∧
    cellOf ((v - 449) / 8 % 25) ∉ cyl (s.getD ((v - 449) % 8) 0))

lemma aC_c (s : List ℕ) (k i : ℕ) (hk : k < 8) (hi : i < 6) :
    aC s (cv k i) = Nat.testBit (s.getD k 0) i := by
  have h1 : cv k i < 49 := by simp only [cv]; omega
  have h2 : (cv k i - 1) / 6 = k := by simp only [cv]; omega
  have h3 : (cv k i - 1) % 6 = i := by simp only [cv]; omega
  simp only [aC, h1, ite_true, h2, h3]

lemma aC_z (s : List ℕ) (p q k : ℕ) (hp : p < 25) (hq : q < 25) (hk : k < 8) :
    aC s (zv p q k) =
      decide (cellOf p ∈ cyl (s.getD k 0) ∧ cellOf q ∉ cyl (s.getD k 0)) := by
  have h1 : ¬ zv p q k < 49 := by simp only [zv]; omega
  have h2 : (zv p q k - 449) % 8 = k := by simp only [zv]; omega
  have h3 : (zv p q k - 449) / 8 / 25 = p := by simp only [zv]; omega
  have h4 : (zv p q k - 449) / 8 % 25 = q := by simp only [zv]; omega
  simp only [aC, h1, ite_false, h2, h3, h4]

lemma cover_sat (s : List ℕ) (hent : ∀ m ∈ s, m < 64)
    (hsort : ∀ k, k + 1 < 7 → s.getD k 0 ≤ s.getD (k + 1) 0)
    (hcov : ∀ p ∈ ones, ∀ q ∈ zeros, ∃ k, k < 7 ∧ cellOf p ∈ cyl (s.getD k 0) ∧
      cellOf q ∉ cyl (s.getD k 0)) :
    ∀ c ∈ coverF, LRAT.ClauseSat (aC s) c := by
  have hE : ∀ k, s.getD k 0 < 64 := by
    intro k
    by_cases hk : k < s.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hent _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]
      norm_num
  intro c hc
  simp only [coverF, List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [coverF1, List.mem_flatMap, List.mem_append, List.mem_range] at hc
    obtain ⟨p, hp, q, hq, hc⟩ := hc
    have hp25 := ((mem_ones p).1 hp).1
    have hq25 := ((mem_zeros q).1 hq).1
    rcases hc with ⟨k, hk, hc⟩ | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      by_cases hz : cellOf p ∈ cyl (s.getD k 0) ∧ cellOf q ∉ cyl (s.getD k 0)
      · have hcp := (mem_cyl _ p hp25).1 hz.1
        have hcq : ¬ (Nat.testBit (s.getD k 0)
            (if Nat.testBit (s.getD k 0) 5 then q % 5 else q / 5) = true) :=
          fun h => hz.2 ((mem_cyl _ q hq25).2 h)
        by_cases hs5 : Nat.testBit (s.getD k 0) 5
        · simp only [hs5, ite_true] at hcp hcq
          rcases hc with rfl | rfl | rfl | rfl
          · exact sat_of (l := pl (cv k 5)) (by simp)
              (by rw [litVal_pl, aC_c s k 5 (by omega) (by norm_num), hs5])
          · exact sat_of (l := pl (cv k (p % 5))) (by simp)
              (by rw [litVal_pl, aC_c s k _ (by omega) (by omega), hcp])
          · exact sat_of (l := pl (cv k 5)) (by simp)
              (by rw [litVal_pl, aC_c s k 5 (by omega) (by norm_num), hs5])
          · exact sat_of (l := nl (cv k (q % 5))) (by simp)
              (by rw [litVal_nl, aC_c s k _ (by omega) (by omega)]; simpa using hcq)
        · simp only [hs5, Bool.false_eq_true, ite_false] at hcp hcq
          rcases hc with rfl | rfl | rfl | rfl
          · exact sat_of (l := pl (cv k (p / 5))) (by simp)
              (by rw [litVal_pl, aC_c s k _ (by omega) (by omega), hcp])
          · exact sat_of (l := nl (cv k 5)) (by simp)
              (by rw [litVal_nl, aC_c s k 5 (by omega) (by norm_num)]; simpa using hs5)
          · exact sat_of (l := nl (cv k (q / 5))) (by simp)
              (by rw [litVal_nl, aC_c s k _ (by omega) (by omega)]; simpa using hcq)
          · exact sat_of (l := nl (cv k 5)) (by simp)
              (by rw [litVal_nl, aC_c s k 5 (by omega) (by norm_num)]; simpa using hs5)
      · rcases hc with rfl | rfl | rfl | rfl <;>
        exact sat_of (l := nl (zv p q k)) (by simp)
          (by rw [litVal_nl, aC_z s p q k hp25 hq25 (by omega), decide_eq_false hz]; rfl)
    · simp only [List.mem_singleton] at hc
      subst hc
      obtain ⟨k, hk, h1, h2⟩ := hcov p hp q hq
      refine sat_of (l := pl (zv p q k)) ?_ ?_
      · simp only [List.mem_map, List.mem_range]
        exact ⟨k, hk, rfl⟩
      · rw [litVal_pl, aC_z s p q k hp25 hq25 (by omega)]
        simpa using And.intro h1 h2
  · exact lex_sat (aC s) 7 (fun k => s.getD k 0) (fun k i hk hi => aC_c s k i (by omega) hi)
      (fun k _ => hE k) hsort c hc

lemma no_cover : ¬ ∃ L : Finset (Set Cell), (∀ u ∈ L, u ∈ A0) ∧ L.card ≤ 7 ∧ Lat ↑L Tset := by
  rintro ⟨L, hLA, hc, hlat⟩
  have hperm := List.mergeSort_perm (L.toList.map code ++ List.replicate (7 - L.card) 0)
    (fun a b => decide (a ≤ b))
  generalize hs : (L.toList.map code ++ List.replicate (7 - L.card) 0).mergeSort
    (fun a b => decide (a ≤ b)) = s at hperm
  have hpw : s.Pairwise (fun a b => decide (a ≤ b) = true) := by
    rw [← hs]
    exact List.pairwise_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hlen : s.length = 7 := by
    rw [hperm.length_eq]
    simp only [List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
    omega
  have hent : ∀ m ∈ s, m < 64 := by
    intro m hm
    rw [hperm.mem_iff] at hm
    simp only [List.mem_append, List.mem_map, Finset.mem_toList, List.mem_replicate] at hm
    rcases hm with ⟨u, hu, rfl⟩ | ⟨_, rfl⟩
    · exact (code_spec u (hLA u hu)).1
    · norm_num
  have hsort : ∀ k, k + 1 < 7 → s.getD k 0 ≤ s.getD (k + 1) 0 := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have := List.pairwise_iff_getElem.1 hpw k (k + 1) (by omega) (by omega) (by omega)
    simpa using this
  have hcov : ∀ p ∈ ones, ∀ q ∈ zeros, ∃ k, k < 7 ∧ cellOf p ∈ cyl (s.getD k 0) ∧
      cellOf q ∉ cyl (s.getD k 0) := by
    intro p hp q hq
    have hp' := (mem_ones p).1 hp
    have hq' := (mem_zeros q).1 hq
    obtain ⟨v, hvL, hpv, hqv⟩ := lat_sep hlat (cellOf p) (cellOf q)
      ((cellOf_T p hp'.1).2 hp'.2) (by rw [cellOf_T q hq'.1, hq'.2]; simp)
    have hvL' : v ∈ L := Finset.mem_coe.1 hvL
    have hv := code_spec v (hLA v hvL')
    have hin : code v ∈ s := hperm.mem_iff.2
      (List.mem_append_left _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 hvL', rfl⟩))
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hin
    refine ⟨k, by omega, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hk, hkv, ← hv.2]
      exact hpv
    · rw [List.getD_eq_getElem _ _ hk, hkv, ← hv.2]
      exact hqv
  exact cc_unsat ⟨aC s, cover_sat s hent hsort hcov⟩

lemma no_part : ¬ ∃ l : List (Set Cell × Set Cell × Set Cell), l.length ≤ 8 ∧
    (∀ e ∈ l, e.1 ∈ A0 ∧ e.2.1 ⊆ e.1 ∧ (∀ q ∈ e.2.2, q ∉ e.1)) ∧
    ∀ p ∈ Tset, ∀ q ∈ {q | q ∉ Tset},
      l.countP (fun e => decide (p ∈ e.2.1 ∧ q ∈ e.2.2)) = 1 := by
  rintro ⟨l, hl, he, hc⟩
  have hperm := List.mergeSort_perm
    (l.map (fun e => ((code e.1, e.2.1, e.2.2) : Ent)) ++ List.replicate (8 - l.length) dE)
    (fun a b => decide (a.1 ≤ b.1))
  generalize hs : (l.map (fun e => ((code e.1, e.2.1, e.2.2) : Ent)) ++
    List.replicate (8 - l.length) dE).mergeSort (fun a b => decide (a.1 ≤ b.1)) = s at hperm
  have hpw : s.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) := by
    rw [← hs]
    exact List.pairwise_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hlen : s.length = 8 := by
    rw [hperm.length_eq]
    simp only [List.length_append, List.length_map, List.length_replicate]
    omega
  have hent : ∀ e ∈ s, e.1 < 64 ∧ e.2.1 ⊆ cyl e.1 ∧ ∀ q ∈ e.2.2, q ∉ cyl e.1 := by
    intro e hm
    rw [hperm.mem_iff] at hm
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hm
    rcases hm with ⟨u, hu, rfl⟩ | ⟨_, rfl⟩
    · have h := code_spec u.1 (he u hu).1
      refine ⟨h.1, ?_, ?_⟩
      · rw [← h.2]
        exact (he u hu).2.1
      · rw [← h.2]
        exact (he u hu).2.2
    · refine ⟨by simp [dE], by simp [dE], by simp [dE]⟩
  have hsort : ∀ k, k + 1 < 8 → (s.getD k dE).1 ≤ (s.getD (k + 1) dE).1 := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have := List.pairwise_iff_getElem.1 hpw k (k + 1) (by omega) (by omega) (by omega)
    simpa using this
  have hcnt : ∀ p ∈ ones, ∀ q ∈ zeros,
      s.countP (fun e => decide (cellOf p ∈ e.2.1 ∧ cellOf q ∈ e.2.2)) = 1 := by
    intro p hp q hq
    have hp' := (mem_ones p).1 hp
    have hq' := (mem_zeros q).1 hq
    rw [hperm.countP_eq, List.countP_append, List.countP_map, List.countP_replicate]
    have h0 : decide (cellOf p ∈ dE.2.1 ∧ cellOf q ∈ dE.2.2) = false := by simp [dE]
    rw [h0]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    exact hc (cellOf p) ((cellOf_T p hp'.1).2 hp'.2) (cellOf q)
      (by show cellOf q ∉ Tset; rw [cellOf_T q hq'.1, hq'.2]; simp)
  exact cp_unsat ⟨aP s, part_sat s hlen hent hsort hcnt⟩

theorem main_proof : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 19310785 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hT⟩
  have hT' : Tset ∈ gs.foldl stepOp A0 := hT
  rcases good_main gs {Tset} (by
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact hT') with ⟨L, hLA, hLc, hLl⟩ | ⟨f, Lf, hf, hsum⟩
  · rw [Finset.card_singleton] at hLc
    exact no_cover ⟨L, hLA, by omega, hLl Tset (Finset.mem_singleton_self _)⟩
  · rw [Finset.sum_singleton, Finset.card_singleton] at hsum
    obtain ⟨hk, -⟩ := hf Tset (Finset.mem_singleton_self _)
    obtain ⟨l, hl, he, hc⟩ := hk Tset {q | q ∉ Tset} subset_rfl (fun q hq => hq)
    exact no_part ⟨l, by omega, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩, hc⟩

end PEqualNP.Outside.L_meta_61439

theorem PEqualNP.Outside.L_meta_61439 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 19310785 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  PEqualNP.Outside.L_meta_61439.main_proof
