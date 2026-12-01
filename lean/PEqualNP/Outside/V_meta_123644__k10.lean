import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123644__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def nP : ℕ := 144
def fullM : ℕ := 2 ^ nP - 1
def allM : ℕ := 2 ^ (nP + nP) - 1

def sp0 (x : ℕ) : ℕ := Nat.land (Nat.land x fullM) (Nat.xor (Nat.shiftRight x nP) fullM)
def sp1 (x : ℕ) : ℕ := Nat.xor (Nat.land x fullM) (Nat.shiftRight x nP)
def sp (d : Bool) (x : ℕ) : ℕ := Bool.rec (sp0 x) (sp1 x) d

def negN (x : ℕ) : ℕ := Nat.xor x allM
def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Bool.rec (memN x ys) true (Nat.beq x y)

def cutN (d : Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.lor (sp d w) (cutN d ws)

def cutFull (d : Bool) (ws : List ℕ) : Bool := Nat.beq (cutN d ws) fullM

def isGoal : List ℕ → Bool
  | [x] => Nat.beq x fullM
  | _ => false

def isProper (z : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq z allM)) false (Nat.beq z 0)

def revK {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revK l (a :: acc)

def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

def candPair (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN z fun z =>
    Bool.rec t0
      (Bool.rec
        (Bool.rec t0
          (Bool.rec
            (let sz := sp d z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                let sa := sp d a
                let sb := sp d b
                let t2 := Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 sa) fullM)
                let t3 := Bool.rec t2 ((e1, z :: b :: rest) :: t2) (Nat.beq (Nat.lor c0 sb) fullM)
                Bool.rec
                  (Bool.rec t3 ((Nat.pred e1, z :: a :: b :: rest) :: t3)
                    (Nat.beq (Nat.lor (Nat.lor c0 sa) sb) fullM))
                  t3 (Nat.beq e1 0))
               t1 (Nat.beq e 0))
            t0 (memN z ws))
          (isProper z))
        t0 (Nat.beq z 0))
      (Nat.ble thr z)

def emitPair (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a b : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candPair d e thr ws a b base rest (Nat.land a b) (candPair d e thr ws a b base rest (Nat.lor a b) tail)

def innerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | b :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d post)
    emitPair d e thr ws a b base rest
      (innerK d e thr ws a post (Nat.lor acc (sp d b)) (b :: pre) tail)

def outerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    innerK d e thr ws a post acc pre
      (outerK d e thr ws post (Nat.lor acc (sp d a)) (a :: pre) tail)

def emitUn (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN (negN a) fun z =>
    Bool.rec tail
      (Bool.rec
        (Bool.rec tail
          (Bool.rec
            (let sz := sp d' z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec tail ((e, z :: rest) :: tail) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 (sp d' a)) fullM))
               t1 (Nat.beq e 0))
            tail (memN z ws))
          (isProper z))
        tail (Nat.beq z 0))
      (Nat.ble thr z)

def unaryK (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d' post)
    emitUn d' e thr ws a base rest
      (unaryK d' e thr ws post (Nat.lor acc (sp d' a)) (a :: pre) tail)

def kidsBin (d : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    innerK d e 0 (h :: tl) h tl 0 [] (outerK d e h (h :: tl) tl (sp d h) [h] [])

def kidsBinRoot (d : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  outerK d e 0 ws ws 0 [] []

def kidsUn (d' : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    emitUn d' e 0 (h :: tl) h (cutN d' tl) tl
      (unaryK d' e h (h :: tl) tl (sp d' h) [h] [])

def kidsUnRoot (d' : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  unaryK d' e 0 ws ws 0 [] []

def anyK (f : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Bool
  | [] => false
  | d :: ds => Bool.rec (anyK f ds) true (f d.1 d.2)

def node : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    Bool.rec
      (let hasNot := Nat.ble 1 t
       let binRes := anyK (node k t) (kidsBin hasNot e ws)
       Bool.rec binRes
         (Bool.rec (anyK (node k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
         hasNot)
      true (isGoal ws)

def root (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (node k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (node k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)

theorem bounded_fullM : Nat.land fullM allM = fullM := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ nP - 1) &&& (2 ^ (nP + nP) - 1)).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : i < nP
  · have h2 : i < nP + nP := by omega
    simp [h, h2]
  · simp [h]

def Bounded (x : ℕ) : Prop := Nat.land x allM = x

theorem bounded_testBit_ge {x i : ℕ} (hb : Bounded x) (hi : nP + nP ≤ i) : x.testBit i = false := by
  have h := congrArg (fun n => n.testBit i) hb
  change (x &&& (2 ^ (nP + nP) - 1)).testBit i = x.testBit i at h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
  have hlt : ¬ (i < nP + nP) := by omega
  simp [hlt] at h
  exact h

theorem bounded_zero : Bounded 0 := by simp [Bounded]
theorem bounded_allM : Bounded allM := by simp [Bounded]

theorem bounded_and {a b : ℕ} (ha : Bounded a) : Bounded (Nat.land a b) := by
  unfold Bounded at ha ⊢
  change a &&& allM = a at ha
  change (a &&& b) &&& allM = a &&& b
  rw [Nat.and_comm a b, Nat.and_assoc, ha, Nat.and_comm]

theorem bounded_or {a b : ℕ} (ha : Bounded a) (hb : Bounded b) : Bounded (Nat.lor a b) := by
  unfold Bounded at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  have h2 := congrArg (fun n => n.testBit i) hb
  change ((a ||| b) &&& allM).testBit i = (a ||| b).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  change (b &&& allM).testBit i = b.testBit i at h2
  rw [Nat.testBit_and, Nat.testBit_or]
  rw [Nat.testBit_and] at h1 h2
  cases hA : allM.testBit i <;> rw [hA] at h1 h2 <;> simp_all

theorem bounded_negN {a : ℕ} (ha : Bounded a) : Bounded (negN a) := by
  unfold Bounded at ha ⊢
  unfold negN
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  change ((a ^^^ allM) &&& allM).testBit i = (a ^^^ allM).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  rw [Nat.testBit_and, Nat.testBit_xor]
  rw [Nat.testBit_and] at h1
  cases hA : allM.testBit i <;> rw [hA] at h1 <;> simp_all

theorem allM_and_of {x : ℕ} (hx : Bounded x) : Nat.land allM x = x := by
  change allM &&& x = x; rw [Nat.and_comm]; exact hx

theorem and_allM_of {x : ℕ} (hx : Bounded x) : Nat.land x allM = x := hx

theorem allM_or_of {x : ℕ} (hx : Bounded x) : Nat.lor allM x = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun n => n.testBit i) hx
  change (allM ||| x).testBit i = allM.testBit i
  change (x &&& allM).testBit i = x.testBit i at h
  rw [Nat.testBit_or]; rw [Nat.testBit_and] at h
  cases hA : allM.testBit i <;> rw [hA] at h <;> simp_all

theorem or_allM_of {x : ℕ} (hx : Bounded x) : Nat.lor x allM = allM := by
  change x ||| allM = allM; rw [Nat.or_comm]; exact allM_or_of hx

theorem negN_zero : negN 0 = allM := by simp [negN]
theorem negN_allM : negN allM = 0 := by simp [negN]

theorem isProper_of {z : ℕ} (h0 : z ≠ 0) (h1 : z ≠ allM) : isProper z = true := by
  unfold isProper
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h0
  have b1 : Nat.beq z allM = false := by
    cases h : Nat.beq z allM
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h1
  rw [b0, b1]

theorem bRec_eq {α : Type} (f t : α) (c : Bool) : Bool.rec f t c = if c = true then t else f := by
  cases c <;> rfl

theorem sp0_bit (x i : ℕ) : (sp0 x).testBit i = (decide (i < nP) && x.testBit i && !x.testBit (nP + i)) := by
  change ((x &&& (2 ^ nP - 1)) &&& ((x >>> nP) ^^^ (2 ^ nP - 1))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  cases decide (i < nP) <;> cases x.testBit i <;> cases x.testBit (nP + i) <;> rfl

theorem sp1_bit {x : ℕ} (hx : Bounded x) (i : ℕ) :
    (sp1 x).testBit i = (decide (i < nP) && (x.testBit i != x.testBit (nP + i))) := by
  change ((x &&& (2 ^ nP - 1)) ^^^ (x >>> nP)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < nP
  · simp [hi]
  · have hge : x.testBit (nP + i) = false := bounded_testBit_ge hx (by omega)
    simp [hi, hge]

theorem sp_bit {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : i < nP) :
    (sp d x).testBit i = (if d = true then (x.testBit i != x.testBit (nP + i)) else (x.testBit i && !x.testBit (nP + i))) := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem sp_bit_ge {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : ¬ (i < nP)) :
    (sp d x).testBit i = false := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem ops_sep (d : Bool) (i : ℕ) (hi : i < nP) (a b z : ℕ) (ha : Bounded a) (hb : Bounded b)
    (hz : z ∈ opsN a b) (h : (sp d z).testBit i = true) :
    (sp d a).testBit i = true ∨ (sp d b).testBit i = true := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · have hzB : Bounded (Nat.land a b) := bounded_and ha
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a &&& b).testBit i != (a &&& b).testBit (nP + i)
      else (a &&& b).testBit i && !(a &&& b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_and, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_and, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
  · have hzB : Bounded (Nat.lor a b) := bounded_or ha hb
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a ||| b).testBit i != (a ||| b).testBit (nP + i)
      else (a ||| b).testBit i && !(a ||| b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_or, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_or, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all

theorem un_sep (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' (negN a)).testBit i = true) : (sp true a).testBit i = true := by
  have hzB : Bounded (negN a) := bounded_negN ha
  rw [sp_bit hzB d' i hi] at h
  rw [sp_bit ha true i hi]
  have hn1 : (negN a).testBit i = !a.testBit i := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : i < nP + nP := by omega
    simp [this]
  have hn2 : (negN a).testBit (nP + i) = !a.testBit (nP + i) := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit (nP + i) = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : nP + i < nP + nP := by omega
    simp [this]
  rw [hn1, hn2] at h
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem sp_weaken (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' a).testBit i = true) : (sp true a).testBit i = true := by
  rw [sp_bit ha d' i hi] at h
  rw [sp_bit ha true i hi]
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem cutN_bit (d : Bool) (l : List ℕ) (i : ℕ) :
    (cutN d l).testBit i = true ↔ ∃ w ∈ l, (sp d w).testBit i = true := by
  induction l with
  | nil => simp [show cutN d [] = 0 from rfl]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem cutN_ge (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w) (i : ℕ) (hi : ¬ (i < nP)) :
    (cutN d l).testBit i = false := by
  induction l with
  | nil => simp [cutN]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = false
    rw [Nat.testBit_or, sp_bit_ge (hl w (by simp)) d i hi, ih (fun x hx => hl x (by simp [hx]))]; rfl

theorem cutFull_of (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w)
    (h : ∀ i < nP, ∃ w ∈ l, (sp d w).testBit i = true) : cutFull d l = true := by
  unfold cutFull; rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (cutN d l).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi, (cutN_bit d l i).mpr (h i hi)]
  · simp [hi, cutN_ge d l hl i hi]

theorem memN_false (x : ℕ) : ∀ l : List ℕ, x ∉ l → memN x l = false
  | [], _ => rfl
  | y :: ys, h => by
    change Bool.rec (memN x ys) true (Nat.beq x y) = false
    have hne : Nat.beq x y = false := by
      cases hb : Nat.beq x y
      · rfl
      · exact absurd (List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true hb))) h
    rw [hne]; exact memN_false x ys (fun hm => h (List.mem_cons_of_mem _ hm))

theorem revK_eq {α : Type} : ∀ l acc : List α, revK l acc = l.reverse ++ acc
  | [], acc => rfl
  | a :: l, acc => by change revK l (a :: acc) = _; rw [revK_eq l (a :: acc)]; simp

theorem opsN_comm (a b z : ℕ) (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl (Nat.and_comm a b)
  · exact Or.inr (Nat.or_comm a b)

theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl

def accOK (d : Bool) (acc : ℕ) (pre : List ℕ) : Prop := acc = cutN d pre

theorem accOK_nil (d : Bool) : accOK d 0 [] := rfl

theorem accOK_cons {d : Bool} {acc : ℕ} {pre : List ℕ} (h : accOK d acc pre) (x : ℕ) :
    accOK d (Nat.lor acc (sp d x)) (x :: pre) := by
  unfold accOK at h ⊢; rw [h]; change cutN d pre ||| sp d x = sp d x ||| cutN d pre
  exact Nat.or_comm _ _

def goodKidBin (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat - ky.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

def goodKidUn (e z x : ℕ) (ws : List ℕ) (kx : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) ∧
    kept.length + 1 = ws.length + kx.toNat

theorem goodKidBin_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKidBin e z y x ws ky kx c) : goodKidBin e z x y ws kx ky c := by
  obtain ⟨kept, hc, hnd, hmem, hlen⟩ := h
  refine ⟨kept, ?_, hnd, fun v => ?_, by omega⟩
  · rw [hc]; congr 1; omega
  · rw [hmem]; tauto

theorem candPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (ht : c ∈ t0) :
    c ∈ candPair d e thr ws a b base rest z t0 := by
  unfold candPair; rw [forceN_eq]
  cases Nat.ble thr z; · exact ht
  cases Nat.beq z 0; swap; · exact ht
  cases isProper z; · exact ht
  cases memN z ws; swap; · exact ht
  dsimp only
  set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
  have m1 : c ∈ t1 := by
    dsimp only [t1]
    cases Nat.beq (Nat.lor (sp d z) base) fullM; exact ht; exact List.mem_cons_of_mem _ ht
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
  have m2 : c ∈ t2 := by
    dsimp only [t2]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1
  set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
  have m3 : c ∈ t3 := by
    dsimp only [t3]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact m2; exact List.mem_cons_of_mem _ m2
  cases Nat.beq (Nat.pred e) 0; swap; · exact m3
  cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact m3; exact List.mem_cons_of_mem _ m3

theorem emitPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitPair d e thr ws a b base rest tail :=
  candPair_mono _ _ _ _ _ _ _ _ _ _ (candPair_mono _ _ _ _ _ _ _ _ _ _ hc)

theorem emitPair_hit (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b z : ℕ) (rest : List ℕ)
    (ka kb : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN a b) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: b :: rest).Perm ws)
    (hbase : base = cutN d rest) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ i < nP, (sp d z).testBit i = true ∨ (cutN d rest).testBit i = true ∨
      (ka = true ∧ (sp d a).testBit i = true) ∨ (kb = true ∧ (sp d b).testBit i = true)) :
    ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ emitPair d e thr ws a b base rest tail := by
  have habr : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have hab : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have haR : a ∉ rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have hbR : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
  have hlen : rest.length + 2 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a ∧ v ≠ b := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv), fun e => hbR (e ▸ hv)⟩
    · rintro ⟨hv, h1, h2⟩
      have := hperm.mem_iff.mpr hv; simp [h1, h2] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hbB : Bounded b := hwB b (hperm.subset (by simp))
  have hble : Nat.ble thr z = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq z 0 = false := by
    cases hb : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper z = true := isProper_of hprop.1 hprop.2
  have hmemf : memN z ws = false := memN_false z ws hfresh
  have hitCand : ∀ t0 : List (ℕ × List ℕ),
      ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ candPair d e thr ws a b base rest z t0 := by
    intro t0
    unfold candPair
    rw [forceN_eq, hble, hz0, hpr, hmemf]
    dsimp only
    have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
        Nat.beq x fullM = true := by
      intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
      change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < nP
      · simp [hi, ht i hi]
      · simp [hi, hf i hi]
    have hspz_ge : ∀ i, ¬ (i < nP) → (sp d z).testBit i = false := fun i hi => sp_bit_ge hzB d i hi
    have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d rest hrB i hi
    have hspa_ge : ∀ i, ¬ (i < nP) → (sp d a).testBit i = false := fun i hi => sp_bit_ge haB d i hi
    have hspb_ge : ∀ i, ¬ (i < nP) → (sp d b).testBit i = false := fun i hi => sp_bit_ge hbB d i hi
    cases ka <;> cases kb
    · have hfull : Nat.beq (Nat.lor (sp d z) base) fullM = true := mkEq _ (fun i hi => by
        change (sp d z ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · cases h
        · cases h) (fun i hi => by
        change (sp d z ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
      refine ⟨(e, z :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
      set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
      have hm1 : (e, z :: rest) ∈ t1 := by dsimp only [t1]; rw [hfull]; exact List.mem_cons_self
      cases Nat.beq e 0; swap; · exact hm1
      dsimp only
      set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
      have hm2 : (e, z :: rest) ∈ t2 := by
        dsimp only [t2]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
      set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
      have hm3 : (e, z :: rest) ∈ t3 := by
        dsimp only [t3]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
      cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
      cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · cases h
        · exact Or.inr h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: b :: rest), ⟨b :: rest, by simp, List.nodup_cons.mpr ⟨hbR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: b :: rest) ∈ t3 := by dsimp only [t3]; rw [hfull]; exact List.mem_cons_self
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · cases h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: a :: rest), ⟨a :: rest, by simp, List.nodup_cons.mpr ⟨haR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        have hm2 : (Nat.pred e, z :: a :: rest) ∈ t2 := by dsimp only [t2]; rw [hfull]; exact List.mem_cons_self
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: a :: rest) ∈ t3 := by
          dsimp only [t3]
          cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have he1 : Nat.beq (Nat.pred e) 0 = false := by
        cases hb : Nat.beq (Nat.pred e) 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp [Nat.pred_eq_sub_one] at this slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only; rw [he1, hfull]
      refine ⟨(Nat.pred (Nat.pred e), z :: a :: b :: rest), ⟨a :: b :: rest, by simp, habr, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
      simp only [List.mem_cons, hmemR]; tauto
  unfold emitPair
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hitCand _
  · obtain ⟨c, hgood, hmem⟩ := hitCand tail
    exact ⟨c, hgood, candPair_mono _ _ _ _ _ _ _ _ _ _ hmem⟩

theorem innerK_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ},
      c ∈ tail → c ∈ innerK d e thr ws a post acc pre tail
  | [], _, _, _, _, hc => hc
  | b :: post, acc, pre, tail, _, hc =>
    emitPair_mono d e thr ws a b _ _ _ (innerK_mono d e thr ws a post _ _ tail hc)

theorem cutN_revK (d : Bool) (pre post : List ℕ) :
    Nat.lor (cutN d pre) (cutN d post) = cutN d (revK pre post) := by
  rw [revK_eq]; apply Nat.eq_of_testBit_eq; intro i
  change (cutN d pre ||| cutN d post).testBit i = (cutN d (pre.reverse ++ post)).testBit i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, cutN_bit, cutN_bit, cutN_bit]
  simp only [List.mem_append, List.mem_reverse]; constructor
  · rintro (⟨w, hw, hb⟩ | ⟨w, hw, hb⟩)
    · exact ⟨w, Or.inl hw, hb⟩
    · exact ⟨w, Or.inr hw, hb⟩
  · rintro ⟨w, hw | hw, hb⟩
    · exact Or.inl ⟨w, hw, hb⟩
    · exact Or.inr ⟨w, hw, hb⟩

theorem innerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hy : y ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (x :: (pre ++ post)).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws x post acc pre tail := by
  induction post with
  | nil => simp at hy
  | cons b rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧
      c ∈ emitPair d e thr ws x b (Nat.lor acc (cutN d rest)) (revK pre rest)
        (innerK d e thr ws x rest (Nat.lor acc (sp d b)) (b :: pre) tail)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hp : (x :: y :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (y :: (pre ++ rest)).Perm (pre ++ y :: rest) := List.perm_middle.symm
        exact ((p1.cons y).trans p2).cons x |>.trans hperm
      have hbase : Nat.lor acc (cutN d rest) = cutN d (revK pre rest) := by rw [hacc]; exact cutN_revK d pre rest
      have habr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have hyR : y ∉ revK pre rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv), fun e => hyR (e ▸ hv)⟩
        · rintro ⟨hv, h1, h2⟩; have := hp.mem_iff.mpr hv; simp [h1, h2] at this; exact this
      let kList : List ℕ :=
        (if kx = true then [x] else []) ++ (if ky = true then [y] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> cases ky <;> simp <;> tauto
      refine emitPair_hit d e thr ws x y z (revK pre rest) kx ky _ hwB hzB hz hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx, hny⟩ | ⟨rfl, hkx⟩ | ⟨rfl, hky⟩
        · exact Or.inr (Or.inl ((cutN_bit d _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx, hny⟩, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hkx, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hky, hb⟩))
    · have hp : (x :: ((b :: pre) ++ rest)).Perm ws :=
        (List.perm_middle.symm.cons x).trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hy' (Nat.lor acc (sp d b)) (b :: pre) tail hp (accOK_cons hacc b) slack cut
      exact ⟨c, hgood, emitPair_mono d e thr ws x b _ _ _ hmem⟩

theorem outerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) (hy : y ∈ post) (hne : x ≠ y) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ outerK d e thr ws post acc pre tail := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro h kept hk; exact h kept (fun v => by rw [hk]; tauto)
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws a rest acc pre
      (outerK d e thr ws rest (Nat.lor acc (sp d a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hp : (x :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
      exact innerK_hit d e thr x y z ws rest kx ky hwB hzB hz hthr hprop hfresh hnd hy' acc pre _ hp hacc slack cut
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hp : (y :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := innerK_hit d e thr y x z ws rest ky kx hwB hzB (opsN_comm x y z hz)
          hthr hprop hfresh hnd hx' acc pre _ hp hacc (by omega) (cut_swap cut)
        exact ⟨c, goodKidBin_swap hgood, hmem⟩
      · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := ih hx' hy' (Nat.lor acc (sp d a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
        exact ⟨c, hgood, innerK_mono d e thr ws a _ _ _ _ hmem⟩

theorem kidsBin_hit (d : Bool) (e h : ℕ) (tl : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u) (hzB : Bounded z)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl) (hy : y ∈ h :: tl) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hord : x = h ∨ y = h ∨ h ≤ z) (hfresh : z ∉ h :: tl)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y (h :: tl) kx ky c ∧ c ∈ kidsBin d e (h :: tl) := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro hc kept hk; exact hc kept (fun v => by rw [hk]; tauto)
  unfold kidsBin
  by_cases exh : x = h
  · subst exh
    have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
    exact innerK_hit d e 0 x y z (x :: tl) tl kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hy' 0 [] _
      (by simp) (accOK_nil d) slack cut
  · by_cases eyh : y = h
    · subst eyh
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
      obtain ⟨c, hgood, hmem⟩ := innerK_hit d e 0 y x z (y :: tl) tl ky kx hwB hzB (opsN_comm x y z hz)
        (Nat.zero_le _) hprop hfresh hnd hx' 0 [] _ (by simp) (accOK_nil d) (by omega) (cut_swap cut)
      exact ⟨c, goodKidBin_swap hgood, hmem⟩
    · have hle : h ≤ z := by rcases hord with r | r | r; exact absurd r exh; exact absurd r eyh; exact r
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
      have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left eyh
      have hacc : accOK d (sp d h) [h] := by unfold accOK; change sp d h = sp d h ||| 0; simp
      obtain ⟨c, hgood, hmem⟩ := outerK_hit d e h x y z (h :: tl) tl kx ky hwB hzB hz hle hprop hfresh hnd hx' hy' hne
        (sp d h) [h] [] (by simp) hacc slack cut
      exact ⟨c, hgood, innerK_mono d e 0 (h :: tl) h _ _ _ _ hmem⟩

theorem kidsBinRoot_hit (d : Bool) (e : ℕ) (ws : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hnd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ kidsBinRoot d e ws :=
  outerK_hit d e 0 x y z ws ws kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hx hy hne
    0 [] [] (by simp) (accOK_nil d) slack cut

theorem emitUn_mono (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitUn d' e thr ws a base rest tail := by
  unfold emitUn; rw [forceN_eq]
  cases Nat.ble thr (negN a); · exact hc
  cases Nat.beq (negN a) 0; swap; · exact hc
  cases isProper (negN a); · exact hc
  cases memN (negN a) ws; swap; · exact hc
  dsimp only
  have m1 : c ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
    cases Nat.beq (Nat.lor (sp d' (negN a)) base) fullM; exact hc; exact List.mem_cons_of_mem _ hc
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1

theorem emitUn_hit (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ)
    (ka : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN a) (hprop : negN a ≠ 0 ∧ negN a ≠ allM) (hfresh : negN a ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: rest).Perm ws)
    (hbase : base = cutN d' rest) (slack : ka.toNat ≤ e)
    (cut : ∀ i < nP, (sp d' (negN a)).testBit i = true ∨ (cutN d' rest).testBit i = true ∨
      (ka = true ∧ (sp d' a).testBit i = true)) :
    ∃ c, goodKidUn e (negN a) a ws ka c ∧ c ∈ emitUn d' e thr ws a base rest tail := by
  have har : (a :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have haR : a ∉ rest := (List.nodup_cons.mp har).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp har).2
  have hlen : rest.length + 1 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv)⟩
    · rintro ⟨hv, h1⟩; have := hperm.mem_iff.mpr hv; simp [h1] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hzB : Bounded (negN a) := bounded_negN haB
  have hble : Nat.ble thr (negN a) = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq (negN a) 0 = false := by
    cases hb : Nat.beq (negN a) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper (negN a) = true := isProper_of hprop.1 hprop.2
  have hmemf : memN (negN a) ws = false := memN_false (negN a) ws hfresh
  have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
      Nat.beq x fullM = true := by
    intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
    change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < nP
    · simp [hi, ht i hi]
    · simp [hi, hf i hi]
  have hspz_ge : ∀ i, ¬ (i < nP) → (sp d' (negN a)).testBit i = false := fun i hi => sp_bit_ge hzB d' i hi
  have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d' rest hrB i hi
  have hspa_ge : ∀ i, ¬ (i < nP) → (sp d' a).testBit i = false := fun i hi => sp_bit_ge haB d' i hi
  unfold emitUn; rw [forceN_eq, hble, hz0, hpr, hmemf]; dsimp only
  cases ka
  · have hfull : Nat.beq (Nat.lor (sp d' (negN a)) base) fullM = true := mkEq _ (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · cases h) (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
    refine ⟨(e, negN a :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
    have hm1 : (e, negN a :: rest) ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
      rw [hfull]; exact List.mem_cons_self
    cases Nat.beq e 0; swap; · exact hm1
    dsimp only
    cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
  · have he0 : Nat.beq e 0 = false := by
      cases hb : Nat.beq e 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
    have hfull : Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM = true := mkEq _ (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨_, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = false
      rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
    rw [he0]; dsimp only; rw [hfull]
    refine ⟨(Nat.pred e, negN a :: a :: rest), ⟨a :: rest, by simp, har, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
    simp only [List.mem_cons, hmemR]; tauto

theorem unaryK_hit (d' : Bool) (e thr x : ℕ) (ws : List ℕ) (post : List ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN x) (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d' acc pre → kx.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) →
      ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ unaryK d' e thr ws post acc pre tail := by
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidUn e (negN x) x ws kx c ∧
      c ∈ emitUn d' e thr ws a (Nat.lor acc (cutN d' rest)) (revK pre rest)
        (unaryK d' e thr ws rest (Nat.lor acc (sp d' a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hp : (x :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (x :: (pre ++ rest)).Perm (pre ++ x :: rest) := List.perm_middle.symm
        exact ((p1.cons x).trans p2).trans hperm
      have hbase : Nat.lor acc (cutN d' rest) = cutN d' (revK pre rest) := by rw [hacc]; exact cutN_revK d' pre rest
      have hxr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := (List.nodup_cons.mp hxr).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv)⟩
        · rintro ⟨hv, h1⟩; have := hp.mem_iff.mpr hv; simp [h1] at this; exact this
      let kList : List ℕ := (if kx = true then [x] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> simp <;> tauto
      refine emitUn_hit d' e thr ws x (revK pre rest) kx _ hwB hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
        · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
        · exact Or.inr (Or.inr ⟨hkx, hb⟩)
    · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hx' (Nat.lor acc (sp d' a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
      exact ⟨c, hgood, emitUn_mono d' e thr ws a _ _ _ hmem⟩

theorem kidsUn_hit (d' : Bool) (e h : ℕ) (tl : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hord : x = h ∨ h ≤ negN x) (hfresh : negN x ∉ h :: tl)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x (h :: tl) kx c ∧ c ∈ kidsUn d' e (h :: tl) := by
  unfold kidsUn
  by_cases exh : x = h
  · subst exh
    have hmemR : ∀ v, v ∈ tl ↔ v ∈ x :: tl ∧ v ≠ x := by
      have hxT : x ∉ tl := (List.nodup_cons.mp hnd).1
      intro v; constructor
      · intro hv; exact ⟨List.mem_cons_of_mem _ hv, fun e => hxT (e ▸ hv)⟩
      · rintro ⟨hv, h1⟩; exact (List.mem_cons.mp hv).resolve_left h1
    let kList : List ℕ := (if kx = true then [x] else []) ++ tl
    have hkMem : ∀ v, v ∈ kList ↔ (v ∈ x :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
      intro v; simp only [kList, List.mem_append, hmemR]
      cases kx <;> simp <;> tauto
    refine emitUn_hit d' e 0 (x :: tl) x tl kx _ hwB (Nat.zero_le _) hprop hfresh hnd (.refl _) rfl slack ?_
    intro i hi
    obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hb
    · rw [hkMem] at hw
      rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
      · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
      · exact Or.inr (Or.inr ⟨hkx, hb⟩)
  · have hle : h ≤ negN x := hord.resolve_left exh
    have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
    have hacc : accOK d' (sp d' h) [h] := by unfold accOK; change sp d' h = sp d' h ||| 0; simp
    obtain ⟨c, hgood, hmem⟩ := unaryK_hit d' e h x (h :: tl) tl kx hwB hle hprop hfresh hnd hx'
      (sp d' h) [h] [] (by simp) hacc slack cut
    exact ⟨c, hgood, emitUn_mono d' e 0 (h :: tl) h _ _ _ hmem⟩

theorem kidsUnRoot_hit (d' : Bool) (e : ℕ) (ws : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hnd : ws.Nodup) (hx : x ∈ ws)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ kidsUnRoot d' e ws :=
  unaryK_hit d' e 0 x ws ws kx hwB (Nat.zero_le _) hprop hfresh hnd hx
    0 [] [] (by simp) (accOK_nil d') slack cut

inductive Step where
  | un (a z : ℕ) : Step
  | bi (a b z : ℕ) : Step
  deriving DecidableEq

def Step.out : Step → ℕ
  | .un _ z => z
  | .bi _ _ z => z

def Step.uses (g : Step) (v : ℕ) : Prop :=
  match g with
  | .un a _ => v = a
  | .bi a b _ => v = a ∨ v = b

def Step.isNot : Step → ℕ
  | .un _ _ => 1
  | .bi _ _ _ => 0

def Step.ok (av : Finset ℕ) : Step → Prop
  | .un a z => a ∈ av ∧ z = negN a ∧ z ≠ 0 ∧ z ≠ allM
  | .bi a b z => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ z ∈ opsN a b ∧ z ≠ 0 ∧ z ≠ allM

def notCount : List Step → ℕ
  | [] => 0
  | g :: L => g.isNot + notCount L

def run (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ run t (insert g.out av) L

def used (t : ℕ) : List Step → ℕ → Prop
  | [], v => v = t
  | g :: L, v => g.uses v ∨ used t L v

def tight (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ g.out ∉ av ∧ used t L g.out ∧ tight t (insert g.out av) L

def normal : Finset ℕ → List Step → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.ok av ∧ g2.out < g.out)) ∧ normal (insert g.out av) L

theorem run_sub (t : ℕ) : ∀ (L : List Step) (av av' : Finset ℕ),
    av ⊆ av' → run t av L → run t av' L
  | [], _, _, hsub, ht => hsub ht
  | .un a z :: L, _, _, hsub, ⟨⟨ha, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩
  | .bi a b z :: L, _, _, hsub, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hsub hb, hab, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩

theorem run_bounded (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    (∀ u ∈ av, Bounded u) → run t av L → ∀ g ∈ L, Bounded g.out
  | [], _, _, _, _, hm => by simp at hm
  | .un a z :: L, av, hav, ⟨⟨ha, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := hz ▸ bounded_negN (hav a ha)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'
  | .bi a b z :: L, av, hav, ⟨⟨ha, hb, _, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := by
      simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bounded_and (hav a ha)
      · exact bounded_or (hav a ha) (hav b hb)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'

theorem run_used_drop (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (w : ℕ),
    ¬ used t L w → run t (insert w av) L → run t av L
  | [], av, w, hu, ht => (Finset.mem_insert.mp ht).resolve_left (fun e => hu e.symm)
  | .un a z :: L, av, w, hu, ⟨⟨ha, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl e.symm)
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr
  | .bi a b z :: L, av, w, hu, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl (Or.inl e.symm))
    have hb' : b ≠ w := fun e => hu (Or.inl (Or.inr e.symm))
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', (Finset.mem_insert.mp hb).resolve_left hb', hab, hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr

theorem run_of_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), tight t av L → run t av L
  | [], _, h => h
  | _ :: L, _, ⟨hok, _, _, ht⟩ => ⟨hok, run_of_tight t L _ ht⟩

theorem tighten (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), run t av L →
    ∃ L', L'.length ≤ L.length ∧ notCount L' ≤ notCount L ∧ tight t av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], Nat.le_refl _, Nat.le_refl _, h⟩
  | cons g L ih =>
    intro av ⟨hok, hr⟩
    obtain ⟨L', hl, hn, ht⟩ := ih (insert g.out av) hr
    by_cases hmem : g.out ∈ av
    · rw [Finset.insert_eq_of_mem hmem] at ht
      exact ⟨L', by simp; omega, by simp [notCount]; omega, ht⟩
    · by_cases hu : used t L' g.out
      · exact ⟨g :: L', by simp; omega, by simp [notCount]; omega, hok, hmem, hu, ht⟩
      · have hr' := run_used_drop t L' av g.out hu (run_of_tight t L' _ ht)
        have aux : ∀ n (M : List Step) (av0 : Finset ℕ), M.length ≤ n → run t av0 M →
            ∃ M', M'.length ≤ M.length ∧ notCount M' ≤ notCount M ∧ tight t av0 M' := by
          intro n; induction n with
          | zero =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons _ _ => simp at hM
          | succ n ihn =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons g0 M0 =>
              obtain ⟨hok0, hr1⟩ := hr0
              obtain ⟨M1, hM1, hn1, ht1⟩ := ihn M0 (insert g0.out av0) (by simp at hM; omega) hr1
              by_cases hm0 : g0.out ∈ av0
              · rw [Finset.insert_eq_of_mem hm0] at ht1
                exact ⟨M1, by simp; omega, by simp [notCount]; omega, ht1⟩
              · by_cases hu0 : used t M1 g0.out
                · exact ⟨g0 :: M1, by simp; omega, by simp [notCount]; omega, hok0, hm0, hu0, ht1⟩
                · obtain ⟨M2, hM2, hn2, ht2⟩ := ihn M1 av0 (by simp at hM; omega)
                    (run_used_drop t M1 av0 g0.out hu0 (run_of_tight t M1 _ ht1))
                  exact ⟨M2, by simp; omega, by simp [notCount]; omega, ht2⟩
        obtain ⟨M', hM', hnM', htM'⟩ := aux L'.length L' av (Nat.le_refl _) hr'
        exact ⟨M', by simp; omega, by simp [notCount]; omega, htM'⟩

def invs : List Step → ℕ
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.out < g.out))).length + invs L

theorem swap_invs (g1 g2 : Step) (L : List Step) (h : g2.out < g1.out) :
    invs (g2 :: g1 :: L) < invs (g1 :: g2 :: L) := by
  have h1 : decide (g2.out < g1.out) = true := decide_eq_true h
  have h2 : decide (g1.out < g2.out) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invs, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega

theorem step_ok_mono {av av' : Finset ℕ} {g : Step} (hsub : av ⊆ av') (h : g.ok av) : g.ok av' := by
  cases g with
  | un a z => exact ⟨hsub h.1, h.2⟩
  | bi a b z => exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩

theorem not_uses_of_ok_fresh {av : Finset ℕ} {g1 g2 : Step} (hfresh : g1.out ∉ av) (hok : g2.ok av) :
    ¬ g2.uses g1.out := by
  cases g2 with
  | un a z => intro h; exact hfresh (h ▸ hok.1)
  | bi a b z => rintro (h | h); exact hfresh (h ▸ hok.1); exact hfresh (h ▸ hok.2.1)

theorem used_iff (t : ℕ) (L : List Step) (v : ℕ) : used t L v ↔ v = t ∨ ∃ g ∈ L, g.uses v := by
  induction L with
  | nil => simp [used]
  | cons g L ih => simp [used, ih]; tauto

theorem used_perm {t : ℕ} {L1 L2 : List Step} (hp : L1.Perm L2) (v : ℕ) : used t L1 v ↔ used t L2 v := by
  simp only [used_iff]
  constructor
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mp hg, hu⟩
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mpr hg, hu⟩

theorem notCount_perm {L1 L2 : List Step} (hp : L1.Perm L2) : notCount L1 = notCount L2 := by
  induction hp with
  | nil => rfl
  | cons g _ ih => simp [notCount, ih]
  | swap g1 g2 _ => simp [notCount]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sort_normal_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    tight t av L → ∃ L', L'.length = L.length ∧ notCount L' = notCount L ∧ tight t av L' ∧ normal av L' := by
  have aux : ∀ (m : ℕ) (L : List Step) (av : Finset ℕ),
      invs L ≤ m → tight t av L →
      ∃ L', L'.Perm L ∧ tight t av L' ∧ normal av L' := by
    intro m; induction m with
    | zero =>
      intro L av hm ht
      refine ⟨L, List.Perm.refl _, ht, ?_⟩
      clear ht
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invs, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.out av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List Step) (av : Finset ℕ), tight t av L →
          (∃ L', L'.Perm L ∧ tight t av L' ∧ invs L' < invs L) ∨ normal av L := by
        intro L
        induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av ht
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.ok av ∧ g2.out < g1.out
            · left
              obtain ⟨hok1, hf1, hu1, hok2, hf2, hu2, ht'⟩ := ht
              have hnu : ¬ g2.uses g1.out := not_uses_of_ok_fresh hf1 hbad.1
              have hu1' : used t L' g1.out := hu1.resolve_left hnu
              have hne : g2.out ≠ g1.out := fun e => hf2 (e ▸ Finset.mem_insert_self _ _)
              have hf2' : g2.out ∉ av := fun hm => hf2 (Finset.mem_insert_of_mem hm)
              have hf1' : g1.out ∉ insert g2.out av := by
                intro hm; rcases Finset.mem_insert.mp hm with e | hm
                · exact hne e.symm
                · exact hf1 hm
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invs g1 g2 L' hbad.2⟩
              refine ⟨hbad.1, hf2', Or.inr hu2, step_ok_mono (Finset.subset_insert _ _) hok1, hf1', hu1', ?_⟩
              simpa [Finset.insert_comm] using ht'
            · rcases ihL (insert g1.out av) ht.2.2.2 with ⟨L2, hp2, ht2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.out < g1.out))).length =
                    ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨ht.1, ht.2.1, (used_perm hp2 g1.out).mpr ht.2.2.1, ht2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.out < g1.out))).length + invs L2 <
                  ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length + invs (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm ht
      rcases step L av ht with ⟨L1, hp1, ht1, hi1⟩ | hno
      · obtain ⟨L2, hp2, ht2, hn2⟩ := ih L1 av (by omega) ht1
        exact ⟨L2, hp2.trans hp1, ht2, hn2⟩
      · exact ⟨L, List.Perm.refl _, ht, hno⟩
  intro L av ht
  obtain ⟨L', hp, ht', hn⟩ := aux (invs L) L av (Nat.le_refl _) ht
  exact ⟨L', hp.length_eq, notCount_perm hp, ht', hn⟩

theorem run_sep_t (i : ℕ) (hi : i < nP) :
    ∀ (L : List Step) (av : Finset ℕ),
      (∀ u ∈ av, Bounded u) → run fullM av L →
      ∃ w ∈ av, used fullM L w ∧ (sp (Nat.ble 1 (notCount L)) w).testBit i = true := by
  intro L
  induction L with
  | nil =>
    intro av _ hr
    have hD : (sp false fullM).testBit i = true := by
      rw [sp_bit bounded_fullM false i hi]
      change (2 ^ nP - 1).testBit i && !(2 ^ nP - 1).testBit (nP + i) = true
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hge : ¬ (nP + i < nP) := by omega
      simp [hi, hge]
    exact ⟨fullM, hr, rfl, hD⟩
  | cons g L ih =>
    intro av hav ⟨hok, hr⟩
    have hzB : Bounded g.out := by
      cases g with
      | un a z => exact hok.2.1 ▸ bounded_negN (hav a hok.1)
      | bi a b z =>
        have hz := hok.2.2.2.1
        simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact bounded_and (hav a hok.1)
        · exact bounded_or (hav a hok.1) (hav b hok.2.1)
    have hav' : ∀ u ∈ insert g.out av, Bounded u := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hzB
      · exact hav u hu'
    obtain ⟨w, hw, hu, hp⟩ := ih (insert g.out av) hav' hr
    cases g with
    | un a z =>
      have hble : Nat.ble 1 (notCount (.un a z :: L)) = true := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨a, hok.1, Or.inl rfl, un_sep _ i hi a (hav a hok.1) (hok.2.1 ▸ hp)⟩
      · exact ⟨w, hw', Or.inr hu, sp_weaken _ i hi w (hav w hw') hp⟩
    | bi a b z =>
      have hble : Nat.ble 1 (notCount (.bi a b z :: L)) = Nat.ble 1 (notCount L) := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases ops_sep _ i hi a b w (hav a hok.1) (hav b hok.2.1) hok.2.2.2.1 hp with h | h
        · exact ⟨a, hok.1, Or.inl (Or.inl rfl), h⟩
        · exact ⟨b, hok.2.1, Or.inl (Or.inr rfl), h⟩
      · exact ⟨w, hw', Or.inr hu, hp⟩

theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | _ :: _ :: _, _, _, c => simp at c

theorem short_of2 {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

theorem short_of1 {a : ℕ} {ws : List ℕ} (ka : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, v = a ∧ ka = false) : ws.length + ka.toNat ≤ 1 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩; simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  cases ka <;> simp at c ⊢ <;> omega

theorem frontier_card (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length + notCount L ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp [notCount]
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp [notCount]
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.out ∉ ws := fun h => ht.2.1 (hm _ h).1
    have c1 := ih (insert g.out av) (g.out :: ws.filter (fun v => decide (used t L v))) ht.2.2.2
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    cases g with
    | un a z =>
      have c2 := short_of1 (a := a) false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          exact ⟨(hm v hv'.1).2.resolve_right nu, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega
    | bi a b z =>
      have c2 := short_of2 (a := a) (b := b) false false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          rcases (hm v hv'.1).2.resolve_right nu with e | e
          · exact Or.inl ⟨e, rfl⟩
          · exact Or.inr ⟨e, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega

theorem step_child_bi (av : Finset ℕ) (a b z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.bi a b z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.bi a b z :: L') v)
    (he : e + ws.length + notCount (.bi a b z :: L') = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ a ∈ ws ∧ b ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl (Or.inl rfl)⟩
  have hb : b ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inl (Or.inr rfl)⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := by
    have hz' := ht.1.2.2.2.1
    simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl
    · exact bounded_and (hav a ht.1.1)
    · exact bounded_or (hav a ht.1.1) (hav b ht.1.2.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), decide (used fullM L' b), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of2 (a := a) (b := b) (decide (used fullM L' a)) (decide (used fullM L' b))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2.resolve_right nu with e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with (e | e) | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = b
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1, e2⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem step_child_un (av : Finset ℕ) (a z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.un a z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.un a z :: L') v)
    (he : e + ws.length + notCount (.un a z :: L') = k + 2) :
    ∃ ka : Bool, ka.toNat ≤ e ∧ a ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a) ∨ (v = a ∧ ka = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := ht.1.2.1 ▸ bounded_negN (hav a ht.1.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), ?_, ha, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of1 (a := a) (decide (used fullM L' a))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        have e := ((hm v).mp hv'.1).2.resolve_right nu
        exact ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e
          · exact absurd e h2
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩
        · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem isGoal_single : isGoal [fullM] = true := by
  change Nat.beq fullM fullM = true; exact Nat.beq_refl _

theorem anyK_of_mem (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (d : ℕ × List ℕ)
    (hm : d ∈ l) (hf : f d.1 d.2 = true) : anyK f l = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    change Bool.rec (anyK f xs) true (f x.1 x.2) = true
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hf]
    · cases f x.1 x.2
      · exact ih hm'
      · rfl

theorem normal_head_ord {av : Finset ℕ} {g : Step} {L' : List Step}
    (hno : ∀ g2 ∈ L'.head?, ¬ (g2.ok av ∧ g2.out < g.out))
    (ht : tight fullM (insert g.out av) L') :
    ∀ g2 ∈ L'.head?, g2.uses g.out ∨ g.out ≤ g2.out := by
  intro g2 hg2
  have nn := hno g2 hg2
  cases L' with
  | nil => simp at hg2
  | cons g2' L'' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
    subst hg2
    have hok := ht.1
    cases g2' with
    | un a z =>
      by_cases c1 : a = g.out
      · exact Or.inl c1.symm
      · right; apply Nat.le_of_not_lt; intro lt
        exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1, hok.2⟩, lt⟩
    | bi a b z =>
      by_cases c1 : a = g.out
      · exact Or.inl (Or.inl c1.symm)
      · by_cases c2 : b = g.out
        · exact Or.inl (Or.inr c2.symm)
        · right; apply Nat.le_of_not_lt; intro lt
          exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1,
            (Finset.mem_insert.mp hok.2.1).resolve_left c2, hok.2.2⟩, lt⟩

theorem node_complete (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      node k (notCount L) e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e _ hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hav hti hno hl hn hm he ho
    have hwB : ∀ u ∈ h :: tl, Bounded u := fun u hu => hav u ((hm u).mp hu).1
    change Bool.rec _ true (isGoal (h :: tl)) = true
    cases hg : isGoal (h :: tl)
    · dsimp only
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        cases g with
        | bi a b z =>
          have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
          have hzB : Bounded z := by
            have hz' := hti.1.2.2.2.1
            simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
            rcases hz' with rfl | rfl
            · exact bounded_and (hav a hti.1.1)
            · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ b = h ∨ h ≤ z := by
            rcases ho (.bi a b z) (by simp) with (r1 | r2) | r3
            · exact Or.inl r1.symm
            · exact Or.inr (Or.inl r2.symm)
            · exact Or.inr (Or.inr r3)
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBin_hit (Nat.ble 1 (notCount L')) e h tl a b z ka kb
            hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hbin : anyK (node k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hnt]
          cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
        | un a z =>
          have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
          have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
            rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
          have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
          have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ h ≤ negN a := by
            rcases ho (.un a z) (by simp) with r1 | r2
            · exact Or.inl r1.symm
            · exact Or.inr (hti.1.2.1 ▸ r2)
          have hzEq : z = negN a := hti.1.2.1
          subst hzEq
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUn_hit (Nat.ble 1 (notCount L')) e h tl a ka
            hwB hn ha hti.1.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hun : anyK (node k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (node k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl

theorem root_complete (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : root k (notCount L) e ws = true := by
  have hwB : ∀ u ∈ ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  change Bool.rec _ true (isGoal ws) = true
  cases hg : isGoal ws
  · dsimp only
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      cases g with
      | bi a b z =>
        have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
        have hzB : Bounded z := by
          have hz' := hti.1.2.2.2.1
          simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact bounded_and (hav a hti.1.1)
          · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' ws e k hav hti
          (by simpa using hl) hn hm he
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount L')) e ws a b z ka kb
          hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hbin : anyK (node k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact node_complete k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hnt]
        cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
      | un a z =>
        have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
        have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
          rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
        have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
        have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' ws e k hav hti
          (by simpa using hl) hn hm he
        have hzEq : z = negN a := hti.1.2.1
        subst hzEq
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount L')) e ws a ka
          hwB hn ha hti.1.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hun : anyK (node k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact node_complete k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (node k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl

theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro _ _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change Bool.rec (anyK f l1) true (f d.1 d.2) = false at h1
    change Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1; exact ih l2 h1 h2
    · rw [hd] at h1; exact absurd h1 (by simp)

theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (s n s2 : ℕ) (he : s + n = s2)
    (h1 : anyK f ((l.drop s).take n) = false) (h2 : anyK f (l.drop s2) = false) :
    anyK f (l.drop s) = false := by
  have hd : (l.drop s).drop n = l.drop s2 := by rw [List.drop_drop, he]
  rw [← List.take_append_drop n (l.drop s), hd]
  exact anyK_append_false f _ _ h1 h2

theorem root_split_zero (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (node k 0) (kidsBinRoot false e ws) = false) : root k 0 e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb0 : Nat.ble 1 0 = false := rfl
  rw [hb0]; exact hbin

theorem root_split_pos (k t e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (node k (t + 1)) (kidsBinRoot true e ws) = false)
    (hun : anyK (node k t) (kidsUnRoot (Nat.ble 1 t) e ws) = false) : root k (t + 1) e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb1 : Nat.ble 1 (t + 1) = true := Nat.ble_eq_true_of_le (by omega)
  rw [hb1, hbin]; exact hun

theorem extract_live (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      cutFull (Nat.ble 1 t) ws = true ∧
      root k t (k + 2 - ws.length - t) ws = true := by
  classical
  obtain ⟨L1, hl1, hn1, ht1⟩ := tighten fullM L inp.toFinset hrun
  obtain ⟨L2, hl2, hn2, ht2, hno2⟩ := sort_normal_tight fullM L1 inp.toFinset ht1
  have havB : ∀ u ∈ inp.toFinset, Bounded u := fun u hu => hinpB u (List.mem_toFinset.mp hu)
  let ws := inp.filter (fun v => decide (used fullM L2 v))
  have hsub : ws.Sublist inp := List.filter_sublist
  have hwsnd : ws.Nodup := hnd.filter _
  have hwsmem : ∀ v, v ∈ ws ↔ v ∈ inp.toFinset ∧ used fullM L2 v := by
    intro v; simp [ws]
  have hwsB : ∀ u ∈ ws, Bounded u := fun u hu => hinpB u (hsub.subset hu)
  have hcard : ws.length + notCount L2 ≤ L2.length + 1 :=
    frontier_card fullM L2 inp.toFinset ws ht2 hwsnd (fun v hv => (hwsmem v).mp hv)
  have hcut : cutFull (Nat.ble 1 (notCount L2)) ws = true := by
    apply cutFull_of _ ws hwsB
    intro i hi
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L2 inp.toFinset havB (run_of_tight fullM L2 _ ht2)
    exact ⟨w, (hwsmem w).mpr ⟨hw, hu⟩, hb⟩
  refine ⟨ws, notCount L2, hsub, by omega, by omega, hcut, ?_⟩
  exact root_complete k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)

def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => allM
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => Nat.land (w.getD i 0) (w.getD j 0)
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => Nat.lor (w.getD i 0) (w.getD j 0)
  | .not, [] => allM
  | .not, i :: _ => negN (w.getD i 0)
  | _, _ => 0

def evalGates (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [evalGate acc g]) w

theorem getD_mem_prop {P : ℕ → Prop} {w : List ℕ} (hw : ∀ u ∈ w, P u) (h0 : P 0) (i : ℕ) :
    P (w.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact h0
  | some u => exact hw u (List.mem_of_getElem? h)

theorem evalGate_bounded {w : List ℕ} (hb : ∀ u ∈ w, Bounded u) (g : Gate) :
    Bounded (evalGate w g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> cases ins with
  | nil => first | exact bounded_zero | exact bounded_allM
  | cons i ins =>
    cases ins with
    | nil =>
      first
      | exact bounded_zero
      | exact getD_mem_prop hb bounded_zero i
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)
    | cons j ins =>
      first
      | exact bounded_zero
      | exact bounded_and (getD_mem_prop hb bounded_zero i)
      | exact bounded_or (getD_mem_prop hb bounded_zero i) (getD_mem_prop hb bounded_zero j)
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)

theorem evalGates_bounded (gs : List Gate) :
    ∀ w : List ℕ, (∀ u ∈ w, Bounded u) → ∀ u ∈ evalGates gs w, Bounded u := by
  induction gs with
  | nil => intro w hb; exact hb
  | cons g gs ih =>
    intro w hb
    apply ih (w ++ [evalGate w g])
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hb u hu
    · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g

theorem getD_map_bit (w : List ℕ) (b i : ℕ) :
    (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? with
  | none => simp
  | some u => rfl

theorem evalGate_bit {b : ℕ} (hb : b < nP + nP) (w : List ℕ) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (evalGate w g).testBit b =
      g.op.eval (g.inputs.map (fun i => (w.map (fun x => x.testBit b)).getD i false)) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have hallB : allM.testBit b = true := by
    change (2 ^ (nP + nP) - 1).testBit b = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ => exact hallB
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]; exact Nat.testBit_and _ _ _
  · match ins, hlen with
    | [], _ => simp [evalGate, GateOp.eval]
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]; exact Nat.testBit_or _ _ _
  · match ins, hlen with
    | [], _ =>
      change allM.testBit b = true
      exact hallB
    | [i], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl
    | [i, j], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl

theorem evalGates_bit {b : ℕ} (hb : b < nP + nP) (gs : List Gate) :
    ∀ w : List ℕ, (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
      (evalGates gs w).map (fun x => x.testBit b) =
        gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map (fun i => acc.getD i false))])
          (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    intro w hg
    change (evalGates gs (w ++ [evalGate w g])).map _ = _
    rw [ih (w ++ [evalGate w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, evalGate_bit hb w g (hg g List.mem_cons_self)]

def holds (av : Finset ℕ) (u : ℕ) : Prop := u = 0 ∨ u = allM ∨ u ∈ av

theorem compile_all (hnP : 0 < nP) (allowNot : Bool) (gs : List Gate) (out : ℕ) :
    ∀ (w : List ℕ) (av : Finset ℕ),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (allowNot = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2) →
      (∀ u ∈ w, Bounded u) → (∀ u ∈ w, holds av u) →
      (evalGates gs w).getD out 0 = fullM →
      ∃ L : List Step, L.length ≤ gs.length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
  induction gs with
  | nil =>
    intro w av _ _ hw hout
    have hf : holds av fullM := hout ▸ getD_mem_prop hw (.inl rfl) out
    have hne0 : fullM ≠ 0 := by
      intro h; have := congrArg (fun n => n.testBit 0) h
      change (2 ^ nP - 1).testBit 0 = false at this
      rw [Nat.testBit_two_pow_sub_one] at this; simp [hnP] at this
    have hneA : fullM ≠ allM := by
      intro h; have := congrArg (fun n => n.testBit nP) h
      change (2 ^ nP - 1).testBit nP = (2 ^ (nP + nP) - 1).testBit nP at this
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at this
      have h2 : nP < nP + nP := by omega
      simp [h2] at this
    rcases hf with h | h | h
    · exact absurd h hne0
    · exact absurd h hneA
    · exact ⟨[], Nat.le_refl _, fun _ => rfl, h⟩
  | cons g gs ih =>
    intro w av hg hb hw hout
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have hbw : ∀ u ∈ w ++ [evalGate w g], Bounded u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g
    have stay : holds av (evalGate w g) →
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      intro hz
      obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) av hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hz) hout
      exact ⟨L, by simp; omega, hn, hr⟩
    have stepBi (a b z : ℕ) (ha : a ∈ av) (hb' : b ∈ av) (hab : a ≠ b) (hz : z ∈ opsN a b)
        (heq : evalGate w g = z) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : z = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : z = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) (insert z av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.bi a b z :: L, by simp; omega, fun hno => by simp [notCount, Step.isNot, hn hno],
            ⟨ha, hb', hab, hz, hz0, hz1⟩, hr⟩
    have stepUn (hallow : allowNot = true) (a : ℕ) (ha : a ∈ av) (heq : evalGate w g = negN a) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : negN a = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : negN a = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, _, hr⟩ := ih (w ++ [evalGate w g]) (insert (negN a) av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.un a (negN a) :: L, by simp; omega, (fun hno => by rw [hallow] at hno; cases hno),
            ⟨ha, rfl, hz0, hz1⟩, hr⟩
    obtain ⟨op, ins⟩ := g
    obtain ⟨hop, hlen⟩ := hg ⟨op, ins⟩ List.mem_cons_self
    have rdh := getD_mem_prop hw (.inl rfl)
    have rdb := getD_mem_prop hb bounded_zero
    rcases hop with rfl | rfl | ⟨hallow, rfl⟩
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; left; dsimp only [evalGate]; rw [ha0]; exact Nat.zero_and _
        · apply stay
          rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha1]; exact allM_and_of (rdb j)]
          exact rdh j
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay; left; dsimp only [evalGate]; rw [hb0]; exact Nat.and_zero _
          · apply stay
            rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb1]; exact and_allM_of (rdb i)]
            exact .inr (.inr haM)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.and_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.land (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inl rfl)
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay
          rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha0]; exact Nat.zero_or _]
          exact rdh j
        · apply stay; right; left; dsimp only [evalGate]; rw [ha1]; exact allM_or_of (rdb j)
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay
            rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb0]; exact Nat.or_zero _]
            exact .inr (.inr haM)
          · apply stay; right; left; dsimp only [evalGate]; rw [hb1]; exact or_allM_of (rdb i)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.or_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.lor (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl

def rw0 : ℕ := 0xf000f000f000f000f000f000f000f000f00000000000000000000000000000000ffff
def rw1 : ℕ := 0x7000700070007000700070007000700070000000000000000000000000ffffffff0000
def rw2 : ℕ := 0x18001800180018001800180018001800180000000000000ffffffffffff000000000000
def rw3 : ℕ := 0x1e001e001e001e001e001e001e001e001e0000000000ffff000000000000000000000000
def rw4 : ℕ := 0xe000e000e000e000e000e000e000e000e000ffffffff0000000000000000000000000000
def rw5 : ℕ := 0x200020002000200020002000200020002000000ffff000000000000ffff0000ffffffff
def rw6 : ℕ := 0x2401240124012401240124012401240124010000000000000000ffff0000ffff00000000
def rw7 : ℕ := 0x481248124812481248124812481248124812000000000000ffff00000000000000000000
def rw8 : ℕ := 0xa400a400a400a400a400a400a400a400a4ffff0000ffff000000000000000000000000
def rw9 : ℕ := 0x914891489148914891489148914891489148000000000000000000000000000000000000
def rawInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def availInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4]
def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 0, 1, 2, 4, 1, 2, 4]
def uOf (idx : Fin 288) : Fin 5 := Fin.ofNat 5 (cellU.getD idx.val 0)
def vOf (idx : Fin 288) : Fin 5 := Fin.ofNat 5 (cellV.getD idx.val 0)
def targetFn (i j : Fin 5) : Bool := Nat.testBit 9706593 (5 * i.val + j.val)

def ws_0 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_1 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_2 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_3 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_4 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_5 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_6 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_7 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_8 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_9 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_10 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_11 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_12 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_13 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_14 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_15 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_16 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_17 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_18 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_19 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_20 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_21 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_22 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_23 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_24 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_25 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_26 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_27 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_28 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_29 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_30 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_31 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_32 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_33 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_34 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_35 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_36 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_37 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_38 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_39 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_40 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_41 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_42 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_43 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_44 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_45 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_46 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_47 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_48 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_49 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_50 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_51 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_52 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_53 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_54 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_55 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_56 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_57 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_58 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_59 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_60 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_61 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_0_false : root 8 1 1 ws_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_1_false : root 8 2 0 ws_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_2_false : root 8 1 1 ws_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_3_false : root 8 2 0 ws_3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_4_false : root 8 1 1 ws_4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_5_false : root 8 2 0 ws_5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_6_false : root 8 1 1 ws_6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_7_false : root 8 2 0 ws_7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_8_false : root 8 1 1 ws_8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_9_false : root 8 2 0 ws_9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_10_false : root 8 0 1 ws_10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_11_false : root 8 1 0 ws_11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_12_false : root 8 1 1 ws_12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_13_false : root 8 2 0 ws_13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_14_false : root 8 1 1 ws_14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_15_false : root 8 2 0 ws_15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_16_false : root 8 1 1 ws_16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_17_false : root 8 2 0 ws_17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_18_false : root 8 1 1 ws_18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_19_false : root 8 2 0 ws_19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_20_false : root 8 1 1 ws_20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_21_false : root 8 2 0 ws_21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_22_false : root 8 1 0 ws_22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_23_false : root 8 1 1 ws_23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_24_false : root 8 2 0 ws_24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_25_false : root 8 1 1 ws_25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_26_false : root 8 2 0 ws_26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_27_false : root 8 1 1 ws_27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_28_false : root 8 2 0 ws_28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_29_false : root 8 1 1 ws_29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_30_false : root 8 2 0 ws_30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_31_false : root 8 1 1 ws_31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_32_false : root 8 2 0 ws_32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_33_false : root 8 1 0 ws_33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_34_false : root 8 1 1 ws_34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_35_false : root 8 2 0 ws_35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_36_false : root 8 1 1 ws_36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_37_false : root 8 2 0 ws_37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_38_false : root 8 1 1 ws_38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_39_false : root 8 2 0 ws_39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_40_false : root 8 1 1 ws_40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_41_false : root 8 2 0 ws_41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_42_false : root 8 1 1 ws_42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_43_false : root 8 2 0 ws_43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_44_false : root 8 1 0 ws_44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_45_false : root 8 1 1 ws_45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_46_false : root 8 2 0 ws_46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_47_false : root 8 1 1 ws_47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_48_false : root 8 2 0 ws_48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_49_false : root 8 1 1 ws_49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_50_false : root 8 2 0 ws_50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_51_false : root 8 1 1 ws_51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_52_false : root 8 2 0 ws_52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_53_false : root 8 1 1 ws_53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_54_false : root 8 2 0 ws_54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_55_false : root 8 1 0 ws_55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_56_false : root 8 1 0 ws_56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_57_false : root 8 1 0 ws_57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_58_false : root 8 1 0 ws_58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_59_false : root 8 1 0 ws_59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_60_false : root 8 1 0 ws_60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rt_61_false : root 8 0 0 ws_61 = false := by decide +kernel
def goodPairs : List (List ℕ × ℕ) := [(ws_0, 1), (ws_1, 2), (ws_2, 1), (ws_3, 2), (ws_4, 1), (ws_5, 2), (ws_6, 1), (ws_7, 2), (ws_8, 1), (ws_9, 2), (ws_10, 0), (ws_11, 1), (ws_12, 1), (ws_13, 2), (ws_14, 1), (ws_15, 2), (ws_16, 1), (ws_17, 2), (ws_18, 1), (ws_19, 2), (ws_20, 1), (ws_21, 2), (ws_22, 1), (ws_23, 1), (ws_24, 2), (ws_25, 1), (ws_26, 2), (ws_27, 1), (ws_28, 2), (ws_29, 1), (ws_30, 2), (ws_31, 1), (ws_32, 2), (ws_33, 1), (ws_34, 1), (ws_35, 2), (ws_36, 1), (ws_37, 2), (ws_38, 1), (ws_39, 2), (ws_40, 1), (ws_41, 2), (ws_42, 1), (ws_43, 2), (ws_44, 1), (ws_45, 1), (ws_46, 2), (ws_47, 1), (ws_48, 2), (ws_49, 1), (ws_50, 2), (ws_51, 1), (ws_52, 2), (ws_53, 1), (ws_54, 2), (ws_55, 1), (ws_56, 1), (ws_57, 1), (ws_58, 1), (ws_59, 1), (ws_60, 1), (ws_61, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem only_good : ∀ ws ∈ availInputs.sublists, ∀ t ∈ List.range 10,
    (decide (ws.length + t ≤ 10) && cutFull (Nat.ble 1 t) ws) = true → (ws, t) ∈ goodPairs := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem avail_nd : availInputs.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem raw_bounded : ∀ u ∈ rawInputs, Bounded u := by
  intro u hu; unfold Bounded
  have h : rawInputs.all (fun x => Nat.beq (Nat.land x allM) x) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h u hu)

set_option maxRecDepth 100000 in
theorem avail_bounded : ∀ u ∈ availInputs, Bounded u := by
  intro u hu; unfold Bounded
  have h : availInputs.all (fun x => Nat.beq (Nat.land x allM) x) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h u hu)

set_option maxRecDepth 100000 in
theorem raw_holds : ∀ u ∈ rawInputs, holds availInputs.toFinset u := by
  intro u hu
  have h : rawInputs.all (fun x => Nat.beq x 0 || Nat.beq x allM || memN x availInputs) = true := by decide +kernel
  have hx := List.all_eq_true.mp h u hu
  simp only [Bool.or_eq_true, Nat.beq_eq] at hx
  rcases hx with (h0 | h1) | hm
  · exact .inl h0
  · exact .inr (.inl h1)
  · right; right; rw [List.mem_toFinset]
    by_contra hnot; rw [memN_false u availInputs hnot] at hm; simp at hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_inputs : ∀ idx : Fin 288,
    rawInputs.map (fun x => x.testBit idx.val) = PEqualNP.Represents.oneEach (uOf idx) (vOf idx) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_target : ∀ idx : Fin 288, targetFn (uOf idx) (vOf idx) = fullM.testBit idx.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧
    PEqualNP.Represents.Represents targetFn C) := by
  rintro ⟨⟨gs, out⟩, hlegal, _, hsz, hrep⟩
  have hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (true = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2 := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hlegal g hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr (Or.inl h), hlen⟩
    · exact ⟨Or.inr (Or.inr ⟨rfl, h⟩), hlen⟩
  have hg3 : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hg g hgm
    rcases hop with h | h | ⟨_, h⟩
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr (Or.inl h), hlen⟩
    · exact ⟨Or.inr (Or.inr h), hlen⟩
  have hbou : Bounded ((evalGates gs rawInputs).getD out 0) :=
    getD_mem_prop (evalGates_bounded gs rawInputs raw_bounded) bounded_zero out
  have hout : (evalGates gs rawInputs).getD out 0 = fullM := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 288
    · rw [← getD_map_bit, evalGates_bit (by unfold nP; omega) gs rawInputs hg3]
      have h := hrep (uOf ⟨b, hb⟩) (vOf ⟨b, hb⟩)
      rw [← sample_inputs ⟨b, hb⟩, sample_target ⟨b, hb⟩] at h
      exact h
    · have h1 : allM.testBit b = false := by
        change (2 ^ (nP + nP) - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h2 : fullM.testBit b = false := by
        change (2 ^ nP - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h3 := congrArg (fun n => n.testBit b) hbou
      change ((evalGates gs rawInputs).getD out 0 &&& allM).testBit b = _ at h3
      simp only [Nat.testBit_and, h1, Bool.and_false] at h3
      rw [← h3, h2]
  obtain ⟨L, hl, hnot0, hrun⟩ := compile_all (by decide) true gs out rawInputs availInputs.toFinset hg raw_bounded raw_holds hout
  have hlen : L.length ≤ 8 + 1 := by change gs.length ≤ 9 at hsz; omega
  obtain ⟨ws, t, hsub, hcard, htl, hcut, hhit⟩ := extract_live 8 availInputs avail_nd avail_bounded L hrun hlen
  have htr : t ∈ List.range 10 := by
    rw [List.mem_range]
    have : notCount L ≤ L.length := by
      clear hsub hcard htl hcut hhit hrun hlen hl hnot0
      induction L with
      | nil => simp [notCount]
      | cons g L ih => cases g <;> simp [notCount, Step.isNot] <;> omega
    omega
  have hcond : (decide (ws.length + t ≤ 10) && cutFull (Nat.ble 1 t) ws) = true := by
    simp [hcard, hcut]
  have hmem := only_good ws (List.mem_sublists.mpr hsub) t htr hcond
  simp only [goodPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have he : 8 + 2 - ws_0.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_0_false.symm.trans hhit)
  · have he : 8 + 2 - ws_1.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_1_false.symm.trans hhit)
  · have he : 8 + 2 - ws_2.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_2_false.symm.trans hhit)
  · have he : 8 + 2 - ws_3.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_3_false.symm.trans hhit)
  · have he : 8 + 2 - ws_4.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_4_false.symm.trans hhit)
  · have he : 8 + 2 - ws_5.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_5_false.symm.trans hhit)
  · have he : 8 + 2 - ws_6.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_6_false.symm.trans hhit)
  · have he : 8 + 2 - ws_7.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_7_false.symm.trans hhit)
  · have he : 8 + 2 - ws_8.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_8_false.symm.trans hhit)
  · have he : 8 + 2 - ws_9.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_9_false.symm.trans hhit)
  · have he : 8 + 2 - ws_10.length - 0 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_10_false.symm.trans hhit)
  · have he : 8 + 2 - ws_11.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_11_false.symm.trans hhit)
  · have he : 8 + 2 - ws_12.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_12_false.symm.trans hhit)
  · have he : 8 + 2 - ws_13.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_13_false.symm.trans hhit)
  · have he : 8 + 2 - ws_14.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_14_false.symm.trans hhit)
  · have he : 8 + 2 - ws_15.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_15_false.symm.trans hhit)
  · have he : 8 + 2 - ws_16.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_16_false.symm.trans hhit)
  · have he : 8 + 2 - ws_17.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_17_false.symm.trans hhit)
  · have he : 8 + 2 - ws_18.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_18_false.symm.trans hhit)
  · have he : 8 + 2 - ws_19.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_19_false.symm.trans hhit)
  · have he : 8 + 2 - ws_20.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_20_false.symm.trans hhit)
  · have he : 8 + 2 - ws_21.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_21_false.symm.trans hhit)
  · have he : 8 + 2 - ws_22.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_22_false.symm.trans hhit)
  · have he : 8 + 2 - ws_23.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_23_false.symm.trans hhit)
  · have he : 8 + 2 - ws_24.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_24_false.symm.trans hhit)
  · have he : 8 + 2 - ws_25.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_25_false.symm.trans hhit)
  · have he : 8 + 2 - ws_26.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_26_false.symm.trans hhit)
  · have he : 8 + 2 - ws_27.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_27_false.symm.trans hhit)
  · have he : 8 + 2 - ws_28.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_28_false.symm.trans hhit)
  · have he : 8 + 2 - ws_29.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_29_false.symm.trans hhit)
  · have he : 8 + 2 - ws_30.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_30_false.symm.trans hhit)
  · have he : 8 + 2 - ws_31.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_31_false.symm.trans hhit)
  · have he : 8 + 2 - ws_32.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_32_false.symm.trans hhit)
  · have he : 8 + 2 - ws_33.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_33_false.symm.trans hhit)
  · have he : 8 + 2 - ws_34.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_34_false.symm.trans hhit)
  · have he : 8 + 2 - ws_35.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_35_false.symm.trans hhit)
  · have he : 8 + 2 - ws_36.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_36_false.symm.trans hhit)
  · have he : 8 + 2 - ws_37.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_37_false.symm.trans hhit)
  · have he : 8 + 2 - ws_38.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_38_false.symm.trans hhit)
  · have he : 8 + 2 - ws_39.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_39_false.symm.trans hhit)
  · have he : 8 + 2 - ws_40.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_40_false.symm.trans hhit)
  · have he : 8 + 2 - ws_41.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_41_false.symm.trans hhit)
  · have he : 8 + 2 - ws_42.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_42_false.symm.trans hhit)
  · have he : 8 + 2 - ws_43.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_43_false.symm.trans hhit)
  · have he : 8 + 2 - ws_44.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_44_false.symm.trans hhit)
  · have he : 8 + 2 - ws_45.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_45_false.symm.trans hhit)
  · have he : 8 + 2 - ws_46.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_46_false.symm.trans hhit)
  · have he : 8 + 2 - ws_47.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_47_false.symm.trans hhit)
  · have he : 8 + 2 - ws_48.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_48_false.symm.trans hhit)
  · have he : 8 + 2 - ws_49.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_49_false.symm.trans hhit)
  · have he : 8 + 2 - ws_50.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_50_false.symm.trans hhit)
  · have he : 8 + 2 - ws_51.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_51_false.symm.trans hhit)
  · have he : 8 + 2 - ws_52.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_52_false.symm.trans hhit)
  · have he : 8 + 2 - ws_53.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_53_false.symm.trans hhit)
  · have he : 8 + 2 - ws_54.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_54_false.symm.trans hhit)
  · have he : 8 + 2 - ws_55.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_55_false.symm.trans hhit)
  · have he : 8 + 2 - ws_56.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_56_false.symm.trans hhit)
  · have he : 8 + 2 - ws_57.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_57_false.symm.trans hhit)
  · have he : 8 + 2 - ws_58.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_58_false.symm.trans hhit)
  · have he : 8 + 2 - ws_59.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_59_false.symm.trans hhit)
  · have he : 8 + 2 - ws_60.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_60_false.symm.trans hhit)
  · have he : 8 + 2 - ws_61.length - 0 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (rt_61_false.symm.trans hhit)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [5,10]⟩, ⟨.or, [1,2]⟩, ⟨.and, [6,12]⟩,
    ⟨.and, [7,2]⟩, ⟨.or, [3,4]⟩, ⟨.and, [8,15]⟩, ⟨.or, [11,13]⟩,
    ⟨.or, [14,16]⟩, ⟨.or, [17,18]⟩], 19⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧ Represents (fun (i j : Fin 5) => Nat.testBit 9706593 (5*i.val+j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro j hj
    change j < 10 at hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases hj' with h|h|h|h|h|h|h|h|h|h <;> subst j <;> simp [NestedCover.gateAt, witness, List.getD]

end PEqualNP.Outside.V_meta_123644__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.V_meta_123644__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706593 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706593 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123644__k10_aux.upper, ?_⟩
  intro C hf hb hr
  by_contra! hs
  exact PEqualNP.Outside.V_meta_123644__k10_aux.main ⟨C,hf,hb,by omega,hr⟩
