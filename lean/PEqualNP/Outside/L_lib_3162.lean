import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_3162

abbrev P3 := Equiv.Perm (Fin 3)
abbrev Board := Fin 3 → Fin 3 → Bool

def linkD (B : Board) (x y : P3) : Prop :=
  ∀ a b : Fin 3, B a b = true → x a ≠ y b

def applyIdx : Fin 6 → Fin 3 → Fin 3
  | ⟨0, _⟩, a => a
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 2
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => 0
  | ⟨5, _⟩, ⟨0, _⟩ => 0
  | ⟨5, _⟩, ⟨1, _⟩ => 2
  | ⟨5, _⟩, ⟨2, _⟩ => 1

def invIdx : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5

lemma applyIdx_inv_left (k : Fin 6) (a : Fin 3) : applyIdx (invIdx k) (applyIdx k a) = a := by
  revert k a; decide

lemma applyIdx_inv_right (k : Fin 6) (a : Fin 3) : applyIdx k (applyIdx (invIdx k) a) = a := by
  revert k a; decide

def permOf (k : Fin 6) : P3 :=
  ⟨applyIdx k, applyIdx (invIdx k), applyIdx_inv_left k, applyIdx_inv_right k⟩

def idxOf (p : P3) : Fin 6 :=
  match (p 0).val, (p 1).val with
  | 0, 1 => 0
  | 1, 2 => 1
  | 2, 0 => 2
  | 1, 0 => 3
  | 2, 1 => 4
  | 0, 2 => 5
  | _, _ => 0

lemma idxOf_permOf (k : Fin 6) : idxOf (permOf k) = k := by
  fin_cases k <;> rfl

lemma permOf_idxOf (p : P3) : permOf (idxOf p) = p := by
  have h01 : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  have h02 : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
  have h12 : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
  apply Equiv.ext
  intro x
  change applyIdx (idxOf p) x = p x
  unfold idxOf
  generalize hp0 : p 0 = a at h01 h02 ⊢
  generalize hp1 : p 1 = b at h01 h12 ⊢
  generalize hp2 : p 2 = c at h02 h12 ⊢
  fin_cases x
  · change applyIdx _ 0 = p 0; rw [hp0]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [applyIdx]
  · change applyIdx _ 1 = p 1; rw [hp1]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [applyIdx]
  · change applyIdx _ 2 = p 2; rw [hp2]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [applyIdx]

lemma permOf_symm (k : Fin 6) : (permOf k).symm = permOf (invIdx k) := by
  ext x; rfl

lemma idxOf_symm (p : P3) : idxOf p.symm = invIdx (idxOf p) := by
  conv_lhs => rw [← permOf_idxOf p]
  rw [permOf_symm, idxOf_permOf]

def mulIdx (a b : Fin 6) : Fin 6 :=
  idxOf ((permOf a).trans (permOf b))

lemma permOf_mulIdx (a b : Fin 6) : permOf (mulIdx a b) = (permOf a).trans (permOf b) :=
  permOf_idxOf _

lemma idxOf_trans (p q : P3) : idxOf (p.trans q) = mulIdx (idxOf p) (idxOf q) := by
  unfold mulIdx
  rw [permOf_idxOf, permOf_idxOf]

def evenB (k : Fin 6) : Bool := k.val < 3

lemma even_permOf (k : Fin 6) :
    (permOf k = 1 ∨ ∀ a : Fin 3, permOf k a ≠ a) ↔ evenB k = true := by
  fin_cases k
  · constructor
    · intro _; rfl
    · intro _; left; ext x; fin_cases x <;> rfl
  · constructor
    · intro _; rfl
    · intro _; right; intro a; fin_cases a <;> decide
  · constructor
    · intro _; rfl
    · intro _; right; intro a; fin_cases a <;> decide
  · constructor
    · rintro (h | h)
      · have h0 := congrFun (congrArg DFunLike.coe h) 0
        exact absurd h0 (by decide)
      · exact absurd rfl (h 2)
    · intro h; exact absurd h (by decide)
  · constructor
    · rintro (h | h)
      · have h0 := congrFun (congrArg DFunLike.coe h) 0
        exact absurd h0 (by decide)
      · exact absurd rfl (h 1)
    · intro h; exact absurd h (by decide)
  · constructor
    · rintro (h | h)
      · have h1 := congrFun (congrArg DFunLike.coe h) 1
        exact absurd h1 (by decide)
      · exact absurd rfl (h 0)
    · intro h; exact absurd h (by decide)

def bit (m : Fin 64) (k : Fin 6) : Bool :=
  (m.val / (2 ^ k.val)) % 2 == 1

def maskOf6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0),
   by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

def maskOfPred (f : Fin 6 → Bool) : Fin 64 :=
  maskOf6 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

lemma bit_maskOf6 (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6) :
    bit (maskOf6 b0 b1 b2 b3 b4 b5) k =
      match k with
      | ⟨0, _⟩ => b0
      | ⟨1, _⟩ => b1
      | ⟨2, _⟩ => b2
      | ⟨3, _⟩ => b3
      | ⟨4, _⟩ => b4
      | ⟨5, _⟩ => b5 := by
  revert b0 b1 b2 b3 b4 b5 k; decide

lemma bit_maskOfPred (f : Fin 6 → Bool) (k : Fin 6) : bit (maskOfPred f) k = f k := by
  unfold maskOfPred
  rw [bit_maskOf6]
  fin_cases k <;> rfl

lemma maskOfPred_bit (m : Fin 64) : maskOfPred (bit m) = m := by
  revert m; decide

lemma mask_ext {m1 m2 : Fin 64} (h : ∀ k : Fin 6, bit m1 k = bit m2 k) : m1 = m2 := by
  rw [← maskOfPred_bit m1, ← maskOfPred_bit m2]
  congr 1; funext k; exact h k

def excMask (m : Fin 64) : Bool :=
  m.val == 15 || m.val == 23 || m.val == 39 || m.val == 57 || m.val == 58 || m.val == 60

lemma excMask_iff (m : Fin 64) :
    excMask m = true ↔
      ∃ u v : Fin 6, u ≠ v ∧ evenB u = evenB v ∧
        ∀ k : Fin 6, bit m k = true ↔ (k ≠ u ∧ k ≠ v) := by
  revert m; decide

def invMask (m : Fin 64) : Fin 64 :=
  maskOfPred (fun k => bit m (invIdx k))

lemma excMask_invMask (m : Fin 64) : excMask (invMask m) = excMask m := by
  revert m; decide

def isStepMask (m : Fin 64) : Bool :=
  m.val == 63 || (m.val % 8 != 7 && m.val / 8 != 7)

def foldOr6 (f : Fin 6 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5

lemma foldOr6_iff (f : Fin 6 → Bool) : foldOr6 f = true ↔ ∃ i : Fin 6, f i = true := by
  unfold foldOr6
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨i, hi⟩
    simp only [Bool.or_eq_true]
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

def composeMask (m1 m2 : Fin 64) : Fin 64 :=
  maskOfPred (fun k =>
    foldOr6 (fun v => bit m1 v && foldOr6 (fun h => bit m2 h && (mulIdx h v == k))))

lemma bit_composeMask (m1 m2 : Fin 64) (k : Fin 6) :
    bit (composeMask m1 m2) k = true ↔
      ∃ v h : Fin 6, bit m1 v = true ∧ bit m2 h = true ∧ mulIdx h v = k := by
  unfold composeMask
  rw [bit_maskOfPred, foldOr6_iff]
  constructor
  · rintro ⟨v, hv⟩
    rw [Bool.and_eq_true, foldOr6_iff] at hv
    rcases hv with ⟨hv1, h, hh⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨v, h, hv1, hh.1, hh.2⟩
  · rintro ⟨v, h, hv1, hh1, hmul⟩
    refine ⟨v, ?_⟩
    rw [Bool.and_eq_true, foldOr6_iff]
    exact ⟨hv1, h, by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hh1, hmul⟩⟩

lemma closure_nonExc2 (s1 s2 : Fin 64) :
    isStepMask s1 = true → isStepMask s2 = true → excMask (composeMask s1 s2) = false := by
  revert s1 s2; decide

def boardOfCode (c : Nat) : Board :=
  fun a b => (c / (2 ^ (a.val * 3 + b.val))) % 2 == 1

def linkB (B : Board) (k : Fin 6) : Bool :=
  (!(B 0 0 && (0 == (applyIdx k 0).val))) &&
  (!(B 0 1 && (0 == (applyIdx k 1).val))) &&
  (!(B 0 2 && (0 == (applyIdx k 2).val))) &&
  (!(B 1 0 && (1 == (applyIdx k 0).val))) &&
  (!(B 1 1 && (1 == (applyIdx k 1).val))) &&
  (!(B 1 2 && (1 == (applyIdx k 2).val))) &&
  (!(B 2 0 && (2 == (applyIdx k 0).val))) &&
  (!(B 2 1 && (2 == (applyIdx k 1).val))) &&
  (!(B 2 2 && (2 == (applyIdx k 2).val)))

lemma linkB_iff (B : Board) (k : Fin 6) :
    linkB B k = true ↔ linkD B 1 (permOf k) := by
  have hc : ∀ (a b : Fin 3),
      (!(B a b && (a.val == (applyIdx k b).val))) = true ↔ (B a b = true → a ≠ applyIdx k b) := by
    intro a b
    cases hb : B a b
    · simp
    · simp only [Bool.true_and, Bool.not_eq_true', true_implies]
      constructor
      · intro h heq
        have hv : (a.val == (applyIdx k b).val) = true := beq_iff_eq.mpr (congrArg Fin.val heq)
        rw [hv] at h; exact absurd h (by decide)
      · intro h
        cases heq : (a.val == (applyIdx k b).val)
        · rfl
        · exact absurd (Fin.ext (beq_iff_eq.mp heq)) h
  unfold linkB linkD
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ a b hab
    fin_cases a <;> fin_cases b
    · exact (hc 0 0).mp h00 hab
    · exact (hc 0 1).mp h01 hab
    · exact (hc 0 2).mp h02 hab
    · exact (hc 1 0).mp h10 hab
    · exact (hc 1 1).mp h11 hab
    · exact (hc 1 2).mp h12 hab
    · exact (hc 2 0).mp h20 hab
    · exact (hc 2 1).mp h21 hab
    · exact (hc 2 2).mp h22 hab
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨(hc 0 0).mpr (h 0 0), (hc 0 1).mpr (h 0 1)⟩, (hc 0 2).mpr (h 0 2)⟩,
      (hc 1 0).mpr (h 1 0)⟩, (hc 1 1).mpr (h 1 1)⟩, (hc 1 2).mpr (h 1 2)⟩,
      (hc 2 0).mpr (h 2 0)⟩, (hc 2 1).mpr (h 2 1)⟩, (hc 2 2).mpr (h 2 2)⟩

def stepMask (B : Board) : Fin 64 := maskOfPred (linkB B)

lemma pair_hitting (a b : Fin 3) :
    ∃ ke ko : Fin 6, evenB ke = true ∧ evenB ko = false ∧
      applyIdx ke b = a ∧ applyIdx ko b = a := by
  revert a b; decide

lemma isStepMask_of_missing (m : Fin 64) (ke ko : Fin 6)
    (he : evenB ke = true) (ho : evenB ko = false)
    (h1 : bit m ke = false) (h2 : bit m ko = false) :
    isStepMask m = true := by
  revert m ke ko he ho h1 h2; decide

lemma isStepMask_stepMask (B : Board) : isStepMask (stepMask B) = true := by
  by_cases h : ∃ a b : Fin 3, B a b = true
  · rcases h with ⟨a, b, hab⟩
    obtain ⟨ke, ko, he, ho, hke, hko⟩ := pair_hitting a b
    have h1 : bit (stepMask B) ke = false := by
      unfold stepMask; rw [bit_maskOfPred]
      cases hl : linkB B ke
      · rfl
      · exact absurd hke.symm ((linkB_iff B ke).mp hl a b hab)
    have h2 : bit (stepMask B) ko = false := by
      unfold stepMask; rw [bit_maskOfPred]
      cases hl : linkB B ko
      · rfl
      · exact absurd hko.symm ((linkB_iff B ko).mp hl a b hab)
    exact isStepMask_of_missing (stepMask B) ke ko he ho h1 h2
  · have hall : ∀ k : Fin 6, bit (stepMask B) k = true := by
      intro k
      unfold stepMask; rw [bit_maskOfPred, linkB_iff]
      intro a b hab
      exact absurd ⟨a, b, hab⟩ h
    have h63 : stepMask B = 63 := mask_ext (fun k => by rw [hall k]; revert k; decide)
    rw [h63]; decide

lemma path2_iff_mask (A B : Board) (x y : P3) :
    (∃ d : P3, linkD A x d ∧ linkD B d y) ↔
      bit (invMask (composeMask (stepMask A) (stepMask B))) (idxOf (x.trans y.symm)) = true := by
  unfold invMask
  rw [bit_maskOfPred, ← idxOf_symm, bit_composeMask]
  have hsymm : (x.trans y.symm).symm = y.trans x.symm := by ext a; simp
  constructor
  · rintro ⟨d, hAd, hBd⟩
    let v : P3 := d.trans x.symm
    let h : P3 := y.trans d.symm
    refine ⟨idxOf v, idxOf h, ?_, ?_, ?_⟩
    · unfold stepMask; rw [bit_maskOfPred, linkB_iff, permOf_idxOf]
      intro a b hab heq
      apply hAd a b hab
      have h1 := congrArg x heq
      simpa [v] using h1
    · unfold stepMask; rw [bit_maskOfPred, linkB_iff, permOf_idxOf]
      intro a b hab heq
      apply hBd a b hab
      have h1 := congrArg d heq
      simpa [h] using h1
    · rw [← idxOf_trans, hsymm]
      congr 1; ext a; simp [v, h]
  · rintro ⟨v, h, hv, hh, hmul⟩
    unfold stepMask at hv hh
    rw [bit_maskOfPred, linkB_iff] at hv hh
    let d : P3 := (permOf v).trans x
    refine ⟨d, ?_, ?_⟩
    · intro a b hab heq
      apply hv a b hab
      exact x.injective heq
    · have hyeq : y = (permOf h).trans d := by
        have h1 : (x.trans y.symm).symm = (permOf h).trans (permOf v) := by
          rw [← permOf_idxOf (x.trans y.symm).symm, ← hmul, permOf_mulIdx]
        rw [hsymm] at h1
        apply Equiv.ext; intro a
        have h2 := congrArg (fun p : P3 => x (p a)) h1
        simpa [d] using h2
      intro a b hab heq
      apply hh a b hab
      rw [hyeq] at heq
      exact d.injective heq

def tblCodes (m : Fin 64) : Nat × Nat :=
  match m.val with
  | 0 => (0, 7) | 1 => (11, 11) | 2 => (11, 22) | 3 => (11, 266)
  | 4 => (11, 37) | 5 => (11, 161) | 6 => (11, 84) | 7 => (84, 84)
  | 8 => (11, 19) | 9 => (9, 3) | 10 => (3, 18) | 11 => (11, 258)
  | 12 => (11, 48) | 13 => (11, 33) | 14 => (10, 37) | 15 => (0, 0)
  | 16 => (11, 38) | 17 => (11, 40) | 18 => (9, 6) | 19 => (11, 10)
  | 20 => (3, 36) | 21 => (10, 11) | 22 => (11, 68) | 23 => (0, 0)
  | 24 => (11, 98) | 25 => (11, 34) | 26 => (11, 66) | 27 => (9, 2)
  | 28 => (10, 19) | 29 => (8, 3) | 30 => (1, 6) | 31 => (10, 33)
  | 32 => (11, 13) | 33 => (3, 9) | 34 => (11, 24) | 35 => (10, 22)
  | 36 => (9, 5) | 37 => (11, 129) | 38 => (11, 20) | 39 => (0, 0)
  | 40 => (11, 273) | 41 => (11, 257) | 42 => (10, 13) | 43 => (1, 3)
  | 44 => (11, 17) | 45 => (9, 1) | 46 => (8, 5) | 47 => (10, 20)
  | 48 => (11, 140) | 49 => (10, 38) | 50 => (11, 12) | 51 => (8, 6)
  | 52 => (11, 132) | 53 => (1, 5) | 54 => (9, 4) | 55 => (10, 10)
  | 56 => (84, 98) | 57 => (0, 0) | 58 => (0, 0) | 59 => (10, 12)
  | 60 => (0, 0) | 61 => (10, 34) | 62 => (10, 17) | _ => (0, 0)

def splitMask (m : Fin 64) : Fin 64 × Fin 64 :=
  match m.val with
  | 15 => (31, 47)
  | 23 => (31, 55)
  | 39 => (47, 55)
  | 57 => (59, 61)
  | 58 => (59, 62)
  | 60 => (61, 62)
  | _ => (m, m)

lemma tbl_spec (m : Fin 64) :
    excMask m = false →
      invMask (composeMask (stepMask (boardOfCode (tblCodes m).1))
        (stepMask (boardOfCode (tblCodes m).2))) = m := by
  revert m; decide

lemma splitMask_spec (m : Fin 64) :
    excMask (splitMask m).1 = false ∧
    excMask (splitMask m).2 = false ∧
    ∀ k : Fin 6, (bit (splitMask m).1 k && bit (splitMask m).2 k) = bit m k := by
  revert m; decide

noncomputable def maskOfSet (S : Set P3) : Fin 64 := by
  classical
  exact maskOfPred (fun k => decide (permOf k ∈ S))

lemma bit_maskOfSet (S : Set P3) (g : P3) :
    bit (maskOfSet S) (idxOf g) = true ↔ g ∈ S := by
  classical
  unfold maskOfSet
  rw [bit_maskOfPred, decide_eq_true_iff, permOf_idxOf]

noncomputable def boardsD (S : Set P3) (j : Fin 2) : Board × Board :=
  let m := maskOfSet S
  let mj := if j = 0 then (splitMask m).1 else (splitMask m).2
  (boardOfCode (tblCodes mj).1, boardOfCode (tblCodes mj).2)

lemma boardsD_spec (S : Set P3) (x y : P3) :
    x.trans y.symm ∈ S ↔
      ∀ j : Fin 2, ∃ d : P3, linkD (boardsD S j).1 x d ∧ linkD (boardsD S j).2 d y := by
  let m := maskOfSet S
  obtain ⟨he1, he2, hbit⟩ := splitMask_spec m
  have h0 : (∃ d : P3, linkD (boardsD S 0).1 x d ∧ linkD (boardsD S 0).2 d y) ↔
      bit (splitMask m).1 (idxOf (x.trans y.symm)) = true := by
    rw [path2_iff_mask]
    change bit (invMask (composeMask (stepMask (boardOfCode (tblCodes (splitMask m).1).1))
      (stepMask (boardOfCode (tblCodes (splitMask m).1).2)))) _ = true ↔ _
    rw [tbl_spec _ he1]
  have h1 : (∃ d : P3, linkD (boardsD S 1).1 x d ∧ linkD (boardsD S 1).2 d y) ↔
      bit (splitMask m).2 (idxOf (x.trans y.symm)) = true := by
    rw [path2_iff_mask]
    change bit (invMask (composeMask (stepMask (boardOfCode (tblCodes (splitMask m).2).1))
      (stepMask (boardOfCode (tblCodes (splitMask m).2).2)))) _ = true ↔ _
    rw [tbl_spec _ he2]
  rw [← bit_maskOfSet S (x.trans y.symm)]
  change bit m (idxOf (x.trans y.symm)) = true ↔ _
  rw [← hbit (idxOf (x.trans y.symm)), Bool.and_eq_true, ← h0, ← h1]
  constructor
  · intro ⟨p0, p1⟩ j; fin_cases j
    · exact p0
    · exact p1
  · intro hall; exact ⟨hall 0, hall 1⟩

lemma even_symm (u : P3) :
    (u.symm = 1 ∨ ∀ a : Fin 3, u.symm a ≠ a) ↔ (u = 1 ∨ ∀ a : Fin 3, u a ≠ a) := by
  have h1 := even_permOf (idxOf u)
  have h2 := even_permOf (invIdx (idxOf u))
  rw [← permOf_symm, permOf_idxOf] at h2
  rw [permOf_idxOf] at h1
  rw [h2, h1]
  have he : ∀ k : Fin 6, evenB (invIdx k) = evenB k := by decide
  rw [he]

end PEqualNP.Outside.L_lib_3162

theorem PEqualNP.Outside.L_lib_3162 : (
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let link := fun (B : Board) (x y : P) =>
  ∀ a b : Fin 3, B a b = true → x a ≠ y b
let even := fun (u : P) => u = 1 ∨ ∀ a : Fin 3, u a ≠ a
(∃ boards : Set P → Fin 2 → Board × Board,
  ∀ (n m : Nat) (s t : Fin m → Fin n) (S : Fin m → Set P) (c : Fin n → P),
    (∀ i : Fin m, (c (s i)).trans (c (t i)).symm ∈ S i) ↔
      ∃ d : Fin m → Fin 2 → P, ∀ (i : Fin m) (j : Fin 2),
        link (boards (S i) j).1 (c (s i)) (d i j) ∧
        link (boards (S i) j).2 (d i j) (c (t i))) ∧
  (∀ u v : P, u ≠ v → (even u ↔ even v) →
    ¬ ∃ D A B : Board, ∀ g : P, (g ≠ u ∧ g ≠ v) ↔
      (link D 1 g.symm ∧ ∃ d : P, link A 1 d ∧ link B d g.symm))
) := by
  dsimp only
  constructor
  · refine ⟨PEqualNP.Outside.L_lib_3162.boardsD, ?_⟩
    intro n m s t S c
    constructor
    · intro h
      have hex : ∀ i : Fin m, ∀ j : Fin 2, ∃ d : Equiv.Perm (Fin 3),
          PEqualNP.Outside.L_lib_3162.linkD (PEqualNP.Outside.L_lib_3162.boardsD (S i) j).1 (c (s i)) d ∧
          PEqualNP.Outside.L_lib_3162.linkD (PEqualNP.Outside.L_lib_3162.boardsD (S i) j).2 d (c (t i)) :=
        fun i => (PEqualNP.Outside.L_lib_3162.boardsD_spec (S i) (c (s i)) (c (t i))).mp (h i)
      refine ⟨fun i j => Classical.choose (hex i j), fun i j => Classical.choose_spec (hex i j)⟩
    · rintro ⟨d, hd⟩ i
      exact (PEqualNP.Outside.L_lib_3162.boardsD_spec (S i) (c (s i)) (c (t i))).mpr
        (fun j => ⟨d i j, hd i j⟩)
  · rintro u v huv hev ⟨D, A, B, hDAB⟩
    by_cases hD : ∃ a b : Fin 3, D a b = true
    · rcases hD with ⟨a, b, hab⟩
      obtain ⟨ke, ko, he, ho, hke, hko⟩ := PEqualNP.Outside.L_lib_3162.pair_hitting a b
      let ge : Equiv.Perm (Fin 3) := (PEqualNP.Outside.L_lib_3162.permOf ke).symm
      let go : Equiv.Perm (Fin 3) := (PEqualNP.Outside.L_lib_3162.permOf ko).symm
      have hge_not : ¬ (ge ≠ u ∧ ge ≠ v) := by
        intro h1
        have hlink := ((hDAB ge).mp h1).1
        apply hlink a b hab
        simp [ge, PEqualNP.Outside.L_lib_3162.permOf, hke]
      have hgo_not : ¬ (go ≠ u ∧ go ≠ v) := by
        intro h1
        have hlink := ((hDAB go).mp h1).1
        apply hlink a b hab
        simp [go, PEqualNP.Outside.L_lib_3162.permOf, hko]
      have hge_ev : ge = 1 ∨ ∀ x : Fin 3, ge x ≠ x := by
        rw [PEqualNP.Outside.L_lib_3162.even_symm, PEqualNP.Outside.L_lib_3162.even_permOf]
        exact he
      have hgo_odd : ¬ (go = 1 ∨ ∀ x : Fin 3, go x ≠ x) := by
        rw [PEqualNP.Outside.L_lib_3162.even_symm, PEqualNP.Outside.L_lib_3162.even_permOf, ho]
        decide
      have hge_uv : ge = u ∨ ge = v := by tauto
      have hgo_uv : go = u ∨ go = v := by tauto
      rcases hge_uv with hge | hge <;> rcases hgo_uv with hgo | hgo
      · rw [hge] at hge_ev; rw [hgo] at hgo_odd; exact hgo_odd hge_ev
      · rw [hge] at hge_ev; rw [hgo] at hgo_odd; exact hgo_odd (hev.mp hge_ev)
      · rw [hge] at hge_ev; rw [hgo] at hgo_odd; exact hgo_odd (hev.mpr hge_ev)
      · rw [hge] at hge_ev; rw [hgo] at hgo_odd; exact hgo_odd hge_ev
    · let m2 := PEqualNP.Outside.L_lib_3162.invMask
        (PEqualNP.Outside.L_lib_3162.composeMask
          (PEqualNP.Outside.L_lib_3162.stepMask A)
          (PEqualNP.Outside.L_lib_3162.stepMask B))
      have hnon : PEqualNP.Outside.L_lib_3162.excMask m2 = false := by
        dsimp [m2]
        rw [PEqualNP.Outside.L_lib_3162.excMask_invMask]
        exact PEqualNP.Outside.L_lib_3162.closure_nonExc2 _ _
          (PEqualNP.Outside.L_lib_3162.isStepMask_stepMask A)
          (PEqualNP.Outside.L_lib_3162.isStepMask_stepMask B)
      have hexc : PEqualNP.Outside.L_lib_3162.excMask m2 = true := by
        rw [PEqualNP.Outside.L_lib_3162.excMask_iff]
        refine ⟨PEqualNP.Outside.L_lib_3162.idxOf u, PEqualNP.Outside.L_lib_3162.idxOf v, ?_, ?_, ?_⟩
        · intro heq
          apply huv
          rw [← PEqualNP.Outside.L_lib_3162.permOf_idxOf u,
              ← PEqualNP.Outside.L_lib_3162.permOf_idxOf v, heq]
        · have hu := PEqualNP.Outside.L_lib_3162.even_permOf (PEqualNP.Outside.L_lib_3162.idxOf u)
          have hv := PEqualNP.Outside.L_lib_3162.even_permOf (PEqualNP.Outside.L_lib_3162.idxOf v)
          rw [PEqualNP.Outside.L_lib_3162.permOf_idxOf] at hu hv
          have hiff := hu.symm.trans (hev.trans hv)
          cases h1 : PEqualNP.Outside.L_lib_3162.evenB (PEqualNP.Outside.L_lib_3162.idxOf u) <;>
            cases h2 : PEqualNP.Outside.L_lib_3162.evenB (PEqualNP.Outside.L_lib_3162.idxOf v) <;>
            simp_all
        · intro k
          let g := PEqualNP.Outside.L_lib_3162.permOf k
          have hp2 := PEqualNP.Outside.L_lib_3162.path2_iff_mask A B 1 g.symm
          have hrel : (1 : Equiv.Perm (Fin 3)).trans g.symm.symm = g := by ext x; simp
          rw [hrel, PEqualNP.Outside.L_lib_3162.idxOf_permOf] at hp2
          rw [← hp2]
          have hDtrue : ∀ a b : Fin 3, D a b = true → (1 : Equiv.Perm (Fin 3)) a ≠ g.symm b :=
            fun a b hab => absurd ⟨a, b, hab⟩ hD
          have hg := hDAB g
          have hiff : (∃ d : Equiv.Perm (Fin 3),
              PEqualNP.Outside.L_lib_3162.linkD A 1 d ∧
              PEqualNP.Outside.L_lib_3162.linkD B d g.symm) ↔ (g ≠ u ∧ g ≠ v) := by
            constructor
            · intro h; exact hg.mpr ⟨hDtrue, h⟩
            · intro h; exact (hg.mp h).2
          rw [hiff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun he => h1 (by dsimp [g]; rw [he, PEqualNP.Outside.L_lib_3162.permOf_idxOf]),
                   fun he => h2 (by dsimp [g]; rw [he, PEqualNP.Outside.L_lib_3162.permOf_idxOf])⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun he => h1 (by dsimp [g] at he; rw [← PEqualNP.Outside.L_lib_3162.idxOf_permOf k, he]),
                   fun he => h2 (by dsimp [g] at he; rw [← PEqualNP.Outside.L_lib_3162.idxOf_permOf k, he])⟩
      rw [hnon] at hexc
      exact absurd hexc (by decide)
