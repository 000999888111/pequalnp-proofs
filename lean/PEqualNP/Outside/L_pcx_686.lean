import PEqualNP.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Card

namespace PEqualNP.Outside.L_pcx_686

namespace Caching
abbrev K := ZMod 3
abbrev W (t : ℕ) := Fin t → K

noncomputable def words {t : ℕ} (U : Submodule K (W t)) : Finset (W t) := by
  classical
  exact Finset.univ.filter fun x => x ∈ U

lemma word_count {t : ℕ} (U : Submodule K (W t)) :
    (words U).card = 3 ^ Module.finrank K U := by
  classical
  let e : {x // x ∈ words U} ≃ U :=
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  simpa using Module.natCard_eq_pow_finrank (K := K) (V := U)

noncomputable def rank {t : ℕ} (U : Submodule K (W t)) : ℕ :=
  Module.finrank K (W t ⧸ U)

lemma rank_eq {t : ℕ} (U : Submodule K (W t)) :
    Nat.log 3 (3 ^ t / (words U).card) = rank U := by
  have total : rank U + Module.finrank K U = t := by
    simpa [rank, Module.finrank_fintype_fun_eq_card] using U.finrank_quotient_add_finrank
  have top : 3 ^ t = 3 ^ rank U * 3 ^ Module.finrank K U :=
    (congrArg (fun n : ℕ => 3 ^ n) total).symm.trans (Nat.pow_add ..)
  rw [word_count, top, Nat.mul_comm,
    Nat.mul_div_cancel_left _ (by positivity), Nat.log_pow (by decide)]

lemma rank_le {t : ℕ} (U : Submodule K (W t)) : rank U ≤ t := by
  have total : rank U + Module.finrank K U = t := by
    simpa [rank, Module.finrank_fintype_fun_eq_card] using U.finrank_quotient_add_finrank
  omega

noncomputable def syndrome {t : ℕ} (U : Submodule K (W t)) :
    W t →ₗ[K] (Fin (rank U) → K) :=
  (Module.finBasis K (W t ⧸ U)).equivFun.toLinearMap.comp U.mkQ

lemma syndrome_eq_zero {t : ℕ} (U : Submodule K (W t)) (x : W t) :
    syndrome U x = 0 ↔ x ∈ U := by
  change (Module.finBasis K (W t ⧸ U)).equivFun (U.mkQ x) = 0 ↔ x ∈ U
  let e := (Module.finBasis K (W t ⧸ U)).equivFun
  change e (U.mkQ x) = 0 ↔ x ∈ U
  rw [← map_zero e, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

lemma permutation_affine (p : Equiv.Perm K) :
    ∃ a c : K, a ≠ 0 ∧ ∀ x, p x = a * x + c := by
  let c := p 0
  let a := p 1 - p 0
  refine ⟨a,c,?_,?_⟩
  · intro h
    exact (show (1 : K) ≠ 0 by decide) (p.injective (sub_eq_zero.mp h))
  · have a0 : p 0 = a * 0 + c := by simp [c]
    have a1 : p 1 = a * 1 + c := by simp [a,c]
    intro x
    have cases3 : x = 0 ∨ x = 1 ∨ x = 2 := by
      exact (by decide +kernel : ∀ y : K, y = 0 ∨ y = 1 ∨ y = 2) x
    rcases cases3 with eq | eq | eq
    · simpa [eq] using a0
    · simpa [eq] using a1
    · subst x
      have distinct0 : p 2 ≠ p 0 := fun h => (by decide : (2 : K) ≠ 0) (p.injective h)
      have distinct1 : p 2 ≠ p 1 := fun h => (by decide : (2 : K) ≠ 1) (p.injective h)
      exact (by decide +kernel : ∀ u v w : K, u ≠ v → w ≠ u → w ≠ v → w = (v-u)*2+u)
        (p 0) (p 1) (p 2) (fun h => (by decide : (0 : K) ≠ 1) (p.injective h)) distinct0 distinct1

lemma affine_syndrome {t : ℕ} {U : Submodule K (W t)}
    (hones : (fun _ => (1 : K)) ∈ U) (x : W t) (a c : K) :
    syndrome U (fun i => a * x i + c) = a • syndrome U x := by
  have eq : (fun i => a * x i + c) = a • x + c • (fun _ => (1 : K)) := by
    funext i
    simp
  rw [eq, map_add, map_smul, map_smul, (syndrome_eq_zero U _).2 hones, smul_zero, add_zero]

def tests (B r : ℕ) := min (B / 6) (r + 1)
def equations (q r : ℕ) := 8 + 4 * (r / q)

lemma tests_pos {B r : ℕ} (hB : 6 ≤ B) : 0 < tests B r := by
  unfold tests
  omega

lemma scale_bounds {B r : ℕ} (hB : 6 ≤ B) :
    0 < 6 * tests B r ∧ 6 * tests B r ≤ B ∧ 6 * tests B r ≤ 6 * (r+1) := by
  have pos := tests_pos (r:=r) hB
  unfold tests at *
  omega



lemma three_mul_le_pow (b : ℕ) (hb : 0 < b) : 3*b ≤ 3^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases bz : b = 0
    · simp [bz]
    · have h := ih (by omega)
      rw [pow_succ]
      omega

lemma block_product {t b r : ℕ} (hb : 0 < b) (h : 3^b ≤ 3*(r+1)) (hr : r ≤ t) :
    b * (t / b + 1) ≤ 2 * (t+1) := by
  have h₁ := three_mul_le_pow b hb
  have h₂ := Nat.mul_div_le t b
  rw [Nat.mul_add,Nat.mul_one]
  omega


lemma count_bounds {q z : ℕ} (h : z ≤ q/4) :
    6*q ≤ 6*(q+z) ∧ 4*(6*(q+z)) ≤ 5*(6*q) := by omega

end Caching

namespace CachingBlockMath

open Caching BigOperators
abbrev K := ZMod 3

def depth (B r : ℕ) := Nat.log 3 (Caching.tests B r)
def testCount (B r : ℕ) := 3 ^ depth B r

lemma testCount_pos (B r : ℕ) : 0 < testCount B r := by unfold testCount; positivity

lemma testCount_le {B r : ℕ} (B6 : 6 ≤ B) : testCount B r ≤ Caching.tests B r :=
  Nat.pow_log_le_self _ (Nat.ne_of_gt (Caching.tests_pos B6))

lemma tests_lt_three (B r : ℕ) : Caching.tests B r < 3 * testCount B r := by
  have h := Nat.lt_pow_succ_log_self (b:=3) (by decide) (Caching.tests B r)
  simpa [testCount, depth, pow_succ, Nat.mul_comm] using h

lemma new_scale {B r : ℕ} (B6 : 6 ≤ B) :
    0 < 6*testCount B r ∧ 6*testCount B r ≤ B ∧ 6*testCount B r ≤ 6*(r+1) := by
  have p := testCount_pos B r
  have q := testCount_le (r:=r) B6
  have h := Caching.scale_bounds (r:=r) B6
  omega

lemma new_total {B r : ℕ} (B6 : 6 ≤ B) :
    testCount B r * Caching.equations (testCount B r) r ≤ 12*(r+1) := by
  let q := testCount B r
  have hq : q ≤ r+1 := (testCount_le B6).trans (min_le_right _ _)
  have hdiv := Nat.mul_div_le r q
  change q*(8+4*(r/q)) ≤ _
  rw [Nat.mul_add, Nat.mul_left_comm q 4]
  omega

lemma new_width {B r : ℕ} (B6 : 6 ≤ B) :
    Caching.equations (testCount B r) r ≤ 152 + 144*(r/B) := by
  let q := testCount B r
  have upper := tests_lt_three B r
  change min (B/6) (r+1) < 3*q at upper
  by_cases h : B/6 ≤ r+1
  · rw [min_eq_left h] at upper
    have bq : B ≤ 36*q := by omega
    have hr : r < B*(r/B+1) := by
      have rem := Nat.mod_lt r (by omega : 0 < B)
      have div := Nat.mod_add_div r B
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hq : r/q < 36*(r/B+1) := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.mul_assoc, Nat.mul_comm q 36]
      exact hr.trans_le (Nat.mul_le_mul_right _ bq)
    change 8+4*(r/q) ≤ _
    omega
  · rw [min_eq_right (by omega)] at upper
    have hq : r / q < 3 := Nat.div_lt_of_lt_mul (by omega)
    change 8+4*(r/q) ≤ _
    omega

lemma depth_bound {B r : ℕ} : depth B r ≤ Nat.log 3 (r+1) :=
  Nat.log_mono_right (min_le_right _ _)

abbrev Prefixes (b : ℕ) := Σ l : Fin (b+1), Fin l.val → K

lemma prefix_count (b : ℕ) :
    Fintype.card (Prefixes b) ≤ 2 * 3^b := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [pow_succ]
    omega


def blockCount (t b : ℕ) := t/b+1

def atPin {t b : ℕ} (ij : Fin (blockCount t b) × Fin b) : Option (Fin t) :=
  if h : ij.1.val*b+ij.2.val < t then some ⟨_,h⟩ else none

def locate {t b : ℕ} (hb : 0 < b) (i : Fin t) : Fin (blockCount t b) × Fin b :=
  (⟨i.val/b,by
      unfold blockCount
      have le := Nat.div_le_div_right (c:=b) i.isLt.le
      omega⟩, ⟨i.val % b,Nat.mod_lt _ hb⟩)

lemma at_locate {t b : ℕ} (hb : 0 < b) (i : Fin t) : atPin (locate hb i) = some i := by
  have place := Nat.div_add_mod' i.val b
  unfold atPin
  change (if h : (i.val/b)*b+i.val % b < t then some (⟨_,h⟩ : Fin t) else none) = _
  have ht : (i.val/b)*b+i.val % b < t := by rw [place]; exact i.isLt
  rw [dif_pos ht]
  exact congrArg some (Fin.ext place)

lemma locate_at {t b : ℕ} (hb : 0 < b) (p : Fin (blockCount t b) × Fin b) (i : Fin t)
    (h : atPin p = some i) : locate hb i = p := by
  unfold atPin at h
  split at h
  · have eq := congrArg Fin.val (Option.some.inj h)
    dsimp only at eq
    apply Prod.ext
    · apply Fin.ext
      change i.val / b = p.1.val
      rw [← eq, Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · apply Fin.ext
      change i.val % b = p.2.val
      rw [← eq, Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  · contradiction


lemma sum_blocks {t b : ℕ} (hb : 0 < b) (f : Fin t → K) :
    (∑ i : Fin (blockCount t b), ∑ j : Fin b, ((atPin (i,j)).map f).getD 0) =
      ∑ i : Fin t, f i := by
  let eval : Fin (blockCount t b) × Fin b → K := fun p => ((atPin p).map f).getD 0
  change (∑ i : Fin (blockCount t b), ∑ j : Fin b, eval (i,j)) = _
  rw [← Fintype.sum_prod_type eval]
  let real := Finset.univ.filter (fun p : Fin (blockCount t b) × Fin b => (atPin p).isSome)
  have removePad : (∑ p, eval p) = ∑ p ∈ real, eval p := by
    unfold real
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    cases h : atPin p <;> simp [eval,h]
  rw [removePad]
  symm
  apply Finset.sum_bij (fun i _ => locate hb i)
  · intro i _
    simp [real,at_locate hb i]
  · intro i hi j hj eq
    have e := congrArg atPin eq
    exact Option.some.inj (by simpa only [at_locate] using e)
  · intro a ha
    have filled : (atPin a).isSome := (Finset.mem_filter.mp ha).2
    cases h : atPin a with
    | none => simp [h] at filled
    | some i => exact ⟨i,Finset.mem_univ _,locate_at hb a i h⟩
  · intro a ha
    simp [eval,at_locate hb a]

end CachingBlockMath

namespace CachingGadget

private def vec {m : ℕ} (A : Finset (Fin m)) (a b : Fin 3) : Fin m → Fin 3 :=
  fun s => if s ∈ A then a else b

private lemma fin3_ne_pair (a b c y : Fin 3) :
    a ≠ b → c ≠ a → c ≠ b → y ≠ c → y = a ∨ y = b := by
  revert a b c y; decide

private lemma fin3_exists_third (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide


private lemma vec_range {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    (A : Finset (Fin m)) {a b : Fin 3} (hab : a ≠ b) :
    f (vec A a b) = a ∨ f (vec A a b) = b := by
  rcases fin3_exists_third a b with ⟨c, hca, hcb⟩
  have hne : ∀ s, vec A a b s ≠ c := by
    intro s; simp only [vec]; split_ifs <;> [exact hca.symm; exact hcb.symm]
  have hfc : f (vec A a b) ≠ c := by
    have h := hadj (vec A a b) (fun _ => c) hne
    rwa [hdiag c] at h
  exact fin3_ne_pair a b c (f (vec A a b)) hab hca hcb hfc

private lemma uab_mono_cycle {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {A B : Finset (Fin m)} (hsub : A ⊆ B)
    (hA : f (vec A a b) = a) : f (vec B c a) = c := by
  have hne : ∀ s, vec A a b s ≠ vec B c a s := by
    intro s
    simp only [vec]
    by_cases hsA : s ∈ A
    · simp [hsA, hsub hsA, hac]
    · by_cases hsB : s ∈ B
      · simp [hsA, hsB, hbc]
      · simp [hsA, hsB, hab.symm]
  have hneq : f (vec A a b) ≠ f (vec B c a) := hadj _ _ hne
  rw [hA] at hneq
  rcases vec_range hadj hdiag B hac.symm with h1 | h2
  · exact h1
  · exact absurd h2.symm hneq

private lemma uab_compl {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b : Fin 3} (hab : a ≠ b) (A : Finset (Fin m)) :
    f (vec Aᶜ a b) = a ↔ f (vec A a b) ≠ a := by
  have heq : vec Aᶜ a b = vec A b a := by ext s; simp [vec]
  rw [heq]
  have hne : ∀ s, vec A a b s ≠ vec A b a s := by
    intro s; simp only [vec]; split_ifs <;> [exact hab; exact hab.symm]
  have hneq : f (vec A a b) ≠ f (vec A b a) := hadj _ _ hne
  rcases vec_range hadj hdiag A hab with h1 | h2 <;>
    rcases vec_range hadj hdiag A hab.symm with h3 | h4
  · simp [h1, h3, hab.symm]
  · exact absurd (h1.trans h4.symm) hneq
  · exact absurd (h2.trans h3.symm) hneq
  · simp [h2, h4, hab.symm]

private lemma uab_swap_iff {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b : Fin 3} (hab : a ≠ b) (A : Finset (Fin m)) :
    f (vec A b a) = b ↔ f (vec A a b) = a := by
  have hne : ∀ s, vec A a b s ≠ vec A b a s := by
    intro s; simp only [vec]; split_ifs <;> [exact hab; exact hab.symm]
  have hneq : f (vec A a b) ≠ f (vec A b a) := hadj _ _ hne
  rcases vec_range hadj hdiag A hab with ha | hb <;>
    rcases vec_range hadj hdiag A hab.symm with hb2 | ha2
  · exact ⟨fun _ => ha, fun _ => hb2⟩
  · exact absurd (ha.trans ha2.symm) hneq
  · exact absurd (hb.trans hb2.symm) hneq
  · exact ⟨fun h => absurd (ha2.symm.trans h) hab, fun h => absurd (hb.symm.trans h) hab.symm⟩

private lemma triangle_pow_unique_proj {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j) :
    ∃! s : Fin m, ∀ u, f u = u s := by
  let U : Finset (Fin m) → Prop := fun A => f (vec A 0 1) = 0
  have hU_02 : ∀ A, f (vec A 0 2) = 0 ↔ U A := by
    intro A
    have h1 := uab_swap_iff hadj hdiag (by decide : (2 : Fin 3) ≠ 0) A
    rw [h1]
    constructor
    · intro h
      have h2 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h
      exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h2
    · intro h
      exact uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) h
  have hU_12 : ∀ A, U A → f (vec A 1 2) = 1 := by
    intro A hA
    have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) hA
    exact uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
  have hU_all : ∀ a b : Fin 3, a ≠ b → ∀ A, U A → f (vec A a b) = a := by
    intro a b hab A hA
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hA
    · exact (hU_02 A).mpr hA
    · exact (uab_swap_iff hadj hdiag (by decide : (0 : Fin 3) ≠ 1) A).mpr hA
    · exact absurd rfl hab
    · exact hU_12 A hA
    · exact uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) hA
    · exact (uab_swap_iff hadj hdiag (by decide : (1 : Fin 3) ≠ 2) A).mpr (hU_12 A hA)
    · exact absurd rfl hab
  have hU_empty : ¬ U ∅ := by
    have h : vec (∅ : Finset (Fin m)) 0 1 = fun _ => 1 := by ext s; simp [vec]
    dsimp [U]; rw [h, hdiag 1]; decide
  have hU_univ : U Finset.univ := by
    have h : vec (Finset.univ : Finset (Fin m)) 0 1 = fun _ => 0 := by ext s; simp [vec]
    dsimp [U]; rw [h, hdiag 0]
  have hU_compl : ∀ A, U Aᶜ ↔ ¬ U A := fun A => uab_compl hadj hdiag (by decide) A
  have hU_inter : ∀ A B, U A → U B → U (A ∩ B) := by
    intro A B hA hB
    let p : Fin m → Fin 3 := fun s => if s ∉ A then 0 else if s ∉ B then 1 else 2
    have hpA : ∀ s, p s ≠ vec A 0 1 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have hpB : ∀ s, p s ≠ vec B 1 2 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have hpAB : ∀ s, p s ≠ vec (A ∩ B) 0 2 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have fp0 : f p ≠ 0 := by
      have h := hadj p (vec A 0 1) hpA
      rwa [show f (vec A 0 1) = 0 from hA] at h
    have fp1 : f p ≠ 1 := by
      have h := hadj p (vec B 1 2) hpB
      rwa [hU_12 B hB] at h
    have fp2 : f p = 2 := by
      generalize f p = y at fp0 fp1
      fin_cases y <;> simp_all
    have hneq : f (vec (A ∩ B) 0 2) ≠ 2 := by
      have h := hadj (vec (A ∩ B) 0 2) p (fun s => (hpAB s).symm)
      rwa [fp2] at h
    rcases vec_range hadj hdiag (A ∩ B) (by decide : (0 : Fin 3) ≠ 2) with h0 | h2
    · exact (hU_02 (A ∩ B)).mp h0
    · exact absurd h2 hneq
  have hex_s : ∃ s : Fin m, U {s} := by
    by_contra hnone
    push Not at hnone
    have hcomp : ∀ T : Finset (Fin m), U (Finset.univ \ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using hU_univ
      | @insert a T ha ih =>
        have heq : Finset.univ \ insert a T = (Finset.univ \ T) ∩ ({a} : Finset (Fin m))ᶜ := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
          tauto
        rw [heq]
        exact hU_inter _ _ ih ((hU_compl {a}).mpr (hnone a))
    have hbad := hcomp Finset.univ
    rw [Finset.sdiff_self] at hbad
    exact hU_empty hbad
  rcases hex_s with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · intro u
    let c := u s
    let A := Finset.univ.filter (fun i => u i = c)
    have hsA : {s} ⊆ A := by
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [A, c]
    have hUA : U A := by
      have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hsA hs
      have h3 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
      exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h3
    have hne : ∀ a : Fin 3, a ≠ c → f u ≠ a := by
      intro a hac
      have hadj_ua : ∀ i, u i ≠ vec A a c i := by
        intro i
        simp only [vec, A, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · rw [h]; exact hac.symm
        · exact h
      have h := hadj u (vec A a c) hadj_ua
      rwa [hU_all a c hac A hUA] at h
    by_contra hne_c
    exact hne (f u) hne_c rfl
  · intro s' hs'
    by_contra hne_s
    let u : Fin m → Fin 3 := fun i => if i = s then 0 else 1
    have hu1 : f u = 0 := by
      have hne : ∀ a : Fin 3, a ≠ 0 → f u ≠ a := by
        intro a ha
        let A := Finset.univ.filter (fun i => u i = (0 : Fin 3))
        have hsA : {s} ⊆ A := by
          intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [A, u]
        have hUA : U A := by
          have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hsA hs
          have h3 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
          exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h3
        have hadj_ua : ∀ i, u i ≠ vec A a 0 i := by
          intro i; simp only [vec, A, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · rw [h]; exact ha.symm
          · exact h
        have h := hadj u (vec A a 0) hadj_ua
        rwa [hU_all a 0 ha A hUA] at h
      by_contra hne0
      exact hne (f u) hne0 rfl
    have hu2 : f u = 1 := by
      rw [hs' u]
      simp [u, hne_s]
    have h01 : (0 : Fin 3) = 1 := hu1.symm.trans hu2
    revert h01; decide

abbrev Color := Fin 3

def eqGadget (x y a b : Color) : Prop :=
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ 0 ∧ b ≠ 1

set_option maxRecDepth 20000 in
lemma eqGadget_exact : ∀ x y : Color,
    ((∃ a b, eqGadget x y a b) ↔ x = y) ∧
    (x = y → ∃! p : Color × Color, eqGadget x y p.1 p.2) := by
  unfold eqGadget ExistsUnique
  decide +kernel

lemma eqGadget_palette (palette : Equiv.Perm Color) (x y : Color) :
    ((∃ a b : Color, a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
        a ≠ palette 0 ∧ b ≠ palette 1) ↔ x = y) ∧
    (x = y → ∃! p : Color × Color,
      p.1 ≠ p.2 ∧ p.1 ≠ x ∧ p.1 ≠ y ∧ p.2 ≠ x ∧ p.2 ≠ y ∧
        p.1 ≠ palette 0 ∧ p.2 ≠ palette 1) := by
  let Q := fun a b : Color =>
    a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ palette 0 ∧ b ≠ palette 1
  have transfer (a b : Color) : Q a b ↔ eqGadget (palette.symm x) (palette.symm y) (palette.symm a) (palette.symm b) := by
    simp only [Q, eqGadget, Ne, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
  have all := eqGadget_exact (palette.symm x) (palette.symm y)
  change ((∃ a b, Q a b) ↔ x = y) ∧ (x = y → ∃! p : Color × Color, Q p.1 p.2)
  constructor
  · constructor
    · rintro ⟨a,b,h⟩
      exact palette.symm.injective (all.1.mp ⟨_,_,(transfer a b).1 h⟩)
    · intro eq
      obtain ⟨a,b,h⟩ := all.1.mpr (congrArg palette.symm eq)
      exact ⟨palette a,palette b,(transfer _ _).2 (by simpa using h)⟩
  · intro same
    obtain ⟨⟨a,b⟩,h,only⟩ := all.2 (congrArg palette.symm same)
    refine ⟨(palette a,palette b),(transfer _ _).2 (by simpa using h),?_⟩
    intro ⟨r,s⟩ haveQ
    have equality := only (palette.symm r,palette.symm s) ((transfer r s).1 haveQ)
    exact Prod.ext (by simpa using congrArg (fun z => palette z.1) equality)
      (by simpa using congrArg (fun z => palette z.2) equality)

lemma palette_preserved (old : Equiv.Perm Color) (new : Color → Color)
    (h : ∀ i j, i ≠ j → new i ≠ old j) : new = old := by
  funext i
  have eq : old.symm (new i) = i := by
    by_contra wrong
    exact h i (old.symm (new i)) (Ne.symm wrong) (old.apply_symm_apply _).symm
  simpa using congrArg old eq

def rowPort {k m : ℕ} (rows : Fin m → (Fin k → Color)) (pos : Fin k) : Fin m → Color :=
  fun j => rows j pos

def relationColor {k m : ℕ} (rows : Fin m → (Fin k → Color))
    (palette : Equiv.Perm Color) (values : Fin k → Color)
    (f : (Fin m → Color) → Color) : Prop :=
  (∀ a b, (∀ j, a j ≠ b j) → f a ≠ f b) ∧
  (∀ c, f (fun _ => c) = palette c) ∧
  ∀ i, f (rowPort rows i) = values i

lemma relationColor_projection {k m : ℕ} {rows : Fin m → (Fin k → Color)}
    {palette : Equiv.Perm Color} {values : Fin k → Color} {f : (Fin m → Color) → Color}
    (valid : relationColor rows palette values f) :
    ∃ j, (∀ a, f a = palette (a j)) ∧ ∀ i, values i = palette (rows j i) := by
  let normalized := fun a => palette.symm (f a)
  have edge : ∀ a b, (∀ j, a j ≠ b j) → normalized a ≠ normalized b := by
    intro a b pointwise eq
    exact valid.1 a b pointwise (palette.symm.injective eq)
  have diagonal : ∀ c, normalized (fun _ => c) = c := by
    intro c
    simp [normalized,valid.2.1 c]
  obtain ⟨j,proj,_⟩ := triangle_pow_unique_proj edge diagonal
  have all (a) : f a = palette (a j) := by
    simpa [normalized] using congrArg palette (proj a)
  exact ⟨j,all,fun i => (valid.2.2 i).symm.trans (all (rowPort rows i))⟩

lemma relationColor_exact {k m : ℕ} (rows : Fin m → (Fin k → Color)) (inj : Function.Injective rows)
    (palette : Equiv.Perm Color) (values : Fin k → Color) :
    ((∃ f, relationColor rows palette values f) ↔ ∃ j, ∀ i, values i = palette (rows j i)) ∧
    (∀ f g, relationColor rows palette values f → relationColor rows palette values g → f = g) := by
  constructor
  · constructor
    · rintro ⟨f,ok⟩
      obtain ⟨j,_,yes⟩ := relationColor_projection ok
      exact ⟨j,yes⟩
    · rintro ⟨j,yes⟩
      refine ⟨fun u => palette (u j),fun a b nab e => nab j (palette.injective e),fun c => rfl,?_⟩
      exact fun i => (yes i).symm
  · intro f g hf hg
    obtain ⟨i,fi,vi⟩ := relationColor_projection hf
    obtain ⟨j,gj,vj⟩ := relationColor_projection hg
    have same : i = j := inj (funext fun k => palette.injective ((vi k).symm.trans (vj k)))
    subst j
    funext u
    exact (fi u).trans (gj u).symm

end CachingGadget

namespace CachingLocal

open CachingGadget

abbrev Aux (k m : ℕ) := Fin 3 ⊕ ((Fin m → Color) ⊕ ((Fin k ⊕ Fin 3) × Bool))
abbrev Node (k m : ℕ) := Fin k ⊕ Aux k m

variable {k m : ℕ} (rows : Fin m → Fin k → Color)

def paletteV (c : Color) : Node k m := .inr (.inl c)
def tensorV (f : Fin m → Color) : Node k m := .inr (.inr (.inl f))
def equalV (p : Fin k ⊕ Fin 3) (b : Bool) : Node k m := .inr (.inr (.inr (p,b)))
def endA (p : Fin k ⊕ Fin 3) : Node k m := p.elim Sum.inl paletteV
def endB (p : Fin k ⊕ Fin 3) : Node k m := p.elim (tensorV ∘ rowPort rows) (fun c => tensorV (fun _ => c))

inductive RawEdge : Node k m → Node k m → Prop where
  | palette (a b : Color) (neq : a ≠ b) : RawEdge (paletteV a) (paletteV b)
  | tensor (a b : Fin m → Color) (neq : ∀ i, a i ≠ b i) (positive : 0 < m) :
      RawEdge (tensorV a) (tensorV b)
  | between (p : Fin k ⊕ Fin 3) : RawEdge (equalV p false) (equalV p true)
  | toA (p : Fin k ⊕ Fin 3) (bit : Bool) : RawEdge (equalV p bit) (endA p)
  | toB (p : Fin k ⊕ Fin 3) (bit : Bool) : RawEdge (equalV p bit) (endB rows p)
  | zero (p : Fin k ⊕ Fin 3) : RawEdge (equalV p false) (paletteV 0)
  | one (p : Fin k ⊕ Fin 3) : RawEdge (equalV p true) (paletteV 1)

lemma raw_ne {a b : Node k m} (edge : RawEdge rows a b) : a ≠ b := by
  cases edge with
  | palette a b distinct => simpa [paletteV] using distinct
  | tensor a b distinct pos =>
    intro eq
    have same := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq))
    exact distinct ⟨0,pos⟩ (congrFun same _)
  | between p => simp [equalV]
  | toA p b => cases p <;> simp [endA,equalV,paletteV]
  | toB p b => cases p <;> simp [endB,equalV,tensorV,Function.comp_def]
  | zero p => simp [equalV,paletteV]
  | one p => simp [equalV,paletteV]

def graph : SimpleGraph (Node k m) where
  Adj := fun a b => RawEdge rows a b ∨ RawEdge rows b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => h.elim (fun h => raw_ne rows h rfl)
    (fun h => raw_ne rows h rfl)⟩

def Proper {V : Type} (G : SimpleGraph V) (c : V → Color) : Prop :=
  ∀ v u, G.Adj v u → c v ≠ c u

lemma proper_of_raw {c : Node k m → Color}
    (h : ∀ v u, RawEdge rows v u → c v ≠ c u) : Proper (graph rows) c :=
  fun _ _ e => e.elim (h _ _) (fun hb => (h _ _ hb).symm)

def Combo (palette : Equiv.Perm Color) (ports : Fin k → Color)
    (tensor : (Fin m → Color) → Color)
    (eqc : (Fin k ⊕ Fin 3) → Bool → Color) : Node k m → Color
  | .inl p => ports p
  | .inr (.inl p) => palette p
  | .inr (.inr (.inl u)) => tensor u
  | .inr (.inr (.inr (p,b))) => eqc p b

def eqPins (palette : Equiv.Perm Color) (x y a b : Color) : Prop :=
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ palette 0 ∧ b ≠ palette 1

lemma eqPins_exact (palette : Equiv.Perm Color) (x y : Color) :
    ((∃ a b, eqPins palette x y a b) ↔ x = y) ∧
    (x = y → ∃! p : Color × Color, eqPins palette x y p.1 p.2) :=
  eqGadget_palette palette x y

lemma equality_ports (c : Node k m → Color) (palette : Equiv.Perm Color)
    (h : Proper (graph rows) c) (hp : ∀ u, c (paletteV u) = palette u) (a : Fin k ⊕ Fin 3) :
    eqPins palette (c (endA a)) (c (endB rows a))
      (c (equalV a false)) (c (equalV a true)) := by
  have rd : ∀ v u, RawEdge rows v u → c v ≠ c u := fun _ _ edge => h _ _ (Or.inl edge)
  refine ⟨rd _ _ (.between a),rd _ _ (.toA a false),rd _ _ (.toB a false),
    rd _ _ (.toA a true),rd _ _ (.toB a true),?_,?_⟩
  · simpa only [hp 0] using rd _ _ (.zero a)
  · simpa only [hp 1] using rd _ _ (.one a)

lemma coloring_projects (pos : 0 < m) (c : Node k m → Color)
    (palette : Equiv.Perm Color) (ok : Proper (graph rows) c)
    (pal : ∀ u, c (paletteV u) = palette u) :
    relationColor rows palette (c ∘ Sum.inl) (c ∘ tensorV) := by
  have coincide (p : Fin k ⊕ Fin 3) : c (endA p) = c (endB rows p) := by
    exact (eqPins_exact palette _ _).1.mp ⟨_,_,equality_ports rows c palette ok pal p⟩
  refine ⟨fun a b e => ok _ _ (Or.inl (.tensor a b e pos)),?_,?_⟩
  · intro u
    exact (coincide (.inr u)).symm.trans (pal u)
  · intro i
    exact (coincide (.inl i)).symm

lemma coloring_ext (pos : 0 < m) (injective : Function.Injective rows) (c g : Node k m → Color)
    (palette : Equiv.Perm Color) (ok : Proper (graph rows) c) (ok' : Proper (graph rows) g)
    (pal : ∀ u, c (paletteV u) = palette u) (pal' : ∀ u, g (paletteV u) = palette u)
    (ports : ∀ i, c (.inl i) = g (.inl i)) : c = g := by
  have p := coloring_projects rows pos c palette ok pal
  have q := coloring_projects rows pos g palette ok' pal'
  have eq : c ∘ Sum.inl = g ∘ Sum.inl := funext ports
  rw [← eq] at q
  have tensors := (relationColor_exact rows injective palette _).2 _ _ p q
  funext v
  rcases v with i | a | u | ⟨j,b⟩
  · exact ports i
  · exact (pal a).trans (pal' a).symm
  · exact congrFun tensors u
  · have sameA : c (endA j) = g (endA j) := by
      rcases j with j | j
      · exact ports j
      · exact (pal j).trans (pal' j).symm
    have sameB : c (endB rows j) = g (endB rows j) := by
      rcases j with j | j
      · exact congrFun tensors (rowPort rows j)
      · exact congrFun tensors (fun _ => j)
    have first := equality_ports rows c palette ok pal j
    have second := equality_ports rows g palette ok' pal' j
    rw [← sameA, ← sameB] at second
    have e := (eqPins_exact palette _ _).1.mp ⟨_,_,first⟩
    obtain ⟨center,prop,only⟩ := (eqPins_exact palette _ _).2 e
    have same := (only (c (equalV j false),c (equalV j true)) first).trans
      (only (g (equalV j false),g (equalV j true)) second).symm
    cases b
    · exact congrArg Prod.fst same
    · exact congrArg Prod.snd same

lemma coloring_exists (palette : Equiv.Perm Color) (ports : Fin k → Color) (j : Fin m)
    (matchRow : ∀ k, ports k = palette (rows j k)) :
    ∃ c : Node k m → Color, Proper (graph rows) c ∧
      (∀ a, c (paletteV a) = palette a) ∧ (∀ k, c (.inl k) = ports k) := by
  classical
  let initial := Combo palette ports (fun u => palette (u j)) (fun _ _ => 0)
  have endpoints (p : Fin k ⊕ Fin 3) :
      initial (endA p) = initial (endB rows p) := by
    rcases p with p | p
    · exact matchRow p
    · rfl
  have col (p : Fin k ⊕ Fin 3) : ∃ pair : Color × Color,
      eqPins palette (initial (endA p)) (initial (endB rows p)) pair.1 pair.2 :=
    ((eqPins_exact palette _ _).2 (endpoints p)).exists
  choose pair good using col
  let c := Combo palette ports (fun u => palette (u j)) (fun a b =>
    if b then (pair a).2 else (pair a).1)
  have endA_eq (p : Fin k ⊕ Fin 3) : c (endA p) = initial (endA p) := by
    cases p <;> rfl
  have endB_eq (p : Fin k ⊕ Fin 3) : c (endB rows p) = initial (endB rows p) := by
    cases p <;> rfl
  have h (p : Fin k ⊕ Fin 3) :
    eqPins palette (c (endA p)) (c (endB rows p)) (c (equalV p false)) (c (equalV p true)) := by
    rw [endA_eq,endB_eq]
    exact good p
  refine ⟨c,proper_of_raw rows ?_,fun _ => rfl,fun _ => rfl⟩
  intro v u e
  cases e with
  | palette a b neq => exact fun eq => neq (palette.injective eq)
  | tensor a b neq pos => exact fun eq => neq j (palette.injective eq)
  | between a => exact (h a).1
  | toA a b => cases b; exact (h a).2.1; exact (h a).2.2.2.1
  | toB a b => cases b; exact (h a).2.2.1; exact (h a).2.2.2.2.1
  | zero a => exact (h a).2.2.2.2.2.1
  | one a => exact (h a).2.2.2.2.2.2

lemma no_port_edge (i j : Fin k) : ¬ (graph rows).Adj (.inl i) (.inl j) := by
  intro h
  rcases h with h | h <;> cases h

lemma no_port_palette (i : Fin k) (u : Color) :
    ¬ (graph rows).Adj (.inl i) (paletteV u) := by
  intro h
  rcases h with h | h <;> cases h

end CachingLocal

namespace CachingUniform

open CachingGadget CachingLocal
abbrev FixedNode (k d : ℕ) := Fin k ⊕ Fin d

def auxBound (k : ℕ) := 3 + (3^(3^k)+(k+3)*2)

structure Model (k d : ℕ) (valid : (Fin k → Color) → Prop) where
  G : SimpleGraph (FixedNode k d)
  pal : Color ↪ Fin d
  palette_edges : ∀ a b, a ≠ b → G.Adj (.inr (pal a)) (.inr (pal b))
  ports_independent : ∀ a b : Fin k, ¬ G.Adj (.inl a) (.inl b)
  ports_palette : ∀ (a : Fin k) (u : Color), ¬ G.Adj (.inl a) (.inr (pal u))
  exists_color : ∀ (p : Equiv.Perm Color) (z : Fin k → Color),
    valid (p.symm ∘ z) ↔
      ∃ c : FixedNode k d → Color, Proper G c ∧
        (∀ u, c (.inr (pal u)) = p u) ∧ (∀ i, c (.inl i) = z i)
  unique_color : ∀ (p : Equiv.Perm Color) (f g : FixedNode k d → Color),
    Proper G f → Proper G g →
    (∀ u, f (.inr (pal u)) = p u) → (∀ u, g (.inr (pal u)) = p u) →
    (∀ i, f (.inl i) = g (.inl i)) → f = g

section
variable {k m d : ℕ}
variable (e : Aux k m ↪ Fin d)

def modelMap : Node k m ↪ FixedNode k d :=
  (Function.Embedding.refl (Fin k)).sumMap e

def modelPalette : Color ↪ Fin d :=
  (Function.Embedding.inl).trans e

inductive Padding : FixedNode k d → FixedNode k d → Prop
  | force (a : Fin d) (h : a ∉ Set.range e) (u : Color) (nz : u ≠ 0) :
      Padding (.inr a) (.inr (modelPalette e u))

lemma padding_ne {v u : FixedNode k d} (h : Padding e v u) : v ≠ u := by
  cases h with
  | force a outside u nz =>
    intro eq
    exact outside ⟨.inl u,(Sum.inr.inj eq).symm⟩

def paddingGraph : SimpleGraph (FixedNode k d) where
  Adj v u := Padding e v u ∨ Padding e u v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => padding_ne e h rfl)
    (fun h => padding_ne e h rfl)⟩

variable (rows : Fin m → Fin k → Color)

def padded : SimpleGraph (FixedNode k d) :=
  (graph rows).map (modelMap e) ⊔ paddingGraph e

lemma padded_extract {c : FixedNode k d → Color} (h : Proper (padded e rows) c) :
    Proper (graph rows) (c ∘ modelMap e) := by
  intro v u a
  exact h _ _ (Or.inl (SimpleGraph.map_adj_apply.mpr a))

lemma padding_val (p : Equiv.Perm Color) (c : FixedNode k d → Color)
    (hc : Proper (padded e rows) c) (pal : ∀ u, c (.inr (modelPalette e u)) = p u)
    (a : Fin d) (outside : a ∉ Set.range e) :
    c (.inr a) = p 0 := by
  apply p.symm.injective
  simp only [Equiv.symm_apply_apply]
  by_contra wrong
  let u := p.symm (c (.inr a))
  have x : (padded e rows).Adj (.inr a) (.inr (modelPalette e u)) :=
    Or.inr (Or.inl (.force a outside u wrong))
  exact hc _ _ x ((p.apply_symm_apply _).symm.trans (pal u).symm)

noncomputable def extend (c : Node k m → Color) (p : Equiv.Perm Color) :
    FixedNode k d → Color := by
  classical
  exact fun v => v.elim (fun i => c (.inl i)) (fun a =>
    if h : a ∈ Set.range e then c (.inr (Classical.choose h)) else p 0)

lemma extend_map (c : Node k m → Color) (p : Equiv.Perm Color) (v : Node k m) :
    extend e c p (modelMap e v) = c v := by
  cases v with
  | inl i => rfl
  | inr a =>
    have r : e a ∈ Set.range e := ⟨a,rfl⟩
    have ec : Classical.choose r = a := e.injective (Classical.choose_spec r)
    change (if h : e a ∈ Set.range e then c (.inr (Classical.choose h)) else p 0) = _
    rw [dif_pos r,ec]

lemma extend_outside (c : Node k m → Color) (p : Equiv.Perm Color) (a : Fin d)
    (h : a ∉ Set.range e) : extend e c p (.inr a) = p 0 := by
  exact dif_neg h

lemma extend_proper (c : Node k m → Color) (p : Equiv.Perm Color)
    (hc : Proper (graph rows) c) (pal : ∀ u, c (paletteV u) = p u) :
    Proper (padded e rows) (extend e c p) := by
  intro v u a
  rcases a with a | a
  · obtain ⟨v',u',edge,rfl,rfl⟩ := (SimpleGraph.map_adj (modelMap e) (graph rows) _ _).mp a
    simpa only [extend_map] using hc v' u' edge
  · have direction : ∀ {x y}, Padding e x y → extend e c p x ≠ extend e c p y := by
      intro x y q
      cases q with
      | force a h u nz =>
        rw [extend_outside e c p a h]
        have hpu : extend e c p (.inr (modelPalette e u)) = p u :=
          (extend_map e c p (paletteV u)).trans (pal u)
        rw [hpu]
        exact fun eq => nz (p.injective eq.symm)
    exact a.elim direction (fun q => (direction q).symm)

noncomputable def rowsModel (pos : 0 < m) (injective : Function.Injective rows) :
    Model k d (fun z => ∃ j, rows j = z) where
  G := padded e rows
  pal := modelPalette e
  palette_edges := by
    intro a b h
    change (padded e rows).Adj (modelMap e (paletteV a)) (modelMap e (paletteV b))
    exact Or.inl (SimpleGraph.map_adj_apply.mpr (Or.inl (RawEdge.palette a b h)))
  ports_independent := by
    intro a b adj
    rcases adj with localEdge | padding
    · exact no_port_edge rows a b (SimpleGraph.map_adj_apply.mp localEdge)
    · rcases padding with h | h <;> cases h
  ports_palette := by
    intro a b adj
    rcases adj with localEdge | padding
    · apply no_port_palette rows a b
      exact (SimpleGraph.map_adj_apply (f:=modelMap e)).mp localEdge
    · rcases padding with h | h <;> cases h
  exists_color := by
    intro p z
    constructor
    · rintro ⟨j,eq⟩
      have matchRow (i) : z i = p (rows j i) := by simp [eq]
      obtain ⟨c, hc, hp, hz⟩ := coloring_exists rows p z j matchRow
      exact ⟨extend e c p,extend_proper e rows c p hc hp,
        fun u => (extend_map e c p (paletteV u)).trans (hp u), hz⟩
    · rintro ⟨c,hc,hp,hz⟩
      have localColor := coloring_projects rows pos (c ∘ modelMap e) p
        (padded_extract e rows hc) hp
      obtain ⟨j,_,h⟩ := relationColor_projection localColor
      refine ⟨j,funext fun i => ?_⟩
      have h' : c (.inl i) = p (rows j i) := h i
      rw [hz i] at h'
      simpa using congrArg p.symm h'.symm
  unique_color := by
    intro p c g hc hg hp hq hz
    have eq := coloring_ext rows pos injective (c ∘ modelMap e) (g ∘ modelMap e) p
      (padded_extract e rows hc) (padded_extract e rows hg) hp hq hz
    funext v
    rcases v with i | a
    · exact hz i
    · by_cases mem : a ∈ Set.range e
      · obtain ⟨w,rfl⟩ := mem
        exact congrFun eq (.inr w)
      · exact (padding_val e rows p c hc hp a mem).trans (padding_val e rows p g hg hq a mem).symm

end

noncomputable def uniform (k : ℕ) (valid : (Fin k → Color) → Prop)
    (nonempty : ∃ z, valid z) : Model k (auxBound k) valid := by
  classical
  let list := Finset.univ.filter valid
  let m := list.card
  let rows (j : Fin m) := (list.equivFin.symm j).val
  have injective : Function.Injective rows := fun _ _ eq =>
    list.equivFin.symm.injective (Subtype.ext eq)
  have pos : 0 < m := by
    obtain ⟨z,hz⟩ := nonempty
    exact Finset.card_pos.mpr ⟨z,by simp [list,hz]⟩
  have cap : m ≤ 3^k := by
    have h := Finset.card_filter_le Finset.univ (p:=valid)
    simpa [m,list,Fintype.card_fun] using h
  have typ : Fintype.card (Aux k m) ≤ auxBound k := by
    rw [show Fintype.card (Aux k m) = 3 + (3^m + (k+3)*2) by
      simp [Aux,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun]]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) cap) _) _
  let e : Aux k m ↪ Fin (auxBound k) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb typ)
  have rel : (fun z => ∃ j, rows j = z) = valid := by
    funext z
    apply propext
    constructor
    · rintro ⟨j,rfl⟩
      exact (Finset.mem_filter.mp (list.equivFin.symm j).property).2
    · intro good
      let u : list := ⟨z,by simp [list,good]⟩
      exact ⟨list.equivFin u,congrArg Subtype.val (list.equivFin.symm_apply_apply u)⟩
  rw [← rel]
  exact rowsModel e rows pos injective

end CachingUniform

namespace CachingPointers

abbrev Pointer (w n k : ℕ) := Fin w ⊕ (Fin n × Fin k)

variable {w n k : ℕ}
variable (slots : Fin n → Fin k ↪ Fin w)

def birth : Pointer w n k → ℕ
  | .inl _ => 0
  | .inr (j, _) => j.val + 1

def owner : Pointer w n k → Fin w
  | .inl r => r
  | .inr (j, a) => slots j a

noncomputable def next (j : Fin n) (r : Fin w) (p : Pointer w n k) :
    Pointer w n k := by
  classical
  exact if h : ∃ a, slots j a = r then .inr (j, Classical.choose h) else p

lemma next_slot (j : Fin n) (a : Fin k) (p : Pointer w n k) :
    next slots j (slots j a) p = .inr (j, a) := by
  classical
  have h : ∃ a', slots j a' = slots j a := ⟨a, rfl⟩
  have eq : Classical.choose h = a :=
    (slots j).injective (Classical.choose_spec h)
  simp [next, h, eq]

lemma next_other (j : Fin n) (r : Fin w) (p : Pointer w n k)
    (h : ∀ a, slots j a ≠ r) :
    next slots j r p = p := by
  classical
  exact dif_neg (fun ⟨a,ha⟩ => h a ha)

noncomputable def current : ℕ → Fin w → Pointer w n k
  | 0, r => .inl r
  | j+1, r => if h : j < n then next slots ⟨j,h⟩ r (current j r) else current j r

lemma current_succ_slot (j : Fin n) (a : Fin k) :
    current slots (j.val+1) (slots j a) = .inr (j,a) := by
  rw [current, dif_pos j.isLt]
  exact next_slot slots j a _

lemma current_succ_cases (j : ℕ) (r : Fin w) :
    current slots (j+1) r = current slots j r ∨
    (∃ hj : j < n, ∃ a : Fin k, slots ⟨j,hj⟩ a = r ∧
      current slots (j+1) r = .inr (⟨j,hj⟩,a)) := by
  by_cases hj : j < n
  · by_cases h : ∃ a, slots ⟨j,hj⟩ a = r
    · obtain ⟨a, eq⟩ := h
      subst r
      exact Or.inr ⟨hj,a,rfl,current_succ_slot slots ⟨j,hj⟩ a⟩
    · exact Or.inl (by
        rw [current, dif_pos hj]
        exact next_other slots ⟨j,hj⟩ r _ (fun a eq => h ⟨a,eq⟩))
  · exact Or.inl (by rw [current, dif_neg hj])

lemma owner_current (j : ℕ) (r : Fin w) :
    owner slots (current slots j r) = r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain h | ⟨hj,a,ha,eq⟩ := current_succ_cases slots j r
    · exact (congrArg (owner slots) h).trans ih
    · exact (congrArg (owner slots) eq).trans ha

lemma birth_current (j : ℕ) (r : Fin w) :
    birth (current slots j r) ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain h | ⟨hj,a,ha,eq⟩ := current_succ_cases slots j r
    · rw [h]
      exact ih.trans (Nat.le_succ _)
    · rw [eq]
      rfl

lemma current_no_revival (i j : ℕ) (r : Fin w) (p : Pointer w n k)
    (hij : i ≤ j) (hp : birth p ≤ i) (later : current slots j r = p) :
    current slots i r = p := by
  induction hij with
  | refl => exact later
  | @step j hij ih =>
    obtain h | ⟨hj,a,ha,new⟩ := current_succ_cases slots j r
    · exact ih (h.symm.trans later)
    · have eq : p = .inr (⟨j,hj⟩,a) := later.symm.trans new
      rw [eq] at hp
      change j+1 ≤ i at hp
      exact False.elim (Nat.not_succ_le_self j (hp.trans hij))

noncomputable def usePort (j : Fin n × Fin k) : Pointer w n k :=
  current slots j.1.val (slots j.1 j.2)

lemma usePort_injective : Function.Injective (usePort slots) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  let r := slots i a
  have sameOwner : slots i a = slots j b := by
    calc
      slots i a = owner slots (usePort slots (i,a)) := (owner_current slots i.val _).symm
      _ = owner slots (usePort slots (j,b)) := congrArg (owner slots) h
      _ = slots j b := owner_current slots j.val _
  have sameTime : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exfalso
      have birthEarly := birth_current slots i.val r
      have same : current slots j.val r = current slots i.val r := by
        simpa [usePort, r, ← sameOwner] using h.symm
      have persists := current_no_revival slots (i.val+1) j.val r _ (by omega)
        (birthEarly.trans (Nat.le_succ _)) same
      have fresh := current_succ_slot slots i a
      change current slots (i.val+1) r = .inr (i,a) at fresh
      rw [← persists, fresh] at birthEarly
      change i.val+1 ≤ i.val at birthEarly
      omega
    · exact eq
    · exfalso
      have birthEarly := birth_current slots j.val r
      have same : current slots i.val r = current slots j.val r := by
        simpa [usePort, r, ← sameOwner] using h
      have persists := current_no_revival slots (j.val+1) i.val r _ (by omega)
        (birthEarly.trans (Nat.le_succ _)) same
      have fresh := current_succ_slot slots j b
      rw [← sameOwner] at fresh
      change current slots (j.val+1) r = .inr (j,b) at fresh
      rw [← persists, fresh] at birthEarly
      change j.val+1 ≤ j.val at birthEarly
      omega
  subst j
  rw [(slots i).injective sameOwner]


def live (j : ℕ) (p : Pointer w n k) : Prop := ∃ r, current slots j r = p

lemma live_interval {i j l : ℕ} {p : Pointer w n k}
    (hij : i ≤ j) (hjl : j ≤ l) (hi : live slots i p) (hl : live slots l p) :
    live slots j p := by
  obtain ⟨r,hr⟩ := hi
  obtain ⟨s,hs⟩ := hl
  have born := birth_current slots i r
  rw [hr] at born
  exact ⟨s, current_no_revival slots j l s p hjl (born.trans hij) hs⟩


end CachingPointers

namespace CachingFrames

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def incidence (support : I → Finset V) (v : V) : Finset I :=
  Finset.univ.filter fun i => v ∈ support i

lemma mem_incidence (support : I → Finset V) (v : V) (i : I) :
    i ∈ incidence support v ↔ v ∈ support i := by simp [incidence]

lemma two_frames (support : I → Finset V) (v : V)
    (i : I) (j : Option I)
    (h : ∀ l, v ∈ support l → l = i ∨ j = some l) :
    (incidence support v).card ≤ 2 := by
  let opts := j.toFinset
  have small : opts.card ≤ 1 := by
    cases j <;> simp [opts]
  have sub : incidence support v ⊆ insert i opts := by
    intro l hl
    rcases h l ((mem_incidence support v l).mp hl) with eq | eq
    · subst l
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simpa [opts,eq])
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))

open Classical in
lemma degree_bound (G : SimpleGraph V) (support : I → Finset V)
    (M A : ℕ) (bound : ∀ i, (support i).card ≤ M)
    (overlap : ∀ v, (incidence support v).card ≤ A)
    (edges : ∀ v u, G.Adj v u → ∃ i, v ∈ support i ∧ u ∈ support i)
    (v : V) :
    (Finset.univ.filter (fun u => G.Adj v u)).card ≤ A*M := by
  let extra := (incidence support v).biUnion support
  have sub : Finset.univ.filter (fun u => G.Adj v u) ⊆ extra := by
    intro u hu
    obtain ⟨i,hv,hu'⟩ := edges v u (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨i,(mem_incidence support v i).2 hv,hu'⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  calc
    ∑ i ∈ incidence support v, (support i).card ≤ ∑ _i ∈ incidence support v, M :=
      Finset.sum_le_sum fun i _ => bound i
    _ ≤ A*M := by
      simpa using Nat.mul_le_mul_right M (overlap v)

open Classical in
lemma edge_bound (G : SimpleGraph V) (support : I → Finset V)
    (M : ℕ) (bound : ∀ i, (support i).card ≤ M)
    (edges : ∀ v u, G.Adj v u → ∃ i, v ∈ support i ∧ u ∈ support i) :
    G.edgeFinset.card ≤ Fintype.card I*(M*M) := by
  let possible (i : I) := ((support i) ×ˢ (support i)).image (fun p => s(p.1,p.2))
  have possibleCard (i : I) : (possible i).card ≤ M*M := by
    apply Finset.card_image_le.trans
    simpa using Nat.mul_le_mul (bound i) (bound i)
  have sub : G.edgeFinset ⊆ Finset.univ.biUnion possible := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v u =>
      obtain ⟨i,hv,hu⟩ := edges v u (by simpa using he)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨(v,u),Finset.mem_product.mpr ⟨hv,hu⟩,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  calc
    ∑ i : I, (possible i).card ≤ ∑ _i : I, M*M :=
      Finset.sum_le_sum fun i _ => possibleCard i
    _ = Fintype.card I*(M*M) := by simp

end
end CachingFrames

namespace CachingGeometry

open CachingPointers CachingFrames

abbrev Vertex (t n k d : ℕ) :=
  Fin t ⊕ ((Fin n × Fin k) ⊕ (Fin n × Fin d))

section
variable {t w n k d : ℕ}
variable (slots : Fin n → Fin k ↪ Fin w)
variable (mark : Fin t ↪o Fin n)

abbrev V := Vertex t n k d

def pinV (i : Fin t) : Vertex t n k d := .inl i
def ptrV (p : Fin n × Fin k) : Vertex t n k d := .inr (.inl p)
def locV (u : Fin n × Fin d) : Vertex t n k d := .inr (.inr u)

variable (t k d) in
noncomputable def localNodes (j : Fin n) : Finset (Vertex t n k d) :=
  Finset.univ.image (fun a : Fin d => locV (j,a))

variable (t k d) in
noncomputable def previousNodes (j : Fin n) : Finset (Vertex t n k d) :=
  if h : 0 < j.val then localNodes t k d ⟨j.val-1,by omega⟩ else ∅

variable (k d) in
noncomputable def pins (j : Fin n) : Finset (Vertex t n k d) :=
  (Finset.univ.filter (fun i : Fin t => mark i = j)).image pinV

variable (t d) in
noncomputable def outputs (j : Fin n) : Finset (Vertex t n k d) :=
  Finset.univ.image (fun a : Fin k => ptrV (j,a))

def physical : Pointer w n k → Option (Vertex t n k d)
  | .inl _ => none
  | .inr p => some (ptrV p)

lemma physical_spec {p : Pointer w n k} {v : Vertex t n k d} :
    physical p = some v ↔ ∃ a, p = .inr a ∧ v = ptrV a := by
  cases p <;> simp [physical,eq_comm]

lemma local_spec {j : Fin n} {v : Vertex t n k d} :
    v ∈ localNodes t k d j ↔ ∃ a : Fin d, v = locV (j,a) := by
  simp [localNodes,eq_comm]

lemma prev_spec {j : Fin n} {v : Vertex t n k d} :
    v ∈ previousNodes t k d j ↔
      ∃ i : Fin n, ∃ a : Fin d, i.val + 1 = j.val ∧ v = locV (i,a) := by
  unfold previousNodes
  split
  · rename_i h
    rw [local_spec]
    constructor
    · rintro ⟨a,eq⟩
      exact ⟨⟨j.val-1,by omega⟩,a,by simp only; omega,eq⟩
    · rintro ⟨i,a,hij,eq⟩
      have ei : i = (⟨j.val-1,by omega⟩ : Fin n) := by
        apply Fin.ext
        simp only
        omega
      exact ⟨a,by simpa only [← ei] using eq⟩
  · rename_i h
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro i a eq
    omega

noncomputable def fromPointers {α : Type} [Fintype α] (p : α → Pointer w n k) :
    Finset (Vertex t n k d) :=
  Finset.univ.biUnion fun a => (physical (p a)).toFinset

lemma fromPointers_spec {α : Type} [Fintype α] {p : α → Pointer w n k} {v : Vertex t n k d} :
    v ∈ fromPointers p ↔ ∃ i : α, physical (p i) = some v := by
  simp [fromPointers, Option.mem_toFinset, eq_comm]

lemma fromPointers_size {α : Type} [Fintype α] (p : α → Pointer w n k) :
    (fromPointers (t:=t) (d:=d) p).card ≤ Fintype.card α := by
  unfold fromPointers
  apply Finset.card_biUnion_le.trans
  calc
    ∑ i : α, ((physical (t:=t) (d:=d) (p i)).toFinset).card ≤ ∑ _i : α, 1 :=
      Finset.sum_le_sum fun i _ => by cases physical (t:=t) (d:=d) (p i) <;> simp
    _ = Fintype.card α := by simp

variable (t d) in
noncomputable def inputs (j : Fin n) : Finset (Vertex t n k d) :=
  fromPointers (fun a : Fin k => usePort slots (j,a))

variable (t d) in
noncomputable def liveNow (i : ℕ) : Finset (Vertex t n k d) :=
  fromPointers (current slots i)

variable (d) in
noncomputable def support (j : Fin n) : Finset (Vertex t n k d) :=
  pins k d mark j ∪ localNodes t k d j ∪ previousNodes t k d j ∪
    outputs t d j ∪ inputs t d slots j

variable (d) in
noncomputable def bag (j : Fin n) : Finset (Vertex t n k d) :=
  pins k d mark j ∪ localNodes t k d j ∪ previousNodes t k d j ∪
    liveNow t d slots j.val ∪ liveNow t d slots (j.val+1)

lemma pins_spec {i : Fin t} {j : Fin n} :
    pinV (k:=k) (d:=d) i ∈ pins k d mark j ↔ mark i = j := by
  simp [pins,pinV]

lemma pins_size (j : Fin n) : (pins k d mark j).card ≤ 1 := by
  apply Finset.card_image_le.trans
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact mark.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

lemma current_nodes_size (j : Fin n) : (localNodes t k d j).card ≤ d :=
  Finset.card_image_le.trans_eq (Fintype.card_fin d)

lemma previous_nodes_size (j : Fin n) : (previousNodes t k d j).card ≤ d := by
  unfold previousNodes
  split
  · exact current_nodes_size _
  · simp

lemma outputs_size (j : Fin n) : (outputs t d (k:=k) j).card ≤ k :=
  Finset.card_image_le.trans_eq (Fintype.card_fin k)

lemma card_union5 (a b c e f : Finset (Vertex t n k d)) :
    (a ∪ b ∪ c ∪ e ∪ f).card ≤ a.card+b.card+c.card+e.card+f.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact Finset.card_union_le _ _

lemma support_size (j : Fin n) : (support d slots mark j).card ≤ 1+2*d+2*k := by
  have p := pins_size (k:=k) (d:=d) mark j
  have a := current_nodes_size (t:=t) (k:=k) (d:=d) j
  have b := previous_nodes_size (t:=t) (k:=k) (d:=d) j
  have c := outputs_size (t:=t) (k:=k) (d:=d) j
  have f := fromPointers_size (t:=t) (d:=d) (fun a : Fin k => usePort slots (j,a))
  simp only [Fintype.card_fin] at f
  unfold support
  unfold inputs
  calc
    _ ≤ (pins k d mark j).card + (localNodes t k d j).card +
        (previousNodes t k d j).card + (outputs t d j).card +
          (fromPointers (fun a : Fin k => usePort slots (j,a))).card := card_union5 _ _ _ _ _
    _ ≤ _ := by omega

lemma bag_size (j : Fin n) : (bag d slots mark j).card ≤ 1+2*d+2*w := by
  have p := pins_size (k:=k) (d:=d) mark j
  have a := current_nodes_size (t:=t) (k:=k) (d:=d) j
  have b := previous_nodes_size (t:=t) (k:=k) (d:=d) j
  have c := fromPointers_size (t:=t) (d:=d) (current slots j.val)
  have f := fromPointers_size (t:=t) (d:=d) (current slots (j.val+1))
  simp only [Fintype.card_fin] at c f
  unfold bag liveNow
  calc
    _ ≤ (pins k d mark j).card + (localNodes t k d j).card +
        (previousNodes t k d j).card + (fromPointers (current slots j.val)).card +
          (fromPointers (current slots (j.val+1))).card := card_union5 _ _ _ _ _
    _ ≤ _ := by omega

lemma outputs_spec {p : Fin n × Fin k} {j : Fin n} :
    ptrV (t:=t) (d:=d) p ∈ outputs t d j ↔ p.1 = j := by
  rcases p with ⟨i,a⟩
  simp [outputs,ptrV, Prod.mk.injEq, eq_comm]

lemma inputs_spec {p : Fin n × Fin k} {j : Fin n} :
    ptrV (t:=t) (d:=d) p ∈ inputs t d slots j ↔ ∃ a : Fin k, usePort slots (j,a) = .inr p := by
  simp [inputs,fromPointers_spec,physical_spec,ptrV]

lemma live_spec {p : Fin n × Fin k} {j : ℕ} :
    ptrV (t:=t) (d:=d) p ∈ liveNow t d slots j ↔ live slots j (.inr p) := by
  simp [liveNow,fromPointers_spec,physical_spec,ptrV,live]

lemma mark_exact (i : Fin t) (j : Fin n) :
    pinV (k:=k) (d:=d) i ∈ bag d slots mark j ↔ j = mark i := by
  have pin := pins_spec (k:=k) (d:=d) (mark:=mark) (i:=i) (j:=j)
  have noLive (l : ℕ) : pinV (k:=k) (d:=d) i ∉ liveNow t d slots l := by
    intro here
    obtain ⟨a,ha⟩ := fromPointers_spec.mp here
    obtain ⟨q,_,bad⟩ := physical_spec.mp ha
    cases bad
  have noLocal : pinV (k:=k) (d:=d) i ∉ localNodes t k d j := by
    simp [local_spec,pinV,locV]
  have noPrev : pinV (k:=k) (d:=d) i ∉ previousNodes t k d j := by
    simp [prev_spec,pinV,locV]
  simpa only [bag,Finset.mem_union,noLive,noLocal,noPrev,or_false,eq_comm] using pin

lemma support_in_bag (j : Fin n) : support d slots mark j ⊆ bag d slots mark j := by
  intro v hv
  simp only [support,Finset.mem_union] at hv
  simp only [bag,Finset.mem_union]
  rcases hv with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · right
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact (live_spec (slots:=slots)).mpr ⟨slots j a,current_succ_slot slots j a⟩
  · left
    right
    obtain ⟨a,ha⟩ := fromPointers_spec.mp h
    exact fromPointers_spec.mpr ⟨slots j a,ha⟩

lemma support_pin {i : Fin t} {j : Fin n} (h : pinV (k:=k) (d:=d) i ∈ support d slots mark j) :
    j = mark i :=
  (mark_exact slots mark i j).1 (support_in_bag slots mark j h)

lemma support_ptr {p : Fin n × Fin k} {j : Fin n}
    (h : ptrV (t:=t) (d:=d) p ∈ support d slots mark j) :
    p.1 = j ∨ ∃ a : Fin k, usePort slots (j,a) = .inr p := by
  have noPins : ptrV (t:=t) (d:=d) p ∉ pins k d mark j := by
    simp [pins,ptrV,pinV]
  have noLocal : ptrV (t:=t) (d:=d) p ∉ localNodes t k d j := by
    simp [local_spec,ptrV,locV]
  have noPrev : ptrV (t:=t) (d:=d) p ∉ previousNodes t k d j := by
    simp [prev_spec,ptrV,locV]
  simpa only [support,Finset.mem_union,noPins,noLocal,noPrev,false_or,or_false,
    outputs_spec,inputs_spec] using h

lemma support_loc {p : Fin n × Fin d} {j : Fin n}
    (h : locV (t:=t) (k:=k) p ∈ support d slots mark j) :
    j = p.1 ∨ j.val = p.1.val + 1 := by
  rcases p with ⟨i,a⟩
  have noPins : locV (t:=t) (k:=k) (i,a) ∉ pins k d mark j := by
    simp [pins,locV,pinV]
  have noNew : locV (t:=t) (k:=k) (i,a) ∉ outputs t d j := by
    simp [outputs,ptrV,locV]
  have noUse : locV (t:=t) (k:=k) (i,a) ∉ inputs t d slots j := by
    simp [inputs,fromPointers_spec,physical_spec,ptrV,locV]
  simp only [support,Finset.mem_union,noPins,noNew,noUse,false_or,or_false] at h
  rcases h with h | h
  · obtain ⟨b,eq⟩ := local_spec.mp h
    left
    exact (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))).symm
  · obtain ⟨l,b,hl,eq⟩ := prev_spec.mp h
    right
    have e : i = l := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))
    exact (e.symm ▸ hl).symm

lemma support_overlap (v : Vertex t n k d) :
    (incidence (support d slots mark) v).card ≤ 2 := by
  rcases v with i | p | u
  · exact two_frames _ _ (mark i) none (fun j h =>
      Or.inl (support_pin slots mark h))
  · by_cases other : ∃ j : Fin n, ∃ a : Fin k, usePort slots (j,a) = .inr p
    · obtain ⟨j,a,eq⟩ := other
      refine two_frames _ _ p.1 (some j) (fun l h => ?_)
      rcases support_ptr slots mark h with orig | ⟨b,hb⟩
      · exact Or.inl orig.symm
      · right
        exact congrArg some (congrArg Prod.fst (usePort_injective slots (eq.trans hb.symm)))
    · exact two_frames _ _ p.1 none (fun j h =>
        Or.inl ((support_ptr slots mark h).resolve_right (fun h' => other ⟨j,h'⟩)).symm)
  · let next := if h : u.1.val + 1 < n then some (⟨u.1.val+1,h⟩ : Fin n) else none
    refine two_frames _ _ u.1 next (fun j h => ?_)
    rcases support_loc slots mark h with eq | eq
    · exact Or.inl eq
    · right
      have existsNext : u.1.val + 1 < n := eq ▸ j.isLt
      rw [show next = some (⟨u.1.val+1,existsNext⟩ : Fin n) by simp [next,existsNext]]
      exact congrArg some (Fin.ext eq.symm)

lemma vertex_in_bag (v : Vertex t n k d) : ∃ j, v ∈ bag d slots mark j := by
  rcases v with i | p | u
  · exact ⟨mark i, (mark_exact slots mark i _).2 rfl⟩
  · refine ⟨p.1,support_in_bag slots mark _ ?_⟩
    unfold support
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ ((outputs_spec (t:=t) (d:=d)).2 rfl))
  · refine ⟨u.1,support_in_bag slots mark _ ?_⟩
    unfold support
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ((local_spec (t:=t) (k:=k)).2 ⟨u.2,by cases u; rfl⟩))))

lemma bag_ptr {p : Fin n × Fin k} {i : Fin n} :
    ptrV (t:=t) (d:=d) p ∈ bag d slots mark i ↔
    live slots i.val (.inr p) ∨ live slots (i.val+1) (.inr p) := by
  have noPins : ptrV (t:=t) (d:=d) p ∉ pins k d mark i := by
    simp [pins,ptrV,pinV]
  have noLocal : ptrV (t:=t) (d:=d) p ∉ localNodes t k d i := by
    simp [local_spec,ptrV,locV]
  have noPrev : ptrV (t:=t) (d:=d) p ∉ previousNodes t k d i := by
    simp [prev_spec,ptrV,locV]
  simp only [bag,Finset.mem_union,noPins,noLocal,noPrev,false_or,or_false,live_spec]

lemma bag_loc {p : Fin n × Fin d} {j : Fin n} :
    locV (t:=t) (k:=k) p ∈ bag d slots mark j ↔
    j = p.1 ∨ j.val = p.1.val + 1 := by
  constructor
  · intro h
    have noLive (i : ℕ) : locV (t:=t) (k:=k) p ∉ liveNow t d slots i := by
      simp [liveNow,fromPointers_spec,physical_spec,ptrV,locV]
    apply support_loc slots mark
    simp only [bag,Finset.mem_union,noLive,or_false] at h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa only [Finset.mem_union] using h))
  · rintro (eq | eq)
    · subst j
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((local_spec (t:=t) (k:=k)).2 ⟨p.2,by cases p; rfl⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((prev_spec (t:=t) (k:=k)).2 ⟨p.1,p.2,eq.symm,by cases p; rfl⟩)))

lemma bag_interval {i j l : Fin n} (hij : i ≤ j) (hjl : j ≤ l)
    (v : Vertex t n k d) (hi : v ∈ bag d slots mark i) (hl : v ∈ bag d slots mark l) :
    v ∈ bag d slots mark j := by
  rcases eq_or_lt_of_le hij with rfl | h₁
  · exact hi
  rcases eq_or_lt_of_le hjl with rfl | h₂
  · exact hl
  rcases v with a | p | u
  · have a := (mark_exact slots mark a i).1 hi
    have b := (mark_exact slots mark _ l).1 hl
    exact False.elim ((h₁.trans h₂).ne (a.trans b.symm))
  · change ptrV (t:=t) (d:=d) p ∈ bag d slots mark i at hi
    change ptrV (t:=t) (d:=d) p ∈ bag d slots mark l at hl
    change ptrV (t:=t) (d:=d) p ∈ bag d slots mark j
    rw [bag_ptr (slots:=slots) (mark:=mark)] at hi hl ⊢
    left
    change i.val < j.val at h₁
    change j.val < l.val at h₂
    rcases hi with hi | hi <;> rcases hl with hl | hl
    all_goals exact live_interval slots (by omega) (by omega) hi hl
  · change locV (t:=t) (k:=k) u ∈ bag d slots mark i at hi
    change locV (t:=t) (k:=k) u ∈ bag d slots mark l at hl
    change locV (t:=t) (k:=k) u ∈ bag d slots mark j
    rw [bag_loc (slots:=slots) (mark:=mark)] at hi hl ⊢
    change i.val < j.val at h₁
    change j.val < l.val at h₂
    rcases hi with eq | eq <;> rcases hl with eq' | eq'
    all_goals
      try have i' := congrArg Fin.val eq
      try have l' := congrArg Fin.val eq'
      omega

end
end CachingGeometry

namespace CachingTape

open CachingGadget CachingLocal CachingUniform
open CachingPointers CachingGeometry CachingFrames

def argc (k : ℕ) := 2*k+1
abbrev D (k : ℕ) := auxBound (argc k)

structure Tape (t w n k : ℕ) where
  slots : Fin n → Fin k ↪ Fin w
  mark : Fin t ↪o Fin n
  law : Fin n → (Fin (argc k) → Color) → Prop
  nonempty : ∀ j, ∃ z, law j z

variable {t w n k : ℕ} (P : Tape t w n k)

noncomputable def model (j : Fin n) : Model (argc k) (D k) (P.law j) :=
  uniform _ _ (P.nonempty j)

def output (s : Fin n × Fin k → Color) : Pointer w n k → Color
  | .inl _ => 0
  | .inr p => s p

noncomputable def normalized (x : Fin t → Color) (s : Fin n × Fin k → Color)
    (j : Fin n) (i : Fin (argc k)) : Color := by
  classical
  exact if h : i.val < k then
    output s (usePort P.slots (j,⟨i.val,h⟩))
  else if h' : i.val < 2*k then
    s (j,⟨i.val-k,by omega⟩)
  else if hit : ∃ u, P.mark u = j then x (Classical.choose hit) else 0

def trace (x : Fin t → Color) (s : Fin n × Fin k → Color) : Prop :=
  ∀ j, P.law j (normalized P x s j)

abbrev V := Vertex t n k (D k)

noncomputable def paletteAt (j : Fin n) (u : Color) : V (t:=t) (n:=n) (k:=k) :=
  locV (j,(model P j).pal u)

noncomputable def place (j : Fin n) (v : FixedNode (argc k) (D k)) :
    V (t:=t) (n:=n) (k:=k) := by
  classical
  exact v.elim (fun i =>
    if h : i.val < k then
      (physical (usePort P.slots (j,⟨i.val,h⟩))).getD (paletteAt P j 0)
    else if h' : i.val < 2*k then
      ptrV (j,⟨i.val-k,by omega⟩)
    else if hit : ∃ u, P.mark u = j then pinV (Classical.choose hit)
      else paletteAt P j 0) (fun a => locV (j,a))

lemma loc_in_support {j : Fin n} (a : Fin (D k)) :
    locV (t:=t) (k:=k) (j,a) ∈ support (D k) P.slots P.mark j := by
  simp only [support, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (local_spec.mpr ⟨a,rfl⟩))))

lemma place_in_support (j : Fin n) (v : FixedNode (argc k) (D k)) :
    place P j v ∈ support (D k) P.slots P.mark j := by
  rcases v with i | a
  · unfold place
    simp only [Sum.elim_inl]
    split
    · rename_i h
      generalize he : usePort P.slots (j,⟨i.val,h⟩) = q at *
      rcases q with r | p
      · exact loc_in_support P _
      · exact Finset.mem_union_right _ (fromPointers_spec.mpr ⟨⟨i.val,h⟩,by rw [he]; rfl⟩)
    · split
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (outputs_spec.mpr rfl))
      · split
        · rename_i hit
          have e := Classical.choose_spec hit
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ ((pins_spec (mark:=P.mark)).mpr e))))
        · exact loc_in_support P _
  · exact loc_in_support P a

lemma place_port_aux_ne {j : Fin n} {a : Fin (argc k)} {b : Fin (D k)}
    (h : (model P j).G.Adj (.inl a) (.inr b)) :
    place P j (.inl a) ≠ place P j (.inr b) := by
  have oldOrAnchor (i : Fin (argc k)) :
      (∃ p, place P j (.inl i) = ptrV p) ∨
        (∃ u, place P j (.inl i) = pinV u) ∨
        place P j (.inl i) = paletteAt P j 0 := by
    unfold place
    simp only [Sum.elim_inl]
    split
    · rename_i h
      cases usePort P.slots (j,⟨i.val,h⟩) <;> simp [physical]
    · split
      · left
        exact ⟨_,rfl⟩
      · split
        · exact Or.inr (Or.inl ⟨_,rfl⟩)
        · exact Or.inr (Or.inr rfl)
  rcases oldOrAnchor a with ⟨p,eq⟩ | ⟨u,eq⟩ | eq
  · rw [eq]
    simp [place,ptrV,locV]
  · rw [eq]
    simp [place,pinV,locV]
  · rw [eq]
    intro same
    have e : (model P j).pal 0 = b :=
      congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj same))
    exact (model P j).ports_palette a 0 (e.symm ▸ h)

lemma place_edges_ne {j : Fin n} {a b : FixedNode (argc k) (D k)}
    (h : (model P j).G.Adj a b) : place P j a ≠ place P j b := by
  rcases a with a | a <;> rcases b with b | b
  · exact False.elim ((model P j).ports_independent _ _ h)
  · exact place_port_aux_ne P h
  · exact (place_port_aux_ne P ((model P j).G.adj_symm h)).symm
  · intro eq
    have same : a = b := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj eq))
    exact ((model P j).G.ne_of_adj h) (congrArg Sum.inr same)

inductive Edge : V (t:=t) (n:=n) (k:=k) → V (t:=t) (n:=n) (k:=k) → Prop where
  | within (j : Fin n) (v u : FixedNode (argc k) (D k)) (h : (model P j).G.Adj v u) :
      Edge (place P j v) (place P j u)
  | link (i j : Fin n) (h : i.val+1 = j.val) (a b : Color) (diff : a ≠ b) :
      Edge (paletteAt P i a) (paletteAt P j b)

lemma edge_ne {v u : V (t:=t) (n:=n) (k:=k)} (e : Edge P v u) : v ≠ u := by
  cases e with
  | within j a b adj => exact place_edges_ne P adj
  | link i j step a b diff =>
    intro eq
    have eq' : i = j := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))
    have almost := congrArg Fin.val eq'
    omega

noncomputable def assembly : SimpleGraph (V (t:=t) (n:=n) (k:=k)) where
  Adj v u := Edge P v u ∨ Edge P u v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => edge_ne P e rfl) (fun e => edge_ne P e rfl)⟩

lemma raw_frame {v u : V (t:=t) (n:=n) (k:=k)} (e : Edge P v u) :
    ∃ j, v ∈ support (D k) P.slots P.mark j ∧ u ∈ support (D k) P.slots P.mark j := by
  cases e with
  | within j a b h => exact ⟨j,place_in_support P j a,place_in_support P j b⟩
  | link i j step a b diff =>
    refine ⟨j,?_,loc_in_support P _⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (prev_spec.mpr ⟨i,_,step,rfl⟩)))

lemma adj_frame {v u : V (t:=t) (n:=n) (k:=k)} (e : (assembly P).Adj v u) :
    ∃ j, v ∈ support (D k) P.slots P.mark j ∧ u ∈ support (D k) P.slots P.mark j := by
  rcases e with e | e
  · exact raw_frame P e
  · obtain ⟨j,hu,hv⟩ := raw_frame P e
    exact ⟨j,hv,hu⟩

lemma local_proper (c : V (t:=t) (n:=n) (k:=k) → Color)
    (ok : Proper (assembly P) c) (j : Fin n) :
    Proper (model P j).G (c ∘ place P j) :=
  fun a b h => ok _ _ (Or.inl (.within j a b h))

noncomputable def firstPalette (hn : 0 < n) (c : V (t:=t) (n:=n) (k:=k) → Color)
    (ok : Proper (assembly P) c) : Equiv.Perm Color := by
  let j : Fin n := ⟨0,hn⟩
  have inj : Function.Injective (c ∘ paletteAt P j) := by
    intro a b eq
    by_contra diff
    exact local_proper P c ok j _ _ ((model P j).palette_edges a b diff) eq
  exact Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩

lemma consistent (hn : 0 < n) (c : V (t:=t) (n:=n) (k:=k) → Color)
    (ok : Proper (assembly P) c) (j : ℕ) (hj : j < n) :
    c ∘ paletteAt P ⟨j,hj⟩ = firstPalette P hn c ok := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := ih (by omega)
    apply palette_preserved (firstPalette P hn c ok)
    intro a b distinct
    rw [← congrFun prev b]
    exact (ok _ _ (Or.inl (.link ⟨j,by omega⟩ ⟨j+1,hj⟩ rfl b a distinct.symm))).symm

lemma ports_from_coloring (p : Equiv.Perm Color)
    (c : V (t:=t) (n:=n) (k:=k) → Color) (x : Fin t → Color)
    (pin : ∀ i, c (pinV i) = x i) (j : Fin n) (pal : ∀ u, c (paletteAt P j u) = p u) :
    p.symm ∘ c ∘ (place P j ∘ Sum.inl) =
      normalized P (p.symm ∘ x) (p.symm ∘ c ∘ ptrV) j := by
  funext i
  unfold place normalized
  simp only [Function.comp_apply,Sum.elim_inl]
  split
  · rename_i h
    cases usePort P.slots (j,⟨i.val,h⟩) <;> simp [physical,output,pal]
  · split
    · rfl
    · split
      · simp [pin]
      · simp [pal]

lemma extract_trace (hn : 0 < n) (c : V (t:=t) (n:=n) (k:=k) → Color)
    (ok : Proper (assembly P) c) (x : Fin t → Color) (pin : ∀ i, c (pinV i) = x i) :
    trace P ((firstPalette P hn c ok).symm ∘ x)
      ((firstPalette P hn c ok).symm ∘ c ∘ ptrV) := by
  let p := firstPalette P hn c ok
  intro j
  have pal (u : Color) : c (paletteAt P j u) = p u :=
    congrFun (consistent P hn c ok j.val j.isLt) u
  rw [← ports_from_coloring P p c x pin j pal]
  apply ((model P j).exists_color p _).mpr
  exact ⟨c ∘ place P j,local_proper P c ok j,pal,fun _ => rfl⟩

lemma construct_coloring (p : Equiv.Perm Color) (x : Fin t → Color)
    (s : Fin n × Fin k → Color) (valid : trace P (p.symm ∘ x) s) :
    ∃ c : V (t:=t) (n:=n) (k:=k) → Color, Proper (assembly P) c ∧
      (∀ i, c (pinV i) = x i) ∧
      (∀ j u, c (paletteAt P j u) = p u) ∧
      (∀ a, c (ptrV a) = p (s a)) := by
  classical
  let values (j : Fin n) := p ∘ normalized P (p.symm ∘ x) s j
  have can (j : Fin n) : ∃ g : FixedNode (argc k) (D k) → Color,
      Proper (model P j).G g ∧
      (∀ u, g (.inr ((model P j).pal u)) = p u) ∧ (∀ i, g (.inl i) = values j i) := by
    apply ((model P j).exists_color p _).1
    have rel : p.symm ∘ values j = normalized P (p.symm ∘ x) s j := by
      funext i
      simp [values]
    rw [rel]
    exact valid j
  choose g good pal ports using can
  let c : V (t:=t) (n:=n) (k:=k) → Color :=
    Sum.elim x (Sum.elim (p ∘ s) (fun (j,a) => g j (.inr a)))
  have pin (i : Fin t) : c (pinV i) = x i := rfl
  have frame (j : Fin n) (u : Color) : c (paletteAt P j u) = p u := pal j u
  have writes (a : Fin n × Fin k) : c (ptrV a) = p (s a) := rfl
  have outs : p.symm ∘ c ∘ ptrV = s := by
    funext a
    simp only [Function.comp_apply,writes,Equiv.symm_apply_apply]
  have commute (j : Fin n) (a : FixedNode (argc k) (D k)) : c (place P j a) = g j a := by
    rcases a with i | b
    · have e := congrFun (ports_from_coloring P p c x pin j (frame j)) i
      rw [outs] at e
      apply p.symm.injective
      change p.symm (c (place P j (.inl i))) = _ at e
      rw [ports j i]
      simpa [values] using e
    · rfl
  refine ⟨c,?_,pin,frame,writes⟩
  intro v u e
  have forward : ∀ v u, Edge P v u → c v ≠ c u := by
    intro v u e
    cases e with
    | within j a b h =>
      rw [commute j a, commute j b]
      exact (good j) _ _ h
    | link i j step a b diff =>
      rw [frame i a, frame j b]
      exact fun eq => diff (p.injective eq)
  exact e.elim (forward _ _) (fun h => (forward _ _ h).symm)

lemma coloring_determined (p : Equiv.Perm Color)
    (c g : V (t:=t) (n:=n) (k:=k) → Color)
    (hc : Proper (assembly P) c) (hg : Proper (assembly P) g)
    (pins : ∀ i, c (pinV i) = g (pinV i))
    (pal : ∀ j u, c (paletteAt P j u) = p u)
    (pal' : ∀ j u, g (paletteAt P j u) = p u)
    (writes : ∀ a, c (ptrV a) = g (ptrV a)) : c = g := by
  funext v
  rcases v with i | a | ⟨j,b⟩
  · exact pins i
  · exact writes a
  · have row (i : Fin (argc k)) : c (place P j (.inl i)) = g (place P j (.inl i)) := by
      have cl := congrFun (ports_from_coloring P p c (c ∘ pinV) (fun _ => rfl) j (pal j)) i
      have gl := congrFun (ports_from_coloring P p g (c ∘ pinV) (fun i => (pins i).symm) j (pal' j)) i
      have same : p.symm ∘ c ∘ ptrV = p.symm ∘ g ∘ ptrV :=
        funext fun a => congrArg p.symm (writes a)
      rw [same] at cl
      exact p.symm.injective (cl.trans gl.symm)
    have e := (model P j).unique_color p (c ∘ place P j) (g ∘ place P j)
      (local_proper P c hc j) (local_proper P g hg j) (pal j) (pal' j) row
    exact congrFun e (.inr b)

def Coloring (x : Fin t → Color) :=
  {c : V (t:=t) (n:=n) (k:=k) → Color // Proper (assembly P) c ∧ ∀ i, c (pinV i) = x i}

def Choices (x : Fin t → Color) :=
  Σ p : Equiv.Perm Color, {s : Fin n × Fin k → Color // trace P (p.symm ∘ x) s}

noncomputable def coloringToChoices (hn : 0 < n) (x : Fin t → Color) (c : Coloring P x) :
    Choices P x :=
  ⟨firstPalette P hn c.val c.property.1, ⟨_,extract_trace P hn c.val c.property.1 x c.property.2⟩⟩

lemma coloringChoices_bijective (hn : 0 < n) (x : Fin t → Color) :
    Function.Bijective (coloringToChoices P hn x) := by
  constructor
  · intro c g equal
    have equalp : (coloringToChoices P hn x c).1 = (coloringToChoices P hn x g).1 :=
      congrArg Sigma.fst equal
    have writes := congrArg
      (fun z : Choices P x => z.2.val) equal
    apply Subtype.ext
    let p := firstPalette P hn c.val c.property.1
    apply coloring_determined P p c.val g.val c.property.1 g.property.1
    · intro i
      exact (c.property.2 i).trans (g.property.2 i).symm
    · intro j u
      exact congrFun (consistent P hn c.val c.property.1 j.val j.isLt) u
    · intro j u
      exact (congrFun (consistent P hn g.val g.property.1 j.val j.isLt) u).trans
        (congrArg (fun e : Equiv.Perm Color => e u) equalp.symm)
    · intro a
      change firstPalette P hn c.val c.property.1 = firstPalette P hn g.val g.property.1 at equalp
      change p.symm ∘ c.val ∘ ptrV = (firstPalette P hn g.val g.property.1).symm ∘ g.val ∘ ptrV at writes
      change p = firstPalette P hn g.val g.property.1 at equalp
      rw [← equalp] at writes
      exact p.symm.injective (congrFun writes a)
  · rintro ⟨p,⟨s,valid⟩⟩
    obtain ⟨c,proper,pin,pal,writes⟩ := construct_coloring P p x s valid
    refine ⟨⟨c,proper,pin⟩,?_⟩
    have palette : firstPalette P hn c proper = p := by
      apply Equiv.ext
      exact fun u => pal ⟨0,hn⟩ u
    subst p
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    funext a
    change (firstPalette P hn c proper).symm (c (ptrV a)) = s a
    rw [writes a,Equiv.symm_apply_apply]

noncomputable def coloringChoices (hn : 0 < n) (x : Fin t → Color) :
    Coloring P x ≃ Choices P x :=
  Equiv.ofBijective _ (coloringChoices_bijective P hn x)

end CachingTape

namespace CachingRun

open CachingGadget CachingPointers CachingTape

variable {t w n k : ℕ} (P : Tape t w n k)

noncomputable def inValue (x : Fin t → Color) (j : Fin n) : Color := by
  classical
  exact if h : ∃ i, P.mark i = j then x (Classical.choose h) else 0

def packed (old new : Fin k → Color) (pin : Color) (i : Fin (argc k)) : Color :=
  if l : i.val < k then old ⟨i.val,l⟩
  else if r : i.val < 2*k then new ⟨i.val-k,by omega⟩
  else pin

def finalWrite (S : Fin (n+1) → Fin w → Color) (p : Fin n × Fin k) : Color :=
  S p.1.succ (P.slots p.1 p.2)

noncomputable def stateOf (s : Fin n × Fin k → Color) (j : Fin (n+1)) (r : Fin w) : Color :=
  output s (current P.slots j.val r)

def IsRun (x : Fin t → Color) (S : Fin (n+1) → Fin w → Color) : Prop :=
  S 0 = (fun _ => 0) ∧
  ∀ j : Fin n,
    P.law j (packed (S j.castSucc ∘ P.slots j) (S j.succ ∘ P.slots j) (inValue P x j)) ∧
    ∀ r : Fin w, (∀ i, P.slots j i ≠ r) → S j.succ r = S j.castSucc r

lemma state_write (s : Fin n × Fin k → Color) (j : Fin n) (i : Fin k) :
    stateOf P s j.succ (P.slots j i) = s (j,i) := by
  change output s (current P.slots (j.val+1) (P.slots j i)) = _
  rw [current_succ_slot]
  rfl

lemma packed_eq (x : Fin t → Color) (s : Fin n × Fin k → Color) (j : Fin n) :
    packed (stateOf P s j.castSucc ∘ P.slots j) (stateOf P s j.succ ∘ P.slots j)
      (inValue P x j) = normalized P x s j := by
  funext i
  unfold packed normalized
  split
  · rfl
  · split
    · exact state_write P s j _
    · rfl

lemma state_untouched (s : Fin n × Fin k → Color) (j : Fin n) (r : Fin w)
    (h : ∀ i, P.slots j i ≠ r) :
    stateOf P s j.succ r = stateOf P s j.castSucc r := by
  change output s (current P.slots (j.val+1) r) = output s (current P.slots j.val r)
  rw [current, dif_pos j.isLt, next_other _ _ _ _ h]

lemma states_isRun (x : Fin t → Color) (s : Fin n × Fin k → Color)
    (h : trace P x s) : IsRun P x (stateOf P s) := by
  refine ⟨rfl,fun j => ⟨?_,state_untouched P s j⟩⟩
  rw [packed_eq]
  exact h j

lemma run_det (x : Fin t → Color) (S : Fin (n+1) → Fin w → Color)
    (h : IsRun P x S) : stateOf P (finalWrite P S) = S := by
  funext j r
  induction j using Fin.induction with
  | zero => exact (congrFun h.1 r).symm
  | succ j ih =>
    by_cases existsTouch : ∃ i, P.slots j i = r
    · obtain ⟨i,eq⟩ := existsTouch
      subst r
      exact state_write P _ j i
    · have free : ∀ i, P.slots j i ≠ r := fun i hi => existsTouch ⟨i,hi⟩
      exact (state_untouched P _ j r free).trans (ih.trans ((h.2 j).2 r free).symm)

lemma run_traces (x : Fin t → Color) (S : Fin (n+1) → Fin w → Color)
    (h : IsRun P x S) : trace P x (finalWrite P S) := by
  intro j
  rw [← packed_eq,run_det P x S h]
  exact (h.2 j).1

noncomputable def statesEquiv (x : Fin t → Color) :
    {s // trace P x s} ≃ {S // IsRun P x S} where
  toFun s := ⟨stateOf P s.val,states_isRun P x s.val s.property⟩
  invFun s := ⟨finalWrite P s.val,run_traces P x s.val s.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    funext p
    exact state_write P s.val p.1 p.2
  right_inv s := Subtype.ext (run_det P x s.val s.property)

end CachingRun

namespace CachingPrimitives

open CachingGadget CachingTape CachingRun

structure Command (R I : Type) where
  slots : Fin 3 ↪ R
  pin : Option I
  valid : (Fin 3 → Color) → Color → Color → Prop
  nonempty : ∃ read input out, valid read input out

variable {R I : Type}

def readPort (i : Fin 3) : Fin (argc 3) := ⟨i.val,by unfold argc; omega⟩
def writePort (i : Fin 3) : Fin (argc 3) := ⟨i.val+3,by unfold argc; omega⟩
def fixedPin : Fin (argc 3) := ⟨6,by decide⟩

lemma packed_read (old new : Fin 3 → Color) (x : Color) (i : Fin 3) :
    packed old new x (readPort i) = old i := by
  unfold packed readPort
  change (if h : i.val < 3 then old ⟨i.val,h⟩ else _) = _
  rw [dif_pos i.isLt]

lemma packed_write (old new : Fin 3 → Color) (x : Color) (i : Fin 3) :
    packed old new x (writePort i) = new i := by
  unfold packed writePort
  simp only [Fin.val_mk]
  rw [dif_neg (by omega : ¬i.val+3 < 3), dif_pos (by omega : i.val+3 < 2*3)]
  congr 1

lemma packed_pin (old new : Fin 3 → Color) (x : Color) :
    packed old new x fixedPin = x := by
  simp [packed,fixedPin]

def Command.law (C : Command R I) (z : Fin (argc 3) → Color) : Prop :=
  C.valid (z ∘ readPort) (z fixedPin) (z (writePort 0)) ∧
  ∀ i : Fin 3, i ≠ 0 → z (writePort i) = z (readPort i)

lemma law_nonempty (C : Command R I) : ∃ z, C.law z := by
  obtain ⟨read,input,out,h⟩ := C.nonempty
  let new (i : Fin 3) := if i = 0 then out else read i
  refine ⟨packed read new input,?_⟩
  have eqRead : packed read new input ∘ readPort = read := by
    funext i
    exact packed_read read new input i
  constructor
  · simpa [eqRead,packed_pin,packed_write,new] using h
  · intro i nz
    simp [packed_write,packed_read,new,nz]

def Command.step (C : Command R I) (x : I → Color) (old new : R → Color) : Prop :=
  C.valid (old ∘ C.slots) ((C.pin.map x).getD 0) (new (C.slots 0)) ∧
    ∀ r : R, r ≠ C.slots 0 → new r = old r

lemma packed_step (C : Command R I) (x : I → Color) (old new : R → Color) :
    (C.law (packed (old ∘ C.slots) (new ∘ C.slots) ((C.pin.map x).getD 0)) ∧
      ∀ r, (∀ i, C.slots i ≠ r) → new r = old r) ↔ C.step x old new := by
  have reads : packed (old ∘ C.slots) (new ∘ C.slots) ((C.pin.map x).getD 0) ∘ readPort =
      old ∘ C.slots := by
    funext i
    exact packed_read _ _ _ i
  simp only [Command.law,Command.step,reads,packed_pin,packed_write,packed_read,Function.comp_apply]
  constructor
  · rintro ⟨⟨law,stays⟩,outside⟩
    refine ⟨law,fun r nr => ?_⟩
    by_cases h : ∃ i, C.slots i = r
    · obtain ⟨i,eq⟩ := h
      subst r
      exact stays i (fun eq => nr (by rw [eq]))
    · exact outside r (fun i eq => h ⟨i,eq⟩)
  · rintro ⟨law,stays⟩
    exact ⟨⟨law,fun i ni => stays _ (fun h => ni (C.slots.injective h))⟩,
      fun r free => stays r (fun e => free 0 e.symm)⟩

def pick3 (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ R where
  toFun := ![a,b,c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

def assign (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (eval : (Fin 3 → Color) → Color → Color) : Command R I where
  slots := pick3 a b c hab hac hbc
  pin := pin
  valid := fun read inp out => out = eval read inp
  nonempty := ⟨fun _ => 0,0,_,rfl⟩

def allow (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (test : (Fin 3 → Color) → Color → Prop)
    (existsOk : ∃ read inp, test read inp) : Command R I where
  slots := pick3 a b c hab hac hbc
  pin := pin
  valid := fun read inp out => test read inp ∧ out = read 0
  nonempty := by
    obtain ⟨read, inp, ok⟩ := existsOk
    exact ⟨read,inp,read 0,ok,rfl⟩

def chooseColor (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (accept : Color → Prop) (existsOk : ∃ x, accept x) : Command R I where
  slots := pick3 a b c hab hac hbc
  pin := none
  valid := fun _ _ out => accept out
  nonempty := by
    obtain ⟨out,ok⟩ := existsOk
    exact ⟨fun _ => 0,0,out,ok⟩

section
variable {t w n : ℕ}
variable (P : Fin n → Command R (Fin t))
variable (rw : R ≃ Fin w)
variable (mark : Fin t ↪o Fin n)
variable (hmarked : ∀ j : Fin n, ∀ i : Fin t, (P j).pin = some i ↔ mark i = j)

def tape : Tape t w n 3 where
  slots j := (P j).slots.trans rw.toEmbedding
  mark := mark
  law j := (P j).law
  nonempty j := law_nonempty (P j)

include hmarked in
lemma pin_value (x : Fin t → Color) (j : Fin n) :
    inValue (tape P rw mark) x j = ((P j).pin.map x).getD 0 := by
  unfold inValue
  split
  · rename_i h
    rw [(hmarked j _).2 (Classical.choose_spec h)]
    rfl
  · rename_i h
    cases p : (P j).pin with
    | none => rfl
    | some i => exact False.elim (h ⟨i,(hmarked j i).1 p⟩)

def states (S : Fin (n+1) → R → Color) : Fin (n+1) → Fin w → Color :=
  fun j => S j ∘ rw.symm

include hmarked in
lemma step_transport (x : Fin t → Color) (S : Fin (n+1) → R → Color) :
    IsRun (tape P rw mark) x (states rw S) ↔
      S 0 = (fun _ => 0) ∧ ∀ j : Fin n, (P j).step x (S j.castSucc) (S j.succ) := by
  change (states rw S 0 = (fun _ => 0) ∧ _) ↔ _
  have initial : states rw S 0 = (fun _ => 0) ↔ S 0 = (fun _ => 0) := by
    constructor
    · intro same
      funext r
      simpa [states] using congrFun same (rw r)
    · intro same
      unfold states
      rw [same]
      rfl
  rw [initial]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [← packed_step]
  have read (l : Fin (n+1)) : states rw S l ∘ (tape P rw mark).slots j = S l ∘ (P j).slots := by
    funext i
    simp [states,tape]
  rw [read,read,pin_value P rw mark hmarked]
  apply and_congr_right
  intro _
  constructor
  · intro h r out
    have free (i : Fin 3) := fun eq => out i (rw.injective eq)
    simpa [states] using h (rw r) free
  · intro h r out
    obtain ⟨r,rfl⟩ := rw.surjective r
    have free (i : Fin 3) := fun eq => out i (congrArg rw eq)
    simpa [states] using h r free

end
end CachingPrimitives

namespace CachingRoutines

open CachingGadget CachingPrimitives

variable {R I : Type}

abbrev State (R : Type) := R → Color

def Exec (x : I → Color) : List (Command R I) → State R → State R → Prop
  | [], a, b => a = b
  | C :: rest, a, b => ∃ mid, C.step x a mid ∧ Exec x rest mid b

lemma exec_append (x : I → Color) (A B : List (Command R I)) (a b : State R) :
    Exec x (A++B) a b ↔ ∃ mid, Exec x A a mid ∧ Exec x B mid b := by
  induction A generalizing a with
  | nil => simp [Exec]
  | cons C more ih =>
    simp only [List.cons_append, Exec]
    constructor
    · rintro ⟨y,step,rest⟩
      obtain ⟨z,p,q⟩ := (ih y).1 rest
      exact ⟨z,⟨y,step,p⟩,q⟩
    · rintro ⟨z,⟨y,step,rest⟩,q⟩
      exact ⟨y,step,(ih y).2 ⟨z,rest,q⟩⟩

def Timeline (L : List (Command R I)) (x : I → Color) (S : Fin (L.length+1) → State R) :
    Prop :=
  ∀ j : Fin L.length, L.get j |>.step x (S j.castSucc) (S j.succ)

lemma exec_timeline (L : List (Command R I)) (x : I → Color) (a b : State R) :
    Exec x L a b ↔ ∃ S : Fin (L.length+1) → State R,
      S 0 = a ∧ S (Fin.last L.length) = b ∧ Timeline L x S := by
  induction L generalizing a with
  | nil =>
    constructor
    · intro same
      exact ⟨fun _ => a,rfl,same,fun j => j.elim0⟩
    · rintro ⟨S,h0,hN,_⟩
      have eq : (Fin.last 0 : Fin 1) = 0 := by decide
      exact h0.symm.trans (eq ▸ hN)
  | cons C L ih =>
    constructor
    · rintro ⟨mid, first, rest⟩
      obtain ⟨S,h0,hN,ok⟩ := (ih mid).1 rest
      let full : Fin ((C::L).length+1) → State R := Fin.cases a S
      refine ⟨full,rfl,hN,?_⟩
      change ∀ j : Fin (L.length+1), _
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · change C.step x a (S 0)
        rwa [h0]
      · exact ok j
    · rintro ⟨S,h0,hN,ok⟩
      let tail : Fin (L.length+1) → State R := fun j => S j.succ
      refine ⟨tail 0,?_,(ih (tail 0)).2 ⟨tail,rfl,hN,?_⟩⟩
      · rw [← h0]
        exact ok 0
      · intro j
        exact ok j.succ

def Command.singleOutcome (C : Command R I) : Prop :=
  ∀ read pin out next, C.valid read pin out → C.valid read pin next → out = next

lemma unique_step (C : Command R I) (one : Command.singleOutcome C) (x : I → Color)
    (a b c : State R) (ab : C.step x a b) (ac : C.step x a c) : b = c := by
  funext r
  by_cases rd : r = C.slots 0
  · subst r
    exact one _ _ _ _ ab.1 ac.1
  · exact (ab.2 r rd).trans (ac.2 r rd).symm

lemma assign_unique (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (eval : (Fin 3 → Color) → Color → Color) :
    Command.singleOutcome (assign a b c hab hac hbc pin eval) := by
  intro read input out other h h'
  exact h.trans h'.symm

lemma allow_unique (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (eval : (Fin 3 → Color) → Color → Prop) (hne : ∃ old inp, eval old inp) :
    Command.singleOutcome (allow a b c hab hac hbc pin eval hne) := by
  intro read input out other h h'
  exact h.2.trans h'.2.symm

lemma timeline_determined (L : List (Command R I)) (x : I → Color)
    (S T : Fin (L.length+1) → State R) (hS : Timeline L x S) (hT : Timeline L x T)
    (initial : S 0 = T 0)
    (choices : ∀ j : Fin L.length, ¬ Command.singleOutcome (L.get j) →
      S j.succ ((L.get j).slots 0) = T j.succ ((L.get j).slots 0)) :
    S = T := by
  funext j
  induction j using Fin.induction with
  | zero => exact initial
  | succ j ih =>
    have law : (L.get j).step x (S j.castSucc) (T j.succ) := by
      rw [ih]
      exact hT j
    by_cases h : Command.singleOutcome (L.get j)
    · exact unique_step (L.get j) h x _ _ _ (hS j) law
    · funext r
      by_cases eq : r = (L.get j).slots 0
      · subst r
        exact choices j h
      · exact ((hS j).2 r eq).trans (law.2 r eq).symm

section
variable [DecidableEq R]

def update (s : State R) (r : R) (b : Color) : State R := Function.update s r b

lemma assign_step (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (eval : (Fin 3 → Color) → Color → Color)
    (x : I → Color) (S T : State R) :
    (assign a b c hab hac hbc pin eval).step x S T ↔
      T = update S a (eval ![S a,S b,S c] ((pin.map x).getD 0)) := by
  have inputs : S ∘ pick3 a b c hab hac hbc = ![S a,S b,S c] := by
    funext i
    fin_cases i <;> rfl
  change (T a = eval (S ∘ pick3 a b c hab hac hbc) ((pin.map x).getD 0) ∧
    ∀ r, r ≠ a → T r = S r) ↔ _
  rw [inputs]
  constructor
  · rintro ⟨same,rest⟩
    funext r
    by_cases eq : r = a
    · subst r
      simpa [update] using same
    · simpa [update,eq] using rest r eq
  · intro h
    rw [h]
    exact ⟨Function.update_self _ _ _,fun r nr => Function.update_of_ne nr _ _⟩

lemma allow_step (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pin : Option I) (accept : (Fin 3 → Color) → Color → Prop) (hne : ∃ r i, accept r i)
    (x : I → Color) (S T : State R) :
    (allow a b c hab hac hbc pin accept hne).step x S T ↔
      T = S ∧ accept ![S a,S b,S c] ((pin.map x).getD 0) := by
  have inputs : S ∘ pick3 a b c hab hac hbc = ![S a,S b,S c] := by
    funext i
    fin_cases i <;> rfl
  change ((accept (S ∘ pick3 a b c hab hac hbc) ((pin.map x).getD 0) ∧ T a = S a) ∧
    ∀ r, r ≠ a → T r = S r) ↔ _
  rw [inputs]
  constructor
  · rintro ⟨⟨yes,same⟩,rest⟩
    refine ⟨?_,yes⟩
    funext r
    by_cases eq : r = a
    · subst r
      exact same
    · exact rest r eq
  · rintro ⟨rfl,yes⟩
    exact ⟨⟨yes,rfl⟩,fun _ _ => rfl⟩

lemma choose_step (a b c : R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (accept : Color → Prop) (hne : ∃ x, accept x)
    (x : I → Color) (S T : State R) :
    (chooseColor a b c hab hac hbc accept hne).step x S T ↔
      ∃ y, accept y ∧ T = update S a y := by
  change (accept (T a) ∧ ∀ r, r ≠ a → T r = S r) ↔ _
  constructor
  · rintro ⟨okay,rest⟩
    refine ⟨T a,okay,?_⟩
    funext r
    by_cases eq : r = a
    · subst r
      simp [update]
    · simpa [update,eq] using rest r eq
  · rintro ⟨y,yok,rfl⟩
    exact ⟨by simpa [update] using yok,fun r nr => Function.update_of_ne nr _ _⟩

end
end CachingRoutines

namespace CachingComputation

open CachingGadget CachingPrimitives CachingRoutines

structure Operation (R I : Type) where
  a : R
  b : R
  c : R
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  pin : Option I
  value : (Fin 3 → Color) → Color → Color

variable {R I : Type}

def Operation.command (o : Operation R I) : Command R I :=
  assign o.a o.b o.c o.ab o.ac o.bc o.pin o.value

lemma Operation.unique (o : Operation R I) : Command.singleOutcome o.command :=
  assign_unique o.a o.b o.c o.ab o.ac o.bc o.pin o.value

section
variable [DecidableEq R]

def Operation.apply (o : Operation R I) (x : I → Color) (S : State R) : State R :=
  update S o.a (o.value ![S o.a,S o.b,S o.c] ((o.pin.map x).getD 0))

lemma Operation.exec (o : Operation R I) (x : I → Color) (s t : State R) :
    o.command.step x s t ↔ t = o.apply x s :=
  assign_step o.a o.b o.c o.ab o.ac o.bc o.pin o.value x s t

lemma Operation.same (o : Operation R I) (x : I → Color) (s : State R) (r : R) (h : r ≠ o.a) :
    o.apply x s r = s r :=
  Function.update_of_ne h _ _

lemma Operation.target (o : Operation R I) (x : I → Color) (s : State R) :
    o.apply x s o.a = o.value ![s o.a,s o.b,s o.c] ((o.pin.map x).getD 0) :=
  Function.update_self _ _ _

def evaluate (ops : List (Operation R I)) (x : I → Color) (s : State R) : State R :=
  ops.foldl (fun prev o => o.apply x prev) s

lemma evaluate_append (xs ys : List (Operation R I)) (x : I → Color) (s : State R) :
    evaluate (xs++ys) x s = evaluate ys x (evaluate xs x s) :=
  List.foldl_append

lemma evaluate_cons (o : Operation R I) (ops : List (Operation R I)) (x : I → Color) (s : State R) :
    evaluate (o::ops) x s = evaluate ops x (o.apply x s) := rfl

lemma exec_map (ops : List (Operation R I)) (x : I → Color) (s t : State R) :
    Exec x (ops.map Operation.command) s t ↔ t = evaluate ops x s := by
  induction ops generalizing s with
  | nil => exact eq_comm
  | cons a ops ih =>
    simp only [List.map_cons,Exec, a.exec, evaluate_cons, ih]
    constructor
    · rintro ⟨mid,rfl,eq⟩
      exact eq
    · exact fun eq => ⟨_,rfl,eq⟩

lemma preserve (ops : List (Operation R I)) (x : I → Color) (s : State R) (r : R)
    (h : ∀ o ∈ ops, r ≠ o.a) :
    evaluate ops x s r = s r := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    rw [evaluate_cons, ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    exact o.same x s r (h o (List.mem_cons_self ..))

lemma eval_invariant {A : Type} (f : A → List (Operation R I)) (L : List A)
    (x : I → Color) (P : State R → Prop)
    (h : ∀ a ∈ L, ∀ s, P s → P (evaluate (f a) x s)) (s : State R) (hs : P s) :
    P (evaluate (L.flatMap f) x s) := by
  induction L generalizing s with
  | nil => exact hs
  | cons a as ih =>
    rw [List.flatMap_cons, evaluate_append]
    exact ih (fun a ha t => h a (List.mem_cons_of_mem _ ha) t)
      _ (h a (List.mem_cons_self ..) s hs)

lemma eval_nonmatch {A Z : Type} [DecidableEq A] (f : A → List (Operation R I))
    (L : List A) (a₀ : A) (nodup : L.Nodup) (h₀ : a₀ ∈ L)
    (x : I → Color) (info : State R → Z) (frozen : ∀ a ∈ L, a ≠ a₀ →
      ∀ s, info (evaluate (f a) x s) = info s)
    (updateTo : Z → Z) (change : ∀ s, info (evaluate (f a₀) x s) = updateTo (info s))
    (s : State R) :
    info (evaluate (L.flatMap f) x s) = updateTo (info s) := by
  induction L generalizing s with
  | nil => simp at h₀
  | cons a more ih =>
    rw [List.flatMap_cons,evaluate_append]
    have distinct := List.nodup_cons.mp nodup
    by_cases eq : a = a₀
    · subst a
      have rest := eval_invariant f more x
        (fun state => info state = info (evaluate (f a₀) x s))
        (fun b hb state ok => by
          have hne : b ≠ a₀ := fun eq => distinct.1 (eq ▸ hb)
          rw [frozen b (List.mem_cons_of_mem _ hb) hne,ok])
        _ rfl
      exact rest.trans (change s)
    · have inTail : a₀ ∈ more := (List.mem_cons.mp h₀).resolve_left (fun h => eq h.symm)
      rw [ih distinct.2 inTail (fun a ha => frozen a (List.mem_cons_of_mem _ ha)),
        frozen a (List.mem_cons_self ..) eq]

lemma eval_nonmatch_at {A Z : Type} [DecidableEq A] (f : A → List (Operation R I))
    (L : List A) (a₀ : A) (nodup : L.Nodup) (h₀ : a₀ ∈ L)
    (x : I → Color) (hold : State R → Prop) (info : State R → Z)
    (stable : ∀ a ∈ L, ∀ s, hold s → hold (evaluate (f a) x s))
    (frozen : ∀ a ∈ L, a ≠ a₀ → ∀ s, hold s → info (evaluate (f a) x s) = info s)
    (updateTo : Z → Z) (change : ∀ s, hold s → info (evaluate (f a₀) x s) = updateTo (info s))
    (s : State R) (hs : hold s) :
    info (evaluate (L.flatMap f) x s) = updateTo (info s) := by
  induction L generalizing s with
  | nil => simp at h₀
  | cons a more ih =>
    rw [List.flatMap_cons,evaluate_append]
    have distinct := List.nodup_cons.mp nodup
    have stableTail := fun b hb => stable b (List.mem_cons_of_mem _ hb)
    by_cases eq : a = a₀
    · subst a
      have start := stable a₀ (List.mem_cons_self ..) s hs
      have rest := eval_invariant f more x
        (fun s' => hold s' ∧ info s' = info (evaluate (f a₀) x s))
        (fun b hb state ok => by
          have hne : b ≠ a₀ := fun eq => distinct.1 (eq ▸ hb)
          exact ⟨stableTail b hb state ok.1,
            (frozen b (List.mem_cons_of_mem _ hb) hne state ok.1).trans ok.2⟩)
        _ ⟨start,rfl⟩
      exact rest.2.trans (change s hs)
    · have inTail : a₀ ∈ more := (List.mem_cons.mp h₀).resolve_left (fun h => eq h.symm)
      rw [ih distinct.2 inTail stableTail (fun a ha => frozen a (List.mem_cons_of_mem _ ha))
        _ (stable a (List.mem_cons_self ..) s hs), frozen a (List.mem_cons_self ..) eq s hs]

end
end CachingComputation

namespace CachingSyndrome
open BigOperators

abbrev K := ZMod 3
abbrev Index (m e r : ℕ) := Fin m × Fin e × Fin r
abbrev Checks (m e r : ℕ) := Index m e r → K

def value {m e r : ℕ} (checks : Checks m e r) (s : Fin r → K)
    (test : Fin m) (row : Fin e) : K :=
  ∑ i, checks (test,row,i) * s i

def isZero {m e r : ℕ} (checks : Checks m e r) (s : Fin r → K) (test : Fin m) : Prop :=
  ∀ row, value checks s test row = 0

noncomputable def zeroTests {m e r : ℕ} (checks : Checks m e r) (s : Fin r → K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun test => isZero checks s test)

noncomputable def failingOn {m e r : ℕ} (s : Fin r → K) (A : Finset (Fin m)) :
    Finset (Checks m e r) := by
  classical
  exact Finset.univ.filter (fun checks => A ⊆ zeroTests checks s)

lemma fixedCoordinates_card {m e r : ℕ} (A : Finset (Fin m)) (i : Fin r) :
    Fintype.card {z : Index m e r // z.1 ∈ A ∧ z.2.2 = i} = A.card * e := by
  classical
  let reindex : {z : Index m e r // z.1 ∈ A ∧ z.2.2 = i} ≃ A × Fin e :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩,z.1.2.1)
      invFun := fun z => ⟨(z.1.1,z.2,i),z.1.2,rfl⟩
      left_inv := by
        rintro ⟨⟨j,k,u⟩,hj,hu⟩
        change u = i at hu
        subst u
        rfl
      right_inv := by rintro ⟨⟨j,hj⟩,k⟩; rfl }
  rw [Fintype.card_congr reindex, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

lemma failingOn_card {m e r : ℕ} {s : Fin r → K} (hs : s ≠ 0) (A : Finset (Fin m)) :
    (failingOn (e:=e) s A).card ≤ 3 ^ (m * e * r - A.card * e) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra none
    push Not at none
    exact hs (funext none)
  let fix := fun z : Index m e r => z.1 ∈ A ∧ z.2.2 = i
  let restr : failingOn (e:=e) s A → ({z : Index m e r // ¬fix z} → K) :=
    fun X v => X.1 v.1
  have hI : Function.Injective restr := by
    intro X Y same
    apply Subtype.ext
    funext z
    obtain ⟨test,row,u⟩ := z
    by_cases hz : fix (test,row,u)
    · have ht : test ∈ A := hz.1
      have hu : u = i := hz.2
      subst u
      have hX : test ∈ zeroTests X.1 s := (Finset.mem_filter.mp X.2).2 ht
      have hY : test ∈ zeroTests Y.1 s := (Finset.mem_filter.mp Y.2).2 ht
      unfold zeroTests at hX hY
      have zeroX : value X.1 s test row = 0 := (Finset.mem_filter.mp hX).2 row
      have zeroY : value Y.1 s test row = 0 := (Finset.mem_filter.mp hY).2 row
      have eq : (X.1 (test,row,i) - Y.1 (test,row,i)) * s i = 0 := by
        calc
          _ = ∑ j : Fin r, (X.1 (test,row,j) - Y.1 (test,row,j)) * s j := by
            symm
            apply Finset.sum_eq_single i
            · intro j _ hji
              have hmem : ¬fix (test,row,j) := fun p => hji p.2
              have he := congrFun same ⟨(test,row,j),hmem⟩
              change X.1 (test,row,j) = Y.1 (test,row,j) at he
              simp [he]
            · simp
          _ = 0 := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            change value X.1 s test row - value Y.1 s test row = 0
            rw [zeroX,zeroY,sub_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hi)
    · exact congrFun same ⟨(test,row,u),hz⟩
  have bound := Fintype.card_le_of_injective restr hI
  rw [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    fixedCoordinates_card A i] at bound
  simpa [Index, Nat.mul_assoc] using bound

noncomputable def samples (r : ℕ) : Finset (Fin r → K) :=
  Finset.univ.filter (fun s => s ≠ 0)

noncomputable def blocks (m tau : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard tau

noncomputable def rejected (m e r tau : ℕ) : Finset (Checks m e r) :=
  (samples r).biUnion (fun s => (blocks m tau).biUnion (failingOn s))

lemma blockCount (m tau : ℕ) : (blocks m tau).card ≤ 2 ^ m := by
  have hsub : blocks m tau ⊆ (Finset.univ : Finset (Fin m)).powerset := by
    intro S h
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  simpa [Finset.card_powerset] using Finset.card_le_card hsub

lemma sampleCount (r : ℕ) : (samples r).card ≤ 3 ^ r := by
  have card := Finset.card_le_univ (samples r)
  simpa [Fintype.card_fun, ZMod.card] using card

lemma rejected_card (m e r tau : ℕ) :
    (rejected m e r tau).card ≤ 3 ^ r * (2 ^ m * 3 ^ (m * e * r - tau * e)) := by
  classical
  refine (Finset.card_biUnion_le_card_mul (samples r) _ (2 ^ m * 3 ^ (m * e * r - tau * e)) ?_).trans ?_
  · intro s hs
    have nz : s ≠ 0 := (Finset.mem_filter.mp hs).2
    refine (Finset.card_biUnion_le_card_mul (blocks m tau) _ (3 ^ (m * e * r - tau * e)) ?_).trans ?_
    · intro A hA
      have card := (Finset.mem_powersetCard.mp hA).2
      simpa only [card] using failingOn_card (e:=e) nz A
    · exact Nat.mul_le_mul_right _ (blockCount m tau)
  · exact Nat.mul_le_mul_right _ (sampleCount r)

lemma cutoff_magnitude (r m : ℕ) (hm : 0 < m) :
    r + m < (m / 4 + 1) * (8 + 4 * (r / m)) := by
  have a := Nat.div_add_mod r m
  have hmod := Nat.mod_lt r hm
  have hm4 := Nat.div_add_mod m 4
  have hr : r + m < m * (r / m + 2) := by
    rw [Nat.mul_add, show m*2 = m+m by omega]
    omega
  have small : m < (m/4+1)*4 := by omega
  refine hr.trans ?_
  calc
    _ < ((m/4+1)*4)*(r/m+2) := Nat.mul_lt_mul_of_pos_right (k:=r/m+2) small (Nat.zero_lt_succ _)
    _ = _ := by ring

lemma goodSyndromeTests (r m : ℕ) (hm : 0 < m) :
    ∃ checks : Checks m (8+4*(r/m)) r,
      ∀ s : Fin r → K, s ≠ 0 → (zeroTests checks s).card ≤ m/4 := by
  classical
  by_cases hr : r = 0
  · subst r
    refine ⟨fun _ => 0, ?_⟩
    intro s nz
    exact (nz (funext fun i => Fin.elim0 i)).elim
  let e := 8+4*(r/m)
  let tau := m/4+1
  have ht : tau ≤ m := by dsimp [tau]; omega
  have tp : tau * e ≤ m * e * r := by
    exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_mul_of_pos_right _ (by omega))
  have small : r+m < tau*e := cutoff_magnitude r m hm
  have power : 3 ^ r * (2 ^ m * 3 ^ (m*e*r - tau*e)) < 3 ^ (m*e*r) := by
    calc
      _ ≤ 3 ^ r * (3 ^ m * 3 ^ (m*e*r - tau*e)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
      _ = 3 ^ (r+m + (m*e*r-tau*e)) := by rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have whole : (Finset.univ : Finset (Checks m e r)).card = 3 ^ (m*e*r) := by
    simp [Checks,Index,Fintype.card_fun,ZMod.card,Nat.mul_assoc]
  have smaller := (rejected_card m e r tau).trans_lt power
  rw [← whole] at smaller
  obtain ⟨checks,_,notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
  refine ⟨checks,?_⟩
  intro s hs
  by_contra excessive
  have room : tau ≤ (zeroTests checks s).card := by dsimp [tau]; omega
  obtain ⟨A,hA,cA⟩ := Finset.exists_subset_card_eq room
  apply notBad
  apply Finset.mem_biUnion.mpr
  refine ⟨s,by simp [samples,hs],Finset.mem_biUnion.mpr ?_⟩
  exact ⟨A,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,cA⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩⟩

end CachingSyndrome

namespace CachingProgram

open CachingGadget CachingPrimitives CachingRoutines CachingComputation CachingBlockMath BigOperators
abbrev K := ZMod 3

abbrev Reg (b d e : ℕ) :=
  Fin b ⊕ (Prefixes b ⊕ (Fin d ⊕ (Fin (d+1) ⊕ (Fin e ⊕ (Unit ⊕ Fin 2)))))

noncomputable instance regDecEq (b d e : ℕ) : DecidableEq (Reg b d e) := Classical.decEq _

def inputR {b d e : ℕ} (i : Fin b) : Reg b d e := .inl i
def cacheR {b d e : ℕ} (p : Prefixes b) : Reg b d e := .inr (.inl p)
def digitR {b d e : ℕ} (i : Fin d) : Reg b d e := .inr (.inr (.inl i))
def flagR {b d e : ℕ} (i : Fin (d+1)) : Reg b d e := .inr (.inr (.inr (.inl i)))
def accumR {b d e : ℕ} (i : Fin e) : Reg b d e := .inr (.inr (.inr (.inr (.inl i))))
def modeR {b d e : ℕ} : Reg b d e := .inr (.inr (.inr (.inr (.inr (.inl ())))))
def dummyR {b d e : ℕ} (i : Fin 2) : Reg b d e := .inr (.inr (.inr (.inr (.inr (.inr i)))))

def Kof : Color ≃ K := (ZMod.finEquiv 3).toEquiv
def trit (x : K) : Color := Kof.symm x

lemma Kof_trit (x : K) : Kof (trit x) = x := Kof.apply_symm_apply _
lemma trit_Kof (x : Color) : trit (Kof x) = x := Kof.symm_apply_apply _
lemma Kof_zero : Kof 0 = 0 := (ZMod.finEquiv 3).map_zero
lemma trit_zero : trit 0 = 0 := Kof.injective (by simp [Kof_trit,Kof_zero])

variable {t b d e : ℕ}

abbrev ProgOp := Operation (Reg b d e) (Fin t)
abbrev ProgCmd := Command (Reg b d e) (Fin t)

def zeroRow (b : ℕ) : Prefixes b := ⟨0,fun i => i.elim0⟩
def parentRow (i : Fin b) (a : Fin i.val → K) : Prefixes b := ⟨i.castSucc,a⟩
def childRow (i : Fin b) (a : Fin i.val → K) (c : K) : Prefixes b :=
  ⟨i.succ,Fin.snoc (α:=fun _ => K) a c⟩

def readPin (q : Fin (blockCount t b)) (i : Fin b) : ProgOp (t:=t) (b:=b) (d:=d) (e:=e) where
  a := inputR i
  b := dummyR 0
  c := dummyR 1
  ab := by simp [inputR,dummyR]
  ac := by simp [inputR,dummyR]
  bc := by simp [dummyR]
  pin := atPin (q,i)
  value := fun _ input => input

def zeroCell : ProgOp (t:=t) (b:=b) (d:=d) (e:=e) where
  a := cacheR (zeroRow b)
  b := dummyR 0
  c := dummyR 1
  ab := by simp [cacheR,dummyR]
  ac := by simp [cacheR,dummyR]
  bc := by simp [dummyR]
  pin := none
  value := fun _ _ => 0

def nextCell (i : Fin b) (a : Fin i.val → K) (c : K) : ProgOp (t:=t) (b:=b) (d:=d) (e:=e) where
  a := cacheR (childRow i a c)
  b := cacheR (parentRow i a)
  c := inputR i
  ab := by
    intro h
    have eq : (childRow i a c).1 = (parentRow i a).1 :=
      congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
    have n := congrArg Fin.val eq
    simp [childRow,parentRow] at n
  ac := by simp [cacheR,inputR]
  bc := by simp [cacheR,inputR]
  pin := none
  value := fun read _ => trit (Kof (read 1) + c*Kof (read 2))

def choiceDigit (i : Fin d) : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e) :=
  chooseColor (digitR i) (dummyR 0) (dummyR 1)
    (by simp [digitR,dummyR]) (by simp [digitR,dummyR]) (by simp [dummyR]) (fun _ => True) ⟨0,trivial⟩

def choiceMode : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e) :=
  chooseColor modeR (dummyR 0) (dummyR 1)
    (by simp [modeR,dummyR]) (by simp [modeR,dummyR]) (by simp [dummyR])
    (fun out => out = 0 ∨ out = 1) ⟨0,Or.inl rfl⟩

def nextFlag (i : Fin d) (c : Color) : ProgOp (t:=t) (b:=b) (d:=d) (e:=e) where
  a := flagR i.succ
  b := flagR i.castSucc
  c := digitR i
  ab := by
    intro h
    have eq : i.succ = i.castSucc := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
    have n := congrArg Fin.val eq
    simp at n
  ac := by simp [flagR,digitR]
  bc := by simp [flagR,digitR]
  pin := none
  value := fun read _ => if read 1 = 0 ∧ read 2 = c then 0 else 1

def addTest (test : Fin d → Color) (coeff : (Fin d → Color) → Fin e → Fin b → K) (i : Fin e) :
    ProgOp (t:=t) (b:=b) (d:=d) (e:=e) where
  a := accumR i
  b := flagR (Fin.last d)
  c := cacheR ⟨Fin.last b,coeff test i⟩
  ab := by simp [accumR,flagR]
  ac := by simp [accumR,cacheR]
  bc := by simp [flagR,cacheR]
  pin := none
  value := fun read _ => if read 1 = 0 then trit (Kof (read 0) + Kof (read 2)) else read 0

def finishTest (i : Fin e) : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e) :=
  allow (accumR i) modeR (dummyR 0)
    (by simp [accumR,modeR]) (by simp [accumR,dummyR]) (by simp [modeR,dummyR])
    none (fun read _ => read 1 = 0 ∨ read 0 = 0) ⟨fun _ => 0,0,Or.inl rfl⟩

noncomputable def enum (A : Type) [Fintype A] : List A := Finset.univ.toList

lemma enum_mem {A : Type} [Fintype A] (a : A) : a ∈ enum A := by simp [enum]
lemma enum_nodup (A : Type) [Fintype A] : (enum A).Nodup := Finset.nodup_toList _
lemma enum_length (A : Type) [Fintype A] : (enum A).length = Fintype.card A := by simp [enum]

noncomputable def layer (i : Fin b) : List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) :=
  (enum ((Fin i.val → K) × K)).map (fun (a,c) => nextCell i a c)

noncomputable def partialCells : (m : ℕ) → m ≤ b → List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e))
  | 0, _ => [zeroCell]
  | m+1, h => partialCells m (by omega) ++ layer ⟨m,by omega⟩

noncomputable def cells (b : ℕ) : List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) :=
  partialCells b (Nat.le_refl _)

def loads (q : Fin (blockCount t b)) : List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) :=
  (List.finRange b).map (readPin q)

def begins (d : ℕ) : List (ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) :=
  choiceMode :: (List.finRange d).map choiceDigit

def finishes (e : ℕ) : List (ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) :=
  (List.finRange e).map finishTest

def castPrefix {j : ℕ} (eq : j = d) (u : Fin j → Color) : Fin d → Color :=
  u ∘ Fin.cast eq.symm

noncomputable def visit (coeff : (Fin d → Color) → Fin e → Fin b → K) :
    (how : ℕ) → (j : ℕ) → j+how=d → (Fin j → Color) →
      List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e))
  | 0, j, eq, path =>
    (List.finRange e).map (addTest (castPrefix (by omega) path) coeff)
  | m+1, j, eq, path =>
    (List.finRange 3).flatMap (fun c =>
      nextFlag ⟨j,by omega⟩ c ::
      visit coeff m (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path c))

noncomputable def oneBlock (q : Fin (blockCount t b))
    (coeff : (Fin d → Color) → Fin e → Fin b → K) :
    List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) :=
  loads q ++ cells b ++ visit coeff d 0 (Nat.zero_add _) (fun i => i.elim0)

end CachingProgram

namespace CachingVisit

open CachingGadget CachingPrimitives CachingRoutines CachingComputation CachingBlockMath CachingProgram BigOperators

variable {t b d e : ℕ}
variable (x : Fin t → Color)
variable (coeff : (Fin d → Color) → Fin e → Fin b → CachingProgram.K)

lemma finRange_three : List.finRange 3 = [(0 : Color),1,2] := by decide

lemma visit_length (m j : ℕ) (eq : j+m=d) (path : Fin j → Color) :
    ((visit (t:=t) coeff m j eq path).length+2) ≤ (e+2)*3^m := by
  induction m generalizing j with
  | zero => simp [visit]
  | succ m ih =>
    rw [visit,finRange_three]
    simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil]
    have c0 := ih (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path 0)
    have c1 := ih (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path 1)
    have c2 := ih (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path 2)
    simp only [pow_succ,← Nat.mul_assoc]
    omega

lemma visit_targets (m j : ℕ) (eq : j+m=d) (path : Fin j → Color)
    (o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) (ho : o ∈ visit coeff m j eq path) :
    (∃ a : Fin e, o.a = accumR a) ∨ (∃ i : Fin (d+1), j < i.val ∧ o.a = flagR i) := by
  induction m generalizing j with
  | zero =>
    rw [visit] at ho
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ho
    exact Or.inl ⟨a,rfl⟩
  | succ m ih =>
    rw [visit] at ho
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ho
    rcases List.mem_cons.mp hc with rfl | deeper
    · exact Or.inr ⟨(⟨j,by omega⟩ : Fin d).succ, by simp, rfl⟩
    · rcases ih (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path c) deeper with ha | ⟨i,hi,h⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i,by omega,h⟩

lemma visit_preserve (m j : ℕ) (eq : j+m=d) (path : Fin j → Color)
    (s : State (Reg b d e)) (r : Reg b d e)
    (noAcc : ∀ a : Fin e, r ≠ accumR a)
    (noFlag : ∀ i : Fin (d+1), j < i.val → r ≠ flagR i) :
    evaluate (visit coeff m j eq path) x s r = s r := by
  apply preserve
  intro o ho
  rcases visit_targets coeff m j eq path o ho with ⟨a,h⟩ | ⟨i,hi,h⟩
  · exact h ▸ noAcc a
  · exact h ▸ noFlag i hi

def selected (s : State (Reg b d e)) : Fin d → Color := s ∘ digitR

def filler {j : ℕ} (path : Fin j → Color) (sel : Fin d → Color) (i : Fin d) : Color :=
  if h : i.val < j then path ⟨i.val,h⟩ else sel i

lemma filler_full {j : ℕ} (eq : j = d) (path : Fin j → Color) (sel : Fin d → Color) :
    filler path sel = castPrefix eq path := by
  subst j
  funext i
  simp [filler,castPrefix,i.isLt]

lemma filler_root (path : Fin 0 → Color) (sel : Fin d → Color) : filler path sel = sel := by
  funext i
  simp [filler]

lemma filler_child {j : ℕ} (hj : j < d) (path : Fin j → Color) (sel : Fin d → Color)
    (c : Color) (same : c = sel ⟨j,hj⟩) :
    filler (Fin.snoc (α:=fun _ => Color) path c) sel = filler path sel := by
  funext i
  unfold filler
  by_cases small : i.val < j
  · have more : i.val < j+1 := by omega
    rw [dif_pos more,dif_pos small]
    change Fin.snoc (α:=fun _ => Color) path c ((⟨i.val,small⟩ : Fin j).castSucc) = _
    exact Fin.snoc_castSucc (α:=fun _ => Color) c path ⟨i.val,small⟩
  · rw [dif_neg small]
    by_cases is : i.val = j
    · have more : i.val < j+1 := by omega
      rw [dif_pos more]
      have eq : i = (⟨j,hj⟩ : Fin d) := Fin.ext is
      have e : (⟨i.val,more⟩ : Fin (j+1)) = Fin.last j := Fin.ext is
      rw [e,Fin.snoc_last,same]
      exact congrArg sel eq.symm
    · exact dif_neg (by omega)

def leafCache (test : Fin d → Color) (i : Fin e) : Reg b d e :=
  cacheR ⟨Fin.last b, coeff test i⟩

def increment (old entry flag : Color) : Color :=
  if flag = 0 then trit (Kof old + Kof entry) else old

lemma leaf_effect (test : Fin d → Color) (i : Fin e) (s : State (Reg b d e)) :
    evaluate ((List.finRange e).map (addTest test coeff)) x s (accumR i) =
      increment (s (accumR i)) (s (leafCache coeff test i)) (s (flagR (Fin.last d))) := by
  let info (state : State (Reg b d e)) :=
    (state (accumR i),state (leafCache coeff test i),state (flagR (Fin.last d)))
  let upd (q : Color × Color × Color) := (increment q.1 q.2.1 q.2.2,q.2)
  have all : info (evaluate ((List.finRange e).flatMap fun z => [addTest test coeff z]) x s) =
      upd (info s) := by
    apply eval_nonmatch _ _ i (List.nodup_finRange e) (List.mem_finRange i)
    · intro a ha ne state
      change info ((addTest test coeff a).apply x state) = info state
      unfold info
      rw [Operation.same _ _ _ (accumR i) (by
          simpa [addTest,accumR] using ne.symm),
        Operation.same _ _ _ (leafCache coeff test i) (by simp [leafCache,addTest,accumR,cacheR]),
        Operation.same _ _ _ (flagR (Fin.last d)) (by simp [addTest,accumR,flagR])]
    · intro state
      change info ((addTest test coeff i).apply x state) = upd (info state)
      unfold info upd
      rw [show ((addTest test coeff i).apply x state) (accumR i) =
          increment (state (accumR i)) (state (leafCache coeff test i)) (state (flagR (Fin.last d))) from
          (addTest test coeff i).target x state,
        Operation.same _ _ _ (leafCache coeff test i) (by simp [leafCache,addTest,accumR,cacheR]),
        Operation.same _ _ _ (flagR (Fin.last d)) (by simp [addTest,accumR,flagR])]
  have e : (List.finRange e).flatMap (fun z => [addTest (t:=t) test coeff z]) =
      (List.finRange e).map (addTest (t:=t) test coeff) := by rw [← List.map_eq_flatMap]
  rw [e] at all
  exact congrArg Prod.fst all

lemma flag_injective : Function.Injective (flagR (b:=b) (d:=d) (e:=e)) := by
  intro i j h
  simpa [flagR] using h

lemma visit_effect (m j : ℕ) (eq : j+m=d) (path : Fin j → Color)
    (s : State (Reg b d e)) (i : Fin e) :
    evaluate (visit coeff m j eq path) x s (accumR i) =
      increment (s (accumR i)) (s (leafCache coeff (filler path (selected s)) i))
        (s (flagR ⟨j,by omega⟩)) := by
  induction m generalizing j s with
  | zero =>
    have ej : j=d := by omega
    subst j
    rw [visit,filler_full rfl]
    exact leaf_effect x coeff _ i s
  | succ m ih =>
    let atDigit : Fin d := ⟨j,by omega⟩
    let parent : Reg b d e := flagR atDigit.castSucc
    let child (c : Color) := nextFlag (b:=b) (e:=e) (t:=t) atDigit c ::
      visit coeff m (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path c)
    let chosen := selected s atDigit
    let hold (state : State (Reg b d e)) :=
      state parent = s parent ∧ selected state = selected s ∧
      ∀ p : Prefixes b, state (cacheR p) = s (cacheR p)
    have fixed (c : Color) (state : State (Reg b d e)) (r : Reg b d e)
        (noAcc : ∀ a : Fin e, r ≠ accumR a)
        (noLater : ∀ h : Fin (d+1), j < h.val → r ≠ flagR h) :
        evaluate (child c) x state r = state r := by
      unfold child
      rw [evaluate_cons, visit_preserve x coeff _ _ _ _ _ r noAcc (fun k hk => noLater k (by omega))]
      exact (nextFlag atDigit c).same x state r (noLater atDigit.succ (by simp [atDigit]))
    have stable (c : Color) (state : State (Reg b d e)) (h : hold state) :
        hold (evaluate (child c) x state) := by
      refine ⟨?_,?_,?_⟩
      · rw [fixed c state parent (by intro a; simp [parent,flagR,accumR]) (by
            intro k hk same
            have e := congrArg Fin.val (flag_injective same)
            change j = k.val at e
            omega), h.1]
      · funext k
        change evaluate (child c) x state (digitR k) = selected s k
        rw [fixed c state (digitR k) (by intro a; simp [digitR,accumR])
          (by intro k hk; simp [digitR,flagR])]
        exact congrFun h.2.1 k
      · intro p
        rw [fixed c state (cacheR p) (by intro a; simp [cacheR,accumR])
          (by intro k hk; simp [cacheR,flagR]),h.2.2]
    have branch (c : Color) (state : State (Reg b d e)) (h : hold state) :
        evaluate (child c) x state (accumR i) =
          if s parent = 0 ∧ chosen = c then
            trit (Kof (state (accumR i)) +
              Kof (s (leafCache coeff (filler (Fin.snoc (α:=fun _ => Color) path c) (selected s)) i)))
          else state (accumR i) := by
      let o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e) := nextFlag atDigit c
      let q := o.apply x state
      have qadd : q (accumR i) = state (accumR i) := o.same x state _
        (by simp [o,nextFlag,accumR,flagR])
      have qcache (z : Prefixes b) : q (cacheR z) = s (cacheR z) :=
        (o.same x state _ (by simp [o,nextFlag,cacheR,flagR])).trans (h.2.2 z)
      have qsel : selected q = selected s := by
        funext k
        exact (o.same x state (digitR k) (by simp [o,nextFlag,digitR,flagR])).trans
          (congrFun h.2.1 k)
      have qflag : q (flagR atDigit.succ) = if s parent = 0 ∧ chosen = c then 0 else 1 := by
        have value : q (flagR atDigit.succ) =
            if state parent = 0 ∧ selected state atDigit = c then 0 else 1 := o.target x state
        rw [value,h.1,h.2.1]
      change evaluate (visit coeff m (j+1) _ _) x q (accumR i) = _
      rw [ih (j+1) (by omega) (Fin.snoc (α:=fun _ => Color) path c) q,qadd,qsel]
      change increment (state (accumR i)) (q (cacheR _)) (q (flagR atDigit.succ)) = _
      rw [qcache,qflag]
      by_cases h : s parent = 0 ∧ chosen = c <;> simp [increment,h,leafCache]
    change evaluate ((List.finRange 3).flatMap child) x s (accumR i) = _
    have changeOnly (state : State (Reg b d e)) (h : hold state) :
        evaluate (child chosen) x state (accumR i) =
          increment (state (accumR i)) (s (leafCache coeff (filler path (selected s)) i)) (s parent) := by
      rw [branch chosen state h, filler_child atDigit.isLt _ _ chosen rfl]
      simp [increment]
    have eqEffect := eval_nonmatch_at child (List.finRange 3) chosen
      (List.nodup_finRange 3) (List.mem_finRange chosen) x hold (fun st => st (accumR i))
      (fun c _ => stable c) (fun c _ diff state h => by
        rw [branch c state h, if_neg (fun h => diff h.2.symm)])
      (fun a => increment a (s (leafCache coeff (filler path (selected s)) i)) (s parent))
      changeOnly s ⟨rfl,rfl,fun _ => rfl⟩
    exact eqEffect

end CachingVisit

namespace CachingCacheSemantics

open CachingGadget CachingPrimitives CachingRoutines CachingComputation
open CachingBlockMath CachingProgram CachingVisit BigOperators

variable {t b d e : ℕ}
variable (x : Fin t → Color)

lemma cacheR_inj : Function.Injective (cacheR (b:=b) (d:=d) (e:=e)) := by
  intro a b h
  simpa [cacheR] using h

lemma child_inj (i : Fin b) :
    Function.Injective (fun p : (Fin i.val → CachingProgram.K) × CachingProgram.K =>
      childRow i p.1 p.2) := by
  rintro ⟨a,c⟩ ⟨a',c'⟩ h
  have f : Fin.snoc (α:=fun _ => CachingProgram.K) a c =
      Fin.snoc (α:=fun _ => CachingProgram.K) a' c' := by
    simpa [childRow] using h
  apply Prod.ext
  · funext j
    exact (Fin.snoc_castSucc (α:=fun _ => CachingProgram.K) c a j).symm.trans
      ((congrFun f j.castSucc).trans (Fin.snoc_castSucc (α:=fun _ => CachingProgram.K) c' a' j))
  · simpa only [Fin.snoc_last] using congrFun f (Fin.last i.val)

lemma layer_effect (i : Fin b) (a : Fin i.val → CachingProgram.K) (c : CachingProgram.K)
    (s : State (Reg b d e)) :
    evaluate (layer i) x s (cacheR (childRow i a c)) =
      trit (Kof (s (cacheR (parentRow i a))) + c*Kof (s (inputR i))) := by
  let target : Reg b d e := cacheR (childRow i a c)
  let parent : Reg b d e := cacheR (parentRow i a)
  let input : Reg b d e := inputR i
  let info (state : State (Reg b d e)) := (state target,state parent,state input)
  let upd (q : Color × Color × Color) := (trit (Kof q.2.1+c*Kof q.2.2),q.2)
  let ops (v : (Fin i.val → CachingProgram.K) × CachingProgram.K) :=
    [nextCell (t:=t) (d:=d) (e:=e) i v.1 v.2]
  have distinctParent (v : (Fin i.val → CachingProgram.K) × CachingProgram.K) :
      parent ≠ (nextCell (t:=t) i v.1 v.2).a := by
    intro eq
    have equal := congrArg Fin.val (congrArg Sigma.fst (cacheR_inj eq))
    simp [parent,nextCell,parentRow,childRow] at equal
  have all : info (evaluate ((enum ((Fin i.val → CachingProgram.K) × CachingProgram.K)).flatMap ops) x s) =
      upd (info s) := by
    classical
    apply eval_nonmatch _ _ (a,c) (enum_nodup _) (enum_mem _)
    · intro v hv ne state
      change info ((nextCell (t:=t) i v.1 v.2).apply x state) = info state
      have diff : target ≠ (nextCell (t:=t) i v.1 v.2).a :=
        fun h => ne ((child_inj i (cacheR_inj h)).symm)
      unfold info
      rw [Operation.same _ _ _ _ diff,Operation.same _ _ _ _ (distinctParent v),
        Operation.same _ _ _ input (by simp [input,nextCell,inputR,cacheR])]
    · intro state
      change info ((nextCell (t:=t) i a c).apply x state) = upd (info state)
      unfold info upd
      rw [show ((nextCell (t:=t) i a c).apply x state) target =
          trit (Kof (state parent) + c*Kof (state input)) from (nextCell i a c).target x state,
        Operation.same _ _ _ _ (distinctParent (a,c)),
        Operation.same _ _ _ input (by simp [input,nextCell,inputR,cacheR])]
  have els : (enum ((Fin i.val → CachingProgram.K) × CachingProgram.K)).flatMap ops =
      layer (t:=t) (d:=d) (e:=e) i := by
    unfold ops layer
    rw [← List.map_eq_flatMap]
  rw [els] at all
  exact congrArg Prod.fst all

lemma layer_size (i : Fin b) :
    (layer (t:=t) (d:=d) (e:=e) i).length = 3^(i.val+1) := by
  simp [layer,enum_length,Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_succ]

lemma cells_size (n : ℕ) (h : n ≤ b) :
    (partialCells (t:=t) (b:=b) (d:=d) (e:=e) n h).length ≤ 2*3^n := by
  induction n with
  | zero => simp [partialCells]
  | succ n ih =>
    rw [partialCells,List.length_append,layer_size]
    have p := ih (by omega)
    simp only [Fin.val_mk,pow_succ] at *
    omega

lemma cell_targets (n : ℕ) (h : n ≤ b) (o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e))
    (here : o ∈ partialCells n h) : ∃ p : Prefixes b, o.a = cacheR p := by
  induction n with
  | zero =>
    have oeq : o = zeroCell := by simpa [partialCells] using here
    subst o
    exact ⟨_,rfl⟩
  | succ n ih =>
    rw [partialCells,List.mem_append] at here
    rcases here with earlier | atLayer
    · exact ih (by omega) earlier
    · unfold layer at atLayer
      obtain ⟨⟨a,c⟩,_,rfl⟩ := List.mem_map.mp atLayer
      exact ⟨_,rfl⟩

lemma layers_preserve (n : ℕ) (hn : n ≤ b) (s : State (Reg b d e)) (r : Reg b d e)
    (none : ∀ p : Prefixes b, r ≠ cacheR p) :
    evaluate (partialCells n hn) x s r = s r := by
  apply preserve
  intro i hi
  obtain ⟨p,eq⟩ := cell_targets n hn i hi
  exact eq ▸ none p

def dot (p : Prefixes b) (X : Fin b → CachingProgram.K) : CachingProgram.K :=
  ∑ i : Fin p.1.val, p.2 i * X ⟨i.val,by omega⟩

lemma dot_child (i : Fin b) (a : Fin i.val → CachingProgram.K) (c : CachingProgram.K)
    (xs : Fin b → CachingProgram.K) :
    dot (childRow i a c) xs = dot (parentRow i a) xs + c * xs i := by
  unfold dot
  change (∑ r : Fin (i.val+1), Fin.snoc (α:=fun _ => CachingProgram.K) a c r *
    xs ⟨r.val,by omega⟩) = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

lemma cells_correct (n : ℕ) (hn : n ≤ b) (s : State (Reg b d e))
    (p : Prefixes b) (level : p.1.val ≤ n) :
    evaluate (partialCells n hn) x s (cacheR p) =
      trit (dot p (fun i => Kof (s (inputR i)))) := by
  induction n generalizing p with
  | zero =>
    have zero : p = zeroRow b := by
      rcases p with ⟨j,v⟩
      have j0 : j = 0 := Fin.ext (by change j.val = 0; exact Nat.eq_zero_of_le_zero level)
      subst j
      exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
    subst p
    rw [partialCells,evaluate_cons]
    have out := (zeroCell (t:=t) (b:=b) (d:=d) (e:=e)).target x s
    have hd : dot (zeroRow b) (fun i => Kof (s (inputR i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact i.elim0
    exact out.trans (by rw [hd,trit_zero]; rfl)
  | succ n ih =>
    rw [partialCells,evaluate_append]
    let i : Fin b := ⟨n,hn⟩
    let before := evaluate (partialCells n (Nat.le_of_succ_le hn)) x s
    by_cases h : p.1.val ≤ n
    · rw [show evaluate (layer i) x before (cacheR p) = before (cacheR p) by
        apply preserve
        intro o ho
        obtain ⟨⟨a,c⟩,_,rfl⟩ := List.mem_map.mp ho
        intro same
        have eq := congrArg Fin.val (congrArg Sigma.fst (cacheR_inj same))
        change p.1.val = n+1 at eq
        omega]
      exact ih (by omega) p h
    · have el : p.1 = i.succ := Fin.ext (by change p.1.val = n+1; omega)
      rcases p with ⟨q,values⟩
      change q = i.succ at el
      subst q
      let a : Fin i.val → CachingProgram.K := values ∘ Fin.castSucc
      let c : CachingProgram.K := values (Fin.last i.val)
      have eRow : (⟨i.succ,values⟩ : Prefixes b) = childRow i a c := by
        have word : Fin.snoc (α:=fun _ => CachingProgram.K) a c = values := by
          apply Fin.snoc_init_self
        exact (congrArg (Sigma.mk i.succ) word).symm
      rw [eRow,layer_effect]
      have par := ih (by omega) (parentRow i a) (by rfl)
      change before (cacheR (parentRow i a)) = _ at par
      have input : before (inputR i) = s (inputR i) :=
        layers_preserve x n (by omega) s _ (fun _ => by simp [inputR,cacheR])
      change trit (Kof (before (cacheR (parentRow i a))) + c*Kof (before (inputR i))) =
        trit (dot (childRow i a c) (fun i => Kof (s (inputR i))))
      rw [par,input,Kof_trit,dot_child]

lemma loads_preserve (q : Fin (blockCount t b)) (s : State (Reg b d e)) (r : Reg b d e)
    (none : ∀ i : Fin b, r ≠ inputR i) :
    evaluate (loads q) x s r = s r := by
  apply preserve
  intro op hop
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hop
  exact none i

lemma loads_correct (q : Fin (blockCount t b)) (s : State (Reg b d e)) (i : Fin b) :
    evaluate (loads q) x s (inputR i) = ((atPin (q,i)).map x).getD 0 := by
  have expr : (List.finRange b).flatMap (fun j => [readPin (d:=d) (e:=e) q j]) =
      loads (d:=d) (e:=e) q := by unfold loads; rw [← List.map_eq_flatMap]
  rw [← expr]
  apply eval_nonmatch (fun j => [readPin q j]) _ i (List.nodup_finRange b) (List.mem_finRange i) x
    (fun st => st (inputR i)) ?_ (fun _ => ((atPin (q,i)).map x).getD 0) ?_ s
  · intro j _ ne st
    exact (readPin q j).same x st (inputR i) (by simpa [readPin,inputR] using ne.symm)
  · intro st
    exact (readPin q i).target x st

end CachingCacheSemantics

namespace CachingProgramSemantics

open CachingGadget CachingPrimitives CachingRoutines CachingComputation
open CachingBlockMath CachingProgram CachingVisit CachingCacheSemantics BigOperators

variable {t b d e : ℕ}
variable (x : Fin t → Color)

abbrev Dots := Fin (blockCount t b) → (Fin d → Color) → Fin e → Fin b → CachingProgram.K

def contribution (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e))
    (q : Fin (blockCount t b)) (sel : Fin d → Color) (i : Fin e) : CachingProgram.K :=
  ∑ j : Fin b, coeff q sel i j * Kof (((atPin (q,j)).map x).getD 0)

lemma block_stays (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (q : Fin (blockCount t b))
    (s : State (Reg b d e)) (r : Reg b d e)
    (noPin : ∀ i : Fin b, r ≠ inputR i)
    (noCell : ∀ p : Prefixes b, r ≠ cacheR p)
    (noAcc : ∀ a : Fin e, r ≠ accumR a)
    (noFlag : ∀ i : Fin (d+1), 0 < i.val → r ≠ flagR i) :
    evaluate (oneBlock q (coeff q)) x s r = s r := by
  unfold oneBlock cells
  simp only [evaluate_append]
  rw [visit_preserve x (coeff q) _ _ _ _ _ r noAcc noFlag,
    layers_preserve x _ _ _ r noCell,loads_preserve x q s r noPin]

lemma block_selected (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (q : Fin (blockCount t b))
    (s : State (Reg b d e)) :
    selected (evaluate (oneBlock q (coeff q)) x s) = selected s := by
  funext j
  exact block_stays x coeff q s (digitR j)
    (by intro i; simp [digitR,inputR]) (by intro p; simp [digitR,cacheR])
    (by intro a; simp [digitR,accumR]) (by intro i _; simp [digitR,flagR])

lemma block_flag (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (q : Fin (blockCount t b))
    (s : State (Reg b d e)) :
    evaluate (oneBlock q (coeff q)) x s (flagR 0) = s (flagR 0) := by
  apply block_stays x coeff q s
  · intro i; simp [flagR,inputR]
  · intro p; simp [flagR,cacheR]
  · intro a; simp [flagR,accumR]
  · intro j pos eq
    have h := congrArg Fin.val (flag_injective eq)
    change 0 = j.val at h
    omega

lemma block_mode (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (q : Fin (blockCount t b))
    (s : State (Reg b d e)) :
    evaluate (oneBlock q (coeff q)) x s modeR = s modeR := by
  apply block_stays x coeff q s
  · intro i; simp [modeR,inputR]
  · intro p; simp [modeR,cacheR]
  · intro a; simp [modeR,accumR]
  · intro j _; simp [modeR,flagR]

lemma block_accum (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (q : Fin (blockCount t b))
    (s : State (Reg b d e)) (root : s (flagR 0) = 0) (i : Fin e) :
    Kof (evaluate (oneBlock q (coeff q)) x s (accumR i)) =
      Kof (s (accumR i)) + contribution x coeff q (selected s) i := by
  let u := evaluate (loads q) x s
  let v := evaluate (partialCells b (Nat.le_refl _)) x u
  have flag : v (flagR 0) = 0 := by
    change evaluate (partialCells b (Nat.le_refl _)) x u (flagR 0) = _
    rw [layers_preserve x _ _ _ _ (by intro p; simp [flagR,cacheR])]
    exact (loads_preserve x q s _ (by intro j; simp [flagR,inputR])).trans root
  have add : v (accumR i) = s (accumR i) := by
    change evaluate (partialCells b (Nat.le_refl _)) x u (accumR i) = _
    rw [layers_preserve x _ _ _ _ (by intro p; simp [accumR,cacheR])]
    exact loads_preserve x q s _ (by intro j; simp [accumR,inputR])
  have sel : selected v = selected s := by
    funext j
    change evaluate (partialCells b (Nat.le_refl _)) x u (digitR j) = _
    rw [layers_preserve x _ _ _ _ (by intro p; simp [digitR,cacheR])]
    exact loads_preserve x q s _ (by intro l; simp [digitR,inputR])
  have cached : Kof (v (leafCache (coeff q) (selected s) i)) =
      contribution x coeff q (selected s) i := by
    unfold leafCache
    change Kof (evaluate (partialCells b (Nat.le_refl _)) x u
      (cacheR ⟨Fin.last b, coeff q (selected s) i⟩)) = _
    rw [cells_correct x _ _ _ _ (by simp),Kof_trit]
    unfold dot contribution
    apply Finset.sum_congr rfl
    intro j _
    change coeff q (selected s) i j * Kof (u (inputR j)) = _
    rw [show u (inputR j) = ((atPin (q,j)).map x).getD 0 from loads_correct x q s j]
  unfold oneBlock cells
  simp only [evaluate_append]
  change Kof (evaluate (visit (coeff q) d 0 _ _) x v (accumR i)) = _
  rw [visit_effect, filler_root,sel]
  change Kof (increment (v (accumR i)) (v (leafCache (coeff q) (selected s) i)) (v (flagR 0))) = _
  rw [flag,add]
  simp only [increment,ite_true,Kof_trit]
  rw [cached]

noncomputable def blockOps (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e))
    (L : List (Fin (blockCount t b))) : List (ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) :=
  L.flatMap (fun q => oneBlock q (coeff q))

lemma folds_blocks (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (L : List (Fin (blockCount t b)))
    (s : State (Reg b d e)) (root : s (flagR 0) = 0) :
    let final := evaluate (blockOps coeff L) x s
    selected final = selected s ∧ final modeR = s modeR ∧ final (flagR 0) = 0 ∧
    ∀ i, Kof (final (accumR i)) = Kof (s (accumR i)) +
      (L.map (fun q => contribution x coeff q (selected s) i)).sum := by
  induction L generalizing s with
  | nil => exact ⟨rfl,rfl,root,by intro i; simp [blockOps,evaluate]⟩
  | cons q L ih =>
    let next := evaluate (oneBlock q (coeff q)) x s
    have sel : selected next = selected s := block_selected x coeff q s
    have mode : next modeR = s modeR := block_mode x coeff q s
    have flag : next (flagR 0) = 0 := (block_flag x coeff q s).trans root
    have acc i := block_accum x coeff q s root i
    have nextIH := ih next flag
    simp only [blockOps,List.flatMap_cons,evaluate_append,List.map_cons,List.sum_cons] at *
    refine ⟨nextIH.1.trans sel,nextIH.2.1.trans mode,nextIH.2.2.1,fun i => ?_⟩
    rw [nextIH.2.2.2 i,acc i,sel,add_assoc]

lemma finishes_exec (L : List (Fin e)) (a z : State (Reg b d e)) :
    Exec x (L.map (finishTest (t:=t) (b:=b) (d:=d))) a z ↔
      z = a ∧ ∀ i ∈ L, a modeR = 0 ∨ a (accumR i) = 0 := by
  induction L generalizing a with
  | nil => simp [Exec,eq_comm]
  | cons i L ih =>
    simp only [List.map_cons,Exec,ih]
    have one (u : State (Reg b d e)) :
        (finishTest i).step x a u ↔ u=a ∧ (a modeR=0 ∨ a (accumR i)=0) :=
      allow_step _ _ _ _ _ _ _ _ _ x _ _
    constructor
    · rintro ⟨u,oneStep,endEq,rest⟩
      obtain ⟨rfl,pass⟩ := (one u).1 oneStep
      exact ⟨endEq,fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ pass) (rest j)⟩
    · rintro ⟨eq,all⟩
      exact ⟨a,(one a).2 ⟨rfl,all _ (List.mem_cons_self ..)⟩,eq,
        fun j hj => all j (List.mem_cons_of_mem _ hj)⟩

def modeColor (m : Bool) : Color := if m then 1 else 0

def seedState (mode : Bool) (sel : Fin d → Color) : State (Reg b d e)
  | .inr (.inr (.inl i)) => sel i
  | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => modeColor mode
  | _ => 0

lemma digit_exec (L : List (Fin d)) (a z : State (Reg b d e)) :
    Exec x (L.map (choiceDigit (t:=t) (b:=b) (e:=e))) a z ↔
      (∀ i : Fin d, i ∉ L → z (digitR i) = a (digitR i)) ∧
      (∀ r : Reg b d e, (∀ i : Fin d, r ≠ digitR i) → z r = a r) := by
  induction L generalizing a with
  | nil =>
    constructor
    · intro eq
      change a=z at eq
      subst z
      exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    · rintro ⟨noDig,noOther⟩
      change a=z
      funext r
      by_cases dig : ∃ i, r = digitR i
      · obtain ⟨i,rfl⟩ := dig
        exact (noDig i (by simp)).symm
      · exact (noOther r (fun i eq => dig ⟨i,eq⟩)).symm
  | cons i L ih =>
    simp only [List.map_cons,Exec,ih]
    have step (mid : State (Reg b d e)) :
        (choiceDigit i).step x a mid ↔ ∃ c : Color, mid = update a (digitR i) c := by
      change (chooseColor _ _ _ _ _ _ (fun _ => True) _).step x a mid ↔ _
      exact (choose_step _ _ _ _ _ _ _ _ _ _ _).trans (by simp)
    simp only [step]
    constructor
    · rintro ⟨m,⟨c,rfl⟩,digit,other⟩
      refine ⟨?_,?_⟩
      · intro j hj
        simp only [List.mem_cons,not_or] at hj
        rw [digit j hj.2,update,Function.update_of_ne (by simpa [digitR] using hj.1)]
      · intro r hr
        rw [other r hr,update,Function.update_of_ne (hr i)]
    · rintro ⟨digit,other⟩
      refine ⟨update a (digitR i) (z (digitR i)),⟨z (digitR i),rfl⟩,?_,?_⟩
      · intro j mem
        by_cases eq : j=i
        · subst j
          simp [update]
        · rw [update,Function.update_of_ne (by simpa [digitR] using eq)]
          exact digit j (by simp [eq,mem])
      · intro r hr
        rw [update,Function.update_of_ne (hr i)]
        exact other r hr

lemma begins_exec (z : State (Reg b d e)) :
    Exec x (begins (t:=t) (b:=b) (e:=e) d) (fun _ => 0) z ↔
      ∃ mode : Bool, ∃ sel : Fin d → Color, z = seedState mode sel := by
  unfold begins
  simp only [Exec,digit_exec,List.mem_finRange,not_true_eq_false,false_implies,forall_const,true_and]
  have sample (mid : State (Reg b d e)) :
      choiceMode.step x (fun _ => 0) mid ↔
        ∃ mode : Bool, mid = update (fun _ => 0) modeR (modeColor mode) := by
    change (chooseColor _ _ _ _ _ _ (fun out => out = 0 ∨ out = 1) _).step x (fun _ => 0) mid ↔ _
    refine (choose_step _ _ _ _ _ _ _ _ _ _ _).trans ?_
    constructor
    · rintro ⟨color,ok,rfl⟩
      rcases ok with rfl | rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · rintro ⟨m,rfl⟩
      exact ⟨modeColor m,by cases m <;> simp [modeColor],rfl⟩
  simp only [sample]
  constructor
  · rintro ⟨mid,⟨m,rfl⟩,_,other⟩
    refine ⟨m,selected z,funext fun r => ?_⟩
    rcases r with j | p | j | j | j | ⟨⟩ | j
    all_goals first | rfl | exact (other _ (by intro i; simp [digitR])).trans (by
        simp [modeR,update,seedState])
  · rintro ⟨m,sel,rfl⟩
    refine ⟨update (fun _ => 0) modeR (modeColor m),⟨m,rfl⟩,fun _ => trivial,?_⟩
    intro r hr
    rcases r with j | p | j | j | j | ⟨⟩ | j
    all_goals first | exact False.elim (hr _ rfl) | simp [modeR,update,seedState]

noncomputable def program (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    List (ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) :=
  begins d ++ ((blockOps coeff (List.finRange (blockCount t b))).map Operation.command ++ finishes e)

def testsOK (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (m : Bool) (sel : Fin d → Color) : Prop :=
  m = false ∨ ∀ i : Fin e, ∑ q : Fin (blockCount t b), contribution x coeff q sel i = 0

lemma block_sum (f : Fin (blockCount t b) → CachingProgram.K) :
    ((List.finRange (blockCount t b)).map f).sum = ∑ q, f q := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

lemma program_exec (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (z : State (Reg b d e)) :
    Exec x (program coeff) (fun _ => 0) z ↔
      ∃ m : Bool, ∃ sel : Fin d → Color, testsOK x coeff m sel ∧
      z = evaluate (blockOps coeff (List.finRange (blockCount t b))) x (seedState m sel) := by
  unfold program
  simp only [exec_append,exec_map,begins_exec,finishes,finishes_exec,List.mem_finRange,true_implies]
  let ops := blockOps coeff (List.finRange (blockCount t b))
  have cond (m : Bool) (sel : Fin d → Color) :
      (∀ i : Fin e, evaluate ops x (seedState m sel) modeR = 0 ∨
        evaluate ops x (seedState m sel) (accumR i) = 0) ↔ testsOK x coeff m sel := by
    have h := folds_blocks x coeff (List.finRange (blockCount t b)) (seedState m sel) rfl
    have hmode : evaluate ops x (seedState m sel) modeR = modeColor m := h.2.1
    have hcost (i : Fin e) : Kof (evaluate ops x (seedState m sel) (accumR i)) =
        ∑ q, contribution x coeff q sel i := by
      rw [show Kof (evaluate ops x (seedState m sel) (accumR i)) =
          Kof 0 + ((List.finRange (blockCount t b)).map (fun q => contribution x coeff q sel i)).sum
        from h.2.2.2 i, Kof_zero,zero_add,block_sum]
    cases m
    · simp [testsOK,hmode,modeColor]
    · simp only [testsOK,Bool.true_eq_false,false_or,hmode,modeColor,ite_true]
      constructor
      · intro ok i
        have h0 := (ok i).resolve_left (by decide)
        have sum := hcost i
        rw [h0,Kof_zero] at sum
        exact sum.symm
      · intro ok i
        right
        apply Kof.injective
        rw [hcost,ok,Kof_zero]
  constructor
  · rintro ⟨u,⟨m,sel,rfl⟩,v,rfl,zEq,h⟩
    exact ⟨m,sel,(cond _ _).1 h,zEq⟩
  · rintro ⟨m,sel,h,rfl⟩
    exact ⟨_,⟨m,sel,rfl⟩,_,rfl,rfl,(cond _ _).2 h⟩

end CachingProgramSemantics

namespace CachingChronology

open CachingGadget CachingPrimitives CachingRoutines CachingComputation
open CachingBlockMath CachingProgram CachingVisit CachingCacheSemantics CachingProgramSemantics

variable {t b d e : ℕ}

lemma finRange_sorted (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_get]
  intro i j h
  simpa using h

lemma beginning_target (C : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) (h : C ∈ begins d) :
    C.slots 0 = modeR ∨ ∃ j : Fin d, C.slots 0 = digitR j := by
  rw [begins,List.mem_cons] at h
  rcases h with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨j,rfl⟩

lemma begin_distinct : (begins (t:=t) (b:=b) (e:=e) d).Pairwise
    (fun a b => a.slots 0 ≠ b.slots 0) := by
  rw [begins,List.pairwise_cons]
  constructor
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    change modeR ≠ digitR j
    simp [modeR,digitR]
  · rw [List.pairwise_map]
    refine (finRange_sorted d).imp ?_
    intro i j less
    change digitR i ≠ digitR j
    simpa [digitR] using less.ne

lemma body_target (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e))
    (h : o ∈ blockOps coeff (List.finRange (blockCount t b))) :
    (∃ i : Fin b, o.a = inputR i) ∨ (∃ p : Prefixes b, o.a = cacheR p) ∨
    (∃ i : Fin e, o.a = accumR i) ∨ (∃ i : Fin (d+1), o.a = flagR i) := by
  unfold blockOps at h
  obtain ⟨q,_,p⟩ := List.mem_flatMap.mp h
  simp only [oneBlock,List.mem_append] at p
  rcases p with (p | p) | p
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
    exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (Or.inl (cell_targets b _ o p))
  · rcases visit_targets (coeff q) d 0 _ _ o p with h | ⟨i,_,eq⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨i,eq⟩))

lemma afterSingle (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e))
    (C : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e))
    (h : C ∈ (blockOps coeff (List.finRange (blockCount t b))).map Operation.command ++ finishes e) :
    Command.singleOutcome C ∧ C.slots 0 ≠ modeR ∧ ∀ i : Fin d, C.slots 0 ≠ digitR i := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
    refine ⟨o.unique,?_⟩
    rcases body_target coeff o ho with ⟨i,eq⟩ | ⟨p,eq⟩ | ⟨i,eq⟩ | ⟨i,eq⟩
    all_goals change o.a ≠ modeR ∧ ∀ i : Fin d, o.a ≠ digitR i
    all_goals simp [eq,modeR,digitR,inputR,cacheR,accumR,flagR]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    refine ⟨allow_unique _ _ _ _ _ _ _ _ _,?_⟩
    change accumR i ≠ modeR ∧ ∀ i' : Fin d, accumR i ≠ digitR i'
    simp [accumR,modeR,digitR]

lemma separation (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    (program coeff).Pairwise
      (fun a b => Command.singleOutcome a ∨ a.slots 0 ≠ b.slots 0) := by
  rw [program,List.pairwise_append]
  refine ⟨(begin_distinct (t:=t) (b:=b) (d:=d) (e:=e)).imp (fun h => Or.inr h),?_,?_⟩
  · exact List.pairwise_of_forall_mem_list (fun a ha _ _ => Or.inl (afterSingle coeff a ha).1)
  · intro a ha c hc
    right
    have safe := afterSingle coeff c hc
    rcases beginning_target a ha with eq | ⟨i,eq⟩
    · exact eq ▸ safe.2.1.symm
    · exact eq ▸ (safe.2.2 i).symm

lemma after_value {R I : Type} (L : List (Command R I)) (x : I → Color)
    (S : Fin (L.length+1) → State R) (hS : Timeline L x S)
    (j : Fin L.length) (r : R)
    (stable : ∀ i : Fin L.length, j < i → (L.get i).slots 0 ≠ r) :
    S (Fin.last L.length) r = S j.succ r := by
  have go (i : ℕ) (hi : i ≤ L.length) (lo : j.val+1 ≤ i) :
      S ⟨i,by omega⟩ r = S j.succ r := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = j.val
      · have eq : (⟨i+1,by omega⟩ : Fin (L.length+1)) = j.succ := Fin.ext (by simp [h])
        rw [eq]
      · have ij : j.val < i := by omega
        let p : Fin L.length := ⟨i,by omega⟩
        have still := (hS p).2 r (stable p ij).symm
        exact still.trans (ih (by omega) (by omega))
  exact go _ (Nat.le_refl _) j.isLt

def ProgramRuns (x : Fin t → Color) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :=
  {S : Fin ((program coeff).length+1) → State (Reg b d e) //
    S 0 = (fun _ => 0) ∧ Timeline (program coeff) x S}

def Success (x : Fin t → Color) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :=
  {p : Bool × (Fin d → Color) // testsOK x coeff p.1 p.2}

noncomputable def pickRun {x : Fin t → Color} {coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)}
    (r : ProgramRuns x coeff) : Bool × (Fin d → Color) :=
  let last := r.val (Fin.last (program coeff).length)
  (last modeR == 1, selected last)

lemma read_chosen {x : Fin t → Color} {coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)}
    (r : ProgramRuns x coeff) :
    testsOK x coeff (pickRun r).1 (pickRun r).2 ∧
    r.val (Fin.last (program coeff).length) =
      evaluate (blockOps coeff (List.finRange (blockCount t b))) x
        (seedState (pickRun r).1 (pickRun r).2) := by
  let last := r.val (Fin.last (program coeff).length)
  have exec : Exec x (program coeff) (fun _ => 0) last :=
    (exec_timeline _ _ _ _).2 ⟨r.val,r.property.1,rfl,r.property.2⟩
  obtain ⟨mode,sel,yes,out⟩ := (program_exec x coeff last).1 exec
  have h := folds_blocks x coeff (List.finRange (blockCount t b)) (seedState mode sel) rfl
  have finmode : last modeR = modeColor mode :=
    (congrFun out modeR).trans h.2.1
  have finsel : selected last = sel := (congrArg selected out).trans h.1
  have eq : pickRun r = (mode,sel) := by
    apply Prod.ext
    · change (last modeR == 1) = mode
      rw [finmode]
      cases mode <;> decide
    · exact finsel
  rw [eq]
  exact ⟨yes,out⟩

noncomputable def runToSuccess (x : Fin t → Color) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e))
    (r : ProgramRuns x coeff) : Success x coeff :=
  ⟨pickRun r,(read_chosen r).1⟩

lemma runToSuccess_bijective (x : Fin t → Color)
    (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) : Function.Bijective (runToSuccess x coeff) := by
  constructor
  · intro a b eq
    have selectedEq : pickRun a = pickRun b := congrArg Subtype.val eq
    have lastEq := (read_chosen a).2.trans (selectedEq ▸ (read_chosen b).2.symm)
    apply Subtype.ext
    refine timeline_determined _ _ _ _ a.property.2 b.property.2
      (a.property.1.trans b.property.1.symm) ?_
    intro j nontriv
    let r := ((program coeff).get j).slots 0
    have preserve (i : Fin (program coeff).length) (lt : j < i) :
        ((program coeff).get i).slots 0 ≠ r := by
      exact ((List.pairwise_iff_get.mp (separation coeff) j i lt).resolve_left nontriv).symm
    exact (after_value _ _ _ a.property.2 j r preserve).symm.trans
      ((congrFun lastEq r).trans (after_value _ _ _ b.property.2 j r preserve))
  · rintro ⟨⟨m,sel⟩,ok⟩
    let last := evaluate (blockOps coeff (List.finRange (blockCount t b))) x (seedState m sel)
    have exec : Exec x (program coeff) (fun _ => 0) last :=
      (program_exec x coeff last).2 ⟨m,sel,ok,rfl⟩
    obtain ⟨S,ini,fnl,timeline⟩ := (exec_timeline _ _ _ _).1 exec
    refine ⟨⟨S,ini,timeline⟩,Subtype.ext ?_⟩
    apply Prod.ext
    · change (S (Fin.last (program coeff).length) modeR == 1) = m
      rw [fnl]
      have h := folds_blocks x coeff (List.finRange (blockCount t b)) (seedState m sel) rfl
      rw [show last modeR = modeColor m from h.2.1]
      cases m <;> decide
    · change selected (S (Fin.last (program coeff).length)) = sel
      rw [fnl]
      exact (folds_blocks x coeff (List.finRange (blockCount t b)) (seedState m sel) rfl).1

noncomputable def runChoices (x : Fin t → Color) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    ProgramRuns x coeff ≃ Success x coeff :=
  Equiv.ofBijective _ (runToSuccess_bijective x coeff)

end CachingChronology

namespace CachingPinSchedule

open CachingGadget CachingPrimitives CachingRoutines CachingComputation
open CachingBlockMath CachingProgram CachingVisit CachingCacheSemantics CachingProgramSemantics
open CachingChronology

variable {t b d e : ℕ}

lemma option_order {q q' : Fin (blockCount t b)} {i i' : Fin b} {a a' : Fin t}
    (h : atPin (q,i)=some a) (h' : atPin (q',i')=some a')
    (p : q.val*b+i.val < q'.val*b+i'.val) : a<a' := by
  unfold atPin at h h'
  split at h
  · split at h'
    · have first := congrArg Fin.val (Option.some.inj h)
      have second := congrArg Fin.val (Option.some.inj h')
      change q.val*b+i.val = a.val at first
      change q'.val*b+i'.val = a'.val at second
      change a.val < a'.val
      omega
    · contradiction
  · contradiction

def pinBlock (q : Fin (blockCount t b)) : List (Fin t) :=
  (List.finRange b).filterMap (fun j => atPin (q,j))

lemma ascending_filterMap {A B : Type} (R : A → A → Prop) (S : B → B → Prop)
    (f : A → Option B) (L : List A) (ordered : L.Pairwise R)
    (h : ∀ a a' b b', R a a' → f a=some b → f a'=some b' → S b b') :
    (L.filterMap f).Pairwise S := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have order := List.pairwise_cons.mp ordered
    cases fa : f a with
    | none => simpa [List.filterMap_cons,fa] using ih order.2
    | some b =>
      simp only [List.filterMap_cons,fa,List.pairwise_cons]
      refine ⟨?_,ih order.2⟩
      intro b' hb
      obtain ⟨a',ha',good⟩ := List.mem_filterMap.mp hb
      exact h a a' b b' (order.1 a' ha') fa good

lemma pinBlock_sorted (q : Fin (blockCount t b)) : (pinBlock q).Pairwise (· < ·) := by
  apply ascending_filterMap (· < ·) _ _ _ (finRange_sorted b)
  intro a a' i i' lt h h'
  exact option_order h h' (Nat.add_lt_add_left lt _)

lemma pinBlock_cross {q q' : Fin (blockCount t b)} (lt : q < q') (i : Fin t) (hi : i ∈ pinBlock q)
    (j : Fin t) (hj : j ∈ pinBlock q') : i < j := by
  obtain ⟨u,_,left⟩ := List.mem_filterMap.mp hi
  obtain ⟨v,_,right⟩ := List.mem_filterMap.mp hj
  apply option_order left right
  have factor : (q.val+1)*b ≤ q'.val*b :=
    Nat.mul_le_mul_right b (by exact lt)
  rw [Nat.add_mul,Nat.one_mul] at factor
  omega

lemma allPins_sorted (L : List (Fin (blockCount t b))) (order : L.Pairwise (· < ·)) :
    (L.flatMap pinBlock).Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have step := List.pairwise_cons.mp order
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨pinBlock_sorted q,ih step.2,?_⟩
    intro i hi j hj
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hj
    exact pinBlock_cross (step.1 r hr) i hi j h

lemma actualPins (hb : 0 < b) :
    (List.finRange (blockCount t b)).flatMap pinBlock = List.finRange t := by
  have sort1 := allPins_sorted (List.finRange (blockCount t b)) (finRange_sorted _)
  have sort2 := finRange_sorted t
  have perm : ((List.finRange (blockCount t b)).flatMap pinBlock).Perm (List.finRange t) := by
    apply (List.perm_ext_iff_of_nodup sort1.nodup sort2.nodup).mpr
    intro i
    constructor
    · intro _
      exact List.mem_finRange i
    · intro _
      let p := locate hb i
      exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_filterMap.mpr
        ⟨p.2,List.mem_finRange _,at_locate hb i⟩⟩
  exact perm.eq_of_pairwise (fun _ _ _ _ h h' => False.elim ((lt_asymm h) h')) sort1 sort2

lemma noVisitPin (coeff : (Fin d → Color) → Fin e → Fin b → CachingProgram.K)
    (m j : ℕ) (eq : j+m=d) (path : Fin j → Color)
    (o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e)) (h : o ∈ visit coeff m j eq path) :
    o.pin = none := by
  induction m generalizing j with
  | zero =>
    rw [visit] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rfl
  | succ m ih =>
    rw [visit] at h
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hc with rfl | h
    · rfl
    · exact ih _ _ _ h

lemma noCachePin (j : ℕ) (hj : j ≤ b) (o : ProgOp (t:=t) (b:=b) (d:=d) (e:=e))
    (h : o ∈ partialCells j hj) : o.pin = none := by
  induction j with
  | zero =>
    simp only [partialCells,List.mem_singleton] at h
    subst o
    rfl
  | succ j ih =>
    simp only [partialCells,List.mem_append] at h
    rcases h with h|h
    · exact ih _ h
    · obtain ⟨⟨a,c⟩,_,rfl⟩ := List.mem_map.mp h
      rfl

lemma filter_empty_of_none {A I : Type} (L : List A) (f : A → Option I)
    (all : ∀ a ∈ L, f a = none) : L.filterMap f = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [List.filterMap_cons,all a (List.mem_cons_self ..),ih (fun a ha => all a (List.mem_cons_of_mem _ ha))]

lemma block_pins (q : Fin (blockCount t b)) (c : (Fin d → Color) → Fin e → Fin b → CachingProgram.K) :
    (oneBlock (d:=d) (e:=e) q c).filterMap Operation.pin = pinBlock q := by
  unfold oneBlock cells
  simp only [List.filterMap_append]
  rw [filter_empty_of_none _ _ (fun o ho => noVisitPin c d 0 _ _ o ho),
    filter_empty_of_none _ _ (fun o ho => noCachePin b _ o ho)]
  simp [loads,pinBlock,List.filterMap_map,Function.comp_def,readPin]

lemma program_pins (hb : 0 < b) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    (program coeff).filterMap Command.pin = List.finRange t := by
  have noneBeg (a : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) (ha : a ∈ begins d) : a.pin = none := by
    simp only [begins,List.mem_cons] at ha
    rcases ha with rfl|ha
    · rfl
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      rfl
  have noneEnd (a : ProgCmd (t:=t) (b:=b) (d:=d) (e:=e)) (ha : a ∈ finishes e) : a.pin = none := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    rfl
  rw [program,List.filterMap_append,List.filterMap_append,
    filter_empty_of_none _ _ noneBeg,filter_empty_of_none _ _ noneEnd]
  simp only [List.nil_append,List.append_nil,List.filterMap_map,blockOps,List.filterMap_flatMap]
  have pinEq (q : Fin (blockCount t b)) :
      (oneBlock q (coeff q)).filterMap (Command.pin ∘ Operation.command) = pinBlock q :=
    block_pins q (coeff q)
  rw [show (fun q => (oneBlock q (coeff q)).filterMap (Command.pin ∘ Operation.command)) = pinBlock
    from funext pinEq,actualPins hb]

lemma origin {A I : Type} (L : List A) (f : A → Option I) :
    ∃ emb : Fin (L.filterMap f).length ↪o Fin L.length,
      ∀ i z, f (L.get i) = some z ↔
        ∃ j : Fin (L.filterMap f).length, emb j = i ∧ (L.filterMap f).get j = z := by
  induction L with
  | nil =>
    let embed : Fin 0 → Fin 0 := id
    exact ⟨OrderEmbedding.ofStrictMono embed (by intro i; exact i.elim0),fun i => i.elim0⟩
  | cons a L ih =>
    obtain ⟨old,old_spec⟩ := ih
    cases ha : f a with
    | none =>
      generalize hPart : List.filterMap f (a::L) = W
      have w : W = List.filterMap f L := hPart.symm.trans (by simp [List.filterMap_cons,ha])
      clear hPart
      subst W
      let F : Fin (List.filterMap f L).length → Fin (L.length+1) := fun j => (old j).succ
      refine ⟨OrderEmbedding.ofStrictMono F (fun i j h => Fin.succ_lt_succ_iff.mpr (old.strictMono h)),?_⟩
      intro i z
      refine Fin.cases ?_ (fun i => ?_) i
      · change f a = some z ↔ ∃ j, (old j).succ = 0 ∧ _
        rw [ha]
        simp
      · change f (L.get i) = some z ↔ ∃ j, (old j).succ = i.succ ∧ _
        simp only [Fin.succ_inj]
        exact old_spec i z
    | some a' =>
      generalize hPart : List.filterMap f (a::L) = W
      have w : W = a' :: List.filterMap f L := hPart.symm.trans (by simp [List.filterMap_cons,ha])
      clear hPart
      subst W
      let F : Fin ((List.filterMap f L).length+1) → Fin (L.length+1) :=
        Fin.cases 0 (fun j => (old j).succ)
      have mono : StrictMono F := by
        intro i j h
        revert h
        refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun r => ?_) j
        · intro bad; exact False.elim ((lt_irrefl _) bad)
        · intro _
          change 0 < (old r).val + 1
          omega
        · intro bad; exact False.elim (Fin.not_lt_zero _ bad)
        · intro good; exact Fin.succ_lt_succ_iff.mpr (old.strictMono (Fin.succ_lt_succ_iff.mp good))
      refine ⟨OrderEmbedding.ofStrictMono F mono,?_⟩
      intro i z
      refine Fin.cases ?_ (fun i => ?_) i
      · change f a = some z ↔ ∃ j, F j = 0 ∧ ((a' :: List.filterMap f L).get j) = z
        rw [ha,Option.some.injEq]
        constructor
        · intro h
          exact ⟨0,rfl,h⟩
        · rintro ⟨j,found,eq⟩
          refine Fin.cases ?_ (fun k => ?_) j found eq
          · exact fun _ eq => eq
          · intro bad
            exact False.elim (Fin.succ_ne_zero _ bad)
      · change f (L.get i) = some z ↔
          ∃ j, F j = i.succ ∧ ((a' :: List.filterMap f L).get j) = z
        rw [old_spec i z]
        constructor
        · rintro ⟨j,rfl,h⟩
          exact ⟨j.succ,rfl,h⟩
        · rintro ⟨j,found,eq⟩
          refine Fin.cases ?_ (fun k => ?_) j found eq
          · intro bad
            exact False.elim (Fin.succ_ne_zero _ bad.symm)
          · intro eq h
            exact ⟨k,Fin.succ_injective _ eq,h⟩

lemma mark_exists (hb : 0 < b) (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    ∃ mark : Fin t ↪o Fin (program coeff).length, ∀ j i, (List.get (program coeff) j).pin = some i ↔ mark i = j := by
  have res := origin (program coeff) Command.pin
  generalize he : (program coeff).filterMap Command.pin = W at res
  have w : W = List.finRange t := he.symm.trans (program_pins hb coeff)
  clear he
  subst W
  obtain ⟨mark,ok⟩ := res
  have len : (List.finRange t).length = t := by simp
  let ident : Fin t ≃o Fin (List.finRange t).length := Fin.castOrderIso len.symm
  refine ⟨ident.toOrderEmbedding.trans mark,fun j i => ?_⟩
  rw [ok]
  constructor
  · rintro ⟨p,h,e⟩
    have ep : p = ident i := by
      apply Fin.ext
      simpa using congrArg Fin.val e
    change mark (ident i) = j
    simpa only [ep] using h
  · intro h
    exact ⟨ident i,h,by simp [ident]⟩

end CachingPinSchedule

namespace CachingFinish

open CachingGadget CachingLocal CachingTape CachingPointers CachingGeometry
open CachingFrames CachingRun CachingPrimitives CachingRoutines CachingComputation
open CachingBlockMath CachingProgram CachingVisit CachingCacheSemantics
open CachingProgramSemantics CachingChronology CachingPinSchedule BigOperators

def bagLocal : ℕ := 1+2*D 3+6

variable {t w n : ℕ} (P : Tape t w n 3)

abbrev AuxV (n : ℕ) := (Fin n × Fin 3) ⊕ (Fin n × Fin (D 3))

def aV (n : ℕ) : ℕ := Fintype.card (AuxV n)

noncomputable def nodeIso (t n : ℕ) : Vertex t n 3 (D 3) ≃ Fin t ⊕ Fin (aV n) :=
  Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (AuxV n))

noncomputable def hiddenGraph : SimpleGraph (Fin t ⊕ Fin (aV n)) :=
  (assembly P).map (nodeIso t n)

noncomputable def hiddenBags (i : Fin n) : Finset (Fin t ⊕ Fin (aV n)) :=
  (bag (D 3) P.slots P.mark i).map (nodeIso t n).toEmbedding

lemma all_adj (v u : Vertex t n 3 (D 3)) :
    (hiddenGraph P).Adj (nodeIso t n v) (nodeIso t n u) ↔ (assembly P).Adj v u :=
  SimpleGraph.map_adj_apply (f := (nodeIso t n).toEmbedding)

open Classical in
lemma hidden_geometry :
    (hiddenGraph P).edgeFinset.card ≤ n*(bagLocal*bagLocal) ∧
    (∀ v, (Finset.univ.filter (fun u => (hiddenGraph P).Adj v u)).card ≤ 2*bagLocal) ∧
    (∀ j, (hiddenBags P j).card ≤ 1+2*D 3+2*w) ∧
    (∀ v, ∃ j, v ∈ hiddenBags P j) ∧
    (∀ v u, (hiddenGraph P).Adj v u → ∃ j, v ∈ hiddenBags P j ∧ u ∈ hiddenBags P j) ∧
    (∀ i j l, i ≤ j → j ≤ l → ∀ v, v ∈ hiddenBags P i → v ∈ hiddenBags P l → v ∈ hiddenBags P j) ∧
    (∀ i j, Sum.inl i ∈ hiddenBags P j ↔ j = P.mark i) := by
  classical
  let E := nodeIso t n
  let hs (i : Fin n) := (support (D 3) P.slots P.mark i).map E.toEmbedding
  have hsCard (i : Fin n) : (hs i).card ≤ bagLocal := by
    simpa only [hs,Finset.card_map,bagLocal] using support_size P.slots P.mark (d:=D 3) i
  have aff (j : Fin n) (v : Vertex t n 3 (D 3)) :
      E v ∈ hs j ↔ v ∈ support (D 3) P.slots P.mark j := by
    change E v ∈ (support (D 3) P.slots P.mark j).map E.toEmbedding ↔ _
    rw [Finset.mem_map_equiv,E.symm_apply_apply]
  have hb (j : Fin n) (v : Vertex t n 3 (D 3)) :
      E v ∈ hiddenBags P j ↔ v ∈ bag (D 3) P.slots P.mark j := by
    change E v ∈ (bag (D 3) P.slots P.mark j).map E.toEmbedding ↔ _
    rw [Finset.mem_map_equiv,E.symm_apply_apply]
  have edgeframe (v u) (adj : (hiddenGraph P).Adj v u) :
      ∃ j, v ∈ hs j ∧ u ∈ hs j := by
    obtain ⟨v,rfl⟩ := E.surjective v
    obtain ⟨u,rfl⟩ := E.surjective u
    obtain ⟨j,hv,hu⟩ := adj_frame P ((all_adj P v u).1 adj)
    exact ⟨j,(aff j v).2 hv,(aff j u).2 hu⟩
  have overlap (v) : (incidence hs v).card ≤ 2 := by
    obtain ⟨v,rfl⟩ := E.surjective v
    have eq : incidence hs (E v) = incidence (support (D 3) P.slots P.mark) v := by
      ext j
      simp only [mem_incidence,aff]
    rw [eq]
    exact support_overlap P.slots P.mark v
  refine ⟨?_,degree_bound (hiddenGraph P) hs bagLocal 2 hsCard overlap edgeframe,?_,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using edge_bound (hiddenGraph P) hs bagLocal hsCard edgeframe
  · intro j
    simpa only [hiddenBags,Finset.card_map] using bag_size P.slots P.mark (d:=D 3) j
  · intro v
    obtain ⟨v,rfl⟩ := E.surjective v
    obtain ⟨j,here⟩ := vertex_in_bag P.slots P.mark (d:=D 3) v
    exact ⟨j,(hb j v).2 here⟩
  · intro v u edge
    obtain ⟨j,hv,hu⟩ := edgeframe v u edge
    obtain ⟨v,rfl⟩ := E.surjective v
    obtain ⟨u,rfl⟩ := E.surjective u
    exact ⟨j,(hb j v).2 (support_in_bag P.slots P.mark j ((aff j v).1 hv)),
      (hb j u).2 (support_in_bag P.slots P.mark j ((aff j u).1 hu))⟩
  · intro i j l hij hjl v p q
    obtain ⟨v,rfl⟩ := E.surjective v
    exact (hb j v).2 (bag_interval P.slots P.mark hij hjl v ((hb i v).1 p) ((hb l v).1 q))
  · intro i j
    exact (hb j (pinV i)).trans (mark_exact P.slots P.mark i j)

noncomputable def extSet (x : Fin t → ZMod 3) : Finset (Fin (aV n) → ZMod 3) := by
  classical
  exact Finset.univ.filter fun y =>
    ∀ v u, (hiddenGraph P).Adj v u → Sum.elim x y v ≠ Sum.elim x y u

noncomputable def extEquiv (x : Fin t → ZMod 3) :
    {y // y ∈ extSet P x} ≃ Coloring P (trit ∘ x) := by
  classical
  let E := nodeIso t n
  refine
    { toFun := fun y => ⟨trit ∘ Sum.elim x y.val ∘ E, ?_, fun _ => rfl⟩
      invFun := fun c => ⟨fun i => Kof (c.val (E.symm (.inr i))), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v u edge eq
    apply (Finset.mem_filter.mp y.property).2 (E v) (E u) ((all_adj P v u).mpr edge)
    exact Kof.symm.injective eq
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro v u edge
    have proper := c.property.1 (E.symm v) (E.symm u) (by
      apply (all_adj P _ _).mp
      change (hiddenGraph P).Adj (E (E.symm v)) (E (E.symm u))
      simpa only [Equiv.apply_symm_apply] using edge)
    apply fun eq => proper (Kof.injective ?_)
    have val (v : Fin t ⊕ Fin (aV n)) :
        Sum.elim x (fun i => Kof (c.val (E.symm (.inr i)))) v = Kof (c.val (E.symm v)) := by
      cases v with
      | inl i =>
        change x i = Kof (c.val (pinV i))
        rw [c.property.2 i]
        simpa only [Function.comp_apply,Kof_trit]
      | inr i => rfl
    rw [← val v,← val u]
    exact eq
  · intro y
    apply Subtype.ext
    funext i
    change Kof (trit (Sum.elim x y.val (E (E.symm (.inr i))))) = y.val i
    simp [Kof_trit]
  · intro c
    apply Subtype.ext
    funext v
    cases v with
    | inl i => exact (c.property.2 i).symm
    | inr a =>
      change trit (Kof (c.val (E.symm (E (.inr a))))) = c.val (.inr a)
      rw [E.symm_apply_apply,trit_Kof]

lemma count_ext (x : Fin t → ZMod 3) :
    (extSet P x).card = Nat.card (Coloring P (trit ∘ x)) := by
  classical
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_congr (extEquiv P x)]

end CachingFinish

namespace CachingCountFinish

open CachingGadget CachingTape CachingRun CachingPrimitives CachingChronology
open CachingBlockMath CachingProgram CachingProgramSemantics CachingPinSchedule
open CachingFinish CachingComputation CachingRoutines BigOperators
open CachingSyndrome

variable {t b d e : ℕ}

abbrev qReg (b d e : ℕ) := Fintype.card (Reg b d e)
noncomputable def regIso (b d e : ℕ) : Reg b d e ≃ Fin (qReg b d e) := Fintype.equivFin _

noncomputable def schedule (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (hb : 0 < b) :
    Fin t ↪o Fin (program coeff).length :=
  Classical.choose (mark_exists hb coeff)

lemma schedule_correct (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (hb : 0 < b)
    (j : Fin (program coeff).length) (i : Fin t) :
    ((program coeff).get j).pin = some i ↔ schedule coeff hb i = j :=
  Classical.choose_spec (mark_exists hb coeff) j i

noncomputable def fixedTape (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (hb : 0 < b) :
    Tape t (qReg b d e) (program coeff).length 3 :=
  tape (program coeff).get (regIso b d e) (schedule coeff hb)

noncomputable def traceSuccess (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (hb : 0 < b)
    (x : Fin t → Color) :
    {s // trace (fixedTape coeff hb) x s} ≃ Success x coeff := by
  let P := fixedTape coeff hb
  let convert := (regIso b d e)
  have law (S : Fin ((program coeff).length+1) → State (Reg b d e)) :
      IsRun P x (states convert S) ↔ S 0 = (fun _ => 0) ∧ Timeline (program coeff) x S :=
    step_transport (program coeff).get convert (schedule coeff hb) (schedule_correct coeff hb) x S
  let e : ProgramRuns x coeff ≃ {S // IsRun P x S} :=
    { toFun := fun S => ⟨states convert S.val,(law S.val).2 S.property⟩
      invFun := fun U => ⟨fun j => U.val j ∘ convert, (law _).1 (by
        have eq : states convert (fun j => U.val j ∘ convert) = U.val := by
          funext j k
          simp [states]
        exact eq.symm ▸ U.property)⟩
      left_inv := fun S => Subtype.ext (by funext j r; simp [states])
      right_inv := fun U => Subtype.ext (by funext j r; simp [states]) }
  exact (statesEquiv P x).trans (e.symm.trans (runChoices x coeff))

noncomputable def splitSuccess (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) (x : Fin t → Color) :
    Success x coeff ≃ ((Fin d → Color) ⊕
      {s : Fin d → Color // ∀ i : Fin e, ∑ q, contribution x coeff q s i = 0}) where
  toFun a := match hm : a.val.1 with
    | false => .inl a.val.2
    | true => .inr ⟨a.val.2, a.property.resolve_left (by simp [hm])⟩
  invFun
    | .inl s => ⟨(false,s),Or.inl rfl⟩
    | .inr s => ⟨(true,s.val),Or.inr s.property⟩
  left_inv a := by
    rcases a with ⟨⟨m,s⟩,ha⟩
    cases m <;> rfl
  right_inv a := by cases a <;> rfl

abbrev Equations (q e r : ℕ) := Checks q e r

noncomputable def linearTest (U : Submodule (ZMod 3) (Fin t → ZMod 3))
    {q e : ℕ} (checks : Equations q e (Caching.rank U)) (j : Fin q) (i : Fin e) :
    (Fin t → ZMod 3) →ₗ[ZMod 3] ZMod 3 where
  toFun x := value checks (Caching.syndrome U x) j i
  map_add' x y := by
    simp [value, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [value, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

lemma eval_coeff (f : (Fin t → ZMod 3) →ₗ[ZMod 3] ZMod 3) (x : Fin t → ZMod 3) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ZMod 3) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • Pi.single i (1 : ZMod 3)) := congrArg f hx
    _ = _ := by simp [mul_comm]

noncomputable def chooseRows (U : Submodule (ZMod 3) (Fin t → ZMod 3)) {q e : ℕ}
    (checks : Equations q e (Caching.rank U)) (indices : (Fin d → Color) ≃ Fin q) :
    Dots (t:=t) (b:=b) (d:=d) (e:=e) :=
  fun block j i k => ((atPin (block,k)).map (fun pin =>
    linearTest U checks (indices j) i (Pi.single pin 1))).getD 0

lemma evaluated_rows {q e : ℕ} (U : Submodule (ZMod 3) (Fin t → ZMod 3))
    (hb : 0 < b) (checks : Equations q e (Caching.rank U))
    (indices : (Fin d → Color) ≃ Fin q) (x : Fin t → Color) (sel : Fin d → Color) (i : Fin e) :
    (∑ z, contribution x (chooseRows (b:=b) U checks indices) z sel i) =
      value checks (Caching.syndrome U (Kof ∘ x)) (indices sel) i := by
  let f := linearTest U checks (indices sel) i
  change (∑ z, contribution x (chooseRows (b:=b) U checks indices) z sel i) = f (Kof ∘ x)
  rw [eval_coeff f]
  rw [← sum_blocks hb (fun j => f (Pi.single j 1) * (Kof ∘ x) j)]
  apply Finset.sum_congr rfl
  intro z _
  unfold contribution chooseRows
  apply Finset.sum_congr rfl
  intro k _
  cases h : atPin (z,k) <;> simp [h,f]

lemma check_scaled {q e r : ℕ} (checks : Checks q e r) (s : Fin r → ZMod 3)
    (a : ZMod 3) (ja : a ≠ 0) (j : Fin q) :
    isZero checks (a • s) j ↔ isZero checks s j := by
  have c (i : Fin e) : value checks (a • s) j i = a * value checks s j i := by
    unfold value
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change checks (j,i,n) * (a * s n) = _
    ring
  unfold isZero
  exact forall_congr' (fun i => by rw [c,mul_eq_zero,or_iff_right ja])

lemma normalized_test {q e : ℕ} (U : Submodule (ZMod 3) (Fin t → ZMod 3))
    (one : (fun _ => (1 : ZMod 3)) ∈ U) (checks : Equations q e (Caching.rank U))
    (x : Fin t → ZMod 3) (palette : Equiv.Perm Color) (j : Fin q) :
    isZero checks (Caching.syndrome U (Kof ∘ palette.symm ∘ trit ∘ x)) j ↔
      isZero checks (Caching.syndrome U x) j := by
  let change : Equiv.Perm (ZMod 3) := (Kof.symm.trans palette.symm).trans Kof
  obtain ⟨a,c,nonzero,affine⟩ := Caching.permutation_affine change
  have vector : Kof ∘ palette.symm ∘ trit ∘ x = fun i => a * x i + c :=
    funext fun i => affine (x i)
  rw [vector,Caching.affine_syndrome one]
  exact check_scaled checks _ a nonzero j

lemma extension_exact {q e : ℕ} (U : Submodule (ZMod 3) (Fin t → ZMod 3))
    (one : (fun _ => (1 : ZMod 3)) ∈ U) (hb : 0 < b) (checks : Equations q e (Caching.rank U))
    (indices : (Fin d → Color) ≃ Fin q) (x : Fin t → ZMod 3)
    (hpos : 0 < (program (chooseRows (b:=b) U checks indices)).length) :
    (extSet (fixedTape (chooseRows (b:=b) U checks indices) hb) x).card =
      6*(q + (zeroTests checks (Caching.syndrome U x)).card) := by
  classical
  let coeff := chooseRows (b:=b) U checks indices
  let P := fixedTape coeff hb
  rw [count_ext P, Nat.card_congr (coloringChoices P hpos (trit ∘ x))]
  have fibers (p : Equiv.Perm Color) :
      {s // trace P (p.symm ∘ trit ∘ x) s} ≃
        (Fin q ⊕ {j // j ∈ zeroTests checks (Caching.syndrome U x)}) := by
    refine (traceSuccess coeff hb _).trans ((splitSuccess coeff _).trans ?_)
    refine Equiv.sumCongr indices (Equiv.subtypeEquiv indices ?_)
    intro sel
    simp only [zeroTests,Finset.mem_filter,Finset.mem_univ,true_and]
    have rows (i : Fin e) := evaluated_rows U hb checks indices (p.symm ∘ trit ∘ x) sel i
    change (∀ i : Fin e, ∑ z, contribution (p.symm ∘ trit ∘ x) (chooseRows (b:=b) U checks indices) z sel i = 0) ↔ _
    simp only [rows]
    exact normalized_test U one checks x p (indices sel)
  let parametrized := Equiv.sigmaCongrRight fibers
  unfold Choices
  rw [Nat.card_congr parametrized]
  rw [Nat.card_congr (Equiv.sigmaEquivProd _ _),Nat.card_prod,Nat.card_sum]
  simp [Fintype.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, show Nat.factorial 3 = 6 by decide]

end CachingCountFinish

namespace CachingFinal

open CachingGadget CachingTape CachingFinish CachingCountFinish CachingComputation
open CachingBlockMath CachingProgram CachingVisit CachingProgramSemantics CachingCacheSemantics

def sizePerStep : ℕ := 5 + D 3 + bagLocal*bagLocal

def universal : ℕ := 74*sizePerStep + (1+2*D 3+400) + 2*bagLocal + 1

set_option maxRecDepth 10000 in
lemma universal_pos : 0 < universal := Nat.succ_pos _
lemma universal_size : 74*sizePerStep ≤ universal := by
  unfold universal
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
lemma universal_degree : 2*bagLocal ≤ universal := by
  unfold universal
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
lemma universal_bag : 1+2*D 3+400 ≤ universal := by
  unfold universal
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

variable {t b d e : ℕ}

lemma oneBlock_length (q : Fin (blockCount t b))
    (coeff : (Fin d → Color) → Fin e → Fin b → CachingProgram.K) :
    (oneBlock q coeff).length ≤ b+2*3^b+(e+2)*3^d := by
  have hCells := cells_size (t:=t) (b:=b) (d:=d) (e:=e) b (Nat.le_refl _)
  have hVisit := visit_length (t:=t) (b:=b) coeff d 0 (Nat.zero_add _) (fun i => i.elim0)
  simp only [oneBlock, List.length_append, loads,List.length_map,List.length_finRange,cells]
  omega

lemma blockOps_length (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e))
    (L : List (Fin (blockCount t b))) :
    (blockOps coeff L).length ≤ L.length*(b+2*3^b+(e+2)*3^d) := by
  induction L with
  | nil => simp [blockOps]
  | cons q L ih =>
    rw [blockOps,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (oneBlock_length q (coeff q)) ih).trans_eq (Nat.add_comm ..)

lemma program_bound (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) :
    (program coeff).length ≤ (d+1)+blockCount t b * (b+2*3^b+(e+2)*3^d)+e := by
  rw [program]
  simp only [List.length_append,begins,finishes,List.length_map,List.length_finRange,List.length_cons]
  have h := blockOps_length coeff (List.finRange (blockCount t b))
  rw [List.length_finRange] at h
  omega

lemma program_pos (coeff : Dots (t:=t) (b:=b) (d:=d) (e:=e)) : 0 < (program coeff).length := by
  simp [program,begins]

lemma size_bound {B r t b : ℕ} (B6 : 6 ≤ B) (hb : 0 < b)
    (bc : 3^b ≤ 3*(r+1)) (rt : r ≤ t)
    (coeff : Dots (t:=t) (b:=b) (d:=depth B r) (e:=Caching.equations (testCount B r) r)) :
    b*(program coeff).length ≤ 74*(t+1)*(r+1) := by
  let q := testCount B r
  let e := Caching.equations q r
  let d := depth B r
  have qp : 0 < q := testCount_pos B r
  have qr : q ≤ r+1 := (testCount_le B6).trans (min_le_right _ _)
  have total := new_total (r:=r) B6
  have eqd : q = 3^d := rfl
  have degree : d ≤ q := by
    by_cases hz : d = 0
    · simp [hz]
    · have pow := Caching.three_mul_le_pow d (Nat.pos_of_ne_zero hz)
      omega
  have eb : e ≤ 12*(r+1) := by
    have mon : e ≤ q*e := by simpa using Nat.mul_le_mul_right e (by omega : 1 ≤ q)
    exact mon.trans total
  have tb : b+2*3^b+(e+2)*3^d ≤ 23*(r+1) := by
    rw [← eqd,Nat.add_mul,Nat.mul_comm e q]
    have b0 := Caching.three_mul_le_pow b hb
    change q*e ≤ _ at total
    omega
  have lp := program_bound coeff
  change (program coeff).length ≤ (d+1)+blockCount t b*(b+2*3^b+(e+2)*3^d)+e at lp
  have small : d+1+e ≤ 14*(r+1) := by omega
  have bl : 1 ≤ blockCount t b := Nat.succ_pos _
  have nBound : (program coeff).length ≤ blockCount t b*(37*(r+1)) := by
    have main := Nat.mul_le_mul_left (blockCount t b) tb
    have extras : d+1+e ≤ blockCount t b*(14*(r+1)) :=
      small.trans (by simpa using Nat.mul_le_mul_right (14*(r+1)) bl)
    rw [show 37*(r+1) = 23*(r+1)+14*(r+1) by omega, Nat.mul_add]
    omega
  calc
    _ ≤ b*(blockCount t b*(37*(r+1))) := Nat.mul_le_mul_left _ nBound
    _ = (b*blockCount t b)*(37*(r+1)) := by rw [Nat.mul_assoc]
    _ ≤ (2*(t+1))*(37*(r+1)) := Nat.mul_le_mul_right _ (Caching.block_product hb bc rt)
    _ = _ := by ring

lemma width_bound {B r b : ℕ} (B6 : 6 ≤ B) (hb : 0 < b) :
    qReg b (depth B r) (Caching.equations (testCount B r) r) ≤
      200*(3^b+1+Nat.log 3 (r+1)+r/B) := by
  have a := prefix_count b
  have d := depth_bound (B:=B) (r:=r)
  have e := new_width (r:=r) B6
  have l := Caching.three_mul_le_pow b hb
  change Fintype.card (Reg _ _ _) ≤ _
  simp only [Reg,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

lemma aux_size (n : ℕ) : aV n = n*(3+D 3) := by
  simp [aV,AuxV,Fintype.card_sum,Fintype.card_prod,Nat.mul_add]

end CachingFinal

end PEqualNP.Outside.L_pcx_686

open PEqualNP.Outside.L_pcx_686

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_pcx_686 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ (t B b : ℕ), 6 ≤ B → 0 < b →
  let W := Fin t → ZMod 3
  ∀ U : Submodule (ZMod 3) W, (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    let r := Nat.log 3 (3 ^ t / words.card)
    3 ^ b ≤ 3 * (r+1) →
    ∃ (a m D : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
        (bag : Fin m → Finset (Fin t ⊕ Fin a)) (mark : Fin t → Fin m),
      0 < D ∧ D ≤ B ∧ D ≤ 6 * (r+1) ∧
      b * (t+a+G.edgeFinset.card+m) ≤ C * (t+1) * (r+1) ∧
      (∀ v, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ C) ∧
      (∀ j, (bag j).card ≤ C * (3 ^ b + 1 + Nat.log 3 (r+1) + r / B)) ∧
      (∀ v, ∃ j, v ∈ bag j) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      (∀ i j l, i ≤ j → j ≤ l → ∀ v, v ∈ bag i → v ∈ bag l → v ∈ bag j) ∧
      StrictMono mark ∧ (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      ∀ x : W,
        let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
          let c := Sum.elim x y
          ∀ v u, G.Adj v u → c v ≠ c u)).card
        (x ∈ U → F = 2 * D) ∧ (x ∉ U → D ≤ F ∧ 4 * F ≤ 5 * D)) := by
  classical
  refine ⟨CachingFinal.universal,CachingFinal.universal_pos,?_⟩
  intro t B b B6 hb
  dsimp only
  intro U one
  intro bBound
  have rankFor (ft : Fintype (Fin t → ZMod 3)) (dec : DecidablePred (fun x : Fin t → ZMod 3 => x ∈ U)) :
      Nat.log 3 (3^t / (@Finset.filter _ (fun x : Fin t → ZMod 3 => x ∈ U) dec (@Finset.univ _ ft)).card) =
        Caching.rank U := by
    have filterEq : @Finset.filter _ (fun x : Fin t → ZMod 3 => x ∈ U) dec (@Finset.univ _ ft) =
        Caching.words U := by
      ext x
      simp [Caching.words]
    rw [filterEq]
    exact Caching.rank_eq U
  rw [rankFor] at bBound ⊢
  let r := Caching.rank U
  let d := CachingBlockMath.depth B r
  let q := CachingBlockMath.testCount B r
  let e := Caching.equations q r
  have scale := CachingBlockMath.new_scale (r:=r) B6
  obtain ⟨checks, good⟩ := CachingSyndrome.goodSyndromeTests r q (CachingBlockMath.testCount_pos B r)
  let selector : (Fin d → CachingGadget.Color) ≃ Fin q :=
    Fintype.equivFinOfCardEq (by simp [q,d,CachingBlockMath.testCount,Fintype.card_fun])
  let coeff := CachingCountFinish.chooseRows (b:=b) U checks selector
  let n := (CachingProgramSemantics.program coeff).length
  let P := CachingCountFinish.fixedTape coeff hb
  let a := CachingFinish.aV n
  let G := CachingFinish.hiddenGraph P
  let bags := CachingFinish.hiddenBags P
  obtain ⟨edgeBound,degBound,bagBound,cover,coversEdges,contig,pins⟩ := CachingFinish.hidden_geometry P
  have tn : t ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective P.mark P.mark.injective
  have size : t+a+G.edgeFinset.card+n ≤ CachingFinal.sizePerStep*n := by
    have ax : a = n*(3+CachingTape.D 3) := CachingFinal.aux_size n
    have eg : G.edgeFinset.card ≤ n*(CachingFinish.bagLocal*CachingFinish.bagLocal) := edgeBound
    calc
      _ ≤ n+n*(3+CachingTape.D 3)+n*(CachingFinish.bagLocal*CachingFinish.bagLocal)+n :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add tn ax.le) eg) _
      _ = _ := by unfold CachingFinal.sizePerStep; ring
  have timeBound : b*n ≤ 74*(t+1)*(r+1) :=
    CachingFinal.size_bound B6 hb bBound (Caching.rank_le U) coeff
  have regBound := CachingFinal.width_bound (b:=b) (r:=r) B6 hb
  let width := 3^b+1+Nat.log 3 (r+1)+r/B
  have widthPos : 1 ≤ width := by
    exact (Nat.succ_le_succ (Nat.zero_le (3^b))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨a,n,6*q,G,bags,P.mark,scale.1,scale.2.1,scale.2.2,?_,?_,?_,cover,coversEdges,
    contig,P.mark.strictMono,pins,?_⟩
  · calc
      _ ≤ b * (CachingFinal.sizePerStep*n) := Nat.mul_le_mul_left _ size
      _ = CachingFinal.sizePerStep*(b*n) := by ring
      _ ≤ CachingFinal.sizePerStep*(74*(t+1)*(r+1)) := Nat.mul_le_mul_left _ timeBound
      _ = (74*CachingFinal.sizePerStep)*(t+1)*(r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (r+1) (Nat.mul_le_mul_right (t+1) CachingFinal.universal_size)
  · intro v
    exact (degBound v).trans CachingFinal.universal_degree
  · intro j
    change (bags j).card ≤ CachingFinal.universal*width
    have dBound : 1+2*CachingTape.D 3 ≤ (1+2*CachingTape.D 3)*width := by
      simpa using Nat.mul_le_mul_left (1+2*CachingTape.D 3) widthPos
    have doubled := Nat.mul_le_mul_left 2 regBound
    change 2*CachingCountFinish.qReg b d e ≤ 2*(200*width) at doubled
    calc
      _ ≤ 1+2*CachingTape.D 3+2*CachingCountFinish.qReg b d e := bagBound j
      _ ≤ (1+2*CachingTape.D 3)*width+2*(200*width) := Nat.add_le_add dBound doubled
      _ = (1+2*CachingTape.D 3+400)*width := by ring
      _ ≤ _ := Nat.mul_le_mul_right width CachingFinal.universal_bag
  · intro x
    try dsimp only
    have count := CachingCountFinish.extension_exact U one hb checks selector x (CachingFinal.program_pos coeff)
    let valid (y : Fin a → ZMod 3) := ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u
    have matchCount (ft : Fintype (Fin a → ZMod 3)) (dec : DecidablePred valid) :
        (@Finset.filter _ valid dec (@Finset.univ _ ft)).card =
        6*(q+(CachingSyndrome.zeroTests checks (Caching.syndrome U x)).card) := by
      have equal : @Finset.filter _ valid dec (@Finset.univ _ ft) = CachingFinish.extSet P x := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,CachingFinish.extSet,valid,G]
      rw [equal]
      exact count
    dsimp only [valid] at matchCount
    rw [matchCount]
    constructor
    · intro member
      have zero := (Caching.syndrome_eq_zero U x).2 member
      have full : CachingSyndrome.zeroTests checks (Caching.syndrome U x) = Finset.univ := by
        rw [zero]
        ext j
        simp [CachingSyndrome.zeroTests,CachingSyndrome.isZero,CachingSyndrome.value]
      rw [full,Finset.card_univ,Fintype.card_fin]
      omega
    · intro nonmember
      have nonzero : Caching.syndrome U x ≠ 0 := fun h => nonmember ((Caching.syndrome_eq_zero U x).1 h)
      exact Caching.count_bounds (good _ nonzero)
