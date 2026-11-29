import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

def sgn (b : Bool) : ℤ := if b then 1 else -1

def P {m : ℕ} (u : Fin m → Bool) (k : ℕ) : ℤ := ∑ i : Fin m, if i.val < k then sgn (u i) else 0

def Det (s : ℕ) {m : ℕ} (u : Fin m → Bool) : Prop :=
  ∃ a ≤ m, ∃ b ≤ m, s ≤ (P u a - P u b).natAbs

noncomputable def words (m k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun u => (Finset.univ.filter (fun i => u i = true)).card = k)

noncomputable def cnt (m k s : ℕ) : ℕ := ((words m k).filter (fun u => Det s u)).card

noncomputable def spanN {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ((Finset.range (m+1)).sup' ⟨0, by simp⟩ (P u) - (Finset.range (m+1)).inf' ⟨0, by simp⟩ (P u)).toNat

noncomputable def pref {n : ℕ} (o : Equiv.Perm (Fin n)) (z : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ label : Fin n, if label < a then z (o label) else 0

def detects (s : ℕ) {n : ℕ} (o : Equiv.Perm (Fin n)) (z : Fin n → ℤ) : Prop :=
  ∃ a b : Fin n, s ≤ (pref o z a - pref o z b).natAbs

noncomputable def hits (s : ℕ) {n : ℕ} (z : Fin n → ℤ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun o => detects s o z)

noncomputable def ZT {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter
    (fun z => (∑ l, z l) = 0 ∧ Finset.univ.filter (fun l => z l ≠ 0) = T)

noncomputable def walksC (v l : ℕ) : ℕ :=
  (Finset.univ.filter (fun h : Fin (l+1) → Fin v =>
    h 0 = h (Fin.last l) ∧ ∀ j : Fin l,
      (h j.castSucc).val+1 = (h j.succ).val ∨ (h j.succ).val+1 = (h j.castSucc).val)).card

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

theorem words_card (m k : ℕ) : (words m k).card = m.choose k := by
  rw [show m.choose k = (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card by simp]
  apply Finset.card_nbij' (fun u => Finset.univ.filter (fun i => u i = true)) (fun S i => decide (i ∈ S))
  · intro u hu
    simpa [words, Finset.mem_powersetCard] using hu
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
    simp only [words, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    simpa using hS.2
  · intro u _
    funext i
    simp
  · intro S _
    ext i
    simp

theorem mem_ZT_iff {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℤ) :
    z ∈ ZT T ↔ (∀ l, (z l).natAbs ≤ 1) ∧ (∑ l, z l) = 0 ∧ Finset.univ.filter (fun l => z l ≠ 0) = T := by
  unfold ZT
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, h2⟩
    have := h1 l
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, h2⟩
    have := h1 l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem g2_pos_neg {n : ℕ} (z : Fin n → ℤ) (h1 : ∀ l, (z l).natAbs ≤ 1) (h0 : (∑ l, z l) = 0) :
    (Finset.univ.filter (fun l => z l < 0)).card = (Finset.univ.filter (fun l => 0 < z l)).card := by
  have hs : (∑ l, z l) = ∑ l, ((if 0 < z l then 1 else 0 : ℤ) - (if z l < 0 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro l _
    have := h1 l
    split_ifs <;> omega
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hs
  omega

theorem g2_supp {n : ℕ} (z : Fin n → ℤ) :
    (Finset.univ.filter (fun l => z l ≠ 0)).card =
      (Finset.univ.filter (fun l => 0 < z l)).card + (Finset.univ.filter (fun l => z l < 0)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro l _ h
    omega

theorem support_card {n : ℕ} (z : Fin n → ℤ) (h1 : ∀ l, (z l).natAbs ≤ 1) (h0 : (∑ l, z l) = 0) :
    (Finset.univ.filter (fun l => z l ≠ 0)).card = 2 * (Finset.univ.filter (fun l => 0 < z l)).card := by
  rw [g2_supp, g2_pos_neg z h1 h0]
  omega

theorem g2_fiber {n : ℕ} (T : Finset (Fin n)) (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T) (c : ℤ) :
    (Finset.univ.filter (fun l => z' l = c)).card = (Finset.univ.filter (fun l => z l = c)).card := by
  rw [mem_ZT_iff] at hz hz'
  obtain ⟨h1, h0, hT⟩ := hz
  obtain ⟨h1', h0', hT'⟩ := hz'
  have hp : (Finset.univ.filter (fun l => 0 < z l)).card = (Finset.univ.filter (fun l => 0 < z' l)).card := by
    have a := support_card z h1 h0
    have b := support_card z' h1' h0'
    rw [hT] at a
    rw [hT'] at b
    omega
  have hn := g2_pos_neg z h1 h0
  have hn' := g2_pos_neg z' h1' h0'
  by_cases c0 : c = 0
  · subst c0
    have a := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun l => z l = 0)
    have b := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun l => z' l = 0)
    change _ + (Finset.univ.filter (fun l => z l ≠ 0)).card = _ at a
    change _ + (Finset.univ.filter (fun l => z' l ≠ 0)).card = _ at b
    rw [hT] at a
    rw [hT'] at b
    omega
  by_cases c1 : c = 1
  · subst c1
    have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = 1) = Finset.univ.filter (fun l => 0 < w l) := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw l
      omega
    rw [e z h1, e z' h1']
    omega
  by_cases cm : c = -1
  · subst cm
    have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = -1) = Finset.univ.filter (fun l => w l < 0) := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw l
      omega
    rw [e z h1, e z' h1']
    omega
  · have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = c) = ∅ := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := hw l
      omega
    rw [e z h1, e z' h1']

theorem hits_card_eq (s : ℕ) {n : ℕ} (T : Finset (Fin n)) (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T) :
    (hits s z).card = (hits s z').card := by
  have e : ∀ c, {a // z' a = c} ≃ {b // z b = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact g2_fiber T z z' hz hz' c)
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ a, z (τ a) = z' a :=
    ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩
  have hzz : z' = fun l => z (τ l) := by
    funext l
    rw [hτ]
  subst hzz
  apply Finset.card_nbij' (fun o => o.trans τ.symm) (fun o => o.trans τ)
  · intro o ho
    simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    have : (o.trans τ.symm).trans τ = o := by
      ext x
      simp
    change detects s ((o.trans τ.symm).trans τ) z
    rw [this]
    exact ho
  · intro o ho
    simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    exact ho
  · intro o _
    ext x
    simp
  · intro o _
    ext x
    simp

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

def g4_blk (s a : ℕ) : Fin (2*s) → Bool := fun i => decide (a ≤ i.val ∧ i.val < a + s)

def g4_nblk (s a : ℕ) : Fin (2*s) → Bool := fun i => !decide (a ≤ i.val ∧ i.val < a + s)

theorem g4_cardIco (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

theorem g4_cardIco_not (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => ¬(a ≤ i.val ∧ i.val < b)).card = n - (b - a) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => a ≤ i.val ∧ i.val < b)
  rw [g4_cardIco n a b hb, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem g4_diff {n : ℕ} (v : Fin n → Bool) (a b : ℕ) (hab : a ≤ b) :
    P v b - P v a = ((Finset.univ.filter fun i => v i = true).card : ℤ)
      - ((Finset.univ.filter fun i : Fin n => ¬((a ≤ i.val ∧ i.val < b) ↔ v i = true)).card : ℤ) := by
  have key : ∀ i : Fin n, ((if i.val < b then sgn (v i) else 0) - (if i.val < a then sgn (v i) else 0))
      = (if v i = true then (1 : ℤ) else 0)
        - (if ¬((a ≤ i.val ∧ i.val < b) ↔ v i = true) then (1 : ℤ) else 0) := by
    intro i
    cases v i <;> by_cases h1 : i.val < a <;> by_cases h2 : i.val < b <;> simp [sgn, h1, h2] <;> omega
  rw [P, P, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

theorem g4_char_aux (s : ℕ) (u : Fin (2*s) → Bool)
    (hu : (Finset.univ.filter fun i => u i = true).card = s) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ 2*s) (h : s ≤ (P u b - P u a).natAbs) :
    ∃ c ≤ s, u = g4_blk s c ∨ u = g4_nblk s c := by
  rw [g4_diff u a b hab, hu] at h
  set M := (Finset.univ.filter fun i : Fin (2*s) => ¬((a ≤ i.val ∧ i.val < b) ↔ u i = true)).card
    with hM
  have hM2 : M ≤ 2*s := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (2*s)))
      (fun i : Fin (2*s) => ¬((a ≤ i.val ∧ i.val < b) ↔ u i = true))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hcases : M = 0 ∨ M = 2*s := by
    rcases Int.natAbs_eq ((s : ℤ) - (M : ℤ)) with h1 | h1 <;> omega
  rcases hcases with h0 | h2
  ·
    have hall := Finset.card_filter_eq_zero_iff.mp h0
    have hu' : ∀ i : Fin (2*s), u i = true ↔ (a ≤ i.val ∧ i.val < b) := by
      intro i; have := hall i (Finset.mem_univ _); tauto
    have hcnt : (Finset.univ.filter fun i : Fin (2*s) => a ≤ i.val ∧ i.val < b).card = s := by
      exact (congrArg Finset.card (Finset.filter_congr (fun i _ => (hu' i).symm))).trans hu
    rw [g4_cardIco _ a b hb] at hcnt
    refine ⟨a, by omega, Or.inl ?_⟩
    funext i
    have := hu' i
    simp only [g4_blk]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    omega
  ·
    have hall := (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin (2*s))))).mp
      (by rw [Finset.card_univ, Fintype.card_fin]; exact h2)
    have hu' : ∀ i : Fin (2*s), u i = true ↔ ¬(a ≤ i.val ∧ i.val < b) := by
      intro i; have := hall i (Finset.mem_univ _); tauto
    have hcnt : (Finset.univ.filter fun i : Fin (2*s) => ¬(a ≤ i.val ∧ i.val < b)).card = s := by
      exact (congrArg Finset.card (Finset.filter_congr (fun i _ => (hu' i).symm))).trans hu
    rw [g4_cardIco_not _ a b hb] at hcnt
    refine ⟨a, by omega, Or.inr ?_⟩
    funext i
    have := hu' i
    simp only [g4_nblk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, this]
    omega

theorem g4_mem_iff (s : ℕ) (hs : 1 ≤ s) (u : Fin (2*s) → Bool) :
    u ∈ (words (2*s) s).filter (fun u => Det s u) ↔
      ∃ c ≤ s, u = g4_blk s c ∨ u = g4_nblk s c := by
  simp only [Finset.mem_filter, words, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu, a, ha, b, hb, h⟩
    rcases le_total a b with hab | hab
    · exact g4_char_aux s u hu a b hab hb (by rwa [← Int.natAbs_neg, neg_sub])
    · exact g4_char_aux s u hu b a hab ha h
  · rintro ⟨c, hc, rfl | rfl⟩
    · have h1 : (Finset.univ.filter fun i => g4_blk s c i = true).card = s := by
        have := g4_cardIco (2*s) c (c+s) (by omega)
        simp only [g4_blk, decide_eq_true_iff]
        rw [this]; omega
      refine ⟨h1, c, by omega, c+s, by omega, ?_⟩
      rw [← Int.natAbs_neg, neg_sub, g4_diff _ c (c+s) (by omega), h1]
      have h0 : (Finset.univ.filter fun i : Fin (2*s) =>
          ¬((c ≤ i.val ∧ i.val < c + s) ↔ g4_blk s c i = true)).card = 0 := by
        rw [Finset.card_filter_eq_zero_iff]
        intro i _
        simp [g4_blk]
      rw [h0]; simp
    · have h1 : (Finset.univ.filter fun i => g4_nblk s c i = true).card = s := by
        have := g4_cardIco_not (2*s) c (c+s) (by omega)
        simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]
        rw [this]; omega
      refine ⟨h1, c, by omega, c+s, by omega, ?_⟩
      rw [← Int.natAbs_neg, neg_sub, g4_diff _ c (c+s) (by omega), h1]
      have h0 : (Finset.univ.filter fun i : Fin (2*s) =>
          ¬((c ≤ i.val ∧ i.val < c + s) ↔ g4_nblk s c i = true)).card = 2*s := by
        rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
        intro i _
        simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]
        exact iff_not_self
      rw [h0]; omega

theorem g4_set_eq (s : ℕ) (hs : 1 ≤ s) :
    (words (2*s) s).filter (fun u => Det s u) =
      (Finset.range (s+1)).image (g4_blk s) ∪ (Finset.Ioo 0 s).image (g4_nblk s) := by
  have e0 : g4_nblk s 0 = g4_blk s s := by
    funext i; have := i.isLt; simp only [g4_nblk, g4_blk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]; omega
  have es : g4_nblk s s = g4_blk s 0 := by
    funext i; have := i.isLt; simp only [g4_nblk, g4_blk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]; omega
  ext u
  rw [g4_mem_iff s hs u]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ioo]
  constructor
  · rintro ⟨c, hc, rfl | rfl⟩
    · exact Or.inl ⟨c, by omega, rfl⟩
    · rcases Nat.eq_zero_or_pos c with h0 | hpos
      · subst h0; exact Or.inl ⟨s, by omega, e0.symm⟩
      · rcases Nat.lt_or_ge c s with hlt | hge
        · exact Or.inr ⟨c, ⟨hpos, hlt⟩, rfl⟩
        · obtain rfl : c = s := by omega
          exact Or.inl ⟨0, by omega, es.symm⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, by omega, Or.inl rfl⟩
    · exact ⟨a, by omega, Or.inr rfl⟩

theorem cnt_mid (s : ℕ) (hs : 1 ≤ s) : cnt (2*s) s s = 2*s := by
  have hinj1 : Set.InjOn (g4_blk s) ↑(Finset.range (s+1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 : g4_blk s b ⟨a, by omega⟩ = true := by
      rw [← hab]; simp only [g4_blk, decide_eq_true_iff]; omega
    have h2 : g4_blk s a ⟨b, by omega⟩ = true := by
      rw [hab]; simp only [g4_blk, decide_eq_true_iff]; omega
    simp only [g4_blk, decide_eq_true_iff] at h1 h2
    omega
  have hinj2 : Set.InjOn (g4_nblk s) ↑(Finset.Ioo 0 s) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
    have h1 : g4_nblk s b ⟨a, by omega⟩ = false := by
      rw [← hab]; simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff]; omega
    have h2 : g4_nblk s a ⟨b, by omega⟩ = false := by
      rw [hab]; simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff]; omega
    simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff] at h1 h2
    omega
  have hdisj : Disjoint ((Finset.range (s+1)).image (g4_blk s))
      ((Finset.Ioo 0 s).image (g4_nblk s)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioo] at hu1 hu2
    obtain ⟨a, ha, rfl⟩ := hu1
    obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := hu2
    have e1 : g4_blk s a ⟨0, by omega⟩ = true := by
      rw [← hb]; simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have e2 : g4_blk s a ⟨2*s-1, by omega⟩ = true := by
      rw [← hb]; simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [g4_blk, decide_eq_true_iff] at e1 e2
    omega
  rw [cnt, g4_set_eq s hs, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  simp; omega

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

def g6_Rise (s : ℕ) {m : ℕ} (u : Fin m → Bool) : Prop :=
  ∃ a, a + s ≤ m ∧ ∀ j : Fin m, a ≤ j.val → j.val < a + s → u j = true

noncomputable def g6_R (m s k : ℕ) : ℕ := ((words m k).filter (fun u => g6_Rise s u)).card

theorem g6_cardFin (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n => p i.val).card = ((Finset.range n).filter p).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact ⟨i.isLt, hi⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

theorem g6_cardIco (m a s : ℕ) (h : a + s ≤ m) :
    (Finset.univ.filter fun j : Fin m => a ≤ j.val ∧ j.val < a + s).card = s := by
  rw [g6_cardFin m (fun x => a ≤ x ∧ x < a + s)]
  have : (Finset.range m).filter (fun x => a ≤ x ∧ x < a + s) = Finset.Ico a (a + s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  omega

theorem g6_rise_det (s m : ℕ) (u : Fin m → Bool) (h : g6_Rise s u) : Det s u := by
  obtain ⟨a, ha, hrun⟩ := h
  refine ⟨a + s, ha, a, by omega, ?_⟩
  have hP : P u (a + s) - P u a = (s : ℤ) := by
    unfold P
    rw [← Finset.sum_sub_distrib]
    have : ∀ j : Fin m, ((if j.val < a + s then sgn (u j) else 0) - (if j.val < a then sgn (u j) else 0))
        = if a ≤ j.val ∧ j.val < a + s then (1 : ℤ) else 0 := by
      intro j
      by_cases h1 : j.val < a
      · have h2 : j.val < a + s := by omega
        simp [h1, h2]
      · by_cases h2 : j.val < a + s
        · have hu := hrun j (by omega) h2
          simp [h1, h2, hu, sgn]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_boole, g6_cardIco m a s ha]
  rw [hP]
  simp

theorem g6_R_le (m s k : ℕ) : g6_R m s k ≤ cnt m k s := by
  unfold g6_R cnt
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, g6_rise_det s m u hu.2⟩

theorem g6_step (m s k : ℕ) :
    (m - k) * g6_R m s k ≤ (k+1) * g6_R m s (k+1) := by
  unfold g6_R
  rw [mul_comm (m - k), mul_comm (k+1)]
  apply Finset.card_mul_le_card_mul
    (fun (u u' : Fin m → Bool) => ∃ i, u i = false ∧ u' = Function.update u i true)
  · intro u hu
    simp only [Finset.mem_filter, words, Finset.mem_univ, true_and] at hu
    obtain ⟨hk, hr⟩ := hu
    have hF : (Finset.univ.filter (fun i => u i = false)).card = m - k := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => u i = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at h
      omega
    rw [← hF]
    have hinj : Set.InjOn (fun i => Function.update u i true)
        ((Finset.univ.filter (fun i => u i = false)) : Set (Fin m)) := by
      intro i hi j _ hij
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      by_contra hne
      have := congrFun hij i
      simp only [Function.update_self, Function.update_of_ne hne, hi] at this
      exact Bool.noConfusion this
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro u' hu'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    obtain ⟨i, hi, rfl⟩ := hu'
    simp only [Finset.bipartiteAbove, Finset.mem_filter, words, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, i, hi, rfl⟩
    · have : (Finset.univ.filter (fun j => Function.update u i true j = true))
          = insert i (Finset.univ.filter (fun j => u j = true)) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [this, Finset.card_insert_of_notMem (by simp [hi]), hk]
    · obtain ⟨a, ha, hrun⟩ := hr
      refine ⟨a, ha, fun j h1 h2 => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact hrun j h1 h2
  · intro u' hu'
    simp only [Finset.mem_filter, words, Finset.mem_univ, true_and] at hu'
    obtain ⟨hk, -⟩ := hu'
    calc _ ≤ ((Finset.univ.filter (fun i => u' i = true)).image
              (fun i => Function.update u' i false)).card := by
          apply Finset.card_le_card
          intro u hu
          simp only [Finset.bipartiteBelow, Finset.mem_filter] at hu
          obtain ⟨-, i, hi, hu'⟩ := hu
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i, by rw [hu']; simp, ?_⟩
          rw [hu', Function.update_idem, Function.update_eq_self_iff, hi]
      _ ≤ _ := Finset.card_image_le
      _ = k + 1 := hk

theorem g6_base (s : ℕ) (hs : 2 ≤ s) : 2*s ≤ g6_R (2*s) s (s+1) := by
  let g : ℕ → (Fin (2*s) → Bool) := fun p i => decide (i.val = p ∨ (p < s ↔ s ≤ i.val))
  have hinj : Set.InjOn g (Finset.range (2*s) : Set ℕ) := by
    intro p hp q hq h
    simp only [Finset.coe_range, Set.mem_Iio] at hp hq
    by_contra hne
    by_cases hps : p < s <;> by_cases hqs : q < s
    · have := congrFun h ⟨p, hp⟩
      simp [g, hps, hqs] at this
      omega
    · have := congrFun h ⟨if p = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hs0 : s ≠ 0 := by omega
      have hs1 : ¬ s ≤ 1 := by omega
      have hq0 : ¬ 0 = q := by omega
      have hq1 : ¬ 1 = q := by omega
      by_cases hp0 : p = 0
      · simp [g, hqs, hp0, hs0, hs1, hq1] at this
      · have hp0' : ¬ 0 = p := fun e => hp0 e.symm
        simp [g, hps, hqs, hp0, hp0', hs0, hq0] at this
    · have := congrFun h ⟨if q = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hs0 : s ≠ 0 := by omega
      have hs1 : ¬ s ≤ 1 := by omega
      have hp0 : ¬ 0 = p := by omega
      have hp1 : ¬ 1 = p := by omega
      by_cases hq0 : q = 0
      · simp [g, hps, hq0, hs0, hs1, hp1] at this
      · have hq0' : ¬ 0 = q := fun e => hq0 e.symm
        simp [g, hps, hqs, hq0, hq0', hs0, hp0] at this
    · have := congrFun h ⟨p, hp⟩
      simp [g, hps, hqs] at this
      omega
  have hsub : (Finset.range (2*s)).image g ⊆ (words (2*s) (s+1)).filter (fun u => g6_Rise s u) := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_range] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    simp only [Finset.mem_filter, words, Finset.mem_univ, true_and]
    constructor
    · have e : (Finset.univ.filter fun i : Fin (2*s) => g p i = true)
          = Finset.univ.filter (fun i : Fin (2*s) => (fun x => x = p ∨ (p < s ↔ s ≤ x)) i.val) := by
        ext i; simp [g]
      rw [e, g6_cardFin (2*s) (fun x => x = p ∨ (p < s ↔ s ≤ x))]
      by_cases hps : p < s
      · have : (Finset.range (2*s)).filter (fun x => x = p ∨ (p < s ↔ s ≤ x))
            = insert p (Finset.Ico s (2*s)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          simp only [hps, true_iff]; omega
        rw [this, Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
        omega
      · have : (Finset.range (2*s)).filter (fun x => x = p ∨ (p < s ↔ s ≤ x))
            = insert p (Finset.range s) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          simp only [hps, false_iff, not_le]; omega
        rw [this, Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
    · by_cases hps : p < s
      · exact ⟨s, by omega, fun j h1 h2 => by simp [g, hps]; omega⟩
      · exact ⟨0, by omega, fun j h1 h2 => by simp [g, hps]; omega⟩
  calc 2*s = ((Finset.range (2*s)).image g).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

theorem g6_chain (m s : ℕ) : ∀ k, s+1 ≤ k → k ≤ m →
    g6_R m s (s+1) * m.choose k ≤ g6_R m s k * m.choose (s+1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact le_refl _
  | succ k hk ih =>
    intro hkm
    have ih := ih (by omega)
    have hst := g6_step m s k
    have hc := Nat.choose_succ_right_eq m k
    have key : (g6_R m s (s+1) * m.choose (k+1)) * (k+1)
        ≤ (g6_R m s (k+1) * m.choose (s+1)) * (k+1) := by
      calc (g6_R m s (s+1) * m.choose (k+1)) * (k+1)
            = g6_R m s (s+1) * (m.choose k * (m - k)) := by rw [mul_assoc, hc]
        _ = (g6_R m s (s+1) * m.choose k) * (m - k) := by ring
        _ ≤ (g6_R m s k * m.choose (s+1)) * (m - k) := Nat.mul_le_mul_right _ ih
        _ = ((m - k) * g6_R m s k) * m.choose (s+1) := by ring
        _ ≤ ((k+1) * g6_R m s (k+1)) * m.choose (s+1) := Nat.mul_le_mul_right _ hst
        _ = (g6_R m s (k+1) * m.choose (s+1)) * (k+1) := by ring
    exact Nat.le_of_mul_le_mul_right key (by omega)

theorem cnt_hi (s k : ℕ) (hs : 2 ≤ s) (hk1 : s+1 ≤ k) (hk2 : k ≤ 2*s) :
    2*s * (2*s).choose k < cnt (2*s) k s * (2*s).choose s := by
  have hR := g6_R_le (2*s) s k
  have hch := g6_chain (2*s) s k hk1 hk2
  have hb := g6_base s hs
  have hc := Nat.choose_succ_right_eq (2*s) s
  have hpos : 0 < (2*s).choose k := Nat.choose_pos hk2
  have h2 : 2*s - s = s := by omega
  rw [h2] at hc
  have key : s * (2*s*(2*s).choose k) < s * (cnt (2*s) k s * (2*s).choose s) := by
    calc s * (2*s*(2*s).choose k) < (s+1) * (2*s*(2*s).choose k) := by
          have : 0 < 2*s*(2*s).choose k := by positivity
          nlinarith
      _ ≤ (s+1) * (g6_R (2*s) s (s+1) * (2*s).choose k) := by gcongr
      _ ≤ (s+1) * (g6_R (2*s) s k * (2*s).choose (s+1)) := by gcongr
      _ = g6_R (2*s) s k * ((2*s).choose (s+1) * (s+1)) := by ring
      _ = s * (g6_R (2*s) s k * (2*s).choose s) := by rw [hc]; ring
      _ ≤ s * (cnt (2*s) k s * (2*s).choose s) := by gcongr
  exact Nat.lt_of_mul_lt_mul_left key

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

noncomputable def g1_Q {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => o a ∈ T)

theorem g1_mem_Q {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (a : Fin n) :
    a ∈ g1_Q o T ↔ o a ∈ T := by
  simp [g1_Q]

theorem g1_Q_card {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (g1_Q o T).card = T.card := by
  have : g1_Q o T = T.map o.symm.toEmbedding := by
    ext a; simp [g1_Q, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

theorem g1_Q_card' {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m) :
    (g1_Q o T).card = m := by rw [g1_Q_card, hm]

noncomputable def g1_q {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m) :
    Fin m ↪o Fin n :=
  (g1_Q o T).orderEmbOfFin (g1_Q_card' o T hm)

noncomputable def g1_Phi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) : Fin m → Bool :=
  fun k => decide (z (o (g1_q o T hm k)) = 1)

noncomputable def g1_Psi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) : Fin n → ℤ :=
  fun l => if h : o.symm l ∈ g1_Q o T then
    sgn (u (((g1_Q o T).orderIsoOfFin (g1_Q_card' o T hm)).symm ⟨o.symm l, h⟩)) else 0

theorem g1_q_mem {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (k : Fin m) : o (g1_q o T hm k) ∈ T := by
  exact (g1_mem_Q o T _).1 (Finset.orderEmbOfFin_mem _ _ k)

theorem g1_q_surj {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (l : Fin n) (hl : l ∈ T) : ∃ k, o (g1_q o T hm k) = l := by
  have h1 : o.symm l ∈ g1_Q o T := (g1_mem_Q o T _).2 (by simpa using hl)
  have h2 : o.symm l ∈ Set.range (g1_q o T hm) := by
    unfold g1_q; rw [Finset.range_orderEmbOfFin]; exact h1
  obtain ⟨k, hk⟩ := h2
  exact ⟨k, by rw [hk]; simp⟩

theorem g1_sum_reindex {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (f : Fin n → ℤ) (hf : ∀ l, o l ∉ T → f l = 0) : ∑ l, f l = ∑ k, f (g1_q o T hm k) := by
  rw [show ∑ k, f (g1_q o T hm k) = ∑ l ∈ g1_Q o T, f l from ?_]
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    apply hf
    rwa [g1_mem_Q] at hl
  · rw [← Finset.map_orderEmbOfFin_univ (g1_Q o T) (g1_Q_card' o T hm), Finset.sum_map]
    rfl

theorem g1_Psi_q {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) (k : Fin m) : g1_Psi o T hm u (o (g1_q o T hm k)) = sgn (u k) := by
  have h : g1_q o T hm k ∈ g1_Q o T := Finset.orderEmbOfFin_mem _ _ k
  simp only [g1_Psi, Equiv.symm_apply_apply, h, dite_true]
  congr 2
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext
  rfl

theorem g1_Psi_off {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) (l : Fin n) (hl : l ∉ T) : g1_Psi o T hm u l = 0 := by
  have h : o.symm l ∉ g1_Q o T := by rw [g1_mem_Q]; simpa using hl
  simp only [g1_Psi, h, dite_false]

theorem g1_sum_sgn {m : ℕ} (u : Fin m → Bool) :
    ∑ k, sgn (u k) = 2 * ((Finset.univ.filter (fun i => u i = true)).card : ℤ) - m := by
  have : ∀ k, sgn (u k) = 2 * (if u k = true then (1:ℤ) else 0) - 1 := by
    intro k; cases u k <;> simp [sgn]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

theorem g1_mem_ZT {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℤ) :
    z ∈ ZT T ↔ (∀ l, z l = -1 ∨ z l = 0 ∨ z l = 1) ∧ (∑ l, z l) = 0 ∧ (∀ l, z l ≠ 0 ↔ l ∈ T) := by
  simp only [ZT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    Finset.ext_iff, Finset.mem_univ, true_and]

theorem g1_val {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) (k : Fin m) :
    z (o (g1_q o T hm k)) = sgn (g1_Phi o T hm z k) := by
  obtain ⟨h1, -, h3⟩ := (g1_mem_ZT T z).1 hz
  have hne : z (o (g1_q o T hm k)) ≠ 0 := (h3 _).2 (g1_q_mem o T hm k)
  unfold g1_Phi
  rcases h1 (o (g1_q o T hm k)) with h | h | h <;> simp [h, sgn] at hne ⊢

theorem g1_Phi_mem {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) : g1_Phi o T hm z ∈ words (2*r) r := by
  obtain ⟨h1, h2, h3⟩ := (g1_mem_ZT T z).1 hz
  have hsum : ∑ k, sgn (g1_Phi o T hm z k) = 0 := by
    rw [← h2, ← Equiv.sum_comp o z, g1_sum_reindex o T hm (fun l => z (o l)) ?_]
    · exact Finset.sum_congr rfl (fun k _ => (g1_val o T hm z hz k).symm)
    · intro l hl; by_contra h; exact hl ((h3 _).1 h)
  rw [g1_sum_sgn] at hsum
  unfold words
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast at hsum
  omega

theorem g1_Psi_mem {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (u : Fin (2*r) → Bool) (hu : u ∈ words (2*r) r) : g1_Psi o T hm u ∈ ZT T := by
  have hs : ∀ b, sgn b = -1 ∨ sgn b = 0 ∨ sgn b = 1 := by intro b; cases b <;> simp [sgn]
  rw [g1_mem_ZT]
  refine ⟨?_, ?_, ?_⟩
  · intro l; unfold g1_Psi; split_ifs
    · exact hs _
    · simp
  · rw [← Equiv.sum_comp o, g1_sum_reindex o T hm (fun l => g1_Psi o T hm u (o l)) ?_]
    · simp only [g1_Psi_q]
      rw [g1_sum_sgn]
      unfold words at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [hu]; push_cast; ring
    · intro l hl; exact g1_Psi_off o T hm u _ hl
  · intro l; constructor
    · intro h; by_contra hl; exact h (g1_Psi_off o T hm u l hl)
    · intro hl
      obtain ⟨k, rfl⟩ := g1_q_surj o T hm l hl
      rw [g1_Psi_q]; cases u k <;> simp [sgn]

theorem g1_Phi_Psi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) : g1_Phi o T hm (g1_Psi o T hm u) = u := by
  funext k; unfold g1_Phi; rw [g1_Psi_q]; cases u k <;> simp [sgn]

theorem g1_Phi_inj {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T)
    (h : g1_Phi o T hm z = g1_Phi o T hm z') : z = z' := by
  obtain ⟨-, -, h3⟩ := (g1_mem_ZT T z).1 hz
  obtain ⟨-, -, h3'⟩ := (g1_mem_ZT T z').1 hz'
  funext l
  by_cases hl : l ∈ T
  · obtain ⟨k, rfl⟩ := g1_q_surj o T hm l hl
    rw [g1_val o T hm z hz, g1_val o T hm z' hz', h]
  · have a : z l = 0 := by by_contra h'; exact hl ((h3 l).1 h')
    have b : z' l = 0 := by by_contra h'; exact hl ((h3' l).1 h')
    rw [a, b]

theorem g1_card_filter {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (p : (Fin n → ℤ) → Prop) [DecidablePred p] (p' : (Fin (2*r) → Bool) → Prop) [DecidablePred p']
    (h : ∀ z ∈ ZT T, p z ↔ p' (g1_Phi o T hm z)) :
    ((ZT T).filter p).card = ((words (2*r) r).filter p').card := by
  apply Finset.card_bij (fun z _ => g1_Phi o T hm z)
  · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨g1_Phi_mem o T hm z hz.1, (h z hz.1).1 hz.2⟩
  · intro z₁ hz₁ z₂ hz₂ he
    exact g1_Phi_inj o T hm z₁ z₂ (Finset.mem_filter.1 hz₁).1 (Finset.mem_filter.1 hz₂).1 he
  · intro u hu; rw [Finset.mem_filter] at hu
    have hm' := g1_Psi_mem o T hm u hu.1
    refine ⟨g1_Psi o T hm u, ?_, g1_Phi_Psi o T hm u⟩
    rw [Finset.mem_filter]; exact ⟨hm', (h _ hm').2 (by rw [g1_Phi_Psi]; exact hu.2)⟩

theorem g1_down {n m : ℕ} (q : Fin m ↪o Fin n) (a : Fin n) :
    ∃ c ≤ m, ∀ k : Fin m, q k < a ↔ k.val < c := by
  refine ⟨(Finset.univ.filter (fun k => q k < a)).card, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · intro k; constructor
    · intro hk
      have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k => q k < a) := by
        intro j hj; rw [Finset.mem_Iic] at hj; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (q.le_iff_le.2 hj) hk⟩
      have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
    · intro hk; by_contra hk'
      have hsub : Finset.univ.filter (fun k => q k < a) ⊆ Finset.Iio k := by
        intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_Iio]
        by_contra hjk
        exact hk' (lt_of_le_of_lt (q.le_iff_le.2 (not_lt.1 hjk)) hj.2)
      have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega

theorem g1_pref {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) (a : Fin n) (c : ℕ)
    (hc : ∀ k : Fin m, g1_q o T hm k < a ↔ k.val < c) :
    pref o z a = P (g1_Phi o T hm z) c := by
  obtain ⟨-, -, h3⟩ := (g1_mem_ZT T z).1 hz
  unfold pref P
  rw [g1_sum_reindex o T hm (fun l => if l < a then z (o l) else 0) ?_]
  · apply Finset.sum_congr rfl; intro k _
    simp only [hc k]; rw [g1_val o T hm z hz]
  · intro l hl
    have : z (o l) = 0 := by by_contra h'; exact hl ((h3 _).1 h')
    simp [this]

theorem g1_P_top {r : ℕ} (u : Fin (2*r) → Bool) (hu : u ∈ words (2*r) r) : P u (2*r) = 0 := by
  unfold P
  have : ∀ i : Fin (2*r), (if i.val < 2*r then sgn (u i) else 0) = sgn (u i) := fun i => by simp
  rw [Finset.sum_congr rfl (fun i _ => this i), g1_sum_sgn]
  unfold words at hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rw [hu]; push_cast; ring

theorem g1_P_zero {m : ℕ} (u : Fin m → Bool) : P u 0 = 0 := by
  simp [P]

theorem g1_detects_iff {n s r : ℕ} (hs : 1 ≤ s) (o : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hm : T.card = 2*r) (z : Fin n → ℤ) (hz : z ∈ ZT T) :
    detects s o z ↔ Det s (g1_Phi o T hm z) := by
  have hq : ∀ j : Fin (2*r), pref o z (g1_q o T hm j) = P (g1_Phi o T hm z) j.val :=
    fun j => g1_pref o T hm z hz _ _ (fun k => by rw [(g1_q o T hm).lt_iff_lt, Fin.lt_def])
  have hu := g1_Phi_mem o T hm z hz
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨ca, hca, hca'⟩ := g1_down (g1_q o T hm) a
    obtain ⟨cb, hcb, hcb'⟩ := g1_down (g1_q o T hm) b
    refine ⟨ca, hca, cb, hcb, ?_⟩
    rwa [← g1_pref o T hm z hz a ca hca', ← g1_pref o T hm z hz b cb hcb']
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h1 : a = 0 := by omega
      have h2 : b = 0 := by omega
      subst h1; subst h2
      simp at hab; omega
    · have key : ∀ c ≤ 2*r, ∃ j : Fin (2*r), P (g1_Phi o T hm z) j.val = P (g1_Phi o T hm z) c := by
        intro c hc
        rcases lt_or_eq_of_le hc with h | h
        · exact ⟨⟨c, h⟩, rfl⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [h, g1_P_top _ hu]; exact g1_P_zero _
      obtain ⟨ja, hja⟩ := key a ha
      obtain ⟨jb, hjb⟩ := key b hb
      exact ⟨g1_q o T hm ja, g1_q o T hm jb, by rw [hq, hq, hja, hjb]; exact hab⟩

theorem compress (n s r : ℕ) (hs : 1 ≤ s) (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hT : T.card = 2*r) :
    ((ZT T).filter (fun z => detects s o z)).card = cnt (2*r) r s := by
  unfold cnt
  exact g1_card_filter o T hT _ _ (fun z hz => g1_detects_iff hs o T hT z hz)

theorem ZT_card (n r : ℕ) (T : Finset (Fin n)) (hT : T.card = 2*r) :
    (ZT T).card = (2*r).choose r := by
  rw [← words_card]
  have := g1_card_filter (Equiv.refl _) T hT (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simpa using this

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

lemma g3_P_zero {m : ℕ} (u : Fin m → Bool) : P u 0 = 0 := by
  simp [P]

lemma g3_P_succ {m : ℕ} (u : Fin m → Bool) (k : ℕ) (hk : k < m) :
    P u (k+1) = P u k + sgn (u ⟨k, hk⟩) := by
  have hs : ∑ i : Fin m, (if i = ⟨k, hk⟩ then sgn (u i) else 0) = sgn (u ⟨k, hk⟩) := by
    simp
  unfold P
  rw [← hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    have h3 : i ≠ ⟨k, hk⟩ := by intro h; rw [h] at h1; simp at h1
    simp [h1, h2, h3]
  · by_cases h4 : i.val = k
    · have : i = ⟨k,hk⟩ := Fin.ext h4
      subst this; simp
    · have h2 : ¬ i.val < k + 1 := by omega
      have h3 : i ≠ ⟨k, hk⟩ := by intro h; apply h4; rw [h]
      simp [h1, h2, h3]

lemma g3_P_total {m : ℕ} (u : Fin m → Bool) :
    P u m = 2 * ((Finset.univ.filter (fun i => u i = true)).card : ℤ) - m := by
  have h1 : P u m = ∑ i : Fin m, sgn (u i) := by
    unfold P; exact Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  rw [h1, Finset.natCast_card_filter, Finset.mul_sum]
  have : (m:ℤ) = ∑ i : Fin m, (1:ℤ) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases u i <;> simp [sgn]

lemma g3_mem_words (r : ℕ) (u : Fin (2*r) → Bool) : u ∈ words (2*r) r ↔ P u (2*r) = 0 := by
  unfold words
  rw [Finset.mem_filter, g3_P_total]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h; rw [h]; push_cast; ring
  · intro h
    have : ((Finset.univ.filter (fun i => u i = true)).card : ℤ) = r := by push_cast at h; linarith
    exact_mod_cast this

noncomputable def g3_M {m : ℕ} (u : Fin m → Bool) : ℤ := (Finset.range (m+1)).sup' ⟨0, by simp⟩ (P u)
noncomputable def g3_N {m : ℕ} (u : Fin m → Bool) : ℤ := (Finset.range (m+1)).inf' ⟨0, by simp⟩ (P u)

lemma g3_spanN_eq {m : ℕ} (u : Fin m → Bool) : spanN u = (g3_M u - g3_N u).toNat := rfl

lemma g3_le_M {m : ℕ} (u : Fin m → Bool) (k : ℕ) (hk : k ≤ m) : P u k ≤ g3_M u := by
  unfold g3_M; exact Finset.le_sup' (P u) (Finset.mem_range.mpr (by omega))

lemma g3_N_le {m : ℕ} (u : Fin m → Bool) (k : ℕ) (hk : k ≤ m) : g3_N u ≤ P u k := by
  unfold g3_N; exact Finset.inf'_le (P u) (Finset.mem_range.mpr (by omega))

lemma g3_M_att {m : ℕ} (u : Fin m → Bool) : ∃ a ≤ m, P u a = g3_M u := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (m+1)) ⟨0, by simp⟩ (P u)
  exact ⟨i, by simp at hi; omega, by unfold g3_M; exact e.symm⟩

lemma g3_N_att {m : ℕ} (u : Fin m → Bool) : ∃ a ≤ m, P u a = g3_N u := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (m+1)) ⟨0, by simp⟩ (P u)
  exact ⟨i, by simp at hi; omega, by unfold g3_N; exact e.symm⟩

lemma g3_det_iff (s : ℕ) {m : ℕ} (u : Fin m → Bool) : Det s u ↔ s ≤ spanN u := by
  rw [g3_spanN_eq]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    have := g3_le_M u a ha; have := g3_N_le u a ha
    have := g3_le_M u b hb; have := g3_N_le u b hb
    omega
  · intro h
    obtain ⟨a, ha, ea⟩ := g3_M_att u
    obtain ⟨b, hb, eb⟩ := g3_N_att u
    refine ⟨a, ha, b, hb, ?_⟩
    rw [ea, eb]; omega

lemma g3_good_iff {m : ℕ} (u : Fin m → Bool) (v : ℕ) (c : ℤ) :
    (∀ k ≤ m, 0 ≤ c + P u k ∧ c + P u k < v) ↔ (0 ≤ c + g3_N u ∧ c + g3_M u < v) := by
  constructor
  · intro hg
    obtain ⟨a, ha, ea⟩ := g3_M_att u
    obtain ⟨b, hb, eb⟩ := g3_N_att u
    have h1 := (hg a ha).2
    have h2 := (hg b hb).1
    rw [ea] at h1; rw [eb] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩ k hk
    have := g3_le_M u k hk; have := g3_N_le u k hk
    constructor <;> omega

lemma g3_count (v : ℕ) (N M : ℤ) (hN : N ≤ 0) (hM : 0 ≤ M) :
    (Finset.univ.filter (fun c : Fin v => 0 ≤ (c.val:ℤ) + N ∧ (c.val:ℤ) + M < v)).card
      = v - (M - N).toNat := by
  rw [show v - (M - N).toNat = (v - M.toNat) - (-N).toNat by omega]
  rw [← Nat.card_Ico (-N).toNat (v - M.toNat)]
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_Ico]
    omega
  · intro a _ b _ h; exact Fin.ext h
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    refine ⟨⟨n, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

def g3_f {m v : ℕ} (h : Fin (m+1) → Fin v) : Fin m → Bool :=
  fun j => decide ((h j.succ).val = (h j.castSucc).val + 1)

lemma g3_val {m v : ℕ} (h : Fin (m+1) → Fin v)
    (hstep : ∀ j : Fin m, (h j.castSucc).val+1 = (h j.succ).val ∨ (h j.succ).val+1 = (h j.castSucc).val) :
    ∀ k (hk : k < m+1), ((h ⟨k, hk⟩).val : ℤ) = (h 0).val + P (g3_f h) k := by
  intro k
  induction k with
  | zero => intro hk; rw [g3_P_zero, add_zero]; rfl
  | succ k ih =>
    intro hk
    have hk' : k < m := by omega
    have e := ih (by omega)
    have st := hstep ⟨k, hk'⟩
    have e1 : h (Fin.castSucc ⟨k, hk'⟩) = h ⟨k, by omega⟩ := rfl
    have e2 : h (Fin.succ ⟨k, hk'⟩) = h ⟨k+1, hk⟩ := rfl
    have hf : g3_f h ⟨k, hk'⟩ = decide ((h ⟨k+1, hk⟩).val = (h ⟨k, by omega⟩).val + 1) := rfl
    rw [e1, e2] at st
    rw [g3_P_succ _ k hk', hf]
    unfold sgn
    rcases st with st | st
    · have : (h ⟨k+1, hk⟩).val = (h ⟨k, by omega⟩).val + 1 := st.symm
      simp [this]; omega
    · have : (h ⟨k+1, hk⟩).val ≠ (h ⟨k, by omega⟩).val + 1 := by omega
      simp [this]; omega

def g3_hc {m v : ℕ} (u : Fin m → Bool) (c : Fin v) : Fin (m+1) → Fin v :=
  fun k => ⟨(((c.val:ℤ) + P u k.val).toNat) % v, Nat.mod_lt _ c.pos⟩

lemma g3_hc_val {m v : ℕ} (u : Fin m → Bool) (c : Fin v)
    (hg : ∀ k ≤ m, 0 ≤ (c.val:ℤ) + P u k ∧ (c.val:ℤ) + P u k < v) (k : Fin (m+1)) :
    ((g3_hc u c k).val : ℤ) = c.val + P u k.val := by
  have := hg k.val (by omega)
  unfold g3_hc
  simp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma g3_fiber (v r : ℕ) (u : Fin (2*r) → Bool) (hu : u ∈ words (2*r) r) :
    ((Finset.univ.filter (fun h : Fin (2*r+1) → Fin v =>
      h 0 = h (Fin.last (2*r)) ∧ ∀ j : Fin (2*r),
        (h j.castSucc).val+1 = (h j.succ).val ∨ (h j.succ).val+1 = (h j.castSucc).val)).filter
          (fun h => g3_f h = u)).card
      = (Finset.univ.filter (fun c : Fin v => 0 ≤ (c.val:ℤ) + g3_N u ∧ (c.val:ℤ) + g3_M u < v)).card := by
  have hP : P u (2*r) = 0 := (g3_mem_words r u).mp hu
  apply Finset.card_bij (fun h _ => h 0)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    obtain ⟨⟨_, hstep⟩, hf⟩ := hh
    rw [← g3_good_iff]
    intro k hk
    have e := g3_val h hstep k (by omega)
    rw [hf] at e
    have := (h ⟨k, by omega⟩).isLt
    constructor <;> omega
  · intro h1 hh1 h2 hh2 he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    obtain ⟨⟨_, hs1⟩, hf1⟩ := hh1
    obtain ⟨⟨_, hs2⟩, hf2⟩ := hh2
    funext k
    apply Fin.ext
    have e1 := g3_val h1 hs1 k.val k.isLt
    have e2 := g3_val h2 hs2 k.val k.isLt
    rw [hf1] at e1; rw [hf2] at e2
    rw [he] at e1
    have : ((h1 k).val : ℤ) = (h2 k).val := by
      simpa using e1.trans e2.symm
    exact_mod_cast this
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← g3_good_iff] at hc
    refine ⟨g3_hc u c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply Fin.ext
        have a := g3_hc_val u c hc 0
        have b := g3_hc_val u c hc (Fin.last (2*r))
        simp only [Fin.val_zero, Fin.val_last, g3_P_zero, hP] at a b
        omega
      · intro j
        have a := g3_hc_val u c hc j.castSucc
        have b := g3_hc_val u c hc j.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at a b
        rw [g3_P_succ u j.val j.isLt] at b
        simp only [Fin.eta] at b
        unfold sgn at b
        split_ifs at b <;> omega
      · funext j
        have a := g3_hc_val u c hc j.castSucc
        have b := g3_hc_val u c hc j.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at a b
        rw [g3_P_succ u j.val j.isLt] at b
        simp only [Fin.eta] at b
        unfold sgn at b
        unfold g3_f
        cases hu : u j <;> simp [hu] at b ⊢ <;> omega
    · apply Fin.ext
      have a := g3_hc_val u c hc 0
      simp only [Fin.val_zero, g3_P_zero] at a
      omega

lemma g3_walks_sum (v r : ℕ) : walksC v (2*r) = ∑ u ∈ words (2*r) r, (v - spanN u) := by
  unfold walksC
  rw [Finset.card_eq_sum_card_fiberwise (f := g3_f) (t := words (2*r) r)]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [g3_fiber v r u hu, g3_count v _ _ ?_ ?_, g3_spanN_eq]
    · have := g3_N_le u 0 (Nat.zero_le _); rw [g3_P_zero] at this; exact this
    · have := g3_le_M u 0 (Nat.zero_le _); rw [g3_P_zero] at this; exact this
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh
    obtain ⟨h0, hstep⟩ := hh
    rw [Finset.mem_coe, g3_mem_words]
    have e := g3_val h hstep (2*r) (by omega)
    have e1 : h ⟨2*r, by omega⟩ = h 0 := h0.symm
    rw [e1] at e
    linarith

theorem walks_diff (s r : ℕ) (hs : 1 ≤ s) :
    walksC s (2*r) = walksC (s-1) (2*r) + ((words (2*r) r).filter (fun u => ¬ Det s u)).card := by
  rw [g3_walks_sum, g3_walks_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs with hd
  · have : s ≤ spanN u := (g3_det_iff s u).mp hd
    omega
  · have : ¬ s ≤ spanN u := fun h => hd ((g3_det_iff s u).mpr h)
    omega

end PEqualNP.Outside.L_lib_2455_aux

namespace PEqualNP.Outside.L_lib_2455_aux

open Classical

theorem g5_P_append {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (k : ℕ) (hk : k ≤ a) :
    P (Fin.append u v) k = P u k := by
  unfold P
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h0 : (∑ x : Fin b, if a + (x : ℕ) < k then sgn (v x) else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right_iff]; intro h; omega)
  rw [h0, add_zero]

theorem g5_det_append (s : ℕ) {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (h : Det s u) :
    Det s (Fin.append u v) := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨x, by omega, y, by omega, ?_⟩
  rw [g5_P_append u v x hx, g5_P_append u v y hy]
  exact h

theorem g5_trues_append {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    (Finset.univ.filter (fun i => Fin.append u v i = true)).card =
      (Finset.univ.filter (fun i => u i = true)).card +
        (Finset.univ.filter (fun i => v i = true)).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem g5_append_inj {a b : ℕ} (p q : (Fin a → Bool) × (Fin b → Bool))
    (h : Fin.append p.1 p.2 = Fin.append q.1 q.2) : p = q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := congrFun h (Fin.castAdd b i)
    simpa only [Fin.append_left] using this
  · have := congrFun h (Fin.natAdd a i)
    simpa only [Fin.append_right] using this

theorem g5_block (a b t s : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, cnt a ij.1 s * b.choose ij.2 ≤ cnt (a+b) t s := by
  let F : ℕ × ℕ → Finset (Fin (a+b) → Bool) := fun ij =>
    (((words a ij.1).filter (fun u => Det s u)) ×ˢ words b ij.2).image
      (fun p => Fin.append p.1 p.2)
  have hcard : ∀ ij : ℕ × ℕ, (F ij).card = cnt a ij.1 s * b.choose ij.2 := by
    intro ij
    simp only [F]
    rw [Finset.card_image_of_injective _ (fun p q h => g5_append_inj p q h),
      Finset.card_product, words_card]
    rfl
  have hdisj : (↑(Finset.HasAntidiagonal.antidiagonal t) : Set (ℕ × ℕ)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [F, Finset.mem_image, Finset.mem_product, Finset.mem_filter, words,
      Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨⟨u, v⟩, ⟨⟨hu, _⟩, hv⟩, rfl⟩ := hw1
    obtain ⟨⟨u', v'⟩, ⟨⟨hu', _⟩, hv'⟩, he⟩ := hw2
    have e := g5_append_inj _ _ he
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    apply hxy
    exact Prod.ext (by simp only at hu hu'; omega) (by simp only at hu hu'; omega)
  have hsub : (Finset.HasAntidiagonal.antidiagonal t).biUnion F ⊆
      (words (a+b) t).filter (fun u => Det s u) := by
    intro w hw
    simp only [Finset.mem_biUnion, F, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      words, Finset.mem_univ, true_and, Finset.HasAntidiagonal.mem_antidiagonal] at hw
    obtain ⟨ij, hij, ⟨u, v⟩, ⟨⟨hu, hdet⟩, hv⟩, rfl⟩ := hw
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, g5_det_append s u v hdet⟩
    rw [g5_trues_append]
    simp only at hu hv
    omega
  calc ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, cnt a ij.1 s * b.choose ij.2
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, (F ij).card :=
        Finset.sum_congr rfl (fun ij _ => (hcard ij).symm)
    _ = ((Finset.HasAntidiagonal.antidiagonal t).biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ cnt (a+b) t s := Finset.card_le_card hsub

theorem g5_P_not {m : ℕ} (u : Fin m → Bool) (k : ℕ) :
    P (fun j => !(u j)) k = - P u k := by
  unfold P
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [h, ite_true]
    cases u i <;> simp [sgn]
  · simp [h]

theorem g5_trues_not {m : ℕ} (u : Fin m → Bool) :
    (Finset.univ.filter (fun i => (!(u i)) = true)).card =
      m - (Finset.univ.filter (fun i => u i = true)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => u i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter (fun i => (!(u i)) = true)) =
      Finset.univ.filter (fun i => ¬ (u i = true)) := by
    ext i; simp
  rw [e]; omega

theorem g5_det_not (s : ℕ) {m : ℕ} (u : Fin m → Bool) (h : Det s u) :
    Det s (fun j => !(u j)) := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨x, hx, y, hy, ?_⟩
  rw [g5_P_not, g5_P_not, show -P u x - -P u y = -(P u x - P u y) by ring, Int.natAbs_neg]
  exact h

theorem g5_cnt_symm (m i s : ℕ) (hi : i ≤ m) : cnt m i s = cnt m (m - i) s := by
  unfold cnt
  apply Finset.card_nbij' (fun u j => !(u j)) (fun u j => !(u j))
  · intro u hu
    simp only [Finset.coe_filter, words, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu ⊢
    exact ⟨by rw [g5_trues_not, hu.1], g5_det_not s u hu.2⟩
  · intro u hu
    simp only [Finset.coe_filter, words, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu ⊢
    exact ⟨by rw [g5_trues_not, hu.1]; omega, g5_det_not s u hu.2⟩
  · intro u _; funext j; simp
  · intro u _; funext j; simp

theorem g5_per_block (s i : ℕ) (hs : 2 ≤ s) :
    2*s * (2*s).choose i ≤ cnt (2*s) i s * (2*s).choose s := by
  rcases lt_trichotomy i s with h | h | h
  · have e1 := g5_cnt_symm (2*s) i s (by omega)
    have e2 : (2*s).choose i = (2*s).choose (2*s - i) := (Nat.choose_symm (by omega)).symm
    rw [e1, e2]
    exact (cnt_hi s (2*s-i) hs (by omega) (by omega)).le
  · subst h
    rw [cnt_mid i (by omega)]
  · by_cases h2 : i ≤ 2*s
    · exact (cnt_hi s i hs (by omega) h2).le
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

theorem g5_strict (s d : ℕ) (hs : 2 ≤ s) (hd : 1 ≤ d) :
    2*s*(2*(s+d)).choose (s+d) < cnt (2*(s+d)) (s+d) s * (2*s).choose s := by
  have e : 2*(s+d) = 2*s + 2*d := by ring
  rw [e, Nat.add_choose_eq, Finset.mul_sum]
  calc ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (s+d),
        2*s*((2*s).choose ij.1 * (2*d).choose ij.2)
      < ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (s+d),
        cnt (2*s) ij.1 s * (2*d).choose ij.2 * (2*s).choose s := by
        apply Finset.sum_lt_sum
        · intro ij _
          calc 2*s*((2*s).choose ij.1 * (2*d).choose ij.2)
              = (2*s*(2*s).choose ij.1) * (2*d).choose ij.2 := by ring
            _ ≤ (cnt (2*s) ij.1 s * (2*s).choose s) * (2*d).choose ij.2 :=
                Nat.mul_le_mul_right _ (g5_per_block s ij.1 hs)
            _ = _ := by ring
        · refine ⟨(s+1, d-1), ?_, ?_⟩
          · simp only [Finset.HasAntidiagonal.mem_antidiagonal]; omega
          · have h1 := cnt_hi s (s+1) hs le_rfl (by omega)
            have h2 : 0 < (2*d).choose (d-1) := Nat.choose_pos (by omega)
            calc 2*s*((2*s).choose (s+1) * (2*d).choose (d-1))
                = (2*s*(2*s).choose (s+1)) * (2*d).choose (d-1) := by ring
              _ < (cnt (2*s) (s+1) s * (2*s).choose s) * (2*d).choose (d-1) :=
                  mul_lt_mul_of_pos_right h1 h2
              _ = _ := by ring
    _ = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (s+d),
          cnt (2*s) ij.1 s * (2*d).choose ij.2) * (2*s).choose s := by rw [Finset.sum_mul]
    _ ≤ cnt (2*s+2*d) (s+d) s * (2*s).choose s := Nat.mul_le_mul_right _ (g5_block _ _ _ _)

theorem main_ineq (r s : ℕ) (hs : 2 ≤ s) (hr : s ≤ r) :
    2*s*(2*r).choose r ≤ cnt (2*r) r s * (2*s).choose s ∧
      (2*s*(2*r).choose r = cnt (2*r) r s * (2*s).choose s ↔ r = s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [add_zero]
    rw [cnt_mid s (by omega)]
    exact ⟨le_of_eq (by ring), by simp⟩
  · have h := g5_strict s d hs hd
    exact ⟨h.le, ⟨fun e => absurd e h.ne, fun e => by omega⟩⟩

end PEqualNP.Outside.L_lib_2455_aux

open PEqualNP.Outside.L_lib_2455_aux

theorem PEqualNP.Outside.L_lib_2455 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n s : ℕ, 2 ≤ s → 2*s ≤ n →
  let I := Fin n
  let O := I ≃ I
  let W := I → ℤ
  let balanced := fun (z : W) => (∀ label, (z label).natAbs ≤ 1) ∧ (∑ label, z label) = 0
  let mass := fun (z : W) => (Finset.univ.filter (fun label => 0 < z label)).card
  let pref := fun (o : O) (z : W) (a : I) => ∑ label : I, if label < a then z (o label) else 0
  let detects := fun (o : O) (z : W) =>
    ∃ a b : I, s ≤ (pref o z a - pref o z b).natAbs
  let hits := fun (z : W) => Finset.univ.filter (fun o : O => detects o z)
  let walks := fun (v l : ℕ) =>
    (Finset.univ.filter (fun h : Fin (l+1) → Fin v =>
      h 0 = h (Fin.last l) ∧ ∀ j : Fin l,
        (h j.castSucc).val+1 = (h j.succ).val ∨ (h j.succ).val+1 = (h j.castSucc).val)).card
  let M := Nat.choose (2*s) s
  (∀ z : W, balanced z →
    let r := mass z
    Nat.choose (2*r) r * (n.factorial-(hits z).card) + n.factorial * walks (s-1) (2*r)
      = n.factorial * walks s (2*r) ∧
    (s ≤ r → 2*s*n.factorial ≤ M*(hits z).card ∧
      (M*(hits z).card = 2*s*n.factorial ↔ r = s))) ∧
  ∀ (w : O → ℝ), (∀ o, 0 ≤ w o) → (∑ o, w o) = 1 →
    ∀ T : Finset I, T.card = 2*s → ∃ z : W, balanced z ∧ mass z = s ∧
      Finset.univ.filter (fun label => z label ≠ 0) = T ∧
      (M : ℝ)*(∑ o ∈ hits z, w o) ≤ (2*s : ℕ)) := by
  intro n s hs hsn I O W balanced mass pref detects hits walks M
  classical
  have hpref : ∀ o z a, pref o z a = PEqualNP.Outside.L_lib_2455_aux.pref o z a := by
    intro o z a
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases h : l < a <;> simp [h]
  have hdet : ∀ o z, detects o z ↔ PEqualNP.Outside.L_lib_2455_aux.detects s o z := by
    intro o z
    simp only [detects, PEqualNP.Outside.L_lib_2455_aux.detects, hpref]
    exact Iff.rfl
  have hhitsE : ∀ z, hits z = PEqualNP.Outside.L_lib_2455_aux.hits s z := by
    intro z; ext o; simp [hits, PEqualNP.Outside.L_lib_2455_aux.hits, hdet]
  have hwalks : ∀ v l, walks v l = walksC v l := by
    intro v l; simp only [walks, walksC]; congr 1; ext h; simp
  have hmass : ∀ z : W, mass z = (Finset.univ.filter (fun l => 0 < z l)).card := by
    intro z; simp only [mass]; congr 1; ext l; simp
  have hF : 0 < n.factorial := Nat.factorial_pos n
  have key : ∀ (r : ℕ) (T : Finset (Fin n)), T.card = 2*r → ∀ z : Fin n → ℤ, z ∈ ZT T →
      (2*r).choose r * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card = n.factorial * cnt (2*r) r s := by
    intro r T hT z hz
    have h1 : ∑ z' ∈ ZT T, (PEqualNP.Outside.L_lib_2455_aux.hits s z').card =
        (2*r).choose r * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card := by
      rw [Finset.sum_congr rfl (fun z' hz' => hits_card_eq s T z' z hz' hz), Finset.sum_const,
        ZT_card n r T hT, smul_eq_mul]
    have h2 : ∑ z' ∈ ZT T, (PEqualNP.Outside.L_lib_2455_aux.hits s z').card =
        n.factorial * cnt (2*r) r s := by
      have e1 : ∀ z', (PEqualNP.Outside.L_lib_2455_aux.hits s z').card =
          ∑ o : Equiv.Perm (Fin n), if PEqualNP.Outside.L_lib_2455_aux.detects s o z' then 1 else 0 := by
        intro z'; rw [PEqualNP.Outside.L_lib_2455_aux.hits, Finset.card_filter]
      simp only [e1]
      rw [Finset.sum_comm]
      have e2 : ∀ o : Equiv.Perm (Fin n),
          (∑ z' ∈ ZT T, if PEqualNP.Outside.L_lib_2455_aux.detects s o z' then 1 else 0) = cnt (2*r) r s := by
        intro o; rw [← Finset.card_filter]; exact compress n s r (by omega) o T hT
      simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    omega
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨h1, h0⟩ := hz
    have hsupp := support_card z h1 h0
    rw [← hmass z] at hsupp
    have hzT : z ∈ ZT (Finset.univ.filter (fun l => z l ≠ 0)) := (mem_ZT_iff _ z).2 ⟨h1, h0, rfl⟩
    have hk := key (mass z) _ hsupp z hzT
    have hle : (PEqualNP.Outside.L_lib_2455_aux.hits s z).card ≤ n.factorial := by
      calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
        _ = n.factorial := by simp [Fintype.card_perm]
    have hC := Finset.card_filter_add_card_filter_not (s := words (2 * mass z) (mass z)) (fun u => Det s u)
    rw [words_card] at hC
    have hw := walks_diff s (mass z) (by omega)
    show _ ∧ _
    rw [hhitsE, hwalks, hwalks]
    refine ⟨?_, ?_⟩
    · have hC' : (cnt (2 * mass z) (mass z) s : ℤ) +
          (((words (2 * mass z) (mass z)).filter (fun u => ¬ Det s u)).card : ℤ) = ((2 * mass z).choose (mass z) : ℤ) := by
        exact_mod_cast hC
      zify [hle]
      have hk' : ((2 * mass z).choose (mass z) : ℤ) * ((PEqualNP.Outside.L_lib_2455_aux.hits s z).card : ℤ) =
          (n.factorial : ℤ) * (cnt (2 * mass z) (mass z) s : ℤ) := by exact_mod_cast hk
      have hw' : (walksC s (2 * mass z) : ℤ) = (walksC (s-1) (2 * mass z) : ℤ) +
          (((words (2 * mass z) (mass z)).filter (fun u => ¬ Det s u)).card : ℤ) := by exact_mod_cast hw
      linear_combination (-1 : ℤ) * hk' - (n.factorial : ℤ) * hC' - (n.factorial : ℤ) * hw'
    · intro hr
      obtain ⟨hA, hB⟩ := main_ineq (mass z) s hs hr
      have hCpos : 0 < (2 * mass z).choose (mass z) := Nat.choose_pos (by omega)
      have hM : M = (2*s).choose s := rfl
      rw [hM]
      have hk2 : n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) =
          (2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card * (2 * mass z).choose (mass z) := by
        rw [show n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) =
          (n.factorial * cnt (2 * mass z) (mass z) s) * (2*s).choose s by ring, ← hk]; ring
      constructor
      · have : 2 * s * n.factorial * (2 * mass z).choose (mass z) ≤
            (2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card * (2 * mass z).choose (mass z) := by
          calc 2 * s * n.factorial * (2 * mass z).choose (mass z)
              = n.factorial * (2 * s * (2 * mass z).choose (mass z)) := by ring
            _ ≤ n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) := Nat.mul_le_mul_left _ hA
            _ = (2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card * (2 * mass z).choose (mass z) := hk2
        exact Nat.le_of_mul_le_mul_right this hCpos
      · rw [← hB]
        constructor
        · intro h
          have : n.factorial * (2 * s * (2 * mass z).choose (mass z)) =
              n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) := by
            calc n.factorial * (2 * s * (2 * mass z).choose (mass z))
                = (2 * s * n.factorial) * (2 * mass z).choose (mass z) := by ring
              _ = ((2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card) * (2 * mass z).choose (mass z) := by rw [h]
              _ = n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) := hk2.symm
          exact Nat.eq_of_mul_eq_mul_left hF this
        · intro h
          have : (2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card * (2 * mass z).choose (mass z) =
              2 * s * n.factorial * (2 * mass z).choose (mass z) := by
            calc (2*s).choose s * (PEqualNP.Outside.L_lib_2455_aux.hits s z).card * (2 * mass z).choose (mass z)
                = n.factorial * (cnt (2 * mass z) (mass z) s * (2*s).choose s) := hk2.symm
              _ = n.factorial * (2 * s * (2 * mass z).choose (mass z)) := by rw [h]
              _ = 2 * s * n.factorial * (2 * mass z).choose (mass z) := by ring
          exact Nat.eq_of_mul_eq_mul_right hCpos this
  · intro w hw0 hw1 T hT
    have hZc : (ZT T).card = (2*s).choose s := ZT_card n s T hT
    have hne : (ZT T).Nonempty := by
      rw [← Finset.card_pos, hZc]; exact Nat.choose_pos (by omega)
    have hsum : ∑ z ∈ ZT T, ∑ o ∈ PEqualNP.Outside.L_lib_2455_aux.hits s z, w o = (2*s : ℝ) := by
      have e1 : ∀ z, ∑ o ∈ PEqualNP.Outside.L_lib_2455_aux.hits s z, w o =
          ∑ o : Equiv.Perm (Fin n), if PEqualNP.Outside.L_lib_2455_aux.detects s o z then w o else 0 := by
        intro z; rw [PEqualNP.Outside.L_lib_2455_aux.hits, Finset.sum_filter]
      simp only [e1]
      rw [Finset.sum_comm]
      have e2 : ∀ o : Equiv.Perm (Fin n),
          (∑ z ∈ ZT T, if PEqualNP.Outside.L_lib_2455_aux.detects s o z then w o else 0) = (2*s : ℝ) * w o := by
        intro o
        rw [← Finset.sum_filter, Finset.sum_const, compress n s s (by omega) o T hT, cnt_mid s (by omega),
          nsmul_eq_mul]
        push_cast; ring
      have hw1' : ∑ i : Equiv.Perm (Fin n), w i = 1 := by convert hw1
      simp only [e2, ← Finset.mul_sum, hw1', mul_one]
    obtain ⟨z, hz, hzle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun z => ((2*s).choose s : ℝ) * ∑ o ∈ PEqualNP.Outside.L_lib_2455_aux.hits s z, w o)
      (g := fun _ => ((2*s : ℕ) : ℝ)) (by
        rw [← Finset.mul_sum, hsum, Finset.sum_const, hZc, nsmul_eq_mul]; push_cast; ring_nf; rfl)
    obtain ⟨h1, h0, hsup⟩ := (mem_ZT_iff T z).1 hz
    refine ⟨z, ⟨h1, h0⟩, ?_, by rw [← hsup]; ext l; simp, ?_⟩
    · have := support_card z h1 h0
      rw [hsup, hT, ← hmass z] at this
      omega
    · rw [hhitsE]; exact hzle
