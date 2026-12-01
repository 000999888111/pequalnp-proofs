import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116399

theorem tri_succ (b : ℕ) : (b + 1) * (b + 1 - 1) / 2 = b * (b - 1) / 2 + b := by
  have h : (b + 1) * (b + 1 - 1) = b * (b - 1) + b * 2 := by
    cases b with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem tri_mono {b b' : ℕ} (h : b ≤ b') : b * (b - 1) / 2 ≤ b' * (b' - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem tri_lt {a b b' : ℕ} (hab : a < b) (hb : b < b') :
    b * (b - 1) / 2 + a < b' * (b' - 1) / 2 := by
  have h1 := tri_succ b
  have h2 := tri_mono (show b + 1 ≤ b' by omega)
  omega

theorem pair_inj {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : b * (b - 1) / 2 + a = b' * (b' - 1) / 2 + a') : a = a' ∧ b = b' := by
  rcases lt_trichotomy b b' with hl | he | hg
  · have := tri_lt hab hl
    omega
  · subst he
    omega
  · have := tri_lt hab' hg
    omega

end PEqualNP.Outside.L_meta_116399

open PEqualNP.Outside.L_meta_116399 in
theorem PEqualNP.Outside.L_meta_116399 : (∀ v k m : ℕ, 3 ≤ k → m + k ≤ v + 1 →
  ∀ G : (Fin m → Fin (k - 1)) → Fin (v * (v - 1) / 2) → Bool,
    (∀ (c : Fin m → Fin (k - 1)) (e : Fin (v * (v - 1) / 2)), G c e = true ↔
      ∃ a b : Fin v, a < b ∧ e.val = b.val * (b.val - 1) / 2 + a.val ∧
        (b.val < k - 1 ∨ (a.val < k - 1 ∧ ∃ i : Fin m, b.val = k - 1 + i.val ∧ (c i).val ≠ a.val))) →
  (∀ c : Fin m → Fin (k - 1), (List.ofFn (G c)).count true = (k - 1).choose 2 + (k - 2) * m) ∧
  (∀ c : Fin m → Fin (k - 1), ¬ ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
      e.val = b.val * (b.val - 1) / 2 + a.val → G c e = true) ∧
  (∀ c c' : Fin m → Fin (k - 1), c ≠ c' → ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
      e.val = b.val * (b.val - 1) / 2 + a.val → (G c e || G c' e) = true) ∧
  (∀ H : Fin (v * (v - 1) / 2) → Bool,
    (¬ ∃ K : Finset (Fin v), K.card = k ∧
      ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
        e.val = b.val * (b.val - 1) / 2 + a.val → H e = true) →
    ∀ c c' : Fin m → Fin (k - 1), (∀ e, G c e = true → H e = true) →
      (∀ e, G c' e = true → H e = true) → c = c')) := by
  intro v k m hk hmk G hG
  classical

  have hidx : ∀ a b : Fin v, a < b → b.val * (b.val - 1) / 2 + a.val < v * (v - 1) / 2 :=
    fun a b hab => tri_lt (Fin.lt_def.mp hab) b.isLt

  have h3 : ∀ c c' : Fin m → Fin (k - 1), c ≠ c' → ∃ K : Finset (Fin v), K.card = k ∧
      ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
        e.val = b.val * (b.val - 1) / 2 + a.val → (G c e || G c' e) = true := by
    intro c c' hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hiv : (c i).val ≠ (c' i).val := fun h => hi (Fin.ext h)
    let g : Fin k → Fin v := fun j =>
      if h : j.val < k - 1 then ⟨j.val, by have := i.isLt; omega⟩
      else ⟨k - 1 + i.val, by have := i.isLt; omega⟩
    have hgv : ∀ j, (g j).val = if j.val < k - 1 then j.val else k - 1 + i.val := by
      intro j
      simp only [g]
      split_ifs <;> rfl
    have ginj : Function.Injective g := by
      intro j j' h
      have h' := congrArg Fin.val h
      rw [hgv, hgv] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fin]
    · intro a ha b hb hab e he
      obtain ⟨ja, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨jb, -, rfl⟩ := Finset.mem_image.mp hb
      have hab' := Fin.lt_def.mp hab
      have hja := hgv ja
      have hjb := hgv jb
      rw [Bool.or_eq_true]
      by_cases hbk : (g jb).val < k - 1
      · left
        exact (hG c e).mpr ⟨g ja, g jb, hab, he, Or.inl hbk⟩
      · have hbi : (g jb).val = k - 1 + i.val := by
          split_ifs at hjb <;> omega
        have hak : (g ja).val < k - 1 := by
          split_ifs at hja <;> omega
        by_cases hca : (c i).val = (g ja).val
        · right
          exact (hG c' e).mpr ⟨g ja, g jb, hab, he, Or.inr ⟨hak, i, hbi, by omega⟩⟩
        · left
          exact (hG c e).mpr ⟨g ja, g jb, hab, he, Or.inr ⟨hak, i, hbi, hca⟩⟩
  refine ⟨?_, ?_, h3, ?_⟩
  ·
    intro c
    rw [List.count_ofFn]
    let P : ℕ → ℕ → Prop := fun a b => b < k - 1 ∨ (a < k - 1 ∧
      ∃ i : Fin m, b = k - 1 + i.val ∧ (c i).val ≠ a)
    let A : ℕ → Finset ℕ := fun b => (Finset.range b).filter (fun a => P a b)
    let E : Finset ℕ := (Finset.range v).biUnion
      (fun b => (A b).image (fun a => b * (b - 1) / 2 + a))
    have hE : (Finset.univ.filter (fun e => G c e = true)).map Fin.valEmbedding = E := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, E, A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨a, b, hab, hex, hP⟩ := (hG c e).mp he
        exact ⟨b.val, b.isLt, a.val, ⟨Fin.lt_def.mp hab, hP⟩, hex.symm⟩
      · rintro ⟨b, hb, a, ⟨hab, hP⟩, rfl⟩
        have hlt := tri_lt hab hb
        refine ⟨⟨_, hlt⟩, (hG c _).mpr ⟨⟨a, by omega⟩, ⟨b, hb⟩, Fin.lt_def.mpr hab, rfl, hP⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hE]
    have hEcard : E.card = ∑ b ∈ Finset.range v, (A b).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro b _
        exact Finset.card_image_of_injective _ (add_right_injective _)
      · intro b _ b' _ hbb'
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a', ha', he⟩ := Finset.mem_image.mp hx'
        have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
        exact hbb' (pair_inj ha2 ha1 he).2.symm
    rw [hEcard]
    obtain ⟨r, hr⟩ : ∃ r, v = (k - 1) + m + r := ⟨v - (k - 1) - m, by omega⟩
    rw [hr, Finset.sum_range_add, Finset.sum_range_add]
    have s1 : ∑ b ∈ Finset.range (k - 1), (A b).card = ∑ b ∈ Finset.range (k - 1), b := by
      apply Finset.sum_congr rfl
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have : A b = Finset.range b := Finset.filter_true_of_mem (fun a _ => Or.inl hb')
      rw [this, Finset.card_range]
    have s2 : ∑ j ∈ Finset.range m, (A (k - 1 + j)).card = ∑ j ∈ Finset.range m, (k - 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have : A (k - 1 + j) = (Finset.range (k - 1)).erase (c ⟨j, hj'⟩).val := by
        ext a
        simp only [A, P, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨ha, h | ⟨hak, i, hi, hci⟩⟩
          · omega
          · have : i = ⟨j, hj'⟩ := Fin.ext (by simp only; omega)
            subst this
            exact ⟨fun h => hci h.symm, hak⟩
        · rintro ⟨hne, hak⟩
          exact ⟨by omega, Or.inr ⟨hak, ⟨j, hj'⟩, rfl, fun h => hne h.symm⟩⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_range.mpr (c ⟨j, hj'⟩).isLt),
        Finset.card_range]
      omega
    have s3 : ∑ j ∈ Finset.range r, (A (k - 1 + m + j)).card = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      rintro a _ (h | ⟨_, i, hi, _⟩)
      · omega
      · have := i.isLt
        omega
    rw [s1, s2, s3, Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.choose_two_right]
    ring
  ·
    rintro c ⟨K, hK, hall⟩
    have adj : ∀ a ∈ K, ∀ b ∈ K, a < b → (b.val < k - 1 ∨ (a.val < k - 1 ∧
        ∃ i : Fin m, b.val = k - 1 + i.val ∧ (c i).val ≠ a.val)) := by
      intro a ha b hb hab
      have h := hall a ha b hb hab ⟨_, hidx a b hab⟩ rfl
      rw [hG] at h
      obtain ⟨a', b', hab', he, hP⟩ := h
      obtain ⟨h1, h2⟩ := pair_inj (Fin.lt_def.mp hab) (Fin.lt_def.mp hab') he
      rw [h1, h2]
      exact hP
    let col : Fin v → ℕ := fun x =>
      if x.val < k - 1 then x.val
      else if h : x.val - (k - 1) < m then (c ⟨x.val - (k - 1), h⟩).val else 0
    have hmaps : ∀ x ∈ K, col x ∈ Finset.range (k - 1) := by
      intro x _
      rw [Finset.mem_range]
      simp only [col]
      split_ifs
      · assumption
      · exact Fin.isLt _
      · omega
    have hcard : (Finset.range (k - 1)).card < K.card := by
      rw [Finset.card_range, hK]
      omega
    have hne : ∀ x ∈ K, ∀ y ∈ K, x < y → col x ≠ col y := by
      intro x hx y hy hxy
      have hxy' := Fin.lt_def.mp hxy
      rcases adj x hx y hy hxy with h | ⟨hxk, i, hyi, hci⟩
      · have hx : x.val < k - 1 := by omega
        simp only [col, if_pos h, if_pos hx]
        omega
      · have hy : ¬ y.val < k - 1 := by omega
        have hm : y.val - (k - 1) < m := by omega
        have hii : (⟨y.val - (k - 1), hm⟩ : Fin m) = i := Fin.ext (by simp only; omega)
        simp only [col, if_pos hxk, if_neg hy, dif_pos hm, hii]
        exact fun h => hci h.symm
    obtain ⟨x, hx, y, hy, hxy, hcol⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hne x hx y hy h hcol
    · exact hne y hy x hx h hcol.symm
  · intro H hH c c' hc hc'
    by_contra hne
    obtain ⟨K, hK, hKall⟩ := h3 c c' hne
    refine hH ⟨K, hK, fun a ha b hb hab e he => ?_⟩
    have h := hKall a ha b hb hab e he
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hc e h
    · exact hc' e h
