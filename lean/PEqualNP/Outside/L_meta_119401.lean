import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119401

theorem getOfFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem chooseTwoSucc (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ' b 1, Nat.choose_one_right, Nat.add_comm]

theorem edgeIdxLt {a b v : ℕ} (hab : a < b) (hbv : b < v) :
    b * (b - 1) / 2 + a < v * (v - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ v by omega)
  rw [chooseTwoSucc] at h
  omega

def P (k e : ℕ) : Prop :=
  (1 ≤ e ∧ e ≤ k * (k - 1) / 2) ∨ e = (k + 1) * (k + 1 - 1) / 2 + 1

def gx (k v : ℕ) : Fin (v * (v - 1) / 2) → Bool := fun e =>
  decide ((1 ≤ e.val ∧ e.val ≤ k * (k - 1) / 2) ∨ e.val = (k + 1) * (k + 1 - 1) / 2 + 1)

def Rs (k a b : ℕ) : Prop :=
  (a < k ∧ b < k ∧ a + b ≠ 1) ∨ (a = 0 ∧ b = k) ∨ (a = k ∧ b = 0) ∨
    (a = 1 ∧ b = k + 1) ∨ (a = k + 1 ∧ b = 1)

theorem edgeIff (k a b : ℕ) (hk : 2 ≤ k) (hab : a < b) :
    P k (b * (b - 1) / 2 + a) ↔ Rs k a b := by
  unfold P Rs
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, ← Nat.choose_two_right]
  have c1 : Nat.choose 1 2 = 0 := by decide
  have c2 : Nat.choose 2 2 = 1 := by decide
  have sk := chooseTwoSucc k
  have sk1 := chooseTwoSucc (k + 1)
  have sb := chooseTwoSucc b
  have mk2 := Nat.choose_le_choose 2 hk
  rcases Nat.lt_trichotomy b k with h | h | h
  · have m1 := Nat.choose_le_choose 2 (show b + 1 ≤ k by omega)
    by_cases hb1 : b = 1
    · subst hb1
      omega
    · have m2 := Nat.choose_le_choose 2 (show 2 ≤ b by omega)
      omega
  · subst h
    omega
  · by_cases hb : b = k + 1
    · subst hb
      omega
    · have m1 := Nat.choose_le_choose 2 (show k + 2 ≤ b by omega)
      have sk2 := chooseTwoSucc (k + 1)
      have e : k + 1 + 1 = k + 2 := rfl
      rw [e] at sk2
      omega

theorem adjIff (k v a b : ℕ) (hk : 2 ≤ k) (hne : a ≠ b) (ha : a < v) (hb : b < v) :
    (List.ofFn (gx k v)).getD (max a b * (max a b - 1) / 2 + min a b) false = true ↔
      Rs k a b := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega), getOfFn _ _ (edgeIdxLt h hb)]
    simp only [gx, decide_eq_true_eq]
    exact edgeIff k a b hk h
  · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega), getOfFn _ _ (edgeIdxLt h ha)]
    simp only [gx, decide_eq_true_eq]
    refine (edgeIff k b a hk h).trans ?_
    unfold Rs
    omega

theorem gxCount (k v : ℕ) (hk : 3 ≤ k) (hv : k + 2 ≤ v) :
    (List.ofFn (gx k v)).count true = k * (k - 1) / 2 + 1 := by
  rw [List.count_ofFn]
  have hlt : (k + 1) * (k + 1 - 1) / 2 + 1 < v * (v - 1) / 2 :=
    edgeIdxLt (show 1 < k + 1 by omega) (show k + 1 < v by omega)
  have hck : k * (k - 1) / 2 < (k + 1) * (k + 1 - 1) / 2 + 1 := by
    rw [← Nat.choose_two_right, ← Nat.choose_two_right, chooseTwoSucc]
    omega
  have hmap : (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => gx k v e = true)).map
      Fin.valEmbedding = insert ((k + 1) * (k + 1 - 1) / 2 + 1) (Finset.Icc 1 (k * (k - 1) / 2)) := by
    ext e
    rw [Finset.mem_map, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have := (Finset.mem_filter.mp hf).2
      simp only [gx, decide_eq_true_eq] at this
      rcases this with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      have he : e < v * (v - 1) / 2 := by
        rcases h with h | h <;> omega
      refine ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [gx, decide_eq_true_eq]
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  rw [← Finset.card_map Fin.valEmbedding, hmap,
    Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
  omega

theorem gxFree (k v : ℕ) (hk : 3 ≤ k) :
    ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn (gx k v)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  rintro ⟨S, hSk, hS⟩
  have hadj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Rs k p.val q.val := by
    intro p hp q hq hne
    have hv : p.val ≠ q.val := fun e => hne (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · have := hS p hp q hq h
      rw [getOfFn _ _ (edgeIdxLt h q.isLt)] at this
      simp only [gx, decide_eq_true_eq] at this
      exact (edgeIff k _ _ (by omega) h).mp this
    · have := hS q hq p hp h
      rw [getOfFn _ _ (edgeIdxLt h p.isLt)] at this
      simp only [gx, decide_eq_true_eq] at this
      have := (edgeIff k _ _ (by omega) h).mp this
      unfold Rs at this ⊢
      omega
  have hlow : ∀ i ∈ S, i.val < k := by
    intro i hi
    by_contra hge
    have hc : 1 < (S.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hc
    obtain ⟨hpi, hpS⟩ := Finset.mem_erase.mp hp
    obtain ⟨hqi, hqS⟩ := Finset.mem_erase.mp hq
    have r1 := hadj p hpS i hi hpi
    have r2 := hadj q hqS i hi hqi
    apply hpq
    apply Fin.ext
    unfold Rs at r1 r2
    omega
  have himg : S.image Fin.val = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hlow i hi)
    · rw [Finset.card_range, Finset.card_image_of_injective _ Fin.val_injective, hSk]
  have h0 : 0 ∈ S.image Fin.val := by rw [himg, Finset.mem_range]; omega
  have h1 : 1 ∈ S.image Fin.val := by rw [himg, Finset.mem_range]; omega
  obtain ⟨z, hz, ez⟩ := Finset.mem_image.mp h0
  obtain ⟨o, ho, eo⟩ := Finset.mem_image.mp h1
  have := hadj z hz o ho (fun e => by rw [e] at ez; omega)
  unfold Rs at this
  omega

theorem degLower (k v : ℕ) (hk : 2 ≤ k) (a : Fin v) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t < v ∧ t ≠ a.val ∧ Rs k a.val t) :
    T.card ≤ (Finset.univ.filter (fun b : Fin v => b ≠ a ∧
      (List.ofFn (gx k v)).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 +
        min (a : ℕ) (b : ℕ)) false = true)).card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hT t ht
  refine Finset.mem_image.mpr ⟨⟨t, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
  · intro e
    exact h2 (congrArg Fin.val e)
  · exact (adjIff k v a.val t hk (fun e => h2 e.symm) a.isLt h1).mpr h3

theorem gxDeg (k v : ℕ) (hk : 3 ≤ k) (hv : k + 2 ≤ v) (a : Fin v) :
    (Finset.univ.filter (fun b : Fin v => b ≠ a ∧
      (List.ofFn (gx k v)).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 +
        min (a : ℕ) (b : ℕ)) false = true)).card ≤ 1 ∨
    k - 1 ≤ (Finset.univ.filter (fun b : Fin v => b ≠ a ∧
      (List.ofFn (gx k v)).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 +
        min (a : ℕ) (b : ℕ)) false = true)).card := by
  by_cases hak : a.val < k
  · right
    by_cases h0 : a.val = 0
    · refine le_trans ?_ (degLower k v (by omega) a (Finset.Icc 2 k) ?_)
      · rw [Nat.card_Icc]
        omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        unfold Rs
        omega
    · by_cases h1 : a.val = 1
      · refine le_trans ?_ (degLower k v (by omega) a (insert (k + 1) (Finset.Icc 2 (k - 1))) ?_)
        · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
          omega
        · intro t ht
          rw [Finset.mem_insert, Finset.mem_Icc] at ht
          unfold Rs
          omega
      · refine le_trans ?_ (degLower k v (by omega) a ((Finset.range k).erase a.val) ?_)
        · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hak), Finset.card_range]
        · intro t ht
          rw [Finset.mem_erase, Finset.mem_range] at ht
          unfold Rs
          omega
  · left
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨_, hpa, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqa, hqb⟩ := Finset.mem_filter.mp hq
    have r1 := (adjIff k v a.val p.val (by omega)
      (fun e => hpa (Fin.ext e.symm)) a.isLt p.isLt).mp hpb
    have r2 := (adjIff k v a.val q.val (by omega)
      (fun e => hqa (Fin.ext e.symm)) a.isLt q.isLt).mp hqb
    apply Fin.ext
    unfold Rs at r1 r2
    omega

end PEqualNP.Outside.L_meta_119401

theorem PEqualNP.Outside.L_meta_119401 :
∀ (k v : ℕ), 3 ≤ k → k + 2 ≤ v →
  ∃ x : Fin (v * (v - 1) / 2) → Bool,
    (List.ofFn x).count true = k * (k - 1) / 2 + 1 ∧
    ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
    ∀ a : Fin v, (Finset.univ.filter (fun b : Fin v => b ≠ a ∧ (List.ofFn x).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card ≤ 1 ∨ k - 1 ≤ (Finset.univ.filter (fun b : Fin v => b ≠ a ∧ (List.ofFn x).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card :=
  fun k v hk hv => ⟨PEqualNP.Outside.L_meta_119401.gx k v, PEqualNP.Outside.L_meta_119401.gxCount k v hk hv, PEqualNP.Outside.L_meta_119401.gxFree k v hk, PEqualNP.Outside.L_meta_119401.gxDeg k v hk hv⟩
