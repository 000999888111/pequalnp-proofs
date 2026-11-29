import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2674_aux

section PosetIdeals

variable {α : Type*} [DecidableEq α]

def IsDown (B : Finset α) (le : α → α → Prop) (I : Finset α) : Prop :=
  I ⊆ B ∧ ∀ x ∈ B, ∀ y ∈ I, le x y → x ∈ I

open Classical in
noncomputable def ideals (B : Finset α) (le : α → α → Prop) : Finset (Finset α) :=
  B.powerset.filter (IsDown B le)

lemma exists_maximal_of_poset (B : Finset α) (le : α → α → Prop)
    (htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, le a b → le b c → le a c)
    (hanti : ∀ a ∈ B, ∀ b ∈ B, le a b → le b a → a = b)
    (hne : B.Nonempty) :
    ∃ x ∈ B, ∀ y ∈ B, le x y → y = x := by
  induction hn : B.card generalizing B with
  | zero => exact absurd (Finset.card_eq_zero.mp hn) (Finset.nonempty_iff_ne_empty.mp hne)
  | succ m ih =>
    obtain ⟨a, ha⟩ := hne
    by_cases hmax : ∀ y ∈ B, le a y → y = a
    · exact ⟨a, ha, hmax⟩
    · have hex : ∃ b ∈ B, le a b ∧ b ≠ a := by
        by_contra h
        apply hmax
        intro y hy hay
        by_contra hne
        exact h ⟨y, hy, hay, hne⟩
      obtain ⟨b, hb, hab, hba⟩ := hex
      let B' := B.erase a
      have hB'card : B'.card = m := by
        rw [Finset.card_erase_of_mem ha, hn]; rfl
      have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hB'sub : B' ⊆ B := Finset.erase_subset a B
      obtain ⟨x, hx', hxmax⟩ := ih B'
        (fun u hu v hv w hw => htrans u (hB'sub hu) v (hB'sub hv) w (hB'sub hw))
        (fun u hu v hv => hanti u (hB'sub hu) v (hB'sub hv))
        ⟨b, hb'⟩ hB'card
      refine ⟨x, hB'sub hx', fun y hy hxy => ?_⟩
      by_cases hya : y = a
      · subst y
        have hxa : le x a := hxy
        have hxb : le x b := htrans x (hB'sub hx') a ha b hb hxa hab
        have hbx : b = x := hxmax b hb' hxb
        subst b
        exact hanti a ha x (hB'sub hx') hab hxa
      · exact hxmax y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy

open Classical in
lemma ideals_card_ge_succ (B : Finset α) (le : α → α → Prop)
    (htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, le a b → le b c → le a c)
    (hanti : ∀ a ∈ B, ∀ b ∈ B, le a b → le b a → a = b) :
    B.card + 1 ≤ (ideals B le).card := by
  induction hn : B.card generalizing B with
  | zero =>
    have hB0 : B = ∅ := Finset.card_eq_zero.mp hn
    subst hB0
    have hmem : (∅ : Finset α) ∈ ideals ∅ le := by
      simp [ideals, IsDown]
    have hpos : 0 < (ideals ∅ le).card := Finset.card_pos.mpr ⟨∅, hmem⟩
    omega
  | succ m ih =>
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hxmax⟩ := exists_maximal_of_poset B le htrans hanti hne
    let B' := B.erase x
    have hB'sub : B' ⊆ B := Finset.erase_subset x B
    have hB'card : B'.card = m := by rw [Finset.card_erase_of_mem hx, hn]; rfl
    have hih := ih B'
      (fun u hu v hv w hw => htrans u (hB'sub hu) v (hB'sub hv) w (hB'sub hw))
      (fun u hu v hv => hanti u (hB'sub hu) v (hB'sub hv))
      hB'card
    have hsub : ideals B' le ⊆ (ideals B le).erase B := by
      intro I hI
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase] at hI ⊢
      refine ⟨?_, hI.1.trans hB'sub, hI.1.trans hB'sub, ?_⟩
      · intro hIB
        have hxI : x ∈ I := hIB ▸ hx
        exact (Finset.mem_erase.mp (hI.1 hxI)).1 rfl
      · intro u hu y hy huy
        have hyB' : y ∈ B' := hI.1 hy
        have hux : u ≠ x := by
          intro hux; subst u
          have hyx : y = x := hxmax y (hB'sub hyB') huy
          exact (Finset.mem_erase.mp hyB').1 hyx
        exact hI.2.2 u (Finset.mem_erase.mpr ⟨hux, hu⟩) y hy huy
    have hBmem : B ∈ ideals B le := by
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun u hu _ _ _ => hu⟩
    have hle1 : (ideals B' le).card ≤ ((ideals B le).erase B).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hBmem] at hle1
    have hpos : 0 < (ideals B le).card := Finset.card_pos.mpr ⟨B, hBmem⟩
    omega

open Classical in
lemma poset_ideals_eq_two (B : Finset α) (le : α → α → Prop)
    (htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, le a b → le b c → le a c)
    (hanti : ∀ a ∈ B, ∀ b ∈ B, le a b → le b a → a = b)
    (hcard : (ideals B le).card = 2) :
    ∃ x : α, B = {x} := by
  have hle := ideals_card_ge_succ B le htrans hanti
  have hB1 : B.card = 1 := by
    by_cases h0 : B.card = 0
    · have hB0 : B = ∅ := Finset.card_eq_zero.mp h0
      subst hB0
      have heq : ideals (∅ : Finset α) le = {∅} := by
        ext I; simp only [ideals, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton, IsDown]
        constructor
        · intro h; exact h.1
        · intro h; subst h; exact ⟨rfl, rfl, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
      rw [heq, Finset.card_singleton] at hcard
      omega
    · omega
  exact Finset.card_eq_one.mp hB1

open Classical in
lemma poset_three_total (a b c : α) (le : α → α → Prop)
    (hrefl : ∀ x ∈ ({a, b, c} : Finset α), le x x)
    (htrans : ∀ x ∈ ({a, b, c} : Finset α), ∀ y ∈ ({a, b, c} : Finset α), ∀ z ∈ ({a, b, c} : Finset α), le x y → le y z → le x z)
    (hanti : ∀ x ∈ ({a, b, c} : Finset α), ∀ y ∈ ({a, b, c} : Finset α), le x y → le y x → x = y)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : (ideals ({a, b, c} : Finset α) le).card = 4) :
    ∀ u ∈ ({a, b, c} : Finset α), ∀ v ∈ ({a, b, c} : Finset α), le u v ∨ le v u := by
  have haT : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  by_contra hnot_tot
  have hex : ∃ u ∈ ({a, b, c} : Finset α), ∃ v ∈ ({a, b, c} : Finset α), ¬ le u v ∧ ¬ le v u := by
    by_contra h
    apply hnot_tot
    intro u hu v hv
    by_contra hne
    exact h ⟨u, hu, v, hv, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
  obtain ⟨u, hu, v, hv, huv, hvu⟩ := hex
  have hne_uv : u ≠ v := fun h => huv (h ▸ hrefl u hu)
  have hw_ex : ∃ w ∈ ({a, b, c} : Finset α), w ≠ u ∧ w ≠ v := by
    have hcard3 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem haT, Finset.card_pair hbc]
    have hdiff : (({a, b, c} : Finset α) \ {u, v}).Nonempty := by
      apply Finset.card_pos.mp
      have hsub : ({u, v} : Finset α) ⊆ {a, b, c} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hcard3, Finset.card_pair hne_uv]
      omega
    obtain ⟨w, hw⟩ := hdiff
    obtain ⟨hwB, hwnot⟩ := Finset.mem_sdiff.mp hw
    exact ⟨w, hwB, fun h => hwnot (by simp [h]), fun h => hwnot (by simp [h])⟩
  obtain ⟨w, hw, hwu, hwv⟩ := hw_ex
  have hBeq : ({a, b, c} : Finset α) = {u, v, w} := by
    have hsub : ({u, v, w} : Finset α) ⊆ {a, b, c} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc1 : ({u, v, w} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_uv, hwu.symm]), Finset.card_pair hwv.symm]
    have hc2 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem haT, Finset.card_pair hbc]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have h5 : ∀ s₁ s₂ s₃ s₄ s₅ : Finset α,
      s₁ ∈ ideals {a, b, c} le → s₂ ∈ ideals {a, b, c} le → s₃ ∈ ideals {a, b, c} le →
      s₄ ∈ ideals {a, b, c} le → s₅ ∈ ideals {a, b, c} le →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₁ ≠ s₄ → s₁ ≠ s₅ →
      s₂ ≠ s₃ → s₂ ≠ s₄ → s₂ ≠ s₅ → s₃ ≠ s₄ → s₃ ≠ s₅ → s₄ ≠ s₅ → False := by
    intro s₁ s₂ s₃ s₄ s₅ h1 h2 h3' h4 h5' n12 n13 n14 n15 n23 n24 n25 n34 n35 n45
    have hsub : ({s₁, s₂, s₃, s₄, s₅} : Finset (Finset α)) ⊆ ideals {a, b, c} le := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14, n15]),
        Finset.card_insert_of_notMem (by simp [n23, n24, n25]),
        Finset.card_insert_of_notMem (by simp [n34, n35]),
        Finset.card_pair n45] at hc
    omega
  have hmem_empty : (∅ : Finset α) ∈ ideals {a, b, c} le := by simp [ideals, IsDown]
  have hmem_all : ({u, v, w} : Finset α) ∈ ideals {a, b, c} le := by
    rw [← hBeq]; simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun z hz _ _ _ => hz⟩
  have hmk : ∀ I : Finset α, I ⊆ {u, v, w} →
      (∀ x ∈ ({u, v, w} : Finset α), ∀ y ∈ I, le x y → x ∈ I) →
      I ∈ ideals {a, b, c} le := by
    intro I hI hcl; rw [hBeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI, hI, hcl⟩
  have hne_set : ∀ (P Q : Finset α), (∃ z, (z ∈ P ∧ z ∉ Q) ∨ (z ∈ Q ∧ z ∉ P)) → P ≠ Q := by
    rintro P Q ⟨z, ⟨hp, hq⟩ | ⟨hq, hp⟩⟩ heq
    · exact hq (heq ▸ hp)
    · exact hp (heq.symm ▸ hq)
  have hsub_w : ({w} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hsub_u : ({u} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_self u _
  have hsub_v : ({v} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hsub_wu : ({w, u} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rcases Finset.mem_insert.mp hz with h | hz'
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_self u _
  have hsub_wv : ({w, v} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rcases Finset.mem_insert.mp hz with h | hz'
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hsub_uv : ({u, v} : Finset α) ⊆ {u, v, w} := fun z hz => by
    rcases Finset.mem_insert.mp hz with h | hz'
    · rw [h]; exact Finset.mem_insert_self u _
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  by_cases hwu_le : le w u
  · have hvw_not : ¬ le v w := fun h => hvu (htrans v hv w hw u hu h hwu_le)
    by_cases hwv_le : le w v
    · have huw_not : ¬ le u w := fun h => huv (htrans u hu w hw v hv h hwv_le)
      have hw_id : ({w} : Finset α) ∈ ideals {a, b, c} le := hmk {w} hsub_w (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h] at hxy; exact absurd hxy huw_not
        · rw [h] at hxy; exact absurd hxy hvw_not
        · rw [h]; exact Finset.mem_singleton_self w)
      have hwu_id : ({w, u} : Finset α) ∈ ideals {a, b, c} le := hmk {w, u} hsub_wu (by
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy huw_not
        · exact Or.inr rfl
        · exact absurd hxy hvw_not
        · exact absurd hxy hvu
        · exact Or.inl rfl
        · exact Or.inl rfl)
      have hwv_id : ({w, v} : Finset α) ∈ ideals {a, b, c} le := hmk {w, v} hsub_wv (by
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy huw_not
        · exact absurd hxy huv
        · exact absurd hxy hvw_not
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl)
      exact h5 ∅ {w} {w, u} {w, v} {u, v, w} hmem_empty hw_id hwu_id hwv_id hmem_all
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm]⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hwv.symm]⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm]⟩⟩) (hne_set _ _ ⟨u, Or.inl ⟨by simp, by simp [hwu.symm, hne_uv]⟩⟩)
        (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hwv.symm, hne_uv.symm]⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm, hne_uv]⟩⟩)
    · have huw_not : ¬ le u w := fun h => hwu (hanti w hw u hu hwu_le h)
      have hw_id : ({w} : Finset α) ∈ ideals {a, b, c} le := hmk {w} hsub_w (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h] at hxy; exact absurd hxy huw_not
        · rw [h] at hxy; exact absurd hxy hvw_not
        · rw [h]; exact Finset.mem_singleton_self w)
      have hv_id : ({v} : Finset α) ∈ ideals {a, b, c} le := hmk {v} hsub_v (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h] at hxy; exact absurd hxy huv
        · rw [h]; exact Finset.mem_singleton_self v
        · rw [h] at hxy; exact absurd hxy hwv_le)
      have hwu_id : ({w, u} : Finset α) ∈ ideals {a, b, c} le := hmk {w, u} hsub_wu (by
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy huw_not
        · exact Or.inr rfl
        · exact absurd hxy hvw_not
        · exact absurd hxy hvu
        · exact Or.inl rfl
        · exact Or.inl rfl)
      exact h5 ∅ {w} {v} {w, u} {u, v, w} hmem_empty hw_id hv_id hwu_id hmem_all
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨w, Or.inl ⟨by simp, by simp [hwv]⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm]⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm]⟩⟩) (hne_set _ _ ⟨v, Or.inl ⟨by simp, by simp [hwv.symm, hne_uv.symm]⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hne_uv]⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hwv.symm, hne_uv.symm]⟩⟩)
  · by_cases hwv_le : le w v
    · have huw_not : ¬ le u w := fun h => huv (htrans u hu w hw v hv h hwv_le)
      have hvw_not : ¬ le v w := fun h => hwv (hanti w hw v hv hwv_le h)
      have hw_id : ({w} : Finset α) ∈ ideals {a, b, c} le := hmk {w} hsub_w (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h] at hxy; exact absurd hxy huw_not
        · rw [h] at hxy; exact absurd hxy hvw_not
        · rw [h]; exact Finset.mem_singleton_self w)
      have hu_id : ({u} : Finset α) ∈ ideals {a, b, c} le := hmk {u} hsub_u (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact Finset.mem_singleton_self u
        · rw [h] at hxy; exact absurd hxy hvu
        · rw [h] at hxy; exact absurd hxy hwu_le)
      have hwv_id : ({w, v} : Finset α) ∈ ideals {a, b, c} le := hmk {w, v} hsub_wv (by
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy huw_not
        · exact absurd hxy huv
        · exact absurd hxy hvw_not
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl)
      exact h5 ∅ {w} {u} {w, v} {u, v, w} hmem_empty hw_id hu_id hwv_id hmem_all
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨w, Or.inl ⟨by simp, by simp [hwu]⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hwv.symm]⟩⟩)
        (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hwv.symm]⟩⟩) (hne_set _ _ ⟨u, Or.inl ⟨by simp, by simp [hwu.symm, hne_uv]⟩⟩)
        (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hne_uv.symm]⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hwu.symm, hne_uv]⟩⟩)
    · have hu_id : ({u} : Finset α) ∈ ideals {a, b, c} le := hmk {u} hsub_u (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact Finset.mem_singleton_self u
        · rw [h] at hxy; exact absurd hxy hvu
        · rw [h] at hxy; exact absurd hxy hwu_le)
      have hv_id : ({v} : Finset α) ∈ ideals {a, b, c} le := hmk {v} hsub_v (by
        intro x hx y hy hxy; rw [Finset.mem_singleton.mp hy] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h] at hxy; exact absurd hxy huv
        · rw [h]; exact Finset.mem_singleton_self v
        · rw [h] at hxy; exact absurd hxy hwv_le)
      have huv_id : ({u, v} : Finset α) ∈ ideals {a, b, c} le := hmk {u, v} hsub_uv (by
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact absurd hxy hwu_le
        · exact absurd hxy hwv_le)
      exact h5 ∅ {u} {v} {u, v} {u, v, w} hmem_empty hu_id hv_id huv_id hmem_all
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp⟩⟩)
        (hne_set _ _ ⟨u, Or.inl ⟨by simp, by simp [hne_uv]⟩⟩) (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hne_uv.symm]⟩⟩)
        (hne_set _ _ ⟨v, Or.inr ⟨by simp, by simp [hne_uv.symm]⟩⟩) (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hne_uv]⟩⟩)
        (hne_set _ _ ⟨u, Or.inr ⟨by simp, by simp [hne_uv]⟩⟩) (hne_set _ _ ⟨w, Or.inr ⟨by simp, by simp [hwu, hwv]⟩⟩)

open Classical in
lemma poset_ideals_eq_four (B : Finset α) (le : α → α → Prop)
    (hrefl : ∀ a ∈ B, le a a)
    (htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, le a b → le b c → le a c)
    (hanti : ∀ a ∈ B, ∀ b ∈ B, le a b → le b a → a = b)
    (hcard : (ideals B le).card = 4) :
    (∃ x y : α, x ≠ y ∧ B = {x, y} ∧ ¬ le x y ∧ ¬ le y x) ∨
    (∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ B = {x, y, z} ∧ le x y ∧ le y z) := by
  have hle := ideals_card_ge_succ B le htrans hanti
  have hne0 : B.card ≠ 0 := by
    intro h0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp h0
    subst hB0
    have hsub : ideals (∅ : Finset α) le ⊆ {∅} := by
      intro I hI; simp only [ideals, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
        Finset.mem_singleton] at hI ⊢; exact hI.1
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this; omega
  have hne1 : B.card ≠ 1 := by
    intro h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hsub : ideals ({x} : Finset α) le ⊆ ({x} : Finset α).powerset := Finset.filter_subset _ _
    have := Finset.card_le_card hsub
    rw [Finset.card_powerset, Finset.card_singleton] at this; omega
  have h23 : B.card = 2 ∨ B.card = 3 := by omega
  rcases h23 with h2 | h3
  · left
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨x, y, hxy, rfl, ?_, ?_⟩
    · intro hle_xy
      have hnot : ({y} : Finset α) ∉ ideals {x, y} le := by
        intro hm
        have hx := (Finset.mem_filter.mp hm).2.2 x (by simp) y (by simp) hle_xy
        exact hxy (Finset.mem_singleton.mp hx)
      have hsub : ideals ({x, y} : Finset α) le ⊆ ({x, y} : Finset α).powerset.erase {y} := by
        intro I hI
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hI), (Finset.mem_filter.mp hI).1⟩
      have hle_c := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset, Finset.card_pair hxy] at hle_c
      omega
    · intro hle_yx
      have hnot : ({x} : Finset α) ∉ ideals {x, y} le := by
        intro hm
        have hy := (Finset.mem_filter.mp hm).2.2 y (by simp) x (by simp) hle_yx
        exact hxy.symm (Finset.mem_singleton.mp hy)
      have hsub : ideals ({x, y} : Finset α) le ⊆ ({x, y} : Finset α).powerset.erase {x} := by
        intro I hI
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hI), (Finset.mem_filter.mp hI).1⟩
      have hle_c := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset, Finset.card_pair hxy] at hle_c
      omega
  · right
    obtain ⟨a, T, haT, rfl, hT⟩ := Finset.card_eq_succ.mp h3
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hT
    have hab : a ≠ b := fun h => haT (by simp [h])
    have hac : a ≠ c := fun h => haT (by simp [h])
    have htotal := poset_three_total a b c le hrefl htrans hanti hab hac hbc hcard
    have hperm : ∀ x y z : α, ({x, y, z} : Finset α) = {a, b, c} →
        ({a, b, c} : Finset α) = {x, y, z} := fun _ _ _ h => h.symm
    rcases htotal a (by simp) b (by simp) with h1 | h1 <;>
    rcases htotal b (by simp) c (by simp) with h2 | h2 <;>
    rcases htotal a (by simp) c (by simp) with h3' | h3'
    · exact ⟨a, b, c, hab, hac, hbc, rfl, h1, h2⟩
    · exact absurd (hanti a (by simp) c (by simp) (htrans a (by simp) b (by simp) c (by simp) h1 h2) h3') hac
    · exact ⟨a, c, b, hac, hab, hbc.symm, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h3', h2⟩
    · exact ⟨c, a, b, hac.symm, hbc.symm, hab, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h3', h1⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h1, h3'⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h2, h3'⟩
    · exact absurd (hanti b (by simp) a (by simp) h1 (htrans a (by simp) c (by simp) b (by simp) h3' h2)) hab.symm
    · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h2, h1⟩

end PosetIdeals

section BirkhoffLower

lemma mem_inf'_finset {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (hSne : S.Nonempty) (x : α) :
    x ∈ S.inf' hSne id ↔ ∀ A ∈ S, x ∈ A := by
  induction hSne using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons]
    change x ∈ a ∩ s.inf' hs id ↔ _
    rw [Finset.mem_inter, ih]
    simp only [Finset.mem_cons, forall_eq_or_imp]

lemma mem_sup'_finset {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (hSne : S.Nonempty) (x : α) :
    x ∈ S.sup' hSne id ↔ ∃ A ∈ S, x ∈ A := by
  induction hSne using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons]
    change x ∈ a ∪ s.sup' hs id ↔ _
    rw [Finset.mem_union, ih]
    simp only [Finset.mem_cons, exists_eq_or_imp]

lemma filter_univ_congr_pred {α : Type*} [Fintype α] {p q : α → Prop}
    [dp : DecidablePred p] [dq : DecidablePred q] (h : ∀ x, p x ↔ q x) :
    (@Finset.univ α _).filter p = (@Finset.univ α _).filter q := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h x

def toBip {d : ℕ} (left T : Finset (Fin d)) : Finset (Fin d) :=
  (T ∩ left) ∪ ((Finset.univ \ left) \ T)

def fromBip {d : ℕ} (left I : Finset (Fin d)) : Finset (Fin d) :=
  (I ∩ left) ∪ ((Finset.univ \ left) \ I)

def hitBip {d : ℕ} (edges : Finset (Fin d × Fin d)) (T : Finset (Fin d)) : Prop :=
  ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T

def isMinBip {d : ℕ} (edges : Finset (Fin d × Fin d)) (w : Fin d → ℕ) (T : Finset (Fin d)) : Prop :=
  hitBip edges T ∧ ∀ V, hitBip edges V → T.sum w ≤ V.sum w

open Classical in
noncomputable def bipL {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ) :
    Finset (Finset (Fin d)) :=
  Finset.univ.filter (fun I => isMinBip edges w (fromBip left I))

open Classical in
def bipPre {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ)
    (x y : Fin d) : Prop :=
  ∀ I ∈ bipL edges left w, y ∈ I → x ∈ I

open Classical in
noncomputable def bipMin {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ) :
    Finset (Fin d) :=
  Finset.univ.filter (fun u => ∀ I ∈ bipL edges left w, u ∈ I)

open Classical in
noncomputable def bipMax {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ) :
    Finset (Fin d) :=
  Finset.univ.filter (fun u => ∃ I ∈ bipL edges left w, u ∈ I)

open Classical in
noncomputable def bipFree {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ) :
    Finset (Fin d) :=
  bipMax edges left w \ bipMin edges left w

open Classical in
noncomputable def bipCls {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ)
    (u : Fin d) : Finset (Fin d) :=
  (bipFree edges left w).filter (fun x => bipPre edges left w x u ∧ bipPre edges left w u x)

open Classical in
noncomputable def bipTypes {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ) :
    Finset (Finset (Fin d)) :=
  (bipFree edges left w).image (bipCls edges left w)

open Classical in
def bipLeT {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (w : Fin d → ℕ)
    (C₁ C₂ : Finset (Fin d)) : Prop :=
  ∀ x ∈ C₁, ∀ y ∈ C₂, bipPre edges left w x y

lemma toBip_mem {d : ℕ} (left T : Finset (Fin d)) (u : Fin d) :
    u ∈ toBip left T ↔ (if u ∈ left then u ∈ T else u ∉ T) := by
  simp only [toBip, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hu : u ∈ left <;> simp [hu]

lemma fromBip_mem {d : ℕ} (left I : Finset (Fin d)) (u : Fin d) :
    u ∈ fromBip left I ↔ (if u ∈ left then u ∈ I else u ∉ I) := by
  simp only [fromBip, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hu : u ∈ left <;> simp [hu]

lemma fromBip_toBip {d : ℕ} (left T : Finset (Fin d)) : fromBip left (toBip left T) = T := by
  ext u; rw [fromBip_mem, toBip_mem]; by_cases hu : u ∈ left <;> simp [hu]

lemma toBip_fromBip {d : ℕ} (left I : Finset (Fin d)) : toBip left (fromBip left I) = I := by
  ext u; rw [toBip_mem, fromBip_mem]; by_cases hu : u ∈ left <;> simp [hu]

lemma hitBip_fromBip_iff {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (hbip : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) (I : Finset (Fin d)) :
    hitBip edges (fromBip left I) ↔ ∀ z ∈ edges, z.2 ∈ I → z.1 ∈ I := by
  constructor
  · intro h z hz h2
    have hb := hbip z hz
    have hcov := h z hz
    rw [fromBip_mem, fromBip_mem] at hcov
    simp only [hb.1, hb.2, ↓reduceIte] at hcov
    rcases hcov with h1 | h2'
    · exact h1
    · exact absurd h2 h2'
  · intro h z hz
    have hb := hbip z hz
    rw [fromBip_mem, fromBip_mem]
    simp only [hb.1, hb.2, ↓reduceIte]
    by_cases h2 : z.2 ∈ I
    · exact Or.inl (h z hz h2)
    · exact Or.inr h2

open Classical in
lemma bipartite_lattice_core {d : ℕ} (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (w : Fin d → ℕ) (hbip : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left)
    (hL_ne : (bipL edges left w).Nonempty) :
    (∀ I₁ ∈ bipL edges left w, ∀ I₂ ∈ bipL edges left w, I₁ ∩ I₂ ∈ bipL edges left w) ∧
    (∀ I₁ ∈ bipL edges left w, ∀ I₂ ∈ bipL edges left w, I₁ ∪ I₂ ∈ bipL edges left w) ∧
    bipMin edges left w ∈ bipL edges left w ∧
    bipMax edges left w ∈ bipL edges left w ∧
    (∀ I : Finset (Fin d), I ∈ bipL edges left w ↔
      bipMin edges left w ⊆ I ∧ I ⊆ bipMax edges left w ∧
      ∀ x y, bipPre edges left w x y → y ∈ I → x ∈ I) := by
  let L := bipL edges left w
  have hmin_eq_w : ∀ T₁ T₂ : Finset (Fin d), isMinBip edges w T₁ → isMinBip edges w T₂ → T₁.sum w = T₂.sum w :=
    fun T₁ T₂ h1 h2 => le_antisymm (h1.2 T₂ h2.1) (h2.2 T₁ h1.1)
  have hsum_iu : ∀ I₁ I₂ : Finset (Fin d),
      (fromBip left (I₁ ∩ I₂)).sum w + (fromBip left (I₁ ∪ I₂)).sum w =
      (fromBip left I₁).sum w + (fromBip left I₂).sum w := by
    intro I₁ I₂
    have hpt : ∀ u : Fin d,
        (if u ∈ fromBip left (I₁ ∩ I₂) then w u else 0) + (if u ∈ fromBip left (I₁ ∪ I₂) then w u else 0) =
        (if u ∈ fromBip left I₁ then w u else 0) + (if u ∈ fromBip left I₂ then w u else 0) := by
      intro u
      simp only [fromBip_mem]
      by_cases hl : u ∈ left <;> by_cases h1 : u ∈ I₁ <;> by_cases h2 : u ∈ I₂ <;> simp [hl, h1, h2]
    have hrew : ∀ S : Finset (Fin d), S.sum w = Finset.univ.sum (fun u => if u ∈ S then w u else 0) :=
      fun S => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => hpt u)
  have hL_inter : ∀ I₁ ∈ L, ∀ I₂ ∈ L, I₁ ∩ I₂ ∈ L := by
    intro I₁ h1 I₂ h2
    simp only [L, bipL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    have hhit_in : hitBip edges (fromBip left (I₁ ∩ I₂)) := by
      rw [hitBip_fromBip_iff edges left hbip]; intro z hz h2'
      exact Finset.mem_inter.mpr
        ⟨(hitBip_fromBip_iff edges left hbip I₁).mp h1.1 z hz (Finset.mem_inter.mp h2').1,
         (hitBip_fromBip_iff edges left hbip I₂).mp h2.1 z hz (Finset.mem_inter.mp h2').2⟩
    have hhit_un : hitBip edges (fromBip left (I₁ ∪ I₂)) := by
      rw [hitBip_fromBip_iff edges left hbip]; intro z hz h2'
      rcases Finset.mem_union.mp h2' with ha | hb
      · exact Finset.mem_union_left I₂ ((hitBip_fromBip_iff edges left hbip I₁).mp h1.1 z hz ha)
      · exact Finset.mem_union_right I₁ ((hitBip_fromBip_iff edges left hbip I₂).mp h2.1 z hz hb)
    have hge1 := h1.2 _ hhit_in
    have hge2 := h1.2 _ hhit_un
    have heq := hsum_iu I₁ I₂
    have heq12 := hmin_eq_w _ _ h1 h2
    refine ⟨hhit_in, fun V hV => ?_⟩
    have hVge := h1.2 V hV
    omega
  have hL_union : ∀ I₁ ∈ L, ∀ I₂ ∈ L, I₁ ∪ I₂ ∈ L := by
    intro I₁ h1 I₂ h2
    simp only [L, bipL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    have hhit_in : hitBip edges (fromBip left (I₁ ∩ I₂)) := by
      rw [hitBip_fromBip_iff edges left hbip]; intro z hz h2'
      exact Finset.mem_inter.mpr
        ⟨(hitBip_fromBip_iff edges left hbip I₁).mp h1.1 z hz (Finset.mem_inter.mp h2').1,
         (hitBip_fromBip_iff edges left hbip I₂).mp h2.1 z hz (Finset.mem_inter.mp h2').2⟩
    have hhit_un : hitBip edges (fromBip left (I₁ ∪ I₂)) := by
      rw [hitBip_fromBip_iff edges left hbip]; intro z hz h2'
      rcases Finset.mem_union.mp h2' with ha | hb
      · exact Finset.mem_union_left I₂ ((hitBip_fromBip_iff edges left hbip I₁).mp h1.1 z hz ha)
      · exact Finset.mem_union_right I₁ ((hitBip_fromBip_iff edges left hbip I₂).mp h2.1 z hz hb)
    have hge1 := h1.2 _ hhit_in
    have hge2 := h1.2 _ hhit_un
    have heq := hsum_iu I₁ I₂
    have heq12 := hmin_eq_w _ _ h1 h2
    refine ⟨hhit_un, fun V hV => ?_⟩
    have hVge := h1.2 V hV
    omega
  have hL_inter_finset : ∀ (S : Finset (Finset (Fin d))) (hSne : S.Nonempty), S ⊆ L → S.inf' hSne id ∈ L := by
    intro S hSne
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton a => intro hsub; simpa using hsub (Finset.mem_singleton_self a)
    | cons a s ha hs ih =>
      intro hsub
      rw [Finset.inf'_cons hs]
      exact hL_inter a (hsub (Finset.mem_cons_self a s)) _ (ih (fun x hx => hsub (Finset.mem_cons_of_mem hx)))
  have hL_union_finset : ∀ (S : Finset (Finset (Fin d))) (hSne : S.Nonempty), S ⊆ L → S.sup' hSne id ∈ L := by
    intro S hSne
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton a => intro hsub; simpa using hsub (Finset.mem_singleton_self a)
    | cons a s ha hs ih =>
      intro hsub
      rw [Finset.sup'_cons hs]
      exact hL_union a (hsub (Finset.mem_cons_self a s)) _ (ih (fun x hx => hsub (Finset.mem_cons_of_mem hx)))
  have hImin_mem : bipMin edges left w ∈ L := by
    have heq : bipMin edges left w = L.inf' hL_ne id := by
      ext u
      rw [mem_inf'_finset]
      simp only [bipMin, Finset.mem_filter, Finset.mem_univ, true_and, L]
    rw [heq]; exact hL_inter_finset L hL_ne (Finset.Subset.refl L)
  have hImax_mem : bipMax edges left w ∈ L := by
    have heq : bipMax edges left w = L.sup' hL_ne id := by
      ext u
      rw [mem_sup'_finset]
      simp only [bipMax, Finset.mem_filter, Finset.mem_univ, true_and, L]
    rw [heq]; exact hL_union_finset L hL_ne (Finset.Subset.refl L)
  refine ⟨hL_inter, hL_union, hImin_mem, hImax_mem, fun I => ?_⟩
  constructor
  · intro hI
    refine ⟨?_, ?_, ?_⟩
    · intro u hu; exact (Finset.mem_filter.mp hu).2 I hI
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, hu⟩
    · intro x y hxy hy; exact hxy I hI hy
  · rintro ⟨hmin, hmax, hdown⟩
    let Ju : ∀ u ∈ I, Finset (Fin d) := fun u hu =>
      let Lu := L.filter (fun J => u ∈ J)
      have hLu_ne : Lu.Nonempty := by
        obtain ⟨J, hJ, huJ⟩ := (Finset.mem_filter.mp (hmax hu)).2
        exact ⟨J, Finset.mem_filter.mpr ⟨hJ, huJ⟩⟩
      Lu.inf' hLu_ne id
    have hJu_mem : ∀ u (hu : u ∈ I), Ju u hu ∈ L := fun u hu => hL_inter_finset _ _ (Finset.filter_subset _ _)
    have hJu_sub : ∀ u (hu : u ∈ I), Ju u hu ⊆ I := by
      intro u hu x hx
      have hpre : bipPre edges left w x u := by
        intro J hJ huJ
        have hmem : x ∈ (L.filter (fun J => u ∈ J)).inf' _ id := hx
        rw [mem_inf'_finset] at hmem
        exact hmem J (Finset.mem_filter.mpr ⟨hJ, huJ⟩)
      exact hdown x u hpre hu
    have hJu_self : ∀ u (hu : u ∈ I), u ∈ Ju u hu := by
      intro u hu
      dsimp only [Ju]
      rw [mem_inf'_finset]
      intro J hJ
      exact (Finset.mem_filter.mp hJ).2
    let S : Finset (Finset (Fin d)) := insert (bipMin edges left w) (I.attach.image (fun p => Ju p.1 p.2))
    have hSne : S.Nonempty := ⟨bipMin edges left w, Finset.mem_insert_self _ _⟩
    have hSsub : S ⊆ L := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact hImin_mem
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hJ'
        exact hJu_mem p.1 p.2
    have hIeq : I = S.sup' hSne id := by
      ext x
      rw [mem_sup'_finset]
      constructor
      · intro hx
        exact ⟨Ju x hx, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩), hJu_self x hx⟩
      · rintro ⟨J, hJ, hxJ⟩
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact hmin hxJ
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hJ'
          exact hJu_sub p.1 p.2 hxJ
    rw [hIeq]
    exact hL_union_finset S hSne hSsub

open Classical in
lemma ports_same_shore
    (n r : ℕ) (hr0 : 0 < r) (hrn : r < n)
    (four : Finset (Finset (Fin n)))
    (m : Finset (Fin n) → ℕ)
    (hm_pos : ∀ X, 0 < m X)
    (hm_r : ∀ X : Finset (Fin n), X.card = r → m X = 1)
    (hm_b : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r),
      m A = if A ∈ four then 4 else 2)
    (d : ℕ) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (v : Fin n → Fin d) (w : Fin d → ℕ)
    (hbip : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left)
    (hm_eq : ∀ X : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
        ∀ V, hitBip edges V → T.sum w ≤ V.sum w)).card = m X) :
    ∀ i j : Fin n, v i ∈ left ↔ v j ∈ left := by
  let boundary := (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)
  let trace : Finset (Fin d) → Finset (Fin n) := fun T => Finset.univ.filter (fun i => v i ∉ T)
  have hhm : ∀ X : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges T ∧ trace T = X ∧ ∀ V, hitBip edges V → T.sum w ≤ V.sum w)).card = m X := fun X =>
    hm_eq X
  have hM_exists : ∀ X : Finset (Fin n), ∃ T : Finset (Fin d), isMinBip edges w T ∧ trace T = X := by
    intro X
    have hcard : 0 < ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges T ∧ trace T = X ∧ ∀ V, hitBip edges V → T.sum w ≤ V.sum w)).card := by
      rw [hhm X]; exact hm_pos X
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨T, ⟨hT.1, hT.2.2⟩, hT.2.1⟩
  let L := bipL edges left w
  let pre := bipPre edges left w
  have hL_ne : L.Nonempty := by
    obtain ⟨T, hT, _⟩ := hM_exists ∅
    exact ⟨toBip left T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩⟩
  obtain ⟨hL_inter, hL_union, hImin_mem, hImax_mem, hL_iff⟩ := bipartite_lattice_core edges left w hbip hL_ne
  have hports_incomp : ∀ i j : Fin n, i ≠ j → ¬ pre (v i) (v j) := by
    intro i j hij hpre
    have hcase : ∃ X : Finset (Fin n),
        (if v j ∈ left then j ∉ X else j ∈ X) ∧ ¬ (if v i ∈ left then i ∉ X else i ∈ X) := by
      by_cases hi : v i ∈ left <;> by_cases hj : v j ∈ left
      · exact ⟨{i}, by simp [hi, hj, hij.symm]⟩
      · exact ⟨{i, j}, by simp [hi, hj]⟩
      · exact ⟨∅, by simp [hi, hj]⟩
      · exact ⟨{j}, by simp [hi, hj, hij]⟩
    obtain ⟨X, hXj, hXi⟩ := hcase
    obtain ⟨T, hT, htr⟩ := hM_exists X
    have hmemL : toBip left T ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have hvj : v j ∈ toBip left T := by
      rw [toBip_mem]
      have hj_tr : j ∈ X ↔ v j ∉ T := by rw [← htr]; simp [trace]
      by_cases hjl : v j ∈ left
      · simp only [hjl, ↓reduceIte] at hXj ⊢; by_contra hnot; exact hXj (hj_tr.mpr hnot)
      · simp only [hjl, ↓reduceIte] at hXj ⊢; exact hj_tr.mp hXj
    have hvi := hpre (toBip left T) hmemL hvj
    rw [toBip_mem] at hvi
    have hi_tr : i ∈ X ↔ v i ∉ T := by rw [← htr]; simp [trace]
    by_cases hil : v i ∈ left
    · simp only [hil, ↓reduceIte] at hXi hvi; exact hXi (fun hm => hi_tr.mp hm hvi)
    · simp only [hil, ↓reduceIte] at hXi hvi; exact hXi (hi_tr.mpr hvi)
  have hcontra : ∀ i j : Fin n, v i ∈ left → v j ∉ left → False := by
    intro i j hiL hjR
    have hij : i ≠ j := fun h => hjR (h ▸ hiL)
    have hcard_rem : (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq
      (s := ((Finset.univ : Finset (Fin n)).erase i).erase j) (n := r - 1) (by omega)
    have hiY : i ∉ Y := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hYsub h)).2).1 rfl
    have hjY : j ∉ Y := fun h => (Finset.mem_erase.mp (hYsub h)).1 rfl
    let X₁ : Finset (Fin n) := insert i Y
    let X₂ : Finset (Fin n) := insert j Y
    let A : Finset (Fin n) := insert i (insert j Y)
    have hX₁c : X₁.card = r := by rw [Finset.card_insert_of_notMem hiY, hYcard]; omega
    have hX₂c : X₂.card = r := by rw [Finset.card_insert_of_notMem hjY, hYcard]; omega
    have hAc : A.card = r + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hiY]), Finset.card_insert_of_notMem hjY, hYcard]; omega
    have hAb : A ∈ boundary := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hAc⟩
    have hmA_ge2 : 2 ≤ m A := by rw [hm_b A hAb]; split_ifs <;> omega
    have hcardA : 2 ≤ ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges T ∧ trace T = A ∧ ∀ V, hitBip edges V → T.sum w ≤ V.sum w)).card := by
      rw [hhm A]; exact hmA_ge2
    obtain ⟨T₁, hT₁, htr₁⟩ := hM_exists X₁
    obtain ⟨T₂, hT₂, htr₂⟩ := hM_exists X₂
    have hT₁_uniq : ∀ T : Finset (Fin d), isMinBip edges w T → trace T = X₁ → T = T₁ := by
      intro T hT htr
      have h1 : ((Finset.univ : Finset (Finset (Fin d))).filter (fun U =>
          hitBip edges U ∧ trace U = X₁ ∧ ∀ V, hitBip edges V → U.sum w ≤ V.sum w)).card = 1 := by
        rw [hhm X₁, hm_r X₁ hX₁c]
      obtain ⟨U0, hU0⟩ := Finset.card_eq_one.mp h1
      have hm1 : T ∈ ({U0} : Finset _) := by rw [← hU0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.1, htr, hT.2⟩
      have hm2 : T₁ ∈ ({U0} : Finset _) := by rw [← hU0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₁.1, htr₁, hT₁.2⟩
      exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
    have hT₂_uniq : ∀ T : Finset (Fin d), isMinBip edges w T → trace T = X₂ → T = T₂ := by
      intro T hT htr
      have h1 : ((Finset.univ : Finset (Finset (Fin d))).filter (fun U =>
          hitBip edges U ∧ trace U = X₂ ∧ ∀ V, hitBip edges V → U.sum w ≤ V.sum w)).card = 1 := by
        rw [hhm X₂, hm_r X₂ hX₂c]
      obtain ⟨U0, hU0⟩ := Finset.card_eq_one.mp h1
      have hm1 : T ∈ ({U0} : Finset _) := by rw [← hU0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.1, htr, hT.2⟩
      have hm2 : T₂ ∈ ({U0} : Finset _) := by rw [← hU0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₂.1, htr₂, hT₂.2⟩
      exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
    obtain ⟨TA, hTA, TB, hTB, hTAB⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < 2) hcardA)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTA hTB
    let I₁ := toBip left T₁
    let I₂ := toBip left T₂
    let IA := toBip left TA ∩ toBip left TB
    let IB := toBip left TA ∪ toBip left TB
    have hI₁L : I₁ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have hI₂L : I₂ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have hTAL : toBip left TA ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [fromBip_toBip]; exact ⟨hTA.1, hTA.2.2⟩⟩
    have hTBL : toBip left TB ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [fromBip_toBip]; exact ⟨hTB.1, hTB.2.2⟩⟩
    have hIAL : IA ∈ L := hL_inter _ hTAL _ hTBL
    have hIBL : IB ∈ L := hL_union _ hTAL _ hTBL
    have hIA_ne_IB : IA ≠ IB := by
      intro heq
      have h1 : toBip left TA ⊆ toBip left TB := by
        intro u hu
        have huIB : u ∈ IB := Finset.mem_union_left _ hu
        exact (Finset.mem_inter.mp (heq.symm ▸ huIB)).2
      have h2 : toBip left TB ⊆ toBip left TA := by
        intro u hu
        have huIB : u ∈ IB := Finset.mem_union_right _ hu
        exact (Finset.mem_inter.mp (heq.symm ▸ huIB)).1
      have h3 : toBip left TA = toBip left TB := Finset.Subset.antisymm h1 h2
      exact hTAB (by rw [← fromBip_toBip left TA, ← fromBip_toBip left TB, h3])
    have htrace_of : ∀ I ∈ L, ∀ X : Finset (Fin n),
        (∀ k : Fin n, (v k ∈ I ↔ if v k ∈ left then k ∉ X else k ∈ X)) →
        trace (fromBip left I) = X := by
      intro I _ X hX
      ext k
      simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, fromBip_mem]
      have hk := hX k
      by_cases hkl : v k ∈ left
      · simp only [hkl, ↓reduceIte] at hk ⊢; rw [hk, not_not]
      · simp only [hkl, ↓reduceIte] at hk ⊢; rw [hk, not_not]
    have hmem_of_trace : ∀ T X, trace T = X → ∀ k : Fin n,
        (v k ∈ toBip left T ↔ if v k ∈ left then k ∉ X else k ∈ X) := by
      intro T X htr k
      rw [toBip_mem]
      have hk : k ∈ X ↔ v k ∉ T := by rw [← htr]; simp [trace]
      by_cases hkl : v k ∈ left
      · simp only [hkl, ↓reduceIte]; rw [hk, not_not]
      · simp only [hkl, ↓reduceIte]; exact hk.symm
    have htrA_IA : ∀ k : Fin n, v k ∈ IA ↔ if v k ∈ left then k ∉ A else k ∈ A := fun k => by
      dsimp only [IA]
      rw [Finset.mem_inter, hmem_of_trace TA A hTA.2.1 k, hmem_of_trace TB A hTB.2.1 k, and_self]
    have htrA_IB : ∀ k : Fin n, v k ∈ IB ↔ if v k ∈ left then k ∉ A else k ∈ A := fun k => by
      dsimp only [IB]
      rw [Finset.mem_union, hmem_of_trace TA A hTA.2.1 k, hmem_of_trace TB A hTB.2.1 k, or_self]
    have hI₁_sub_IA : I₁ ⊆ IA := by
      have hinter_tr : trace (fromBip left (I₁ ∩ IA)) = X₁ := by
        apply htrace_of _ (hL_inter _ hI₁L _ hIAL)
        intro k
        rw [Finset.mem_inter, hmem_of_trace T₁ X₁ htr₁ k, htrA_IA k]
        by_cases hki : k = i
        · subst hki; simp [hiL, X₁, A]
        · by_cases hkj : k = j
          · subst hkj; simp [hjR, X₁, A, hij.symm, hjY]
          · have heq : (k ∈ X₁) ↔ (k ∈ A) := by simp [X₁, A, hki, hkj]
            by_cases hkl : v k ∈ left <;> simp [hkl, heq]
      have heqT := hT₁_uniq (fromBip left (I₁ ∩ IA)) (Finset.mem_filter.mp (hL_inter _ hI₁L _ hIAL)).2 hinter_tr
      have heqI : I₁ ∩ IA = I₁ := by rw [← toBip_fromBip left (I₁ ∩ IA), heqT]
      exact Finset.inter_eq_left.mp heqI
    have hIB_sub_I₂ : IB ⊆ I₂ := by
      have hunion_tr : trace (fromBip left (I₂ ∪ IB)) = X₂ := by
        apply htrace_of _ (hL_union _ hI₂L _ hIBL)
        intro k
        rw [Finset.mem_union, hmem_of_trace T₂ X₂ htr₂ k, htrA_IB k]
        by_cases hki : k = i
        · subst hki; simp [hiL, X₂, A, hij, hiY]
        · by_cases hkj : k = j
          · subst hkj; simp [hjR, X₂, A]
          · have heq : (k ∈ X₂) ↔ (k ∈ A) := by simp [X₂, A, hki, hkj]
            by_cases hkl : v k ∈ left <;> simp [hkl, heq]
      have heqT := hT₂_uniq (fromBip left (I₂ ∪ IB)) (Finset.mem_filter.mp (hL_union _ hI₂L _ hIBL)).2 hunion_tr
      have heqI : I₂ ∪ IB = I₂ := by rw [← toBip_fromBip left (I₂ ∪ IB), heqT]
      exact Finset.union_eq_left.mp heqI
    have hdiff_ne : (IB \ IA).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      exact hIA_ne_IB (Finset.Subset.antisymm (Finset.inter_subset_left.trans Finset.subset_union_left) hsub)
    obtain ⟨c, hc⟩ := hdiff_ne
    obtain ⟨hcIB, hcIA⟩ := Finset.mem_sdiff.mp hc
    have hpre_jc : pre (v j) c := by
      let Jc := Finset.univ.filter (fun u => pre u c)
      let K := I₁ ∪ Jc
      have hKL : K ∈ L := by
        rw [hL_iff]
        have h1 := (hL_iff I₁).mp hI₁L
        have hB := (hL_iff IB).mp hIBL
        refine ⟨h1.1.trans Finset.subset_union_left, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_union.mp hu with hu1 | huc
          · exact h1.2.1 hu1
          · exact hB.2.1 (hB.2.2 u c (Finset.mem_filter.mp huc).2 hcIB)
        · intro x y hxy hy
          rcases Finset.mem_union.mp hy with hy1 | hyc
          · exact Finset.mem_union_left _ (h1.2.2 x y hxy hy1)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun I hI hcI => hxy I hI ((Finset.mem_filter.mp hyc).2 I hI hcI)⟩)
      have hK_sub_IB : K ⊆ IB := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | huc
        · exact Finset.inter_subset_left.trans Finset.subset_union_left (hI₁_sub_IA hu1)
        · exact ((hL_iff IB).mp hIBL).2.2 u c (Finset.mem_filter.mp huc).2 hcIB
      by_contra hnot_jc
      have hK_tr : trace (fromBip left K) = X₁ := by
        apply htrace_of K hKL
        intro k
        have h1 := hmem_of_trace T₁ X₁ htr₁ k
        have hB := htrA_IB k
        by_cases hkj : k = j
        · subst hkj
          simp only [hjR, ↓reduceIte, X₁, Finset.mem_insert, hij.symm, hjY, or_self, iff_false]
          intro hm
          rcases Finset.mem_union.mp hm with hm1 | hmc
          · have := h1.mp hm1; simp [hjR, X₁, hij.symm, hjY] at this
          · exact hnot_jc (Finset.mem_filter.mp hmc).2
        · by_cases hki : k = i
          · subst hki
            simp only [hiL, ↓reduceIte, X₁, Finset.mem_insert, true_or, not_true_eq_false, iff_false]
            intro hm
            have hmB := hK_sub_IB hm
            have := hB.mp hmB; simp [hiL, A] at this
          · have heq : (k ∈ X₁) ↔ (k ∈ A) := by simp [X₁, A, hki, hkj]
            constructor
            · intro hm
              have hBm := hB.mp (hK_sub_IB hm)
              by_cases hkl : v k ∈ left
              · simp only [hkl, ↓reduceIte] at hBm ⊢; exact fun hx => hBm (heq.mp hx)
              · simp only [hkl, ↓reduceIte] at hBm ⊢; exact heq.mpr hBm
            · intro hm; exact Finset.mem_union_left _ (h1.mpr hm)
      have hKeq := hT₁_uniq (fromBip left K) (Finset.mem_filter.mp hKL).2 hK_tr
      have hK_eq_I₁ : K = I₁ := by rw [← toBip_fromBip left K, hKeq]
      have hcK : c ∈ K := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h⟩)
      exact hcIA (hI₁_sub_IA (hK_eq_I₁ ▸ hcK))
    have hpre_ci : pre c (v i) := by
      let Uc := Finset.univ.filter (fun u => pre c u)
      let K := I₂ \ Uc
      have hKL : K ∈ L := by
        rw [hL_iff]
        have h2 := (hL_iff I₂).mp hI₂L
        have hA := (hL_iff IA).mp hIAL
        refine ⟨?_, Finset.sdiff_subset.trans h2.2.1, ?_⟩
        · intro u hu
          refine Finset.mem_sdiff.mpr ⟨h2.1 hu, ?_⟩
          intro hcu
          exact hcIA (hA.2.2 c u (Finset.mem_filter.mp hcu).2 (hA.1 hu))
        · intro x y hxy hy
          obtain ⟨hy2, hyU⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨h2.2.2 x y hxy hy2, ?_⟩
          intro hcx
          exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun I hI hyI => (Finset.mem_filter.mp hcx).2 I hI (hxy I hI hyI)⟩)
      have hIA_sub_K : IA ⊆ K := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨hIB_sub_I₂ (Finset.inter_subset_left.trans Finset.subset_union_left hu), ?_⟩
        intro hcu
        exact hcIA (((hL_iff IA).mp hIAL).2.2 c u (Finset.mem_filter.mp hcu).2 hu)
      by_contra hnot_ci
      have hK_tr : trace (fromBip left K) = X₂ := by
        apply htrace_of K hKL
        intro k
        have h2 := hmem_of_trace T₂ X₂ htr₂ k
        have hA := htrA_IA k
        by_cases hki : k = i
        · subst hki
          simp only [hiL, ↓reduceIte, X₂, Finset.mem_insert, hij, hiY, or_self, not_false_eq_true, iff_true]
          refine Finset.mem_sdiff.mpr ⟨h2.mpr (by simp [hiL, X₂, hij, hiY]), ?_⟩
          intro hm; exact hnot_ci (Finset.mem_filter.mp hm).2
        · by_cases hkj : k = j
          · subst hkj
            simp only [hjR, ↓reduceIte, X₂, Finset.mem_insert, true_or, iff_true]
            exact hIA_sub_K (hA.mpr (by simp [hjR, A]))
          · have heq : (k ∈ X₂) ↔ (k ∈ A) := by simp [X₂, A, hki, hkj]
            constructor
            · intro hm; exact h2.mp (Finset.sdiff_subset hm)
            · intro hm
              apply hIA_sub_K
              apply hA.mpr
              by_cases hkl : v k ∈ left
              · simp only [hkl, ↓reduceIte] at hm ⊢; exact fun hx => hm (heq.mpr hx)
              · simp only [hkl, ↓reduceIte] at hm ⊢; exact heq.mp hm
      have hKeq := hT₂_uniq (fromBip left K) (Finset.mem_filter.mp hKL).2 hK_tr
      have hK_eq_I₂ : K = I₂ := by rw [← toBip_fromBip left K, hKeq]
      have hcI₂ : c ∈ I₂ := hIB_sub_I₂ hcIB
      have hcK : c ∈ K := hK_eq_I₂.symm ▸ hcI₂
      exact (Finset.mem_sdiff.mp hcK).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h⟩)
    exact hports_incomp j i hij.symm (fun I hI hiI => hpre_jc I hI (hpre_ci I hI hiI))
  intro i j
  constructor
  · intro hi; by_contra hj; exact hcontra i j hi hj
  · intro hj; by_contra hi; exact hcontra j i hj hi

open Classical in
lemma types_poset_core
    (n d : ℕ) (edges' : Finset (Fin d × Fin d)) (left' : Finset (Fin d))
    (v : Fin n → Fin d) (w : Fin d → ℕ)
    (m : Finset (Fin n) → ℕ) (hm_pos : ∀ X, 0 < m X)
    (hbip' : ∀ z ∈ edges', z.1 ∈ left' ∧ z.2 ∉ left')
    (hw : ∀ j, 0 < w j)
    (hports_R : ∀ i : Fin n, v i ∉ left')
    (hm_eq' : ∀ X : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges' T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
        ∀ V, hitBip edges' V → T.sum w ≤ V.sum w)).card = m X) :
    let Types := bipTypes edges' left' w
    let leT := bipLeT edges' left' w
    let portT : Fin n → Finset (Fin d) := fun i => bipCls edges' left' w (v i)
    (∀ C₁ ∈ Types, ∀ C₂ ∈ Types, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (∀ C ∈ Types, leT C C) ∧
    (∀ C₁ ∈ Types, ∀ C₂ ∈ Types, ∀ C₃ ∈ Types, leT C₁ C₂ → leT C₂ C₃ → leT C₁ C₃) ∧
    (∀ C₁ ∈ Types, ∀ C₂ ∈ Types, leT C₁ C₂ → leT C₂ C₁ → C₁ = C₂) ∧
    (∀ C ∈ Types, 2 ≤ C.card) ∧
    (∀ C ∈ Types, ∃ z ∈ edges', z.1 ∈ C ∧ z.2 ∈ C) ∧
    (∀ C₁ ∈ Types, ∀ C₂ ∈ Types, C₁ ≠ C₂ → leT C₁ C₂ →
      (∀ C' ∈ Types, leT C₁ C' → leT C' C₂ → C' = C₁ ∨ C' = C₂) →
      ∃ z ∈ edges', z.1 ∈ C₁ ∧ z.2 ∈ C₂) ∧
    (∀ i : Fin n, portT i ∈ Types) ∧
    (∀ i j : Fin n, i ≠ j → ¬ leT (portT i) (portT j)) ∧
    Function.Injective portT ∧
    (∀ X : Finset (Fin n),
      ((ideals Types leT).filter (fun D => Finset.univ.filter (fun i => portT i ∈ D) = X)).card = m X) := by
  intro Types leT portT
  let trace : Finset (Fin d) → Finset (Fin n) := fun T => Finset.univ.filter (fun i => v i ∉ T)
  have hM_exists : ∀ X : Finset (Fin n), ∃ T : Finset (Fin d), isMinBip edges' w T ∧ trace T = X := by
    intro X
    have hcard : 0 < ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges' T ∧ trace T = X ∧ ∀ V, hitBip edges' V → T.sum w ≤ V.sum w)).card := by
      rw [hm_eq' X]; exact hm_pos X
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨T, ⟨hT.1, hT.2.2⟩, hT.2.1⟩
  have hmin_eq_w : ∀ T₁ T₂ : Finset (Fin d), isMinBip edges' w T₁ → isMinBip edges' w T₂ → T₁.sum w = T₂.sum w :=
    fun T₁ T₂ h1 h2 => le_antisymm (h1.2 T₂ h2.1) (h2.2 T₁ h1.1)
  let LJ := bipL edges' left' w
  let preJ := bipPre edges' left' w
  let Jmin := bipMin edges' left' w
  let Jmax := bipMax edges' left' w
  let Free := bipFree edges' left' w
  let cls := bipCls edges' left' w
  have hLJ_ne : LJ.Nonempty := by
    obtain ⟨T, hT, _⟩ := hM_exists ∅
    exact ⟨toBip left' T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩⟩
  obtain ⟨_, _, hJmin_mem, hJmax_mem, hLJ_iff⟩ := bipartite_lattice_core edges' left' w hbip' hLJ_ne
  have htraceJ : ∀ I : Finset (Fin d), trace (fromBip left' I) = Finset.univ.filter (fun i => v i ∈ I) := by
    intro I; ext i
    simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, fromBip_mem, hports_R i, ↓reduceIte, not_not]
  have hcard_LJ_trace : ∀ X : Finset (Fin n),
      (LJ.filter (fun I => Finset.univ.filter (fun i => v i ∈ I) = X)).card = m X := by
    intro X
    rw [← hm_eq' X]
    refine Finset.card_bij (fun I _ => fromBip left' I) ?_ ?_ ?_
    · intro I hI
      simp only [LJ, bipL, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      exact ⟨hI.1.1, (htraceJ I).trans hI.2, hI.1.2⟩
    · intro I₁ _ I₂ _ h; rw [← toBip_fromBip left' I₁, ← toBip_fromBip left' I₂, h]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨toBip left' T, ?_, fromBip_toBip left' T⟩
      simp only [LJ, bipL, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [fromBip_toBip]; exact ⟨hT.1, hT.2.2⟩, ?_⟩
      rw [← htraceJ (toBip left' T), fromBip_toBip]
      exact hT.2.1
  have hcls_mem : ∀ u ∈ Free, u ∈ cls u := fun u hu =>
    Finset.mem_filter.mpr ⟨hu, fun _ _ h => h, fun _ _ h => h⟩
  have hcls_sub_Free : ∀ C ∈ Types, C ⊆ Free := by
    intro C hC; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.filter_subset _ _
  have hcls_nonempty : ∀ C ∈ Types, C.Nonempty := by
    intro C hC; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC; exact ⟨u, hcls_mem u hu⟩
  have hcls_eq_of_mem : ∀ u ∈ Free, ∀ x ∈ cls u, cls x = cls u := by
    intro u hu x hx
    obtain ⟨_, hxu, hux⟩ := Finset.mem_filter.mp hx
    ext y; simp only [cls, bipCls, Finset.mem_filter]
    exact ⟨fun ⟨hy, hyx, hxy⟩ => ⟨hy, fun I hI huI => hyx I hI (hxu I hI huI), fun I hI hyI => hux I hI (hxy I hI hyI)⟩,
      fun ⟨hy, hyu, huy⟩ => ⟨hy, fun I hI hxI => hyu I hI (hux I hI hxI), fun I hI hyI => hxu I hI (huy I hI hyI)⟩⟩
  have hTypes_disj : ∀ C₁ ∈ Types, ∀ C₂ ∈ Types, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((hcls_eq_of_mem u₁ hu₁ x hx1).symm.trans (hcls_eq_of_mem u₂ hu₂ x hx2))
  have hleT_refl : ∀ C ∈ Types, leT C C := by
    intro C hC x hx y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨_, hxu, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, _, huy⟩ := Finset.mem_filter.mp hy
    exact fun I hI hyI => hxu I hI (huy I hI hyI)
  have hleT_trans : ∀ C₁ ∈ Types, ∀ C₂ ∈ Types, ∀ C₃ ∈ Types, leT C₁ C₂ → leT C₂ C₃ → leT C₁ C₃ := by
    intro C₁ _ C₂ h2 C₃ _ h12 h23 x hx z hz
    obtain ⟨y, hy⟩ := hcls_nonempty C₂ h2
    exact fun I hI hzI => h12 x hx y hy I hI (h23 y hy z hz I hI hzI)
  have hleT_anti : ∀ C₁ ∈ Types, ∀ C₂ ∈ Types, leT C₁ C₂ → leT C₂ C₁ → C₁ = C₂ := by
    intro C₁ h1 C₂ h2 h12 h21
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h2
    have hm : u₁ ∈ cls u₂ := Finset.mem_filter.mpr
      ⟨hu₁, h12 u₁ (hcls_mem u₁ hu₁) u₂ (hcls_mem u₂ hu₂), h21 u₂ (hcls_mem u₂ hu₂) u₁ (hcls_mem u₁ hu₁)⟩
    exact hcls_eq_of_mem u₂ hu₂ u₁ hm
  have hleT_of_ex : ∀ C₁ ∈ Types, ∀ C₂ ∈ Types, ∀ x ∈ C₁, ∀ y ∈ C₂, preJ x y → leT C₁ C₂ := by
    intro C₁ h1 C₂ h2 x hx y hy hxy x' hx' y' hy'
    have h1' := hleT_refl C₁ h1 x' hx' x hx
    have h2' := hleT_refl C₂ h2 y hy y' hy'
    exact fun I hI hy'I => h1' I hI (hxy I hI (h2' I hI hy'I))
  have hDown_mem : ∀ u ∈ Free, (Jmin ∪ Free.filter (fun x => preJ x u)) ∈ LJ := by
    intro u _
    rw [hLJ_iff]
    refine ⟨Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ((hLJ_iff Jmin).mp hJmin_mem).2.1 h
      · exact Finset.sdiff_subset (Finset.mem_filter.mp h).1
    · intro x y hxy hy
      rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_left _ (((hLJ_iff Jmin).mp hJmin_mem).2.2 x y hxy h)
      · by_cases hxMin : x ∈ Jmin
        · exact Finset.mem_union_left _ hxMin
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hxMin⟩, ?_⟩)
          · exact ((hLJ_iff Jmax).mp hJmax_mem).2.2 x y hxy (Finset.sdiff_subset (Finset.mem_filter.mp h).1)
          · exact fun I hI huI => hxy I hI ((Finset.mem_filter.mp h).2 I hI huI)
  have htype_bal : ∀ C ∈ Types, (C ∩ left').sum w = (C \ left').sum w := by
    intro C hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC
    let Down := Jmin ∪ Free.filter (fun x => preJ x u)
    let Down' := Down \ cls u
    have hDownL : Down ∈ LJ := hDown_mem u hu
    have hDown'L : Down' ∈ LJ := by
      rw [hLJ_iff]
      refine ⟨?_, Finset.sdiff_subset.trans ((hLJ_iff Down).mp hDownL).2.1, ?_⟩
      · intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, ?_⟩
        intro hxc
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxc).1).2 hx
      · intro x y hxy hy
        obtain ⟨hyD, hyC⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨((hLJ_iff Down).mp hDownL).2.2 x y hxy hyD, ?_⟩
        intro hxc
        obtain ⟨_, _, hux⟩ := Finset.mem_filter.mp hxc
        rcases Finset.mem_union.mp hyD with hyMin | hyF
        · have : u ∈ Jmin := ((hLJ_iff Jmin).mp hJmin_mem).2.2 u y (fun I hI hyI => hux I hI (hxy I hI hyI)) hyMin
          exact (Finset.mem_sdiff.mp hu).2 this
        · exact hyC (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyF).1, (Finset.mem_filter.mp hyF).2,
            fun I hI hyI => hux I hI (hxy I hI hyI)⟩)
    have hcls_sub_Down : cls u ⊆ Down := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩)
    have hw_eq := hmin_eq_w _ _ (Finset.mem_filter.mp hDownL).2 (Finset.mem_filter.mp hDown'L).2
    have hsplit : ∀ S : Finset (Fin d), S.sum w = (S ∩ cls u).sum w + (S \ cls u).sum w := fun S => by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hsplit (fromBip left' Down), hsplit (fromBip left' Down')] at hw_eq
    have hdiff_eq : fromBip left' Down \ cls u = fromBip left' Down' \ cls u := by
      ext x
      simp only [Finset.mem_sdiff, fromBip_mem, Down']
      by_cases hxC : x ∈ cls u
      · simp [hxC]
      · by_cases hxl : x ∈ left' <;> simp [hxC, hxl]
    have h1 : fromBip left' Down ∩ cls u = cls u ∩ left' := by
      ext x; simp only [Finset.mem_inter, fromBip_mem]
      by_cases hxC : x ∈ cls u
      · have hxD : x ∈ Down := hcls_sub_Down hxC
        by_cases hxl : x ∈ left' <;> simp [hxC, hxD, hxl]
      · simp [hxC]
    have h2 : fromBip left' Down' ∩ cls u = cls u \ left' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, fromBip_mem, Down']
      by_cases hxC : x ∈ cls u
      · by_cases hxl : x ∈ left' <;> simp [hxC, hxl]
      · simp [hxC]
    rw [hdiff_eq, h1, h2] at hw_eq
    dsimp only [cls] at hw_eq
    omega
  have htype_card_ge2 : ∀ C ∈ Types, 2 ≤ C.card := by
    intro C hC
    have hbal := htype_bal C hC
    obtain ⟨u, hu⟩ := hcls_nonempty C hC
    have hpos_L : 0 < (C ∩ left').sum w := by
      by_cases huL : u ∈ left'
      · exact lt_of_lt_of_le (hw u) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mpr ⟨hu, huL⟩))
      · rw [hbal]
        exact lt_of_lt_of_le (hw u) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hu, huL⟩))
    have hpos_R : 0 < (C \ left').sum w := by omega
    have hL_ne : (C ∩ left').Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpos_L; omega
    have hR_ne : (C \ left').Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpos_R; omega
    have hsum_c := Finset.card_inter_add_card_sdiff C left'
    have h1 := Finset.card_pos.mpr hL_ne
    have h2 := Finset.card_pos.mpr hR_ne
    omega
  have htype_internal_edge : ∀ C ∈ Types, ∃ z ∈ edges', z.1 ∈ C ∧ z.2 ∈ C := by
    intro C hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC
    by_contra hno
    let Down := Jmin ∪ Free.filter (fun x => preJ x u)
    have hDownL : Down ∈ LJ := hDown_mem u hu
    let I' := Down \ (cls u ∩ left')
    have hhitI' : hitBip edges' (fromBip left' I') := by
      rw [hitBip_fromBip_iff edges' left' hbip']
      intro z hz hz2
      have hz2D : z.2 ∈ Down := (Finset.mem_sdiff.mp hz2).1
      have hz1D : z.1 ∈ Down := (hitBip_fromBip_iff edges' left' hbip' Down).mp (Finset.mem_filter.mp hDownL).2.1 z hz hz2D
      refine Finset.mem_sdiff.mpr ⟨hz1D, ?_⟩
      intro hz1CL
      have hz1C : z.1 ∈ cls u := (Finset.mem_inter.mp hz1CL).1
      have hpre12 : preJ z.1 z.2 := fun I hI h2 => (hitBip_fromBip_iff edges' left' hbip' I).mp (Finset.mem_filter.mp hI).2.1 z hz h2
      have hz2C : z.2 ∈ cls u := by
        rcases Finset.mem_union.mp hz2D with hmin | hF
        · have : z.1 ∈ Jmin := ((hLJ_iff Jmin).mp hJmin_mem).2.2 z.1 z.2 hpre12 hmin
          exact absurd this (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1C).1).2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2,
            fun I hI h2 => (Finset.mem_filter.mp hz1C).2.2 I hI (hpre12 I hI h2)⟩
      exact hno ⟨z, hz, hz1C, hz2C⟩
    have hsub_from : fromBip left' I' = fromBip left' Down \ (cls u ∩ left') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, fromBip_mem, I']
      by_cases hxl : x ∈ left' <;> simp [hxl]
    have hsub_cl : cls u ∩ left' ⊆ fromBip left' Down := by
      intro x hx
      obtain ⟨hxC, hxl⟩ := Finset.mem_inter.mp hx
      rw [fromBip_mem]; simp only [hxl, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxC).1, (Finset.mem_filter.mp hxC).2.1⟩)
    have hsum_lt : (fromBip left' I').sum w + (cls u ∩ left').sum w = (fromBip left' Down).sum w := by
      rw [hsub_from]; exact Finset.sum_sdiff hsub_cl
    have hbal := htype_bal (cls u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    have hpos_L : 0 < (cls u ∩ left').sum w := by
      by_cases huL : u ∈ left'
      · exact lt_of_lt_of_le (hw u) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mpr ⟨hcls_mem u hu, huL⟩))
      · rw [hbal]
        exact lt_of_lt_of_le (hw u) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hcls_mem u hu, huL⟩))
    have hge := (Finset.mem_filter.mp hDownL).2.2 (fromBip left' I') hhitI'
    omega
  have hhasse_edge : ∀ C₁ ∈ Types, ∀ C₂ ∈ Types, C₁ ≠ C₂ → leT C₁ C₂ →
      (∀ C' ∈ Types, leT C₁ C' → leT C' C₂ → C' = C₁ ∨ C' = C₂) →
      ∃ z ∈ edges', z.1 ∈ C₁ ∧ z.2 ∈ C₂ := by
    intro C₁ h1 C₂ h2 hne12 hle12 hcov
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h2
    by_contra hno
    let Down := Jmin ∪ Free.filter (fun x => preJ x u₂)
    have hDownL : Down ∈ LJ := hDown_mem u₂ hu₂
    let I' := Down \ cls u₁
    have hhitI' : hitBip edges' (fromBip left' I') := by
      rw [hitBip_fromBip_iff edges' left' hbip']
      intro z hz hz2
      obtain ⟨hz2D, hz2notC1⟩ := Finset.mem_sdiff.mp hz2
      have hz1D : z.1 ∈ Down := (hitBip_fromBip_iff edges' left' hbip' Down).mp (Finset.mem_filter.mp hDownL).2.1 z hz hz2D
      refine Finset.mem_sdiff.mpr ⟨hz1D, ?_⟩
      intro hz1C1
      have hpre12 : preJ z.1 z.2 := fun I hI h2' => (hitBip_fromBip_iff edges' left' hbip' I).mp (Finset.mem_filter.mp hI).2.1 z hz h2'
      rcases Finset.mem_union.mp hz2D with hmin | hF
      · have : z.1 ∈ Jmin := ((hLJ_iff Jmin).mp hJmin_mem).2.2 z.1 z.2 hpre12 hmin
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1C1).1).2 this
      · have hz2F : z.2 ∈ Free := (Finset.mem_filter.mp hF).1
        have hC'mem : cls z.2 ∈ Types := Finset.mem_image.mpr ⟨z.2, hz2F, rfl⟩
        have hle1' : leT (cls u₁) (cls z.2) :=
          hleT_of_ex _ (Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩) _ hC'mem z.1 hz1C1 z.2 (hcls_mem z.2 hz2F) hpre12
        have hle'2 : leT (cls z.2) (cls u₂) :=
          hleT_of_ex _ hC'mem _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩) z.2 (hcls_mem z.2 hz2F) u₂ (hcls_mem u₂ hu₂) (Finset.mem_filter.mp hF).2
        rcases hcov (cls z.2) hC'mem hle1' hle'2 with heq1 | heq2
        · exact hz2notC1 (by change z.2 ∈ bipCls edges' left' w u₁; rw [← heq1]; exact hcls_mem z.2 hz2F)
        · exact hno ⟨z, hz, hz1C1, by rw [← heq2]; exact hcls_mem z.2 hz2F⟩
    have hC1_sub_Down : cls u₁ ⊆ Down := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        hle12 x hx u₂ (hcls_mem u₂ hu₂)⟩)
    have hw_eq : (fromBip left' I').sum w = (fromBip left' Down).sum w := by
      have hsplit : ∀ S : Finset (Fin d), S.sum w = (S ∩ cls u₁).sum w + (S \ cls u₁).sum w := fun S => by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hsplit (fromBip left' I'), hsplit (fromBip left' Down)]
      have hdiff_eq : fromBip left' I' \ cls u₁ = fromBip left' Down \ cls u₁ := by
        ext x; simp only [Finset.mem_sdiff, fromBip_mem, I']
        by_cases hxC : x ∈ cls u₁
        · simp [hxC]
        · by_cases hxl : x ∈ left' <;> simp [hxC, hxl]
      have h1' : fromBip left' Down ∩ cls u₁ = cls u₁ ∩ left' := by
        ext x; simp only [Finset.mem_inter, fromBip_mem]
        by_cases hxC : x ∈ cls u₁
        · have hxD : x ∈ Down := hC1_sub_Down hxC
          by_cases hxl : x ∈ left' <;> simp [hxC, hxD, hxl]
        · simp [hxC]
      have h2' : fromBip left' I' ∩ cls u₁ = cls u₁ \ left' := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, fromBip_mem, I']
        by_cases hxC : x ∈ cls u₁
        · by_cases hxl : x ∈ left' <;> simp [hxC, hxl]
        · simp [hxC]
      rw [hdiff_eq, h1', h2', htype_bal (cls u₁) (Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩)]
    have hI'L : I' ∈ LJ := by
      simp only [LJ, bipL, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hhitI', fun V hV => by rw [hw_eq]; exact (Finset.mem_filter.mp hDownL).2.2 V hV⟩
    have hu2_I' : u₂ ∈ I' := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₂, fun _ _ h => h⟩), ?_⟩
      intro hu2C1
      exact hne12 (hcls_eq_of_mem u₁ hu₁ u₂ hu2C1).symm
    have hu1_I' : u₁ ∈ I' := hle12 u₁ (hcls_mem u₁ hu₁) u₂ (hcls_mem u₂ hu₂) I' hI'L hu2_I'
    exact (Finset.mem_sdiff.mp hu1_I').2 (hcls_mem u₁ hu₁)
  have hport_free : ∀ i : Fin n, v i ∈ Free := by
    intro i
    obtain ⟨T1, hT1, htr1⟩ := hM_exists {i}
    obtain ⟨T0, hT0, htr0⟩ := hM_exists ∅
    have h1L : toBip left' T1 ∈ LJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have h0L : toBip left' T0 ∈ LJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have hi1 : v i ∈ toBip left' T1 := by
      have h := htraceJ (toBip left' T1); rw [fromBip_toBip, htr1] at h
      have hm : i ∈ Finset.univ.filter (fun k => v k ∈ toBip left' T1) := by rw [← h]; simp
      exact (Finset.mem_filter.mp hm).2
    have hi0 : v i ∉ toBip left' T0 := by
      have h := htraceJ (toBip left' T0); rw [fromBip_toBip, htr0] at h
      intro hm
      have : i ∈ (∅ : Finset (Fin n)) := by rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      exact Finset.notMem_empty i this
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, toBip left' T1, h1L, hi1⟩,
      fun hmin => hi0 ((Finset.mem_filter.mp hmin).2 (toBip left' T0) h0L)⟩
  have hportT_mem : ∀ i : Fin n, portT i ∈ Types := fun i => Finset.mem_image.mpr ⟨v i, hport_free i, rfl⟩
  have hportT_incomp : ∀ i j : Fin n, i ≠ j → ¬ leT (portT i) (portT j) := by
    intro i j hij hle
    obtain ⟨T, hT, htr⟩ := hM_exists {j}
    have hTL : toBip left' T ∈ LJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [fromBip_toBip]⟩
    have hj : v j ∈ toBip left' T := by
      have h := htraceJ (toBip left' T); rw [fromBip_toBip, htr] at h
      have hm : j ∈ Finset.univ.filter (fun k => v k ∈ toBip left' T) := by rw [← h]; simp
      exact (Finset.mem_filter.mp hm).2
    have hi := hle (v i) (hcls_mem (v i) (hport_free i)) (v j) (hcls_mem (v j) (hport_free j)) (toBip left' T) hTL hj
    have h := htraceJ (toBip left' T); rw [fromBip_toBip, htr] at h
    have hm : i ∈ ({j} : Finset (Fin n)) := by rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact hij (Finset.mem_singleton.mp hm)
  have hportT_inj : Function.Injective portT := by
    intro i j hij
    by_contra hne
    exact hportT_incomp i j hne (hij ▸ hleT_refl (portT j) (hportT_mem j))
  let idealToTypes : Finset (Fin d) → Finset (Finset (Fin d)) := fun I => Types.filter (fun C => C ⊆ I)
  let typesToIdeal : Finset (Finset (Fin d)) → Finset (Fin d) := fun D => Jmin ∪ D.biUnion id
  have hLJ_bij_ideals : ∀ I : Finset (Fin d), I ∈ LJ →
      idealToTypes I ∈ ideals Types leT ∧ typesToIdeal (idealToTypes I) = I := by
    intro I hI
    have hI_spec := (hLJ_iff I).mp hI
    constructor
    · simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
      refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, fun C₁ h1 C₂ h2 hle => ?_⟩
      have hC₂sub : C₂ ⊆ I := (Finset.mem_filter.mp h2).2
      refine Finset.mem_filter.mpr ⟨h1, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := hcls_nonempty C₂ (Finset.mem_filter.mp h2).1
      exact hI_spec.2.2 x y (hle x hx y hy) (hC₂sub hy)
    · ext x
      simp only [typesToIdeal, idealToTypes, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · rintro (hmin | ⟨C, ⟨_, hCsub⟩, hxC⟩)
        · exact hI_spec.1 hmin
        · exact hCsub hxC
      · intro hxI
        by_cases hxmin : x ∈ Jmin
        · exact Or.inl hxmin
        · have hxF : x ∈ Free := Finset.mem_sdiff.mpr ⟨hI_spec.2.1 hxI, hxmin⟩
          refine Or.inr ⟨cls x, ⟨Finset.mem_image.mpr ⟨x, hxF, rfl⟩, fun y hy => ?_⟩, hcls_mem x hxF⟩
          exact hI_spec.2.2 y x (Finset.mem_filter.mp hy).2.1 hxI
  have hideals_to_LJ : ∀ D ∈ ideals Types leT,
      typesToIdeal D ∈ LJ ∧ idealToTypes (typesToIdeal D) = D := by
    intro D hD
    have hD_spec := (Finset.mem_filter.mp hD).2
    have hmemL : typesToIdeal D ∈ LJ := by
      rw [hLJ_iff]
      refine ⟨Finset.subset_union_left, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact ((hLJ_iff Jmin).mp hJmin_mem).2.1 h
        · obtain ⟨C, hCD, hxC⟩ := Finset.mem_biUnion.mp h
          exact Finset.sdiff_subset (hcls_sub_Free C (hD_spec.1 hCD) hxC)
      · intro x y hxy hy
        rcases Finset.mem_union.mp hy with h | h
        · exact Finset.mem_union_left _ (((hLJ_iff Jmin).mp hJmin_mem).2.2 x y hxy h)
        · obtain ⟨C, hCD, hyC⟩ := Finset.mem_biUnion.mp h
          by_cases hxmin : x ∈ Jmin
          · exact Finset.mem_union_left _ hxmin
          · have hxF : x ∈ Free := Finset.mem_sdiff.mpr
              ⟨((hLJ_iff Jmax).mp hJmax_mem).2.2 x y hxy (Finset.sdiff_subset (hcls_sub_Free C (hD_spec.1 hCD) hyC)), hxmin⟩
            have hCxT : cls x ∈ Types := Finset.mem_image.mpr ⟨x, hxF, rfl⟩
            have hle : leT (cls x) C := hleT_of_ex _ hCxT C (hD_spec.1 hCD) x (hcls_mem x hxF) y hyC hxy
            have hCxD : cls x ∈ D := hD_spec.2 (cls x) hCxT C hCD hle
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cls x, hCxD, hcls_mem x hxF⟩)
    refine ⟨hmemL, ?_⟩
    ext C
    simp only [idealToTypes, typesToIdeal, Finset.mem_filter]
    constructor
    · rintro ⟨hCT, hCsub⟩
      obtain ⟨u, huC⟩ := hcls_nonempty C hCT
      have huU := hCsub huC
      rcases Finset.mem_union.mp huU with hmin | hbi
      · exact absurd hmin (Finset.mem_sdiff.mp (hcls_sub_Free C hCT huC)).2
      · obtain ⟨C', hC'D, huC'⟩ := Finset.mem_biUnion.mp hbi
        have heq : C = C' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hTypes_disj C hCT C' (hD_spec.1 hC'D) hne) huC huC'
        exact heq ▸ hC'D
    · intro hCD
      refine ⟨hD_spec.1 hCD, fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCD, hx⟩)⟩
  have htrace_types : ∀ D ∈ ideals Types leT,
      Finset.univ.filter (fun i : Fin n => v i ∈ typesToIdeal D) =
      Finset.univ.filter (fun i : Fin n => portT i ∈ D) := by
    intro D hD
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hback := (hideals_to_LJ D hD).2
    constructor
    · intro hvi
      have hsub : portT i ⊆ typesToIdeal D := by
        intro x hx
        exact ((hLJ_iff _).mp (hideals_to_LJ D hD).1).2.2 x (v i) (Finset.mem_filter.mp hx).2.1 hvi
      have hmem : portT i ∈ idealToTypes (typesToIdeal D) := Finset.mem_filter.mpr ⟨hportT_mem i, hsub⟩
      rwa [hback] at hmem
    · intro hiD
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨portT i, hiD, hcls_mem (v i) (hport_free i)⟩)
  have hcard_ideals_trace : ∀ X : Finset (Fin n),
      ((ideals Types leT).filter (fun D => Finset.univ.filter (fun i => portT i ∈ D) = X)).card = m X := by
    intro X
    rw [← hcard_LJ_trace X]
    refine Finset.card_bij (fun D _ => typesToIdeal D) ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_filter] at hD ⊢
      exact ⟨(hideals_to_LJ D hD.1).1, (htrace_types D hD.1).trans hD.2⟩
    · intro D₁ h1 D₂ h2 heq
      have h1' := (hideals_to_LJ D₁ (Finset.mem_filter.mp h1).1).2
      have h2' := (hideals_to_LJ D₂ (Finset.mem_filter.mp h2).1).2
      rw [← h1', ← h2', heq]
    · intro I hI
      simp only [Finset.mem_filter] at hI
      have hb := hLJ_bij_ideals I hI.1
      refine ⟨idealToTypes I, Finset.mem_filter.mpr ⟨hb.1, ?_⟩, hb.2⟩
      rw [← htrace_types (idealToTypes I) hb.1, hb.2]
      exact hI.2
  exact ⟨hTypes_disj, hleT_refl, hleT_trans, hleT_anti, htype_card_ge2, htype_internal_edge,
    hhasse_edge, hportT_mem, hportT_incomp, hportT_inj, hcard_ideals_trace⟩

open Classical in
lemma forward_bound_right
    (n r k e : ℕ) (hr0 : 0 < r) (hrn : r < n)
    (four : Finset (Finset (Fin n)))
    (hfour : four ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r))
    (m : Finset (Fin n) → ℕ)
    (hm_pos : ∀ X, 0 < m X)
    (hm_r : ∀ X : Finset (Fin n), X.card = r → m X = 1)
    (hm_b : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r),
      m A = if A ∈ four then 4 else 2)
    (d : ℕ) (edges' : Finset (Fin d × Fin d)) (left' : Finset (Fin d))
    (v : Fin n → Fin d) (w : Fin d → ℕ)
    (hd : d ≤ k) (he' : edges'.card ≤ e)
    (hbip' : ∀ z ∈ edges', z.1 ∈ left' ∧ z.2 ∉ left')
    (hw : ∀ j, 0 < w j)
    (hports_R : ∀ i : Fin n, v i ∉ left')
    (hm_eq' : ∀ X : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges' T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
        ∀ V, hitBip edges' V → T.sum w ≤ V.sum w)).card = m X) :
    let boundary := (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)
    ∃ S : Finset (Finset (Fin n)), S ⊆ four ∧
      2 * (n + boundary.card + four.card + S.card) ≤ k ∧
      n + boundary.sum (fun A =>
        let j := if A.card = r + 1 then A.card else n - A.card
        if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e := by
  intro boundary
  let Types := bipTypes edges' left' w
  let leT := bipLeT edges' left' w
  let portT : Fin n → Finset (Fin d) := fun i => bipCls edges' left' w (v i)
  obtain ⟨hTypes_disj, hleT_refl, hleT_trans, hleT_anti, htype_card_ge2, htype_internal_edge,
    hhasse_edge, hportT_mem, hportT_incomp, hportT_inj, hcard_ideals_trace⟩ :=
    types_poset_core n d edges' left' v w m hm_pos hbip' hw hports_R hm_eq'
  let PortTypes : Finset (Finset (Fin d)) := Finset.univ.image portT
  let NonPort : Finset (Finset (Fin d)) := Types \ PortTypes
  let below : Finset (Fin d) → Finset (Fin n) := fun C => Finset.univ.filter (fun i => leT (portT i) C)
  let above : Finset (Fin d) → Finset (Fin n) := fun C => Finset.univ.filter (fun i => leT C (portT i))
  have hbelow_above_disj : ∀ C ∈ NonPort, Disjoint (below C) (above C) := by
    intro C hC
    obtain ⟨hCT, hCnp⟩ := Finset.mem_sdiff.mp hC
    rw [Finset.disjoint_left]
    intro i h1 h2
    have heq := hleT_anti (portT i) (hportT_mem i) C hCT (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    exact hCnp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
  have hnonport_rank : ∀ C ∈ NonPort, r + 1 ≤ (below C).card ∨ n - r + 1 ≤ (above C).card := by
    intro C hC
    by_contra hnot
    have h1 : (below C).card ≤ r := by omega
    have h2 : (above C).card ≤ n - r := by omega
    have hdisj := hbelow_above_disj C hC
    have hrem_card : ((Finset.univ \ above C) \ below C).card = n - (above C).card - (below C).card := by
      have hsub1 : above C ⊆ Finset.univ := Finset.subset_univ _
      have hsub2 : below C ⊆ Finset.univ \ above C := by
        intro i hi; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hi⟩
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_sdiff_of_subset hsub1, Finset.card_univ, Fintype.card_fin]
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ \ above C) \ below C) (n := r - (below C).card) (by omega)
    let X : Finset (Fin n) := below C ∪ Z
    have hZX_disj : Disjoint (below C) Z :=
      Finset.disjoint_left.mpr fun i hi hiz => (Finset.mem_sdiff.mp (hZsub hiz)).2 hi
    have hXcard : X.card = r := by rw [Finset.card_union_of_disjoint hZX_disj, hZcard]; omega
    have hbelow_sub_X : below C ⊆ X := Finset.subset_union_left
    have habove_disj_X : Disjoint (above C) X := by
      rw [Finset.disjoint_union_right]
      exact ⟨hdisj.symm, Finset.disjoint_left.mpr fun i hi hiz =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hZsub hiz)).1).2 hi⟩
    let D₁ : Finset (Finset (Fin d)) := Types.filter (fun T => ∃ i ∈ X, leT T (portT i))
    let D₂ : Finset (Finset (Fin d)) := D₁ ∪ Types.filter (fun T => leT T C)
    have hD₁_mem : D₁ ∈ ideals Types leT := by
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
      refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, fun T₁ hT1 T₂ hT2 hle => ?_⟩
      obtain ⟨hT2T, i, hiX, hT2i⟩ := Finset.mem_filter.mp hT2
      exact Finset.mem_filter.mpr ⟨hT1, i, hiX, hleT_trans T₁ hT1 T₂ hT2T (portT i) (hportT_mem i) hle hT2i⟩
    have hD₂_mem : D₂ ∈ ideals Types leT := by
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
      refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _),
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), fun T₁ hT1 T₂ hT2 hle => ?_⟩
      rcases Finset.mem_union.mp hT2 with h1' | h2'
      · exact Finset.mem_union_left _ ((Finset.mem_filter.mp hD₁_mem).2.2 T₁ hT1 T₂ h1' hle)
      · obtain ⟨hT2T, hT2C⟩ := Finset.mem_filter.mp h2'
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT1,
          hleT_trans T₁ hT1 T₂ hT2T C (Finset.mem_sdiff.mp hC).1 hle hT2C⟩)
    have hD₁_tr : Finset.univ.filter (fun i => portT i ∈ D₁) = X := by
      ext i; simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, j, hjX, hle⟩
        by_cases hij : i = j
        · exact hij ▸ hjX
        · exact absurd hle (hportT_incomp i j hij)
      · intro hiX; exact ⟨hportT_mem i, i, hiX, hleT_refl _ (hportT_mem i)⟩
    have hD₂_tr : Finset.univ.filter (fun i => portT i ∈ D₂) = X := by
      ext i; simp only [D₂, D₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, j, hjX, hle⟩ | ⟨_, hle⟩)
        · by_cases hij : i = j
          · exact hij ▸ hjX
          · exact absurd hle (hportT_incomp i j hij)
        · exact hbelow_sub_X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      · intro hiX; exact Or.inl ⟨hportT_mem i, i, hiX, hleT_refl _ (hportT_mem i)⟩
    have hC_not_D₁ : C ∉ D₁ := by
      intro hm
      obtain ⟨_, i, hiX, hle⟩ := Finset.mem_filter.mp hm
      exact Finset.disjoint_left.mp habove_disj_X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩) hiX
    have hC_in_D₂ : C ∈ D₂ :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, hleT_refl C (Finset.mem_sdiff.mp hC).1⟩)
    have hDne : D₁ ≠ D₂ := fun h => hC_not_D₁ (h ▸ hC_in_D₂)
    have hcard_ge2 : 2 ≤ ((ideals Types leT).filter (fun D => Finset.univ.filter (fun i => portT i ∈ D) = X)).card := by
      have hsub : ({D₁, D₂} : Finset _) ⊆ (ideals Types leT).filter (fun D => Finset.univ.filter (fun i => portT i ∈ D) = X) := by
        intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hD₁_mem, hD₁_tr⟩
        · exact Finset.mem_filter.mpr ⟨hD₂_mem, hD₂_tr⟩
      calc 2 = ({D₁, D₂} : Finset _).card := (Finset.card_pair hDne).symm
        _ ≤ _ := Finset.card_le_card hsub
    rw [hcard_ideals_trace X, hm_r X hXcard] at hcard_ge2
    omega
  let Block : Finset (Fin n) → Finset (Finset (Fin d)) := fun A =>
    if A.card = r + 1 then NonPort.filter (fun C => below C = A)
    else NonPort.filter (fun C => above C = Finset.univ \ A)
  have hBlock_disj_ports : ∀ A ∈ boundary, Disjoint (Block A) PortTypes := by
    intro A _
    dsimp only [Block]
    split_ifs <;> exact Disjoint.mono_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
  have hBlock_disj : ∀ A₁ ∈ boundary, ∀ A₂ ∈ boundary, A₁ ≠ A₂ → Disjoint (Block A₁) (Block A₂) := by
    intro A₁ hA1 A₂ hA2 hne
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    dsimp only [Block] at hC1 hC2
    split_ifs at hC1 hC2 with hc1 hc2
    · exact hne ((Finset.mem_filter.mp hC1).2.symm.trans (Finset.mem_filter.mp hC2).2)
    · have hb1 : below C = A₁ := (Finset.mem_filter.mp hC1).2
      have ha2 : above C = Finset.univ \ A₂ := (Finset.mem_filter.mp hC2).2
      have hA2c : A₂.card + 1 = r := by
        rcases (Finset.mem_filter.mp hA2).2 with h | h
        · exact absurd h hc2
        · exact h
      have hdisj := hbelow_above_disj C (Finset.mem_filter.mp hC1).1
      have hsum : (below C).card + (above C).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (below C ∪ above C).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      rw [hb1, ha2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hsum
      omega
    · have ha1 : above C = Finset.univ \ A₁ := (Finset.mem_filter.mp hC1).2
      have hb2 : below C = A₂ := (Finset.mem_filter.mp hC2).2
      have hA1c : A₁.card + 1 = r := by
        rcases (Finset.mem_filter.mp hA1).2 with h | h
        · exact absurd h hc1
        · exact h
      have hdisj := hbelow_above_disj C (Finset.mem_filter.mp hC1).1
      have hsum : (below C).card + (above C).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (below C ∪ above C).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      rw [hb2, ha1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hsum
      omega
    · have h1 := (Finset.mem_filter.mp hC1).2
      have h2 := (Finset.mem_filter.mp hC2).2
      have hcomp : (Finset.univ \ A₁ : Finset (Fin n)) = Finset.univ \ A₂ := h1.symm.trans h2
      apply hne
      ext i
      have hi := congrArg (fun S => i ∈ S) hcomp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      tauto
  have hBlock_ideals : ∀ A ∈ boundary, (ideals (Block A) leT).card = m A := by
    intro A hA
    rw [← hcard_ideals_trace A]
    have hfree_iff : ∀ C ∈ NonPort, (below C ⊆ A ∧ Disjoint (above C) A) ↔ C ∈ Block A := by
      intro C hC
      have hrank := hnonport_rank C hC
      have hdisj_ba := hbelow_above_disj C hC
      rcases (Finset.mem_filter.mp hA).2 with hup | hlo
      · dsimp only [Block]; simp only [hup, ↓reduceIte, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hdA⟩
          refine ⟨hC, ?_⟩
          rcases hrank with hb | ha'
          · exact Finset.eq_of_subset_of_card_le hsub (by omega)
          · have hsum : (above C).card + A.card ≤ n := by
              rw [← Finset.card_union_of_disjoint hdA]
              exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)
            omega
        · rintro ⟨_, rfl⟩
          exact ⟨Finset.Subset.refl _, hdisj_ba.symm⟩
      · have hne_up : A.card ≠ r + 1 := by omega
        dsimp only [Block]; simp only [hne_up, ↓reduceIte, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hdA⟩
          refine ⟨hC, ?_⟩
          have hab_sub : above C ⊆ Finset.univ \ A := fun i hi =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdA hi⟩
          rcases hrank with hb | ha'
          · have := Finset.card_le_card hsub; omega
          · apply Finset.eq_of_subset_of_card_le hab_sub
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            omega
        · rintro ⟨_, hab⟩
          refine ⟨?_, ?_⟩
          · intro i hi
            by_contra hni
            have hiab : i ∈ above C := by rw [hab]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩
            exact Finset.disjoint_left.mp hdisj_ba hi hiab
          · rw [hab]; exact Finset.sdiff_disjoint
    let Dmin : Finset (Finset (Fin d)) := Types.filter (fun T => ∃ i ∈ A, leT T (portT i))
    have hDmin_mem : Dmin ∈ ideals Types leT := by
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
      refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, fun T₁ h1 T₂ h2 hle => ?_⟩
      obtain ⟨h2T, i, hiA, h2i⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨h1, i, hiA, hleT_trans T₁ h1 T₂ h2T (portT i) (hportT_mem i) hle h2i⟩
    have hDmin_tr : Finset.univ.filter (fun i => portT i ∈ Dmin) = A := by
      ext i; simp only [Dmin, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, j, hjA, hle⟩
        by_cases hij : i = j
        · exact hij ▸ hjA
        · exact absurd hle (hportT_incomp i j hij)
      · intro hiA; exact ⟨hportT_mem i, i, hiA, hleT_refl _ (hportT_mem i)⟩
    have hD_decomp : ∀ D ∈ (ideals Types leT).filter (fun D => Finset.univ.filter (fun i => portT i ∈ D) = A),
        Dmin ⊆ D ∧ D \ Dmin ⊆ Block A := by
      intro D hD
      obtain ⟨hDid, hDtr⟩ := Finset.mem_filter.mp hD
      have hDspec := (Finset.mem_filter.mp hDid).2
      have hport_iff : ∀ i : Fin n, portT i ∈ D ↔ i ∈ A := by
        intro i; rw [← hDtr]; simp
      refine ⟨?_, ?_⟩
      · intro T hT
        obtain ⟨hTT, i, hiA, hTi⟩ := Finset.mem_filter.mp hT
        exact hDspec.2 T hTT (portT i) ((hport_iff i).mpr hiA) hTi
      · intro T hT
        obtain ⟨hTD, hTnDmin⟩ := Finset.mem_sdiff.mp hT
        have hTT : T ∈ Types := hDspec.1 hTD
        have hTnp : T ∈ NonPort := by
          refine Finset.mem_sdiff.mpr ⟨hTT, ?_⟩
          intro hTp
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hTp
          exact hTnDmin (Finset.mem_filter.mpr ⟨hTT, i, (hport_iff i).mp hTD, hleT_refl _ hTT⟩)
        rw [← hfree_iff T hTnp]
        refine ⟨?_, ?_⟩
        · intro i hi
          have hle : leT (portT i) T := (Finset.mem_filter.mp hi).2
          exact (hport_iff i).mp (hDspec.2 (portT i) (hportT_mem i) T hTD hle)
        · rw [Finset.disjoint_left]
          intro i hi hiA
          exact hTnDmin (Finset.mem_filter.mpr ⟨hTT, i, hiA, (Finset.mem_filter.mp hi).2⟩)
    have hBlock_sub_T : Block A ⊆ Types := by
      dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hBlock_disj_Dmin : Disjoint (Block A) Dmin := by
      rw [Finset.disjoint_left]
      intro C hCB hCD
      have hCnp : C ∈ NonPort := by dsimp only [Block] at hCB; split_ifs at hCB <;> exact (Finset.mem_filter.mp hCB).1
      have hfree := (hfree_iff C hCnp).mpr hCB
      obtain ⟨_, i, hiA, hCi⟩ := Finset.mem_filter.mp hCD
      exact Finset.disjoint_left.mp hfree.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCi⟩) hiA
    refine Finset.card_bij (fun B' _ => Dmin ∪ B') ?_ ?_ ?_
    · intro B' hB'
      have hB'spec := (Finset.mem_filter.mp hB').2
      have hmem : Dmin ∪ B' ∈ ideals Types leT := by
        simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
        refine ⟨Finset.union_subset (Finset.filter_subset _ _) (hB'spec.1.trans hBlock_sub_T),
          Finset.union_subset (Finset.filter_subset _ _) (hB'spec.1.trans hBlock_sub_T),
          fun T₁ h1 T₂ h2 hle => ?_⟩
        rcases Finset.mem_union.mp h2 with h2D | h2B
        · exact Finset.mem_union_left _ ((Finset.mem_filter.mp hDmin_mem).2.2 T₁ h1 T₂ h2D hle)
        · by_cases h1D : T₁ ∈ Dmin
          · exact Finset.mem_union_left _ h1D
          · have hT₂B : T₂ ∈ Block A := hB'spec.1 h2B
            have hT₂np : T₂ ∈ NonPort := by dsimp only [Block] at hT₂B; split_ifs at hT₂B <;> exact (Finset.mem_filter.mp hT₂B).1
            have hT₂free := (hfree_iff T₂ hT₂np).mpr hT₂B
            have hT₁np : T₁ ∈ NonPort := by
              refine Finset.mem_sdiff.mpr ⟨h1, ?_⟩
              intro h1p
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1p
              have hiA : i ∈ A := hT₂free.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              exact h1D (Finset.mem_filter.mpr ⟨h1, i, hiA, hleT_refl _ h1⟩)
            have hT₁B : T₁ ∈ Block A := by
              rw [← hfree_iff T₁ hT₁np]
              refine ⟨fun i hi => hT₂free.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hleT_trans (portT i) (hportT_mem i) T₁ h1 T₂ (hBlock_sub_T hT₂B) (Finset.mem_filter.mp hi).2 hle⟩),
                Finset.disjoint_left.mpr fun i hi hiA => h1D (Finset.mem_filter.mpr ⟨h1, i, hiA, (Finset.mem_filter.mp hi).2⟩)⟩
            exact Finset.mem_union_right _ (hB'spec.2 T₁ hT₁B T₂ h2B hle)
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (h | h)
        · rw [← hDmin_tr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact absurd (hB'spec.1 h) (Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · intro hiA
        exact Or.inl (Finset.mem_filter.mpr ⟨hportT_mem i, i, hiA, hleT_refl _ (hportT_mem i)⟩)
    · intro B₁ h1 B₂ h2 heq
      have h1sub : B₁ ⊆ Block A := (Finset.mem_filter.mp h1).2.1
      have h2sub : B₂ ⊆ Block A := (Finset.mem_filter.mp h2).2.1
      ext C
      constructor
      · intro hC
        have hCU : C ∈ Dmin ∪ B₂ := heq ▸ Finset.mem_union_right _ hC
        rcases Finset.mem_union.mp hCU with hCD | hCB2
        · exact absurd hCD (Finset.disjoint_left.mp hBlock_disj_Dmin (h1sub hC))
        · exact hCB2
      · intro hC
        have hCU : C ∈ Dmin ∪ B₁ := heq.symm ▸ Finset.mem_union_right _ hC
        rcases Finset.mem_union.mp hCU with hCD | hCB1
        · exact absurd hCD (Finset.disjoint_left.mp hBlock_disj_Dmin (h2sub hC))
        · exact hCB1
    · intro D hD
      obtain ⟨hsubDmin, hdiffSub⟩ := hD_decomp D hD
      refine ⟨D \ Dmin, ?_, Finset.union_sdiff_of_subset hsubDmin⟩
      simp only [ideals, Finset.mem_filter, Finset.mem_powerset, IsDown]
      refine ⟨hdiffSub, hdiffSub, fun T₁ h1 T₂ h2 hle => ?_⟩
      have hT₁D : T₁ ∈ D := ((Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2.2
        T₁ (hBlock_sub_T h1) T₂ (Finset.mem_sdiff.mp h2).1 hle)
      exact Finset.mem_sdiff.mpr ⟨hT₁D, Finset.disjoint_left.mp hBlock_disj_Dmin h1⟩
  have hBlock_convex : ∀ A ∈ boundary, ∀ C₁ ∈ Block A, ∀ C₂ ∈ Block A, ∀ C' ∈ Types,
      leT C₁ C' → leT C' C₂ → C' ∈ Block A := by
    intro A hA C₁ h1 C₂ h2 C' hC' hle1 hle2
    have hBsub : Block A ⊆ Types := by dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have h1T : C₁ ∈ Types := hBsub h1
    have h2T : C₂ ∈ Types := hBsub h2
    have hC'np : C' ∈ NonPort := by
      refine Finset.mem_sdiff.mpr ⟨hC', ?_⟩
      intro hC'p
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'p
      have h1np : C₁ ∈ NonPort := by dsimp only [Block] at h1; split_ifs at h1 <;> exact (Finset.mem_filter.mp h1).1
      have h2np : C₂ ∈ NonPort := by dsimp only [Block] at h2; split_ifs at h2 <;> exact (Finset.mem_filter.mp h2).1
      dsimp only [Block] at h1 h2
      split_ifs at h1 h2 with hup
      · have hb1 : below C₁ = A := (Finset.mem_filter.mp h1).2
        have hb2 : below C₂ = A := (Finset.mem_filter.mp h2).2
        have hiA : i ∈ A := by rw [← hb2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle2⟩
        have hi1 : i ∈ below C₁ := hb1.symm ▸ hiA
        have heq := hleT_anti (portT i) hC' C₁ h1T (Finset.mem_filter.mp hi1).2 hle1
        exact (Finset.mem_sdiff.mp h1np).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
      · have ha1 : above C₁ = Finset.univ \ A := (Finset.mem_filter.mp h1).2
        have ha2 : above C₂ = Finset.univ \ A := (Finset.mem_filter.mp h2).2
        have hiA : i ∈ Finset.univ \ A := by rw [← ha1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩
        have hi2 : i ∈ above C₂ := ha2.symm ▸ hiA
        have heq := hleT_anti C₂ h2T (portT i) hC' (Finset.mem_filter.mp hi2).2 hle2
        exact (Finset.mem_sdiff.mp h2np).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    dsimp only [Block] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hup
    · refine Finset.mem_filter.mpr ⟨hC'np, ?_⟩
      have hb1 : below C₁ = A := (Finset.mem_filter.mp h1).2
      have hb2 : below C₂ = A := (Finset.mem_filter.mp h2).2
      ext i; simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        have : i ∈ below C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleT_trans _ (hportT_mem i) C' hC' C₂ h2T hle hle2⟩
        rwa [hb2] at this
      · intro hiA
        have : i ∈ below C₁ := hb1.symm ▸ hiA
        exact hleT_trans _ (hportT_mem i) C₁ h1T C' hC' (Finset.mem_filter.mp this).2 hle1
    · refine Finset.mem_filter.mpr ⟨hC'np, ?_⟩
      have ha1 : above C₁ = Finset.univ \ A := (Finset.mem_filter.mp h1).2
      have ha2 : above C₂ = Finset.univ \ A := (Finset.mem_filter.mp h2).2
      ext i; simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        have : i ∈ above C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleT_trans C₁ h1T C' hC' _ (hportT_mem i) hle1 hle⟩
        rwa [ha1] at this
      · intro hiA
        have : i ∈ above C₂ := ha2.symm ▸ hiA
        exact hleT_trans C' hC' C₂ h2T _ (hportT_mem i) hle2 (Finset.mem_filter.mp this).2
  have hupper_port_hasse : ∀ A ∈ boundary, A.card = r + 1 → ∀ C ∈ Block A,
      (∀ C' ∈ Block A, leT C' C → C' = C) → ∀ i ∈ A,
      ∃ z ∈ edges', z.1 ∈ portT i ∧ z.2 ∈ C := by
    intro A hA hup C hCB hminC i hiA
    have hCnp : C ∈ NonPort := by dsimp only [Block] at hCB; simp only [hup, ↓reduceIte, Finset.mem_filter] at hCB; exact hCB.1
    have hCT : C ∈ Types := (Finset.mem_sdiff.mp hCnp).1
    have hbelowC : below C = A := by dsimp only [Block] at hCB; simp only [hup, ↓reduceIte, Finset.mem_filter] at hCB; exact hCB.2
    have hle_iC : leT (portT i) C := (Finset.mem_filter.mp (by rw [hbelowC]; exact hiA : i ∈ below C)).2
    have hne_iC : portT i ≠ C := fun h => (Finset.mem_sdiff.mp hCnp).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    apply hhasse_edge (portT i) (hportT_mem i) C hCT hne_iC hle_iC
    intro C' hC' hle1 hle2
    by_cases hC'p : C' ∈ PortTypes
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC'p
      by_cases hik : i = k
      · exact Or.inl (hik ▸ rfl)
      · exact absurd hle1 (hportT_incomp i k hik)
    · have hC'np : C' ∈ NonPort := Finset.mem_sdiff.mpr ⟨hC', hC'p⟩
      rcases hnonport_rank C' hC'np with hC'up | hC'lo
      · have hsub : below C' ⊆ A := by
          intro k hk
          have : k ∈ below C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hleT_trans (portT k) (hportT_mem k) C' hC' C hCT (Finset.mem_filter.mp hk).2 hle2⟩
          rwa [hbelowC] at this
        have heqA : below C' = A := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hC'B : C' ∈ Block A := by
          dsimp only [Block]; simp only [hup, ↓reduceIte, Finset.mem_filter]; exact ⟨hC'np, heqA⟩
        exact Or.inr (hminC C' hC'B hle2)
      · have hne_ab : (above C').Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨k, hk⟩ := hne_ab
        have hle_ik : leT (portT i) (portT k) :=
          hleT_trans (portT i) (hportT_mem i) C' hC' (portT k) (hportT_mem k) hle1 (Finset.mem_filter.mp hk).2
        by_cases hik : i = k
        · subst hik
          exact Or.inl (hleT_anti C' hC' (portT i) (hportT_mem i) (Finset.mem_filter.mp hk).2 hle1)
        · exact absurd hle_ik (hportT_incomp i k hik)
  have hlower_port_hasse : ∀ A ∈ boundary, A.card ≠ r + 1 → ∀ C ∈ Block A,
      (∀ C' ∈ Block A, leT C C' → C' = C) → ∀ i ∈ (Finset.univ \ A : Finset (Fin n)),
      ∃ z ∈ edges', z.1 ∈ C ∧ z.2 ∈ portT i := by
    intro A hA hlo C hCB hmaxC i hiA
    have hAc : A.card + 1 = r := by
      rcases (Finset.mem_filter.mp hA).2 with h | h
      · exact absurd h hlo
      · exact h
    have hCnp : C ∈ NonPort := by dsimp only [Block] at hCB; simp only [hlo, ↓reduceIte, Finset.mem_filter] at hCB; exact hCB.1
    have hCT : C ∈ Types := (Finset.mem_sdiff.mp hCnp).1
    have haboveC : above C = Finset.univ \ A := by dsimp only [Block] at hCB; simp only [hlo, ↓reduceIte, Finset.mem_filter] at hCB; exact hCB.2
    have hle_Ci : leT C (portT i) := (Finset.mem_filter.mp (by rw [haboveC]; exact hiA : i ∈ above C)).2
    have hne_Ci : C ≠ portT i := fun h => (Finset.mem_sdiff.mp hCnp).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    apply hhasse_edge C hCT (portT i) (hportT_mem i) hne_Ci hle_Ci
    intro C' hC' hle1 hle2
    by_cases hC'p : C' ∈ PortTypes
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC'p
      by_cases hki : k = i
      · exact Or.inr (hki ▸ rfl)
      · exact absurd hle2 (hportT_incomp k i hki)
    · have hC'np : C' ∈ NonPort := Finset.mem_sdiff.mpr ⟨hC', hC'p⟩
      rcases hnonport_rank C' hC'np with hC'up | hC'lo
      · have hne_bl : (below C').Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨k, hk⟩ := hne_bl
        have hle_ki : leT (portT k) (portT i) :=
          hleT_trans (portT k) (hportT_mem k) C' hC' (portT i) (hportT_mem i) (Finset.mem_filter.mp hk).2 hle2
        by_cases hki : k = i
        · subst hki
          exact Or.inr (hleT_anti C' hC' (portT k) (hportT_mem k) hle2 (Finset.mem_filter.mp hk).2)
        · exact absurd hle_ki (hportT_incomp k i hki)
      · have hsub : above C' ⊆ Finset.univ \ A := by
          intro k hk
          have : k ∈ above C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hleT_trans C hCT C' hC' (portT k) (hportT_mem k) hle1 (Finset.mem_filter.mp hk).2⟩
          rwa [haboveC] at this
        have hcard_c : (Finset.univ \ A : Finset (Fin n)).card = n - r + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        have heqA : above C' = Finset.univ \ A := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hC'B : C' ∈ Block A := by
          dsimp only [Block]; simp only [hlo, ↓reduceIte, Finset.mem_filter]; exact ⟨hC'np, heqA⟩
        exact Or.inl (hmaxC C' hC'B hle1)
  let S : Finset (Finset (Fin n)) := four.filter (fun A => (Block A).card = 3)
  have hS_sub : S ⊆ four := Finset.filter_subset _ _
  let E_blk : Finset (Fin n) → Finset (Fin d × Fin d) := fun A =>
    edges'.filter (fun z =>
      (∃ C ∈ Block A, z.1 ∈ C ∧ z.2 ∈ C) ∨
      (∃ C₁ ∈ Block A, ∃ C₂ ∈ Block A, C₁ ≠ C₂ ∧ z.1 ∈ C₁ ∧ z.2 ∈ C₂) ∨
      (A.card = r + 1 ∧ ∃ i ∈ A, ∃ C ∈ Block A, z.1 ∈ portT i ∧ z.2 ∈ C) ∨
      (A.card ≠ r + 1 ∧ ∃ i ∈ (Finset.univ \ A : Finset (Fin n)), ∃ C ∈ Block A, z.1 ∈ C ∧ z.2 ∈ portT i))
  have hBlock_shape : ∀ A ∈ boundary,
      (Block A).card = (if A ∈ S then 3 else if A ∈ four then 2 else 1) ∧
      (let j := if A.card = r + 1 then A.card else n - A.card
       (E_blk A).card ≥ if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) := by
    intro A hA
    have hBsub : Block A ⊆ Types := by dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hcard_id := hBlock_ideals A hA
    rw [hm_b A hA] at hcard_id
    have hd_pos : 0 < d := by
      have : 0 < n := by omega
      exact Fin.pos (v ⟨0, this⟩)
    have hpair_to_edge : ∀ P : Finset (Finset (Fin d) × Finset (Fin d)),
        (∀ p ∈ P, p.1 ∈ Types ∧ p.2 ∈ Types ∧ ∃ z ∈ E_blk A, z.1 ∈ p.1 ∧ z.2 ∈ p.2) →
        P.card ≤ (E_blk A).card := by
      intro P hP
      let f : Finset (Fin d) × Finset (Fin d) → Fin d × Fin d := fun p =>
        if hp : p ∈ P then Classical.choose (hP p hp).2.2 else ⟨⟨0, hd_pos⟩, ⟨0, hd_pos⟩⟩
      have hf_mem : ∀ p ∈ P, f p ∈ E_blk A := fun p hp => by
        simp only [f, hp, ↓reduceDIte]; exact (Classical.choose_spec (hP p hp).2.2).1
      have hf_inj : Set.InjOn f P := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hs1 : (f p₁).1 ∈ p₁.1 ∧ (f p₁).2 ∈ p₁.2 := by
          have hf1 : f p₁ = Classical.choose (hP p₁ hp₁).2.2 := by
            dsimp only [f]
            split_ifs with h
            · rfl
            · exact absurd (Finset.mem_coe.mp hp₁) h
          rw [hf1]; exact (Classical.choose_spec (hP p₁ hp₁).2.2).2
        have hs2 : (f p₂).1 ∈ p₂.1 ∧ (f p₂).2 ∈ p₂.2 := by
          have hf2 : f p₂ = Classical.choose (hP p₂ hp₂).2.2 := by
            dsimp only [f]
            split_ifs with h
            · rfl
            · exact absurd (Finset.mem_coe.mp hp₂) h
          rw [hf2]; exact (Classical.choose_spec (hP p₂ hp₂).2.2).2
        rw [heq] at hs1
        have h1 : p₁.1 = p₂.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hTypes_disj p₁.1 (hP p₁ hp₁).1 p₂.1 (hP p₂ hp₂).1 hne) hs1.1 hs2.1
        have h2 : p₁.2 = p₂.2 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hTypes_disj p₁.2 (hP p₁ hp₁).2.1 p₂.2 (hP p₂ hp₂).2.1 hne) hs1.2 hs2.2
        exact Prod.ext h1 h2
      calc P.card = (P.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (E_blk A).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    let j : ℕ := if A.card = r + 1 then A.card else n - A.card
    let portSet : Finset (Fin n) := if A.card = r + 1 then A else Finset.univ \ A
    have hportSet_card : portSet.card = j := by
      dsimp only [portSet, j]
      split_ifs
      · rfl
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    by_cases hA4 : A ∈ four
    · simp only [hA4, ↓reduceIte] at hcard_id ⊢
      rcases poset_ideals_eq_four (Block A) leT
        (fun C hC => hleT_refl C (hBsub hC))
        (fun C₁ h1 C₂ h2 C₃ h3 => hleT_trans C₁ (hBsub h1) C₂ (hBsub h2) C₃ (hBsub h3))
        (fun C₁ h1 C₂ h2 => hleT_anti C₁ (hBsub h1) C₂ (hBsub h2)) hcard_id with
        ⟨C₁, C₂, hne12, hBeq, hn12, hn21⟩ | ⟨C₁, C₂, C₃, h12, h13, h23, hBeq, hle12, hle23⟩
      · have hBc : (Block A).card = 2 := by rw [hBeq, Finset.card_pair hne12]
        have hnotS : A ∉ S := by simp [S, hBc]
        simp only [hnotS, ↓reduceIte]
        refine ⟨hBc, ?_⟩
        have h1B : C₁ ∈ Block A := by rw [hBeq]; simp
        have h2B : C₂ ∈ Block A := by rw [hBeq]; simp
        have hmin1 : ∀ C' ∈ Block A, leT C' C₁ → C' = C₁ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with rfl | rfl
          · rfl
          · exact absurd hle hn21
        have hmin2 : ∀ C' ∈ Block A, leT C' C₂ → C' = C₂ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with rfl | rfl
          · exact absurd hle hn12
          · rfl
        have hmax1 : ∀ C' ∈ Block A, leT C₁ C' → C' = C₁ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with rfl | rfl
          · rfl
          · exact absurd hle hn12
        have hmax2 : ∀ C' ∈ Block A, leT C₂ C' → C' = C₂ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with rfl | rfl
          · exact absurd hle hn21
          · rfl
        let P_int : Finset (Finset (Fin d) × Finset (Fin d)) := {(C₁, C₁), (C₂, C₂)}
        let P_p1 := portSet.image (fun i => if A.card = r + 1 then (portT i, C₁) else (C₁, portT i))
        let P_p2 := portSet.image (fun i => if A.card = r + 1 then (portT i, C₂) else (C₂, portT i))
        have hne_p : ∀ i : Fin n, portT i ≠ C₁ ∧ portT i ≠ C₂ := fun i =>
          ⟨fun h => Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h1B),
           fun h => Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h2B)⟩
        have hd_int_1 : Disjoint P_int P_p1 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp2
          simp only [P_int, Finset.mem_insert, Finset.mem_singleton] at hp1
          split_ifs at hp1
          · rcases hp1 with h | h <;> have := (Prod.mk.inj h).1
            · exact (hne_p i).1 this
            · exact (hne_p i).2 this
          · rcases hp1 with h | h <;> have := (Prod.mk.inj h).2
            · exact (hne_p i).1 this
            · exact (hne_p i).2 this
        have hd_int_2 : Disjoint P_int P_p2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp2
          simp only [P_int, Finset.mem_insert, Finset.mem_singleton] at hp1
          split_ifs at hp1
          · rcases hp1 with h | h <;> have := (Prod.mk.inj h).1
            · exact (hne_p i).1 this
            · exact (hne_p i).2 this
          · rcases hp1 with h | h <;> have := (Prod.mk.inj h).2
            · exact (hne_p i).1 this
            · exact (hne_p i).2 this
        have hd_12 : Disjoint P_p1 P_p2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨i₂, _, h2'⟩ := Finset.mem_image.mp hp2
          split_ifs at h2'
          · exact hne12 (Prod.mk.inj h2').2.symm
          · exact hne12 (Prod.mk.inj h2').1.symm
        have hc1 : P_p1.card = j := by
          rw [← hportSet_card]
          apply Finset.card_image_of_injective
          intro i₁ i₂ h; split_ifs at h
          · exact hportT_inj (Prod.mk.inj h).1
          · exact hportT_inj (Prod.mk.inj h).2
        have hc2 : P_p2.card = j := by
          rw [← hportSet_card]
          apply Finset.card_image_of_injective
          intro i₁ i₂ h; split_ifs at h
          · exact hportT_inj (Prod.mk.inj h).1
          · exact hportT_inj (Prod.mk.inj h).2
        have hP_card : (P_int ∪ (P_p1 ∪ P_p2)).card = 2 + 2 * j := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_int_1, hd_int_2⟩),
              Finset.card_union_of_disjoint hd_12, Finset.card_pair (fun h => hne12 (Prod.mk.inj h).1), hc1, hc2]
          omega
        rw [← hP_card]
        apply hpair_to_edge
        intro p hp
        rcases Finset.mem_union.mp hp with hpI | hpP
        · simp only [P_int, Finset.mem_insert, Finset.mem_singleton] at hpI
          rcases hpI with rfl | rfl
          · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₁ (hBsub h1B)
            exact ⟨hBsub h1B, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₁, h1B, hz1, hz2⟩⟩, hz1, hz2⟩
          · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₂ (hBsub h2B)
            exact ⟨hBsub h2B, hBsub h2B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₂, h2B, hz1, hz2⟩⟩, hz1, hz2⟩
        · rcases Finset.mem_union.mp hpP with hp1 | hp2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp1
            by_cases hup : A.card = r + 1
            · simp only [hup, ↓reduceIte]
              have hiA : i ∈ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
              obtain ⟨z, hz, hz1, hz2⟩ := hupper_port_hasse A hA hup C₁ h1B hmin1 i hiA
              exact ⟨hportT_mem i, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inl ⟨hup, i, hiA, C₁, h1B, hz1, hz2⟩))⟩, hz1, hz2⟩
            · simp only [hup, ↓reduceIte]
              have hiA : i ∈ Finset.univ \ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
              obtain ⟨z, hz, hz1, hz2⟩ := hlower_port_hasse A hA hup C₁ h1B hmax1 i hiA
              exact ⟨hBsub h1B, hportT_mem i, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inr ⟨hup, i, hiA, C₁, h1B, hz1, hz2⟩))⟩, hz1, hz2⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
            by_cases hup : A.card = r + 1
            · simp only [hup, ↓reduceIte]
              have hiA : i ∈ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
              obtain ⟨z, hz, hz1, hz2⟩ := hupper_port_hasse A hA hup C₂ h2B hmin2 i hiA
              exact ⟨hportT_mem i, hBsub h2B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inl ⟨hup, i, hiA, C₂, h2B, hz1, hz2⟩))⟩, hz1, hz2⟩
            · simp only [hup, ↓reduceIte]
              have hiA : i ∈ Finset.univ \ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
              obtain ⟨z, hz, hz1, hz2⟩ := hlower_port_hasse A hA hup C₂ h2B hmax2 i hiA
              exact ⟨hBsub h2B, hportT_mem i, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inr ⟨hup, i, hiA, C₂, h2B, hz1, hz2⟩))⟩, hz1, hz2⟩
      · have hBc : (Block A).card = 3 := by
          rw [hBeq, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have hinS : A ∈ S := Finset.mem_filter.mpr ⟨hA4, hBc⟩
        simp only [hinS, ↓reduceIte]
        refine ⟨hBc, ?_⟩
        have h1B : C₁ ∈ Block A := by rw [hBeq]; simp
        have h2B : C₂ ∈ Block A := by rw [hBeq]; simp
        have h3B : C₃ ∈ Block A := by rw [hBeq]; simp
        have hmin1 : ∀ C' ∈ Block A, leT C' C₁ → C' = C₁ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with h | h | h
          · exact h
          · subst C'; exact hleT_anti C₂ (hBsub h2B) C₁ (hBsub h1B) hle hle12
          · subst C'; exact hleT_anti C₃ (hBsub h3B) C₁ (hBsub h1B) hle (hleT_trans C₁ (hBsub h1B) C₂ (hBsub h2B) C₃ (hBsub h3B) hle12 hle23)
        have hmax3 : ∀ C' ∈ Block A, leT C₃ C' → C' = C₃ := fun C' hC' hle => by
          rw [hBeq] at hC'; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with h | h | h
          · subst C'; exact hleT_anti C₁ (hBsub h1B) C₃ (hBsub h3B) (hleT_trans C₁ (hBsub h1B) C₂ (hBsub h2B) C₃ (hBsub h3B) hle12 hle23) hle
          · subst C'; exact hleT_anti C₂ (hBsub h2B) C₃ (hBsub h3B) hle23 hle
          · exact h
        have hcov12 : ∀ C' ∈ Types, leT C₁ C' → leT C' C₂ → C' = C₁ ∨ C' = C₂ := fun C' hC' hl1 hl2 => by
          have hC'B := hBlock_convex A hA C₁ h1B C₂ h2B C' hC' hl1 hl2
          rw [hBeq] at hC'B; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'B
          rcases hC'B with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · subst C'; exact absurd (hleT_anti C₂ (hBsub h2B) C₃ (hBsub h3B) hle23 hl2) h23
        have hcov23 : ∀ C' ∈ Types, leT C₂ C' → leT C' C₃ → C' = C₂ ∨ C' = C₃ := fun C' hC' hl1 hl2 => by
          have hC'B := hBlock_convex A hA C₂ h2B C₃ h3B C' hC' hl1 hl2
          rw [hBeq] at hC'B; simp only [Finset.mem_insert, Finset.mem_singleton] at hC'B
          rcases hC'B with h | h | h
          · subst C'; exact absurd (hleT_anti C₁ (hBsub h1B) C₂ (hBsub h2B) hle12 hl1) h12
          · exact Or.inl h
          · exact Or.inr h
        let P_5 : Finset (Finset (Fin d) × Finset (Fin d)) := {(C₁, C₁), (C₂, C₂), (C₃, C₃), (C₁, C₂), (C₂, C₃)}
        let P_p := portSet.image (fun i => if A.card = r + 1 then (portT i, C₁) else (C₃, portT i))
        have hne_p : ∀ i : Fin n, portT i ≠ C₁ ∧ portT i ≠ C₂ ∧ portT i ≠ C₃ := fun i =>
          ⟨fun h => Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h1B),
           fun h => Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h2B),
           fun h => Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h3B)⟩
        have hd_5p : Disjoint P_5 P_p := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp2
          simp only [P_5, Finset.mem_insert, Finset.mem_singleton] at hp1
          split_ifs at hp1
          · rcases hp1 with h | h | h | h | h <;> have := (Prod.mk.inj h).1
            · exact (hne_p i).1 this
            · exact (hne_p i).2.1 this
            · exact (hne_p i).2.2 this
            · exact (hne_p i).1 this
            · exact (hne_p i).2.1 this
          · rcases hp1 with h | h | h | h | h <;> have := (Prod.mk.inj h).2
            · exact (hne_p i).1 this
            · exact (hne_p i).2.1 this
            · exact (hne_p i).2.2 this
            · exact (hne_p i).2.1 this
            · exact (hne_p i).2.2 this
        have hP5_card : P_5.card = 5 := by
          dsimp only [P_5]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23, h12.symm]),
              Finset.card_insert_of_notMem (by simp [h13.symm, h23.symm]),
              Finset.card_pair (by intro h; exact h12 (Prod.mk.inj h).1)]
        have hPp_card : P_p.card = j := by
          rw [← hportSet_card]
          apply Finset.card_image_of_injective
          intro i₁ i₂ h; split_ifs at h
          · exact hportT_inj (Prod.mk.inj h).1
          · exact hportT_inj (Prod.mk.inj h).2
        have hP_card : (P_5 ∪ P_p).card = 5 + j := by
          rw [Finset.card_union_of_disjoint hd_5p, hP5_card, hPp_card]
        rw [← hP_card]
        apply hpair_to_edge
        intro p hp
        rcases Finset.mem_union.mp hp with hp5 | hpP
        · simp only [P_5, Finset.mem_insert, Finset.mem_singleton] at hp5
          rcases hp5 with rfl | rfl | rfl | rfl | rfl
          · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₁ (hBsub h1B)
            exact ⟨hBsub h1B, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₁, h1B, hz1, hz2⟩⟩, hz1, hz2⟩
          · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₂ (hBsub h2B)
            exact ⟨hBsub h2B, hBsub h2B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₂, h2B, hz1, hz2⟩⟩, hz1, hz2⟩
          · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₃ (hBsub h3B)
            exact ⟨hBsub h3B, hBsub h3B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₃, h3B, hz1, hz2⟩⟩, hz1, hz2⟩
          · obtain ⟨z, hz, hz1, hz2⟩ := hhasse_edge C₁ (hBsub h1B) C₂ (hBsub h2B) h12 hle12 hcov12
            exact ⟨hBsub h1B, hBsub h2B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inl ⟨C₁, h1B, C₂, h2B, h12, hz1, hz2⟩)⟩, hz1, hz2⟩
          · obtain ⟨z, hz, hz1, hz2⟩ := hhasse_edge C₂ (hBsub h2B) C₃ (hBsub h3B) h23 hle23 hcov23
            exact ⟨hBsub h2B, hBsub h3B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inl ⟨C₂, h2B, C₃, h3B, h23, hz1, hz2⟩)⟩, hz1, hz2⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpP
          by_cases hup : A.card = r + 1
          · simp only [hup, ↓reduceIte]
            have hiA : i ∈ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
            obtain ⟨z, hz, hz1, hz2⟩ := hupper_port_hasse A hA hup C₁ h1B hmin1 i hiA
            exact ⟨hportT_mem i, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inl ⟨hup, i, hiA, C₁, h1B, hz1, hz2⟩))⟩, hz1, hz2⟩
          · simp only [hup, ↓reduceIte]
            have hiA : i ∈ Finset.univ \ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
            obtain ⟨z, hz, hz1, hz2⟩ := hlower_port_hasse A hA hup C₃ h3B hmax3 i hiA
            exact ⟨hBsub h3B, hportT_mem i, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inr ⟨hup, i, hiA, C₃, h3B, hz1, hz2⟩))⟩, hz1, hz2⟩
    · have hnotS : A ∉ S := fun hm => hA4 (hS_sub hm)
      simp only [hA4, hnotS, ↓reduceIte] at hcard_id ⊢
      obtain ⟨C₁, hBeq⟩ := poset_ideals_eq_two (Block A) leT
        (fun C₁ h1 C₂ h2 C₃ h3 => hleT_trans C₁ (hBsub h1) C₂ (hBsub h2) C₃ (hBsub h3))
        (fun C₁ h1 C₂ h2 => hleT_anti C₁ (hBsub h1) C₂ (hBsub h2)) hcard_id
      have hBc : (Block A).card = 1 := by rw [hBeq, Finset.card_singleton]
      refine ⟨hBc, ?_⟩
      have h1B : C₁ ∈ Block A := by rw [hBeq]; simp
      have hmin1 : ∀ C' ∈ Block A, leT C' C₁ → C' = C₁ := fun C' hC' _ => by rw [hBeq] at hC'; exact Finset.mem_singleton.mp hC'
      have hmax1 : ∀ C' ∈ Block A, leT C₁ C' → C' = C₁ := fun C' hC' _ => by rw [hBeq] at hC'; exact Finset.mem_singleton.mp hC'
      let P_p := portSet.image (fun i => if A.card = r + 1 then (portT i, C₁) else (C₁, portT i))
      have hne_p : ∀ i : Fin n, portT i ≠ C₁ := fun i h =>
        Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ h1B)
      have hnot_in : (C₁, C₁) ∉ P_p := by
        intro hm; obtain ⟨i, _, h⟩ := Finset.mem_image.mp hm
        split_ifs at h
        · exact hne_p i (Prod.mk.inj h).1
        · exact hne_p i (Prod.mk.inj h).2
      have hPp_card : P_p.card = j := by
        rw [← hportSet_card]
        apply Finset.card_image_of_injective
        intro i₁ i₂ h; split_ifs at h
        · exact hportT_inj (Prod.mk.inj h).1
        · exact hportT_inj (Prod.mk.inj h).2
      have hP_card : (insert (C₁, C₁) P_p).card = 1 + j := by
        rw [Finset.card_insert_of_notMem hnot_in, hPp_card]; omega
      rw [← hP_card]
      apply hpair_to_edge
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · obtain ⟨z, hz, hz1, hz2⟩ := htype_internal_edge C₁ (hBsub h1B)
        exact ⟨hBsub h1B, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inl ⟨C₁, h1B, hz1, hz2⟩⟩, hz1, hz2⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpP
        by_cases hup : A.card = r + 1
        · simp only [hup, ↓reduceIte]
          have hiA : i ∈ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
          obtain ⟨z, hz, hz1, hz2⟩ := hupper_port_hasse A hA hup C₁ h1B hmin1 i hiA
          exact ⟨hportT_mem i, hBsub h1B, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inl ⟨hup, i, hiA, C₁, h1B, hz1, hz2⟩))⟩, hz1, hz2⟩
        · simp only [hup, ↓reduceIte]
          have hiA : i ∈ Finset.univ \ A := by dsimp only [portSet] at hi; simp only [hup, ↓reduceIte] at hi; exact hi
          obtain ⟨z, hz, hz1, hz2⟩ := hlower_port_hasse A hA hup C₁ h1B hmax1 i hiA
          exact ⟨hBsub h1B, hportT_mem i, z, Finset.mem_filter.mpr ⟨hz, Or.inr (Or.inr (Or.inr ⟨hup, i, hiA, C₁, h1B, hz1, hz2⟩))⟩, hz1, hz2⟩
  refine ⟨S, hS_sub, ?_, ?_⟩
  · have hT_ge : n + boundary.card + four.card + S.card ≤ Types.card := by
      let AllBlocks := boundary.biUnion Block
      have hdisj_PB : Disjoint PortTypes AllBlocks := by
        rw [Finset.disjoint_biUnion_right]
        intro A hA; exact (hBlock_disj_ports A hA).symm
      have hsub_T : PortTypes ∪ AllBlocks ⊆ Types := by
        refine Finset.union_subset ?_ ?_
        · intro C hC; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact hportT_mem i
        · rw [Finset.biUnion_subset]; intro A _; dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hPT_card : PortTypes.card = n := by
        rw [Finset.card_image_of_injective _ hportT_inj, Finset.card_univ, Fintype.card_fin]
      have hAB_card : AllBlocks.card = boundary.sum (fun A => (Block A).card) := by
        rw [Finset.card_biUnion]
        intro A₁ h1 A₂ h2 hne; exact hBlock_disj A₁ h1 A₂ h2 hne
      have hsum_B : boundary.sum (fun A => (Block A).card) = boundary.card + four.card + S.card := by
        have h1 : boundary.sum (fun A => (Block A).card) =
            boundary.sum (fun A => 1 + (if A ∈ four then 1 else 0) + (if A ∈ S then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun A hA => ?_)
          rw [(hBlock_shape A hA).1]
          by_cases h4 : A ∈ four
          · by_cases hS : A ∈ S <;> simp [h4, hS]
          · have hS : A ∉ S := fun hm => h4 (hS_sub hm)
            simp [h4, hS]
        rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.card_filter, ← Finset.card_filter,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hfour, Finset.inter_eq_right.mpr (hS_sub.trans hfour)]
      calc n + boundary.card + four.card + S.card
          = PortTypes.card + AllBlocks.card := by rw [hPT_card, hAB_card, hsum_B]; omega
        _ = (PortTypes ∪ AllBlocks).card := (Finset.card_union_of_disjoint hdisj_PB).symm
        _ ≤ Types.card := Finset.card_le_card hsub_T
    have hd_ge : 2 * Types.card ≤ d := by
      have hbi : (Types.biUnion id).card = Types.sum Finset.card :=
        Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => hTypes_disj C₁ h1 C₂ h2 hne)
      have hsum_ge : 2 * Types.card ≤ Types.sum Finset.card := by
        calc 2 * Types.card = Types.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ Types.sum Finset.card := Finset.sum_le_sum (fun C hC => htype_card_ge2 C hC)
      have hle_d : (Types.biUnion id).card ≤ d := by
        calc (Types.biUnion id).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = d := Fintype.card_fin d
      omega
    omega
  · let E_ports : Finset (Fin d × Fin d) := edges'.filter (fun z => ∃ i : Fin n, z.1 ∈ portT i ∧ z.2 ∈ portT i)
    have hEp_card : n ≤ E_ports.card := by
      let f : Fin n → Fin d × Fin d := fun i => Classical.choose (htype_internal_edge (portT i) (hportT_mem i))
      have hf_mem : ∀ i : Fin n, f i ∈ E_ports := fun i => by
        have hs := Classical.choose_spec (htype_internal_edge (portT i) (hportT_mem i))
        exact Finset.mem_filter.mpr ⟨hs.1, i, hs.2.1, hs.2.2⟩
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        have hs1 : (f i₁).1 ∈ portT i₁ := (Classical.choose_spec (htype_internal_edge (portT i₁) (hportT_mem i₁))).2.1
        have hs2 : (f i₂).1 ∈ portT i₂ := (Classical.choose_spec (htype_internal_edge (portT i₂) (hportT_mem i₂))).2.1
        rw [heq] at hs1
        by_contra hne
        exact Finset.disjoint_left.mp (hTypes_disj _ (hportT_mem i₁) _ (hportT_mem i₂) (fun h => hne (hportT_inj h))) hs1 hs2
      calc n = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ E_ports.card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hf_mem i))
    have hE_disj_pb : ∀ A ∈ boundary, Disjoint E_ports (E_blk A) := by
      intro A hA
      rw [Finset.disjoint_left]
      intro z hzP hzB
      obtain ⟨_, i, hz1, hz2⟩ := Finset.mem_filter.mp hzP
      have hBsub : Block A ⊆ Types := by dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hne_p : ∀ C ∈ Block A, portT i ≠ C := fun C hCB h =>
        Finset.disjoint_right.mp (hBlock_disj_ports A hA) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (h ▸ hCB)
      rcases (Finset.mem_filter.mp hzB).2 with ⟨C, hCB, hc1, _⟩ | ⟨C₁, hCB, _, _, _, hc1, _⟩ | ⟨_, _, _, C, hCB, _, hc2⟩ | ⟨_, _, _, C, hCB, hc1, _⟩
      · exact Finset.disjoint_left.mp (hTypes_disj _ (hportT_mem i) C (hBsub hCB) (hne_p C hCB)) hz1 hc1
      · exact Finset.disjoint_left.mp (hTypes_disj _ (hportT_mem i) C₁ (hBsub hCB) (hne_p C₁ hCB)) hz1 hc1
      · exact Finset.disjoint_left.mp (hTypes_disj _ (hportT_mem i) C (hBsub hCB) (hne_p C hCB)) hz2 hc2
      · exact Finset.disjoint_left.mp (hTypes_disj _ (hportT_mem i) C (hBsub hCB) (hne_p C hCB)) hz1 hc1
    have hE_disj_bb : ∀ A₁ ∈ boundary, ∀ A₂ ∈ boundary, A₁ ≠ A₂ → Disjoint (E_blk A₁) (E_blk A₂) := by
      intro A₁ h1 A₂ h2 hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hBsub1 : Block A₁ ⊆ Types := by dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hBsub2 : Block A₂ ⊆ Types := by dsimp only [Block]; split_ifs <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hdisj_b := hBlock_disj A₁ h1 A₂ h2 hne
      have hdisj_C : ∀ C₁ ∈ Block A₁, ∀ C₂ ∈ Block A₂, Disjoint C₁ C₂ := fun C₁ hc1 C₂ hc2 =>
        hTypes_disj C₁ (hBsub1 hc1) C₂ (hBsub2 hc2) (fun h => Finset.disjoint_left.mp hdisj_b hc1 (h ▸ hc2))
      have hdisj_p1 : ∀ i : Fin n, ∀ C ∈ Block A₁, Disjoint (portT i) C := fun i C hC =>
        hTypes_disj _ (hportT_mem i) C (hBsub1 hC) (fun h =>
          Finset.disjoint_right.mp (hBlock_disj_ports A₁ h1) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (by dsimp only at h; change bipCls edges' left' w (v i) ∈ Block A₁; rw [h]; exact hC))
      have hdisj_p2 : ∀ i : Fin n, ∀ C ∈ Block A₂, Disjoint (portT i) C := fun i C hC =>
        hTypes_disj _ (hportT_mem i) C (hBsub2 hC) (fun h =>
          Finset.disjoint_right.mp (hBlock_disj_ports A₂ h2) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (by dsimp only at h; change bipCls edges' left' w (v i) ∈ Block A₂; rw [h]; exact hC))
      have h1' := (Finset.mem_filter.mp hz1).2
      have h2' := (Finset.mem_filter.mp hz2).2
      rcases h1' with ⟨C₁, hc1, hza, hzb⟩ | ⟨C₁, hc1, C₂, hc2, _, hza, hzb⟩ | ⟨_, i₁, _, C₁, hc1, hza, hzb⟩ | ⟨_, i₁, _, C₁, hc1, hza, hzb⟩ <;>
      rcases h2' with ⟨D₁, hd1, hza', hzb'⟩ | ⟨D₁, hd1, D₂, hd2, _, hza', hzb'⟩ | ⟨_, i₂, _, D₁, hd1, hza', hzb'⟩ | ⟨_, i₂, _, D₁, hd1, hza', hzb'⟩
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hzb hzb'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₂ hc2 D₁ hd1) hzb hzb'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hzb hzb'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₂ hd2) hzb hzb'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hzb hzb'
      · exact Finset.disjoint_left.mp (hdisj_p2 i₁ D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
      · exact Finset.disjoint_left.mp (hdisj_p1 i₂ C₁ hc1) hza' hza
      · exact Finset.disjoint_left.mp (hdisj_C C₁ hc1 D₁ hd1) hza hza'
    have hsub_E : E_ports ∪ boundary.biUnion E_blk ⊆ edges' := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      rw [Finset.biUnion_subset]
      intro A _; exact Finset.filter_subset _ _
    have hdisj_pb_all : Disjoint E_ports (boundary.biUnion E_blk) := by
      rw [Finset.disjoint_biUnion_right]; exact hE_disj_pb
    have hcard_union : (E_ports ∪ boundary.biUnion E_blk).card = E_ports.card + boundary.sum (fun A => (E_blk A).card) := by
      rw [Finset.card_union_of_disjoint hdisj_pb_all,
          Finset.card_biUnion (fun A₁ h1 A₂ h2 hne => hE_disj_bb A₁ h1 A₂ h2 hne)]
    have hsum_E : boundary.sum (fun A =>
        let j := if A.card = r + 1 then A.card else n - A.card
        if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤
        boundary.sum (fun A => (E_blk A).card) :=
      Finset.sum_le_sum (fun A hA => (hBlock_shape A hA).2)
    have hle_e := Finset.card_le_card hsub_E
    rw [hcard_union] at hle_e
    omega

open Classical in
lemma forward_bound
    (n r k e : ℕ) (a : Fin n → ℕ) (hr0 : 0 < r) (hrn : r < n) (_ha : ∀ i, 0 < a i)
    (four : Finset (Finset (Fin n)))
    (hfour : four ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r))
    (m : Finset (Fin n) → ℕ)
    (hm_pos : ∀ X, 0 < m X)
    (hm_r : ∀ X : Finset (Fin n), X.card = r → m X = 1)
    (hm_b : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r),
      m A = if A ∈ four then 4 else 2)
    (d : ℕ) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (v : Fin n → Fin d) (w : Fin d → ℕ)
    (hd : d ≤ k) (he : edges.card ≤ e)
    (hbip : ∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left)
    (_hvinj : Function.Injective v)
    (_hwv : ∀ i, w (v i) = a i)
    (hw : ∀ j, 0 < w j)
    (hm_eq : ∀ X : Finset (Fin n),
      let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
        ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X) :
    let boundary := (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)
    ∃ S : Finset (Finset (Fin n)), S ⊆ four ∧
      2 * (n + boundary.card + four.card + S.card) ≤ k ∧
      n + boundary.sum (fun A =>
        let j := if A.card = r + 1 then A.card else n - A.card
        if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e := by
  have hm_eq_bip : ∀ X : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
        hitBip edges T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
        ∀ V, hitBip edges V → T.sum w ≤ V.sum w)).card = m X := fun X => by
    rw [← hm_eq X]; congr 1; exact filter_univ_congr_pred (fun _ => Iff.rfl)
  have hsame := ports_same_shore n r hr0 hrn four m hm_pos hm_r hm_b d edges left v w hbip hm_eq_bip
  have h0_lt_n : 0 < n := by omega
  by_cases h0L : v ⟨0, h0_lt_n⟩ ∈ left
  · let left' : Finset (Fin d) := Finset.univ \ left
    let edges' : Finset (Fin d × Fin d) := edges.image Prod.swap
    have hhit_eq : ∀ T : Finset (Fin d), hitBip edges' T ↔ hitBip edges T := by
      intro T
      constructor
      · intro h z hz
        exact (h (Prod.swap z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)).symm
      · intro h z hz
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
        exact (h z' hz').symm
    refine forward_bound_right n r k e hr0 hrn four hfour m hm_pos hm_r hm_b d edges' left' v w hd ?_ ?_ hw ?_ ?_
    · rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact he
    · intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      have hb := hbip (x, y) hxy
      simp [left', hb.1, hb.2]
    · intro i
      have hiL : v i ∈ left := (hsame i ⟨0, h0_lt_n⟩).mpr h0L
      simp [left', hiL]
    · intro X
      rw [← hm_eq_bip X]
      congr 1
      exact filter_univ_congr_pred (fun T =>
        and_congr (hhit_eq T) (and_congr_right fun _ => forall_congr' fun V => imp_congr_left (hhit_eq V)))
  · refine forward_bound_right n r k e hr0 hrn four hfour m hm_pos hm_r hm_b d edges left v w hd he hbip hw ?_ hm_eq_bip
    intro i hiL
    exact h0L ((hsame i ⟨0, h0_lt_n⟩).mp hiL)

end BirkhoffLower

section ConstructUpper

lemma card_fin3_chain :
    (Finset.univ.filter (fun g : Fin 3 → Bool => (g 1 = true → g 0 = true) ∧ (g 2 = true → g 1 = true))).card = 4 := by
  decide

open Classical in
lemma backward_construct
    (n r k e : ℕ) (a : Fin n → ℕ) (_hr0 : 0 < r) (_hrn : r < n) (ha : ∀ i, 0 < a i)
    (four S : Finset (Finset (Fin n)))
    (hfour : four ⊆ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r))
    (hS : S ⊆ four)
    (hk : 2 * (n + ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)).card + four.card + S.card) ≤ k)
    (he : n + ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)).sum (fun A =>
      let j := if A.card = r + 1 then A.card else n - A.card
      if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e) :
    let boundary := (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r + 1 ∨ A.card + 1 = r)
    ∃ m : Finset (Fin n) → ℕ, (∀ X, 0 < m X) ∧ (∀ X : Finset (Fin n), X.card = r → m X = 1) ∧
      (∀ A ∈ boundary, m A = if A ∈ four then 4 else 2) ∧
      ∃ (d : ℕ) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (v : Fin n → Fin d) (w : Fin d → ℕ),
        d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
        Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
        ∀ X : Finset (Fin n),
          let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
          ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
            ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X := by
  intro boundary
  let Bnd := {A : Finset (Fin n) // A ∈ boundary}
  let sz : Finset (Fin n) → ℕ := fun A => if A ∈ S then 3 else if A ∈ four then 2 else 1
  let Node := Fin n ⊕ (Σ A : Bnd, Fin (sz A.1))
  let Vert := Node × Bool
  let d : ℕ := Fintype.card Vert
  have hNode_card : Fintype.card Node = n + boundary.card + four.card + S.card := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hsig : (Finset.univ : Finset Bnd).sum (fun A => Fintype.card (Fin (sz A.1))) =
        boundary.sum sz := by
      simp_rw [Fintype.card_fin]
      rw [← Finset.sum_coe_sort boundary sz]
    rw [hsig]
    have hsum : boundary.sum sz = boundary.card + four.card + S.card := by
      have h1 : boundary.sum sz =
          boundary.sum (fun A => 1 + (if A ∈ four then 1 else 0) + (if A ∈ S then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun A _ => ?_)
        dsimp only [sz]
        by_cases h4 : A ∈ four
        · by_cases hSin : A ∈ S <;> simp [h4, hSin]
        · have hSin : A ∉ S := fun hm => h4 (hS hm)
          simp [h4, hSin]
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          ← Finset.card_filter, ← Finset.card_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hfour, Finset.inter_eq_right.mpr (hS.trans hfour)]
    rw [hsum]; omega
  have hd_val : d = 2 * (n + boundary.card + four.card + S.card) := by
    dsimp only [d, Vert]
    rw [Fintype.card_prod, Fintype.card_bool, hNode_card, mul_comm]
  let eV : Fin d ≃ Vert := (Fintype.equivFinOfCardEq rfl).symm
  let wN : Node → ℕ
    | Sum.inl i => a i
    | Sum.inr _ => 1
  let wV : Vert → ℕ := fun p => wN p.1
  have hwN_pos : ∀ τ : Node, 0 < wN τ := fun τ => by
    cases τ with
    | inl i => exact ha i
    | inr _ => exact Nat.one_pos
  let crossBlk : Bnd → Node → Node → Prop := fun A τ₁ τ₂ =>
    (A.1.card = r + 1 ∧
      ((∃ hAS : A.1 ∈ S,
        ((∃ i ∈ A.1, τ₁ = Sum.inl i ∧ τ₂ = Sum.inr ⟨A, ⟨0, by dsimp [sz]; simp [hAS]⟩⟩) ∨
         (τ₁ = Sum.inr ⟨A, ⟨0, by dsimp [sz]; simp [hAS]⟩⟩ ∧ τ₂ = Sum.inr ⟨A, ⟨1, by dsimp [sz]; simp [hAS]⟩⟩) ∨
         (τ₁ = Sum.inr ⟨A, ⟨1, by dsimp [sz]; simp [hAS]⟩⟩ ∧ τ₂ = Sum.inr ⟨A, ⟨2, by dsimp [sz]; simp [hAS]⟩⟩))) ∨
       (A.1 ∉ S ∧ ∃ i ∈ A.1, ∃ idx : Fin (sz A.1), τ₁ = Sum.inl i ∧ τ₂ = Sum.inr ⟨A, idx⟩))) ∨
    (A.1.card ≠ r + 1 ∧
      ((∃ hAS : A.1 ∈ S,
        ((τ₁ = Sum.inr ⟨A, ⟨0, by dsimp [sz]; simp [hAS]⟩⟩ ∧ τ₂ = Sum.inr ⟨A, ⟨1, by dsimp [sz]; simp [hAS]⟩⟩) ∨
         (τ₁ = Sum.inr ⟨A, ⟨1, by dsimp [sz]; simp [hAS]⟩⟩ ∧ τ₂ = Sum.inr ⟨A, ⟨2, by dsimp [sz]; simp [hAS]⟩⟩) ∨
         (∃ i ∈ (Finset.univ \ A.1 : Finset (Fin n)), τ₁ = Sum.inr ⟨A, ⟨2, by dsimp [sz]; simp [hAS]⟩⟩ ∧ τ₂ = Sum.inl i))) ∨
       (A.1 ∉ S ∧ ∃ i ∈ (Finset.univ \ A.1 : Finset (Fin n)), ∃ idx : Fin (sz A.1), τ₁ = Sum.inr ⟨A, idx⟩ ∧ τ₂ = Sum.inl i)))
  let crossRel : Node → Node → Prop := fun τ₁ τ₂ => ∃ A : Bnd, crossBlk A τ₁ τ₂
  let edgeRel : Node → Node → Prop := fun τ₁ τ₂ => τ₁ = τ₂ ∨ crossRel τ₁ τ₂
  let edgesV : Finset (Vert × Vert) :=
    (Finset.univ.filter (fun p : Node × Node => edgeRel p.1 p.2)).image (fun p => ((p.1, false), (p.2, true)))
  let leftV : Finset Vert := Finset.univ.filter (fun p => p.2 = false)
  let edges : Finset (Fin d × Fin d) := edgesV.image (fun z => (eV.symm z.1, eV.symm z.2))
  let left : Finset (Fin d) := leftV.image eV.symm
  let v : Fin n → Fin d := fun i => eV.symm (Sum.inl i, true)
  let w : Fin d → ℕ := fun j => wV (eV j)
  have hedges_card_eq : edges.card = (Finset.univ.filter (fun p : Node × Node => edgeRel p.1 p.2)).card := by
    have h1 : edges.card = edgesV.card :=
      Finset.card_image_of_injective _ (fun z₁ z₂ h => by
        have h' := Prod.mk.inj h
        exact Prod.ext (eV.symm.injective h'.1) (eV.symm.injective h'.2))
    have h2 : edgesV.card = (Finset.univ.filter (fun p : Node × Node => edgeRel p.1 p.2)).card :=
      Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        have h' := Prod.mk.inj h
        exact Prod.ext (Prod.mk.inj h'.1).1 (Prod.mk.inj h'.2).1)
    exact h1.trans h2
  have hedges_le : edges.card ≤ e := by
    rw [hedges_card_eq]
    let E_p : Finset (Node × Node) := Finset.univ.image (fun i : Fin n => (Sum.inl i, Sum.inl i))
    let E_blk : Bnd → Finset (Node × Node) := fun A =>
      (Finset.univ : Finset (Fin (sz A.1))).image (fun idx : Fin (sz A.1) => ((Sum.inr ⟨A, idx⟩, Sum.inr ⟨A, idx⟩) : Node × Node)) ∪
      Finset.univ.filter (fun p : Node × Node => crossBlk A p.1 p.2)
    have hsub : Finset.univ.filter (fun p : Node × Node => edgeRel p.1 p.2) ⊆ E_p ∪ Finset.univ.biUnion E_blk := by
      intro p hp
      obtain ⟨τ₁, τ₂⟩ := p
      have hrel : τ₁ = τ₂ ∨ crossRel τ₁ τ₂ := (Finset.mem_filter.mp hp).2
      clear hp
      rcases hrel with rfl | ⟨A, hcb⟩
      · cases τ₁ with
        | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | inr q =>
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ _,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩)⟩)
    have hEp_le : E_p.card ≤ n := by
      calc E_p.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    have hEblk_le : ∀ A : Bnd, (E_blk A).card ≤
        let j := if A.1.card = r + 1 then A.1.card else n - A.1.card
        if A.1 ∈ S then 5 + j else if A.1 ∈ four then 2 + 2 * j else 1 + j := by
      intro A
      dsimp only [E_blk]
      have h1 : ((Finset.univ : Finset (Fin (sz A.1))).image (fun idx : Fin (sz A.1) => ((Sum.inr ⟨A, idx⟩, Sum.inr ⟨A, idx⟩) : Node × Node))).card ≤ sz A.1 := by
        calc _ ≤ (Finset.univ : Finset (Fin (sz A.1))).card := Finset.card_image_le
          _ = sz A.1 := Fintype.card_fin _
      let j := if A.1.card = r + 1 then A.1.card else n - A.1.card
      let PS : Finset (Fin n) := if A.1.card = r + 1 then A.1 else Finset.univ \ A.1
      have hPS_card : PS.card = j := by
        dsimp only [PS, j]; split_ifs
        · rfl
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      by_cases hAS : A.1 ∈ S
      · have hsz3 : sz A.1 = 3 := by dsimp [sz]; simp [hAS]
        simp only [hAS, ↓reduceIte]
        have hcross_le : (Finset.univ.filter (fun p : Node × Node => crossBlk A p.1 p.2)).card ≤ 2 + j := by
          let e01 : Node × Node := (Sum.inr ⟨A, ⟨0, by omega⟩⟩, Sum.inr ⟨A, ⟨1, by omega⟩⟩)
          let e12 : Node × Node := (Sum.inr ⟨A, ⟨1, by omega⟩⟩, Sum.inr ⟨A, ⟨2, by omega⟩⟩)
          let Ep : Finset (Node × Node) := PS.image (fun i => if A.1.card = r + 1 then ((Sum.inl i, Sum.inr ⟨A, ⟨0, by omega⟩⟩) : Node × Node) else ((Sum.inr ⟨A, ⟨2, by omega⟩⟩, Sum.inl i) : Node × Node))
          have hsubC : Finset.univ.filter (fun p : Node × Node => crossBlk A p.1 p.2) ⊆ insert e01 (insert e12 Ep) := by
            intro ⟨p1, p2⟩ hp
            have h := (Finset.mem_filter.mp hp).2
            rcases h with ⟨hup, ⟨_, ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hnot, _⟩⟩ |
              ⟨hlo, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩⟩ | ⟨hnot, _⟩⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨i, by dsimp [PS]; simp [hup, hi], by simp [hup]⟩))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact absurd hAS hnot
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨i, by dsimp [PS]; simp [hlo, hi], by simp [hlo]⟩))
            · exact absurd hAS hnot
          calc _ ≤ (insert e01 (insert e12 Ep)).card := Finset.card_le_card hsubC
            _ ≤ (insert e12 Ep).card + 1 := Finset.card_insert_le _ _
            _ ≤ (Ep.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ (PS.card + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
            _ = 2 + j := by rw [hPS_card]; omega
        have hfin : sz A.1 + (2 + j) ≤ 5 + j := by rw [hsz3]; omega
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add h1 hcross_le) hfin)
      · simp only [hAS, ↓reduceIte]
        have hcross_le : (Finset.univ.filter (fun p : Node × Node => crossBlk A p.1 p.2)).card ≤ sz A.1 * j := by
          let Ep : Finset (Node × Node) := (PS ×ˢ (Finset.univ : Finset (Fin (sz A.1)))).image (fun q =>
            if A.1.card = r + 1 then ((Sum.inl q.1, Sum.inr ⟨A, q.2⟩) : Node × Node) else ((Sum.inr ⟨A, q.2⟩, Sum.inl q.1) : Node × Node))
          have hsubC : Finset.univ.filter (fun p : Node × Node => crossBlk A p.1 p.2) ⊆ Ep := by
            intro ⟨p1, p2⟩ hp
            have h := (Finset.mem_filter.mp hp).2
            rcases h with ⟨hup, ⟨hS', _⟩ | ⟨_, i, hi, idx, rfl, rfl⟩⟩ | ⟨hlo, ⟨hS', _⟩ | ⟨_, i, hi, idx, rfl, rfl⟩⟩
            · exact absurd hS' hAS
            · exact Finset.mem_image.mpr ⟨(i, idx), Finset.mem_product.mpr ⟨by dsimp [PS]; simp [hup, hi], Finset.mem_univ _⟩, by simp [hup]⟩
            · exact absurd hS' hAS
            · exact Finset.mem_image.mpr ⟨(i, idx), Finset.mem_product.mpr ⟨by dsimp [PS]; simp [hlo, hi], Finset.mem_univ _⟩, by simp [hlo]⟩
          calc _ ≤ Ep.card := Finset.card_le_card hsubC
            _ ≤ (PS ×ˢ (Finset.univ : Finset (Fin (sz A.1)))).card := Finset.card_image_le
            _ = j * sz A.1 := by rw [Finset.card_product, hPS_card, Finset.card_univ, Fintype.card_fin]
            _ = sz A.1 * j := mul_comm _ _
        have hfin : sz A.1 + sz A.1 * j ≤ if A.1 ∈ four then 2 + 2 * j else 1 + j := by
          dsimp only [sz]; simp only [hAS, ↓reduceIte]
          by_cases h4 : A.1 ∈ four <;> simp [h4]
        exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add h1 hcross_le) hfin)
    have htot_le : (Finset.univ.filter (fun p : Node × Node => edgeRel p.1 p.2)).card ≤
        n + boundary.sum (fun A =>
          let j := if A.card = r + 1 then A.card else n - A.card
          if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) := by
      calc _ ≤ (E_p ∪ Finset.univ.biUnion E_blk).card := Finset.card_le_card hsub
        _ ≤ E_p.card + (Finset.univ.biUnion E_blk).card := Finset.card_union_le _ _
        _ ≤ n + (Finset.univ : Finset Bnd).sum (fun A => (E_blk A).card) :=
          Nat.add_le_add hEp_le Finset.card_biUnion_le
        _ ≤ n + (Finset.univ : Finset Bnd).sum (fun A =>
            let j := if A.1.card = r + 1 then A.1.card else n - A.1.card
            if A.1 ∈ S then 5 + j else if A.1 ∈ four then 2 + 2 * j else 1 + j) :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun A _ => hEblk_le A)) n
        _ = n + boundary.sum (fun A =>
            let j := if A.card = r + 1 then A.card else n - A.card
            if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) := by
          congr 1; rw [← Finset.sum_coe_sort boundary]
    exact le_trans htot_le he
  let hitV : Finset Vert → Prop := fun T =>
    ∀ τ₁ τ₂ : Node, edgeRel τ₁ τ₂ → (τ₁, false) ∈ T ∨ (τ₂, true) ∈ T
  have hhit_iff_V : ∀ T : Finset (Fin d),
      (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ↔ hitV (T.image eV) := by
    intro T
    constructor
    · intro h τ₁ τ₂ hrel
      have hm : (eV.symm (τ₁, false), eV.symm (τ₂, true)) ∈ edges :=
        Finset.mem_image.mpr ⟨((τ₁, false), (τ₂, true)),
          Finset.mem_image.mpr ⟨(τ₁, τ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩, rfl⟩
      rcases h _ hm with h1 | h2
      · exact Or.inl (Finset.mem_image.mpr ⟨_, h1, eV.apply_symm_apply _⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨_, h2, eV.apply_symm_apply _⟩)
    · intro h z hz
      obtain ⟨zV, hzV, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨τ₁, τ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hzV
      rcases h τ₁ τ₂ (Finset.mem_filter.mp hp).2 with h1 | h2
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1
        exact Or.inl (by rw [← hjeq, eV.symm_apply_apply]; exact hj)
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h2
        exact Or.inr (by rw [← hjeq, eV.symm_apply_apply]; exact hj)
  have hsum_V : ∀ T : Finset (Fin d), T.sum w = (T.image eV).sum wV := by
    intro T; rw [Finset.sum_image (fun _ _ _ _ h => eV.injective h)]
  let optW : ℕ := (Finset.univ : Finset Node).sum wN
  have hhitV_ge : ∀ T : Finset Vert, hitV T → optW ≤ T.sum wV := by
    intro T hT
    have hsplit : T.sum wV = (Finset.univ : Finset Node).sum (fun τ =>
        (if (τ, false) ∈ T then wN τ else 0) + (if (τ, true) ∈ T then wN τ else 0)) := by
      have h1 : T.sum wV = (Finset.univ : Finset Vert).sum (fun p => if p ∈ T then wV p else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun τ _ => by rw [Fintype.sum_bool]; dsimp [wV]; ring)
    rw [hsplit]
    refine Finset.sum_le_sum (fun τ _ => ?_)
    change wN τ ≤ (if (τ, false) ∈ T then wN τ else 0) + (if (τ, true) ∈ T then wN τ else 0)
    rcases hT τ τ (Or.inl rfl) with h1 | h2
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  let coverOf : (Node → Bool) → Finset Vert := fun f =>
    Finset.univ.filter (fun p => if p.2 = false then f p.1 = true else f p.1 = false)
  let validF : (Node → Bool) → Prop := fun f =>
    ∀ τ₁ τ₂ : Node, crossRel τ₁ τ₂ → f τ₂ = true → f τ₁ = true
  have hcoverOf_opt : ∀ f : Node → Bool, validF f →
      hitV (coverOf f) ∧ (coverOf f).sum wV = optW := by
    intro f hf
    constructor
    · intro τ₁ τ₂ hrel
      rcases hrel with rfl | hcr
      · cases h : f τ₁
        · exact Or.inr (by simp [coverOf, h])
        · exact Or.inl (by simp [coverOf, h])
      · cases h2 : f τ₂
        · exact Or.inr (by simp [coverOf, h2])
        · exact Or.inl (by simp [coverOf, hf τ₁ τ₂ hcr h2])
    · have h1 : (coverOf f).sum wV = (Finset.univ : Finset Vert).sum (fun p => if p ∈ coverOf f then wV p else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Fintype.sum_bool]
      cases h : f τ <;> simp [coverOf, wV, h]
  have hminV_iff : ∀ T : Finset Vert, (hitV T ∧ ∀ V : Finset Vert, hitV V → T.sum wV ≤ V.sum wV) ↔
      ∃ f : Node → Bool, validF f ∧ T = coverOf f := by
    intro T
    have hex_valid : validF (fun _ => true) := fun _ _ _ _ => rfl
    constructor
    · rintro ⟨hT, hmin⟩
      have hTopt : T.sum wV = optW := le_antisymm
        (le_trans (hmin (coverOf (fun _ => true)) (hcoverOf_opt _ hex_valid).1) (le_of_eq (hcoverOf_opt _ hex_valid).2))
        (hhitV_ge T hT)
      have hsplit : T.sum wV = (Finset.univ : Finset Node).sum (fun τ =>
          (if (τ, false) ∈ T then wN τ else 0) + (if (τ, true) ∈ T then wN τ else 0)) := by
        have h1 : T.sum wV = (Finset.univ : Finset Vert).sum (fun p => if p ∈ T then wV p else 0) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun τ _ => by rw [Fintype.sum_bool]; dsimp [wV]; ring)
      have hxor : ∀ τ : Node, ((τ, false) ∈ T ∧ (τ, true) ∉ T) ∨ ((τ, false) ∉ T ∧ (τ, true) ∈ T) := by
        intro τ
        have hge_all : ∀ u : Node, wN u ≤ (if (u, false) ∈ T then wN u else 0) + (if (u, true) ∈ T then wN u else 0) := by
          intro u
          rcases hT u u (Or.inl rfl) with h1 | h2
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h2, ↓reduceIte]; omega
        have heq_τ : (if (τ, false) ∈ T then wN τ else 0) + (if (τ, true) ∈ T then wN τ else 0) = wN τ := by
          by_contra hne
          have hgt : wN τ < (if (τ, false) ∈ T then wN τ else 0) + (if (τ, true) ∈ T then wN τ else 0) :=
            lt_of_le_of_ne (hge_all τ) (Ne.symm hne)
          have hsum_gt : optW < T.sum wV := by
            rw [hsplit]
            exact Finset.sum_lt_sum (fun u _ => hge_all u) ⟨τ, Finset.mem_univ _, hgt⟩
          omega
        have hpos := hwN_pos τ
        by_cases h1 : (τ, false) ∈ T <;> by_cases h2 : (τ, true) ∈ T
        · simp [h1, h2] at heq_τ; omega
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · simp [h1, h2] at heq_τ; omega
      let f : Node → Bool := fun τ => decide ((τ, false) ∈ T)
      refine ⟨f, ?_, ?_⟩
      · intro τ₁ τ₂ hcr hf2
        have h2f : (τ₂, false) ∈ T := of_decide_eq_true hf2
        have h2tn : (τ₂, true) ∉ T := by
          rcases hxor τ₂ with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h2f h
        rcases hT τ₁ τ₂ (Or.inr hcr) with h1 | h2
        · exact decide_eq_true h1
        · exact absurd h2 h2tn
      · ext ⟨τ, b⟩
        simp only [coverOf, Finset.mem_filter, Finset.mem_univ, true_and, f]
        rcases hxor τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;> simp [h1, h2]
    · rintro ⟨f, hf, rfl⟩
      have hopt := hcoverOf_opt f hf
      exact ⟨hopt.1, fun V hV => by rw [hopt.2]; exact hhitV_ge V hV⟩
  let m : Finset (Fin n) → ℕ := fun X =>
    (Finset.univ.filter (fun f : Node → Bool =>
      validF f ∧ Finset.univ.filter (fun i : Fin n => f (Sum.inl i) = true) = X)).card
  have hm_prod : ∀ X : Finset (Fin n),
      m X = (Finset.univ : Finset Bnd).prod (fun A =>
        if (A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1) then
          if A.1 ∈ four then 4 else 2
        else 1) := by
    intro X
    let okBlk : ∀ A : Bnd, (Fin (sz A.1) → Bool) → Prop := fun A g =>
      if hup : A.1.card = r + 1 then
        if hS' : A.1 ∈ S then
          (∀ i ∈ A.1, g ⟨0, by dsimp [sz]; simp [hS']⟩ = true → i ∈ X) ∧
          (g ⟨1, by dsimp [sz]; simp [hS']⟩ = true → g ⟨0, by dsimp [sz]; simp [hS']⟩ = true) ∧
          (g ⟨2, by dsimp [sz]; simp [hS']⟩ = true → g ⟨1, by dsimp [sz]; simp [hS']⟩ = true)
        else
          ∀ i ∈ A.1, ∀ idx : Fin (sz A.1), g idx = true → i ∈ X
      else
        if hS' : A.1 ∈ S then
          (g ⟨1, by dsimp [sz]; simp [hS']⟩ = true → g ⟨0, by dsimp [sz]; simp [hS']⟩ = true) ∧
          (g ⟨2, by dsimp [sz]; simp [hS']⟩ = true → g ⟨1, by dsimp [sz]; simp [hS']⟩ = true) ∧
          (∀ i ∈ (Finset.univ \ A.1 : Finset (Fin n)), i ∈ X → g ⟨2, by dsimp [sz]; simp [hS']⟩ = true)
        else
          ∀ i ∈ (Finset.univ \ A.1 : Finset (Fin n)), ∀ idx : Fin (sz A.1), i ∈ X → g idx = true
    have hbij_f : m X = Fintype.card (∀ A : Bnd, {g : Fin (sz A.1) → Bool // okBlk A g}) := by
      dsimp only [m]
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ A => ⟨fun idx => f (Sum.inr ⟨A, idx⟩), by
            have hX : ∀ i : Fin n, f (Sum.inl i) = true ↔ i ∈ X := fun i => by
              rw [← hf.2]; simp
            dsimp only [okBlk]
            split_ifs with hup hS' hS'
            · refine ⟨fun i hi hg0 => (hX i).mp (hf.1 _ _ ⟨A, Or.inl ⟨hup, Or.inl ⟨hS', Or.inl ⟨i, hi, rfl, rfl⟩⟩⟩⟩ hg0),
                fun hg1 => hf.1 _ _ ⟨A, Or.inl ⟨hup, Or.inl ⟨hS', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩ hg1,
                fun hg2 => hf.1 _ _ ⟨A, Or.inl ⟨hup, Or.inl ⟨hS', Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩⟩ hg2⟩
            · intro i hi idx hgi
              exact (hX i).mp (hf.1 _ _ ⟨A, Or.inl ⟨hup, Or.inr ⟨hS', i, hi, idx, rfl, rfl⟩⟩⟩ hgi)
            · refine ⟨fun hg1 => hf.1 _ _ ⟨A, Or.inr ⟨hup, Or.inl ⟨hS', Or.inl ⟨rfl, rfl⟩⟩⟩⟩ hg1,
                fun hg2 => hf.1 _ _ ⟨A, Or.inr ⟨hup, Or.inl ⟨hS', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩ hg2,
                fun i hi hiX => hf.1 _ _ ⟨A, Or.inr ⟨hup, Or.inl ⟨hS', Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)⟩⟩⟩ ((hX i).mpr hiX)⟩
            · intro i hi idx hiX
              exact hf.1 _ _ ⟨A, Or.inr ⟨hup, Or.inr ⟨hS', i, hi, idx, rfl, rfl⟩⟩⟩ ((hX i).mpr hiX)⟩
          invFun := fun G => ⟨fun τ => match τ with
            | Sum.inl i => decide (i ∈ X)
            | Sum.inr ⟨A, idx⟩ => (G A).1 idx, by
            refine ⟨?_, by ext i; simp⟩
            intro τ₁ τ₂ hcr h2
            rcases hcr with ⟨A, ⟨hup, ⟨hS', ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hS', i, hi, idx, rfl, rfl⟩⟩ |
              ⟨hlo, ⟨hS', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩⟩ | ⟨hS', i, hi, idx, rfl, rfl⟩⟩⟩
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hup, hS', ↓reduceDIte] at hG
              exact decide_eq_true (hG.1 i hi h2)
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hup, hS', ↓reduceDIte] at hG
              exact hG.2.1 h2
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hup, hS', ↓reduceDIte] at hG
              exact hG.2.2 h2
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hup, hS', ↓reduceDIte] at hG
              exact decide_eq_true (hG i hi idx h2)
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hlo, hS', ↓reduceDIte] at hG
              exact hG.1 h2
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hlo, hS', ↓reduceDIte] at hG
              exact hG.2.1 h2
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hlo, hS', ↓reduceDIte] at hG
              exact hG.2.2 i hi (of_decide_eq_true h2)
            · have hG := (G A).2; dsimp only [okBlk] at hG; simp only [hlo, hS', ↓reduceDIte] at hG
              exact hG i hi idx (of_decide_eq_true h2)⟩
          left_inv := fun ⟨f, hf⟩ => by
            ext τ
            cases τ with
            | inl i =>
              have hX : f (Sum.inl i) = true ↔ i ∈ X := by rw [← hf.2]; simp
              cases hf_i : f (Sum.inl i)
              · simp [← hX, hf_i]
              · simp [← hX, hf_i]
            | inr q => rfl
          right_inv := fun G => by ext A idx; rfl }
    rw [hbij_f, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun A _ => ?_)
    rw [Fintype.card_subtype]
    have hcard_blk : (Finset.univ.filter (okBlk A)).card =
        if (A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1) then
          if A.1 ∈ four then 4 else 2
        else 1 := by
      by_cases hup : A.1.card = r + 1
      · by_cases hsub : A.1 ⊆ X
        · have hcond : (A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1) := Or.inl ⟨hup, hsub⟩
          simp only [hcond, ↓reduceIte]
          by_cases hS' : A.1 ∈ S
          · have h4 : A.1 ∈ four := hS hS'
            have hsz3 : sz A.1 = 3 := by dsimp [sz]; simp [hS']
            simp only [h4, ↓reduceIte]
            let e3 : (Fin 3 → Bool) ≃ (Fin (sz A.1) → Bool) := Equiv.arrowCongr (finCongr hsz3.symm) (Equiv.refl Bool)
            have hbij3 : (Finset.univ.filter (okBlk A)).card =
                (Finset.univ.filter (fun g : Fin 3 → Bool => (g 1 = true → g 0 = true) ∧ (g 2 = true → g 1 = true))).card := by
              refine Finset.card_bij (fun g _ => e3.symm g) ?_ ?_ ?_
              · intro g hg
                have h := (Finset.mem_filter.mp hg).2
                dsimp only [okBlk] at h; simp only [hup, hS', ↓reduceDIte] at h
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2⟩
              · intro _ _ _ _ heq; exact e3.symm.injective heq
              · intro g hg
                have h := (Finset.mem_filter.mp hg).2
                refine ⟨e3 g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e3.symm_apply_apply g⟩
                dsimp only [okBlk]; simp only [hup, hS', ↓reduceDIte]
                exact ⟨fun i hi _ => hsub hi, h.1, h.2⟩
            rw [hbij3]; exact card_fin3_chain
          · have htriv : ∀ g : Fin (sz A.1) → Bool, okBlk A g := by
              intro g; dsimp only [okBlk]; simp only [hup, hS', ↓reduceDIte]
              exact fun i hi _ _ => hsub hi
            simp only [htriv, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            dsimp only [sz]; simp only [hS', ↓reduceIte]
            by_cases h4 : A.1 ∈ four <;> simp [h4]
        · have hcond : ¬ ((A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hsub h
            · exact h hup
          simp only [hcond, ↓reduceIte]
          have hex : ∃ i ∈ A.1, i ∉ X := by
            by_contra hno; apply hsub; intro i hi; by_contra hni; exact hno ⟨i, hi, hni⟩
          obtain ⟨i₀, hi₀A, hi₀X⟩ := hex
          have hsing : Finset.univ.filter (okBlk A) = {fun _ => false} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            dsimp only [okBlk]
            by_cases hS' : A.1 ∈ S
            · simp only [hup, hS', ↓reduceDIte]
              have hsz3 : sz A.1 = 3 := by dsimp [sz]; simp [hS']
              constructor
              · rintro ⟨h0, h1, h2⟩
                have hg0 : g ⟨0, by omega⟩ = false := by
                  cases h : g ⟨0, by omega⟩
                  · rfl
                  · exact absurd (h0 i₀ hi₀A h) hi₀X
                have hg1 : g ⟨1, by omega⟩ = false := by
                  cases h : g ⟨1, by omega⟩
                  · rfl
                  · have := h1 h; rw [hg0] at this; exact absurd this (by decide)
                have hg2 : g ⟨2, by omega⟩ = false := by
                  cases h : g ⟨2, by omega⟩
                  · rfl
                  · have := h2 h; rw [hg1] at this; exact absurd this (by decide)
                funext idx
                have hlt : idx.val < 3 := by omega
                have h3 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
                rcases h3 with hv | hv | hv
                · exact (congrArg g (Fin.ext hv)).trans hg0
                · exact (congrArg g (Fin.ext hv)).trans hg1
                · exact (congrArg g (Fin.ext hv)).trans hg2
              · rintro rfl; simp
            · simp only [hup, hS', ↓reduceDIte]
              constructor
              · intro h; funext idx
                cases hgi : g idx
                · rfl
                · exact absurd (h i₀ hi₀A idx hgi) hi₀X
              · rintro rfl; simp
          rw [hsing, Finset.card_singleton]
      · by_cases hsub : X ⊆ A.1
        · have hcond : (A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1) := Or.inr ⟨hup, hsub⟩
          simp only [hcond, ↓reduceIte]
          by_cases hS' : A.1 ∈ S
          · have h4 : A.1 ∈ four := hS hS'
            have hsz3 : sz A.1 = 3 := by dsimp [sz]; simp [hS']
            simp only [h4, ↓reduceIte]
            let e3 : (Fin 3 → Bool) ≃ (Fin (sz A.1) → Bool) := Equiv.arrowCongr (finCongr hsz3.symm) (Equiv.refl Bool)
            have hbij3 : (Finset.univ.filter (okBlk A)).card =
                (Finset.univ.filter (fun g : Fin 3 → Bool => (g 1 = true → g 0 = true) ∧ (g 2 = true → g 1 = true))).card := by
              refine Finset.card_bij (fun g _ => e3.symm g) ?_ ?_ ?_
              · intro g hg
                have h := (Finset.mem_filter.mp hg).2
                dsimp only [okBlk] at h; simp only [hup, hS', ↓reduceDIte] at h
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
              · intro _ _ _ _ heq; exact e3.symm.injective heq
              · intro g hg
                have h := (Finset.mem_filter.mp hg).2
                refine ⟨e3 g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e3.symm_apply_apply g⟩
                dsimp only [okBlk]; simp only [hup, hS', ↓reduceDIte]
                exact ⟨h.1, h.2, fun i hi hiX => absurd (hsub hiX) (Finset.mem_sdiff.mp hi).2⟩
            rw [hbij3]; exact card_fin3_chain
          · have htriv : ∀ g : Fin (sz A.1) → Bool, okBlk A g := by
              intro g; dsimp only [okBlk]; simp only [hup, hS', ↓reduceDIte]
              exact fun i hi _ hiX => absurd (hsub hiX) (Finset.mem_sdiff.mp hi).2
            simp only [htriv, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            dsimp only [sz]; simp only [hS', ↓reduceIte]
            by_cases h4 : A.1 ∈ four <;> simp [h4]
        · have hcond : ¬ ((A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hup h
            · exact hsub h
          simp only [hcond, ↓reduceIte]
          have hex : ∃ i ∈ X, i ∉ A.1 := by
            by_contra hno; apply hsub; intro i hi; by_contra hni; exact hno ⟨i, hi, hni⟩
          obtain ⟨i₀, hi₀X, hi₀A⟩ := hex
          have hi₀diff : i₀ ∈ (Finset.univ \ A.1 : Finset (Fin n)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀A⟩
          have hsing : Finset.univ.filter (okBlk A) = {fun _ => true} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            dsimp only [okBlk]
            by_cases hS' : A.1 ∈ S
            · simp only [hup, hS', ↓reduceDIte]
              have hsz3 : sz A.1 = 3 := by dsimp [sz]; simp [hS']
              constructor
              · rintro ⟨h1, h2, h3⟩
                have hg2 : g ⟨2, by omega⟩ = true := h3 i₀ hi₀diff hi₀X
                have hg1 : g ⟨1, by omega⟩ = true := h2 hg2
                have hg0 : g ⟨0, by omega⟩ = true := h1 hg1
                funext idx
                have hlt : idx.val < 3 := by omega
                have h3' : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
                rcases h3' with hv | hv | hv
                · exact (congrArg g (Fin.ext hv)).trans hg0
                · exact (congrArg g (Fin.ext hv)).trans hg1
                · exact (congrArg g (Fin.ext hv)).trans hg2
              · rintro rfl; simp
            · simp only [hup, hS', ↓reduceDIte]
              constructor
              · intro h; funext idx; exact h i₀ hi₀diff idx hi₀X
              · rintro rfl; simp
          rw [hsing, Finset.card_singleton]
    exact hcard_blk
  refine ⟨m, ?_, ?_, ?_, d, edges, left, v, w, by rw [hd_val]; exact hk, hedges_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    rw [hm_prod X]
    apply Finset.prod_pos
    intro A _
    split_ifs <;> omega
  · intro X hXr
    rw [hm_prod X]
    apply Finset.prod_eq_one
    intro A _
    have hnot : ¬ ((A.1.card = r + 1 ∧ A.1 ⊆ X) ∨ (A.1.card ≠ r + 1 ∧ X ⊆ A.1)) := by
      rintro (⟨hup, hsub⟩ | ⟨hlo, hsub⟩)
      · have := Finset.card_le_card hsub; omega
      · have hAc : A.1.card + 1 = r := by
          rcases (Finset.mem_filter.mp A.2).2 with h | h
          · exact absurd h hlo
          · exact h
        have := Finset.card_le_card hsub; omega
    simp only [hnot, ↓reduceIte]
  · intro A hA
    rw [hm_prod A]
    have hsingle : (Finset.univ : Finset Bnd).prod (fun B =>
        if (B.1.card = r + 1 ∧ B.1 ⊆ A) ∨ (B.1.card ≠ r + 1 ∧ A ⊆ B.1) then
          if B.1 ∈ four then 4 else 2
        else 1) =
        (if ((⟨A, hA⟩ : Bnd).1.card = r + 1 ∧ (⟨A, hA⟩ : Bnd).1 ⊆ A) ∨
            ((⟨A, hA⟩ : Bnd).1.card ≠ r + 1 ∧ A ⊆ (⟨A, hA⟩ : Bnd).1) then
          if (⟨A, hA⟩ : Bnd).1 ∈ four then 4 else 2
        else 1) := by
      refine Finset.prod_eq_single (⟨A, hA⟩ : Bnd) ?_ ?_
      · intro B _ hBA
        have hBne : B.1 ≠ A := fun h => hBA (Subtype.ext h)
        have hAc := (Finset.mem_filter.mp hA).2
        have hBc := (Finset.mem_filter.mp B.2).2
        have hnot : ¬ ((B.1.card = r + 1 ∧ B.1 ⊆ A) ∨ (B.1.card ≠ r + 1 ∧ A ⊆ B.1)) := by
          rintro (⟨hBup, hsub⟩ | ⟨hBne_up, hsub⟩)
          · have hle := Finset.card_le_card hsub
            rcases hAc with hAup | hAlo
            · exact hBne (Finset.eq_of_subset_of_card_le hsub (hAup.trans_le hBup.ge))
            · omega
          · have hBlo : B.1.card + 1 = r := hBc.resolve_left hBne_up
            have hle := Finset.card_le_card hsub
            rcases hAc with hAup | hAlo
            · omega
            · exact hBne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    have hself : (A.card = r + 1 ∧ A ⊆ A) ∨ (A.card ≠ r + 1 ∧ A ⊆ A) := by
      by_cases h : A.card = r + 1
      · exact Or.inl ⟨h, Finset.Subset.refl _⟩
      · exact Or.inr ⟨h, Finset.Subset.refl _⟩
    simp only [hself, ↓reduceIte]
  · intro z hz
    obtain ⟨zV, hzV, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨τ₁, τ₂⟩, _, rfl⟩ := Finset.mem_image.mp hzV
    refine ⟨Finset.mem_image.mpr ⟨(τ₁, false), by simp [leftV], rfl⟩, ?_⟩
    intro hm
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm
    have hpeq := eV.symm.injective heq
    have hp2 : p.2 = false := (Finset.mem_filter.mp hp).2
    rw [hpeq] at hp2
    simp at hp2
  · intro i₁ i₂ h
    exact Sum.inl.inj (Prod.mk.inj (eV.symm.injective h)).1
  · intro i
    dsimp only [w, v, wV, wN]
    rw [eV.apply_symm_apply]
  · intro j
    exact hwN_pos (eV j).1
  · intro X
    have himg_inv : ∀ V : Finset Vert, (V.image eV.symm).image eV = V := fun V => by
      ext p
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        rwa [eV.apply_symm_apply]
      · intro hp
        exact ⟨eV.symm p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, eV.apply_symm_apply p⟩
    dsimp only [m]
    refine Finset.card_bij (fun T _ => fun τ => decide ((τ, false) ∈ T.image eV)) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have hminV : hitV (T.image eV) ∧ ∀ V : Finset Vert, hitV V → (T.image eV).sum wV ≤ V.sum wV := by
        refine ⟨(hhit_iff_V T).mp hT.1, fun V hV => ?_⟩
        rw [← hsum_V T]
        have hV' := hT.2.2 (V.image eV.symm) ((hhit_iff_V _).mpr (by rw [himg_inv]; exact hV))
        have hsumV' : (V.image eV.symm).sum w = V.sum wV := by rw [hsum_V, himg_inv]
        rwa [hsumV'] at hV'
      obtain ⟨f, hf, hTeq⟩ := (hminV_iff (T.image eV)).mp hminV
      have hfeq : (fun τ => decide ((τ, false) ∈ T.image eV)) = f := by
        funext τ; rw [hTeq]; simp [coverOf]
      rw [hfeq]
      refine ⟨hf, ?_⟩
      rw [← hT.2.1]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      have hmem : eV.symm (Sum.inl i, true) ∈ T ↔ (Sum.inl i, true) ∈ T.image eV := by
        simp only [Finset.mem_image]
        exact ⟨fun h => ⟨_, h, eV.apply_symm_apply _⟩, fun ⟨j, hj, heq⟩ => by rw [← heq, eV.symm_apply_apply]; exact hj⟩
      rw [hmem, hTeq]
      simp [coverOf]
    · intro T₁ h1 T₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hmin1 : hitV (T₁.image eV) ∧ ∀ V : Finset Vert, hitV V → (T₁.image eV).sum wV ≤ V.sum wV := by
        refine ⟨(hhit_iff_V T₁).mp h1.1, fun V hV => ?_⟩
        rw [← hsum_V T₁]
        have hV' := h1.2.2 (V.image eV.symm) ((hhit_iff_V _).mpr (by rw [himg_inv]; exact hV))
        have hs : (V.image eV.symm).sum w = V.sum wV := by rw [hsum_V, himg_inv]
        rwa [hs] at hV'
      have hmin2 : hitV (T₂.image eV) ∧ ∀ V : Finset Vert, hitV V → (T₂.image eV).sum wV ≤ V.sum wV := by
        refine ⟨(hhit_iff_V T₂).mp h2.1, fun V hV => ?_⟩
        rw [← hsum_V T₂]
        have hV' := h2.2.2 (V.image eV.symm) ((hhit_iff_V _).mpr (by rw [himg_inv]; exact hV))
        have hs : (V.image eV.symm).sum w = V.sum wV := by rw [hsum_V, himg_inv]
        rwa [hs] at hV'
      obtain ⟨f₁, _, hT1⟩ := (hminV_iff (T₁.image eV)).mp hmin1
      obtain ⟨f₂, _, hT2⟩ := (hminV_iff (T₂.image eV)).mp hmin2
      have hf1 : f₁ = fun τ => decide ((τ, false) ∈ T₁.image eV) := by funext τ; rw [hT1]; simp [coverOf]
      have hf2 : f₂ = fun τ => decide ((τ, false) ∈ T₂.image eV) := by funext τ; rw [hT2]; simp [coverOf]
      have himg : T₁.image eV = T₂.image eV := by rw [hT1, hT2, hf1, hf2, heq]
      ext j
      have h := congrArg (fun S => eV j ∈ S) himg
      exact Iff.of_eq (by simpa only [Finset.mem_image, eV.injective.eq_iff, exists_eq_right] using h)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let T : Finset (Fin d) := (coverOf f).image eV.symm
      have hTimg : T.image eV = coverOf f := himg_inv (coverOf f)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [hhit_iff_V, hTimg]; exact (hcoverOf_opt f hf.1).1
      · rw [← hf.2]
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, v, Finset.mem_image]
        have hiff : (∃ a ∈ coverOf f, eV.symm a = eV.symm (Sum.inl i, true)) ↔ (Sum.inl i, true) ∈ coverOf f :=
          ⟨fun ⟨a, ha, heq⟩ => (eV.symm.injective heq) ▸ ha, fun h => ⟨_, h, rfl⟩⟩
        rw [hiff]
        simp [coverOf]
      · intro V hV
        rw [hsum_V T, hTimg, (hcoverOf_opt f hf.1).2, hsum_V V]
        exact hhitV_ge (V.image eV) ((hhit_iff_V V).mp hV)
      · funext τ; rw [hTimg]; simp [coverOf]

end ConstructUpper

open Classical in
lemma main_clean :
    let host := fun (n k e : Nat) (a : Fin n → Nat) (m : Finset (Fin n) → Nat) =>
      ∃ (d : Nat) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
          (v : Fin n → Fin d) (w : Fin d → Nat),
        d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
        Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
        ∀ X : Finset (Fin n),
          let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
          ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
            ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X
    ∀ (n r k e : Nat) (a : Fin n → Nat), 0 < r → r < n → (∀ i, 0 < a i) →
      let Mask := Finset (Fin n)
      let boundary := (Finset.univ : Finset Mask).filter
        (fun A => A.card = r + 1 ∨ A.card + 1 = r)
      ∀ four : Finset Mask, four ⊆ boundary →
        ((∃ m : Mask → Nat, (∀ X, 0 < m X) ∧ (∀ X : Mask, X.card = r → m X = 1) ∧
            (∀ A ∈ boundary, m A = if A ∈ four then 4 else 2) ∧ host n k e a m) ↔
          ∃ S : Finset Mask, S ⊆ four ∧
            2 * (n + boundary.card + four.card + S.card) ≤ k ∧
            n + boundary.sum (fun A =>
              let j := if A.card = r + 1 then A.card else n - A.card
              if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e) := by
  intro host n r k e a hr0 hrn ha Mask boundary four hfour
  constructor
  · rintro ⟨m, hm_pos, hm_r, hm_b, d, edges, left, v, w, hd, he, hbip, hvinj, hwv, hw, hm_eq⟩
    exact forward_bound n r k e a hr0 hrn ha four hfour m hm_pos hm_r hm_b d edges left v w hd he hbip hvinj hwv hw hm_eq
  · rintro ⟨S, hS, hk, he⟩
    exact backward_construct n r k e a hr0 hrn ha four S hfour hS hk he

open Classical in
lemma main_clean_bridge
    (n r k e : Nat) (a : Fin n → Nat) (hr0 : 0 < r) (hrn : r < n) (ha : ∀ i, 0 < a i) :
    ∀ (iM : Fintype (Finset (Fin n)))
      (dB : DecidablePred (fun A : Finset (Fin n) => A.card = r + 1 ∨ A.card + 1 = r))
      (four : Finset (Finset (Fin n)))
      (_hfour : four ⊆ @Finset.filter _ _ dB (@Finset.univ _ iM))
      (dFour : ∀ A, Decidable (A ∈ four))
      (iFd : ∀ d, Fintype (Finset (Fin d)))
      (iN : Fintype (Fin n))
      (dNot : ∀ (d : Nat) (v : Fin n → Fin d) (T : Finset (Fin d)), DecidablePred (fun i : Fin n => v i ∉ T))
      (dHit : ∀ (d : Nat) (edges : Finset (Fin d × Fin d)) (v : Fin n → Fin d) (w : Fin d → Nat) (X : Finset (Fin n)),
        DecidablePred (fun T : Finset (Fin d) =>
          (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧
          @Finset.filter (Fin n) (fun i => v i ∉ T) (dNot d v T) (@Finset.univ (Fin n) iN) = X ∧
          ∀ V : Finset (Fin d), (∀ z ∈ edges, z.1 ∈ V ∨ z.2 ∈ V) → T.sum w ≤ V.sum w))
      (dUp : ∀ A : Finset (Fin n), Decidable (A.card = r + 1))
      (dS : ∀ (S : Finset (Finset (Fin n))) (A : Finset (Fin n)), Decidable (A ∈ S)),
      let Mask := Finset (Fin n)
      let boundary := @Finset.filter Mask (fun A => A.card = r + 1 ∨ A.card + 1 = r) dB (@Finset.univ Mask iM)
      ((∃ m : Mask → Nat, (∀ X, 0 < m X) ∧ (∀ X : Mask, X.card = r → m X = 1) ∧
          (∀ A ∈ boundary, m A = @ite Nat (A ∈ four) (dFour A) 4 2) ∧
          ∃ (d : Nat) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
              (v : Fin n → Fin d) (w : Fin d → Nat),
            d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
            Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
            ∀ X : Finset (Fin n),
              let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
              (@Finset.filter (Finset (Fin d)) (fun T =>
                hit T ∧ (@Finset.filter (Fin n) (fun i => v i ∉ T) (dNot d v T) (@Finset.univ (Fin n) iN)) = X ∧
                ∀ V, hit V → T.sum w ≤ V.sum w) (dHit d edges v w X) (@Finset.univ (Finset (Fin d)) (iFd d))).card = m X) ↔
        ∃ S : Finset Mask, S ⊆ four ∧
          2 * (n + boundary.card + four.card + S.card) ≤ k ∧
          n + boundary.sum (fun A =>
            let j := @ite Nat (A.card = r + 1) (dUp A) A.card (n - A.card)
            @ite Nat (A ∈ S) (dS S A) (5 + j) (@ite Nat (A ∈ four) (dFour A) (2 + 2 * j) (1 + j))) ≤ e) := by
  let iM0 : Fintype (Finset (Fin n)) := inferInstance
  let dB0 : DecidablePred (fun A : Finset (Fin n) => A.card = r + 1 ∨ A.card + 1 = r) := inferInstance
  let iFd0 : ∀ d, Fintype (Finset (Fin d)) := fun _ => inferInstance
  let iN0 : Fintype (Fin n) := inferInstance
  let dNot0 : ∀ (d : Nat) (v : Fin n → Fin d) (T : Finset (Fin d)), DecidablePred (fun i : Fin n => v i ∉ T) :=
    fun _ _ _ => inferInstance
  let dHit0 : ∀ (d : Nat) (edges : Finset (Fin d × Fin d)) (v : Fin n → Fin d) (w : Fin d → Nat) (X : Finset (Fin n)),
      DecidablePred (fun T : Finset (Fin d) =>
        (∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T) ∧
        @Finset.filter (Fin n) (fun i => v i ∉ T) (dNot0 d v T) (@Finset.univ (Fin n) iN0) = X ∧
        ∀ V : Finset (Fin d), (∀ z ∈ edges, z.1 ∈ V ∨ z.2 ∈ V) → T.sum w ≤ V.sum w) :=
    fun _ _ _ _ _ => inferInstance
  let dUp0 : ∀ A : Finset (Fin n), Decidable (A.card = r + 1) := fun _ => inferInstance
  let dS0 : ∀ (S : Finset (Finset (Fin n))) (A : Finset (Fin n)), Decidable (A ∈ S) := fun _ _ => inferInstance
  intro iM dB four hfour
  let dFour0 : ∀ A, Decidable (A ∈ four) := fun _ => inferInstance
  intro dFour iFd iN dNot dHit dUp dS
  have hiM : iM = iM0 := Subsingleton.elim _ _
  subst hiM
  have hdB : dB = dB0 := funext fun _ => Subsingleton.elim _ _
  subst hdB
  have hdFour : dFour = dFour0 := funext fun _ => Subsingleton.elim _ _
  subst hdFour
  have hiFd : iFd = iFd0 := funext fun _ => Subsingleton.elim _ _
  subst hiFd
  have hiN : iN = iN0 := Subsingleton.elim _ _
  subst hiN
  have hdNot : dNot = dNot0 := funext fun _ => funext fun _ => funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hdNot
  have hdHit : dHit = dHit0 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hdHit
  have hdUp : dUp = dUp0 := funext fun _ => Subsingleton.elim _ _
  subst hdUp
  have hdS : dS = dS0 := funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hdS
  exact main_clean n r k e a hr0 hrn ha four hfour

lemma main_core :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      let host := fun (n k e : Nat) (a : Fin n → Nat) (m : Finset (Fin n) → Nat) =>
        ∃ (d : Nat) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
            (v : Fin n → Fin d) (w : Fin d → Nat),
          d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
          Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
          ∀ X : Finset (Fin n),
            let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
            ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
              hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
              ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X
      ∀ (n r k e : Nat) (a : Fin n → Nat), 0 < r → r < n → (∀ i, 0 < a i) →
        let Mask := Finset (Fin n)
        let boundary := (Finset.univ : Finset Mask).filter
          (fun A => A.card = r + 1 ∨ A.card + 1 = r)
        ∀ four : Finset Mask, four ⊆ boundary →
          ((∃ m : Mask → Nat, (∀ X, 0 < m X) ∧ (∀ X : Mask, X.card = r → m X = 1) ∧
              (∀ A ∈ boundary, m A = if A ∈ four then 4 else 2) ∧ host n k e a m) ↔
            ∃ S : Finset Mask, S ⊆ four ∧
              2 * (n + boundary.card + four.card + S.card) ≤ k ∧
              n + boundary.sum (fun A =>
                let j := if A.card = r + 1 then A.card else n - A.card
                if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e) := by
  intro host n r k e a hr0 hrn ha Mask boundary four hfour
  exact main_clean_bridge n r k e a hr0 hrn ha _ _ four hfour _ _ _ _ _ _ _

end PEqualNP.Outside.L_lib_2674_aux

theorem PEqualNP.Outside.L_lib_2674 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let host := fun (n k e : Nat) (a : Fin n → Nat) (m : Finset (Fin n) → Nat) =>
    ∃ (d : Nat) (edges : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (v : Fin n → Fin d) (w : Fin d → Nat),
      d ≤ k ∧ edges.card ≤ e ∧ (∀ z ∈ edges, z.1 ∈ left ∧ z.2 ∉ left) ∧
      Function.Injective v ∧ (∀ i, w (v i) = a i) ∧ (∀ j, 0 < w j) ∧
      ∀ X : Finset (Fin n),
        let hit := fun (T : Finset (Fin d)) => ∀ z ∈ edges, z.1 ∈ T ∨ z.2 ∈ T
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
          hit T ∧ (Finset.univ.filter (fun i => v i ∉ T)) = X ∧
          ∀ V, hit V → T.sum w ≤ V.sum w)).card = m X
  ∀ (n r k e : Nat) (a : Fin n → Nat), 0 < r → r < n → (∀ i, 0 < a i) →
    let Mask := Finset (Fin n)
    let boundary := (Finset.univ : Finset Mask).filter
      (fun A => A.card = r + 1 ∨ A.card + 1 = r)
    ∀ four : Finset Mask, four ⊆ boundary →
      ((∃ m : Mask → Nat, (∀ X, 0 < m X) ∧ (∀ X : Mask, X.card = r → m X = 1) ∧
          (∀ A ∈ boundary, m A = if A ∈ four then 4 else 2) ∧ host n k e a m) ↔
        ∃ S : Finset Mask, S ⊆ four ∧
          2 * (n + boundary.card + four.card + S.card) ≤ k ∧
          n + boundary.sum (fun A =>
            let j := if A.card = r + 1 then A.card else n - A.card
            if A ∈ S then 5 + j else if A ∈ four then 2 + 2 * j else 1 + j) ≤ e) :=
  PEqualNP.Outside.L_lib_2674_aux.main_core
