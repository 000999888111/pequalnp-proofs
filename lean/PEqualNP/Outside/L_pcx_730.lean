import Mathlib

namespace PEqualNP.Outside.L_pcx_730_aux

-- Ported from de5642ae442b80cb12ff3301695207d136580cf3, lean/PEqualNP/Outside/L_pcx_558.lean.

lemma exists_nodup_chain {α : Type*} [DecidableEq α] (rel : α → α → Prop) {s t : α}
    (h : Relation.ReflTransGen rel s t) :
    ∃ L : List α, ∃ hne : L ≠ [], L.Nodup ∧ L.head hne = s ∧ L.getLast hne = t ∧
      (∀ i (hi : i + 1 < L.length), rel (L[i]'(by omega)) (L[i + 1]'hi)) := by
  induction h with
  | refl =>
    exact ⟨[s], List.cons_ne_nil _ _, List.nodup_singleton s, rfl, rfl, fun i hi => by simp at hi⟩
  | @tail b c hab hbc ih =>
    obtain ⟨L, hne, hnd, hh, hl, hst⟩ := ih
    by_cases hc : c ∈ L
    · obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hc
      let L' := L.take (k + 1)
      have hlen' : L'.length = k + 1 := List.length_take_of_le (by omega)
      have hne' : L' ≠ [] := by intro he; rw [he] at hlen'; simp at hlen'
      have hnd' : L'.Nodup := hnd.sublist (List.take_sublist _ _)
      have hh' : L'.head hne' = s := by
        rw [List.head_eq_getElem hne', List.getElem_take, ← List.head_eq_getElem hne, hh]
      have hl' : L'.getLast hne' = c := by
        rw [List.getLast_eq_getElem hne', List.getElem_take]
        have : L'.length - 1 = k := by omega
        simp only [this, hLk]
      refine ⟨L', hne', hnd', hh', hl', fun i hi => ?_⟩
      simp only [L', List.getElem_take]
      exact hst i (by omega)
    · let L' := L ++ [c]
      have hne' : L' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hnd' : L'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton c, by
        intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        subst hy
        exact hc (hxy ▸ hx)⟩
      have hh' : L'.head hne' = s := by rw [List.head_append_of_ne_nil hne, hh]
      have hl' : L'.getLast hne' = c := by simp [L']
      refine ⟨L', hne', hnd', hh', hl', fun i hi => ?_⟩
      have hlen' : L'.length = L.length + 1 := by simp [L']
      by_cases hi1 : i + 1 < L.length
      · rw [List.getElem_append_left (by omega : i < L.length), List.getElem_append_left hi1]
        exact hst i hi1
      · have heqi : i = L.length - 1 := by omega
        have h1 : L'[i]'(by omega) = b := by
          rw [List.getElem_append_left (by omega : i < L.length), ← hl, List.getLast_eq_getElem hne]
          congr 1
        have h2 : L'[i + 1]'hi = c := by
          have : i + 1 = L.length := by omega
          simp only [L', this, List.getElem_append_right (le_refl L.length), Nat.sub_self, List.getElem_singleton]
        rw [h1, h2]
        exact hbc

lemma list_getElem_eq {α : Type*} {L : List α} {a b : ℕ} {ha : a < L.length} {hb : b < L.length}
    (h : a = b) : L[a]'ha = L[b]'hb := by
  subst h; rfl

lemma matching_fst_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset (α × β)} (hf : (M.image Prod.fst).card = M.card)
    {x y : α × β} (hx : x ∈ M) (hy : y ∈ M) (heq : x.1 = y.1) : x = y := by
  by_contra hne
  have hsub : (M.erase y).image Prod.fst = M.image Prod.fst := by
    ext a
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hzy : z = y
      · subst hzy; exact ⟨x, ⟨hne, hx⟩, heq⟩
      · exact ⟨z, ⟨hzy, hz⟩, rfl⟩
  have hle : ((M.erase y).image Prod.fst).card ≤ (M.erase y).card := Finset.card_image_le
  rw [hsub, hf, Finset.card_erase_of_mem hy] at hle
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨y, hy⟩
  omega

lemma matching_snd_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset (α × β)} (hs : (M.image Prod.snd).card = M.card)
    {x y : α × β} (hx : x ∈ M) (hy : y ∈ M) (heq : x.2 = y.2) : x = y := by
  by_contra hne
  have hsub : (M.erase y).image Prod.snd = M.image Prod.snd := by
    ext b
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hzy : z = y
      · subst hzy; exact ⟨x, ⟨hne, hx⟩, heq⟩
      · exact ⟨z, ⟨hzy, hz⟩, rfl⟩
  have hle : ((M.erase y).image Prod.snd).card ≤ (M.erase y).card := Finset.card_image_le
  rw [hsub, hs, Finset.card_erase_of_mem hy] at hle
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨y, hy⟩
  omega

lemma max_score_covers_left {p q : ℕ} (w : Fin p → Fin q → ℕ)
    (α : Fin p → ℕ) (β : Fin q → ℕ)
    (hvalid : ∀ i j, w i j ≤ α i + β j)
    (hmin : ∀ (α' : Fin p → ℕ) (β' : Fin q → ℕ), (∀ i j, w i j ≤ α' i + β' j) →
      (∑ i, α i) + (∑ j, β j) ≤ (∑ i, α' i) + (∑ j, β' j))
    (M : Finset (Fin p × Fin q))
    (hM_tight : ∀ x ∈ M, 0 < w x.1 x.2 ∧ α x.1 + β x.2 = w x.1 x.2)
    (hM_fst : (M.image Prod.fst).card = M.card)
    (hM_snd : (M.image Prod.snd).card = M.card)
    (hM_max : ∀ M' : Finset (Fin p × Fin q),
      (∀ x ∈ M', 0 < w x.1 x.2 ∧ α x.1 + β x.2 = w x.1 x.2) →
      (M'.image Prod.fst).card = M'.card →
      (M'.image Prod.snd).card = M'.card →
      ((M'.image Prod.fst).filter (fun i => 0 < α i)).card +
        ((M'.image Prod.snd).filter (fun j => 0 < β j)).card ≤
      ((M.image Prod.fst).filter (fun i => 0 < α i)).card +
        ((M.image Prod.snd).filter (fun j => 0 < β j)).card) :
    ∀ i₀ : Fin p, 0 < α i₀ → i₀ ∈ M.image Prod.fst := by
  classical
  intro i₀ hα0
  by_contra hi0M
  let tight : Fin p → Fin q → Prop := fun i j => 0 < w i j ∧ α i + β j = w i j
  let StepL : Fin p → Fin p → Prop := fun i i' => ∃ j : Fin q, tight i j ∧ (i, j) ∉ M ∧ (i', j) ∈ M
  let ZL : Finset (Fin p) := Finset.univ.filter (fun i => Relation.ReflTransGen StepL i₀ i)
  let ZR : Finset (Fin q) := Finset.univ.filter (fun j => ∃ i ∈ ZL, tight i j ∧ (i, j) ∉ M)
  have hi0ZL : i₀ ∈ ZL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hZR_cov : ∀ j ∈ ZR, j ∈ M.image Prod.snd := by
    intro j hjZR
    by_contra hjM
    obtain ⟨i, hiZL, hti, hniM⟩ := (Finset.mem_filter.mp hjZR).2
    have hR : Relation.ReflTransGen StepL i₀ i := (Finset.mem_filter.mp hiZL).2
    obtain ⟨L, hne, hnd, hh, hl, hst⟩ := exists_nodup_chain StepL hR
    let m := L.length - 1
    have hlen : L.length = m + 1 := by
      have : 0 < L.length := List.length_pos_of_ne_nil hne
      omega
    have hLk_mem : ∀ k (hk : k < m), ∃ jk : Fin q, tight (L[k]'(by omega)) jk ∧
        (L[k]'(by omega), jk) ∉ M ∧ (L[k + 1]'(by omega), jk) ∈ M := fun k hk => hst k (by omega)
    let jfun : ℕ → Fin q := fun k =>
      if hk : k < m then (hLk_mem k hk).choose else j
    have hjfun_spec : ∀ k (hk : k < m), tight (L[k]'(by omega)) (jfun k) ∧
        (L[k]'(by omega), jfun k) ∉ M ∧ (L[k + 1]'(by omega), jfun k) ∈ M := by
      intro k hk
      simp only [jfun, dif_pos hk]
      exact (hLk_mem k hk).choose_spec
    have hjfun_m : jfun m = j := by simp [jfun]
    have hjfun_inj : ∀ k₁ k₂, k₁ ≤ m → k₂ ≤ m → jfun k₁ = jfun k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2 heq
      by_cases hk1 : k₁ < m
      · by_cases hk2 : k₂ < m
        · have hm1 := (hjfun_spec k₁ hk1).2.2
          have hm2 := (hjfun_spec k₂ hk2).2.2
          have hpair := matching_snd_inj hM_snd hm1 hm2 heq
          have hLeq : L[k₁ + 1]'(by omega) = L[k₂ + 1]'(by omega) := congrArg Prod.fst hpair
          have hidx : (⟨k₁ + 1, by omega⟩ : Fin L.length) = ⟨k₂ + 1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) hLeq
          have hval := congrArg Fin.val hidx
          dsimp at hval
          omega
        · have hm1 := (hjfun_spec k₁ hk1).2.2
          have hk2m : k₂ = m := by omega
          subst hk2m
          rw [hjfun_m] at heq
          exact absurd (Finset.mem_image.mpr ⟨(L[k₁ + 1]'(by omega), jfun k₁), hm1, heq⟩) hjM
      · by_cases hk2 : k₂ < m
        · have hm2 := (hjfun_spec k₂ hk2).2.2
          have hk1m : k₁ = m := by omega
          subst hk1m
          rw [hjfun_m] at heq
          exact absurd (Finset.mem_image.mpr ⟨(L[k₂ + 1]'(by omega), jfun k₂), hm2, heq.symm⟩) hjM
        · omega
    let delE : Finset (Fin p × Fin q) :=
      (Finset.univ : Finset (Fin m)).image (fun k => (L[k.val + 1]'(by omega), jfun k.val))
    let addE : Finset (Fin p × Fin q) :=
      (Finset.univ : Finset (Fin (m + 1))).image (fun k => (L[k.val]'(by omega), jfun k.val))
    have hdel_sub : delE ⊆ M := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hjfun_spec k.val k.isLt).2.2
    have hadd_disj : Disjoint (M \ delE) addE := by
      rw [Finset.disjoint_right]
      intro x hxA hxM
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      have hxM' := (Finset.mem_sdiff.mp hxM).1
      by_cases hk : k.val < m
      · exact (hjfun_spec k.val hk).2.1 hxM'
      · have hkm : k.val = m := by omega
        have hLm : L[k.val]'(by omega) = i := by
          rw [← hl, List.getLast_eq_getElem hne]; congr 1
        rw [hLm, hkm, hjfun_m] at hxM'
        exact hniM hxM'
    have hdel_card : delE.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ heq
        exact Fin.ext (hjfun_inj k₁.val k₂.val (by omega) (by omega) (congrArg Prod.snd heq))
    have hadd_card : addE.card = m + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ heq
        exact Fin.ext (hjfun_inj k₁.val k₂.val (by omega) (by omega) (congrArg Prod.snd heq))
    let M' : Finset (Fin p × Fin q) := (M \ delE) ∪ addE
    have hM'_card : M'.card = M.card + 1 := by
      rw [Finset.card_union_of_disjoint hadd_disj, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hdel_sub, hdel_card, hadd_card]
      have hle : m ≤ M.card := hdel_card ▸ Finset.card_le_card hdel_sub
      omega
    have hM'_tight : ∀ x ∈ M', tight x.1 x.2 := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hM_tight x (Finset.mem_sdiff.mp hx).1
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        by_cases hk : k.val < m
        · exact (hjfun_spec k.val hk).1
        · have hkm : k.val = m := by omega
          have hLm : L[k.val]'(by omega) = i := by
            rw [← hl, List.getLast_eq_getElem hne]; congr 1
          have hjm : jfun k.val = j := by rw [hkm, hjfun_m]
          simpa only [hLm, hjm] using hti
    have hM'_fst_eq : M'.image Prod.fst = insert i₀ (M.image Prod.fst) := by
      ext a
      simp only [M', Finset.image_union, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro (⟨x, ⟨hxM, _⟩, rfl⟩ | ⟨x, hxA, rfl⟩)
        · exact Or.inr ⟨x, hxM, rfl⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
          by_cases hk0 : k.val = 0
          · left
            have : L[k.val]'(by omega) = i₀ := by
              rw [← hh, List.head_eq_getElem hne]; congr 1
            exact this
          · right
            have hprev : k.val - 1 < m := by omega
            have hmem := (hjfun_spec (k.val - 1) hprev).2.2
            have heq : k.val - 1 + 1 = k.val := by omega
            refine ⟨(L[k.val - 1 + 1]'(by omega), jfun (k.val - 1)), hmem, ?_⟩
            simp only [heq]
      · rintro (rfl | ⟨x, hxM, rfl⟩)
        · right
          refine ⟨(L[0]'(by omega), jfun 0), Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [← hh, List.head_eq_getElem hne]
        · by_cases hxD : x ∈ delE
          · right
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxD
            exact ⟨(L[k.val + 1]'(by omega), jfun (k.val + 1)),
              Finset.mem_image.mpr ⟨⟨k.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩
          · left
            exact ⟨x, ⟨hxM, hxD⟩, rfl⟩
    have hM'_snd_eq : M'.image Prod.snd = insert j (M.image Prod.snd) := by
      ext b
      simp only [M', Finset.image_union, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro (⟨x, ⟨hxM, _⟩, rfl⟩ | ⟨x, hxA, rfl⟩)
        · exact Or.inr ⟨x, hxM, rfl⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
          by_cases hk : k.val < m
          · exact Or.inr ⟨(L[k.val + 1]'(by omega), jfun k.val), (hjfun_spec k.val hk).2.2, rfl⟩
          · left
            have hkm : k.val = m := by omega
            simp only [hkm, hjfun_m]
      · rintro (rfl | ⟨x, hxM, rfl⟩)
        · right
          refine ⟨(L[m]'(by omega), jfun m),
            Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, rfl⟩, hjfun_m⟩
        · by_cases hxD : x ∈ delE
          · right
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxD
            exact ⟨(L[k.val]'(by omega), jfun k.val),
              Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩
          · left
            exact ⟨x, ⟨hxM, hxD⟩, rfl⟩
    have hM'_fst_card : (M'.image Prod.fst).card = M'.card := by
      rw [hM'_fst_eq, Finset.card_insert_of_notMem hi0M, hM_fst, hM'_card]
    have hM'_snd_card : (M'.image Prod.snd).card = M'.card := by
      rw [hM'_snd_eq, Finset.card_insert_of_notMem hjM, hM_snd, hM'_card]
    have hle := hM_max M' hM'_tight hM'_fst_card hM'_snd_card
    have h1 : ((M'.image Prod.fst).filter (fun i => 0 < α i)).card =
        ((M.image Prod.fst).filter (fun i => 0 < α i)).card + 1 := by
      rw [hM'_fst_eq, Finset.filter_insert, if_pos hα0, Finset.card_insert_of_notMem]
      intro hmem
      exact hi0M (Finset.mem_filter.mp hmem).1
    have h2 : ((M.image Prod.snd).filter (fun j => 0 < β j)).card ≤
        ((M'.image Prod.snd).filter (fun j => 0 < β j)).card := by
      apply Finset.card_le_card
      rw [hM'_snd_eq]
      exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)
    omega
  have hZL_pos : ∀ i ∈ ZL, 0 < α i := by
    intro i hiZL
    by_contra hαi0
    have hαi : α i = 0 := by omega
    have hne_i : i ≠ i₀ := fun heq => by rw [heq] at hαi; omega
    have hR : Relation.ReflTransGen StepL i₀ i := (Finset.mem_filter.mp hiZL).2
    obtain ⟨L, hne, hnd, hh, hl, hst⟩ := exists_nodup_chain StepL hR
    let m := L.length - 1
    have hm_pos : 0 < m := by
      by_contra hm0
      have hlen1 : L.length = 1 := by
        have : 0 < L.length := List.length_pos_of_ne_nil hne
        omega
      have h1 : i₀ = L[0]'(by omega) := by rw [← hh, List.head_eq_getElem hne]
      have h2 : i = L[0]'(by omega) := by rw [← hl, List.getLast_eq_getElem hne]; congr 1; omega
      exact hne_i (h2.trans h1.symm)
    have hlen : L.length = m + 1 := by omega
    have hLk_mem : ∀ k (hk : k < m), ∃ jk : Fin q, tight (L[k]'(by omega)) jk ∧
        (L[k]'(by omega), jk) ∉ M ∧ (L[k + 1]'(by omega), jk) ∈ M := fun k hk => hst k (by omega)
    let jfun : Fin m → Fin q := fun k => (hLk_mem k.val k.isLt).choose
    have hjfun_spec : ∀ k : Fin m, tight (L[k.val]'(by omega)) (jfun k) ∧
        (L[k.val]'(by omega), jfun k) ∉ M ∧ (L[k.val + 1]'(by omega), jfun k) ∈ M :=
      fun k => (hLk_mem k.val k.isLt).choose_spec
    have hjfun_inj : Function.Injective jfun := by
      intro k₁ k₂ heq
      have hpair := matching_snd_inj hM_snd (hjfun_spec k₁).2.2 (hjfun_spec k₂).2.2 heq
      have hLeq : L[k₁.val + 1]'(by omega) = L[k₂.val + 1]'(by omega) := congrArg Prod.fst hpair
      have hidx : (⟨k₁.val + 1, by omega⟩ : Fin L.length) = ⟨k₂.val + 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) hLeq
      have hval := congrArg Fin.val hidx
      dsimp at hval
      exact Fin.ext (by omega)
    let delE : Finset (Fin p × Fin q) :=
      (Finset.univ : Finset (Fin m)).image (fun k => (L[k.val + 1]'(by omega), jfun k))
    let addE : Finset (Fin p × Fin q) :=
      (Finset.univ : Finset (Fin m)).image (fun k => (L[k.val]'(by omega), jfun k))
    have hdel_sub : delE ⊆ M := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hjfun_spec k).2.2
    have hadd_disj : Disjoint (M \ delE) addE := by
      rw [Finset.disjoint_right]
      intro x hxA hxM
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      exact (hjfun_spec k).2.1 (Finset.mem_sdiff.mp hxM).1
    have hdel_card : delE.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ heq; exact hjfun_inj (congrArg Prod.snd heq)
    have hadd_card : addE.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ heq; exact hjfun_inj (congrArg Prod.snd heq)
    let M' : Finset (Fin p × Fin q) := (M \ delE) ∪ addE
    have hM'_card : M'.card = M.card := by
      rw [Finset.card_union_of_disjoint hadd_disj, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hdel_sub, hdel_card, hadd_card]
      have hle : m ≤ M.card := hdel_card ▸ Finset.card_le_card hdel_sub
      omega
    have hM'_tight : ∀ x ∈ M', tight x.1 x.2 := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hM_tight x (Finset.mem_sdiff.mp hx).1
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hjfun_spec k).1
    have hiM : i ∈ M.image Prod.fst := by
      have hm1 := (hjfun_spec ⟨m - 1, by omega⟩).2.2
      refine Finset.mem_image.mpr ⟨(L[m - 1 + 1]'(by omega), jfun ⟨m - 1, by omega⟩), hm1, ?_⟩
      have heqm : m - 1 + 1 = L.length - 1 := by omega
      rw [← hl, List.getLast_eq_getElem hne]
      exact list_getElem_eq heqm
    have hM'_fst_eq : M'.image Prod.fst = insert i₀ ((M.image Prod.fst).erase i) := by
      ext a
      simp only [M', Finset.image_union, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro (⟨x, ⟨hxM, hxD⟩, rfl⟩ | ⟨x, hxA, rfl⟩)
        · right
          refine ⟨?_, ⟨x, hxM, rfl⟩⟩
          intro heq
          apply hxD
          have hm1 := (hjfun_spec ⟨m - 1, by omega⟩).2.2
          have hfst : L[m - 1 + 1]'(by omega) = x.1 := by
            have heqm : m - 1 + 1 = L.length - 1 := by omega
            rw [heq, ← hl, List.getLast_eq_getElem hne]
            exact list_getElem_eq heqm
          have hpair := matching_fst_inj hM_fst hm1 hxM hfst
          rw [← hpair]
          exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
          by_cases hk0 : k.val = 0
          · left
            rw [← hh, List.head_eq_getElem hne]
            exact list_getElem_eq hk0
          · right
            refine ⟨?_, ?_⟩
            · intro heq
              have hLm : L[m]'(by omega) = i := by rw [← hl, List.getLast_eq_getElem hne]
              have hidx : (⟨k.val, by omega⟩ : Fin L.length) = ⟨m, by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp hnd) (heq.trans hLm.symm)
              have hval := congrArg Fin.val hidx
              dsimp at hval
              omega
            · have hm' := (hjfun_spec ⟨k.val - 1, by omega⟩).2.2
              refine ⟨(L[k.val - 1 + 1]'(by omega), jfun ⟨k.val - 1, by omega⟩), hm', ?_⟩
              have heqk : k.val - 1 + 1 = k.val := by omega
              exact list_getElem_eq heqk
      · rintro (rfl | ⟨hne_a, ⟨x, hxM, rfl⟩⟩)
        · right
          refine ⟨(L[0]'(by omega), jfun ⟨0, hm_pos⟩),
            Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [← hh, List.head_eq_getElem hne]
        · by_cases hxD : x ∈ delE
          · right
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxD
            have hk1 : k.val + 1 < m := by
              by_contra hge
              have hkeq : k.val + 1 = L.length - 1 := by omega
              apply hne_a
              rw [← hl, List.getLast_eq_getElem hne]
              exact list_getElem_eq hkeq
            exact ⟨(L[k.val + 1]'(by omega), jfun ⟨k.val + 1, hk1⟩),
              Finset.mem_image.mpr ⟨⟨k.val + 1, hk1⟩, Finset.mem_univ _, rfl⟩, rfl⟩
          · left
            exact ⟨x, ⟨hxM, hxD⟩, rfl⟩
    have hM'_snd_eq : M'.image Prod.snd = M.image Prod.snd := by
      ext b
      simp only [M', Finset.image_union, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro (⟨x, ⟨hxM, _⟩, rfl⟩ | ⟨x, hxA, rfl⟩)
        · exact ⟨x, hxM, rfl⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
          exact ⟨(L[k.val + 1]'(by omega), jfun k), (hjfun_spec k).2.2, rfl⟩
      · rintro ⟨x, hxM, rfl⟩
        by_cases hxD : x ∈ delE
        · right
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxD
          exact ⟨(L[k.val]'(by omega), jfun k), Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, rfl⟩
        · left
          exact ⟨x, ⟨hxM, hxD⟩, rfl⟩
    have hM'_fst_card : (M'.image Prod.fst).card = M'.card := by
      have hi0er : i₀ ∉ (M.image Prod.fst).erase i := fun h => hi0M (Finset.mem_erase.mp h).2
      rw [hM'_fst_eq, Finset.card_insert_of_notMem hi0er, Finset.card_erase_of_mem hiM, hM_fst, hM'_card]
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨(L[1]'(by omega), jfun ⟨0, hm_pos⟩), (hjfun_spec ⟨0, hm_pos⟩).2.2⟩
      omega
    have hM'_snd_card : (M'.image Prod.snd).card = M'.card := by
      rw [hM'_snd_eq, hM_snd, hM'_card]
    have hle := hM_max M' hM'_tight hM'_fst_card hM'_snd_card
    have h1 : ((M'.image Prod.fst).filter (fun a => 0 < α a)).card =
        ((M.image Prod.fst).filter (fun a => 0 < α a)).card + 1 := by
      have her : ((M.image Prod.fst).erase i).filter (fun a => 0 < α a) =
          (M.image Prod.fst).filter (fun a => 0 < α a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, ha⟩, hpos⟩; exact ⟨ha, hpos⟩
        · rintro ⟨ha, hpos⟩; exact ⟨⟨fun heq => by rw [heq, hαi] at hpos; omega, ha⟩, hpos⟩
      rw [hM'_fst_eq, Finset.filter_insert, if_pos hα0, her, Finset.card_insert_of_notMem]
      intro hmem
      exact hi0M (Finset.mem_filter.mp hmem).1
    rw [hM'_snd_eq, h1] at hle
    omega
  have hZR_lt_ZL : ZR.card < ZL.card := by
    have hpartner : ∀ j : Fin q, j ∈ ZR → ∃ i ∈ ZL.erase i₀, (i, j) ∈ M := by
      intro j hjZR
      obtain ⟨x, hxM, hxj⟩ := Finset.mem_image.mp (hZR_cov j hjZR)
      obtain ⟨i', hi'ZL, hti', hni'M⟩ := (Finset.mem_filter.mp hjZR).2
      have hStep : StepL i' x.1 := ⟨j, hti', hni'M, hxj ▸ hxM⟩
      have hx1ZL : x.1 ∈ ZL := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hi'ZL).2 hStep⟩
      have hx1ne : x.1 ≠ i₀ := fun heq => hi0M (Finset.mem_image.mpr ⟨x, hxM, heq⟩)
      exact ⟨x.1, Finset.mem_erase.mpr ⟨hx1ne, hx1ZL⟩, hxj ▸ hxM⟩
    let phi : Fin q → Fin p := fun j => if hj : j ∈ ZR then (hpartner j hj).choose else i₀
    have hphi_mem : ∀ j ∈ ZR, phi j ∈ ZL.erase i₀ := by
      intro j hj
      simp only [phi, dif_pos hj]
      exact (hpartner j hj).choose_spec.1
    have hphi_inj : Set.InjOn phi (ZR : Set (Fin q)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ ZR := hj₁
      have hj₂' : j₂ ∈ ZR := hj₂
      have hm1 : (phi j₁, j₁) ∈ M := by
        dsimp only [phi]
        rw [dif_pos hj₁']
        exact (hpartner j₁ hj₁').choose_spec.2
      have hm2 : (phi j₂, j₂) ∈ M := by
        dsimp only [phi]
        rw [dif_pos hj₂']
        exact (hpartner j₂ hj₂').choose_spec.2
      exact congrArg Prod.snd (matching_fst_inj hM_fst hm1 hm2 heq)
    have hle : ZR.card ≤ (ZL.erase i₀).card := Finset.card_le_card_of_injOn phi hphi_mem hphi_inj
    rw [Finset.card_erase_of_mem hi0ZL] at hle
    have hpos : 0 < ZL.card := Finset.card_pos.mpr ⟨i₀, hi0ZL⟩
    omega
  let α' : Fin p → ℕ := fun i => if i ∈ ZL then α i - 1 else α i
  let β' : Fin q → ℕ := fun j => if j ∈ ZR then β j + 1 else β j
  have hvalid' : ∀ i j, w i j ≤ α' i + β' j := by
    intro i j
    by_cases hi : i ∈ ZL
    · by_cases hj : j ∈ ZR
      · simp only [α', β', if_pos hi, if_pos hj]
        have hpos := hZL_pos i hi
        have hv := hvalid i j
        omega
      · simp only [α', β', if_pos hi, if_neg hj]
        have hv := hvalid i j
        by_cases hw0 : w i j = 0
        · omega
        · have hne : α i + β j ≠ w i j := by
            intro heq
            have ht : tight i j := ⟨by omega, heq⟩
            by_cases hijM : (i, j) ∈ M
            · have hi_ne : i ≠ i₀ := fun h => hi0M (Finset.mem_image.mpr ⟨(i, j), hijM, h⟩)
              have hR : Relation.ReflTransGen StepL i₀ i := (Finset.mem_filter.mp hi).2
              cases hR with
              | refl => exact hi_ne rfl
              | @tail b _ hRb hbi =>
                obtain ⟨j', htj', hnj'M, hij'M⟩ := hbi
                have hjeq : j' = j := congrArg Prod.snd (matching_fst_inj hM_fst hij'M hijM rfl)
                subst hjeq
                have hbZL : b ∈ ZL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRb⟩
                exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbZL, htj', hnj'M⟩)
            · exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, ht, hijM⟩)
          omega
    · by_cases hj : j ∈ ZR
      · simp only [α', β', if_neg hi, if_pos hj]; have := hvalid i j; omega
      · simp only [α', β', if_neg hi, if_neg hj]; exact hvalid i j
  have hsumα : (∑ i : Fin p, α' i) + ZL.card = ∑ i : Fin p, α i := by
    have h1 : ∀ i : Fin p, α' i + (if i ∈ ZL then 1 else 0) = α i := by
      intro i
      by_cases hi : i ∈ ZL
      · simp only [α', if_pos hi]; have := hZL_pos i hi; omega
      · simp only [α', if_neg hi, add_zero]
    calc (∑ i : Fin p, α' i) + ZL.card
        = (∑ i : Fin p, α' i) + ∑ i : Fin p, (if i ∈ ZL then 1 else 0) := by
          simp [Finset.sum_boole]
      _ = ∑ i : Fin p, (α' i + (if i ∈ ZL then 1 else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin p, α i := Finset.sum_congr rfl (fun i _ => h1 i)
  have hsumβ : ∑ j : Fin q, β' j = (∑ j : Fin q, β j) + ZR.card := by
    calc ∑ j : Fin q, β' j
        = ∑ j : Fin q, (β j + if j ∈ ZR then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ ZR <;> simp [β', hj]
      _ = (∑ j : Fin q, β j) + ∑ j : Fin q, (if j ∈ ZR then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ j : Fin q, β j) + ZR.card := by simp [Finset.sum_boole]
  have hle_min := hmin α' β' hvalid'
  omega

lemma egervary {p q : ℕ} (w : Fin p → Fin q → ℕ) (b : ℕ)
    (hb : ∀ M : Finset (Fin p × Fin q),
      (M.image Prod.fst).card = M.card →
      (M.image Prod.snd).card = M.card →
      (∑ x ∈ M, w x.1 x.2) ≤ b) :
    ∃ (α : Fin p → ℕ) (β : Fin q → ℕ),
      (∑ i : Fin p, α i) + (∑ j : Fin q, β j) ≤ b ∧
      ∀ i j, w i j ≤ α i + β j := by
  classical
  have hex : ∃ s : ℕ, ∃ (α : Fin p → ℕ) (β : Fin q → ℕ),
      (∀ i j, w i j ≤ α i + β j) ∧ (∑ i, α i) + (∑ j, β j) = s := by
    refine ⟨(∑ i : Fin p, ∑ j : Fin q, w i j) + 0, fun i => ∑ j : Fin q, w i j, fun _ => 0, ?_, by simp⟩
    intro i j
    simp only [add_zero]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let sMin := Nat.find hex
  obtain ⟨α, β, hvalid, hsum⟩ := Nat.find_spec hex
  have hmin : ∀ (α' : Fin p → ℕ) (β' : Fin q → ℕ), (∀ i j, w i j ≤ α' i + β' j) →
      (∑ i, α i) + (∑ j, β j) ≤ (∑ i, α' i) + (∑ j, β' j) := by
    intro α' β' hv'
    rw [hsum]
    exact Nat.find_min' hex ⟨α', β', hv', rfl⟩
  let goodM : Finset (Fin p × Fin q) → Prop := fun M =>
    (∀ x ∈ M, 0 < w x.1 x.2 ∧ α x.1 + β x.2 = w x.1 x.2) ∧
    (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card
  let score : Finset (Fin p × Fin q) → ℕ := fun M =>
    ((M.image Prod.fst).filter (fun i => 0 < α i)).card +
    ((M.image Prod.snd).filter (fun j => 0 < β j)).card
  have hbd : ∃ m : ℕ, ∀ M, goodM M → score M ≤ m := by
    refine ⟨p + q, fun M _ => ?_⟩
    have h1 : ((M.image Prod.fst).filter (fun i => 0 < α i)).card ≤ p :=
      (Finset.card_le_univ _).trans (by simp)
    have h2 : ((M.image Prod.snd).filter (fun j => 0 < β j)).card ≤ q :=
      (Finset.card_le_univ _).trans (by simp)
    dsimp only [score]
    omega
  let mMax := Nat.find hbd
  have hM_exists : ∃ M, goodM M ∧ ∀ M', goodM M' → score M' ≤ score M := by
    by_cases hm0 : mMax = 0
    · refine ⟨∅, ⟨by simp, by simp, by simp⟩, fun M' hM' => ?_⟩
      have := Nat.find_spec hbd M' hM'
      simp only [score, hm0] at this ⊢
      omega
    · have hnot : ¬ ∀ M, goodM M → score M ≤ mMax - 1 := Nat.find_min hbd (by omega : mMax - 1 < mMax)
      push Not at hnot
      obtain ⟨M, hM, hgt⟩ := hnot
      refine ⟨M, hM, fun M' hM' => ?_⟩
      have hle := Nat.find_spec hbd M' hM'
      omega
  obtain ⟨M, ⟨hM_tight, hM_fst, hM_snd⟩, hM_max⟩ := hM_exists
  have hcovL : ∀ i : Fin p, 0 < α i → i ∈ M.image Prod.fst :=
    max_score_covers_left w α β hvalid hmin M hM_tight hM_fst hM_snd
      (fun M' ht hf hs => hM_max M' ⟨ht, hf, hs⟩)
  have hcovR : ∀ j : Fin q, 0 < β j → j ∈ M.image Prod.snd := by
    let wT : Fin q → Fin p → ℕ := fun j i => w i j
    let MT : Finset (Fin q × Fin p) := M.image Prod.swap
    have hMT_card : MT.card = M.card := Finset.card_image_of_injective _ Prod.swap_injective
    have hMT_fst_eq : MT.image Prod.fst = M.image Prod.snd := by
      ext j; simp [MT, Prod.swap]
    have hMT_snd_eq : MT.image Prod.snd = M.image Prod.fst := by
      ext i; simp [MT, Prod.swap]
    have hres := max_score_covers_left wT β α
      (fun j i => by simpa [wT, add_comm] using hvalid i j)
      (fun β' α' hv' => by
        have := hmin α' β' (fun i j => by simpa [wT, add_comm] using hv' j i)
        omega)
      MT
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have ht := hM_tight x hx
        simpa [wT, Prod.swap, add_comm] using ht)
      (by rw [hMT_fst_eq, hM_snd, hMT_card])
      (by rw [hMT_snd_eq, hM_fst, hMT_card])
      (fun M' ht hf hs => by
        let M'' := M'.image Prod.swap
        have hM''_card : M''.card = M'.card := Finset.card_image_of_injective _ Prod.swap_injective
        have hM''_fst : M''.image Prod.fst = M'.image Prod.snd := by ext i; simp [M'', Prod.swap]
        have hM''_snd : M''.image Prod.snd = M'.image Prod.fst := by ext j; simp [M'', Prod.swap]
        have hle := hM_max M'' ⟨fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hty := ht y hy
          simpa [wT, Prod.swap, add_comm] using hty,
          by rw [hM''_fst, hs, hM''_card],
          by rw [hM''_snd, hf, hM''_card]⟩
        simp only [score, hM''_fst, hM''_snd, hMT_fst_eq, hMT_snd_eq] at hle ⊢
        omega)
    intro j hj
    rw [← hMT_fst_eq]
    exact hres j hj
  have hsumL : ∑ i : Fin p, α i = ∑ x ∈ M, α x.1 := by
    have hsub : ∑ i : Fin p, α i = ∑ i ∈ M.image Prod.fst, α i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hiM
      by_contra hne
      exact hiM (hcovL i (by omega))
    rw [hsub, Finset.sum_image (fun x hx y hy heq => matching_fst_inj hM_fst hx hy heq)]
  have hsumR : ∑ j : Fin q, β j = ∑ x ∈ M, β x.2 := by
    have hsub : ∑ j : Fin q, β j = ∑ j ∈ M.image Prod.snd, β j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hjM
      by_contra hne
      exact hjM (hcovR j (by omega))
    rw [hsub, Finset.sum_image (fun x hx y hy heq => matching_snd_inj hM_snd hx hy heq)]
  refine ⟨α, β, ?_, hvalid⟩
  calc (∑ i : Fin p, α i) + (∑ j : Fin q, β j)
      = (∑ x ∈ M, α x.1) + (∑ x ∈ M, β x.2) := by rw [hsumL, hsumR]
    _ = ∑ x ∈ M, (α x.1 + β x.2) := (Finset.sum_add_distrib).symm
    _ = ∑ x ∈ M, w x.1 x.2 := Finset.sum_congr rfl (fun x hx => (hM_tight x hx).2)
    _ ≤ b := hb M hM_fst hM_snd

-- Adapted from lean/PEqualNP/Outside/L_pcx_558.lean at de5642ae442b80cb12ff3301695207d136580cf3.
-- The rectangle characterizations quantify over subsets on both sides.

def CycleSub {n : ℕ} (W : Finset (Fin n × Fin n)) : Submodule ℚ (Fin n × Fin n → ℚ) :=
  ⟨⟨⟨{ v | (∀ e, e ∉ W → v e = 0) ∧
    (∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0) ∧
    (∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0) }, by
      rintro u v ⟨huW, huR, huC⟩ ⟨hvW, hvR, hvC⟩
      refine ⟨fun e he => by simp [huW e he, hvW e he],
        fun r => by simp [Finset.sum_add_distrib, huR r, hvR r],
        fun c => by simp [Finset.sum_add_distrib, huC c, hvC c]⟩⟩,
    ⟨fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩⟩, by
      rintro s v ⟨hvW, hvR, hvC⟩
      refine ⟨fun e he => by simp [hvW e he],
        fun r => by simp [← Finset.mul_sum, hvR r],
        fun c => by simp [← Finset.mul_sum, hvC c]⟩⟩

lemma forest_no_nonzero_flow {n : ℕ} (W K : Finset (Fin n × Fin n))
    (hforest : ∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card)
    (v : Fin n × Fin n → ℚ)
    (hvW : ∀ e, e ∉ W → v e = 0)
    (hvK : ∀ e ∈ K, v e = 0)
    (hvR : ∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0)
    (hvC : ∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0) :
    ∀ e, v e = 0 := by
  classical
  let Z : Finset (Fin n × Fin n) := W.filter (fun e => v e ≠ 0)
  by_contra hnot
  push Not at hnot
  obtain ⟨e₀, he₀⟩ := hnot
  have he₀W : e₀ ∈ W := by
    by_contra h
    exact he₀ (hvW e₀ h)
  have hZne : Z.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀W, he₀⟩⟩
  have hZsub : Z ⊆ W \ K := by
    intro e he
    obtain ⟨heW, hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨heW, fun heK => hve (hvK e heK)⟩
  have hlt := hforest Z hZsub hZne
  have hsumR : ∑ r ∈ Z.image Prod.fst, (Z.filter (fun e => e.1 = r)).card = Z.card := by
    simpa [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Z) (t := Z.image Prod.fst)
      (fun e he => Finset.mem_image_of_mem _ he)] using
      (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Z) (t := Z.image Prod.fst)
        (fun e he => Finset.mem_image_of_mem _ he)).symm
  have hsumC : ∑ c ∈ Z.image Prod.snd, (Z.filter (fun e => e.2 = c)).card = Z.card := by
    simpa [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Z) (t := Z.image Prod.snd)
      (fun e he => Finset.mem_image_of_mem _ he)] using
      (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Z) (t := Z.image Prod.snd)
        (fun e he => Finset.mem_image_of_mem _ he)).symm
  have hex_deg1 : (∃ r ∈ Z.image Prod.fst, (Z.filter (fun e => e.1 = r)).card = 1) ∨
      (∃ c ∈ Z.image Prod.snd, (Z.filter (fun e => e.2 = c)).card = 1) := by
    by_contra hno
    push Not at hno
    have hR2 : ∀ r ∈ Z.image Prod.fst, 2 ≤ (Z.filter (fun e => e.1 = r)).card := by
      intro r hr
      obtain ⟨e, heZ, rfl⟩ := Finset.mem_image.mp hr
      have hpos : 0 < (Z.filter (fun x => x.1 = e.1)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heZ, rfl⟩⟩
      have hne1 := hno.1 e.1 hr
      omega
    have hC2 : ∀ c ∈ Z.image Prod.snd, 2 ≤ (Z.filter (fun e => e.2 = c)).card := by
      intro c hc
      obtain ⟨e, heZ, rfl⟩ := Finset.mem_image.mp hc
      have hpos : 0 < (Z.filter (fun x => x.2 = e.2)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heZ, rfl⟩⟩
      have hne1 := hno.2 e.2 hc
      omega
    have h1 : 2 * (Z.image Prod.fst).card ≤ Z.card := by
      rw [← hsumR]
      calc 2 * (Z.image Prod.fst).card = ∑ _ ∈ Z.image Prod.fst, 2 := by simp [mul_comm]
        _ ≤ ∑ r ∈ Z.image Prod.fst, (Z.filter (fun e => e.1 = r)).card := Finset.sum_le_sum hR2
    have h2 : 2 * (Z.image Prod.snd).card ≤ Z.card := by
      rw [← hsumC]
      calc 2 * (Z.image Prod.snd).card = ∑ _ ∈ Z.image Prod.snd, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Z.image Prod.snd, (Z.filter (fun e => e.2 = c)).card := Finset.sum_le_sum hC2
    omega
  rcases hex_deg1 with ⟨r, _, hr1⟩ | ⟨c, _, hc1⟩
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hr1
    have heF : e ∈ Z.filter (fun x => x.1 = r) := by rw [he_eq]; exact Finset.mem_singleton_self _
    obtain ⟨heZ, her⟩ := Finset.mem_filter.mp heF
    have hve : v e ≠ 0 := (Finset.mem_filter.mp heZ).2
    have hzero : ∀ c' : Fin n, c' ≠ e.2 → v (r, c') = 0 := by
      intro c' hc'
      by_contra hnz
      have hW' : (r, c') ∈ W := by by_contra h; exact hnz (hvW (r, c') h)
      have hmem : (r, c') ∈ Z.filter (fun x => x.1 = r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hW', hnz⟩, rfl⟩
      rw [he_eq, Finset.mem_singleton] at hmem
      exact hc' (congrArg Prod.snd hmem)
    have hsum : ∑ c' : Fin n, v (r, c') = v (r, e.2) :=
      Finset.sum_eq_single e.2 (fun c' _ hc' => hzero c' hc') (fun h => absurd (Finset.mem_univ _) h)
    have hr0 := hvR r
    rw [hsum, ← her] at hr0
    exact hve hr0
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hc1
    have heF : e ∈ Z.filter (fun x => x.2 = c) := by rw [he_eq]; exact Finset.mem_singleton_self _
    obtain ⟨heZ, hec⟩ := Finset.mem_filter.mp heF
    have hve : v e ≠ 0 := (Finset.mem_filter.mp heZ).2
    have hzero : ∀ r' : Fin n, r' ≠ e.1 → v (r', c) = 0 := by
      intro r' hr'
      by_contra hnz
      have hW' : (r', c) ∈ W := by by_contra h; exact hnz (hvW (r', c) h)
      have hmem : (r', c) ∈ Z.filter (fun x => x.2 = c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hW', hnz⟩, rfl⟩
      rw [he_eq, Finset.mem_singleton] at hmem
      exact hr' (congrArg Prod.fst hmem)
    have hsum : ∑ r' : Fin n, v (r', c) = v (e.1, c) :=
      Finset.sum_eq_single e.1 (fun r' _ hr' => hzero r' hr') (fun h => absurd (Finset.mem_univ _) h)
    have hc0 := hvC c
    rw [hsum, ← hec] at hc0
    exact hve hc0

lemma span_eq_top_of_finrank_le {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {ι : Type*} [Fintype ι] (b : ι → V) (hli : LinearIndependent ℚ b)
    (hfin : Module.finrank ℚ V ≤ Fintype.card ι) :
    ∀ x : V, ∃ f : ι → ℚ, ∑ i, f i • b i = x := by
  intro x
  rw [← Submodule.mem_span_range_iff_exists_fun]
  by_contra hnot
  let b' : Option ι → V := fun o => Option.casesOn o x b
  have hli' : LinearIndependent ℚ b' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g none • x + ∑ i : ι, g (some i) • b i = 0 := by
      simpa [b', Fintype.sum_option] using hg
    have hgn : g none = 0 := by
      by_contra hnz
      apply hnot
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => -(g none)⁻¹ * g (some i), ?_⟩
      have h1 : g none • x = -(∑ i : ι, g (some i) • b i) := eq_neg_of_add_eq_zero_left hg'
      have h2 : x = (g none)⁻¹ • -(∑ i : ι, g (some i) • b i) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hnz, one_smul]
      rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [smul_smul, neg_mul, neg_smul]
    rw [hgn, zero_smul, zero_add] at hg'
    have hgs : ∀ i : ι, g (some i) = 0 := Fintype.linearIndependent_iff.mp hli _ hg'
    intro o
    cases o with
    | none => exact hgn
    | some i => exact hgs i
  have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range b')) = Fintype.card (Option ι) :=
    finrank_span_eq_card hli'
  have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range b')) ≤ Module.finrank ℚ V :=
    Submodule.finrank_le _
  have h3 : Fintype.card (Option ι) = Fintype.card ι + 1 := Fintype.card_option
  omega

def permInd {n : ℕ} (a : Equiv.Perm (Fin n)) : Fin n × Fin n → ℚ :=
  fun e => if e.2 = a e.1 then 1 else 0

lemma permInd_eq_one_iff {n : ℕ} (a : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    permInd a e = 1 ↔ e ∈ Finset.univ.image (fun r : Fin n => (r, a r)) := by
  simp only [permInd, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases he : e.2 = a e.1
    · exact ⟨e.1, Prod.ext rfl he.symm⟩
    · simp [he] at h
  · rintro ⟨r, hr⟩
    have h1 : e.1 = r := (congrArg Prod.fst hr).symm
    have h2 : e.2 = a r := (congrArg Prod.snd hr).symm
    simp [h1, h2]

lemma permInd_eq_zero_iff {n : ℕ} (a : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    permInd a e = 0 ↔ e ∉ Finset.univ.image (fun r : Fin n => (r, a r)) := by
  by_cases h : e.2 = a e.1
  · simp only [permInd, if_pos h, one_ne_zero, false_iff, not_not]
    exact Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩
  · simp only [permInd, if_neg h, true_iff]
    intro hm
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    have h1 : e.1 = r := (congrArg Prod.fst hr).symm
    have h2 : e.2 = a r := (congrArg Prod.snd hr).symm
    exact h (h2.trans (congrArg a h1.symm))

lemma permInd_row_sum {n : ℕ} (a : Equiv.Perm (Fin n)) (r : Fin n) :
    ∑ c : Fin n, permInd a (r, c) = 1 := by
  simp [permInd]

lemma permInd_col_sum {n : ℕ} (a : Equiv.Perm (Fin n)) (c : Fin n) :
    ∑ r : Fin n, permInd a (r, c) = 1 := by
  rw [Finset.sum_eq_single (a.symm c)]
  · simp [permInd]
  · intro r _ hr
    have hne : c ≠ a r := fun h => hr (by rw [h, Equiv.symm_apply_apply])
    simp [permInd, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma board_rect_char {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
    (F K : Finset (Fin n × Fin n))
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hDdisj : Disjoint (Finset.univ.image L) (Finset.univ.image R))
    (hFdisj : Disjoint F (Finset.univ.image L ∪ Finset.univ.image R))
    (hKW : K ⊆ F ∪ (Finset.univ.image L ∪ Finset.univ.image R))
    (hKcard : K.card ≤ p + q - 2)
    (hforest : ∀ Z : Finset (Fin n × Fin n),
      Z ⊆ (F ∪ (Finset.univ.image L ∪ Finset.univ.image R)) \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card)
    (hpair : ∀ i j, ∃ a : Equiv.Perm (Fin n),
      Finset.univ.image (fun r : Fin n => (r, a r)) ⊆ F ∪ (Finset.univ.image L ∪ Finset.univ.image R) ∧
      Finset.univ.image (fun r : Fin n => (r, a r)) ∩ Finset.univ.image L = {L i} ∧
      Finset.univ.image (fun r : Fin n => (r, a r)) ∩ Finset.univ.image R = {R j}) :
    (∀ H : Finset (Fin n × Fin n),
      ∃ (A : Finset (Fin p)) (B : Finset (Fin q)),
        ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
          (∃ a : Equiv.Perm (Fin n),
            Finset.univ.image (fun r : Fin n => (r, a r)) ⊆
              (F ∪ (X.image L ∪ Y.image R)) ∩ H) ↔ (∃ i ∈ X, i ∈ A) ∧ (∃ j ∈ Y, j ∈ B)) ∧
    (∀ (A : Finset (Fin p)) (B : Finset (Fin q)),
      ∃ H : Finset (Fin n × Fin n),
        ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
          (∃ a : Equiv.Perm (Fin n),
            Finset.univ.image (fun r : Fin n => (r, a r)) ⊆
              (F ∪ (X.image L ∪ Y.image R)) ∩ H) ↔ (∃ i ∈ X, i ∈ A) ∧ (∃ j ∈ Y, j ∈ B)) := by
  classical
  let DL := Finset.univ.image L
  let DR := Finset.univ.image R
  let W := F ∪ (DL ∪ DR)
  let cells := fun a : Equiv.Perm (Fin n) => Finset.univ.image (fun r : Fin n => (r, a r))
  have hpair_mem : ∀ (a : Equiv.Perm (Fin n)), cells a ⊆ W →
      ∀ (b : Equiv.Perm (Fin n)), cells b ⊆ W →
      permInd a - permInd b ∈ CycleSub W := by
    intro a ha b hb
    refine ⟨fun e heW => ?_, fun r => ?_, fun c => ?_⟩
    · have ha0 : permInd a e = 0 := (permInd_eq_zero_iff a e).mpr (fun h => heW (ha h))
      have hb0 : permInd b e = 0 := (permInd_eq_zero_iff b e).mpr (fun h => heW (hb h))
      simp [ha0, hb0]
    · simp [Finset.sum_sub_distrib, permInd_row_sum]
    · simp [Finset.sum_sub_distrib, permInd_col_sum]
  let i0 : Fin p := ⟨0, hp⟩
  let j0 : Fin q := ⟨0, hq⟩
  let ap : Fin p → Fin q → Equiv.Perm (Fin n) := fun i j => (hpair i j).choose
  have hap_W : ∀ i j, cells (ap i j) ⊆ W := fun i j => (hpair i j).choose_spec.1
  have hap_DL : ∀ i j, cells (ap i j) ∩ DL = {L i} := fun i j => (hpair i j).choose_spec.2.1
  have hap_DR : ∀ i j, cells (ap i j) ∩ DR = {R j} := fun i j => (hpair i j).choose_spec.2.2
  have hap_L : ∀ i j i', permInd (ap i j) (L i') = if i' = i then 1 else 0 := by
    intro i j i'
    by_cases h : i' = i
    · subst h
      rw [if_pos rfl, permInd_eq_one_iff]
      have : L i' ∈ cells (ap i' j) ∩ DL := by rw [hap_DL]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp this).1
    · rw [if_neg h, permInd_eq_zero_iff]
      intro hmem
      have : L i' ∈ cells (ap i j) ∩ DL := Finset.mem_inter.mpr ⟨hmem, Finset.mem_image_of_mem L (Finset.mem_univ i')⟩
      rw [hap_DL, Finset.mem_singleton] at this
      exact h (hL this)
  have hap_R : ∀ i j j', permInd (ap i j) (R j') = if j' = j then 1 else 0 := by
    intro i j j'
    by_cases h : j' = j
    · subst h
      rw [if_pos rfl, permInd_eq_one_iff]
      have : R j' ∈ cells (ap i j') ∩ DR := by rw [hap_DR]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp this).1
    · rw [if_neg h, permInd_eq_zero_iff]
      intro hmem
      have : R j' ∈ cells (ap i j) ∩ DR := Finset.mem_inter.mpr ⟨hmem, Finset.mem_image_of_mem R (Finset.mem_univ j')⟩
      rw [hap_DR, Finset.mem_singleton] at this
      exact h (hR this)
  let resK : CycleSub W →ₗ[ℚ] ({ e // e ∈ K } → ℚ) :=
    { toFun := fun v e => v.1 e.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hresK_inj : Function.Injective resK := by
    intro u v huv
    apply Subtype.ext
    funext e
    have hdiff : ∀ e, (u.1 - v.1) e = 0 := by
      have hmem := (CycleSub W).sub_mem u.2 v.2
      exact forest_no_nonzero_flow W K hforest (u.1 - v.1) hmem.1
        (fun e heK => by
          have := congrFun huv ⟨e, heK⟩
          simp only [resK, LinearMap.coe_mk, AddHom.coe_mk] at this
          simp [this])
        hmem.2.1 hmem.2.2
    have := hdiff e
    simp only [Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hfin_le : Module.finrank ℚ (CycleSub W) ≤ Fintype.card (Fin (p - 1) ⊕ Fin (q - 1)) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hresK_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let a00 := ap i0 j0
  let bvec : (Fin (p - 1) ⊕ Fin (q - 1)) → CycleSub W := fun idx =>
    match idx with
    | Sum.inl k => ⟨permInd (ap ⟨k.val + 1, by omega⟩ j0) - permInd a00,
        hpair_mem _ (hap_W _ _) _ (hap_W _ _)⟩
    | Sum.inr k => ⟨permInd (ap i0 ⟨k.val + 1, by omega⟩) - permInd a00,
        hpair_mem _ (hap_W _ _) _ (hap_W _ _)⟩
  have hbvec_L : ∀ idx (k : Fin (p - 1)), (bvec idx).1 (L ⟨k.val + 1, by omega⟩) =
      if idx = Sum.inl k then 1 else 0 := by
    intro idx k
    cases idx with
    | inl k' =>
      simp only [bvec, a00, Pi.sub_apply, hap_L, Sum.inl.injEq]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin p) ≠ i0 := fun h => by
        have := congrArg Fin.val h; simp [i0] at this
      rw [if_neg hne0, sub_zero]
      by_cases hk : k' = k
      · subst hk; simp
      · have hne : (⟨k.val + 1, by omega⟩ : Fin p) ≠ ⟨k'.val + 1, by omega⟩ := fun h =>
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hk, hne]
    | inr k' =>
      simp only [bvec, a00, Pi.sub_apply, hap_L, reduceCtorEq, ite_false]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin p) ≠ i0 := fun h => by
        have := congrArg Fin.val h; simp [i0] at this
      simp [hne0]
  have hbvec_R : ∀ idx (k : Fin (q - 1)), (bvec idx).1 (R ⟨k.val + 1, by omega⟩) =
      if idx = Sum.inr k then 1 else 0 := by
    intro idx k
    cases idx with
    | inl k' =>
      simp only [bvec, a00, Pi.sub_apply, hap_R, reduceCtorEq, ite_false]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin q) ≠ j0 := fun h => by
        have := congrArg Fin.val h; simp [j0] at this
      simp [hne0]
    | inr k' =>
      simp only [bvec, a00, Pi.sub_apply, hap_R, Sum.inr.injEq]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin q) ≠ j0 := fun h => by
        have := congrArg Fin.val h; simp [j0] at this
      rw [if_neg hne0, sub_zero]
      by_cases hk : k' = k
      · subst hk; simp
      · have hne : (⟨k.val + 1, by omega⟩ : Fin q) ≠ ⟨k'.val + 1, by omega⟩ := fun h =>
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hk, hne]
  have hcoe_sum : ∀ (g : (Fin (p - 1) ⊕ Fin (q - 1)) → ℚ) (e : Fin n × Fin n),
      (∑ x, g x • bvec x).1 e = ∑ x, g x * (bvec x).1 e := by
    intro g e
    have h1 : ∀ S : Finset (Fin (p - 1) ⊕ Fin (q - 1)),
        (∑ x ∈ S, g x • bvec x).1 e = ∑ x ∈ S, g x * (bvec x).1 e := by
      intro S
      refine Finset.induction_on S (by simp) (fun x S' hx ih => ?_)
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      change (g x • bvec x).1 e + (∑ y ∈ S', g y • bvec y).1 e = _
      rw [ih]
      rfl
    exact h1 Finset.univ
  have hli : LinearIndependent ℚ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg idx
    cases idx with
    | inl k =>
      have h0 : (∑ x, g x • bvec x).1 (L ⟨k.val + 1, by omega⟩) = 0 := by rw [hg]; rfl
      rw [hcoe_sum] at h0
      simp only [hbvec_L, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
    | inr k =>
      have h0 : (∑ x, g x • bvec x).1 (R ⟨k.val + 1, by omega⟩) = 0 := by rw [hg]; rfl
      rw [hcoe_sum] at h0
      simp only [hbvec_R, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
  have hspan : ∀ z : CycleSub W, ∃ f : (Fin (p - 1) ⊕ Fin (q - 1)) → ℚ, ∑ idx, f idx • bvec idx = z :=
    span_eq_top_of_finrank_le bvec hli hfin_le
  have hbvec_sumL : ∀ idx, ∑ i : Fin p, (bvec idx).1 (L i) = 0 := by
    intro idx
    cases idx with
    | inl k => simp [bvec, a00, hap_L]
    | inr k => simp [bvec, a00, hap_L]
  have hbvec_sumR : ∀ idx, ∑ j : Fin q, (bvec idx).1 (R j) = 0 := by
    intro idx
    cases idx with
    | inl k => simp [bvec, a00, hap_R]
    | inr k => simp [bvec, a00, hap_R]
  have hperm_decomp : ∀ a : Equiv.Perm (Fin n), cells a ⊆ W →
      ∃ i : Fin p, ∃ j : Fin q,
        cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j} ∧
        ∀ e, permInd a e = permInd (ap i j0) e + permInd (ap i0 j) e - permInd a00 e := by
    intro a haW
    let z : CycleSub W := ⟨permInd a - permInd a00, hpair_mem a haW a00 (hap_W i0 j0)⟩
    obtain ⟨f, hf⟩ := hspan z
    have hze : ∀ e, z.1 e = ∑ idx, f idx * (bvec idx).1 e := by
      intro e
      rw [← hf, hcoe_sum]
    have hsumL1 : ∑ i : Fin p, permInd a (L i) = 1 := by
      have h0 : ∑ i : Fin p, z.1 (L i) = 0 := by
        calc ∑ i : Fin p, z.1 (L i)
            = ∑ i : Fin p, ∑ idx, f idx * (bvec idx).1 (L i) := Finset.sum_congr rfl (fun i _ => hze (L i))
          _ = ∑ idx, ∑ i : Fin p, f idx * (bvec idx).1 (L i) := Finset.sum_comm
          _ = ∑ idx, f idx * ∑ i : Fin p, (bvec idx).1 (L i) := Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
          _ = 0 := by simp [hbvec_sumL]
      have h1 : ∑ i : Fin p, permInd a00 (L i) = 1 := by simp [a00, hap_L]
      have h2 : ∑ i : Fin p, z.1 (L i) = (∑ i : Fin p, permInd a (L i)) - ∑ i : Fin p, permInd a00 (L i) := by
        simp [z, Finset.sum_sub_distrib]
      linarith
    have hsumR1 : ∑ j : Fin q, permInd a (R j) = 1 := by
      have h0 : ∑ j : Fin q, z.1 (R j) = 0 := by
        calc ∑ j : Fin q, z.1 (R j)
            = ∑ j : Fin q, ∑ idx, f idx * (bvec idx).1 (R j) := Finset.sum_congr rfl (fun j _ => hze (R j))
          _ = ∑ idx, ∑ j : Fin q, f idx * (bvec idx).1 (R j) := Finset.sum_comm
          _ = ∑ idx, f idx * ∑ j : Fin q, (bvec idx).1 (R j) := Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
          _ = 0 := by simp [hbvec_sumR]
      have h1 : ∑ j : Fin q, permInd a00 (R j) = 1 := by simp [a00, hap_R]
      have h2 : ∑ j : Fin q, z.1 (R j) = (∑ j : Fin q, permInd a (R j)) - ∑ j : Fin q, permInd a00 (R j) := by
        simp [z, Finset.sum_sub_distrib]
      linarith
    have hcardL : (Finset.univ.filter (fun i : Fin p => L i ∈ cells a)).card = 1 := by
      have hcast : ((Finset.univ.filter (fun i : Fin p => L i ∈ cells a)).card : ℚ) = 1 := by
        rw [← hsumL1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hm : L i ∈ cells a
        · rw [if_pos hm, (permInd_eq_one_iff a (L i)).mpr hm]
        · rw [if_neg hm, (permInd_eq_zero_iff a (L i)).mpr hm]
      exact_mod_cast hcast
    have hcardR : (Finset.univ.filter (fun j : Fin q => R j ∈ cells a)).card = 1 := by
      have hcast : ((Finset.univ.filter (fun j : Fin q => R j ∈ cells a)).card : ℚ) = 1 := by
        rw [← hsumR1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hm : R j ∈ cells a
        · rw [if_pos hm, (permInd_eq_one_iff a (R j)).mpr hm]
        · rw [if_neg hm, (permInd_eq_zero_iff a (R j)).mpr hm]
      exact_mod_cast hcast
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcardL
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcardR
    have hi_iff : ∀ i' : Fin p, L i' ∈ cells a ↔ i' = i := by
      intro i'
      have := Finset.ext_iff.mp hi_eq i'
      simpa using this
    have hj_iff : ∀ j' : Fin q, R j' ∈ cells a ↔ j' = j := by
      intro j'
      have := Finset.ext_iff.mp hj_eq j'
      simpa using this
    have hDL_eq : cells a ∩ DL = {L i} := by
      ext e
      simp only [DL, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hea, ⟨i', rfl⟩⟩
        rw [(hi_iff i').mp hea]
      · rintro rfl
        exact ⟨(hi_iff i).mpr rfl, ⟨i, rfl⟩⟩
    have hDR_eq : cells a ∩ DR = {R j} := by
      ext e
      simp only [DR, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hea, ⟨j', rfl⟩⟩
        rw [(hj_iff j').mp hea]
      · rintro rfl
        exact ⟨(hj_iff j).mpr rfl, ⟨j, rfl⟩⟩
    have hfL : ∀ k : Fin (p - 1), f (Sum.inl k) = if k.val + 1 = i.val then 1 else 0 := by
      intro k
      have h1 := hze (L ⟨k.val + 1, by omega⟩)
      simp only [hbvec_L, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      rw [← h1]
      simp only [z, Pi.sub_apply, a00, hap_L]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin p) ≠ i0 := fun h => by
        have := congrArg Fin.val h; simp [i0] at this
      rw [if_neg hne0, sub_zero]
      by_cases hk : k.val + 1 = i.val
      · rw [if_pos hk, (permInd_eq_one_iff a _).mpr ((hi_iff _).mpr (Fin.ext hk))]
      · rw [if_neg hk, (permInd_eq_zero_iff a _).mpr (fun h => hk (congrArg Fin.val ((hi_iff _).mp h)))]
    have hfR : ∀ k : Fin (q - 1), f (Sum.inr k) = if k.val + 1 = j.val then 1 else 0 := by
      intro k
      have h1 := hze (R ⟨k.val + 1, by omega⟩)
      simp only [hbvec_R, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      rw [← h1]
      simp only [z, Pi.sub_apply, a00, hap_R]
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin q) ≠ j0 := fun h => by
        have := congrArg Fin.val h; simp [j0] at this
      rw [if_neg hne0, sub_zero]
      by_cases hk : k.val + 1 = j.val
      · rw [if_pos hk, (permInd_eq_one_iff a _).mpr ((hj_iff _).mpr (Fin.ext hk))]
      · rw [if_neg hk, (permInd_eq_zero_iff a _).mpr (fun h => hk (congrArg Fin.val ((hj_iff _).mp h)))]
    refine ⟨i, j, hDL_eq, hDR_eq, fun e => ?_⟩
    have h1 := hze e
    rw [Fintype.sum_sum_type] at h1
    have hsum1 : ∑ k : Fin (p - 1), f (Sum.inl k) * (bvec (Sum.inl k)).1 e =
        permInd (ap i j0) e - permInd a00 e := by
      by_cases hi0 : i.val = 0
      · have hieq : i = i0 := Fin.ext hi0
        rw [hieq, sub_self]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hfL k, if_neg (by omega), zero_mul]
      · let ki : Fin (p - 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single ki]
        · have hk1 : ki.val + 1 = i.val := by simp [ki]; omega
          rw [hfL ki, if_pos hk1, one_mul]
          have hfin : (⟨ki.val + 1, by omega⟩ : Fin p) = i := Fin.ext hk1
          simp [bvec, hfin]
        · intro k _ hkne
          rw [hfL k, if_neg (fun heq => hkne (Fin.ext (by simp [ki]; omega))), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ k : Fin (q - 1), f (Sum.inr k) * (bvec (Sum.inr k)).1 e =
        permInd (ap i0 j) e - permInd a00 e := by
      by_cases hj0 : j.val = 0
      · have hjeq : j = j0 := Fin.ext hj0
        rw [hjeq, sub_self]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hfR k, if_neg (by omega), zero_mul]
      · let kj : Fin (q - 1) := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single kj]
        · have hk1 : kj.val + 1 = j.val := by simp [kj]; omega
          rw [hfR kj, if_pos hk1, one_mul]
          have hfin : (⟨kj.val + 1, by omega⟩ : Fin q) = j := Fin.ext hk1
          simp [bvec, hfin]
        · intro k _ hkne
          rw [hfR k, if_neg (fun heq => hkne (Fin.ext (by simp [kj]; omega))), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2] at h1
    simp only [z, Pi.sub_apply] at h1
    linarith
  have hap_formula : ∀ i j e, permInd (ap i j) e = permInd (ap i j0) e + permInd (ap i0 j) e - permInd a00 e := by
    intro i j e
    obtain ⟨i', j', hDL', hDR', hform⟩ := hperm_decomp (ap i j) (hap_W i j)
    have hi' : i' = i := by
      have : L i' ∈ ({L i} : Finset (Fin n × Fin n)) := by rw [← hap_DL i j, hDL']; exact Finset.mem_singleton_self _
      exact hL (Finset.mem_singleton.mp this)
    have hj' : j' = j := by
      have : R j' ∈ ({R j} : Finset (Fin n × Fin n)) := by rw [← hap_DR i j, hDR']; exact Finset.mem_singleton_self _
      exact hR (Finset.mem_singleton.mp this)
    subst hi'; subst hj'
    exact hform e
  have hcells_eq : ∀ (a : Equiv.Perm (Fin n)) (i : Fin p) (j : Fin q),
      cells a ⊆ W → cells a ∩ DL = {L i} → cells a ∩ DR = {R j} → cells a = cells (ap i j) := by
    intro a i j haW hDL' hDR'
    obtain ⟨i', j', hDLi, hDRj, hform⟩ := hperm_decomp a haW
    have hi' : i' = i := by
      have : L i' ∈ ({L i} : Finset (Fin n × Fin n)) := by rw [← hDL', hDLi]; exact Finset.mem_singleton_self _
      exact hL (Finset.mem_singleton.mp this)
    have hj' : j' = j := by
      have : R j' ∈ ({R j} : Finset (Fin n × Fin n)) := by rw [← hDR', hDRj]; exact Finset.mem_singleton_self _
      exact hR (Finset.mem_singleton.mp this)
    subst i'; subst j'
    ext e
    rw [← permInd_eq_one_iff a e, ← permInd_eq_one_iff (ap i j) e, hform e, hap_formula i j e]
  have hsubset_iff : ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)) i j,
      cells (ap i j) ⊆ F ∪ (X.image L ∪ Y.image R) ↔ i ∈ X ∧ j ∈ Y := by
    intro X Y i j
    constructor
    · intro hsub
      have hLi : L i ∈ cells (ap i j) := (Finset.mem_inter.mp (by rw [hap_DL]; exact Finset.mem_singleton_self _)).1
      have hRj : R j ∈ cells (ap i j) := (Finset.mem_inter.mp (by rw [hap_DR]; exact Finset.mem_singleton_self _)).1
      have hLiH := hsub hLi
      have hRjH := hsub hRj
      simp only [Finset.mem_union, Finset.mem_image] at hLiH hRjH
      constructor
      · rcases hLiH with hF | ⟨i', hi'X, heq⟩ | ⟨j', _, heq⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_univ i)))
            (Finset.disjoint_left.mp hFdisj hF)
        · rwa [← hL heq]
        · exact absurd (heq ▸ Finset.mem_image_of_mem R (Finset.mem_univ j'))
            (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i)))
      · rcases hRjH with hF | ⟨i', _, heq⟩ | ⟨j', hj'Y, heq⟩
        · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_univ j)))
            (Finset.disjoint_left.mp hFdisj hF)
        · exact absurd (heq.symm ▸ Finset.mem_image_of_mem R (Finset.mem_univ j))
            (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i')))
        · rwa [← hR heq]
    · rintro ⟨hiX, hjY⟩ e he
      have heW := hap_W i j he
      simp only [W, DL, DR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at heW ⊢
      rcases heW with hF | ⟨i', rfl⟩ | ⟨j', rfl⟩
      · exact Or.inl hF
      · right; left
        have : L i' ∈ cells (ap i j) ∩ DL := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem L (Finset.mem_univ i')⟩
        rw [hap_DL i j, Finset.mem_singleton] at this
        exact ⟨i, hiX, this.symm⟩
      · right; right
        have : R j' ∈ cells (ap i j) ∩ DR := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem R (Finset.mem_univ j')⟩
        rw [hap_DR i j, Finset.mem_singleton] at this
        exact ⟨j, hjY, this.symm⟩
  have hhit_iff_ap : ∀ (H : Finset (Fin n × Fin n)) (X : Finset (Fin p)) (Y : Finset (Fin q)),
      (∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H) ↔
      ∃ i ∈ X, ∃ j ∈ Y, cells (ap i j) ⊆ H := by
    intro H X Y
    constructor
    · rintro ⟨a, ha⟩
      have haXY : cells a ⊆ F ∪ (X.image L ∪ Y.image R) := ha.trans Finset.inter_subset_left
      have haW : cells a ⊆ W := by
        intro e he
        have hm := haXY he
        simp only [W, DL, DR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm ⊢
        rcases hm with hF | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, rfl⟩)
      obtain ⟨i, j, hDL', hDR', _⟩ := hperm_decomp a haW
      have heq_cells := hcells_eq a i j haW hDL' hDR'
      rw [heq_cells] at haXY ha
      obtain ⟨hiX, hjY⟩ := (hsubset_iff X Y i j).mp haXY
      exact ⟨i, hiX, j, hjY, ha.trans Finset.inter_subset_right⟩
    · rintro ⟨i, hiX, j, hjY, hsub⟩
      exact ⟨ap i j, Finset.subset_inter ((hsubset_iff X Y i j).mpr ⟨hiX, hjY⟩) hsub⟩
  constructor
  · intro H
    let A : Finset (Fin p) := Finset.univ.filter (fun i => ∃ j, cells (ap i j) ⊆ H)
    let B : Finset (Fin q) := Finset.univ.filter (fun j => ∃ i, cells (ap i j) ⊆ H)
    refine ⟨A, B, fun X Y => ?_⟩
    rw [hhit_iff_ap H X Y]
    constructor
    · rintro ⟨i, hiX, j, hjY, hsub⟩
      exact ⟨⟨i, hiX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hsub⟩⟩,
        ⟨j, hjY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hsub⟩⟩⟩
    · rintro ⟨⟨i, hiX, hiA⟩, ⟨j, hjY, hjB⟩⟩
      obtain ⟨j', hj'⟩ := (Finset.mem_filter.mp hiA).2
      obtain ⟨i', hi'⟩ := (Finset.mem_filter.mp hjB).2
      refine ⟨i, hiX, j, hjY, fun e he => ?_⟩
      by_contra heH
      have h1 : permInd (ap i j') e = 0 := (permInd_eq_zero_iff _ _).mpr (fun hm => heH (hj' hm))
      have h2 : permInd (ap i' j) e = 0 := (permInd_eq_zero_iff _ _).mpr (fun hm => heH (hi' hm))
      have h3 : permInd (ap i j) e = 1 := (permInd_eq_one_iff _ _).mpr he
      have h4 : 0 ≤ permInd (ap i' j') e := by simp only [permInd]; split_ifs <;> norm_num
      have hsum_eq : permInd (ap i j) e + permInd (ap i' j') e =
          permInd (ap i j') e + permInd (ap i' j) e := by
        rw [hap_formula i j e, hap_formula i' j' e, hap_formula i j' e, hap_formula i' j e]
        ring
      linarith
  · intro A B
    let H : Finset (Fin n × Fin n) := F ∪ (A.image L ∪ B.image R)
    refine ⟨H, fun X Y => ?_⟩
    rw [hhit_iff_ap H X Y]
    constructor
    · rintro ⟨i, hiX, j, hjY, hsub⟩
      obtain ⟨hiA, hjB⟩ := (hsubset_iff A B i j).mp hsub
      exact ⟨⟨i, hiX, hiA⟩, ⟨j, hjY, hjB⟩⟩
    · rintro ⟨⟨i, hiX, hiA⟩, ⟨j, hjY, hjB⟩⟩
      exact ⟨i, hiX, j, hjY, (hsubset_iff A B i j).mpr ⟨hiA, hjB⟩⟩

private lemma board_forest {α : Type*} [DecidableEq α]
    (Z : Finset (α × α)) (roots : Finset α)
    (hrows : ∀ e ∈ Z, e.1 ∉ roots → e.1 = e.2)
    (hcols : ∀ u ∈ Z, ∀ v ∈ Z, u.1 ∈ roots → v.1 ∈ roots → u.2 = v.2 → u = v)
    (hne : Z.Nonempty) :
    Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card := by
  classical
  let A := Z.filter (fun e => e.1 ∈ roots)
  let B := Z.filter (fun e => e.1 ∉ roots)
  have hpart : A.card + B.card = Z.card :=
    Finset.card_filter_add_card_filter_not (s := Z) (fun e => e.1 ∈ roots)
  have hAcard : (A.image Prod.snd).card = A.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have hu' : u ∈ Z ∧ u.1 ∈ roots := Finset.mem_filter.mp hu
    have hv' : v ∈ Z ∧ v.1 ∈ roots := Finset.mem_filter.mp hv
    exact hcols u hu'.1 v hv'.1 hu'.2 hv'.2 huv
  have hBcard : (B.image Prod.fst).card = B.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have hu' : u ∈ Z ∧ u.1 ∉ roots := Finset.mem_filter.mp hu
    have hv' : v ∈ Z ∧ v.1 ∉ roots := Finset.mem_filter.mp hv
    exact Prod.ext huv ((hrows u hu'.1 hu'.2).symm.trans (huv.trans (hrows v hv'.1 hv'.2)))
  have hAs : A.image Prod.snd ⊆ Z.image Prod.snd :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hBs : B.image Prod.fst ⊆ Z.image Prod.fst :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  by_cases hA : A.Nonempty
  · obtain ⟨e, he⟩ := hA
    have he' : e ∈ Z ∧ e.1 ∈ roots := Finset.mem_filter.mp he
    have heI : e.1 ∈ Z.image Prod.fst := Finset.mem_image.mpr ⟨e, he'.1, rfl⟩
    have heB : e.1 ∉ B.image Prod.fst := by
      intro hem
      obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hem
      have hf' : f ∈ Z ∧ f.1 ∉ roots := Finset.mem_filter.mp hf
      exact hf'.2 (hef.symm ▸ he'.2)
    have hn : B.image Prod.fst ≠ Z.image Prod.fst := by
      intro heq
      exact heB (heq.symm ▸ heI)
    have hb := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBs, hn⟩)
    have ha := Finset.card_le_card hAs
    omega
  · have h0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
    obtain ⟨e, he⟩ := hne
    have hc : 0 < (Z.image Prod.snd).card :=
      Finset.card_pos.mpr ⟨e.2, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
    have hb := Finset.card_le_card hBs
    omega

lemma explicit_board {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ (L : Fin p → Fin (p+q) × Fin (p+q)) (R : Fin q → Fin (p+q) × Fin (p+q))
      (F K : Finset (Fin (p+q) × Fin (p+q))),
      let DL := Finset.univ.image L
      let DR := Finset.univ.image R
      let W := F ∪ (DL ∪ DR)
      let cells := fun a : Equiv.Perm (Fin (p+q)) =>
        Finset.univ.image (fun r : Fin (p+q) => (r, a r))
      Function.Injective L ∧ Function.Injective R ∧ Disjoint DL DR ∧
      Disjoint F (DL ∪ DR) ∧ K ⊆ W ∧ K.card ≤ p+q-2 ∧
      (∀ Z : Finset (Fin (p+q) × Fin (p+q)), Z ⊆ W \ K → Z.Nonempty →
        Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) ∧
      (∀ i j, ∃ a : Equiv.Perm (Fin (p+q)), cells a ⊆ W ∧
        cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) := by
  classical
  let V := Fin (p+q)
  let ip : Fin p := ⟨0, hp⟩
  let iq : Fin q := ⟨0, hq⟩
  let l : Fin p → V := Fin.castAdd q
  let r : Fin q → V := Fin.natAdd p
  let x := l ip
  let y := r iq
  have hl : Function.Injective l := by
    intro i i' h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  have hr : Function.Injective r := by
    intro j j' h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change p + j.val = p + j'.val at hv
    omega
  have hcross (i : Fin p) (j : Fin q) : l i ≠ r j := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = p + j.val at hv
    omega
  have hxy : x ≠ y := hcross ip iq
  let L : Fin p → V × V := fun i => (x, l i)
  let R : Fin q → V × V := fun j => (y, r j)
  let KL := (Finset.univ.erase ip).image (fun i => (l i, x))
  let KR := (Finset.univ.erase iq).image (fun j => (r j, y))
  let K := KL ∪ KR
  let S := (Finset.univ.filter (fun u : V => u ≠ x ∧ u ≠ y)).image (fun u => (u, u))
  let F := K ∪ S
  let DL := Finset.univ.image L
  let DR := Finset.univ.image R
  let W := F ∪ (DL ∪ DR)
  let cells := fun a : Equiv.Perm V => Finset.univ.image (fun u : V => (u, a u))
  have memDL (e : V × V) : e ∈ DL ↔ ∃ i, L i = e := by
    simp only [DL, Finset.mem_image, Finset.mem_univ, true_and]
  have memDR (e : V × V) : e ∈ DR ↔ ∃ j, R j = e := by
    simp only [DR, Finset.mem_image, Finset.mem_univ, true_and]
  have memK (e : V × V) : e ∈ K ↔
      (∃ i, i ≠ ip ∧ (l i, x) = e) ∨ (∃ j, j ≠ iq ∧ (r j, y) = e) := by
    simp only [K, KL, KR, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
  have memS (e : V × V) : e ∈ S ↔ ∃ u, (u ≠ x ∧ u ≠ y) ∧ (u, u) = e := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hFrow {e : V × V} (he : e ∈ F) : e.1 ≠ x ∧ e.1 ≠ y := by
    rcases Finset.mem_union.mp he with he | he
    · rcases (memK e).mp he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨fun h => hi (hl h), hcross i iq⟩
      · exact ⟨(hcross ip j).symm, fun h => hj (hr h)⟩
    · obtain ⟨u, hu, rfl⟩ := (memS e).mp he
      exact hu
  have wk : K ⊆ W := fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have ws : S ⊆ W := fun _ he => Finset.mem_union_left _ (Finset.mem_union_right _ he)
  have wl (i : Fin p) : L i ∈ W :=
    Finset.mem_union_right _ (Finset.mem_union_left _ ((memDL _).mpr ⟨i, rfl⟩))
  have wr (j : Fin q) : R j ∈ W :=
    Finset.mem_union_right _ (Finset.mem_union_right _ ((memDR _).mpr ⟨j, rfl⟩))
  refine ⟨L, R, F, K, ?_, ?_, ?_, ?_, wk, ?_, ?_, ?_⟩
  · intro i i' h
    exact hl (congrArg Prod.snd h)
  · intro j j' h
    exact hr (congrArg Prod.snd h)
  · apply Finset.disjoint_left.mpr
    intro e heL heR
    obtain ⟨i, hi⟩ := (memDL e).mp heL
    obtain ⟨j, hj⟩ := (memDR e).mp heR
    exact hxy (congrArg Prod.fst (hi.trans hj.symm))
  · apply Finset.disjoint_left.mpr
    intro e heF heD
    have he := hFrow heF
    rcases Finset.mem_union.mp heD with heL | heR
    · obtain ⟨i, hi⟩ := (memDL e).mp heL
      exact he.1 ((congrArg Prod.fst hi).symm)
    · obtain ⟨j, hj⟩ := (memDR e).mp heR
      exact he.2 ((congrArg Prod.fst hj).symm)
  · have hcL : KL.card ≤ p - 1 := by
      calc
        KL.card ≤ (Finset.univ.erase ip).card := Finset.card_image_le
        _ = p - 1 := by simp [Finset.card_erase_of_mem]
    have hcR : KR.card ≤ q - 1 := by
      calc
        KR.card ≤ (Finset.univ.erase iq).card := Finset.card_image_le
        _ = q - 1 := by simp [Finset.card_erase_of_mem]
    change K.card ≤ p+q-2
    have hcU : K.card ≤ KL.card + KR.card := Finset.card_union_le _ _
    omega
  · intro Z hZ hne
    let roots : Finset V := {x, y}
    have hclass {e : V × V} (he : e ∈ Z) : e ∈ S ∨ e ∈ DL ∨ e ∈ DR := by
      obtain ⟨hew, hek⟩ := Finset.mem_sdiff.mp (hZ he)
      rcases Finset.mem_union.mp hew with hef | hed
      · exact Or.inl ((Finset.mem_union.mp hef).resolve_left hek)
      · exact Or.inr (Finset.mem_union.mp hed)
    have rootData {e : V × V} (he : e ∈ Z) (her : e.1 ∈ roots) :
        (∃ i, L i = e) ∨ (∃ j, R j = e) := by
      rcases hclass he with heS | heL | heR
      · obtain ⟨u, hu, rfl⟩ := (memS e).mp heS
        simp only [roots, Finset.mem_insert, Finset.mem_singleton] at her
        exact (her.elim hu.1 hu.2).elim
      · exact Or.inl ((memDL e).mp heL)
      · exact Or.inr ((memDR e).mp heR)
    refine board_forest Z roots ?_ ?_ hne
    · intro e he her
      rcases hclass he with heS | heL | heR
      · obtain ⟨u, -, rfl⟩ := (memS e).mp heS
        rfl
      · obtain ⟨i, rfl⟩ := (memDL e).mp heL
        exact (her (by simp [roots, L])).elim
      · obtain ⟨j, rfl⟩ := (memDR e).mp heR
        exact (her (by simp [roots, R])).elim
    · intro u hu v hv hur hvr huv
      rcases rootData hu hur with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases rootData hv hvr with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · exact Prod.ext rfl huv
      · exact (hcross i j' huv).elim
      · exact (hcross i' j huv.symm).elim
      · exact Prod.ext rfl huv
  · intro i j
    let a : Equiv.Perm V := (Equiv.swap x (l i)).trans (Equiv.swap y (r j))
    have hax : a x = l i := by
      change Equiv.swap y (r j) (Equiv.swap x (l i) x) = l i
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hcross i iq) (hcross i j)]
    have hay : a y = r j := by
      change Equiv.swap y (r j) (Equiv.swap x (l i) y) = r j
      rw [Equiv.swap_apply_of_ne_of_ne hxy.symm (hcross i iq).symm, Equiv.swap_apply_left]
    have hai : a (l i) = x := by
      change Equiv.swap y (r j) (Equiv.swap x (l i) (l i)) = x
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy (hcross ip j)]
    have haj : a (r j) = y := by
      change Equiv.swap y (r j) (Equiv.swap x (l i) (r j)) = y
      rw [Equiv.swap_apply_of_ne_of_ne (hcross ip j).symm (hcross i j).symm,
        Equiv.swap_apply_right]
    have cellIn (u : V) : (u, a u) ∈ W := by
      by_cases hux : u = x
      · subst u
        rw [hax]
        exact wl i
      by_cases huy : u = y
      · subst u
        rw [hay]
        exact wr j
      by_cases hui : u = l i
      · subst u
        rw [hai]
        exact wk ((memK _).mpr (Or.inl ⟨i, fun h => hux (congrArg l h), rfl⟩))
      by_cases huj : u = r j
      · subst u
        rw [haj]
        exact wk ((memK _).mpr (Or.inr ⟨j, fun h => huy (congrArg r h), rfl⟩))
      have hau : a u = u := by
        change Equiv.swap y (r j) (Equiv.swap x (l i) u) = u
        rw [Equiv.swap_apply_of_ne_of_ne hux hui, Equiv.swap_apply_of_ne_of_ne huy huj]
      rw [hau]
      exact ws ((memS _).mpr ⟨u, ⟨hux, huy⟩, rfl⟩)
    have cellInter {m : ℕ} (z : V) (emb : Fin m → V) (k : Fin m) (ha : a z = emb k) :
        cells a ∩ Finset.univ.image (fun v => (z, emb v)) = {(z, emb k)} := by
      ext e
      constructor
      · intro he
        obtain ⟨heC, heD⟩ := Finset.mem_inter.mp he
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp heC
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp heD
        have huz : u = z := (congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm
        subst u
        exact Finset.mem_singleton.mpr (by rw [← hu, ha])
      · intro he
        have he' := Finset.mem_singleton.mp he
        subst e
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by rw [ha]⟩,
           Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
    refine ⟨a, ?_, cellInter x l i hax, cellInter y r j hay⟩
    intro e he
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he
    exact cellIn u

noncomputable def active {t : ℕ} (P : Fin t → Prop) : Finset (Fin t) :=
  @Finset.filter (Fin t) P (fun h => Classical.propDecidable (P h)) Finset.univ

lemma mem_active {t : ℕ} {P : Fin t → Prop} {h : Fin t} : h ∈ active P ↔ P h := by
  simp [active]

def MaskBudget {p q t : ℕ} (w : Fin p → Fin q → ℕ)
    (hit : Fin t → Finset (Fin p) → Finset (Fin q) → Prop) : Prop :=
  ∀ X Y,
    (∀ i ∈ X, ∀ j ∈ Y, w i j ≤ (active fun h => hit h X Y).card) ∧
    ((∀ i ∈ X, ∀ j ∈ Y, w i j = 0) → (active fun h => hit h X Y).card = 0)

def Rect {p q : ℕ} (A : Finset (Fin p)) (B : Finset (Fin q))
    (X : Finset (Fin p)) (Y : Finset (Fin q)) : Prop :=
  (∃ i ∈ X, i ∈ A) ∧ (∃ j ∈ Y, j ∈ B)

lemma budget_congr {p q t : ℕ} {w : Fin p → Fin q → ℕ}
    {hit other : Fin t → Finset (Fin p) → Finset (Fin q) → Prop}
    (h : ∀ k X Y, hit k X Y ↔ other k X Y) : MaskBudget w hit ↔ MaskBudget w other := by
  have : hit = other := funext fun k => funext fun X => funext fun Y => propext (h k X Y)
  rw [this]

lemma rect_budget_price {p q t : ℕ} (w : Fin p → Fin q → ℕ)
    (c4 : ∀ i j a b, i ≠ j → a ≠ b → 0 < w i a → 0 < w i b → 0 < w j a → w j b = 0)
    (A : Fin t → Finset (Fin p)) (B : Fin t → Finset (Fin q))
    (good : MaskBudget w (fun h => Rect (A h) (B h)))
    (M : Finset (Fin p × Fin q))
    (hf : (M.image Prod.fst).card = M.card) (hs : (M.image Prod.snd).card = M.card) :
    (∑ e ∈ M, w e.1 e.2) ≤ t := by
  classical
  let on := fun e : Fin p × Fin q => active fun h => Rect (A h) (B h) {e.1} {e.2}
  have hpos : ∀ h i j, i ∈ A h → j ∈ B h → 0 < w i j := by
    intro h i j hi hj
    by_contra hn
    have hz : w i j = 0 := Nat.eq_zero_of_not_pos hn
    have hempty := (good {i} {j}).2 (by simpa using hz)
    have hmem : h ∈ on (i, j) := mem_active.mpr (by simpa [Rect] using And.intro hi hj)
    exact (Finset.card_pos.mpr ⟨h, hmem⟩).ne' hempty
  have hdisj : (↑M : Set (Fin p × Fin q)).PairwiseDisjoint on := by
    intro e he f hf' hef
    change Disjoint (on e) (on f)
    rw [Finset.disjoint_left]
    intro h hhe hhf
    have hne₁ : e.1 ≠ f.1 := fun eq => hef ((Finset.card_image_iff.mp hf) he hf' eq)
    have hne₂ : e.2 ≠ f.2 := fun eq => hef ((Finset.card_image_iff.mp hs) he hf' eq)
    have ep : e.1 ∈ A h ∧ e.2 ∈ B h := by simpa [Rect] using (mem_active.mp hhe)
    have fp : f.1 ∈ A h ∧ f.2 ∈ B h := by simpa [Rect] using (mem_active.mp hhf)
    exact (hpos h f.1 f.2 fp.1 fp.2).ne'
      (c4 e.1 f.1 e.2 f.2 hne₁ hne₂
        (hpos h e.1 e.2 ep.1 ep.2) (hpos h e.1 f.2 ep.1 fp.2) (hpos h f.1 e.2 fp.1 ep.2))
  calc
    (∑ e ∈ M, w e.1 e.2) ≤ ∑ e ∈ M, (on e).card := by
      exact Finset.sum_le_sum fun e _ => (good {e.1} {e.2}).1 e.1 (by simp) e.2 (by simp)
    _ = (M.biUnion on).card := (Finset.card_biUnion hdisj).symm
    _ ≤ t := by simpa using (Finset.card_le_univ (M.biUnion on))

lemma weighted_stars {p q t : ℕ} (w : Fin p → Fin q → ℕ)
    (u : Fin p → ℕ) (v : Fin q → ℕ)
    (ht : (∑ i, u i) + (∑ j, v j) ≤ t)
    (hw : ∀ i j, w i j ≤ u i + v j) :
    ∃ (A : Fin t → Finset (Fin p)) (B : Fin t → Finset (Fin q)),
      MaskBudget w (fun h => Rect (A h) (B h)) := by
  classical
  let Ticket := (Σ i, Fin (u i)) ⊕ (Σ j, Fin (v j))
  have hcard : Fintype.card ((Σ i, Fin (u i)) ⊕ (Σ j, Fin (v j))) ≤ Fintype.card (Fin t) := by
    simpa [Fintype.card_sum, Fintype.card_sigma] using ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have e' : Ticket ↪ Fin t := e
  let incL : Ticket → Finset (Fin p) := fun a => match a with
    | Sum.inl ⟨i, _⟩ => {i}
    | Sum.inr ⟨j, _⟩ => Finset.univ.filter (fun i => 0 < w i j)
  let incR : Ticket → Finset (Fin q) := fun a => match a with
    | Sum.inl ⟨i, _⟩ => Finset.univ.filter (fun j => 0 < w i j)
    | Sum.inr ⟨j, _⟩ => {j}
  let A : Fin t → Finset (Fin p) := fun h =>
    if hh : ∃ a : Ticket, e' a = h then incL hh.choose else ∅
  let B : Fin t → Finset (Fin q) := fun h =>
    if hh : ∃ a : Ticket, e' a = h then incR hh.choose else ∅
  have AE (a : Ticket) : A (e' a) = incL a := by
    have hex : ∃ b : Ticket, e' b = e' a := ⟨a, rfl⟩
    simp only [A, dite_eq_left hex, e'.injective hex.choose_spec]
  have BE (a : Ticket) : B (e' a) = incR a := by
    have hex : ∃ b : Ticket, e' b = e' a := ⟨a, rfl⟩
    simp only [B, dite_eq_left hex, e'.injective hex.choose_spec]
  refine ⟨A, B, fun X Y => ⟨?_, ?_⟩⟩
  · intro i hi j hj
    by_cases hpos : 0 < w i j
    · let pack : Fin (u i) ⊕ Fin (v j) → Ticket := Sum.map (fun k => ⟨i, k⟩) (fun k => ⟨j, k⟩)
      have hpack : Function.Injective pack := by
        intro a b eq
        cases a <;> cases b
        · exact congrArg Sum.inl (Fin.ext (congrArg
            (fun s : Σ x, Fin (u x) => s.2.val) (Sum.inl.inj eq)))
        · exact False.elim (Sum.inl_ne_inr eq)
        · exact False.elim (Sum.inr_ne_inl eq)
        · exact congrArg Sum.inr (Fin.ext (congrArg
            (fun s : Σ x, Fin (v x) => s.2.val) (Sum.inr.inj eq)))
      have hsub : Finset.univ.image (e' ∘ pack) ⊆ active (fun h => Rect (A h) (B h) X Y) := by
        intro h hh
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
        apply mem_active.mpr
        rw [Function.comp_apply, AE, BE]
        cases a <;> exact ⟨⟨i, hi, by simp [pack, incL, hpos]⟩, ⟨j, hj, by simp [pack, incR, hpos]⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (e'.injective.comp hpack)] at hle
      exact (hw i j).trans (by simpa [Fintype.card_sum] using hle)
    · rw [Nat.eq_zero_of_not_pos hpos]
      exact Nat.zero_le _
  · intro zero
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro h hhit
    obtain ⟨⟨i, hiX, hi⟩, ⟨j, hjY, hj⟩⟩ := mem_active.mp hhit
    by_cases hex : ∃ a : Ticket, e' a = h
    · obtain ⟨a, rfl⟩ := hex
      rw [AE] at hi
      rw [BE] at hj
      have p : 0 < w i j := by
        rcases a with ⟨i', k⟩ | ⟨j', k⟩
        · have eq : i = i' := by simpa [incL] using hi
          subst i'
          simpa [incR] using hj
        · have eq : j = j' := by simpa [incR] using hj
          subst j'
          simpa [incL] using hi
      exact p.ne' (zero i hiX j hjY)
    · simp [A, hex] at hi

private lemma canonical_fit :
    ∀ (p q t : ℕ), 0 < p → 0 < q → ∀ demand : Fin p → Fin q → ℕ,
      (∀ i j a b, i ≠ j → a ≠ b → 0 < demand i a → 0 < demand i b →
        0 < demand j a → demand j b = 0) →
      let price : Prop := ∀ M : Finset (Fin p × Fin q),
        (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
          (∑ e ∈ M, demand e.1 e.2) ≤ t
      let fits := fun (n : Nat) =>
        ∃ (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
          (F K : Finset (Fin n × Fin n)) (H : Fin t → Finset (Fin n × Fin n)),
          let DL := Finset.univ.image L
          let DR := Finset.univ.image R
          let W := F ∪ (DL ∪ DR)
          let cells := fun a : Equiv.Perm (Fin n) => Finset.univ.image (fun r : Fin n => (r, a r))
          Function.Injective L ∧ Function.Injective R ∧ Disjoint DL DR ∧
          Disjoint F (DL ∪ DR) ∧ K ⊆ W ∧ K.card ≤ p+q-2 ∧
          (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
            Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) ∧
          (∀ i j, ∃ a : Equiv.Perm (Fin n), cells a ⊆ W ∧
            cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) ∧
          MaskBudget demand (fun h X Y =>
            ∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H h)
      ((∃ n, fits n) ↔ price) ∧ (price → fits (p+q)) := by
  intro p q t hp hq demand c4 price fits
  have build : price → fits (p+q) := by
    intro prices
    obtain ⟨L, R, F, K, hL, hR, hDD, hFD, hKW, hKcard, hforest, hpair⟩ := explicit_board hp hq
    obtain ⟨_, realize⟩ := board_rect_char hp hq L R F K hL hR hDD hFD hKW hKcard hforest hpair
    obtain ⟨u, v, huv, hcover⟩ := egervary demand t prices
    obtain ⟨A, B, hstars⟩ := weighted_stars demand u v huv hcover
    choose H hH using fun h : Fin t => realize (A h) (B h)
    refine ⟨L, R, F, K, H, hL, hR, hDD, hFD, hKW, hKcard, hforest, hpair, ?_⟩
    exact (budget_congr (w := demand) hH).mpr hstars
  refine ⟨⟨?_, fun prices => ⟨p+q, build prices⟩⟩, build⟩
  rintro ⟨n, L, R, F, K, H, hL, hR, hDD, hFD, hKW, hKcard, hforest, hpair, hcount⟩
  obtain ⟨rect, _⟩ := board_rect_char hp hq L R F K hL hR hDD hFD hKW hKcard hforest hpair
  choose A B hAB using fun h : Fin t => rect (H h)
  exact rect_budget_price demand c4 A B ((budget_congr hAB).mp hcount)

end PEqualNP.Outside.L_pcx_730_aux

open PEqualNP.Outside.L_pcx_730_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_pcx_730 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q t : Nat), 0 < p → 0 < q → ∀ demand : Fin p → Fin q → Nat,
  (∀ i j a b, i ≠ j → a ≠ b → 0 < demand i a → 0 < demand i b →
    0 < demand j a → demand j b = 0) →
  let price : Prop := ∀ M : Finset (Fin p × Fin q),
    (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
      (∑ e ∈ M, demand e.1 e.2) ≤ t
  let fits := fun (n : Nat) =>
    ∃ (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
      (F K : Finset (Fin n × Fin n)) (H : Fin t → Finset (Fin n × Fin n)),
      let DL := Finset.univ.image L
      let DR := Finset.univ.image R
      let W := F ∪ (DL ∪ DR)
      let cells := fun a : Equiv.Perm (Fin n) =>
        Finset.univ.image (fun r : Fin n => (r, a r))
      Function.Injective L ∧ Function.Injective R ∧ Disjoint DL DR ∧
      Disjoint F (DL ∪ DR) ∧ K ⊆ W ∧ K.card ≤ p+q-2 ∧
      (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
        Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) ∧
      (∀ i j, ∃ a : Equiv.Perm (Fin n), cells a ⊆ W ∧
        cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) ∧
      ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
        let count := (Finset.univ.filter (fun h : Fin t =>
          ∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H h)).card
        (∀ i ∈ X, ∀ j ∈ Y, demand i j ≤ count) ∧
        ((∀ i ∈ X, ∀ j ∈ Y, demand i j = 0) → count = 0)
  ((∃ n, fits n) ↔ price) ∧ (price → fits (p+q)) := by
  convert PEqualNP.Outside.L_pcx_730_aux.canonical_fit using 0
  dsimp only [PEqualNP.Outside.L_pcx_730_aux.MaskBudget, PEqualNP.Outside.L_pcx_730_aux.active]
  congr! <;> first
    | rfl
    | exact Subsingleton.elim _ _
    | (dsimp only; congr! <;> first | rfl | exact Subsingleton.elim _ _)
