import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Relation

namespace PEqualNP.Outside.L_pcx_558_aux

def bitsVal : (m : ℕ) → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, u => (if u ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + 2 * bitsVal m (fun i => u i.succ)

lemma bitsVal_lt : ∀ (m : ℕ) (u : Fin m → Bool), bitsVal m u < 2 ^ m
  | 0, _ => by simp [bitsVal]
  | m + 1, u => by
    have ih := bitsVal_lt m (fun i => u i.succ)
    simp only [bitsVal, pow_succ]
    split_ifs <;> omega

def decodeVal : (m : ℕ) → ℕ → (Fin m → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, x => fun i => Fin.cases (decide (x % 2 = 1)) (fun j => decodeVal m (x / 2) j) i

lemma decodeVal_bitsVal : ∀ (m : ℕ) (u : Fin m → Bool), decodeVal m (bitsVal m u) = u
  | 0, u => by
    funext i
    exact Fin.elim0 i
  | m + 1, u => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [decodeVal, bitsVal, Fin.cases_zero]
      change decide (((if u 0 then 1 else 0) + 2 * bitsVal m (fun k => u k.succ)) % 2 = 1) = u 0
      cases u 0 <;> simp
    · intro j
      simp only [decodeVal, bitsVal, Fin.cases_succ]
      have hdiv : ((if u ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + 2 * bitsVal m (fun k => u k.succ)) / 2 =
          bitsVal m (fun k => u k.succ) := by
        cases u ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
      rw [hdiv]
      exact congrFun (decodeVal_bitsVal m (fun k => u k.succ)) j

lemma bitsVal_decodeVal : ∀ (m : ℕ) (x : ℕ), x < 2 ^ m → bitsVal m (decodeVal m x) = x
  | 0, x, hx => by
    simp only [pow_zero] at hx
    simp only [bitsVal]
    omega
  | m + 1, x, hx => by
    simp only [pow_succ] at hx
    have hdiv : x / 2 < 2 ^ m := by omega
    have ih := bitsVal_decodeVal m (x / 2) hdiv
    simp only [bitsVal, decodeVal, Fin.cases_zero, Fin.cases_succ]
    rw [ih]
    by_cases hm : x % 2 = 1
    · simp [hm]; omega
    · simp [hm]; omega

lemma bitsVal_inj {m : ℕ} {u w : Fin m → Bool} (h : bitsVal m u = bitsVal m w) : u = w := by
  have := congrArg (decodeVal m) h
  rwa [decodeVal_bitsVal, decodeVal_bitsVal] at this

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
        ∀ (i : Fin p) (Y : Finset (Fin q)),
          (∃ a : Equiv.Perm (Fin n),
            Finset.univ.image (fun r : Fin n => (r, a r)) ⊆
              (F ∪ ({L i} ∪ Y.image R)) ∩ H) ↔ (i ∈ A ∧ ∃ j ∈ Y, j ∈ B)) ∧
    (∀ (A : Finset (Fin p)) (B : Finset (Fin q)),
      ∃ H : Finset (Fin n × Fin n),
        ∀ (i : Fin p) (Y : Finset (Fin q)),
          (∃ a : Equiv.Perm (Fin n),
            Finset.univ.image (fun r : Fin n => (r, a r)) ⊆
              (F ∪ ({L i} ∪ Y.image R)) ∩ H) ↔ (i ∈ A ∧ ∃ j ∈ Y, j ∈ B)) := by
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
  have hhit_iff_ap : ∀ (H : Finset (Fin n × Fin n)) (i : Fin p) (Y : Finset (Fin q)),
      (∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ ({L i} ∪ Y.image R)) ∩ H) ↔
      ∃ j ∈ Y, cells (ap i j) ⊆ H := by
    intro H i Y
    constructor
    · rintro ⟨a, ha⟩
      have haW : cells a ⊆ W := by
        intro e he
        have hm := (Finset.mem_inter.mp (ha he)).1
        simp only [W, DL, DR, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hm ⊢
        rcases hm with hF | rfl | ⟨j, _, rfl⟩
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, rfl⟩)
      obtain ⟨i', j', hDL', hDR', _⟩ := hperm_decomp a haW
      have hLi_mem : L i' ∈ cells a := (Finset.mem_inter.mp (by rw [hDL']; exact Finset.mem_singleton_self _)).1
      have hLi_in : L i' ∈ F ∪ ({L i} ∪ Y.image R) := (Finset.mem_inter.mp (ha hLi_mem)).1
      have hi' : i' = i := by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hLi_in
        rcases hLi_in with hF | heq | ⟨j, _, heq⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_univ i')))
            (Finset.disjoint_left.mp hFdisj hF)
        · exact hL heq
        · exact absurd (heq ▸ Finset.mem_image_of_mem R (Finset.mem_univ j))
            (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i')))
      subst i'
      have hRj_mem : R j' ∈ cells a := (Finset.mem_inter.mp (by rw [hDR']; exact Finset.mem_singleton_self _)).1
      have hRj_in : R j' ∈ F ∪ ({L i} ∪ Y.image R) := (Finset.mem_inter.mp (ha hRj_mem)).1
      have hj'Y : j' ∈ Y := by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hRj_in
        rcases hRj_in with hF | heq | ⟨j, hjY, heq⟩
        · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_univ j')))
            (Finset.disjoint_left.mp hFdisj hF)
        · exact absurd (heq.symm ▸ Finset.mem_image_of_mem R (Finset.mem_univ j'))
            (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i)))
        · rwa [hR heq] at hjY
      have heq_cells := hcells_eq a i j' haW hDL' hDR'
      refine ⟨j', hj'Y, ?_⟩
      rw [← heq_cells]
      exact Finset.Subset.trans ha Finset.inter_subset_right
    · rintro ⟨j, hjY, hsub⟩
      refine ⟨ap i j, Finset.subset_inter ?_ hsub⟩
      intro e he
      have heW := hap_W i j he
      simp only [W, DL, DR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at heW ⊢
      rcases heW with hF | ⟨i', rfl⟩ | ⟨j', rfl⟩
      · exact Or.inl hF
      · right; left
        have : L i' ∈ cells (ap i j) ∩ DL := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem L (Finset.mem_univ i')⟩
        rw [hap_DL i j, Finset.mem_singleton] at this
        exact this
      · right; right
        have : R j' ∈ cells (ap i j) ∩ DR := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem R (Finset.mem_univ j')⟩
        rw [hap_DR i j, Finset.mem_singleton] at this
        exact ⟨j, hjY, this.symm⟩
  constructor
  · intro H
    let A : Finset (Fin p) := Finset.univ.filter (fun i => ∃ j, cells (ap i j) ⊆ H)
    let B : Finset (Fin q) := Finset.univ.filter (fun j => ∃ i, cells (ap i j) ⊆ H)
    refine ⟨A, B, fun i Y => ?_⟩
    rw [hhit_iff_ap H i Y]
    constructor
    · rintro ⟨j, hjY, hsub⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hsub⟩, j, hjY,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hsub⟩⟩
    · rintro ⟨hiA, j, hjY, hjB⟩
      obtain ⟨j', hj'⟩ := (Finset.mem_filter.mp hiA).2
      obtain ⟨i', hi'⟩ := (Finset.mem_filter.mp hjB).2
      refine ⟨j, hjY, fun e he => ?_⟩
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
    refine ⟨H, fun i Y => ?_⟩
    rw [hhit_iff_ap H i Y]
    have hap_H : ∀ i j, cells (ap i j) ⊆ H ↔ i ∈ A ∧ j ∈ B := by
      intro i j
      constructor
      · intro hsub
        have hLi : L i ∈ cells (ap i j) := (Finset.mem_inter.mp (by rw [hap_DL]; exact Finset.mem_singleton_self _)).1
        have hRj : R j ∈ cells (ap i j) := (Finset.mem_inter.mp (by rw [hap_DR]; exact Finset.mem_singleton_self _)).1
        have hLiH := hsub hLi
        have hRjH := hsub hRj
        simp only [H, Finset.mem_union, Finset.mem_image] at hLiH hRjH
        constructor
        · rcases hLiH with hF | ⟨i', hi'A, heq⟩ | ⟨j', _, heq⟩
          · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_univ i)))
              (Finset.disjoint_left.mp hFdisj hF)
          · rwa [← hL heq]
          · exact absurd (heq ▸ Finset.mem_image_of_mem R (Finset.mem_univ j'))
              (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i)))
        · rcases hRjH with hF | ⟨i', _, heq⟩ | ⟨j', hj'B, heq⟩
          · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_univ j)))
              (Finset.disjoint_left.mp hFdisj hF)
          · exact absurd (heq.symm ▸ Finset.mem_image_of_mem R (Finset.mem_univ j))
              (Finset.disjoint_left.mp hDdisj (Finset.mem_image_of_mem L (Finset.mem_univ i')))
          · rwa [← hR heq]
      · rintro ⟨hiA, hjB⟩ e he
        have heW := hap_W i j he
        simp only [W, DL, DR, H, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at heW ⊢
        rcases heW with hF | ⟨i', rfl⟩ | ⟨j', rfl⟩
        · exact Or.inl hF
        · right; left
          have : L i' ∈ cells (ap i j) ∩ DL := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem L (Finset.mem_univ i')⟩
          rw [hap_DL i j, Finset.mem_singleton] at this
          exact ⟨i, hiA, this.symm⟩
        · right; right
          have : R j' ∈ cells (ap i j) ∩ DR := Finset.mem_inter.mpr ⟨he, Finset.mem_image_of_mem R (Finset.mem_univ j')⟩
          rw [hap_DR i j, Finset.mem_singleton] at this
          exact ⟨j, hjB, this.symm⟩
    simp only [hap_H]
    tauto

lemma countP_eq_card_filter_getD {α : Type*} (L : List α) (b : ℕ) (d : α) (P : α → Bool)
    (hlen : L.length ≤ b) (hd : P d = false) :
    (Finset.univ.filter (fun r : Fin b => P (L.getD r.val d) = true)).card = L.countP P := by
  have hbij : (Finset.univ.filter (fun r : Fin b => P (L.getD r.val d) = true)).card =
      (Finset.univ.filter (fun r : Fin L.length => P L[r.val] = true)).card := by
    refine Finset.card_bij (fun r hr => ⟨r.val, ?_⟩) ?_ ?_ ?_
    · by_contra hge
      have h1 := (Finset.mem_filter.mp hr).2
      have h2 : L.getD r.val d = d := by
        simp [List.getD, List.getElem?_eq_none (by omega : L.length ≤ r.val)]
      rw [h2, hd] at h1
      exact Bool.false_ne_true h1
    · intro r hr
      have hlt : r.val < L.length := by
        by_contra hge
        have h1 := (Finset.mem_filter.mp hr).2
        have h2 : L.getD r.val d = d := by
          simp [List.getD, List.getElem?_eq_none (by omega : L.length ≤ r.val)]
        rw [h2, hd] at h1
        exact Bool.false_ne_true h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hr).2
      simpa [List.getD, List.getElem?_eq_getElem hlt] using h1
    · intro r₁ _ r₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin L.length => x.val) heq)
    · intro r hr
      refine ⟨⟨r.val, lt_of_lt_of_le r.isLt hlen⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hr).2
      simpa [List.getD, List.getElem?_eq_getElem r.isLt] using h1
  rw [hbij]
  clear hbij hlen hd d
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ← ih]
    have hsplit : (Finset.univ.filter (fun r : Fin (x :: xs).length => P (x :: xs)[r.val] = true)).card =
        (if P x = true then 1 else 0) +
        (Finset.univ.filter (fun r : Fin xs.length => P xs[r.val] = true)).card := by
      have hcard : ∀ (Q : Fin (xs.length + 1) → Bool),
          (Finset.univ.filter (fun r => Q r = true)).card =
          (if Q 0 = true then 1 else 0) + (Finset.univ.filter (fun r : Fin xs.length => Q r.succ = true)).card := by
        intro Q
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      exact hcard (fun r => P (x :: xs)[r.val])
    rw [hsplit]
    cases P x <;> simp [Nat.add_comm]

lemma fits_to_cover {p q n : ℕ}
    (hit : Finset (Fin n × Fin n) → Finset (Fin p) → Finset (Fin q) → Prop)
    (hrect : ∀ H : Finset (Fin n × Fin n),
      ∃ (A : Finset (Fin p)) (B : Finset (Fin q)),
        ∀ (i : Fin p) (Y : Finset (Fin q)), hit H {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B)
    (E : Fin p → Fin q → Prop) (a b e₀ : ℕ) (err : Fin p → Fin q → ℕ)
    (hC4 : ∀ i i' j j', i ≠ i' → j ≠ j' → E i j → E i j' → E i' j → ¬ E i' j')
    (first : Fin a → Finset (Fin n × Fin n))
    (next : (Fin a → Bool) → Fin b → Finset (Fin n × Fin n))
    (dec : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (hfits : ∀ (i : Fin p) (Y : Finset (Fin q)) (seen : Fin b → Bool),
      let u := fun h => @decide (hit (first h) {i} Y) (Classical.propDecidable _)
      let dist := (Finset.univ.filter (fun h => seen h ≠ @decide (hit (next u h) {i} Y) (Classical.propDecidable _))).card
      ((∀ j ∈ Y, ¬ E i j) → dist ≤ e₀ → dec u seen = false) ∧
      (∀ j ∈ Y, E i j → dist ≤ err i j → dec u seen = true)) :
    ∃ (S : Finset (Fin p)) (T : Finset (Fin q)) (part : Fin p → Fin (2 ^ a)),
      S.card + T.card ≤ a ∧
      ∀ (v : Fin (2 ^ a)) (M : Finset (Fin p × Fin q)),
        (∀ x ∈ M, E x.1 x.2 ∧ x.1 ∉ S ∧ x.2 ∉ T ∧ part x.1 = v) →
        (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
        (∑ x ∈ M, (1 + e₀ + err x.1 x.2)) ≤ b := by
  classical
  let Af : Fin a → Finset (Fin p) := fun h => (hrect (first h)).choose
  let Bf : Fin a → Finset (Fin q) := fun h => (hrect (first h)).choose_spec.choose
  have hfirst_rect : ∀ h i Y, hit (first h) {i} Y ↔ i ∈ Af h ∧ ∃ j ∈ Y, j ∈ Bf h :=
    fun h => (hrect (first h)).choose_spec.choose_spec
  let A' : Fin a → Finset (Fin p) := fun h => (Af h).filter (fun i => ∀ j ∈ Bf h, E i j)
  have hstar : ∀ h : Fin a, (A' h).card ≤ 1 ∨ (Bf h).card ≤ 1 := by
    intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp hnot.1
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hnot.2
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact hC4 i₁ i₂ j₁ j₂ hi12 hj12 (h1 j₁ hj₁) (h1 j₂ hj₂) (h2 j₁ hj₁) (h2 j₂ hj₂)
  let H1 : Finset (Fin a) := Finset.univ.filter (fun h => (A' h).card ≤ 1)
  let H2 : Finset (Fin a) := Finset.univ.filter (fun h => ¬ (A' h).card ≤ 1)
  let S : Finset (Fin p) := H1.biUnion A'
  let T : Finset (Fin q) := H2.biUnion Bf
  have hST_card : S.card + T.card ≤ a := by
    have hS : S.card ≤ H1.card := by
      calc S.card ≤ ∑ h ∈ H1, (A' h).card := Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ H1, 1 := Finset.sum_le_sum (fun h hh => (Finset.mem_filter.mp hh).2)
        _ = H1.card := by simp
    have hT : T.card ≤ H2.card := by
      calc T.card ≤ ∑ h ∈ H2, (Bf h).card := Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ H2, 1 := Finset.sum_le_sum (fun h hh => (hstar h).resolve_left (Finset.mem_filter.mp hh).2)
        _ = H2.card := by simp
    have hH12 : H1.card + H2.card = a := by
      have hdisj : Disjoint H1 H2 := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : H1 ∪ H2 = Finset.univ := by
        ext h
        simp only [H1, H2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp
    omega
  let Nm : Fin p → Finset (Fin q) := fun i => Finset.univ.filter (fun j => ¬ E i j)
  let u0 : Fin p → (Fin a → Bool) := fun i h => decide (hit (first h) {i} (Nm i))
  let part : Fin p → Fin (2 ^ a) := fun i => ⟨bitsVal a (u0 i), bitsVal_lt a (u0 i)⟩
  have hsame_u : ∀ i j, E i j → i ∉ S → j ∉ T →
      (fun h => decide (hit (first h) {i} (insert j (Nm i)))) = u0 i := by
    intro i j hEij hiS hjT
    funext h
    simp only [u0]
    congr 1
    rw [propext_iff]
    rw [hfirst_rect h i (insert j (Nm i)), hfirst_rect h i (Nm i)]
    constructor
    · rintro ⟨hiA, j', hj'ins, hj'B⟩
      refine ⟨hiA, ?_⟩
      rw [Finset.mem_insert] at hj'ins
      rcases hj'ins with rfl | hj'Nm
      · by_contra hno
        push Not at hno
        have hallE : ∀ j'' ∈ Bf h, E i j'' := by
          intro j'' hj''
          by_contra hnE
          exact hno j'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnE⟩) hj''
        have hiA' : i ∈ A' h := Finset.mem_filter.mpr ⟨hiA, hallE⟩
        by_cases hh1 : (A' h).card ≤ 1
        · exact hiS (Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh1⟩, hiA'⟩)
        · exact hjT (Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh1⟩, hj'B⟩)
      · exact ⟨j', hj'Nm, hj'B⟩
    · rintro ⟨hiA, j', hj'Nm, hj'B⟩
      exact ⟨hiA, j', Finset.mem_insert_of_mem hj'Nm, hj'B⟩
  refine ⟨S, T, part, hST_card, fun v M hM hMfst hMsnd => ?_⟩
  let uv : Fin a → Bool := decodeVal a v.val
  have hu0_eq : ∀ x ∈ M, u0 x.1 = uv := by
    intro x hx
    have hp := (hM x hx).2.2.2
    have hval : bitsVal a (u0 x.1) = v.val := congrArg Fin.val hp
    change u0 x.1 = decodeVal a v.val
    rw [← hval, decodeVal_bitsVal]
  let D : Fin p × Fin q → Finset (Fin b) := fun x =>
    Finset.univ.filter (fun r =>
      decide (hit (next uv r) {x.1} (Nm x.1)) ≠ decide (hit (next uv r) {x.1} (insert x.2 (Nm x.1))))
  have hD_card : ∀ x ∈ M, 1 + e₀ + err x.1 x.2 ≤ (D x).card := by
    intro x hx
    by_contra hlt
    have hle : (D x).card ≤ e₀ + err x.1 x.2 := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right e₀ (D x).card)
    let w0 : Fin b → Bool := fun r => decide (hit (next uv r) {x.1} (Nm x.1))
    let w1 : Fin b → Bool := fun r => decide (hit (next uv r) {x.1} (insert x.2 (Nm x.1)))
    let seen : Fin b → Bool := fun r => if r ∈ J then w1 r else w0 r
    have hdist0 : (Finset.univ.filter (fun r => seen r ≠ w0 r)).card ≤ e₀ := by
      have hsub : Finset.univ.filter (fun r => seen r ≠ w0 r) ⊆ J := by
        intro r hr
        have hne := (Finset.mem_filter.mp hr).2
        by_contra hrJ
        simp only [seen, if_neg hrJ] at hne
        exact hne rfl
      exact (Finset.card_le_card hsub).trans (hJcard ▸ Nat.min_le_left _ _)
    have hdist1 : (Finset.univ.filter (fun r => seen r ≠ w1 r)).card ≤ err x.1 x.2 := by
      have hsub : Finset.univ.filter (fun r => seen r ≠ w1 r) ⊆ D x \ J := by
        intro r hr
        have hne := (Finset.mem_filter.mp hr).2
        by_cases hrJ : r ∈ J
        · simp only [seen, if_pos hrJ] at hne
          exact absurd rfl hne
        · simp only [seen, if_neg hrJ] at hne
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hrJ⟩
      have hcard := (Finset.card_le_card hsub).trans (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJsub])
      rw [hJcard] at hcard
      omega
    have hmx := hM x hx
    have hu0x : u0 x.1 = uv := hu0_eq x hx
    have hu1x : (fun h => decide (hit (first h) {x.1} (insert x.2 (Nm x.1)))) = uv :=
      (hsame_u x.1 x.2 hmx.1 hmx.2.1 hmx.2.2.1).trans hu0x
    have hfalse : dec uv seen = false := by
      have hf0 := (hfits x.1 (Nm x.1) seen).1
      change (∀ j ∈ Nm x.1, ¬ E x.1 j) →
        (Finset.univ.filter (fun r => seen r ≠ decide (hit (next (u0 x.1) r) {x.1} (Nm x.1)))).card ≤ e₀ →
        dec (u0 x.1) seen = false at hf0
      rw [hu0x] at hf0
      exact hf0 (fun j hj => (Finset.mem_filter.mp hj).2) hdist0
    have htrue : dec uv seen = true := by
      have hf1 := (hfits x.1 (insert x.2 (Nm x.1)) seen).2 x.2 (Finset.mem_insert_self _ _) hmx.1
      have hf1' : (Finset.univ.filter (fun r => seen r ≠ w1 r)).card ≤ err x.1 x.2 → dec uv seen = true := by
        simpa only [hu1x, w1] using hf1
      exact hf1' hdist1
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  have hD_disj : Set.PairwiseDisjoint (M : Set (Fin p × Fin q)) D := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hrX hrY
    obtain ⟨P, Q, hPQ⟩ := hrect (next uv r)
    have hflip : ∀ z : Fin p × Fin q, r ∈ D z → z.1 ∈ P ∧ z.2 ∈ Q ∧ ∀ j' ∈ Q, E z.1 j' := by
      intro z hz
      have hne := (Finset.mem_filter.mp hz).2
      have h1 : ¬ hit (next uv r) {z.1} (Nm z.1) ∧ hit (next uv r) {z.1} (insert z.2 (Nm z.1)) := by
        by_cases h0 : hit (next uv r) {z.1} (Nm z.1)
        · have h1' : hit (next uv r) {z.1} (insert z.2 (Nm z.1)) := by
            rw [hPQ] at h0 ⊢
            exact ⟨h0.1, let ⟨j', hj', hj'Q⟩ := h0.2; ⟨j', Finset.mem_insert_of_mem hj', hj'Q⟩⟩
          simp [h0, h1'] at hne
        · by_cases h1' : hit (next uv r) {z.1} (insert z.2 (Nm z.1))
          · exact ⟨h0, h1'⟩
          · simp [h0, h1'] at hne
      rw [hPQ, hPQ] at h1
      obtain ⟨hnot0, hz1P, j', hj'ins, hj'Q⟩ := h1
      rw [Finset.mem_insert] at hj'ins
      rcases hj'ins with rfl | hj'Nm
      · refine ⟨hz1P, hj'Q, fun j'' hj''Q => ?_⟩
        by_contra hnE
        exact hnot0 ⟨hz1P, j'', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnE⟩, hj''Q⟩
      · exact absurd ⟨hz1P, j', hj'Nm, hj'Q⟩ hnot0
    obtain ⟨_, hxQ, hxAll⟩ := hflip x hrX
    obtain ⟨_, hyQ, hyAll⟩ := hflip y hrY
    have hne1 : x.1 ≠ y.1 := fun h => hxy (matching_fst_inj hMfst hx hy h)
    have hne2 : x.2 ≠ y.2 := fun h => hxy (matching_snd_inj hMsnd hx hy h)
    exact hC4 x.1 y.1 x.2 y.2 hne1 hne2 (hxAll x.2 hxQ) (hxAll y.2 hyQ) (hyAll x.2 hxQ) (hyAll y.2 hyQ)
  calc ∑ x ∈ M, (1 + e₀ + err x.1 x.2)
      ≤ ∑ x ∈ M, (D x).card := Finset.sum_le_sum hD_card
    _ = (M.biUnion D).card := (Finset.card_biUnion hD_disj).symm
    _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
    _ = b := by simp

lemma cover_to_fits {p q n : ℕ}
    (hit : Finset (Fin n × Fin n) → Finset (Fin p) → Finset (Fin q) → Prop)
    (hrect_all : ∀ H : Finset (Fin n × Fin n),
      ∃ (A : Finset (Fin p)) (B : Finset (Fin q)),
        ∀ (i : Fin p) (Y : Finset (Fin q)), hit H {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B)
    (hreal : ∀ (A : Finset (Fin p)) (B : Finset (Fin q)),
      ∃ H : Finset (Fin n × Fin n),
        ∀ (i : Fin p) (Y : Finset (Fin q)), hit H {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B)
    (E : Fin p → Fin q → Prop) (a b e₀ : ℕ) (err : Fin p → Fin q → ℕ)
    (c : ℕ) (hca : c ≤ a)
    (S : Finset (Fin p)) (T : Finset (Fin q)) (part : Fin p → Fin (2 ^ (a - c)))
    (hST : S.card + T.card ≤ c)
    (hcov : ∀ (v : Fin (2 ^ (a - c))) (M : Finset (Fin p × Fin q)),
      (∀ x ∈ M, E x.1 x.2 ∧ x.1 ∉ S ∧ x.2 ∉ T ∧ part x.1 = v) →
      (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
      (∑ x ∈ M, (1 + e₀ + err x.1 x.2)) ≤ b) :
    ∃ (first : Fin a → Finset (Fin n × Fin n))
      (next : (Fin a → Bool) → Fin b → Finset (Fin n × Fin n))
      (dec : (Fin a → Bool) → (Fin b → Bool) → Bool),
      ∀ (i : Fin p) (Y : Finset (Fin q)) (seen : Fin b → Bool),
        let u := fun h => @decide (hit (first h) {i} Y) (Classical.propDecidable _)
        let dist := (Finset.univ.filter (fun h => seen h ≠ @decide (hit (next u h) {i} Y) (Classical.propDecidable _))).card
        ((∀ j ∈ Y, ¬ E i j) → dist ≤ e₀ → dec u seen = false) ∧
        (∀ j ∈ Y, E i j → dist ≤ err i j → dec u seen = true) := by
  classical
  let maskOf (A : Finset (Fin p)) (B : Finset (Fin q)) : Finset (Fin n × Fin n) := (hreal A B).choose
  have hmaskOf : ∀ A B i Y, hit (maskOf A B) {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B :=
    fun A B => (hreal A B).choose_spec
  let emptyMask := maskOf ∅ ∅
  have hemptyMask : ∀ i Y, ¬ hit emptyMask {i} Y := by
    intro i Y h
    rw [hmaskOf] at h
    exact Finset.notMem_empty i h.1
  let leftStar (s : Fin p) : Finset (Fin n × Fin n) := maskOf {s} (Finset.univ.filter (fun j => E s j))
  have hleftStar : ∀ s i Y, hit (leftStar s) {i} Y ↔ i = s ∧ ∃ j ∈ Y, E s j := by
    intro s i Y
    simp [leftStar, hmaskOf]
  let rightStar (t : Fin q) : Finset (Fin n × Fin n) := maskOf (Finset.univ.filter (fun i => E i t)) {t}
  have hrightStar : ∀ t i Y, hit (rightStar t) {i} Y ↔ E i t ∧ t ∈ Y := by
    intro t i Y
    simp only [rightStar, hmaskOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hE, j, hjY, rfl⟩; exact ⟨hE, hjY⟩
    · rintro ⟨hE, htY⟩; exact ⟨hE, t, htY, rfl⟩
  let eS : Fin S.card ≃ { s // s ∈ S } := S.equivFin.symm
  let eT : Fin T.card ≃ { t // t ∈ T } := T.equivFin.symm
  let first : Fin a → Finset (Fin n × Fin n) := fun h =>
    if h1 : h.val < S.card then leftStar (eS ⟨h.val, h1⟩).1
    else if h2 : h.val < S.card + T.card then rightStar (eT ⟨h.val - S.card, by omega⟩).1
    else if h3 : h.val < c then emptyMask
    else maskOf (Finset.univ.filter (fun i => decodeVal (a - c) (part i).val ⟨h.val - c, by omega⟩ = true)) Finset.univ
  have hegerv : ∀ v : Fin (2 ^ (a - c)),
      ∃ (α : Fin p → ℕ) (β : Fin q → ℕ),
        (∑ i : Fin p, α i) + (∑ j : Fin q, β j) ≤ b ∧
        ∀ i j, E i j → i ∉ S → j ∉ T → part i = v → 1 + e₀ + err i j ≤ α i + β j := by
    intro v
    let w : Fin p → Fin q → ℕ := fun i j =>
      if E i j ∧ i ∉ S ∧ j ∉ T ∧ part i = v then 1 + e₀ + err i j else 0
    have hwb : ∀ M : Finset (Fin p × Fin q),
        (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
        (∑ x ∈ M, w x.1 x.2) ≤ b := by
      intro M hMf hMs
      let M' := M.filter (fun x => E x.1 x.2 ∧ x.1 ∉ S ∧ x.2 ∉ T ∧ part x.1 = v)
      have hsub : M' ⊆ M := Finset.filter_subset _ _
      have hM'f : (M'.image Prod.fst).card = M'.card :=
        Finset.card_image_of_injOn (fun x hx y hy heq => matching_fst_inj hMf (hsub hx) (hsub hy) heq)
      have hM's : (M'.image Prod.snd).card = M'.card :=
        Finset.card_image_of_injOn (fun x hx y hy heq => matching_snd_inj hMs (hsub hx) (hsub hy) heq)
      have hsum : ∑ x ∈ M, w x.1 x.2 = ∑ x ∈ M', (1 + e₀ + err x.1 x.2) := by
        rw [Finset.sum_filter]
      rw [hsum]
      exact hcov v M' (fun x hx => (Finset.mem_filter.mp hx).2) hM'f hM's
    obtain ⟨α, β, hsum, hv⟩ := egervary w b hwb
    refine ⟨α, β, hsum, fun i j hE hiS hjT hpv => ?_⟩
    have := hv i j
    simp only [w, if_pos (And.intro hE (And.intro hiS (And.intro hjT hpv)))] at this
    exact this
  let α : Fin (2 ^ (a - c)) → Fin p → ℕ := fun v => (hegerv v).choose
  let β : Fin (2 ^ (a - c)) → Fin q → ℕ := fun v => (hegerv v).choose_spec.choose
  have hαβ_sum : ∀ v, (∑ i : Fin p, α v i) + (∑ j : Fin q, β v j) ≤ b :=
    fun v => (hegerv v).choose_spec.choose_spec.1
  have hαβ_cov : ∀ v i j, E i j → i ∉ S → j ∉ T → part i = v → 1 + e₀ + err i j ≤ α v i + β v j :=
    fun v => (hegerv v).choose_spec.choose_spec.2
  let leftList (v : Fin (2 ^ (a - c))) : List (Finset (Fin n × Fin n)) :=
    (List.finRange p).flatMap (fun i => List.replicate (α v i) (leftStar i))
  let rightList (v : Fin (2 ^ (a - c))) : List (Finset (Fin n × Fin n)) :=
    (List.finRange q).flatMap (fun j => List.replicate (β v j) (rightStar j))
  let allList (v : Fin (2 ^ (a - c))) : List (Finset (Fin n × Fin n)) := leftList v ++ rightList v
  have hallList_len : ∀ v, (allList v).length ≤ b := by
    intro v
    have hL : (leftList v).length = ∑ i : Fin p, α v i := by
      simp only [leftList, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
    have hR : (rightList v).length = ∑ j : Fin q, β v j := by
      simp only [rightList, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
    simp only [allList, List.length_append, hL, hR]
    exact hαβ_sum v
  let vOf (u : Fin a → Bool) : Fin (2 ^ (a - c)) :=
    ⟨bitsVal (a - c) (fun k => u ⟨c + k.val, by omega⟩), bitsVal_lt _ _⟩
  let next : (Fin a → Bool) → Fin b → Finset (Fin n × Fin n) := fun u r =>
    (allList (vOf u)).getD r.val emptyMask
  let dec : (Fin a → Bool) → (Fin b → Bool) → Bool := fun u seen =>
    if ∃ h : Fin a, h.val < S.card + T.card ∧ u h = true then true
    else decide (e₀ < (Finset.univ.filter (fun r : Fin b => seen r = true)).card)
  refine ⟨first, next, dec, fun i Y seen => ?_⟩
  dsimp only
  let u : Fin a → Bool := fun h => decide (hit (first h) {i} Y)
  have hallList_sound : ∀ v (H : Finset (Fin n × Fin n)), H ∈ allList v →
      (∃ s : Fin p, H = leftStar s) ∨ (∃ t : Fin q, H = rightStar t) := by
    intro v H hH
    simp only [allList, leftList, rightList, List.mem_append, List.mem_flatMap, List.mem_replicate] at hH
    rcases hH with ⟨s, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  constructor
  · intro hnoE hdist
    have hno_paid : ¬ ∃ h : Fin a, h.val < S.card + T.card ∧ u h = true := by
      rintro ⟨h, hlt, hu⟩
      simp only [u, decide_eq_true_eq] at hu
      by_cases h1 : h.val < S.card
      · simp only [first, dif_pos h1, hleftStar] at hu
        obtain ⟨rfl, j, hjY, hE⟩ := hu
        exact hnoE j hjY hE
      · simp only [first, dif_neg h1, dif_pos hlt, hrightStar] at hu
        exact hnoE _ hu.2 hu.1
    have hnext_false : ∀ r : Fin b, decide (hit (next u r) {i} Y) = false := by
      intro r
      rw [decide_eq_false_iff_not]
      by_cases hr : r.val < (allList (vOf u)).length
      · have hmem : next u r ∈ allList (vOf u) := by
          simp only [next, List.getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact List.getElem_mem hr
        rcases hallList_sound (vOf u) (next u r) hmem with ⟨s, hs⟩ | ⟨t, ht⟩
        · rw [hs, hleftStar]
          rintro ⟨rfl, j, hjY, hE⟩
          exact hnoE j hjY hE
        · rw [ht, hrightStar]
          rintro ⟨hE, htY⟩
          exact hnoE t htY hE
      · have heq : next u r = emptyMask := by
          simp [next, List.getD, List.getElem?_eq_none (by omega : (allList (vOf u)).length ≤ r.val)]
        rw [heq]
        exact hemptyMask i Y
    change dec u seen = false
    simp only [dec, if_neg hno_paid, decide_eq_false_iff_not, not_lt]
    have hfilt : (Finset.univ.filter (fun r : Fin b => seen r = true)) =
        (Finset.univ.filter (fun r : Fin b => seen r ≠ decide (hit (next u r) {i} Y))) := by
      ext r
      simp [hnext_false r]
    rw [hfilt]
    exact hdist
  · intro j hjY hEij hdist
    by_cases hpaid : ∃ h : Fin a, h.val < S.card + T.card ∧ u h = true
    · change dec u seen = true
      simp only [dec, if_pos hpaid]
    · by_cases hiS : i ∈ S
      · exfalso
        let idx := S.equivFin ⟨i, hiS⟩
        have hlt : idx.val < S.card + T.card := by omega
        have hlt1 : idx.val < S.card := idx.isLt
        have hlt_a : idx.val < a := by omega
        apply hpaid
        refine ⟨⟨idx.val, hlt_a⟩, hlt, ?_⟩
        simp only [u, first, dif_pos hlt1, hleftStar, decide_eq_true_eq]
        have heq : (eS ⟨idx.val, hlt1⟩).1 = i := by
          have : eS idx = ⟨i, hiS⟩ := Equiv.symm_apply_apply _ _
          exact congrArg Subtype.val this
        rw [heq]
        exact ⟨rfl, j, hjY, hEij⟩
      · by_cases hjT : j ∈ T
        · exfalso
          let idx := T.equivFin ⟨j, hjT⟩
          have hlt2 : S.card + idx.val < S.card + T.card := by omega
          have hge1 : ¬ (S.card + idx.val < S.card) := by omega
          have hlt_a : S.card + idx.val < a := by omega
          apply hpaid
          refine ⟨⟨S.card + idx.val, hlt_a⟩, hlt2, ?_⟩
          simp only [u, first, dif_neg hge1, dif_pos hlt2, hrightStar, decide_eq_true_eq]
          have heq : (eT ⟨S.card + idx.val - S.card, by omega⟩).1 = j := by
            have hidx : (⟨S.card + idx.val - S.card, by omega⟩ : Fin T.card) = idx := Fin.ext (by simp)
            rw [hidx]
            have : eT idx = ⟨j, hjT⟩ := Equiv.symm_apply_apply _ _
            exact congrArg Subtype.val this
          rw [heq]
          exact ⟨hEij, hjY⟩
        · change dec u seen = true
          simp only [dec, if_neg hpaid, decide_eq_true_eq]
          have hv_eq : vOf u = part i := by
            apply Fin.ext
            simp only [vOf]
            have hbits : (fun k : Fin (a - c) => u ⟨c + k.val, by omega⟩) = decodeVal (a - c) (part i).val := by
              funext k
              have h1 : ¬ (c + k.val < S.card) := by omega
              have h2 : ¬ (c + k.val < S.card + T.card) := by omega
              have h3 : ¬ (c + k.val < c) := by omega
              have hfin : (⟨c + k.val - c, by omega⟩ : Fin (a - c)) = k := Fin.ext (by dsimp; omega)
              simp only [u, first, dif_neg h1, dif_neg h2, dif_neg h3, hmaskOf, Finset.mem_filter,
                Finset.mem_univ, true_and, hfin]
              cases hb : decodeVal (a - c) (part i).val k
              · simp [hb]
              · simp [hb]; exact ⟨j, hjY⟩
            rw [hbits, bitsVal_decodeVal _ _ (part i).isLt]
          let w : Fin b → Bool := fun r => decide (hit (next u r) {i} Y)
          let P : Finset (Fin n × Fin n) → Bool := fun H => decide (hit H {i} Y)
          have hPempty : P emptyMask = false := decide_eq_false (hemptyMask i Y)
          have hw_card : (Finset.univ.filter (fun r : Fin b => w r = true)).card =
              (allList (part i)).countP P := by
            have := countP_eq_card_filter_getD (allList (part i)) b emptyMask P (hallList_len (part i)) hPempty
            simpa only [w, P, next, hv_eq] using this
          have hPleft : P (leftStar i) = true := by
            simp only [P, hleftStar, decide_eq_true_eq]
            exact ⟨trivial, j, hjY, hEij⟩
          have hPright : P (rightStar j) = true := by
            simp only [P, hrightStar, decide_eq_true_eq]
            exact ⟨hEij, hjY⟩
          have hcountL : α (part i) i ≤ (leftList (part i)).countP P := by
            simp only [leftList, List.countP_flatMap, Function.comp_def, List.countP_replicate]
            have hsum_eq : ((List.finRange p).map (fun i' => if P (leftStar i') then α (part i) i' else 0)).sum =
                ∑ i' : Fin p, (if P (leftStar i') then α (part i) i' else 0) := (Fin.sum_univ_def _).symm
            rw [hsum_eq]
            have hle := Finset.single_le_sum (f := fun i' : Fin p => if P (leftStar i') then α (part i) i' else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simpa [hPleft] using hle
          have hcountR : β (part i) j ≤ (rightList (part i)).countP P := by
            simp only [rightList, List.countP_flatMap, Function.comp_def, List.countP_replicate]
            have hsum_eq : ((List.finRange q).map (fun j' => if P (rightStar j') then β (part i) j' else 0)).sum =
                ∑ j' : Fin q, (if P (rightStar j') then β (part i) j' else 0) := (Fin.sum_univ_def _).symm
            rw [hsum_eq]
            have hle := Finset.single_le_sum (f := fun j' : Fin q => if P (rightStar j') then β (part i) j' else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simpa [hPright] using hle
          have hcount_all : 1 + e₀ + err i j ≤ (Finset.univ.filter (fun r : Fin b => w r = true)).card := by
            rw [hw_card]
            simp only [allList, List.countP_append]
            have hcov_ij := hαβ_cov (part i) i j hEij hiS hjT rfl
            omega
          have hsub_seen : Finset.univ.filter (fun r : Fin b => w r = true) ⊆
              (Finset.univ.filter (fun r : Fin b => seen r = true)) ∪
              (Finset.univ.filter (fun r : Fin b => seen r ≠ w r)) := by
            intro r hr
            have hwr := (Finset.mem_filter.mp hr).2
            rw [Finset.mem_union]
            by_cases hs : seen r = true
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
            · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hs (heq.trans hwr)⟩)
          have hcard_le := (Finset.card_le_card hsub_seen).trans (Finset.card_union_le _ _)
          have hdist_w : (Finset.univ.filter (fun r : Fin b => seen r ≠ w r)).card ≤ err i j := hdist
          omega

def uFin {n : ℕ} (A B : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := A ∪ B
def iFin {n : ℕ} (A B : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := A ∩ B
def sFin {n : ℕ} (A B : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := A \ B
def imgL {p n : ℕ} (L : Fin p → Fin n × Fin n) (X : Finset (Fin p)) : Finset (Fin n × Fin n) := X.image L
def imgR {q n : ℕ} (R : Fin q → Fin n × Fin n) (Y : Finset (Fin q)) : Finset (Fin n × Fin n) := Y.image R
def imgCells {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) := Finset.univ.image (fun r => (r, σ r))
def imgFstN {n : ℕ} (Z : Finset (Fin n × Fin n)) : Finset (Fin n) := Z.image Prod.fst
def imgSndN {n : ℕ} (Z : Finset (Fin n × Fin n)) : Finset (Fin n) := Z.image Prod.snd
def imgFstP {p q : ℕ} (M : Finset (Fin p × Fin q)) : Finset (Fin p) := M.image Prod.fst
def imgSndQ {p q : ℕ} (M : Finset (Fin p × Fin q)) : Finset (Fin q) := M.image Prod.snd
def filtNe {b : ℕ} (seen w : Fin b → Bool) : Finset (Fin b) := Finset.univ.filter (fun h => seen h ≠ w h)

end PEqualNP.Outside.L_pcx_558_aux

theorem PEqualNP.Outside.L_pcx_558 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q n : Nat), 0 < p → 0 < q →
  ∀ (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
    (F K : Finset (Fin n × Fin n)),
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    let W := F ∪ (DL ∪ DR)
    let cells := fun a : Equiv.Perm (Fin n) =>
      Finset.univ.image (fun r : Fin n => (r, a r))
    let hit := fun (H : Finset (Fin n × Fin n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
      ∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H
    Function.Injective L → Function.Injective R → Disjoint DL DR →
    Disjoint F (DL ∪ DR) → K ⊆ W → K.card ≤ p + q - 2 →
    (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ i j, ∃ a : Equiv.Perm (Fin n), cells a ⊆ W ∧
      cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) →
    ∀ (E : Fin p → Fin q → Prop) (a b e₀ : Nat) (err : Fin p → Fin q → Nat),
      let fits : Prop :=
        ∃ (first : Fin a → Finset (Fin n × Fin n))
          (next : (Fin a → Bool) → Fin b → Finset (Fin n × Fin n))
          (dec : (Fin a → Bool) → (Fin b → Bool) → Bool),
          ∀ (i : Fin p) (Y : Finset (Fin q)) (seen : Fin b → Bool),
            let u := fun h => decide (hit (first h) {i} Y)
            let dist := (Finset.univ.filter (fun h => seen h ≠
              decide (hit (next u h) {i} Y))).card
            ((∀ j ∈ Y, ¬ E i j) → dist ≤ e₀ → dec u seen = false) ∧
            (∀ j ∈ Y, E i j → dist ≤ err i j → dec u seen = true)
      let cover := fun (c g : Nat) =>
        ∃ (S : Finset (Fin p)) (T : Finset (Fin q)) (part : Fin p → Fin g),
          S.card + T.card ≤ c ∧
          ∀ (v : Fin g) (M : Finset (Fin p × Fin q)),
            (∀ x ∈ M, E x.1 x.2 ∧ x.1 ∉ S ∧ x.2 ∉ T ∧ part x.1 = v) →
            (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
            (∑ x ∈ M, (1 + e₀ + err x.1 x.2)) ≤ b
      (∀ i i' j j', i ≠ i' → j ≠ j' → E i j → E i j' → E i' j → ¬ E i' j') →
      (fits → cover a (2^a)) ∧
        (∀ c, c ≤ a → cover c (2^(a-c)) → fits)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p q n hp hq L R F K DL DR W cells hit hL hR hDdisj hFdisj hKW hKcard hforest hpair E a b e₀ err fits cover hC4
  let DL' := PEqualNP.Outside.L_pcx_558_aux.imgL L Finset.univ
  let DR' := PEqualNP.Outside.L_pcx_558_aux.imgR R Finset.univ
  let W' := PEqualNP.Outside.L_pcx_558_aux.uFin F (PEqualNP.Outside.L_pcx_558_aux.uFin DL' DR')
  have hDL_eq : DL = DL' := by
    ext e; simp [DL, DL', PEqualNP.Outside.L_pcx_558_aux.imgL]
  have hDR_eq : DR = DR' := by
    ext e; simp [DR, DR', PEqualNP.Outside.L_pcx_558_aux.imgR]
  have hW_eq : W = W' := by
    ext e; simp [W, W', PEqualNP.Outside.L_pcx_558_aux.uFin, DL, DR, DL', DR',
      PEqualNP.Outside.L_pcx_558_aux.imgL, PEqualNP.Outside.L_pcx_558_aux.imgR]
  have hcells_eq : ∀ σ : Equiv.Perm (Fin n),
      cells σ = PEqualNP.Outside.L_pcx_558_aux.imgCells σ := by
    intro σ; ext e; simp [cells, PEqualNP.Outside.L_pcx_558_aux.imgCells]
  have hDdisj' : Disjoint DL' DR' := by
    rw [← hDL_eq, ← hDR_eq]; exact hDdisj
  have hFdisj' : Disjoint F (PEqualNP.Outside.L_pcx_558_aux.uFin DL' DR') := by
    have heq : DL ∪ DR = PEqualNP.Outside.L_pcx_558_aux.uFin DL' DR' := by
      ext e; simp [DL, DR, DL', DR', PEqualNP.Outside.L_pcx_558_aux.uFin,
        PEqualNP.Outside.L_pcx_558_aux.imgL, PEqualNP.Outside.L_pcx_558_aux.imgR]
    rw [← heq]; exact hFdisj
  have hKW' : K ⊆ W' := by rw [← hW_eq]; exact hKW
  have hforest' : ∀ Z : Finset (Fin n × Fin n),
      Z ⊆ PEqualNP.Outside.L_pcx_558_aux.sFin W' K → Z.Nonempty →
      Z.card < (PEqualNP.Outside.L_pcx_558_aux.imgFstN Z).card +
        (PEqualNP.Outside.L_pcx_558_aux.imgSndN Z).card := by
    intro Z hZ hZne
    have hWK_eq : W \ K = PEqualNP.Outside.L_pcx_558_aux.sFin W' K := by
      ext e
      simp [PEqualNP.Outside.L_pcx_558_aux.sFin, hW_eq]
    have hlt := hforest Z (hWK_eq ▸ hZ) hZne
    have h1 : Z.image Prod.fst = PEqualNP.Outside.L_pcx_558_aux.imgFstN Z := by
      ext r; simp [PEqualNP.Outside.L_pcx_558_aux.imgFstN]
    have h2 : Z.image Prod.snd = PEqualNP.Outside.L_pcx_558_aux.imgSndN Z := by
      ext c; simp [PEqualNP.Outside.L_pcx_558_aux.imgSndN]
    rwa [h1, h2] at hlt
  have hpair' : ∀ i j, ∃ σ : Equiv.Perm (Fin n),
      PEqualNP.Outside.L_pcx_558_aux.imgCells σ ⊆ W' ∧
      PEqualNP.Outside.L_pcx_558_aux.iFin (PEqualNP.Outside.L_pcx_558_aux.imgCells σ) DL' = {L i} ∧
      PEqualNP.Outside.L_pcx_558_aux.iFin (PEqualNP.Outside.L_pcx_558_aux.imgCells σ) DR' = {R j} := by
    intro i j
    obtain ⟨σ, hσW, hσL, hσR⟩ := hpair i j
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [← hcells_eq σ, ← hW_eq]; exact hσW
    · have heq : cells σ ∩ DL = PEqualNP.Outside.L_pcx_558_aux.iFin (PEqualNP.Outside.L_pcx_558_aux.imgCells σ) DL' := by
        ext e; simp [PEqualNP.Outside.L_pcx_558_aux.iFin, hcells_eq σ, hDL_eq]
      rw [← heq]; exact hσL
    · have heq : cells σ ∩ DR = PEqualNP.Outside.L_pcx_558_aux.iFin (PEqualNP.Outside.L_pcx_558_aux.imgCells σ) DR' := by
        ext e; simp [PEqualNP.Outside.L_pcx_558_aux.iFin, hcells_eq σ, hDR_eq]
      rw [← heq]; exact hσR
  obtain ⟨hrect_raw, hreal_raw⟩ :=
    PEqualNP.Outside.L_pcx_558_aux.board_rect_char hp hq L R F K hL hR hDdisj' hFdisj' hKW' hKcard hforest' hpair'
  have hhit_bridge : ∀ H i Y,
      hit H {i} Y ↔
      ∃ σ : Equiv.Perm (Fin n),
        PEqualNP.Outside.L_pcx_558_aux.imgCells σ ⊆
          PEqualNP.Outside.L_pcx_558_aux.iFin
            (PEqualNP.Outside.L_pcx_558_aux.uFin F
              (PEqualNP.Outside.L_pcx_558_aux.uFin {L i} (PEqualNP.Outside.L_pcx_558_aux.imgR R Y))) H := by
    intro H i Y
    have hset : (F ∪ (({i} : Finset (Fin p)).image L ∪ Y.image R)) ∩ H =
        PEqualNP.Outside.L_pcx_558_aux.iFin
          (PEqualNP.Outside.L_pcx_558_aux.uFin F
            (PEqualNP.Outside.L_pcx_558_aux.uFin {L i} (PEqualNP.Outside.L_pcx_558_aux.imgR R Y))) H := by
      ext e
      simp [PEqualNP.Outside.L_pcx_558_aux.iFin, PEqualNP.Outside.L_pcx_558_aux.uFin,
        PEqualNP.Outside.L_pcx_558_aux.imgR]
    change (∃ σ, cells σ ⊆ (F ∪ (({i} : Finset (Fin p)).image L ∪ Y.image R)) ∩ H) ↔ _
    rw [hset]
    constructor
    · rintro ⟨σ, hσ⟩; exact ⟨σ, hcells_eq σ ▸ hσ⟩
    · rintro ⟨σ, hσ⟩; exact ⟨σ, (hcells_eq σ).symm ▸ hσ⟩
  have hrect : ∀ H, ∃ (A : Finset (Fin p)) (B : Finset (Fin q)),
      ∀ i Y, hit H {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B := by
    intro H
    obtain ⟨A, B, hAB⟩ := hrect_raw H
    exact ⟨A, B, fun i Y => (hhit_bridge H i Y).trans (hAB i Y)⟩
  have hreal : ∀ (A : Finset (Fin p)) (B : Finset (Fin q)), ∃ H,
      ∀ i Y, hit H {i} Y ↔ i ∈ A ∧ ∃ j ∈ Y, j ∈ B := by
    intro A B
    obtain ⟨H, hH⟩ := hreal_raw A B
    exact ⟨H, fun i Y => (hhit_bridge H i Y).trans (hH i Y)⟩
  have hfilt_eq : ∀ (seen w : Fin b → Bool),
      Finset.univ.filter (fun h => seen h ≠ w h) = PEqualNP.Outside.L_pcx_558_aux.filtNe seen w := by
    intro seen w; ext h; simp [PEqualNP.Outside.L_pcx_558_aux.filtNe]
  constructor
  · rintro ⟨first, next, dec, hfits⟩
    obtain ⟨S, T, part, hST, hcov⟩ :=
      PEqualNP.Outside.L_pcx_558_aux.fits_to_cover hit hrect E a b e₀ err hC4 first next dec (fun i Y seen => by
        have hf := hfits i Y seen
        dsimp only at hf ⊢
        rw [hfilt_eq] at hf
        exact hf)
    refine ⟨S, T, part, hST, fun v M hM hMf hMs => ?_⟩
    have h1 : M.image Prod.fst = PEqualNP.Outside.L_pcx_558_aux.imgFstP M := by
      ext x; simp [PEqualNP.Outside.L_pcx_558_aux.imgFstP]
    have h2 : M.image Prod.snd = PEqualNP.Outside.L_pcx_558_aux.imgSndQ M := by
      ext x; simp [PEqualNP.Outside.L_pcx_558_aux.imgSndQ]
    rw [h1] at hMf; rw [h2] at hMs
    exact hcov v M hM hMf hMs
  · intro c hca ⟨S, T, part, hST, hcov⟩
    obtain ⟨first, next, dec, hfits⟩ :=
      PEqualNP.Outside.L_pcx_558_aux.cover_to_fits hit hrect hreal E a b e₀ err c hca S T part hST (fun v M hM hMf hMs => by
        have h1 : M.image Prod.fst = PEqualNP.Outside.L_pcx_558_aux.imgFstP M := by
          ext x; simp [PEqualNP.Outside.L_pcx_558_aux.imgFstP]
        have h2 : M.image Prod.snd = PEqualNP.Outside.L_pcx_558_aux.imgSndQ M := by
          ext x; simp [PEqualNP.Outside.L_pcx_558_aux.imgSndQ]
        exact hcov v M hM (by rw [h1]; exact hMf) (by rw [h2]; exact hMs))
    refine ⟨first, next, dec, fun i Y seen => ?_⟩
    have hf := hfits i Y seen
    dsimp only at hf ⊢
    rw [hfilt_eq]
    exact hf
