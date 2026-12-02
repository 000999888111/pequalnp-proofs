import Mathlib
import PEqualNP.Defs

-- The graph extraction helpers are from lean/PEqualNP/Outside/L_pcx_549.lean,
-- accepted in 381b8b832ab88b2ea4ac04ac4b0edbe113325f40.
-- The original helper namespace is renamed for this file.

namespace PEqualNP.Outside.L_pcx_550_aux

private lemma transGen_head {α : Type*} {R : α → α → Prop} {a c : α}
    (h : Relation.TransGen R a c) : ∃ b, R a b ∧ Relation.ReflTransGen R b c := by
  induction h with
  | single hab => exact ⟨_, hab, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    obtain ⟨b0, hab0, hb0⟩ := ih
    exact ⟨b0, hab0, hb0.tail hbc⟩

private lemma rt_mono {α : Type*} {R S : α → α → Prop} (h : ∀ x y, R x y → S x y)
    {a b : α} (hp : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

private lemma rt_trans_t {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen R a b) (h2 : Relation.TransGen R b c) : Relation.TransGen R a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hab _ ih => exact Relation.TransGen.head hab ih

private lemma t_trans_rt {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.TransGen R a b) (h2 : Relation.ReflTransGen R b c) : Relation.TransGen R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact ih.tail hxy

private lemma exists_nodup_path {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.Nodup ∧ l.head? = some a ∧ l.getLast? = some b ∧
      ∀ k : ℕ, (hk : k + 1 < l.length) → R l[k] l[k + 1] := by
  induction h with
  | refl =>
    exact ⟨[a], List.nodup_singleton a, rfl, rfl, fun k hk => by simp at hk⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hnd, hhd, hlst, hstep⟩ := ih
    by_cases hmem : d ∈ l
    · obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hmem
      let l' := l.take (k + 1)
      have hlen' : l'.length = k + 1 := by simp [l', Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      refine ⟨l', hnd.sublist (List.take_sublist _ _), ?_, ?_, ?_⟩
      · cases l with
        | nil => simp at hk
        | cons x xs => simp [l'] at hhd ⊢; exact hhd
      · rw [List.getLast?_eq_getElem?]
        simp [l', hlen', List.getElem?_take_of_lt, hlk]
      · intro j hj
        rw [hlen'] at hj
        simp only [l', List.getElem_take]
        exact hstep j (by omega)
    · refine ⟨l ++ [d], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton d, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hxy; exact hmem (hxy ▸ hx)
      · cases l with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hjlt]
          exact hstep j hjlt
        · have hjeq : j + 1 = l.length := by omega
          have hpos : 0 < l.length := by omega
          have hlj : l[j] = c := by
            have hgl := List.getLast?_eq_getElem? (l := l)
            rw [hlst, List.getElem?_eq_getElem (by omega)] at hgl
            have := Option.some.inj hgl.symm
            have hj2 : j = l.length - 1 := by omega
            subst hj2; exact this
          rw [List.getElem_append_left (by omega), hlj,
              List.getElem_append_right (by omega)]
          have : j + 1 - l.length = 0 := by omega
          simp only [this, List.getElem_singleton]
          exact hcd

private lemma konig_cover {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (k : ℕ)
    (hmax : ∀ M : Finset (α × β), M ⊆ E → (M.image Prod.fst).card = M.card →
      (M.image Prod.snd).card = M.card → M.card ≤ k) :
    ∃ (R0 : Finset α) (C0 : Finset β), R0.card + C0.card ≤ k ∧
      ∀ e ∈ E, e.1 ∈ R0 ∨ e.2 ∈ C0 := by
  classical
  let isM : Finset (α × β) → Prop := fun M =>
    M ⊆ E ∧ (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card
  let ms := E.powerset.filter isM
  have hne : ms.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    Finset.empty_subset _, by simp, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image ms Finset.card hne
  obtain ⟨hME, hMfst, hMsnd⟩ := (Finset.mem_filter.mp hMmem).2
  have hMle : M.card ≤ k := hmax M hME hMfst hMsnd
  have hMinj1 : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.1 = e2.1 → e1 = e2 := by
    have hinj := (Finset.card_image_iff (f := Prod.fst) (s := M)).mp hMfst
    exact fun e1 h1 e2 h2 heq => hinj h1 h2 heq
  have hMinj2 : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.2 = e2.2 → e1 = e2 := by
    have hinj := (Finset.card_image_iff (f := Prod.snd) (s := M)).mp hMsnd
    exact fun e1 h1 e2 h2 heq => hinj h1 h2 heq
  let step : α → α → Prop := fun r1 r2 => ∃ c : β, (r1, c) ∈ E ∧ (r2, c) ∈ M
  let UL : Finset α := Finset.univ \ M.image Prod.fst
  let Rreach : Finset α := Finset.univ.filter (fun r => ∃ r0 ∈ UL, Relation.ReflTransGen step r0 r)
  let Creach : Finset β := Finset.univ.filter (fun c => ∃ r ∈ Rreach, (r, c) ∈ E)
  let R0 : Finset α := Finset.univ \ Rreach
  let C0 : Finset β := Creach
  have hcov : ∀ e ∈ E, e.1 ∈ R0 ∨ e.2 ∈ C0 := by
    intro e he
    by_cases hr : e.1 ∈ Rreach
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, hr, he⟩
    · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
  have hC0_matched : ∀ c ∈ C0, c ∈ M.image Prod.snd := by
    intro c hc
    by_contra hnot
    obtain ⟨r, hr, hrE⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨r0, hr0UL, hpath⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨l, hnd, hhd, hlst, hstep⟩ := exists_nodup_path hpath
    have hlen_pos : 0 < l.length := by
      cases l with
      | nil => simp at hhd
      | cons _ _ => simp
    have hstep_c : ∀ j : Fin (l.length - 1), ∃ cj : β,
        (l[j.val]'(by omega), cj) ∈ E ∧ (l[j.val + 1]'(by omega), cj) ∈ M :=
      fun j => hstep j.val (by omega)
    choose cs hcsE hcsM using hstep_c
    let delSet : Finset (α × β) := Finset.univ.image (fun j : Fin (l.length - 1) =>
      (l[j.val + 1]'(by omega), cs j))
    let addSet : Finset (α × β) := insert (r, c) (Finset.univ.image (fun j : Fin (l.length - 1) =>
      (l[j.val]'(by omega), cs j)))
    let M' : Finset (α × β) := (M \ delSet) ∪ addSet
    have hdel_sub : delSet ⊆ M := by
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact hcsM j
    have hadd_sub : addSet ⊆ E := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hm
      · exact hrE
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        exact hcsE j
    have hM'E : M' ⊆ E := Finset.union_subset (Finset.sdiff_subset.trans hME) hadd_sub
    have hl0 : l[0] = r0 := by
      cases l with
      | nil => simp at hlen_pos
      | cons x xs => simp at hhd; exact hhd
    have hllast : l[l.length - 1] = r := by
      have hgl := List.getLast?_eq_getElem? (l := l)
      rw [hlst, List.getElem?_eq_getElem (by omega)] at hgl
      exact Option.some.inj hgl.symm
    have hcs_inj : Function.Injective cs := by
      intro j1 j2 heq
      have h1 := hcsM j1
      have h2 := hcsM j2
      have hpeq := hMinj2 _ h1 _ h2 heq
      have hleq : l[j1.val + 1]'(by omega) = l[j2.val + 1]'(by omega) := congrArg Prod.fst hpeq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp hleq
      exact Fin.ext (by omega)
    have hdel_card : delSet.card = l.length - 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j1 j2 heq
        have hleq : l[j1.val + 1]'(by omega) = l[j2.val + 1]'(by omega) := congrArg Prod.fst heq
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hleq
        exact Fin.ext (by omega)
    have hrc_notin : (r, c) ∉ Finset.univ.image (fun j : Fin (l.length - 1) => (l[j.val]'(by omega), cs j)) := by
      intro hm
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hm
      have hceq : cs j = c := congrArg Prod.snd heq
      exact hnot (Finset.mem_image.mpr ⟨(l[j.val + 1]'(by omega), cs j), hcsM j, hceq⟩)
    have hadd_card : addSet.card = l.length := by
      rw [Finset.card_insert_of_notMem hrc_notin, Finset.card_image_of_injective]
      · simp; omega
      · intro j1 j2 heq
        have hleq : l[j1.val]'(by omega) = l[j2.val]'(by omega) := congrArg Prod.fst heq
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hleq
        exact Fin.ext hidx
    have hdisj_fst : ∀ e1 ∈ M \ delSet, ∀ e2 ∈ addSet, e1.1 ≠ e2.1 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨he1M, he1nd⟩ := Finset.mem_sdiff.mp h1
      rcases Finset.mem_insert.mp h2 with rfl | hm
      · by_cases hlen1 : l.length = 1
        · have hr0eq : r0 = r := by
            have h0 : l[0]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
            exact hl0.symm.trans (h0.trans hllast)
          have hnotM : r0 ∉ M.image Prod.fst := (Finset.mem_sdiff.mp hr0UL).2
          exact hnotM (Finset.mem_image.mpr ⟨e1, he1M, heq.trans hr0eq.symm⟩)
        · let jlast : Fin (l.length - 1) := ⟨l.length - 2, by omega⟩
          have hj1 : l[jlast.val + 1]'(by omega) = r := by
            have hidx : jlast.val + 1 = l.length - 1 := by simp [jlast]; omega
            simp only [hidx]; exact hllast
          have he1eq : e1 = (l[jlast.val + 1]'(by omega), cs jlast) :=
            hMinj1 e1 he1M _ (hcsM jlast) (heq.trans hj1.symm)
          exact he1nd (he1eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ jlast))
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        by_cases hj0 : j.val = 0
        · have hlj0 : l[j.val]'(by omega) = r0 := by rw [← hl0]; congr 1
          have hnotM : r0 ∉ M.image Prod.fst := (Finset.mem_sdiff.mp hr0UL).2
          exact hnotM (Finset.mem_image.mpr ⟨e1, he1M, heq.trans hlj0⟩)
        · let jprev : Fin (l.length - 1) := ⟨j.val - 1, by omega⟩
          have hjp : l[jprev.val + 1]'(by omega) = l[j.val]'(by omega) := by
            congr 1; simp [jprev]; omega
          have he1eq : e1 = (l[jprev.val + 1]'(by omega), cs jprev) :=
            hMinj1 e1 he1M _ (hcsM jprev) (heq.trans hjp.symm)
          exact he1nd (he1eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ jprev))
    have hdisj_snd : ∀ e1 ∈ M \ delSet, ∀ e2 ∈ addSet, e1.2 ≠ e2.2 := by
      intro e1 h1 e2 h2 heq
      obtain ⟨he1M, he1nd⟩ := Finset.mem_sdiff.mp h1
      rcases Finset.mem_insert.mp h2 with rfl | hm
      · exact hnot (Finset.mem_image.mpr ⟨e1, he1M, heq⟩)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        have he1eq : e1 = (l[j.val + 1]'(by omega), cs j) :=
          hMinj2 e1 he1M _ (hcsM j) heq
        exact he1nd (he1eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hdisj_sets : Disjoint (M \ delSet) addSet := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hdisj_fst e h1 e h2 rfl
    have hM'fst : (M'.image Prod.fst).card = M'.card := by
      rw [Finset.card_image_iff]
      intro e1 h1 e2 h2 heq
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · exact hMinj1 e1 (Finset.mem_sdiff.mp h1a).1 e2 (Finset.mem_sdiff.mp h2a).1 heq
      · exact absurd heq (hdisj_fst e1 h1a e2 h2b)
      · exact absurd heq.symm (hdisj_fst e2 h2a e1 h1b)
      · rcases Finset.mem_insert.mp h1b with rfl | hm1 <;> rcases Finset.mem_insert.mp h2b with rfl | hm2
        · rfl
        · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hm2
          have h1e : l[l.length - 1]'(by omega) = l[j2.val]'(by omega) := hllast.trans heq
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1e
          omega
        · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hm1
          have h1e : l[j1.val]'(by omega) = l[l.length - 1]'(by omega) := heq.trans hllast.symm
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1e
          omega
        · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hm1
          obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hm2
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
          have hj : j1 = j2 := Fin.ext hidx
          subst hj; rfl
    have hM'snd : (M'.image Prod.snd).card = M'.card := by
      rw [Finset.card_image_iff]
      intro e1 h1 e2 h2 heq
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · exact hMinj2 e1 (Finset.mem_sdiff.mp h1a).1 e2 (Finset.mem_sdiff.mp h2a).1 heq
      · exact absurd heq (hdisj_snd e1 h1a e2 h2b)
      · exact absurd heq.symm (hdisj_snd e2 h2a e1 h1b)
      · rcases Finset.mem_insert.mp h1b with rfl | hm1 <;> rcases Finset.mem_insert.mp h2b with rfl | hm2
        · rfl
        · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hm2
          exact absurd (Finset.mem_image.mpr ⟨(l[j2.val + 1]'(by omega), cs j2), hcsM j2, heq.symm⟩) hnot
        · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hm1
          exact absurd (Finset.mem_image.mpr ⟨(l[j1.val + 1]'(by omega), cs j1), hcsM j1, heq⟩) hnot
        · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hm1
          obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hm2
          have hj : j1 = j2 := hcs_inj heq
          subst hj; rfl
    have hM'card : M'.card = M.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff_of_subset hdel_sub, hdel_card, hadd_card]
      have hle_m : l.length - 1 ≤ M.card := by
        rw [← hdel_card]; exact Finset.card_le_card hdel_sub
      omega
    have hM'mem : M' ∈ ms := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'E, hM'E, hM'fst, hM'snd⟩
    have hle := hMmax M' hM'mem
    omega
  have hR0_matched : ∀ r ∈ R0, r ∈ M.image Prod.fst := by
    intro r hr
    by_contra hnot
    have hrUL : r ∈ UL := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩
    have hrR : r ∈ Rreach := Finset.mem_filter.mpr ⟨Finset.mem_univ r, r, hrUL, Relation.ReflTransGen.refl⟩
    exact (Finset.mem_sdiff.mp hr).2 hrR
  let ML := M.filter (fun e => e.1 ∈ R0)
  let MR := M.filter (fun e => e.2 ∈ C0)
  have hMLR_disj : Disjoint ML MR := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have heM : e ∈ M := (Finset.mem_filter.mp h1).1
    have hr0 : e.1 ∈ R0 := (Finset.mem_filter.mp h1).2
    have hc0 : e.2 ∈ C0 := (Finset.mem_filter.mp h2).2
    obtain ⟨r', hr'R, hr'E⟩ := (Finset.mem_filter.mp hc0).2
    obtain ⟨r0, hr0UL, hp⟩ := (Finset.mem_filter.mp hr'R).2
    have heR : e.1 ∈ Rreach := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r0, hr0UL,
      hp.tail ⟨e.2, hr'E, heM⟩⟩
    exact (Finset.mem_sdiff.mp hr0).2 heR
  have hML_card : ML.card = R0.card := by
    have himg : ML.image Prod.fst = R0 := by
      ext r; simp only [ML, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hr⟩, rfl⟩; exact hr
      · intro hr
        obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp (hR0_matched r hr)
        exact ⟨e, ⟨heM, hr⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq =>
      hMinj1 e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1 heq)).symm
  have hMR_card : MR.card = C0.card := by
    have himg : MR.image Prod.snd = C0 := by
      ext c; simp only [MR, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hc⟩, rfl⟩; exact hc
      · intro hc
        obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp (hC0_matched c hc)
        exact ⟨e, ⟨heM, hc⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq =>
      hMinj2 e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1 heq)).symm
  have hsum_le : R0.card + C0.card ≤ M.card := by
    rw [← hML_card, ← hMR_card, ← Finset.card_union_of_disjoint hMLR_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  exact ⟨R0, C0, by omega, hcov⟩

private lemma good_exchange {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hcard : A.card = B.card + 2)
    (x y z w : α) (hxA : x ∈ A) (hyA : y ∈ A) (hzA : z ∈ A)
    (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z)
    (μ1 : β → α) (hμ1_inj : Set.InjOn μ1 B)
    (hμ1_mem : ∀ b ∈ B, (μ1 b, b) ∈ E ∧ μ1 b ∈ A ∧ μ1 b ≠ x ∧ μ1 b ≠ z)
    (μ2 : β → α) (hμ2_inj : Set.InjOn μ2 B)
    (hμ2_mem : ∀ b ∈ B, (μ2 b, b) ∈ E ∧ μ2 b ∈ A ∧ μ2 b ≠ y ∧ μ2 b ≠ w) :
    (∃ μ : β → α, Set.InjOn μ B ∧ ∀ b ∈ B, (μ b, b) ∈ E ∧ μ b ∈ A ∧ μ b ≠ y ∧ μ b ≠ z) ∨
    (∃ μ : β → α, Set.InjOn μ B ∧ ∀ b ∈ B, (μ b, b) ∈ E ∧ μ b ∈ A ∧ μ b ≠ x ∧ μ b ≠ y) := by
  classical
  have himg1 : B.image μ1 = A \ {x, z} := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, haA, hax, haz⟩ := hμ1_mem b hbB
      exact Finset.mem_sdiff.mpr ⟨haA, by simp [hax, haz]⟩
    · rw [Finset.card_image_of_injOn hμ1_inj]
      have hsub : ({x, z} : Finset α) ⊆ A := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
        · exact hxA
        · rw [Finset.mem_singleton.mp h]; exact hzA
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxz]
      omega
  have hinv_ex : ∀ a ∈ A \ {x, z}, ∃ b ∈ B, μ1 b = a := by
    intro a ha
    rw [← himg1] at ha
    exact Finset.mem_image.mp ha
  let inv1 : α → β := fun a =>
    if h : a ∈ A \ {x, z} then Classical.choose (hinv_ex a h) else Classical.choice ⟨Classical.choose (Finset.card_pos.mp (by
      have hyin : y ∈ A \ {x, z} := Finset.mem_sdiff.mpr ⟨hyA, by simp [hyx, hyz]⟩
      have : 0 < (A \ {x, z}).card := Finset.card_pos.mpr ⟨y, hyin⟩
      rw [← himg1] at this
      exact Finset.Nonempty.card_pos (Finset.image_nonempty.mp (Finset.card_pos.mp this))))⟩
  have hinv1_spec : ∀ a (ha : a ∈ A \ {x, z}), inv1 a ∈ B ∧ μ1 (inv1 a) = a := by
    intro a ha
    simp only [inv1, dif_pos ha]
    exact Classical.choose_spec (hinv_ex a ha)
  let step : α → α := fun a => if a ∈ A \ {x, z} then μ2 (inv1 a) else a
  let seq : ℕ → α := fun k => step^[k] y
  have hseq_A : ∀ k, seq k ∈ A := by
    intro k
    induction k with
    | zero => exact hyA
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      dsimp only [step]
      split_ifs with h
      · exact (hμ2_mem _ (hinv1_spec _ h).1).2.1
      · exact ih
  have hstep_inj : ∀ a1 ∈ A \ {x, z}, ∀ a2 ∈ A \ {x, z}, step a1 = step a2 → a1 = a2 := by
    intro a1 h1 a2 h2 heq
    simp only [step, if_pos h1, if_pos h2] at heq
    have hb := hμ2_inj (hinv1_spec a1 h1).1 (hinv1_spec a2 h2).1 heq
    rw [← (hinv1_spec a1 h1).2, ← (hinv1_spec a2 h2).2, hb]
  have hstep_ne_y : ∀ a ∈ A \ {x, z}, step a ≠ y := by
    intro a ha
    simp only [step, if_pos ha]
    exact (hμ2_mem _ (hinv1_spec a ha).1).2.2.1
  have hex_hit : ∃ t : ℕ, seq t = x ∨ seq t = z := by
    by_contra hnone
    push_neg at hnone
    have hall_in : ∀ k, seq k ∈ A \ {x, z} := fun k =>
      Finset.mem_sdiff.mpr ⟨hseq_A k, by simp [(hnone k).1, (hnone k).2]⟩
    have hseq_inj : Function.Injective seq := by
      intro i j heq
      wlog hle : i ≤ j generalizing i j
      · exact (this heq.symm (by omega)).symm
      induction i generalizing j with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [seq, Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at heq
          exact absurd heq.symm (hstep_ne_y _ (hall_in j'))
      | succ i' ih =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [seq, Function.iterate_succ_apply'] at heq
          have hprev := hstep_inj _ (hall_in i') _ (hall_in j') heq
          exact congrArg Nat.succ (ih hprev (by omega))
    have hcard_le : (Finset.range (A.card + 1)).card ≤ A.card := by
      rw [← Finset.card_image_of_injective (Finset.range (A.card + 1)) hseq_inj]
      exact Finset.card_le_card (fun a ha => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; exact hseq_A k)
    simp at hcard_le
  let t := Nat.find hex_hit
  have ht_hit : seq t = x ∨ seq t = z := Nat.find_spec hex_hit
  have ht_min : ∀ k < t, seq k ∈ A \ {x, z} := fun k hk => by
    have hnot := Nat.find_min hex_hit hk
    push_neg at hnot
    exact Finset.mem_sdiff.mpr ⟨hseq_A k, by simp [hnot.1, hnot.2]⟩
  have hseq_inj_lt : ∀ i j, i ≤ t → j ≤ t → seq i = seq j → i = j := by
    intro i j
    wlog hle : i ≤ j generalizing i j
    · intro hi hj heq; exact (this j i (by omega) hj hi heq.symm).symm
    intro hi hj heq
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [seq, Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at heq
        exact absurd heq.symm (hstep_ne_y _ (ht_min j' (by omega)))
    | succ i' ih =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [seq, Function.iterate_succ_apply'] at heq
        have hprev := hstep_inj _ (ht_min i' (by omega)) _ (ht_min j' (by omega)) heq
        exact congrArg Nat.succ (ih j' (by omega) (by omega) (by omega) hprev)
  let S : Finset β := (Finset.range t).image (fun k => inv1 (seq k))
  let μ' : β → α := fun b => if b ∈ S then μ2 b else μ1 b
  have hμ'_in : ∀ b ∈ B, (μ' b, b) ∈ E ∧ μ' b ∈ A := by
    intro b hb
    dsimp only [μ']
    split_ifs
    · exact ⟨(hμ2_mem b hb).1, (hμ2_mem b hb).2.1⟩
    · exact ⟨(hμ1_mem b hb).1, (hμ1_mem b hb).2.1⟩
  have hstep_seq : ∀ k < t, μ2 (inv1 (seq k)) = seq (k + 1) := by
    intro k hk
    rw [show seq (k + 1) = step (seq k) from Function.iterate_succ_apply' step k y]
    simp only [step, if_pos (ht_min k hk)]
  have hμ'_notS_notseq : ∀ b ∈ B, b ∉ S → ∀ k ≤ t, μ1 b ≠ seq k := by
    intro b hb hbS k hk heq
    by_cases hkt : k = t
    · subst hkt
      rcases ht_hit with hx | hz
      · exact (hμ1_mem b hb).2.2.1 (heq.trans hx)
      · exact (hμ1_mem b hb).2.2.2 (heq.trans hz)
    · have hklt : k < t := by omega
      have hbi : inv1 (seq k) = b :=
        hμ1_inj (hinv1_spec _ (ht_min k hklt)).1 hb ((hinv1_spec _ (ht_min k hklt)).2.trans heq.symm)
      exact hbS (hbi ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hklt))
  have hμ'_inj : Set.InjOn μ' B := by
    intro b1 h1 b2 h2 heq
    dsimp only [μ'] at heq
    by_cases hs1 : b1 ∈ S <;> by_cases hs2 : b2 ∈ S
    · simp only [if_pos hs1, if_pos hs2] at heq
      exact hμ2_inj h1 h2 heq
    · simp only [if_pos hs1, if_neg hs2] at heq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs1
      have hklt : k < t := Finset.mem_range.mp hk
      exact absurd (heq.symm.trans (hstep_seq k hklt)) (hμ'_notS_notseq b2 h2 hs2 (k + 1) (by omega))
    · simp only [if_neg hs1, if_pos hs2] at heq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs2
      have hklt : k < t := Finset.mem_range.mp hk
      exact absurd (heq.trans (hstep_seq k hklt)) (hμ'_notS_notseq b1 h1 hs1 (k + 1) (by omega))
    · simp only [if_neg hs1, if_neg hs2] at heq
      exact hμ1_inj h1 h2 heq
  have hμ'_ne_y : ∀ b ∈ B, μ' b ≠ y := by
    intro b hb
    dsimp only [μ']
    split_ifs with hs
    · exact (hμ2_mem b hb).2.2.1
    · exact hμ'_notS_notseq b hb hs 0 (Nat.zero_le t)
  rcases ht_hit with htx | htz
  · left
    refine ⟨μ', hμ'_inj, fun b hb => ⟨(hμ'_in b hb).1, (hμ'_in b hb).2, hμ'_ne_y b hb, ?_⟩⟩
    dsimp only [μ']
    split_ifs with hs
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      have hklt : k < t := Finset.mem_range.mp hk
      rw [hstep_seq k hklt]
      by_cases hk1 : k + 1 = t
      · rw [hk1, htx]; exact hxz
      · exact (Finset.mem_sdiff.mp (ht_min (k + 1) (by omega))).2 |> fun h => by simp at h; exact h.2
    · exact (hμ1_mem b hb).2.2.2
  · right
    refine ⟨μ', hμ'_inj, fun b hb => ⟨(hμ'_in b hb).1, (hμ'_in b hb).2, ?_, hμ'_ne_y b hb⟩⟩
    dsimp only [μ']
    split_ifs with hs
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      have hklt : k < t := Finset.mem_range.mp hk
      rw [hstep_seq k hklt]
      by_cases hk1 : k + 1 = t
      · rw [hk1, htz]; exact hxz.symm
      · exact (Finset.mem_sdiff.mp (ht_min (k + 1) (by omega))).2 |> fun h => by simp at h; exact h.1
    · exact (hμ1_mem b hb).2.2.1

private lemma grid_graph_le_six {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1)
    (a : Fin m → α) (b : Fin m → β)
    (hadj : ∀ i j, G.Adj i j ↔ a i ≠ a j ∧ b i ≠ b j) :
    m ≤ 6 := by
  classical
  have hinj : Function.Injective (fun i => (a i, b i)) := by
    intro i j heq
    by_contra hne
    have hai : a i = a j := congrArg Prod.fst heq
    have hbi : b i = b j := congrArg Prod.snd heq
    have hcom : Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k) =
        Finset.univ.filter (fun k => G.Adj i k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj, hai, hbi, and_self]
    have h1 := hdeg i
    have h2 := hc4 i j hne
    rw [hcom] at h2; omega
  let E : Finset (α × β) := Finset.univ.image (fun i => (a i, b i))
  have hEcard : E.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hno3 : ∀ M : Finset (α × β), M ⊆ E → (M.image Prod.fst).card = M.card →
      (M.image Prod.snd).card = M.card → M.card ≤ 2 := by
    intro M hME hMf hMs
    by_contra hgt
    have hge3 : 3 ≤ M.card := by omega
    obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    obtain ⟨e2, he2⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem he1; omega : 0 < (M.erase e1).card)
    have he2M : e2 ∈ M := (Finset.mem_erase.mp he2).2
    have h12 : e2 ≠ e1 := (Finset.mem_erase.mp he2).1
    obtain ⟨e3, he3⟩ := Finset.card_pos.mp (by
      have h1 := Finset.card_erase_of_mem he1
      have h2 := Finset.card_erase_of_mem he2
      omega : 0 < ((M.erase e1).erase e2).card)
    have he3M : e3 ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp he3).2).2
    have h32 : e3 ≠ e2 := (Finset.mem_erase.mp he3).1
    have h31 : e3 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp he3).2).1
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (hME he1)
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (hME he2M)
    obtain ⟨i3, _, rfl⟩ := Finset.mem_image.mp (hME he3M)
    have hf := (Finset.card_image_iff (f := Prod.fst) (s := M)).mp hMf
    have hs := (Finset.card_image_iff (f := Prod.snd) (s := M)).mp hMs
    have ha12 : a i1 ≠ a i2 := fun h => h12 (hf he2M he1 h.symm)
    have hb12 : b i1 ≠ b i2 := fun h => h12 (hs he2M he1 h.symm)
    have ha23 : a i2 ≠ a i3 := fun h => h32 (hf he3M he2M h.symm)
    have hb23 : b i2 ≠ b i3 := fun h => h32 (hs he3M he2M h.symm)
    have ha31 : a i3 ≠ a i1 := fun h => h31 (hf he3M he1 h)
    have hb31 : b i3 ≠ b i1 := fun h => h31 (hs he3M he1 h)
    exact htri i1 i2 i3 ((hadj i1 i2).mpr ⟨ha12, hb12⟩)
      ((hadj i2 i3).mpr ⟨ha23, hb23⟩) ((hadj i3 i1).mpr ⟨ha31, hb31⟩)
  obtain ⟨R0, C0, hRC, hcov⟩ := konig_cover E 2 hno3
  by_cases hm0 : m = 0
  · omega
  have hcov_i : ∀ i : Fin m, a i ∈ R0 ∨ b i ∈ C0 := fun i =>
    hcov (a i, b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrow_le3 : ∀ (r1 r2 : α), r1 ≠ r2 → (∀ i : Fin m, a i = r1 ∨ a i = r2) → m ≤ 6 := by
    intro r1 r2 hr12 hall
    let S1 := Finset.univ.filter (fun i : Fin m => a i = r1)
    let S2 := Finset.univ.filter (fun i : Fin m => a i = r2)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hr12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => hall i⟩
    have hsum : S1.card + S2.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hle3 : ∀ (A B : Finset (Fin m)) (ra rb : α), ra ≠ rb →
        (∀ i ∈ A, a i = ra) → (∀ j ∈ B, a j = rb) →
        (∀ i, i ∈ A ∨ i ∈ B) → B.card ≤ 3 := by
      intro A B ra rb hrab hA hB hAB
      by_contra hgt3
      have hB4 : 4 ≤ B.card := by omega
      have hA_ge2 : 2 ≤ A.card := by
        obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hdj := hdeg j0
        have hsub : Finset.univ.filter (fun i => G.Adj j0 i) ⊆ A := by
          intro i hi
          have hadj_ji := (hadj j0 i).mp (Finset.mem_filter.mp hi).2
          rcases hAB i with h1 | h2
          · exact h1
          · exact absurd ((hB j0 hj0).trans (hB i h2).symm) hadj_ji.1
        exact hdj.trans (Finset.card_le_card hsub)
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hi1; omega : 0 < (A.erase i1).card)
      have hi2A : i2 ∈ A := (Finset.mem_erase.mp hi2).2
      have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
      let B' := B.filter (fun j => b j ≠ b i1 ∧ b j ≠ b i2)
      have hB'_sub : B' ⊆ Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k) := by
        intro j hj
        obtain ⟨hjB, hb1, hb2⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
        · exact (hadj i1 j).mpr ⟨by rw [hA i1 hi1, hB j hjB]; exact hrab, hb1.symm⟩
        · exact (hadj i2 j).mpr ⟨by rw [hA i2 hi2A, hB j hjB]; exact hrab, hb2.symm⟩
      have hB'_le1 : B'.card ≤ 1 := (Finset.card_le_card hB'_sub).trans (hc4 i1 i2 h12)
      have hB_minus : (B.filter (fun j => b j = b i1 ∨ b j = b i2)).card ≤ 2 := by
        have hsub : (B.filter (fun j => b j = b i1 ∨ b j = b i2)).image b ⊆ {b i1, b i2} := by
          intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have h := (Finset.mem_filter.mp hj).2
          simp [h]
        have hinjB : Set.InjOn b B := fun j1 h1 j2 h2 heq =>
          hinj (Prod.ext ((hB j1 h1).trans (hB j2 h2).symm) heq)
        have h1 := Finset.card_image_of_injOn (hinjB.mono (Finset.filter_subset (fun j => b j = b i1 ∨ b j = b i2) B))
        rw [← h1]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hB_split : B.card = B'.card + (B.filter (fun j => b j = b i1 ∨ b j = b i2)).card := by
        have hdisjB : Disjoint B' (B.filter (fun j => b j = b i1 ∨ b j = b i2)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; tauto
        have hunionB : B' ∪ B.filter (fun j => b j = b i1 ∨ b j = b i2) = B := by
          ext j; simp only [B', Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
      omega
    have hS1_le : S1.card ≤ 3 := hle3 S2 S1 r2 r1 hr12.symm
      (fun j hj => (Finset.mem_filter.mp hj).2) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i => (hall i).symm.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hS2_le : S2.card ≤ 3 := hle3 S1 S2 r1 r2 hr12
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun i => (hall i).imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    omega
  have hcol_le3 : ∀ (c1 c2 : β), c1 ≠ c2 → (∀ i : Fin m, b i = c1 ∨ b i = c2) → m ≤ 6 := by
    intro c1 c2 hc12 hall
    let S1 := Finset.univ.filter (fun i : Fin m => b i = c1)
    let S2 := Finset.univ.filter (fun i : Fin m => b i = c2)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hc12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => hall i⟩
    have hsum : S1.card + S2.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hle3 : ∀ (A B : Finset (Fin m)) (ca cb : β), ca ≠ cb →
        (∀ i ∈ A, b i = ca) → (∀ j ∈ B, b j = cb) →
        (∀ i, i ∈ A ∨ i ∈ B) → B.card ≤ 3 := by
      intro A B ca cb hcab hA hB hAB
      by_contra hgt3
      have hB4 : 4 ≤ B.card := by omega
      have hA_ge2 : 2 ≤ A.card := by
        obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hdj := hdeg j0
        have hsub : Finset.univ.filter (fun i => G.Adj j0 i) ⊆ A := by
          intro i hi
          have hadj_ji := (hadj j0 i).mp (Finset.mem_filter.mp hi).2
          rcases hAB i with h1 | h2
          · exact h1
          · exact absurd ((hB j0 hj0).trans (hB i h2).symm) hadj_ji.2
        exact hdj.trans (Finset.card_le_card hsub)
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hi1; omega : 0 < (A.erase i1).card)
      have hi2A : i2 ∈ A := (Finset.mem_erase.mp hi2).2
      have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
      let B' := B.filter (fun j => a j ≠ a i1 ∧ a j ≠ a i2)
      have hB'_sub : B' ⊆ Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k) := by
        intro j hj
        obtain ⟨hjB, ha1, ha2⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
        · exact (hadj i1 j).mpr ⟨ha1.symm, by rw [hA i1 hi1, hB j hjB]; exact hcab⟩
        · exact (hadj i2 j).mpr ⟨ha2.symm, by rw [hA i2 hi2A, hB j hjB]; exact hcab⟩
      have hB'_le1 : B'.card ≤ 1 := (Finset.card_le_card hB'_sub).trans (hc4 i1 i2 h12)
      have hB_minus : (B.filter (fun j => a j = a i1 ∨ a j = a i2)).card ≤ 2 := by
        have hsub : (B.filter (fun j => a j = a i1 ∨ a j = a i2)).image a ⊆ {a i1, a i2} := by
          intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have h := (Finset.mem_filter.mp hj).2
          simp [h]
        have hinjB : Set.InjOn a B := fun j1 h1 j2 h2 heq =>
          hinj (Prod.ext heq ((hB j1 h1).trans (hB j2 h2).symm))
        have h1 := Finset.card_image_of_injOn (hinjB.mono (Finset.filter_subset (fun j => a j = a i1 ∨ a j = a i2) B))
        rw [← h1]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hB_split : B.card = B'.card + (B.filter (fun j => a j = a i1 ∨ a j = a i2)).card := by
        have hdisjB : Disjoint B' (B.filter (fun j => a j = a i1 ∨ a j = a i2)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; tauto
        have hunionB : B' ∪ B.filter (fun j => a j = a i1 ∨ a j = a i2) = B := by
          ext j; simp only [B', Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
      omega
    have hS1_le : S1.card ≤ 3 := hle3 S2 S1 c2 c1 hc12.symm
      (fun j hj => (Finset.mem_filter.mp hj).2) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i => (hall i).symm.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hS2_le : S2.card ≤ 3 := hle3 S1 S2 c1 c2 hc12
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun i => (hall i).imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    omega
  have h1row : ∀ r0 : α, (∀ i : Fin m, a i = r0) → False := by
    intro r0 hall
    have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
    have h2 := hdeg i0
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => G.Adj i0 j)).card)
    have h := (hadj i0 j).mp (Finset.mem_filter.mp hj).2
    exact h.1 ((hall i0).trans (hall j).symm)
  have h1col : ∀ c0 : β, (∀ i : Fin m, b i = c0) → False := by
    intro c0 hall
    have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
    have h2 := hdeg i0
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => G.Adj i0 j)).card)
    have h := (hadj i0 j).mp (Finset.mem_filter.mp hj).2
    exact h.2 ((hall i0).trans (hall j).symm)
  rcases hR0 : R0.card with _ | _ | _
  · rcases hC0 : C0.card with _ | _ | _
    · have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      rcases hcov_i i0 with h | h <;> simp [Finset.card_eq_zero.mp hR0, Finset.card_eq_zero.mp hC0] at h
    · obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hC0
      exfalso; apply h1col c0; intro i
      rcases hcov_i i with h | h
      · simp [Finset.card_eq_zero.mp hR0] at h
      · rw [hc0] at h; exact Finset.mem_singleton.mp h
    · obtain ⟨c1, c2, hne, hpair⟩ := Finset.card_eq_two.mp (by omega : C0.card = 2)
      exact hcol_le3 c1 c2 hne (fun i => by
        rcases hcov_i i with h | h
        · simp [Finset.card_eq_zero.mp hR0] at h
        · rw [hpair] at h; simpa using h)
  · rcases hC0 : C0.card with _ | _
    · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hR0
      exfalso; apply h1row r0; intro i
      rcases hcov_i i with h | h
      · rw [hr0] at h; exact Finset.mem_singleton.mp h
      · simp [Finset.card_eq_zero.mp hC0] at h
    · have hC01 : C0.card = 1 := by omega
      obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hR0
      obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hC01
      exfalso
      let SR := Finset.univ.filter (fun i : Fin m => a i = r0 ∧ b i ≠ c0)
      let SC := Finset.univ.filter (fun i : Fin m => b i = c0 ∧ a i ≠ r0)
      have hall_rc : ∀ i : Fin m, i ∈ SR ∨ i ∈ SC := by
        intro i
        rcases hcov_i i with hr | hc
        · rw [hr0, Finset.mem_singleton] at hr
          by_cases hbc : b i = c0
          · exfalso
            have h2 := hdeg i
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => G.Adj i j)).card)
            have h := (hadj i j).mp (Finset.mem_filter.mp hj).2
            rcases hcov_i j with hrj | hcj
            · rw [hr0, Finset.mem_singleton] at hrj; exact h.1 (hr.trans hrj.symm)
            · rw [hc0, Finset.mem_singleton] at hcj; exact h.2 (hbc.trans hcj.symm)
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hbc⟩
        · rw [hc0, Finset.mem_singleton] at hc
          by_cases har : a i = r0
          · exfalso
            have h2 := hdeg i
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => G.Adj i j)).card)
            have h := (hadj i j).mp (Finset.mem_filter.mp hj).2
            rcases hcov_i j with hrj | hcj
            · rw [hr0, Finset.mem_singleton] at hrj; exact h.1 (har.trans hrj.symm)
            · rw [hc0, Finset.mem_singleton] at hcj; exact h.2 (hc.trans hcj.symm)
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, har⟩
      have hbip : ∀ i ∈ SR, ∀ j ∈ SC, G.Adj i j := by
        intro i hi j hj
        obtain ⟨_, hai, hbi⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hbj, haj⟩ := Finset.mem_filter.mp hj
        exact (hadj i j).mpr ⟨fun e => haj (e.symm.trans hai), fun e => hbi (e.trans hbj)⟩
      have hSR_ge2 : 2 ≤ SR.card := by
        have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
        rcases hall_rc i0 with hi0 | hi0
        · obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by have := hdeg i0; omega : 0 < (Finset.univ.filter (fun j => G.Adj i0 j)).card)
          have hj0SC : j0 ∈ SC := by
            rcases hall_rc j0 with h1 | h2
            · exfalso; have h := (hadj i0 j0).mp (Finset.mem_filter.mp hj0).2
              exact h.1 ((Finset.mem_filter.mp hi0).2.1.trans (Finset.mem_filter.mp h1).2.1.symm)
            · exact h2
          have hsub : Finset.univ.filter (fun i => G.Adj j0 i) ⊆ SR := by
            intro i hi
            rcases hall_rc i with h1 | h2
            · exact h1
            · exfalso; have h := (hadj j0 i).mp (Finset.mem_filter.mp hi).2
              exact h.2 ((Finset.mem_filter.mp hj0SC).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
          exact (hdeg j0).trans (Finset.card_le_card hsub)
        · have hsub : Finset.univ.filter (fun i => G.Adj i0 i) ⊆ SR := by
            intro i hi
            rcases hall_rc i with h1 | h2
            · exact h1
            · exfalso; have h := (hadj i0 i).mp (Finset.mem_filter.mp hi).2
              exact h.2 ((Finset.mem_filter.mp hi0).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
          exact (hdeg i0).trans (Finset.card_le_card hsub)
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < SR.card)
      obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hi1; omega : 0 < (SR.erase i1).card)
      have hi2SR : i2 ∈ SR := (Finset.mem_erase.mp hi2).2
      have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
      have hSC_ge2 : 2 ≤ SC.card := by
        have hsub : Finset.univ.filter (fun j => G.Adj i1 j) ⊆ SC := by
          intro j hj
          rcases hall_rc j with h1 | h2
          · exfalso; have h := (hadj i1 j).mp (Finset.mem_filter.mp hj).2
            exact h.1 ((Finset.mem_filter.mp hi1).2.1.trans (Finset.mem_filter.mp h1).2.1.symm)
          · exact h2
        exact (hdeg i1).trans (Finset.card_le_card hsub)
      have hSC_sub : SC ⊆ Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbip i1 hi1 j hj, hbip i2 hi2SR j hj⟩
      have hle1 := (Finset.card_le_card hSC_sub).trans (hc4 i1 i2 h12)
      omega
  · have hR02 : R0.card = 2 := by omega
    have hC00 : C0.card = 0 := by omega
    obtain ⟨r1, r2, hne, hpair⟩ := Finset.card_eq_two.mp hR02
    exact hrow_le3 r1 r2 hne (fun i => by
      rcases hcov_i i with h | h
      · rw [hpair] at h; simpa using h
      · simp [Finset.card_eq_zero.mp hC00] at h)

private lemma exists_matching_n_sub_1 {m n : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hm : 6 < m)
    (hdeg : ∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1)
    (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hpos_inj : Function.Injective pos) (hdisj : Disjoint F (Finset.univ.image pos))
    (hchar : ∀ X : Finset (Fin m), X.card ≤ 2 →
      ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
       ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) :
    ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ M.card + 1 = n ∧
      (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card := by
  classical
  have hno_pm_F : ¬ ∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F := by
    have h0 := hchar ∅ (by simp)
    simpa using h0
  have hle_n1 : ∀ M : Finset (Fin n × Fin n), M ⊆ F →
      (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card → M.card ≤ n - 1 := by
    intro M hMF hMf hMs
    have hle_n : M.card ≤ n := by
      rw [← hMf]
      exact (Finset.card_le_univ _).trans (by simp)
    by_contra hgt
    have hMn : M.card = n := by omega
    have hfst_univ : M.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hMf, hMn, Fintype.card_fin])
    have hsnd_univ : M.image Prod.snd = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hMs, hMn, Fintype.card_fin])
    have hEX : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ M := by
      intro r
      have hr : r ∈ M.image Prod.fst := hfst_univ ▸ Finset.mem_univ r
      obtain ⟨e, heM, her⟩ := Finset.mem_image.mp hr
      exact ⟨e.2, by cases e; simp only at her; subst her; exact heM⟩
    choose f hf using hEX
    have hfinj : Function.Injective f := by
      intro r1 r2 heq
      have h2 := (Finset.card_image_iff (f := Prod.snd) (s := M)).mp hMs
      have := h2 (hf r1) (hf r2) heq
      exact congrArg Prod.fst this
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    exact hno_pm_F ⟨p, fun r => hMF (hf r)⟩
  by_contra hno_n1
  push_neg at hno_n1
  have hle_n2 : ∀ M : Finset (Fin n × Fin n), M ⊆ F →
      (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card → M.card ≤ n - 2 := by
    intro M hMF hMf hMs
    have h1 := hle_n1 M hMF hMf hMs
    have hne : M.card + 1 ≠ n := fun h => hno_n1 M hMF h hMf hMs
    omega
  obtain ⟨R0, C0, hRCle, hcov⟩ := konig_cover F (n - 2) hle_n2
  let R1 : Finset (Fin n) := Finset.univ \ R0
  let C1 : Finset (Fin n) := Finset.univ \ C0
  have hR1c : R1.card = n - R0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hC1c : C1.card = n - C0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hn_ge2 : 2 ≤ n := by
    have i0 : Fin m := ⟨0, by omega⟩
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by have := hdeg i0; omega : 0 < (Finset.univ.filter (fun j => G.Adj i0 j)).card)
    have hadj0 : G.Adj i0 j0 := (Finset.mem_filter.mp hj0).2
    have hne0 : i0 ≠ j0 := G.ne_of_adj hadj0
    obtain ⟨p, hp⟩ := (hchar {i0, j0} (Finset.card_le_two)).mpr ⟨i0, by simp, j0, by simp, hadj0⟩
    have hpi : pos i0 ∈ Finset.univ.image (fun r => (r, p r)) := by
      by_contra hnot
      have h1 := (hchar {j0} (by simp)).mp ⟨p, fun r => by
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact Finset.mem_union_left _ hF
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hX
          rcases Finset.mem_insert.mp hk with hki | hk'
          · exact absurd (hki ▸ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hnot
          · rw [Finset.mem_singleton.mp hk'] at heq
            exact Finset.mem_union_right _ (heq ▸ Finset.mem_image_of_mem pos (Finset.mem_singleton_self j0))⟩
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact G.ne_of_adj hab rfl
    have hpj : pos j0 ∈ Finset.univ.image (fun r => (r, p r)) := by
      by_contra hnot
      have h1 := (hchar {i0} (by simp)).mp ⟨p, fun r => by
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact Finset.mem_union_left _ hF
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hX
          rcases Finset.mem_insert.mp hk with hki | hk'
          · exact Finset.mem_union_right _ (by rw [← heq, hki]; exact Finset.mem_image_of_mem pos (Finset.mem_singleton_self i0))
          · rw [Finset.mem_singleton.mp hk'] at heq
            exact absurd (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hnot⟩
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact G.ne_of_adj hab rfl
    have h2sub : ({pos i0, pos j0} : Finset (Fin n × Fin n)) ⊆ Finset.univ.image (fun r => (r, p r)) := by
      intro e he; rcases Finset.mem_insert.mp he with rfl | h
      · exact hpi
      · rw [Finset.mem_singleton.mp h]; exact hpj
    have hcard_p : (Finset.univ.image (fun r => (r, p r))).card = n := by
      rw [Finset.card_image_of_injective _ (fun r1 r2 heq => congrArg Prod.fst heq), Finset.card_univ, Fintype.card_fin]
    have h2le := Finset.card_le_card h2sub
    rw [Finset.card_pair (fun h => hne0 (hpos_inj h)), hcard_p] at h2le
    exact h2le
  have hRC_eq : R0.card + C0.card = n - 2 := by
    have i0 : Fin m := ⟨0, by omega⟩
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by have := hdeg i0; omega : 0 < (Finset.univ.filter (fun j => G.Adj i0 j)).card)
    have hadj0 : G.Adj i0 j0 := (Finset.mem_filter.mp hj0).2
    obtain ⟨p, hp⟩ := (hchar {i0, j0} Finset.card_le_two).mpr ⟨i0, by simp, j0, by simp, hadj0⟩
    let Sp := (Finset.univ.image (fun r => (r, p r))).filter (fun e => e ∈ F)
    have hSp_card : n - 2 ≤ Sp.card := by
      have hsub : Finset.univ.image (fun r => (r, p r)) ⊆ Sp ∪ {pos i0, pos j0} := by
        intro e he
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hF⟩)
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hX
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Finset.mem_union_right _ (heq ▸ Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hk'] at heq
            exact Finset.mem_union_right _ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcard_p : (Finset.univ.image (fun r => (r, p r))).card = n := by
        rw [Finset.card_image_of_injective _ (fun r1 r2 heq => congrArg Prod.fst heq), Finset.card_univ, Fintype.card_fin]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le Sp {pos i0, pos j0}
      have h3 : ({pos i0, pos j0} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    have hSp_le : Sp.card ≤ R0.card + C0.card := by
      let SpL := Sp.filter (fun e => e.1 ∈ R0)
      let SpR := Sp.filter (fun e => e.2 ∈ C0)
      have hcovSp : Sp ⊆ SpL ∪ SpR := by
        intro e he
        rcases hcov e (Finset.mem_filter.mp he).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)
      have hL_le : SpL.card ≤ R0.card := by
        have hinj : Set.InjOn Prod.fst (SpL : Set (Fin n × Fin n)) := by
          intro e1 h1 e2 h2 heq
          obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          simp only at heq; subst heq; rfl
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (fun r hr => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr; exact (Finset.mem_filter.mp he).2)
      have hR_le : SpR.card ≤ C0.card := by
        have hinj : Set.InjOn Prod.snd (SpR : Set (Fin n × Fin n)) := by
          intro e1 h1 e2 h2 heq
          obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          simp only at heq; have := p.injective heq; subst this; rfl
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (fun c hc => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc; exact (Finset.mem_filter.mp he).2)
      exact (Finset.card_le_card hcovSp).trans ((Finset.card_union_le SpL SpR).trans (Nat.add_le_add hL_le hR_le))
    omega
  have hR1_card_eq : R1.card = C0.card + 2 := by
    have : R0.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hC1_card_eq : C1.card = R0.card + 2 := by
    have : C0.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  let GoodR : Fin n → Fin n → Prop := fun x y =>
    x ∈ R1 ∧ y ∈ R1 ∧ x ≠ y ∧
    ∃ μ : Fin n → Fin n, Set.InjOn μ C0 ∧
      ∀ c ∈ C0, (μ c, c) ∈ F ∧ μ c ∈ R1 ∧ μ c ≠ x ∧ μ c ≠ y
  let GoodC : Fin n → Fin n → Prop := fun x y =>
    x ∈ C1 ∧ y ∈ C1 ∧ x ≠ y ∧
    ∃ μ : Fin n → Fin n, Set.InjOn μ R0 ∧
      ∀ r ∈ R0, (r, μ r) ∈ F ∧ μ r ∈ C1 ∧ μ r ≠ x ∧ μ r ≠ y
  have hadj_iff : ∀ i j : Fin m, G.Adj i j ↔
      GoodR (pos i).1 (pos j).1 ∧ GoodC (pos i).2 (pos j).2 := by
    intro i j
    constructor
    · intro hadj
      have hne : i ≠ j := G.ne_of_adj hadj
      obtain ⟨p, hp⟩ := (hchar {i, j} Finset.card_le_two).mpr ⟨i, by simp, j, by simp, hadj⟩
      let Cp := Finset.univ.image (fun r => (r, p r))
      let Sp := Cp.filter (fun e => e ∈ F)
      have hCp_card : Cp.card = n := by
        rw [Finset.card_image_of_injective _ (fun r1 r2 heq => congrArg Prod.fst heq), Finset.card_univ, Fintype.card_fin]
      have hSp_sub : Cp ⊆ Sp ∪ {pos i, pos j} := by
        intro e he
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hF⟩)
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hX
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Finset.mem_union_right _ (heq ▸ Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hk'] at heq
            exact Finset.mem_union_right _ (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hSp_le : Sp.card ≤ n - 2 := by
        apply hle_n2 Sp (fun e he => (Finset.mem_filter.mp he).2)
        · exact Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq => by
            obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
            obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
            simp only at heq; subst heq; rfl)
        · exact Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq => by
            obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
            obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
            simp only at heq; have := p.injective heq; subst this; rfl)
      have hSp_eq : Sp.card = n - 2 := by
        have h1 := Finset.card_le_card hSp_sub
        have h2 := Finset.card_union_le Sp {pos i, pos j}
        have h3 : ({pos i, pos j} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      have hpos_in : pos i ∈ Cp ∧ pos j ∈ Cp := by
        have hdisj2 : Disjoint Sp {pos i, pos j} := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have heF : e ∈ F := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact Finset.disjoint_left.mp hdisj heF (Finset.mem_image_of_mem pos (Finset.mem_univ i))
          · rw [Finset.mem_singleton.mp h2'] at heF
            exact Finset.disjoint_left.mp hdisj heF (Finset.mem_image_of_mem pos (Finset.mem_univ j))
        have hCp_eq : Cp = Sp ∪ {pos i, pos j} := by
          apply Finset.eq_of_subset_of_card_le hSp_sub
          rw [Finset.card_union_of_disjoint hdisj2, hSp_eq, Finset.card_pair (fun h => hne (hpos_inj h)), hCp_card]
          omega
        rw [hCp_eq]; exact ⟨by simp, by simp⟩
      have hpi_eq : p (pos i).1 = (pos i).2 := by
        obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hpos_in.1
        have hr : r = (pos i).1 := congrArg Prod.fst heq
        subst hr; exact congrArg Prod.snd heq
      have hpj_eq : p (pos j).1 = (pos j).2 := by
        obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hpos_in.2
        have hr : r = (pos j).1 := congrArg Prod.fst heq
        subst hr; exact congrArg Prod.snd heq
      have hne1 : (pos i).1 ≠ (pos j).1 := by
        intro h
        have h2 : (pos i).2 = (pos j).2 := by rw [← hpi_eq, ← hpj_eq, h]
        exact hne (hpos_inj (Prod.ext h h2))
      have hne2 : (pos i).2 ≠ (pos j).2 := fun h =>
        hne1 (p.injective (hpi_eq.trans (h.trans hpj_eq.symm)))
      let SpL := Sp.filter (fun e => e.1 ∈ R0)
      let SpR := Sp.filter (fun e => e.2 ∈ C0)
      have hcovSp : Sp ⊆ SpL ∪ SpR := by
        intro e he
        rcases hcov e (Finset.mem_filter.mp he).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)
      have hL_le : SpL.card ≤ R0.card := by
        have hinj : Set.InjOn Prod.fst (SpL : Set (Fin n × Fin n)) := fun e1 h1 e2 h2 heq => by
          obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          simp only at heq; subst heq; rfl
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (fun r hr => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr; exact (Finset.mem_filter.mp he).2)
      have hR_le : SpR.card ≤ C0.card := by
        have hinj : Set.InjOn Prod.snd (SpR : Set (Fin n × Fin n)) := fun e1 h1 e2 h2 heq => by
          obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          simp only at heq; have := p.injective heq; subst this; rfl
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (fun c hc => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc; exact (Finset.mem_filter.mp he).2)
      have hL_eq : SpL.card = R0.card := by
        have h1 := Finset.card_le_card hcovSp
        have h2 := Finset.card_union_le SpL SpR
        omega
      have hR_eq : SpR.card = C0.card := by
        have h1 := Finset.card_le_card hcovSp
        have h2 := Finset.card_union_le SpL SpR
        omega
      have hLR_disj : Disjoint SpL SpR := by
        have h1 : (SpL ∪ SpR).card = SpL.card + SpR.card := by
          have ha := Finset.card_le_card hcovSp
          have hb := Finset.card_union_le SpL SpR
          omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by
          have := Finset.card_union_add_card_inter SpL SpR; omega))
      have hSpL_img : SpL.image Prod.fst = R0 := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr; exact (Finset.mem_filter.mp he).2
        · rw [Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq => by
            obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
            simp only at heq; subst heq; rfl), hL_eq]
      have hSpR_img : SpR.image Prod.snd = C0 := by
        apply Finset.eq_of_subset_of_card_le
        · intro c hc; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc; exact (Finset.mem_filter.mp he).2
        · rw [Finset.card_image_of_injOn (fun e1 h1 e2 h2 heq => by
            obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
            simp only at heq; have := p.injective heq; subst this; rfl), hR_eq]
      have hR0_spec : ∀ r ∈ R0, (r, p r) ∈ F ∧ p r ∈ C1 ∧ p r ≠ (pos i).2 ∧ p r ≠ (pos j).2 := by
        intro r hr
        rw [← hSpL_img] at hr
        obtain ⟨e, heL, rfl⟩ := Finset.mem_image.mp hr
        have heSp := (Finset.mem_filter.mp heL).1
        obtain ⟨r', _, her'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp heSp).1
        have hrr' : e.1 = r' := congrArg Prod.fst her'.symm
        have he2 : e.2 = p e.1 := by rw [hrr']; exact congrArg Prod.snd her'.symm
        have heF : (e.1, p e.1) ∈ F := by rw [← he2]; exact (Finset.mem_filter.mp heSp).2
        have hnotC0 : p e.1 ∉ C0 := by
          intro hc0
          exact Finset.disjoint_left.mp hLR_disj heL (Finset.mem_filter.mpr ⟨heSp, he2 ▸ hc0⟩)
        have hne_i : p e.1 ≠ (pos i).2 := by
          intro h; have he1 : e.1 = (pos i).1 := p.injective (h.trans hpi_eq.symm)
          have hposF : pos i ∈ F := by rw [← Prod.mk.eta (p := pos i), ← he1, ← h]; exact heF
          exact Finset.disjoint_left.mp hdisj hposF (Finset.mem_image_of_mem pos (Finset.mem_univ i))
        have hne_j : p e.1 ≠ (pos j).2 := by
          intro h; have he1 : e.1 = (pos j).1 := p.injective (h.trans hpj_eq.symm)
          have hposF : pos j ∈ F := by rw [← Prod.mk.eta (p := pos j), ← he1, ← h]; exact heF
          exact Finset.disjoint_left.mp hdisj hposF (Finset.mem_image_of_mem pos (Finset.mem_univ j))
        exact ⟨heF, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotC0⟩, hne_i, hne_j⟩
      have hC0_spec : ∀ c ∈ C0, (p.symm c, c) ∈ F ∧ p.symm c ∈ R1 ∧ p.symm c ≠ (pos i).1 ∧ p.symm c ≠ (pos j).1 := by
        intro c hc
        rw [← hSpR_img] at hc
        obtain ⟨e, heR, rfl⟩ := Finset.mem_image.mp hc
        have heSp := (Finset.mem_filter.mp heR).1
        obtain ⟨r', _, her'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp heSp).1
        have he2 : e.2 = p r' := congrArg Prod.snd her'.symm
        have he1 : p.symm e.2 = e.1 := by
          rw [he2, Equiv.symm_apply_apply]; exact congrArg Prod.fst her'
        have heF : (p.symm e.2, e.2) ∈ F := by rw [he1]; exact (Finset.mem_filter.mp heSp).2
        have hnotR0 : p.symm e.2 ∉ R0 := by
          intro hr0
          exact Finset.disjoint_left.mp hLR_disj (Finset.mem_filter.mpr ⟨heSp, he1 ▸ hr0⟩) heR
        have hne_i : p.symm e.2 ≠ (pos i).1 := by
          intro h; have h2 : e.2 = (pos i).2 := by rw [← hpi_eq, ← h, Equiv.apply_symm_apply]
          have hposF : pos i ∈ F := by rw [← Prod.mk.eta (p := pos i), ← h, ← h2]; exact heF
          exact Finset.disjoint_left.mp hdisj hposF (Finset.mem_image_of_mem pos (Finset.mem_univ i))
        have hne_j : p.symm e.2 ≠ (pos j).1 := by
          intro h; have h2 : e.2 = (pos j).2 := by rw [← hpj_eq, ← h, Equiv.apply_symm_apply]
          have hposF : pos j ∈ F := by rw [← Prod.mk.eta (p := pos j), ← h, ← h2]; exact heF
          exact Finset.disjoint_left.mp hdisj hposF (Finset.mem_image_of_mem pos (Finset.mem_univ j))
        exact ⟨heF, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR0⟩, hne_i, hne_j⟩
      have hiR1 : (pos i).1 ∈ R1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr0 =>
        (hR0_spec _ hr0).2.2.1 hpi_eq⟩
      have hjR1 : (pos j).1 ∈ R1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr0 =>
        (hR0_spec _ hr0).2.2.2 hpj_eq⟩
      have hiC1 : (pos i).2 ∈ C1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc0 =>
        (hC0_spec _ hc0).2.2.1 (by rw [← hpi_eq, Equiv.symm_apply_apply])⟩
      have hjC1 : (pos j).2 ∈ C1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc0 =>
        (hC0_spec _ hc0).2.2.2 (by rw [← hpj_eq, Equiv.symm_apply_apply])⟩
      exact ⟨⟨hiR1, hjR1, hne1, p.symm, fun c1 _ c2 _ h => p.symm.injective h, hC0_spec⟩,
             ⟨hiC1, hjC1, hne2, p, fun r1 _ r2 _ h => p.injective h, hR0_spec⟩⟩
    · rintro ⟨⟨hiR1, hjR1, hne1, μR, hμR_inj, hμR⟩, ⟨hiC1, hjC1, hne2, μC, hμC_inj, hμC⟩⟩
      have hne_ij : i ≠ j := fun h => hne1 (congrArg (fun k => (pos k).1) h)
      have himgR : C0.image μR = R1 \ {(pos i).1, (pos j).1} := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          obtain ⟨c, hcC0, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨_, hrR1, h1, h2⟩ := hμR c hcC0
          exact Finset.mem_sdiff.mpr ⟨hrR1, by simp [h1, h2]⟩
        · rw [Finset.card_image_of_injOn hμR_inj]
          have hsub : ({(pos i).1, (pos j).1} : Finset (Fin n)) ⊆ R1 := by
            intro r hr; rcases Finset.mem_insert.mp hr with rfl | h
            · exact hiR1
            · rw [Finset.mem_singleton.mp h]; exact hjR1
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne1]; omega
      have hinvR_ex : ∀ r ∈ R1 \ {(pos i).1, (pos j).1}, ∃ c ∈ C0, μR c = r := by
        intro r hr; rw [← himgR] at hr; exact Finset.mem_image.mp hr
      let f : Fin n → Fin n := fun r =>
        if r ∈ R0 then μC r
        else if r = (pos i).1 then (pos i).2
        else if r = (pos j).1 then (pos j).2
        else if h : r ∈ R1 \ {(pos i).1, (pos j).1} then Classical.choose (hinvR_ex r h)
        else r
      have hf_mem : ∀ r : Fin n, (r, f r) ∈ F ∪ ({i, j} : Finset (Fin m)).image pos := by
        intro r
        dsimp only [f]
        split_ifs with h1 h2 h3 h4
        · exact Finset.mem_union_left _ (hμC r h1).1
        · rw [h2]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem pos (by simp))
        · rw [h3]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem pos (by simp))
        · set c := Classical.choose (hinvR_ex r h4)
          obtain ⟨hcC0, hμc⟩ := Classical.choose_spec (hinvR_ex r h4)
          exact Finset.mem_union_left _ (by rw [← hμc]; exact (hμR c hcC0).1)
        · exfalso; apply h4
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h1⟩, by simp [h2, h3]⟩
      have hf_inj : Function.Injective f := by
        intro r1 r2 heq
        have hcase : ∀ r : Fin n,
            (r ∈ R0 ∧ f r = μC r ∧ f r ∈ C1 ∧ f r ≠ (pos i).2 ∧ f r ≠ (pos j).2) ∨
            (r = (pos i).1 ∧ f r = (pos i).2) ∨
            (r = (pos j).1 ∧ f r = (pos j).2) ∨
            (r ∈ R1 \ {(pos i).1, (pos j).1} ∧ f r ∈ C0 ∧ μR (f r) = r) := by
          intro r
          by_cases h1 : r ∈ R0
          · left; refine ⟨h1, by simp [f, h1], ?_⟩
            simp only [f, if_pos h1]; exact (hμC r h1).2
          · by_cases h2 : r = (pos i).1
            · right; left; exact ⟨h2, by simp only [f, if_neg h1, if_pos h2]⟩
            · by_cases h3 : r = (pos j).1
              · right; right; left; exact ⟨h3, by simp only [f, if_neg h1, if_neg h2, if_pos h3]⟩
              · right; right; right
                have h4 : r ∈ R1 \ {(pos i).1, (pos j).1} :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h1⟩, by simp [h2, h3]⟩
                refine ⟨h4, ?_⟩
                simp only [f, if_neg h1, if_neg h2, if_neg h3, dif_pos h4]
                exact Classical.choose_spec (hinvR_ex r h4)
        rcases hcase r1 with ⟨hr1, hf1, h1C1, h1i, h1j⟩ | ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ | ⟨_, h1C0, h1μ⟩ <;>
        rcases hcase r2 with ⟨hr2, hf2, h2C1, h2i, h2j⟩ | ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ | ⟨_, h2C0, h2μ⟩
        · exact hμC_inj hr1 hr2 (hf1.symm.trans (heq.trans hf2))
        · exact absurd (heq.trans hf2) h1i
        · exact absurd (heq.trans hf2) h1j
        · exact absurd (heq ▸ h2C0) (Finset.mem_sdiff.mp h1C1).2
        · exact absurd (heq.symm.trans hf1) h2i
        · rfl
        · exact absurd (hf1.symm.trans (heq.trans hf2)) hne2
        · exact absurd (hf1 ▸ heq ▸ h2C0) (Finset.mem_sdiff.mp hiC1).2
        · exact absurd (heq.symm.trans hf1) h2j
        · exact absurd (hf1.symm.trans (heq.trans hf2)) hne2.symm
        · rfl
        · exact absurd (hf1 ▸ heq ▸ h2C0) (Finset.mem_sdiff.mp hjC1).2
        · exact absurd (heq.symm ▸ h1C0) (Finset.mem_sdiff.mp h2C1).2
        · exact absurd (hf2 ▸ heq.symm ▸ h1C0) (Finset.mem_sdiff.mp hiC1).2
        · exact absurd (hf2 ▸ heq.symm ▸ h1C0) (Finset.mem_sdiff.mp hjC1).2
        · rw [← h1μ, ← h2μ, heq]
      let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      obtain ⟨a, ha, b, hb, hab⟩ := (hchar {i, j} Finset.card_le_two).mp ⟨p, hf_mem⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl (G.ne_of_adj hab)
      · rw [Finset.mem_singleton.mp hb'] at hab; exact hab
      · rw [Finset.mem_singleton.mp ha'] at hab; exact hab.symm
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact absurd rfl (G.ne_of_adj hab)
  have hev_good : ∀ i : Fin m, (∃ w, GoodR (pos i).1 w) ∧ (∃ w, GoodC (pos i).2 w) := by
    intro i
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have := hdeg i; omega : 0 < (Finset.univ.filter (fun j => G.Adj i j)).card)
    have h := (hadj_iff i j).mp (Finset.mem_filter.mp hj).2
    exact ⟨⟨(pos j).1, h.1⟩, ⟨(pos j).2, h.2⟩⟩
  let clsR : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun x => ¬ GoodR (pos i).1 x)
  let clsC : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun y => ¬ GoodC (pos i).2 y)
  have hclsR_iff : ∀ i j : Fin m, clsR i ≠ clsR j ↔ GoodR (pos i).1 (pos j).1 := by
    intro i j
    constructor
    · intro hne
      by_contra hng
      apply hne
      ext x
      simp only [clsR, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hix hgx
        by_cases hxi : x = (pos i).1
        · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
          exact hng (by subst hxi; exact ⟨hx2, hx1, hxne.symm, μ1, hμ1i, fun c hc => by
            have := hμ1m c hc; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩⟩)
        · by_cases hij : (pos i).1 = (pos j).1
          · exact hix (hij ▸ hgx)
          · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
            obtain ⟨wi, hi1, _, _, μ3, hμ3i, hμ3m⟩ := (hev_good i).1
            rcases good_exchange R1 C0 F hR1_card_eq (pos j).1 (pos i).1 x wi hx1 hi1 hx2 hxne
                hij (Ne.symm hxi) μ1 hμ1i hμ1m μ3 hμ3i hμ3m with ⟨μ, hμi, hμm⟩ | ⟨μ, hμi, hμm⟩
            · exact hix ⟨hi1, hx2, Ne.symm hxi, μ, hμi, hμm⟩
            · exact hng ⟨hi1, hx1, hij, μ, hμi, fun c hc => by
                have := hμm c hc; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩⟩
      · intro hjx hgx
        by_cases hxj : x = (pos j).1
        · exact hng (hxj ▸ hgx)
        · by_cases hij : (pos j).1 = (pos i).1
          · exact hjx (hij ▸ hgx)
          · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
            obtain ⟨wj, hj1, _, _, μ2, hμ2i, hμ2m⟩ := (hev_good j).1
            rcases good_exchange R1 C0 F hR1_card_eq (pos i).1 (pos j).1 x wj
                hx1 hj1 hx2 hxne hij (Ne.symm hxj) μ1 hμ1i hμ1m μ2 hμ2i hμ2m with ⟨μ, hμi, hμm⟩ | ⟨μ, hμi, hμm⟩
            · exact hjx ⟨hj1, hx2, Ne.symm hxj, μ, hμi, hμm⟩
            · exact hng ⟨hx1, hj1, Ne.symm hij, μ, hμi, hμm⟩
    · intro hg heq
      have hself : (pos j).1 ∈ clsR j := by
        simp [clsR, GoodR]
      rw [← heq] at hself
      exact (Finset.mem_filter.mp hself).2 hg
  have hclsC_iff : ∀ i j : Fin m, clsC i ≠ clsC j ↔ GoodC (pos i).2 (pos j).2 := by
    intro i j
    let Fswap := F.image Prod.swap
    have hsw : ∀ c r, (c, r) ∈ Fswap ↔ (r, c) ∈ F := fun c r => by
      simp only [Fswap, Finset.mem_image, Prod.swap]
      constructor
      · rintro ⟨⟨a, b⟩, h, heq⟩; simp only [Prod.mk.injEq] at heq; rw [← heq.1, ← heq.2]; exact h
      · intro h; exact ⟨(r, c), h, rfl⟩
    constructor
    · intro hne
      by_contra hng
      apply hne
      ext x
      simp only [clsC, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hix hgx
        by_cases hxi : x = (pos i).2
        · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
          exact hng (by subst hxi; exact ⟨hx2, hx1, hxne.symm, μ1, hμ1i, fun r hr => by
            have := hμ1m r hr; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩⟩)
        · by_cases hij : (pos i).2 = (pos j).2
          · exact hix (hij ▸ hgx)
          · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
            obtain ⟨wi, hi1, _, _, μ3, hμ3i, hμ3m⟩ := (hev_good i).2
            rcases good_exchange C1 R0 Fswap hC1_card_eq (pos j).2 (pos i).2 x wi hx1 hi1 hx2 hxne
                hij (Ne.symm hxi) μ1 hμ1i (fun r hr => by have := hμ1m r hr; exact ⟨(hsw _ _).mpr this.1, this.2⟩)
                μ3 hμ3i (fun r hr => by have := hμ3m r hr; exact ⟨(hsw _ _).mpr this.1, this.2⟩) with
                ⟨μ, hμi, hμm⟩ | ⟨μ, hμi, hμm⟩
            · exact hix ⟨hi1, hx2, Ne.symm hxi, μ, hμi, fun r hr => by
                have := hμm r hr; exact ⟨(hsw _ _).mp this.1, this.2⟩⟩
            · exact hng ⟨hi1, hx1, hij, μ, hμi, fun r hr => by
                have := hμm r hr; exact ⟨(hsw _ _).mp this.1, this.2.1, this.2.2.2, this.2.2.1⟩⟩
      · intro hjx hgx
        by_cases hxj : x = (pos j).2
        · exact hng (hxj ▸ hgx)
        · by_cases hij : (pos j).2 = (pos i).2
          · exact hjx (hij ▸ hgx)
          · obtain ⟨hx1, hx2, hxne, μ1, hμ1i, hμ1m⟩ := hgx
            obtain ⟨wj, hj1, _, _, μ2, hμ2i, hμ2m⟩ := (hev_good j).2
            rcases good_exchange C1 R0 Fswap hC1_card_eq (pos i).2 (pos j).2 x wj hx1 hj1 hx2 hxne
                hij (Ne.symm hxj) μ1 hμ1i (fun r hr => by have := hμ1m r hr; exact ⟨(hsw _ _).mpr this.1, this.2⟩)
                μ2 hμ2i (fun r hr => by have := hμ2m r hr; exact ⟨(hsw _ _).mpr this.1, this.2⟩) with
                ⟨μ, hμi, hμm⟩ | ⟨μ, hμi, hμm⟩
            · exact hjx ⟨hj1, hx2, Ne.symm hxj, μ, hμi, fun r hr => by
                have := hμm r hr; exact ⟨(hsw _ _).mp this.1, this.2⟩⟩
            · exact hng ⟨hx1, hj1, Ne.symm hij, μ, hμi, fun r hr => by
                have := hμm r hr; exact ⟨(hsw _ _).mp this.1, this.2⟩⟩
    · intro hg heq
      have hself : (pos j).2 ∈ clsC j := by simp [clsC, GoodC]
      rw [← heq] at hself
      exact (Finset.mem_filter.mp hself).2 hg
  have hle6 := grid_graph_le_six G hdeg htri hc4 clsR clsC (fun i j => by
    rw [hadj_iff i j, hclsR_iff i j, hclsC_iff i j])
  omega

private lemma cycle_gives_perm {n : ℕ} (μ : Equiv.Perm (Fin n)) (rstar : Fin n)
    (E : Finset (Fin n × Fin n))
    (hM : ∀ x : Fin n, x ≠ rstar → (x, μ x) ∈ E)
    (hcyc : Relation.TransGen (fun x y : Fin n => (x, μ y) ∈ E) rstar rstar) :
    ∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ E := by
  classical
  obtain ⟨y0, hy0E, hy0path⟩ := transGen_head hcyc
  obtain ⟨l, hnd, hhd, hlst, hstep⟩ := exists_nodup_path hy0path
  have hlen_pos : 0 < l.length := by
    cases l with
    | nil => simp at hhd
    | cons _ _ => simp
  have hl0 : l[0] = y0 := by
    cases l with
    | nil => simp at hlen_pos
    | cons x xs => simp at hhd; exact hhd
  have hllast : l[l.length - 1] = rstar := by
    have hgl := List.getLast?_eq_getElem? (l := l)
    rw [hlst, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl.symm
  let σ : Fin n → Fin n := fun x =>
    if hx : x ∈ l then
      let k := l.idxOf x
      if hlt : k + 1 < l.length then l[k + 1] else y0
    else x
  have hσ_step : ∀ x : Fin n, (x, μ (σ x)) ∈ E := by
    intro x
    by_cases hx : x ∈ l
    · simp only [σ, dif_pos hx]
      have hklt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
      have hlk : l[l.idxOf x] = x := List.getElem_idxOf hklt
      split_ifs with hlt
      · have := hstep (l.idxOf x) hlt
        rwa [hlk] at this
      · have hkeq : l.idxOf x = l.length - 1 := by omega
        have hxr : x = rstar := by rw [← hlk, ← hllast]; congr 1
        rw [hxr]; exact hy0E
    · simp only [σ, dif_neg hx]
      have hne : x ≠ rstar := by
        intro h; subst h
        exact hx (hllast ▸ List.getElem_mem (by omega))
      exact hM x hne
  have hσ_inj : Function.Injective σ := by
    intro x1 x2 heq
    by_cases h1 : x1 ∈ l <;> by_cases h2 : x2 ∈ l
    · simp only [σ, dif_pos h1, dif_pos h2] at heq
      have hk1 : l.idxOf x1 < l.length := List.idxOf_lt_length_iff.mpr h1
      have hk2 : l.idxOf x2 < l.length := List.idxOf_lt_length_iff.mpr h2
      split_ifs at heq with hl1 hl2
      · have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        have hkeq : l.idxOf x1 = l.idxOf x2 := by omega
        rw [← List.getElem_idxOf hk1, ← List.getElem_idxOf hk2]
        congr 1
      · rw [← hl0] at heq
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      · rw [← hl0] at heq
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      · have hkeq : l.idxOf x1 = l.idxOf x2 := by omega
        rw [← List.getElem_idxOf hk1, ← List.getElem_idxOf hk2]
        congr 1
    · exfalso
      simp only [σ, dif_pos h1, dif_neg h2] at heq
      split_ifs at heq with hl1
      · exact h2 (heq ▸ List.getElem_mem hl1)
      · exact h2 (heq ▸ hl0 ▸ List.getElem_mem hlen_pos)
    · exfalso
      simp only [σ, dif_neg h1, dif_pos h2] at heq
      split_ifs at heq with hl2
      · exact h1 (heq.symm ▸ List.getElem_mem hl2)
      · exact h1 (heq.symm ▸ hl0 ▸ List.getElem_mem hlen_pos)
    · simp only [σ, dif_neg h1, dif_neg h2] at heq; exact heq
  let p : Equiv.Perm (Fin n) := (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)).trans μ
  exact ⟨p, fun r => hσ_step r⟩

private lemma perm_gives_cycle {n : ℕ} (μ : Equiv.Perm (Fin n)) (rstar : Fin n)
    (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (hp : ∀ r, (r, p r) ∈ E) :
    Relation.TransGen (fun x y : Fin n => (x, μ y) ∈ E) rstar rstar := by
  let σ : Equiv.Perm (Fin n) := p.trans μ.symm
  have hstep : ∀ x : Fin n, (x, μ (σ x)) ∈ E := fun x => by
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]; exact hp x
  have hex : ∃ k : ℕ, 0 < k ∧ σ^[k] rstar = rstar := by
    have hfin : ∃ i j : ℕ, i < j ∧ σ^[i] rstar = σ^[j] rstar := by
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => σ^[k.val] rstar) hcard
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨a.val, b.val, hlt, heq⟩
      · exact ⟨b.val, a.val, hgt, heq.symm⟩
    obtain ⟨i, j, hij, heq⟩ := hfin
    refine ⟨j - i, by omega, ?_⟩
    have hstep_inj : ∀ t (a b : Fin n), σ^[t] a = σ^[t] b → a = b := by
      intro t; induction t with
      | zero => intro a b h; exact h
      | succ t ih => intro a b h; simp only [Function.iterate_succ_apply'] at h; exact ih _ _ (σ.injective h)
    exact hstep_inj i (σ^[j - i] rstar) rstar (by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hij)]; exact heq.symm)
  obtain ⟨k, hkpos, hkeq⟩ := hex
  have hwalk : ∀ t : ℕ, 0 < t →
      Relation.TransGen (fun x y : Fin n => (x, μ y) ∈ E) rstar (σ^[t] rstar) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; exact Relation.TransGen.single (hstep rstar)
      · exact (ih (by omega)).tail (by simp only [Function.iterate_succ_apply']; exact hstep _)
  have hwk := hwalk k hkpos
  rwa [hkeq] at hwk

theorem main_std :
    ∀ (m n : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], 6 < m →
      (∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) →
      (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
      (∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) →
      ∀ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos → Disjoint F (Finset.univ.image pos) →
        (∀ X : Finset (Fin m), X.card ≤ 2 →
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) →
        let V := Bool × Fin n
        let adj := fun (x y : V) =>
          (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
          (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)
        ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ M.card + 1 = n ∧
          (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card ∧
          let branch := fun T : Finset V =>
            T.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ T ↔ (true, e.2) ∈ T)) ∧
            ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
              (fun u v : V => u ∈ T ∧ v ∈ T ∧ adj u v) x y
          ∃ (side : Fin m → Bool) (P S : Finset V) (B : Fin m → Finset V),
            branch P ∧ branch S ∧ Disjoint P S ∧
            (∃ r : Fin n, r ∉ M.image Prod.fst ∧ (false, r) ∈ P) ∧
            (∃ c : Fin n, c ∉ M.image Prod.snd ∧ (true, c) ∈ S) ∧
            (∀ i, branch (B i) ∧ Disjoint P (B i) ∧ Disjoint S (B i)) ∧
            (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
            (∀ i, if side i = true then (false, (pos i).1) ∈ P ∧ (true, (pos i).2) ∈ B i
                  else (false, (pos i).1) ∈ B i ∧ (true, (pos i).2) ∈ S) ∧
            (∀ i j, G.Adj i j → side i ≠ side j ∧
              ∃ x ∈ B i, ∃ y ∈ B j, adj x y) := by
  classical
  intro m n G _ hm hdeg htri hc4 pos F hpos_inj hdisj hchar V adj
  obtain ⟨M, hMF, hMcard, hMfst, hMsnd⟩ :=
    exists_matching_n_sub_1 G hm hdeg htri hc4 pos F hpos_inj hdisj hchar
  have hMinj1 : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.1 = e2.1 → e1 = e2 :=
    fun e1 h1 e2 h2 heq => (Finset.card_image_iff (f := Prod.fst) (s := M)).mp hMfst h1 h2 heq
  have hMinj2 : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.2 = e2.2 → e1 = e2 :=
    fun e1 h1 e2 h2 heq => (Finset.card_image_iff (f := Prod.snd) (s := M)).mp hMsnd h1 h2 heq
  have hrstar_ex : (Finset.univ \ M.image Prod.fst).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hMfst]; omega
  have hcstar_ex : (Finset.univ \ M.image Prod.snd).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hMsnd]; omega
  obtain ⟨rstar, hrstar_eq⟩ := Finset.card_eq_one.mp hrstar_ex
  obtain ⟨cstar, hcstar_eq⟩ := Finset.card_eq_one.mp hcstar_ex
  have hrstar_not : rstar ∉ M.image Prod.fst :=
    (Finset.mem_sdiff.mp (hrstar_eq ▸ Finset.mem_singleton_self rstar)).2
  have hcstar_not : cstar ∉ M.image Prod.snd :=
    (Finset.mem_sdiff.mp (hcstar_eq ▸ Finset.mem_singleton_self cstar)).2
  have hrow_in_M : ∀ r : Fin n, r ≠ rstar → ∃ c : Fin n, (r, c) ∈ M := by
    intro r hr
    have hm : r ∈ M.image Prod.fst := by
      by_contra hnot
      have h1 : r ∈ Finset.univ \ M.image Prod.fst := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩
      rw [hrstar_eq, Finset.mem_singleton] at h1
      exact hr h1
    obtain ⟨e, heM, her⟩ := Finset.mem_image.mp hm
    exact ⟨e.2, by cases e; simp only at her; subst her; exact heM⟩
  let μfun : Fin n → Fin n := fun r =>
    if h : r = rstar then cstar else Classical.choose (hrow_in_M r h)
  have hμ_M : ∀ r : Fin n, r ≠ rstar → (r, μfun r) ∈ M := by
    intro r hr; simp only [μfun, dif_neg hr]; exact Classical.choose_spec (hrow_in_M r hr)
  have hμ_rstar : μfun rstar = cstar := by simp [μfun]
  have hμ_inj : Function.Injective μfun := by
    intro r1 r2 heq
    by_cases h1 : r1 = rstar <;> by_cases h2 : r2 = rstar
    · exact h1.trans h2.symm
    · exfalso; rw [h1, hμ_rstar] at heq
      exact hcstar_not (Finset.mem_image.mpr ⟨(r2, μfun r2), hμ_M r2 h2, heq.symm⟩)
    · exfalso; rw [h2, hμ_rstar] at heq
      exact hcstar_not (Finset.mem_image.mpr ⟨(r1, μfun r1), hμ_M r1 h1, heq⟩)
    · exact congrArg Prod.fst (hMinj2 _ (hμ_M r1 h1) _ (hμ_M r2 h2) heq)
  let μ : Equiv.Perm (Fin n) := Equiv.ofBijective μfun (Finite.injective_iff_bijective.mp hμ_inj)
  have hμ_apply_M : ∀ r : Fin n, r ≠ rstar → (r, μ r) ∈ M := hμ_M
  have hμ_apply_rstar : μ rstar = cstar := hμ_rstar
  have hM_eq_μ : ∀ e ∈ M, e.1 ≠ rstar ∧ e.2 = μ e.1 := by
    intro e heM
    have hne : e.1 ≠ rstar := fun h => hrstar_not (Finset.mem_image.mpr ⟨e, heM, h⟩)
    exact ⟨hne, congrArg Prod.snd (hMinj1 e heM (e.1, μ e.1) (hμ_apply_M e.1 hne) rfl)⟩
  let D : Fin n → Fin n → Prop := fun x y => (x, μ y) ∈ F
  let Reach : Fin n → Fin n → Prop := Relation.ReflTransGen D
  have hno_cyc : ¬ Relation.TransGen D rstar rstar := by
    intro hcyc
    obtain ⟨p, hp⟩ := cycle_gives_perm μ rstar F (fun x hx => hMF (hμ_apply_M x hx)) hcyc
    have h0 := (hchar ∅ (by simp)).mp ⟨p, by simpa using hp⟩
    obtain ⟨_, ha, _⟩ := h0; exact absurd ha (Finset.notMem_empty _)
  let Pset : Finset (Fin n) := Finset.univ.filter (fun x => Reach rstar x)
  let Sset : Finset (Fin n) := Finset.univ.filter (fun x => Reach x rstar)
  have hPS_inter : ∀ x : Fin n, x ∈ Pset → x ∈ Sset → x = rstar := by
    intro x hxP hxS
    by_contra hne
    have h1 : Reach rstar x := (Finset.mem_filter.mp hxP).2
    have h2 : Reach x rstar := (Finset.mem_filter.mp hxS).2
    rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨z, hrz, hzx⟩
    · exact hne rfl
    · exact hno_cyc (Relation.TransGen.head' hrz (hzx.trans h2))
  let u : Fin m → Fin n := fun i => (pos i).1
  let v : Fin m → Fin n := fun i => μ.symm (pos i).2
  have hno_single : ∀ i : Fin m, ¬ (u i ∈ Pset ∧ v i ∈ Sset) := by
    intro i ⟨huP, hvS⟩
    let E1 := F ∪ ({i} : Finset (Fin m)).image pos
    let D1 : Fin n → Fin n → Prop := fun x y => (x, μ y) ∈ E1
    have hD_sub : ∀ x y, D x y → D1 x y := fun x y h => Finset.mem_union_left _ h
    have huv : D1 (u i) (v i) := Finset.mem_union_right _ (by
      have : (u i, μ (v i)) = pos i := Prod.ext rfl (Equiv.apply_symm_apply μ _)
      rw [this]; exact Finset.mem_image_of_mem pos (Finset.mem_singleton_self i))
    have h1 : Relation.ReflTransGen D1 rstar (u i) :=
      rt_mono hD_sub (Finset.mem_filter.mp huP).2
    have h2 : Relation.ReflTransGen D1 (v i) rstar :=
      rt_mono hD_sub (Finset.mem_filter.mp hvS).2
    have hcyc : Relation.TransGen D1 rstar rstar :=
      t_trans_rt (rt_trans_t h1 (Relation.TransGen.single huv)) h2
    obtain ⟨p, hp⟩ := cycle_gives_perm μ rstar E1 (fun x hx => Finset.mem_union_left _ (hMF (hμ_apply_M x hx))) hcyc
    obtain ⟨a, ha, b, hb, hab⟩ := (hchar {i} (by simp)).mp ⟨p, hp⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    exact G.ne_of_adj hab rfl
  have hadj_dir : ∀ i j : Fin m, G.Adj i j ↔
      (u i ∈ Pset ∧ Reach (v i) (u j) ∧ v j ∈ Sset) ∨
      (u j ∈ Pset ∧ Reach (v j) (u i) ∧ v i ∈ Sset) := by
    intro i j
    constructor
    · intro hadj
      obtain ⟨p, hp⟩ := (hchar {i, j} Finset.card_le_two).mpr ⟨i, by simp, j, by simp, hadj⟩
      let E2 := F ∪ ({i, j} : Finset (Fin m)).image pos
      let D2 : Fin n → Fin n → Prop := fun x y => (x, μ y) ∈ E2
      have hcyc := perm_gives_cycle μ rstar E2 p hp
      obtain ⟨y0, hy0, hy0p⟩ := transGen_head hcyc
      obtain ⟨l, hnd, hhd, hlst, hstep⟩ := exists_nodup_path hy0p
      have hD2_cases : ∀ x y, D2 x y → D x y ∨ (x = u i ∧ y = v i) ∨ (x = u j ∧ y = v j) := by
        intro x y hxy
        rcases Finset.mem_union.mp hxy with hF | hX
        · exact Or.inl hF
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hX
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · right; left; exact ⟨(congrArg Prod.fst heq).symm, μ.injective ((congrArg Prod.snd heq).symm.trans (Equiv.apply_symm_apply μ _).symm)⟩
          · rw [Finset.mem_singleton.mp hk'] at heq
            right; right; exact ⟨(congrArg Prod.fst heq).symm, μ.injective ((congrArg Prod.snd heq).symm.trans (Equiv.apply_symm_apply μ _).symm)⟩
      have hwalk_split : ∀ (w : Fin n) (hw : Relation.ReflTransGen D2 rstar w),
          Reach rstar w ∨
          (u i ∈ Pset ∧ Relation.ReflTransGen D2 (v i) w) ∨
          (u j ∈ Pset ∧ Relation.ReflTransGen D2 (v j) w) := by
        intro w hw
        induction hw with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          rcases ih with ha | ⟨hi, hvi⟩ | ⟨hj, hvj⟩
          · rcases hD2_cases a b hab with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (ha.tail hD)
            · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨hi, hvi.tail hab⟩)
          · exact Or.inr (Or.inr ⟨hj, hvj.tail hab⟩)
      have hwalk_from : ∀ (s w : Fin n) (hw : Relation.ReflTransGen D2 s w),
          Reach s w ∨
          (Reach s (u i) ∧ Relation.ReflTransGen D2 (v i) w) ∨
          (Reach s (u j) ∧ Relation.ReflTransGen D2 (v j) w) := by
        intro s w hw
        induction hw with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          rcases ih with ha | ⟨hi, hvi⟩ | ⟨hj, hvj⟩
          · rcases hD2_cases a b hab with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (ha.tail hD)
            · exact Or.inr (Or.inl ⟨ha, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inr ⟨ha, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨hi, hvi.tail hab⟩)
          · exact Or.inr (Or.inr ⟨hj, hvj.tail hab⟩)
      have hwalk_to : ∀ (s : Fin n) (hw : Relation.ReflTransGen D2 s rstar),
          Reach s rstar ∨
          (Relation.ReflTransGen D2 s (u i) ∧ v i ∈ Sset) ∨
          (Relation.ReflTransGen D2 s (u j) ∧ v j ∈ Sset) := by
        intro s hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @head a b hab _ ih =>
          rcases ih with hb | ⟨hbi, hvi⟩ | ⟨hbj, hvj⟩
          · rcases hD2_cases a b hab with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Relation.ReflTransGen.head hD hb)
            · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
            · exact Or.inr (Or.inr ⟨Relation.ReflTransGen.refl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
          · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.head hab hbi, hvi⟩)
          · exact Or.inr (Or.inr ⟨Relation.ReflTransGen.head hab hbj, hvj⟩)
      have hstep1 : (u i ∈ Pset ∧ Relation.ReflTransGen D2 (v i) rstar) ∨
          (u j ∈ Pset ∧ Relation.ReflTransGen D2 (v j) rstar) := by
        rcases hD2_cases rstar y0 hy0 with hD | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hwalk_from y0 rstar hy0p with hDr | ⟨hui, hvi⟩ | ⟨huj, hvj⟩
          · exact absurd (Relation.TransGen.head' hD hDr) hno_cyc
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head hD hui⟩, hvi⟩
          · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head hD huj⟩, hvj⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ Relation.ReflTransGen.refl⟩, hv ▸ hy0p⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ Relation.ReflTransGen.refl⟩, hv ▸ hy0p⟩
      have hclose : ∀ (i1 i2 : Fin m),
          (∀ x y, D2 x y → D x y ∨ (x = u i1 ∧ y = v i1) ∨ (x = u i2 ∧ y = v i2)) →
          u i1 ∈ Pset → Relation.ReflTransGen D2 (v i1) rstar →
          u i1 ∈ Pset ∧ Reach (v i1) (u i2) ∧ v i2 ∈ Sset := by
        intro i1 i2 hD2c hui1P hvi1_r
        have hto : ∀ s, Relation.ReflTransGen D2 s rstar →
            Reach s rstar ∨ v i1 ∈ Sset ∨ v i2 ∈ Sset := by
          intro s hs
          induction hs using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | @head a b hab _ ih =>
            rcases ih with hb | h1 | h2
            · rcases hD2c a b hab with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Relation.ReflTransGen.head hD hb)
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
              · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
        have hind : ∀ x, Relation.ReflTransGen D2 x rstar → Reach (v i1) x →
            Reach (v i1) (u i2) ∧ v i2 ∈ Sset := by
          intro x hx
          induction hx using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro hv
            exact absurd ⟨hui1P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ (hno_single i1)
          | @head a b hab hb_r ih =>
            intro hva
            rcases hD2c a b hab with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih (hva.tail hD)
            · exact ih Relation.ReflTransGen.refl
            · rcases hto (v i2) hb_r with hDr | hv1S | hv2S
              · exact ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDr⟩⟩
              · exact absurd ⟨hui1P, hv1S⟩ (hno_single i1)
              · exact ⟨hva, hv2S⟩
        exact ⟨hui1P, hind (v i1) hvi1_r Relation.ReflTransGen.refl⟩
      rcases hstep1 with ⟨huiP, hvi_r⟩ | ⟨hujP, hvj_r⟩
      · exact Or.inl (hclose i j hD2_cases huiP hvi_r)
      · exact Or.inr (hclose j i (fun x y h => by
          rcases hD2_cases x y h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3)) hujP hvj_r)
    · intro hdir
      have hmk : ∀ (i1 i2 : Fin m), u i1 ∈ Pset → Reach (v i1) (u i2) → v i2 ∈ Sset → G.Adj i1 i2 := by
        intro i1 i2 hui1 hv12 hv2S
        let E2 := F ∪ ({i1, i2} : Finset (Fin m)).image pos
        let D2 : Fin n → Fin n → Prop := fun x y => (x, μ y) ∈ E2
        have hD_sub : ∀ x y, D x y → D2 x y := fun x y h => Finset.mem_union_left _ h
        have he1 : D2 (u i1) (v i1) := Finset.mem_union_right _ (by
          have : (u i1, μ (v i1)) = pos i1 := Prod.ext rfl (Equiv.apply_symm_apply μ _)
          rw [this]; exact Finset.mem_image_of_mem pos (by simp))
        have he2 : D2 (u i2) (v i2) := Finset.mem_union_right _ (by
          have : (u i2, μ (v i2)) = pos i2 := Prod.ext rfl (Equiv.apply_symm_apply μ _)
          rw [this]; exact Finset.mem_image_of_mem pos (by simp))
        have h1 : Relation.ReflTransGen D2 rstar (u i1) :=
          rt_mono hD_sub (Finset.mem_filter.mp hui1).2
        have h2 : Relation.ReflTransGen D2 (v i1) (u i2) :=
          rt_mono hD_sub hv12
        have h3 : Relation.ReflTransGen D2 (v i2) rstar :=
          rt_mono hD_sub (Finset.mem_filter.mp hv2S).2
        have hcyc : Relation.TransGen D2 rstar rstar :=
          t_trans_rt (rt_trans_t h1 (Relation.TransGen.single he1)) ((h2.tail he2).trans h3)
        obtain ⟨p, hp⟩ := cycle_gives_perm μ rstar E2
          (fun x hx => Finset.mem_union_left _ (hMF (hμ_apply_M x hx))) hcyc
        obtain ⟨a, ha, b, hb, hab⟩ := (hchar {i1, i2} Finset.card_le_two).mp ⟨p, hp⟩
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl (G.ne_of_adj hab)
        · rw [Finset.mem_singleton.mp hb'] at hab; exact hab
        · rw [Finset.mem_singleton.mp ha'] at hab; exact hab.symm
        · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact absurd rfl (G.ne_of_adj hab)
      rcases hdir with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hmk i j h1 h2 h3
      · exact (hmk j i h1 h2 h3).symm
  let side : Fin m → Bool := fun i => decide (u i ∈ Pset)
  have hside_true : ∀ i : Fin m, side i = true → u i ∈ Pset ∧ v i ∉ Pset ∧ v i ∉ Sset := by
    intro i hsi
    have huiP : u i ∈ Pset := of_decide_eq_true hsi
    have hv_notS : v i ∉ Sset := fun hvS => hno_single i ⟨huiP, hvS⟩
    have hv_notP : v i ∉ Pset := by
      intro hvP
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have := hdeg i; omega : 0 < (Finset.univ.filter (fun j => G.Adj i j)).card)
      rcases (hadj_dir i j).mp (Finset.mem_filter.mp hj).2 with ⟨_, hvij, hvjS⟩ | ⟨_, _, hviS⟩
      · have hujP : u j ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hvP).2.trans hvij⟩
        exact hno_single j ⟨hujP, hvjS⟩
      · exact hv_notS hviS
    exact ⟨huiP, hv_notP, hv_notS⟩
  have hside_false : ∀ j : Fin m, side j = false → v j ∈ Sset ∧ u j ∉ Pset ∧ u j ∉ Sset := by
    intro j hsj
    have huj_notP : u j ∉ Pset := of_decide_eq_false hsj
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by have := hdeg j; omega : 0 < (Finset.univ.filter (fun i => G.Adj j i)).card)
    rcases (hadj_dir j i).mp (Finset.mem_filter.mp hi).2 with ⟨hujP, _, _⟩ | ⟨huiP, hvij, hvjS⟩
    · exact absurd hujP huj_notP
    · have huj_notS : u j ∉ Sset := by
        intro hujS
        have hviS : v i ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hvij.trans (Finset.mem_filter.mp hujS).2⟩
        exact hno_single i ⟨huiP, hviS⟩
      exact ⟨hvjS, huj_notP, huj_notS⟩
  have hadj_bip : ∀ i j : Fin m, G.Adj i j → side i ≠ side j := by
    intro i j hadj heq
    rcases (hadj_dir i j).mp hadj with ⟨huiP, _, hvjS⟩ | ⟨hujP, _, hviS⟩
    · have hsi : side i = true := decide_eq_true huiP
      have hsj : side j = true := heq.symm.trans hsi
      exact (hside_true j hsj).2.2 hvjS
    · have hsj : side j = true := decide_eq_true hujP
      have hsi : side i = true := heq.trans hsj
      exact (hside_true i hsi).2.2 hviS
  have hadj_tf : ∀ i j : Fin m, side i = true → side j = false → (G.Adj i j ↔ Reach (v i) (u j)) := by
    intro i j hsi hsj
    rw [hadj_dir i j]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨hujP, _, _⟩)
      · exact h
      · exact absurd hujP (hside_false j hsj).2.1
    · intro h
      exact Or.inl ⟨(hside_true i hsi).1, h, (hside_false j hsj).1⟩
  let U : Finset (Fin n) := Finset.univ \ (Pset ∪ Sset)
  have hrstar_in_P : rstar ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hrstar_in_S : rstar ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hU_ne_rstar : ∀ w ∈ U, w ≠ rstar := by
    intro w hw h; subst h
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hrstar_in_P)
  let InSet : Fin n → Finset (Fin m) := fun w => Finset.univ.filter (fun i => side i = true ∧ Reach (v i) w)
  let OutSet : Fin n → Finset (Fin m) := fun w => Finset.univ.filter (fun j => side j = false ∧ Reach w (u j))
  have hIn_Out_adj : ∀ w : Fin n, ∀ i ∈ InSet w, ∀ j ∈ OutSet w, G.Adj i j := by
    intro w i hi j hj
    obtain ⟨_, hsi, hviw⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hsj, hwuj⟩ := Finset.mem_filter.mp hj
    exact (hadj_tf i j hsi hsj).mpr (hviw.trans hwuj)
  have hIn_or_Out : ∀ w : Fin n, (InSet w).card ≤ 1 ∨ (OutSet w).card ≤ 1 := by
    intro w
    by_contra h
    push_neg at h
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < (InSet w).card)
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem hi1; omega : 0 < ((InSet w).erase i1).card)
    have hi2' : i2 ∈ InSet w := (Finset.mem_erase.mp hi2).2
    have hne : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
    have hsub : OutSet w ⊆ Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hIn_Out_adj w i1 hi1 j hj, hIn_Out_adj w i2 hi2' j hj⟩
    have hle := (Finset.card_le_card hsub).trans (hc4 i1 i2 hne)
    omega
  have hvi_In : ∀ i : Fin m, side i = true → InSet (v i) = {i} := by
    intro i hsi
    have hsub : Finset.univ.filter (fun j => G.Adj i j) ⊆ OutSet (v i) := by
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      have hsj : side j = false := by
        have hne := hadj_bip i j hadj
        cases hs : side j <;> simp [hsi, hs] at hne ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj, (hadj_tf i j hsi hsj).mp hadj⟩
    have hOut2 : 2 ≤ (OutSet (v i)).card := (hdeg i).trans (Finset.card_le_card hsub)
    have hIn1 : (InSet (v i)).card ≤ 1 := (hIn_or_Out (v i)).resolve_right (by omega)
    have hi_in : i ∈ InSet (v i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi, Relation.ReflTransGen.refl⟩
    have hcard1 : (InSet (v i)).card = 1 := le_antisymm hIn1 (Finset.card_pos.mpr ⟨i, hi_in⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hxi : i = x := Finset.mem_singleton.mp (hx ▸ hi_in)
    rw [hx, hxi]
  have huj_Out : ∀ j : Fin m, side j = false → 2 ≤ (InSet (u j)).card ∧ OutSet (u j) = {j} := by
    intro j hsj
    have hsub : Finset.univ.filter (fun i => G.Adj j i) ⊆ InSet (u j) := by
      intro i hi
      have hadj := ((Finset.mem_filter.mp hi).2).symm
      have hsi : side i = true := by
        have hne := hadj_bip i j hadj
        cases hs : side i <;> simp [hsj, hs] at hne ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi, (hadj_tf i j hsi hsj).mp hadj⟩
    have hIn2 : 2 ≤ (InSet (u j)).card := (hdeg j).trans (Finset.card_le_card hsub)
    have hOut1 : (OutSet (u j)).card ≤ 1 := (hIn_or_Out (u j)).resolve_left (by omega)
    have hj_in : j ∈ OutSet (u j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj, Relation.ReflTransGen.refl⟩
    have hcard1 : (OutSet (u j)).card = 1 := le_antisymm hOut1 (Finset.card_pos.mpr ⟨j, hj_in⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hxj : j = x := Finset.mem_singleton.mp (hx ▸ hj_in)
    exact ⟨hIn2, by rw [hx, hxj]⟩
  have hbetween_U : ∀ (i j : Fin m) (w : Fin n), side i = true → side j = false →
      Reach (v i) w → Reach w (u j) → w ∈ U := by
    intro i j w hsi hsj h1 h2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with hwP | hwS
    · have hujP : u j ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwP).2.trans h2⟩
      exact (hside_false j hsj).2.1 hujP
    · have hviS : v i ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hwS).2⟩
      exact (hside_true i hsi).2.2 hviS
  let Bset : Fin m → Finset (Fin n) := fun k =>
    if side k = true then U.filter (fun w => InSet w = {k})
    else U.filter (fun w => 2 ≤ (InSet w).card ∧ OutSet w = {k})
  let lift : Finset (Fin n) → Finset V := fun A =>
    A.image (fun x => (false, x)) ∪ A.image (fun x => (true, μ x))
  let P : Finset V := insert (false, rstar) (lift (Pset.erase rstar))
  let S : Finset V := insert (true, cstar) (lift (Sset.erase rstar))
  let B : Fin m → Finset V := fun k => lift (Bset k)
  have hP_mem_false : ∀ x : Fin n, (false, x) ∈ P ↔ x ∈ Pset := by
    intro x
    simp only [P, lift, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true, exists_false, or_false]
    constructor
    · rintro (rfl | ⟨y, ⟨_, hyP⟩, rfl⟩)
      · exact hrstar_in_P
      · exact hyP
    · intro hxP
      by_cases hx : x = rstar
      · exact Or.inl hx
      · exact Or.inr ⟨x, ⟨hx, hxP⟩, rfl⟩
  have hP_mem_true : ∀ c : Fin n, (true, c) ∈ P ↔ μ.symm c ∈ Pset ∧ μ.symm c ≠ rstar := by
    intro c
    simp only [P, lift, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
      Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, false_or, exists_false, true_and]
    constructor
    · rintro ⟨y, ⟨hne, hyP⟩, rfl⟩
      rw [Equiv.symm_apply_apply]; exact ⟨hyP, hne⟩
    · rintro ⟨hP, hne⟩
      exact ⟨μ.symm c, ⟨hne, hP⟩, Equiv.apply_symm_apply μ c⟩
  have hS_mem_true : ∀ c : Fin n, (true, c) ∈ S ↔ μ.symm c ∈ Sset := by
    intro c
    simp only [S, lift, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
      Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, exists_false, false_or, true_and]
    constructor
    · rintro (rfl | ⟨y, ⟨_, hyS⟩, rfl⟩)
      · rw [← hμ_apply_rstar, Equiv.symm_apply_apply]; exact hrstar_in_S
      · rw [Equiv.symm_apply_apply]; exact hyS
    · intro hcS
      by_cases h : μ.symm c = rstar
      · left; rw [← hμ_apply_rstar, ← h, Equiv.apply_symm_apply]
      · right; exact ⟨μ.symm c, ⟨h, hcS⟩, Equiv.apply_symm_apply μ c⟩
  have hS_mem_false : ∀ x : Fin n, (false, x) ∈ S ↔ x ∈ Sset ∧ x ≠ rstar := by
    intro x
    simp only [S, lift, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, false_or, exists_false, or_false, true_and]
    constructor
    · rintro ⟨y, ⟨hne, hyS⟩, rfl⟩; exact ⟨hyS, hne⟩
    · rintro ⟨hxS, hne⟩; exact ⟨x, ⟨hne, hxS⟩, rfl⟩
  have hlift_mem_false : ∀ (A : Finset (Fin n)) (x : Fin n), (false, x) ∈ lift A ↔ x ∈ A := by
    intro A x
    simp only [lift, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, exists_false, or_false, true_and, exists_eq_right]
  have hlift_mem_true : ∀ (A : Finset (Fin n)) (c : Fin n), (true, c) ∈ lift A ↔ μ.symm c ∈ A := by
    intro A c
    simp only [lift, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
      false_and, and_false, exists_false, false_or, true_and]
    constructor
    · rintro ⟨y, hyA, rfl⟩; rw [Equiv.symm_apply_apply]; exact hyA
    · intro h; exact ⟨μ.symm c, h, Equiv.apply_symm_apply μ c⟩
  have hadj_symm : ∀ x y : V, adj x y → adj y x := by
    intro x y h; rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩
  have hRT_symm : ∀ (T : Finset V) (x y : V),
      Relation.ReflTransGen (fun u v => u ∈ T ∧ v ∈ T ∧ adj u v) x y →
      Relation.ReflTransGen (fun u v => u ∈ T ∧ v ∈ T ∧ adj u v) y x := by
    intro T x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, hadj_symm a b hab.2.2⟩ ih
  have hbranch_P : P.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ P ↔ (true, e.2) ∈ P)) ∧
      ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun u v => u ∈ P ∧ v ∈ P ∧ adj u v) x y := by
    refine ⟨⟨(false, rstar), (hP_mem_false rstar).mpr hrstar_in_P⟩, ?_, ?_⟩
    · intro e heM
      obtain ⟨hne, he2⟩ := hM_eq_μ e heM
      rw [hP_mem_false, hP_mem_true, he2, Equiv.symm_apply_apply]
      exact ⟨fun h => ⟨h, hne⟩, fun h => h.1⟩
    · have hto_r : ∀ z ∈ P, Relation.ReflTransGen (fun u v => u ∈ P ∧ v ∈ P ∧ adj u v) (false, rstar) z := by
        have hreach_P : ∀ w : Fin n, Reach rstar w →
            Relation.ReflTransGen (fun u v => u ∈ P ∧ v ∈ P ∧ adj u v) (false, rstar) (false, w) := by
          intro w hw
          induction hw with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b h_ra hab ih =>
            have haP : (false, a) ∈ P := (hP_mem_false a).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ra⟩)
            have hb_r : Reach rstar b := h_ra.tail hab
            have hbne : b ≠ rstar := by
              intro h; subst h
              exact hno_cyc (rt_trans_t h_ra (Relation.TransGen.single hab))
            have hbcP : (true, μ b) ∈ P := (hP_mem_true (μ b)).mpr (by
              rw [Equiv.symm_apply_apply]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_r⟩, hbne⟩)
            have hbP : (false, b) ∈ P := (hP_mem_false b).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_r⟩)
            have h1 : adj (false, a) (true, μ b) := Or.inl ⟨rfl, rfl, hab⟩
            have h2 : adj (true, μ b) (false, b) := Or.inr ⟨rfl, rfl, hMF (hμ_apply_M b hbne)⟩
            exact (ih.tail ⟨haP, hbcP, h1⟩).tail ⟨hbcP, hbP, h2⟩
        rintro ⟨bf, x⟩ hz
        cases bf with
        | false => exact hreach_P x (Finset.mem_filter.mp ((hP_mem_false x).mp hz)).2
        | true =>
          obtain ⟨hxP, hxne⟩ := (hP_mem_true x).mp hz
          have h1 := hreach_P (μ.symm x) (Finset.mem_filter.mp hxP).2
          have hfP : (false, μ.symm x) ∈ P := (hP_mem_false _).mpr hxP
          have hstep : adj (false, μ.symm x) (true, x) := Or.inl ⟨rfl, rfl, by
            have := hMF (hμ_apply_M (μ.symm x) hxne); rwa [Equiv.apply_symm_apply] at this⟩
          exact h1.tail ⟨hfP, hz, hstep⟩
      intro x hx y hy
      exact (hRT_symm P _ _ (hto_r x hx)).trans (hto_r y hy)
  have hbranch_S : S.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ S ↔ (true, e.2) ∈ S)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) x y := by
    refine ⟨⟨(true, cstar), (hS_mem_true cstar).mpr (by rw [← hμ_apply_rstar, Equiv.symm_apply_apply]; exact hrstar_in_S)⟩, ?_, ?_⟩
    · intro e heM
      obtain ⟨hne, he2⟩ := hM_eq_μ e heM
      rw [hS_mem_false, hS_mem_true, he2, Equiv.symm_apply_apply]
      exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
    · have hto_c : ∀ z ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) z (true, cstar) := by
        have hreach_S : ∀ w : Fin n, Reach w rstar →
            Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) (true, μ w) (true, cstar) := by
          intro w hw
          induction hw using Relation.ReflTransGen.head_induction_on with
          | refl => rw [hμ_apply_rstar]
          | @head a b hab hbr ih =>
            have ha_r : Reach a rstar := Relation.ReflTransGen.head hab hbr
            have hane : a ≠ rstar := by
              intro h; subst h
              exact hno_cyc (Relation.TransGen.head' hab hbr)
            have hatS : (true, μ a) ∈ S := (hS_mem_true (μ a)).mpr (by
              rw [Equiv.symm_apply_apply]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_r⟩)
            have hafS : (false, a) ∈ S := (hS_mem_false a).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_r⟩, hane⟩
            have hbtS : (true, μ b) ∈ S := (hS_mem_true (μ b)).mpr (by
              rw [Equiv.symm_apply_apply]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩)
            have h1 : adj (true, μ a) (false, a) := Or.inr ⟨rfl, rfl, hMF (hμ_apply_M a hane)⟩
            have h2 : adj (false, a) (true, μ b) := Or.inl ⟨rfl, rfl, hab⟩
            exact Relation.ReflTransGen.head ⟨hatS, hafS, h1⟩ (Relation.ReflTransGen.head ⟨hafS, hbtS, h2⟩ ih)
        rintro ⟨bf, x⟩ hz
        cases bf with
        | true =>
          have hxS := (hS_mem_true x).mp hz
          have h := hreach_S (μ.symm x) (Finset.mem_filter.mp hxS).2
          rwa [Equiv.apply_symm_apply] at h
        | false =>
          obtain ⟨hxS, hxne⟩ := (hS_mem_false x).mp hz
          have h1 := hreach_S x (Finset.mem_filter.mp hxS).2
          have htS : (true, μ x) ∈ S := (hS_mem_true (μ x)).mpr (by rw [Equiv.symm_apply_apply]; exact hxS)
          have hstep : adj (false, x) (true, μ x) := Or.inl ⟨rfl, rfl, hMF (hμ_apply_M x hxne)⟩
          exact Relation.ReflTransGen.head ⟨hz, htS, hstep⟩ h1
      intro x hx y hy
      exact (hto_c x hx).trans (hRT_symm S _ _ (hto_c y hy))
  have hPS_disj : Disjoint P S := by
    rw [Finset.disjoint_left]
    rintro ⟨bf, x⟩ h1 h2
    cases bf with
    | false =>
      have hxP := (hP_mem_false x).mp h1
      obtain ⟨hxS, hne⟩ := (hS_mem_false x).mp h2
      exact hne (hPS_inter x hxP hxS)
    | true =>
      obtain ⟨hxP, hne⟩ := (hP_mem_true x).mp h1
      have hxS := (hS_mem_true x).mp h2
      exact hne (hPS_inter (μ.symm x) hxP hxS)
  have hBset_sub_U : ∀ k : Fin m, Bset k ⊆ U := by
    intro k; dsimp only [Bset]; split_ifs <;> exact Finset.filter_subset _ _
  have hB_root : ∀ k : Fin m,
      (side k = true → v k ∈ Bset k) ∧ (side k = false → u k ∈ Bset k) := by
    intro k
    constructor
    · intro hsk
      have hvU : v k ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        have h := hside_true k hsk; simp [h.2.1, h.2.2]⟩
      simp only [Bset, if_pos hsk, Finset.mem_filter]
      exact ⟨hvU, hvi_In k hsk⟩
    · intro hsk
      have huU : u k ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        have h := hside_false k hsk; simp [h.2.1, h.2.2]⟩
      simp only [Bset, hsk, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]
      exact ⟨huU, huj_Out k hsk⟩
  have hbranch_B : ∀ k : Fin m, (B k).Nonempty ∧
      (∀ e ∈ M, ((false, e.1) ∈ B k ↔ (true, e.2) ∈ B k)) ∧
      (∀ x ∈ B k, ∀ y ∈ B k, Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) x y) := by
    intro k
    have hM_closed : ∀ e ∈ M, ((false, e.1) ∈ B k ↔ (true, e.2) ∈ B k) := by
      intro e heM
      obtain ⟨_, he2⟩ := hM_eq_μ e heM
      simp only [B, hlift_mem_false, hlift_mem_true, he2, Equiv.symm_apply_apply]
    have hstep_lift : ∀ (w1 w2 : Fin n), w1 ∈ Bset k → w2 ∈ Bset k → D w1 w2 →
        Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, w1) (false, w2) := by
      intro w1 w2 h1 h2 hD12
      have hw2ne : w2 ≠ rstar := hU_ne_rstar w2 (hBset_sub_U k h2)
      have hf1 : (false, w1) ∈ B k := (hlift_mem_false _ _).mpr h1
      have ht2 : (true, μ w2) ∈ B k := (hlift_mem_true _ _).mpr (by rw [Equiv.symm_apply_apply]; exact h2)
      have hf2 : (false, w2) ∈ B k := (hlift_mem_false _ _).mpr h2
      have ha1 : adj (false, w1) (true, μ w2) := Or.inl ⟨rfl, rfl, hD12⟩
      have ha2 : adj (true, μ w2) (false, w2) := Or.inr ⟨rfl, rfl, hMF (hμ_apply_M w2 hw2ne)⟩
      exact Relation.ReflTransGen.head ⟨hf1, ht2, ha1⟩ (Relation.ReflTransGen.single ⟨ht2, hf2, ha2⟩)
    cases hsk : side k with
    | true =>
      have hvk : v k ∈ Bset k := (hB_root k).1 hsk
      have hto_vk : ∀ z ∈ B k, Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, v k) z := by
        have hpath_f : ∀ w : Fin n, w ∈ Bset k →
            Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, v k) (false, w) := by
          intro w hw
          have hInw : InSet w = {k} := by simp only [Bset, if_pos hsk, Finset.mem_filter] at hw; exact hw.2
          have hvw : Reach (v k) w := (Finset.mem_filter.mp (hInw ▸ Finset.mem_singleton_self k)).2.2
          have hind : ∀ x, Reach (v k) x → InSet x = {k} → x ∈ U →
              Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, v k) (false, x) := by
            intro x hx
            induction hx with
            | refl => intro _ _; exact Relation.ReflTransGen.refl
            | @tail a b h_va hab ih =>
              intro hInb hbU
              have ha_in_k : k ∈ InSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk, h_va⟩
              have ha_sub : InSet a ⊆ InSet b := fun i hi => by
                obtain ⟨_, hsi, hvia⟩ := Finset.mem_filter.mp hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi, hvia.tail hab⟩
              have hIna : InSet a = {k} := by
                apply Finset.eq_of_subset_of_card_le
                · exact ha_sub.trans (by rw [hInb])
                · rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨k, ha_in_k⟩
              have haU : a ∈ U := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
                intro hm; rcases Finset.mem_union.mp hm with haP | haS
                · exact (Finset.mem_sdiff.mp hbU).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp haP).2.tail hab⟩))
                · exact (hside_true k hsk).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_va.trans (Finset.mem_filter.mp haS).2⟩)
              have haB : a ∈ Bset k := by simp only [Bset, if_pos hsk, Finset.mem_filter]; exact ⟨haU, hIna⟩
              have hbB : b ∈ Bset k := by simp only [Bset, if_pos hsk, Finset.mem_filter]; exact ⟨hbU, hInb⟩
              exact (ih hIna haU).trans (hstep_lift a b haB hbB hab)
          exact hind w hvw hInw (hBset_sub_U k hw)
        rintro ⟨bf, x⟩ hz
        cases bf with
        | false => exact hpath_f x ((hlift_mem_false _ _).mp hz)
        | true =>
          have hmx : μ.symm x ∈ Bset k := (hlift_mem_true _ _).mp hz
          have hne : μ.symm x ≠ rstar := hU_ne_rstar _ (hBset_sub_U k hmx)
          have h1 := hpath_f (μ.symm x) hmx
          have hfB : (false, μ.symm x) ∈ B k := (hlift_mem_false _ _).mpr hmx
          have ha : adj (false, μ.symm x) (true, x) := Or.inl ⟨rfl, rfl, by
            have := hMF (hμ_apply_M (μ.symm x) hne); rwa [Equiv.apply_symm_apply] at this⟩
          exact h1.tail ⟨hfB, hz, ha⟩
      exact ⟨⟨(false, v k), (hlift_mem_false _ _).mpr hvk⟩, hM_closed, fun x hx y hy =>
        (hRT_symm (B k) _ _ (hto_vk x hx)).trans (hto_vk y hy)⟩
    | false =>
      have huk : u k ∈ Bset k := (hB_root k).2 hsk
      have hto_uk : ∀ z ∈ B k, Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) z (false, u k) := by
        have hpath_f : ∀ w : Fin n, w ∈ Bset k →
            Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, w) (false, u k) := by
          intro w hw
          have hcond : 2 ≤ (InSet w).card ∧ OutSet w = {k} := by
            simp only [Bset, hsk, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hw; exact hw.2
          have hwu : Reach w (u k) := (Finset.mem_filter.mp (hcond.2 ▸ Finset.mem_singleton_self k)).2.2
          have hind : ∀ x, Reach x (u k) → 2 ≤ (InSet x).card → OutSet x = {k} → x ∈ U →
              Relation.ReflTransGen (fun u v => u ∈ B k ∧ v ∈ B k ∧ adj u v) (false, x) (false, u k) := by
            intro x hx
            induction hx using Relation.ReflTransGen.head_induction_on with
            | refl => intro _ _ _; exact Relation.ReflTransGen.refl
            | @head a b hab hbu ih =>
              intro hIna2 hOuta haU
              have hIn_sub : InSet a ⊆ InSet b := fun i hi => by
                obtain ⟨_, hsi, hvia⟩ := Finset.mem_filter.mp hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi, hvia.tail hab⟩
              have hInb2 : 2 ≤ (InSet b).card := hIna2.trans (Finset.card_le_card hIn_sub)
              have hOutb1 : (OutSet b).card ≤ 1 := (hIn_or_Out b).resolve_left (by omega)
              have hk_in : k ∈ OutSet b := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk, hbu⟩
              have hOutb : OutSet b = {k} := by
                have hc1 : (OutSet b).card = 1 := le_antisymm hOutb1 (Finset.card_pos.mpr ⟨k, hk_in⟩)
                obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
                have hyk : k = y := Finset.mem_singleton.mp (hy ▸ hk_in)
                rw [hy, hyk]
              have hbU : b ∈ U := by
                obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (InSet b).card)
                obtain ⟨_, hsi0, hvi0b⟩ := Finset.mem_filter.mp hi0
                exact hbetween_U i0 k b hsi0 hsk hvi0b hbu
              have haB : a ∈ Bset k := by simp only [Bset, hsk, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]; exact ⟨haU, hIna2, hOuta⟩
              have hbB : b ∈ Bset k := by simp only [Bset, hsk, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]; exact ⟨hbU, hInb2, hOutb⟩
              exact (hstep_lift a b haB hbB hab).trans (ih hInb2 hOutb hbU)
          exact hind w hwu hcond.1 hcond.2 (hBset_sub_U k hw)
        rintro ⟨bf, x⟩ hz
        cases bf with
        | false => exact hpath_f x ((hlift_mem_false _ _).mp hz)
        | true =>
          have hmx : μ.symm x ∈ Bset k := (hlift_mem_true _ _).mp hz
          have hne : μ.symm x ≠ rstar := hU_ne_rstar _ (hBset_sub_U k hmx)
          have h1 := hpath_f (μ.symm x) hmx
          have hfB : (false, μ.symm x) ∈ B k := (hlift_mem_false _ _).mpr hmx
          have ha : adj (true, x) (false, μ.symm x) := Or.inr ⟨rfl, rfl, by
            have := hMF (hμ_apply_M (μ.symm x) hne); rwa [Equiv.apply_symm_apply] at this⟩
          exact Relation.ReflTransGen.head ⟨hz, hfB, ha⟩ h1
      exact ⟨⟨(false, u k), (hlift_mem_false _ _).mpr huk⟩, hM_closed, fun x hx y hy =>
        (hto_uk x hx).trans (hRT_symm (B k) _ _ (hto_uk y hy))⟩
  have hB_disj_PS : ∀ k : Fin m, Disjoint P (B k) ∧ Disjoint S (B k) := by
    intro k
    constructor
    · rw [Finset.disjoint_left]
      rintro ⟨bf, x⟩ h1 h2
      cases bf with
      | false =>
        exact (Finset.mem_sdiff.mp (hBset_sub_U k ((hlift_mem_false _ _).mp h2))).2
          (Finset.mem_union_left _ ((hP_mem_false x).mp h1))
      | true =>
        exact (Finset.mem_sdiff.mp (hBset_sub_U k ((hlift_mem_true _ _).mp h2))).2
          (Finset.mem_union_left _ ((hP_mem_true x).mp h1).1)
    · rw [Finset.disjoint_left]
      rintro ⟨bf, x⟩ h1 h2
      cases bf with
      | false =>
        exact (Finset.mem_sdiff.mp (hBset_sub_U k ((hlift_mem_false _ _).mp h2))).2
          (Finset.mem_union_right _ ((hS_mem_false x).mp h1).1)
      | true =>
        exact (Finset.mem_sdiff.mp (hBset_sub_U k ((hlift_mem_true _ _).mp h2))).2
          (Finset.mem_union_right _ ((hS_mem_true x).mp h1))
  have hB_disj : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hne
    have hdisj_set : Disjoint (Bset i) (Bset j) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      cases hsi : side i <;> cases hsj : side j
      · simp only [Bset, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at h1
        simp only [Bset, hsj, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at h2
        have : ({i} : Finset (Fin m)) = {j} := h1.2.2.symm.trans h2.2.2
        exact hne (Finset.singleton_injective this)
      · simp only [Bset, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at h1
        simp only [Bset, hsj, ↓reduceIte, Finset.mem_filter] at h2
        have h1c := h1.2.1
        rw [h2.2, Finset.card_singleton] at h1c; omega
      · simp only [Bset, hsi, ↓reduceIte, Finset.mem_filter] at h1
        simp only [Bset, hsj, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at h2
        have h2c := h2.2.1
        rw [h1.2, Finset.card_singleton] at h2c; omega
      · simp only [Bset, hsi, ↓reduceIte, Finset.mem_filter] at h1
        simp only [Bset, hsj, ↓reduceIte, Finset.mem_filter] at h2
        have : ({i} : Finset (Fin m)) = {j} := h1.2.symm.trans h2.2
        exact hne (Finset.singleton_injective this)
    rw [Finset.disjoint_left]
    rintro ⟨bf, x⟩ h1 h2
    cases bf with
    | false => exact Finset.disjoint_left.mp hdisj_set ((hlift_mem_false _ _).mp h1) ((hlift_mem_false _ _).mp h2)
    | true => exact Finset.disjoint_left.mp hdisj_set ((hlift_mem_true _ _).mp h1) ((hlift_mem_true _ _).mp h2)
  have hedge_bridge : ∀ i j : Fin m, side i = true → side j = false → G.Adj i j →
      ∃ x ∈ B i, ∃ y ∈ B j, adj x y := by
    intro i j hsi hsj hadj
    have hreach : Reach (v i) (u j) := (hadj_tf i j hsi hsj).mp hadj
    have hind : ∀ w, Reach w (u j) → InSet w = {i} → w ∈ U →
        ∃ x ∈ B i, ∃ y ∈ B j, adj x y := by
      intro w hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hIn _
        have h2 := (huj_Out j hsj).1
        rw [hIn, Finset.card_singleton] at h2; omega
      | @head a b hab hbu ih =>
        intro hIna haU
        have hi_in_b : i ∈ InSet b := by
          have hi_in_a : i ∈ InSet a := hIna ▸ Finset.mem_singleton_self i
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi, (Finset.mem_filter.mp hi_in_a).2.2.tail hab⟩
        have hbU : b ∈ U := hbetween_U i j b hsi hsj (Finset.mem_filter.mp hi_in_b).2.2 hbu
        by_cases h2 : 2 ≤ (InSet b).card
        · have hOutb1 : (OutSet b).card ≤ 1 := (hIn_or_Out b).resolve_left (by omega)
          have hj_in_b : j ∈ OutSet b := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj, hbu⟩
          have hOutb : OutSet b = {j} := by
            have hc1 : (OutSet b).card = 1 := le_antisymm hOutb1 (Finset.card_pos.mpr ⟨j, hj_in_b⟩)
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
            have hyj : j = y := Finset.mem_singleton.mp (hy ▸ hj_in_b)
            rw [hy, hyj]
          have haBi : a ∈ Bset i := by simp only [Bset, hsi, ↓reduceIte, Finset.mem_filter]; exact ⟨haU, hIna⟩
          have hbBj : b ∈ Bset j := by simp only [Bset, hsj, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]; exact ⟨hbU, h2, hOutb⟩
          exact ⟨(false, a), (hlift_mem_false _ _).mpr haBi,
                 (true, μ b), (hlift_mem_true _ _).mpr (by rw [Equiv.symm_apply_apply]; exact hbBj),
                 Or.inl ⟨rfl, rfl, hab⟩⟩
        · have hInb : InSet b = {i} := by
            have hc1 : (InSet b).card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr ⟨i, hi_in_b⟩)
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
            have hyi : i = y := Finset.mem_singleton.mp (hy ▸ hi_in_b)
            rw [hy, hyi]
          exact ih hInb hbU
    exact hind (v i) hreach (hvi_In i hsi) (hBset_sub_U i ((hB_root i).1 hsi))
  refine ⟨M, hMF, hMcard, hMfst, hMsnd, side, P, S, B,
    hbranch_P, hbranch_S, hPS_disj,
    ⟨rstar, hrstar_not, (hP_mem_false rstar).mpr hrstar_in_P⟩,
    ⟨cstar, hcstar_not, (hS_mem_true cstar).mpr (by rw [← hμ_apply_rstar, Equiv.symm_apply_apply]; exact hrstar_in_S)⟩,
    fun i => ⟨hbranch_B i, (hB_disj_PS i).1, (hB_disj_PS i).2⟩,
    hB_disj,
    fun i => ?_,
    fun i j hadj => ?_⟩
  · cases hsi : side i with
    | true =>
      simp only [↓reduceIte]
      exact ⟨(hP_mem_false (pos i).1).mpr (hside_true i hsi).1,
             (hlift_mem_true _ _).mpr ((hB_root i).1 hsi)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hlift_mem_false _ _).mpr ((hB_root i).2 hsi),
             (hS_mem_true (pos i).2).mpr (hside_false i hsi).1⟩
  · refine ⟨hadj_bip i j hadj, ?_⟩
    cases hsi : side i with
    | true =>
      have hsj : side j = false := by
        have hne := hadj_bip i j hadj; cases hs : side j <;> simp [hsi, hs] at hne ⊢
      exact hedge_bridge i j hsi hsj hadj
    | false =>
      have hsj : side j = true := by
        have hne := hadj_bip i j hadj; cases hs : side j <;> simp [hsi, hs] at hne ⊢
      obtain ⟨x, hx, y, hy, hxy⟩ := hedge_bridge j i hsj hsi hadj.symm
      exact ⟨y, hy, x, hx, hadj_symm x y hxy⟩


lemma ceil_le_of_le_mul {x a q : Nat} (ha : 0 < a) (h : x ≤ q * a) :
    (x + a - 1) / a ≤ q := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul ha).2
  rw [Nat.succ_mul]
  omega


lemma capacity_img {α β : Type} [Fintype α] [DecidableEq β] (U : Finset α)
    (f : α → β) (a : Nat)
    (h : ∀ b, (Finset.univ.filter (fun i => f i = b)).card ≤ a) :
    U.card ≤ (U.image f).card * a := by
  calc
    U.card = ∑ b ∈ U.image f, (U.filter (fun i => f i = b)).card :=
      Finset.card_eq_sum_card_image f U
    _ ≤ ∑ _b ∈ U.image f, a := by
      apply Finset.sum_le_sum
      intro b _
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (h b)
    _ = _ := by simp

lemma sides_nonempty {m : Nat} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hm : 0 < m) (hdeg : ∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (side : Fin m → Bool) (hbip : ∀ i j, G.Adj i j → side i ≠ side j) :
    (∃ i, side i = true) ∧ (∃ j, side j = false) := by
  let i : Fin m := ⟨0, hm⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hdeg i))
  have hij := hbip i j (Finset.mem_filter.mp hj).2
  cases hi : side i <;> cases hj' : side j
  · exact (hij (hi.trans hj'.symm)).elim
  · exact ⟨⟨j, hj'⟩, ⟨i, hi⟩⟩
  · exact ⟨⟨i, hi⟩, ⟨j, hj'⟩⟩
  · exact (hij (hi.trans hj'.symm)).elim

private def lowerEnd {n : Nat} (d : Bool) (e : Fin n × Fin n) : Bool × Fin n :=
  (d, if d then e.2 else e.1)

private def lowerInner {n : Nat} (F : Finset (Fin n × Fin n)) (T : Finset (Bool × Fin n)) :=
  F.filter (fun e => lowerEnd false e ∈ T ∧ lowerEnd true e ∈ T)

private def lowerSide {n : Nat} (T : Finset (Bool × Fin n)) (d : Bool) :=
  T.filter (fun v => v.1 = d)

private def lowerAdj {n : Nat} (F : Finset (Fin n × Fin n)) (x y : Bool × Fin n) :=
  (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
  (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)

private theorem lower_adj_cell {n : Nat} {F : Finset (Fin n × Fin n)}
    {x y : Bool × Fin n} (h : lowerAdj F x y) :
    ∃ e ∈ F, (lowerEnd false e = x ∧ lowerEnd true e = y) ∨
      (lowerEnd false e = y ∧ lowerEnd true e = x) := by
  rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
  · exact ⟨_, h, Or.inl ⟨Prod.ext hx.symm rfl, Prod.ext hy.symm rfl⟩⟩
  · exact ⟨_, h, Or.inr ⟨Prod.ext hy.symm rfl, Prod.ext hx.symm rfl⟩⟩

private theorem lower_connected_card {n : Nat} (F : Finset (Fin n × Fin n))
    (T : Finset (Bool × Fin n)) (hne : T.Nonempty)
    (hconn : ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
      (fun u v => u ∈ T ∧ v ∈ T ∧ lowerAdj F u v) x y) :
    T.card ≤ (lowerInner F T).card + 1 := by
  classical
  let E := lowerInner F T
  let f (e : E) : Sym2 T :=
    s(⟨lowerEnd false e, (Finset.mem_filter.mp e.property).2.1⟩,
      ⟨lowerEnd true e, (Finset.mem_filter.mp e.property).2.2⟩)
  let D := E.attach.image f
  let H := SimpleGraph.fromEdgeSet (D : Set (Sym2 T))
  have hfwd (u v : T) (e : Fin n × Fin n) (he : e ∈ F)
      (hu : lowerEnd false e = u.val) (hv : lowerEnd true e = v.val) : H.Adj u v := by
    apply (SimpleGraph.fromEdgeSet_adj (D : Set (Sym2 T))).mpr
    have he' : e ∈ E := Finset.mem_filter.mpr ⟨he, hu ▸ u.property, hv ▸ v.property⟩
    have h₁ : (⟨lowerEnd false e, (Finset.mem_filter.mp he').2.1⟩ : T) = u := Subtype.ext hu
    have h₂ : (⟨lowerEnd true e, (Finset.mem_filter.mp he').2.2⟩ : T) = v := Subtype.ext hv
    refine ⟨Finset.mem_image.mpr ⟨⟨e, he'⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
    · change s(⟨lowerEnd false e, _⟩, ⟨lowerEnd true e, _⟩) = s(u, v)
      rw [h₁, h₂]
    · intro h
      have huv : u.val = v.val := congrArg Subtype.val h
      have hft : false = true := congrArg Prod.fst (hu.trans (huv.trans hv.symm))
      cases hft
  have hstep (u v : T) (h : lowerAdj F u v) : H.Adj u v := by
    obtain ⟨e, he, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := lower_adj_cell h
    · exact hfwd u v e he hu hv
    · exact (hfwd v u e he hv hu).symm
  have hlift {x y : Bool × Fin n} (hx : x ∈ T)
      (p : Relation.ReflTransGen (fun u v => u ∈ T ∧ v ∈ T ∧ lowerAdj F u v) x y) :
      ∀ hy : y ∈ T, Relation.ReflTransGen H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    induction p with
    | refl => intro hy; exact .refl
    | tail _ hs ih => intro hy; exact (ih hs.1).tail (hstep ⟨_, hs.1⟩ ⟨_, hy⟩ hs.2.2)
  obtain ⟨u, hu⟩ := hne
  let nonempty : Nonempty T := ⟨⟨u, hu⟩⟩
  have hc : H.Connected := ⟨fun x y => (H.reachable_iff_reflTransGen x y).mpr
    (hlift x.property (hconn _ x.property _ y.property) y.property)⟩
  have hv := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hv
  have he : H.edgeSet.ncard ≤ D.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_mono
    change (SimpleGraph.fromEdgeSet (D : Set (Sym2 T))).edgeSet ⊆ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hd : D.card ≤ E.card := (Finset.card_image_le (s := E.attach)).trans_eq Finset.card_attach
  exact hv.trans (Nat.add_le_add_right (he.trans hd) 1)

private theorem lower_uncovered {α β : Type} [DecidableEq β] [Fintype β]
    (M : Finset α) (f : α → β) (z : β) (hc : (M.image f).card + 1 = Fintype.card β)
    (hz : z ∉ M.image f) : ∀ r, r ∉ M.image f ↔ r = z := by
  classical
  let A := Finset.univ \ M.image f
  have hA : A.card = 1 := by
    change (Finset.univ \ M.image f).card = 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hA
  have hzr : z = r := Finset.mem_singleton.mp (hr ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩)
  intro s
  rw [hzr, ← Finset.mem_singleton, ← hr, Finset.mem_sdiff]
  simp

private theorem lower_side_card {n : Nat} (M : Finset (Fin n × Fin n))
    (T : Finset (Bool × Fin n)) (d : Bool) (z : Fin n)
    (hinj : Set.InjOn (fun e => (lowerEnd d e).2) (M : Set (Fin n × Fin n)))
    (hfree : ∀ r, r ∉ M.image (fun e => (lowerEnd d e).2) ↔ r = z)
    (hT : ∀ e ∈ M, (lowerEnd false e ∈ T ↔ lowerEnd true e ∈ T)) :
    (lowerSide T d).card = (lowerInner M T).card + if (d, z) ∈ T then 1 else 0 := by
  classical
  let E := (lowerInner M T).image (lowerEnd d)
  let Z := ({(d, z)} : Finset (Bool × Fin n)).filter (fun x => x ∈ T)
  have hd : Disjoint E Z := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hZ
    obtain ⟨e, he, hev⟩ := Finset.mem_image.mp hv
    have hz := Finset.mem_singleton.mp (Finset.mem_filter.mp hZ).1
    exact (hfree z).mpr rfl (Finset.mem_image.mpr
      ⟨e, (Finset.mem_filter.mp he).1, congrArg Prod.snd (hev.trans hz)⟩)
  have hsplit : lowerSide T d = E ∪ Z := by
    ext v
    rcases v with ⟨d', r⟩
    simp only [lowerSide, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hv, hdd⟩
      change d' = d at hdd
      subst d'
      by_cases h : r ∈ M.image (fun e => (lowerEnd d e).2)
      · obtain ⟨e, he, her⟩ := Finset.mem_image.mp h
        have hev : lowerEnd d e = (d, r) := Prod.ext rfl her
        have hde : lowerEnd d e ∈ T := hev ▸ hv
        have hboth : lowerEnd false e ∈ T ∧ lowerEnd true e ∈ T := by
          cases d
          · exact ⟨hde, (hT e he).mp hde⟩
          · exact ⟨(hT e he).mpr hde, hde⟩
        exact Or.inl (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hboth⟩, hev⟩)
      · have hr := (hfree r).mp h
        subst r
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hv⟩)
    · rintro (hv | hv)
      · obtain ⟨e, he, hev⟩ := Finset.mem_image.mp hv
        have hm := (Finset.mem_filter.mp he).2
        have hde : lowerEnd d e ∈ T := by
          cases d
          · exact hm.1
          · exact hm.2
        exact ⟨hev ▸ hde, (congrArg Prod.fst hev).symm⟩
      · have hh := Finset.mem_filter.mp hv
        exact ⟨hh.2, congrArg Prod.fst (Finset.mem_singleton.mp hh.1)⟩
  have hE : E.card = (lowerInner M T).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (congrArg Prod.snd hij)
  have hZ : Z.card = if (d, z) ∈ T then 1 else 0 := by
    by_cases h : (d, z) ∈ T <;> simp [Z, Finset.filter_singleton, h]
  rw [hsplit, Finset.card_union_of_disjoint hd, hE, hZ]

private theorem lower_inner_extra {n : Nat} {F M : Finset (Fin n × Fin n)} (hMF : M ⊆ F)
    (T : Finset (Bool × Fin n)) :
    (lowerInner F T).card = (lowerInner M T).card + (lowerInner F T \ M).card := by
  have hD : Disjoint (lowerInner M T) (lowerInner F T \ M) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    exact (Finset.mem_sdiff.mp he').2 (Finset.mem_filter.mp he).1
  have hU : lowerInner M T ∪ (lowerInner F T \ M) = lowerInner F T := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, lowerInner, Finset.mem_filter]
    constructor
    · rintro (⟨he, ht⟩ | ⟨he, _⟩)
      · exact ⟨hMF he, ht⟩
      · exact he
    · intro h
      by_cases he : e ∈ M
      · exact Or.inl ⟨he, h.2⟩
      · exact Or.inr ⟨h, he⟩
  rw [← Finset.card_union_of_disjoint hD, hU]

private theorem lower_slots {m n a : Nat} (U : Finset (Fin m)) (f : Fin m → Fin n)
    (T : Finset (Bool × Fin n)) (d : Bool) (ha : 0 < a)
    (hcap : ∀ r, (Finset.univ.filter (fun i => f i = r)).card ≤ a)
    (hT : ∀ i ∈ U, (d, f i) ∈ T) :
    (U.card + a - 1) / a ≤ (lowerSide T d).card := by
  apply ceil_le_of_le_mul ha
  refine (capacity_img U f a hcap).trans (Nat.mul_le_mul_right a ?_)
  apply Finset.card_le_card_of_injOn (fun r : Fin n => (d, r))
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨hT i hi, rfl⟩
  · intro r _ s _ h
    exact congrArg Prod.snd h

private theorem lower_card_three {α : Type} [DecidableEq α] {A B C T : Finset α}
    (ha : A ⊆ T) (hb : B ⊆ T) (hc : C ⊆ T)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    A.card + B.card + C.card ≤ T.card := by
  have h := Finset.card_le_card (Finset.union_subset (Finset.union_subset ha hb) hc)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
    Finset.card_union_of_disjoint hab] at h

-- Count matched cells for the board size, and disjoint families of background cells for its budget.
lemma lower_count (n m a b w : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hcap : ∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
      (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b)
    (ha : 0 < a) (hb : 0 < b) (hFw : F.card ≤ w)
    (hbranch :
      let V := Bool × Fin n
      let adj := fun (x y : V) =>
        (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
        (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)
      ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ M.card + 1 = n ∧
        (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card ∧
        let branch := fun T : Finset V =>
          T.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ T ↔ (true, e.2) ∈ T)) ∧
          ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
            (fun u v : V => u ∈ T ∧ v ∈ T ∧ adj u v) x y
        ∃ (side : Fin m → Bool) (P S : Finset V) (B : Fin m → Finset V),
          branch P ∧ branch S ∧ Disjoint P S ∧
          (∃ r : Fin n, r ∉ M.image Prod.fst ∧ (false, r) ∈ P) ∧
          (∃ c : Fin n, c ∉ M.image Prod.snd ∧ (true, c) ∈ S) ∧
          (∀ i, branch (B i) ∧ Disjoint P (B i) ∧ Disjoint S (B i)) ∧
          (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
          (∀ i, if side i = true then (false, (pos i).1) ∈ P ∧ (true, (pos i).2) ∈ B i
                else (false, (pos i).1) ∈ B i ∧ (true, (pos i).2) ∈ S) ∧
          (∀ i j, G.Adj i j → side i ≠ side j ∧
            ∃ x ∈ B i, ∃ y ∈ B j, adj x y)) :
    let edges := (Finset.univ.filter
      (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
    ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
      let l := (Finset.univ.filter (fun i => side i = true)).card
      let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
      m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w := by
  classical
  obtain ⟨M, hMF, hMcard, hMrow, hMcol, side, P, S, B, hP, hS, hPS,
    ⟨r, hrM, hrP⟩, ⟨c, hcM, hcS⟩, hB, hBB, hpos, hG⟩ := hbranch
  let E := Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let L := Finset.univ.filter (fun i => side i = true)
  let R := Finset.univ.filter (fun i => side i = false)
  let MP := lowerInner M P
  let MS := lowerInner M S
  let EP := lowerInner F P \ M
  let ES := lowerInner F S \ M
  have hrows : ∀ x, x ∉ M.image Prod.fst ↔ x = r :=
    lower_uncovered M _ r (by rw [Fintype.card_fin, hMrow, hMcard]) hrM
  have hcols : ∀ x, x ∉ M.image Prod.snd ↔ x = c :=
    lower_uncovered M _ c (by rw [Fintype.card_fin, hMcol, hMcard]) hcM
  have hfreeP : (true, c) ∉ P := fun hx => Finset.disjoint_left.mp hPS hx hcS
  have hfreeS : (false, r) ∉ S := fun hx => Finset.disjoint_left.mp hPS hrP hx
  have hcard (T : Finset (Bool × Fin n)) (hT : ∀ e ∈ M,
      (lowerEnd false e ∈ T ↔ lowerEnd true e ∈ T)) :
      (lowerSide T false).card = (lowerInner M T).card + (if (false, r) ∈ T then 1 else 0) ∧
      (lowerSide T true).card = (lowerInner M T).card + (if (true, c) ∈ T then 1 else 0) :=
    ⟨lower_side_card M T false r (Finset.card_image_iff.mp hMrow) hrows hT,
      lower_side_card M T true c (Finset.card_image_iff.mp hMcol) hcols hT⟩
  have hp := hcard P hP.2.1
  have hs := hcard S hS.2.1
  have hp₀ : (lowerSide P false).card = MP.card + 1 := by simpa only [ite_eq_left hrP] using hp.1
  have hp₁ : (lowerSide P true).card = MP.card := by simpa only [ite_eq_right hfreeP, Nat.add_zero] using hp.2
  have hs₀ : (lowerSide S false).card = MS.card := by simpa only [ite_eq_right hfreeS, Nat.add_zero] using hs.1
  have hs₁ : (lowerSide S true).card = MS.card + 1 := by simpa only [ite_eq_left hcS] using hs.2
  have hside (T : Finset (Bool × Fin n)) :
      (lowerSide T false).card + (lowerSide T true).card = T.card := by
    have he : ∀ d : Bool, (¬ d = false) ↔ d = true := by decide
    simpa only [lowerSide, he] using
      (Finset.card_filter_add_card_filter_not (s := T) (fun x => x.1 = false))
  have hEP : MP.card ≤ EP.card := by
    have h₁ := lower_connected_card F P hP.1 hP.2.2
    have h₂ : (lowerInner F P).card = MP.card + EP.card := lower_inner_extra hMF P
    have h₃ := hside P
    omega
  have hES : MS.card ≤ ES.card := by
    have h₁ := lower_connected_card F S hS.1 hS.2.2
    have h₂ : (lowerInner F S).card = MS.card + ES.card := lower_inner_extra hMF S
    have h₃ := hside S
    omega
  have hL : (L.card + a - 1) / a ≤ MP.card + 1 := by
    rw [← hp₀]
    apply lower_slots L (fun i => (pos i).1) P false ha (fun x => (hcap x).1)
    intro i hi
    have hh := hpos i
    rw [ite_eq_left (show side i = true from (Finset.mem_filter.mp hi).2)] at hh
    exact hh.1
  have hR : (R.card + b - 1) / b ≤ MS.card + 1 := by
    rw [← hs₁]
    apply lower_slots R (fun i => (pos i).2) S true hb (fun x => (hcap x).2)
    intro i hi
    have hi' : side i = false := (Finset.mem_filter.mp hi).2
    have hh := hpos i
    rw [ite_eq_right (show ¬ side i = true by simp [hi'])] at hh
    exact hh.2
  have hRcard : R.card = m - L.card := by
    have he : ∀ d : Bool, (¬ d = true) ↔ d = false := by decide
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => side i = true)
    simp only [he, Finset.card_univ, Fintype.card_fin] at h
    change L.card + R.card = m at h
    omega
  have hbDis {i j} {x : Bool × Fin n} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (hBB i j h) hi hj
  have heB (i : Fin m) : ∃ e ∈ M, lowerEnd false e ∈ B i ∧ lowerEnd true e ∈ B i := by
    obtain ⟨⟨d, z⟩, hv⟩ := (hB i).1.1
    cases d
    · have hz : z ∈ M.image Prod.fst := by
        by_contra h
        have hh : (false, r) ∈ B i := ((hrows z).mp h) ▸ hv
        exact Finset.disjoint_left.mp (hB i).2.1 hrP hh
      obtain ⟨e, he, hez⟩ := Finset.mem_image.mp hz
      have hl : lowerEnd false e ∈ B i := (Prod.ext rfl hez : lowerEnd false e = (false, z)) ▸ hv
      exact ⟨e, he, hl, ((hB i).1.2.1 e he).mp hl⟩
    · have hz : z ∈ M.image Prod.snd := by
        by_contra h
        have hh : (true, c) ∈ B i := ((hcols z).mp h) ▸ hv
        exact Finset.disjoint_left.mp (hB i).2.2 hcS hh
      obtain ⟨e, he, hez⟩ := Finset.mem_image.mp hz
      have hr : lowerEnd true e ∈ B i := (Prod.ext rfl hez : lowerEnd true e = (true, z)) ▸ hv
      exact ⟨e, he, ((hB i).1.2.1 e he).mpr hr, hr⟩
  choose matchB hmB hmBl hmBr using heB
  let MB := Finset.univ.image matchB
  have hMB : MB ⊆ M := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hmB i
  have hMBcard : MB.card = m := by
    have hinj : Function.Injective matchB := fun i j h =>
      hbDis (hmBl i) (by rw [h]; exact hmBl j)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hIntDis {T U : Finset (Bool × Fin n)} {D D' : Finset (Fin n × Fin n)}
      (h : Disjoint T U) : Disjoint (lowerInner D T) (lowerInner D' U) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    exact Finset.disjoint_left.mp h (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he').2.1
  have hIntMB {T : Finset (Bool × Fin n)} (hT : ∀ i, Disjoint T (B i)) :
      Disjoint (lowerInner M T) MB := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hmb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmb
    exact Finset.disjoint_left.mp (hT i) (Finset.mem_filter.mp he).2.1 (hmBl i)
  have hMsum : MP.card + MS.card + MB.card ≤ M.card :=
    lower_card_three (Finset.filter_subset _ _) (Finset.filter_subset _ _) hMB
      (hIntDis hPS) (hIntMB (fun i => (hB i).2.1)) (hIntMB (fun i => (hB i).2.2))
  have hCross (p : E) : ∃ e ∈ F,
      (lowerEnd false e ∈ B p.val.1 ∧ lowerEnd true e ∈ B p.val.2) ∨
      (lowerEnd false e ∈ B p.val.2 ∧ lowerEnd true e ∈ B p.val.1) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := (hG _ _ (Finset.mem_filter.mp p.property).2.2).2
    obtain ⟨e, he, hh⟩ := lower_adj_cell hxy
    rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨e, he, Or.inl ⟨h₁ ▸ hx, h₂ ▸ hy⟩⟩
    · exact ⟨e, he, Or.inr ⟨h₁ ▸ hy, h₂ ▸ hx⟩⟩
  choose cross hcF hcB using hCross
  let C := E.attach.image cross
  have hClt (p : E) : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2.1
  have hCcard : C.card = E.card := by
    have hinj : Function.Injective cross := by
      intro p q h
      have hpq := hcB p
      have hqp := hcB q
      rw [← h] at hqp
      apply Subtype.ext
      rcases hpq with ⟨hp₀, hp₁⟩ | ⟨hp₀, hp₁⟩ <;>
        rcases hqp with ⟨hq₀, hq₁⟩ | ⟨hq₀, hq₁⟩
      · exact Prod.ext (hbDis hp₀ hq₀) (hbDis hp₁ hq₁)
      · have h₀ := hbDis hp₀ hq₀
        have h₁ := hbDis hp₁ hq₁
        exact (lt_asymm (hClt p) (by simpa only [← h₀, ← h₁] using hClt q)).elim
      · have h₀ := hbDis hp₀ hq₀
        have h₁ := hbDis hp₁ hq₁
        exact (lt_asymm (hClt p) (by simpa only [← h₀, ← h₁] using hClt q)).elim
      · exact Prod.ext (hbDis hp₁ hq₁) (hbDis hp₀ hq₀)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hCF : C ⊆ F := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact hcF p
  have hMC : Disjoint M C := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hce
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hce
    rcases hcB p with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact (ne_of_lt (hClt p)) (hbDis (((hB p.val.1).1.2.1 _ he).mp h₀) h₁)
    · exact (ne_of_gt (hClt p)) (hbDis (((hB p.val.2).1.2.1 _ he).mp h₀) h₁)
  have hIC {T : Finset (Bool × Fin n)} (hT : ∀ i, Disjoint T (B i)) :
      Disjoint (lowerInner F T) C := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hce
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hce
    rcases hcB p with ⟨h₀, _⟩ | ⟨h₀, _⟩
    · exact Finset.disjoint_left.mp (hT p.val.1) (Finset.mem_filter.mp he).2.1 h₀
    · exact Finset.disjoint_left.mp (hT p.val.2) (Finset.mem_filter.mp he).2.1 h₀
  have hdP : Disjoint M EP := Finset.disjoint_left.mpr fun _ he hp' => (Finset.mem_sdiff.mp hp').2 he
  have hdS : Disjoint M ES := Finset.disjoint_left.mpr fun _ he hs' => (Finset.mem_sdiff.mp hs').2 he
  have hFsum : M.card + EP.card + ES.card + C.card ≤ F.card := by
    have h := lower_card_three (A := M ∪ EP) (B := ES) (C := C)
      (Finset.union_subset hMF (fun _ he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1))
      (fun _ he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1) hCF
      (Finset.disjoint_union_left.mpr ⟨hdS, (hIntDis (D := F) (D' := F) hPS).mono
        Finset.sdiff_subset Finset.sdiff_subset⟩)
      (Finset.disjoint_union_left.mpr ⟨hMC, (hIC (fun i => (hB i).2.1)).mono_left Finset.sdiff_subset⟩)
      ((hIC (fun i => (hB i).2.2)).mono_left Finset.sdiff_subset)
    rwa [Finset.card_union_of_disjoint hdP] at h
  refine ⟨side, fun i j h => (hG i j h).1, ?_⟩
  change m + 1 + ((L.card + a - 1) / a + (m - L.card + b - 1) / b - 2) ≤ n ∧
    n - 1 + E.card + ((L.card + a - 1) / a + (m - L.card + b - 1) / b - 2) ≤ w
  rw [← hRcard]
  omega


noncomputable section UpperConstruction
open Classical

private abbrev UpV (m p q k : Nat) := Option (Fin m ⊕ (Fin p ⊕ (Fin q ⊕ Fin k)))
private abbrev upCore {m p q k : Nat} (i : Fin m) : UpV m p q k := some (.inl i)
private abbrev upFirst {m p q k : Nat} (z : Option (Fin p)) : UpV m p q k :=
  z.map (fun u => .inr (.inl u))
private abbrev upLast {m p q k : Nat} (z : Option (Fin q)) : UpV m p q k :=
  z.map (fun u => .inr (.inr (.inl u)))
private abbrev UpSide {m : Nat} (s : Fin m → Bool) (c : Bool) := {i // s i = c}

private theorem upFalse {t : Bool} (h : t ≠ true) : t = false := by
  cases t <;> simp_all

private theorem upFirst_injective {m p q k : Nat} :
    Function.Injective (upFirst (m := m) (p := p) (q := q) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [upFirst]

private theorem upLast_injective {m p q k : Nat} :
    Function.Injective (upLast (m := m) (p := p) (q := q) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [upLast]

private theorem upFirst_ne_core {m p q k : Nat} (z : Option (Fin p)) (i : Fin m) :
    upFirst (q := q) (k := k) z ≠ upCore i := by
  cases z <;> simp [upFirst, upCore]

private theorem upLast_ne_core {m p q k : Nat} (z : Option (Fin q)) (i : Fin m) :
    upLast (p := p) (k := k) z ≠ upCore i := by
  cases z <;> simp [upLast, upCore]

private def upPos {m p q k : Nat} {s : Fin m → Bool}
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q))
    (i : Fin m) : UpV m p q k × UpV m p q k :=
  if h : s i = true then (upFirst (f ⟨i, h⟩), upCore i)
  else (upCore i, upLast (g ⟨i, upFalse h⟩))

private theorem upPos_true {m p q k : Nat} {s : Fin m → Bool}
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q))
    {i : Fin m} (hi : s i = true) :
    upPos (k := k) f g i = (upFirst (f ⟨i, hi⟩), upCore i) := by
  simp [upPos, hi]

private theorem upPos_false {m p q k : Nat} {s : Fin m → Bool}
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q))
    {i : Fin m} (hi : s i = false) :
    upPos (k := k) f g i = (upCore i, upLast (g ⟨i, hi⟩)) := by
  simp [upPos, hi]

private theorem upPos_injective {m p q k : Nat} {s : Fin m → Bool}
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q)) :
    Function.Injective (upPos (k := k) f g) := by
  intro i j h
  cases hi : s i <;> cases hj : s j
  · rw [upPos_false f g hi, upPos_false f g hj] at h
    simpa [upCore] using congrArg Prod.fst h
  · rw [upPos_false f g hi, upPos_true f g hj] at h
    exact (upFirst_ne_core _ _ (congrArg Prod.fst h).symm).elim
  · rw [upPos_true f g hi, upPos_false f g hj] at h
    exact (upFirst_ne_core _ _ (congrArg Prod.fst h)).elim
  · rw [upPos_true f g hi, upPos_true f g hj] at h
    simpa [upCore] using congrArg Prod.snd h

private def upBg {m p q k : Nat} (G : SimpleGraph (Fin m)) (s : Fin m → Bool)
    (x y : UpV m p q k) : Prop :=
  (x ≠ none ∧ y = x) ∨
  (∃ u : Fin p, x = none ∧ y = upFirst (some u)) ∨
  (∃ v : Fin q, x = upLast (some v) ∧ y = none) ∨
  (∃ i j, s i = true ∧ s j = false ∧ G.Adj i j ∧ x = upCore i ∧ y = upCore j)

private theorem upPos_not_bg {m p q k : Nat} {s : Fin m → Bool}
    (G : SimpleGraph (Fin m))
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q))
    (i : Fin m) : ¬ upBg G s (upPos (k := k) f g i).1 (upPos f g i).2 := by
  cases hi : s i
  · rw [upPos_false f g hi]
    cases g ⟨i, hi⟩ <;> simp [upBg, upCore, upFirst, upLast]
  · rw [upPos_true f g hi]
    cases f ⟨i, hi⟩ <;> simp [upBg, upCore, upFirst, upLast]

private def upEdges {m : Nat} (G : SimpleGraph (Fin m)) : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

private theorem upBg_card {m p q k : Nat} (G : SimpleGraph (Fin m)) (s : Fin m → Bool) :
    ((Finset.univ : Finset (UpV m p q k × UpV m p q k)).filter
      (fun z => upBg G s z.1 z.2)).card ≤
        Fintype.card (UpV m p q k) - 1 + (upEdges G).card + (p + q) := by
  let U := UpV m p q k
  let D : Finset (U × U) := ((Finset.univ : Finset U).erase none).image (fun x => (x,x))
  let A : Finset (U × U) := (Finset.univ : Finset (Fin p)).image
    (fun u => (none, upFirst (some u)))
  let B : Finset (U × U) := (Finset.univ : Finset (Fin q)).image
    (fun v => (upLast (some v), none))
  let eMap : Fin m × Fin m → U × U := fun e =>
    if s e.1 = true then (upCore e.1, upCore e.2) else (upCore e.2, upCore e.1)
  let C := (upEdges G).image eMap
  have hcover : (Finset.univ.filter (fun z : U × U => upBg G s z.1 z.2)) ⊆ D ∪ A ∪ B ∪ C := by
    rintro ⟨x,y⟩ hxy
    have h : upBg G s x y := (Finset.mem_filter.mp hxy).2
    rcases h with ⟨hx, hy⟩ | ⟨u,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ | ⟨i,j,hi,hj,hij,rfl,rfl⟩
    · subst y
      have h : (x,x) ∈ D := Finset.mem_image.mpr ⟨x, by simp [hx], rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · have h : (none,upFirst (some u)) ∈ A := Finset.mem_image.mpr ⟨u, by simp, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · have h : (upLast (some v),none) ∈ B := Finset.mem_image.mpr ⟨v, by simp, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      rcases lt_or_gt_of_ne (G.ne_of_adj hij) with h | h
      · exact ⟨(i,j), by simp [upEdges,h,hij], by simp [eMap,hi]⟩
      · exact ⟨(j,i), by simp [upEdges,h,hij.symm], by simp [eMap,hj]⟩
  have hD : D.card ≤ Fintype.card U - 1 := by
    calc
      D.card ≤ ((Finset.univ : Finset U).erase none).card := Finset.card_image_le
      _ = Fintype.card U - 1 := Finset.card_erase_of_mem (Finset.mem_univ _)
  have hA : A.card ≤ p := by
    simpa [A] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin p)))
      (f := fun u => ((none : U), upFirst (some u))))
  have hB : B.card ≤ q := by
    simpa [B] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin q)))
      (f := fun v => (upLast (some v), (none : U))))
  have hC : C.card ≤ (upEdges G).card := Finset.card_image_le
  have h₂ := Finset.card_union_le (D ∪ A ∪ B) C
  have h₃ := Finset.card_union_le (D ∪ A) B
  have h₄ := Finset.card_union_le D A
  refine (Finset.card_le_card hcover).trans ?_
  change (D ∪ A ∪ B ∪ C).card ≤ Fintype.card U - 1 + (upEdges G).card + (p + q)
  omega

private def upLive {m p q k : Nat} (G : SimpleGraph (Fin m)) {s : Fin m → Bool}
    (f : UpSide s true → Option (Fin p)) (g : UpSide s false → Option (Fin q))
    (X : Finset (Fin m)) (x y : UpV m p q k) : Prop :=
  upBg G s x y ∨ ∃ i ∈ X, upPos f g i = (x,y)

private theorem up_first_step {m p q k : Nat} {G : SimpleGraph (Fin m)} {s : Fin m → Bool}
    {f : UpSide s true → Option (Fin p)} {g : UpSide s false → Option (Fin q)}
    {X : Finset (Fin m)} {u : Option (Fin p)} {y : UpV m p q k}
    (h : upLive G f g X (upFirst u) y) :
    y = upFirst u ∨ (u = none ∧ ∃ z : Fin p, y = upFirst (some z)) ∨
      ∃ i ∈ X, s i = true ∧ y = upCore i := by
  rcases h with hb | ⟨i, hiX, hi⟩
  · rcases hb with ⟨_, he⟩ | ⟨z, hx, hy⟩ | ⟨v,he,_⟩ | ⟨i,j,_,_,_,he,_⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl ⟨upFirst_injective hx, z, hy⟩)
    · cases u <;> simp [upFirst, upLast] at he
    · exact (upFirst_ne_core u i he).elim
  · cases hs : s i
    · rw [upPos_false f g hs] at hi
      exact (upFirst_ne_core u i (congrArg Prod.fst hi).symm).elim
    · rw [upPos_true f g hs] at hi
      exact Or.inr (Or.inr ⟨i, hiX, hs, (congrArg Prod.snd hi).symm⟩)

private theorem up_core_step {m p q k : Nat} {G : SimpleGraph (Fin m)} {s : Fin m → Bool}
    {f : UpSide s true → Option (Fin p)} {g : UpSide s false → Option (Fin q)}
    {X : Finset (Fin m)} {i : Fin m} {y : UpV m p q k}
    (h : upLive G f g X (upCore i) y) :
    y = upCore i ∨ (∃ j, s i = true ∧ s j = false ∧ G.Adj i j ∧ y = upCore j) ∨
      (i ∈ X ∧ s i = false) := by
  rcases h with hb | ⟨j,hjX,hj⟩
  · rcases hb with ⟨_,he⟩ | ⟨u,he,_⟩ | ⟨v,he,_⟩ | ⟨i',j,hi,hj,hadj,hx,hy⟩
    · exact Or.inl he
    · simp [upCore] at he
    · exact (upLast_ne_core (some v) i he.symm).elim
    · have h' : i = i' := by simpa [upCore] using hx
      subst i'
      exact Or.inr (Or.inl ⟨j,hi,hj,hadj,hy⟩)
  · cases hs : s j
    · rw [upPos_false f g hs] at hj
      have h' : j = i := by simpa [upCore] using congrArg Prod.fst hj
      subst j
      exact Or.inr (Or.inr ⟨hjX,hs⟩)
    · rw [upPos_true f g hs] at hj
      exact (upFirst_ne_core _ _ (congrArg Prod.fst hj)).elim

private theorem up_perm_edge {m p q k : Nat} {G : SimpleGraph (Fin m)} {s : Fin m → Bool}
    {f : UpSide s true → Option (Fin p)} {g : UpSide s false → Option (Fin q)}
    {X : Finset (Fin m)} (σ : Equiv.Perm (UpV m p q k))
    (hσ : ∀ x, upLive G f g X x (σ x)) : ∃ i ∈ X, ∃ j ∈ X, G.Adj i j := by
  have hr : σ none ≠ none := by
    intro he
    have h := hσ none
    rw [he] at h
    rcases h with hb | ⟨i,_,hi⟩
    · simp [upBg,upFirst,upLast,upCore] at hb
    · cases hs : s i
      · rw [upPos_false f g hs] at hi
        simpa [upCore] using congrArg Prod.fst hi
      · rw [upPos_true f g hs] at hi
        simpa [upCore] using congrArg Prod.snd hi
  have hentry : ∃ i ∈ X, s i = true ∧ ∃ x : UpV m p q k, x ≠ upCore i ∧ σ x = upCore i := by
    have h := up_first_step (u := none) (hσ none)
    rcases h with he | ⟨_,z,hz⟩ | ⟨i,hi,hs,he⟩
    · exact (hr he).elim
    · have hne : σ (upFirst (some z)) ≠ upFirst (some z) := by
        intro he
        have hx : (none : UpV m p q k) = upFirst (some z) := σ.injective (hz.trans he.symm)
        simp [upFirst] at hx
      rcases up_first_step (hσ (upFirst (some z))) with he | ⟨he,_,_⟩ | ⟨i,hi,hs,he⟩
      · exact (hne he).elim
      · cases he
      · exact ⟨i,hi,hs,upFirst (some z),upFirst_ne_core _ _,he⟩
    · exact ⟨i,hi,hs,none,upFirst_ne_core none i,he⟩
  obtain ⟨i,hiX,hi,x,hxi,hpx⟩ := hentry
  rcases up_core_step (hσ (upCore i)) with he | ⟨j,_,hj,hij,hpij⟩ | ⟨_,he⟩
  · exact (hxi (σ.injective (hpx.trans he.symm))).elim
  · rcases up_core_step (hσ (upCore j)) with he | ⟨j',he,_,_,_⟩ | ⟨hjX,_⟩
    · have he' : upCore (p := p) (q := q) (k := k) i = upCore j :=
        σ.injective (hpij.trans he.symm)
      exact (G.ne_of_adj hij (by simpa [upCore] using he')).elim
    · exact (by simp [hj] at he)
    · exact ⟨i,hiX,j,hjX,hij⟩
  · exact (by simp [hi] at he)

private def upPath {α : Type*} (R : α → α → Prop) (root : α) : α → List α → Prop
  | x, [] => R x root
  | x, y :: ys => R x y ∧ upPath R root y ys

private theorem upPath_steps {α : Type*} {R : α → α → Prop} {root x : α} {xs : List α}
    (he : upPath R root x xs) (i : Nat) (hi : i < (x :: xs).length) :
    R (x :: xs)[i] (if h : i + 1 < (x :: xs).length then (x :: xs)[i + 1] else root) := by
  induction xs generalizing x i with
  | nil =>
    have h0 : i = 0 := by simp at hi; omega
    subst i
    simpa [upPath] using he
  | cons y ys ih =>
    cases i with
    | zero => simpa using he.1
    | succ i =>
      have hi' : i < (y :: ys).length := by simpa using hi
      simpa [List.getElem_cons_succ] using ih he.2 i hi'

private theorem upPath_perm {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {root : α} {xs : List α} (hn : (root :: xs).Nodup) (he : upPath R root root xs)
    (hd : ∀ x, x ≠ root → R x x) : ∃ σ : Equiv.Perm α, ∀ x, R x (σ x) := by
  refine ⟨(root :: xs).formPerm, ?_⟩
  intro x
  by_cases hx : x ∈ root :: xs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.formPerm_apply_getElem _ hn]
    have h := upPath_steps he i hi
    by_cases hh : i + 1 < (root :: xs).length
    · simpa only [dite_eq_left hh, Nat.mod_eq_of_lt hh] using h
    · have hlen : i + 1 = (root :: xs).length := by omega
      have hmod : (i + 1) % (root :: xs).length = 0 := by rw [hlen, Nat.mod_self]
      simpa only [dite_eq_right hh, hmod, List.getElem_cons_zero] using h
  · rw [List.formPerm_apply_of_notMem hx]
    exact hd x (fun h => hx (by simp [h]))

private theorem up_edge_perm {m p q k : Nat} {G : SimpleGraph (Fin m)} {s : Fin m → Bool}
    {f : UpSide s true → Option (Fin p)} {g : UpSide s false → Option (Fin q)}
    {X : Finset (Fin m)} {i j : Fin m} (hi : s i = true) (hj : s j = false)
    (hiX : i ∈ X) (hjX : j ∈ X) (hij : G.Adj i j) :
    ∃ σ : Equiv.Perm (UpV m p q k), ∀ x, upLive G f g X x (σ x) := by
  let R : UpV m p q k → UpV m p q k → Prop := upLive G f g X
  have henter : R (upFirst (f ⟨i,hi⟩)) (upCore i) :=
    Or.inr ⟨i,hiX,upPos_true f g hi⟩
  have hexit : R (upCore j) (upLast (g ⟨j,hj⟩)) :=
    Or.inr ⟨j,hjX,upPos_false f g hj⟩
  have hcross : R (upCore i) (upCore j) :=
    Or.inl (Or.inr (Or.inr (Or.inr ⟨i,j,hi,hj,hij,rfl,rfl⟩)))
  have hstart (u : Fin p) : R none (upFirst (some u)) :=
    Or.inl (Or.inr (Or.inl ⟨u,rfl,rfl⟩))
  have hfinish (v : Fin q) : R (upLast (some v)) none :=
    Or.inl (Or.inr (Or.inr (Or.inl ⟨v,rfl,rfl⟩)))
  have hd (x : UpV m p q k) (hx : x ≠ none) : R x x := Or.inl (Or.inl ⟨hx,rfl⟩)
  have hne := G.ne_of_adj hij
  cases hu : f ⟨i,hi⟩ <;> cases hv : g ⟨j,hj⟩ <;> rw [hu] at henter <;> rw [hv] at hexit
  · exact upPath_perm (xs := [upCore i, upCore j])
      (by simp [upCore,hne]) ⟨henter,hcross,hexit⟩ hd
  · rename_i v
    exact upPath_perm (xs := [upCore i, upCore j, upLast (some v)])
      (by simp [upCore,upLast,hne]) ⟨henter,hcross,hexit,hfinish v⟩ hd
  · rename_i u
    exact upPath_perm (xs := [upFirst (some u), upCore i, upCore j])
      (by simp [upCore,upFirst,hne]) ⟨hstart u,henter,hcross,hexit⟩ hd
  · rename_i u v
    exact upPath_perm (xs := [upFirst (some u), upCore i, upCore j, upLast (some v)])
      (by simp [upCore,upFirst,upLast,hne]) ⟨hstart u,henter,hcross,hexit,hfinish v⟩ hd

private theorem up_div_lt_ceil {i x a : Nat} (ha : 0 < a) (hi : i < x) :
    i / a < (x + a - 1) / a := by
  rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm]
  have hm := Nat.mod_add_div (x + a - 1) a
  have hr := Nat.mod_lt (x + a - 1) ha
  omega

private theorem up_div_fiber {x a : Nat} (ha : 0 < a) (c : Nat) :
    ((Finset.univ : Finset (Fin x)).filter (fun i => i.val / a = c)).card ≤ a := by
  let ψ (i : Fin x) : Fin a := ⟨i.val % a, Nat.mod_lt _ ha⟩
  suffices h : _ ≤ (Finset.univ : Finset (Fin a)).card from by simpa using h
  apply Finset.card_le_card_of_injOn ψ
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hv : i.val % a = j.val % a := congrArg Fin.val he
    have h₁ := Nat.mod_add_div i.val a
    have h₂ := Nat.mod_add_div j.val a
    rw [hi'] at h₁
    rw [hj'] at h₂
    exact Fin.ext (by omega)

private def upBucket {x a p : Nat} (ha : 0 < a) (hp : (x + a - 1) / a = p + 1)
    (t : Fin x) : Option (Fin p) :=
  if h : t.val / a = 0 then none
  else some ⟨t.val / a - 1, by
    have hh := up_div_lt_ceil ha t.isLt
    rw [hp] at hh
    generalize t.val / a = z at h hh ⊢
    omega⟩

private theorem upBucket_val {x a p : Nat} (ha : 0 < a) (hp : (x + a - 1) / a = p + 1)
    (t : Fin x) : (upBucket ha hp t).elim 0 (fun u => u.val + 1) = t.val / a := by
  by_cases h : t.val / a = 0
  · simp [upBucket, h]
  · have hs : t.val / a - 1 + 1 = t.val / a := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
    simp only [upBucket, dite_eq_right h, Option.elim_some, hs]

private theorem upBucket_eq {x a p : Nat} {ha : 0 < a} {hp : (x + a - 1) / a = p + 1}
    {u v : Fin x} (h : upBucket ha hp u = upBucket ha hp v) : u.val / a = v.val / a := by
  simpa only [upBucket_val] using congrArg (fun z : Option (Fin p) => z.elim 0 (fun t => t.val + 1)) h

private theorem up_coord_fiber {α β : Type*} [Fintype α] [DecidableEq β] {x a : Nat} (ha : 0 < a)
    (S : α → Prop) (e : {i // S i} ≃ Fin x) (coord : α → β) (r : β)
    (hsame : ∀ i j, coord i = coord j → (S i ↔ S j))
    (hgroup : ∀ i j : {i // S i}, coord i = coord j → (e i).val / a = (e j).val / a)
    (hother : ∀ i j, ¬ S i → ¬ S j → coord i = coord j → i = j) :
    (Finset.univ.filter (fun i => coord i = r)).card ≤ a := by
  let D : Finset α := Finset.univ.filter (fun i => coord i = r)
  change D.card ≤ a
  rcases D.eq_empty_or_nonempty with hD | ⟨i₀,hi₀⟩
  · simp [hD]
  have hcoord (i : α) (hi : i ∈ D) : coord i = coord i₀ :=
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi₀).2.symm
  by_cases hp : S i₀
  · have hs (i : D) : S i.val := (hsame _ _ (hcoord _ i.property)).mpr hp
    let E := (Finset.univ : Finset (Fin x)).filter (fun i => i.val / a = (e ⟨i₀,hp⟩).val / a)
    let ψ (i : D) : E := ⟨e ⟨i.val,hs i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgroup _ _ (hcoord _ i.property)⟩⟩
    apply (Finset.card_le_card_of_injective (f := ψ) ?_).trans (up_div_fiber ha _)
    intro i j h
    have he : (⟨i.val,hs i⟩ : {i // S i}) = ⟨j.val,hs j⟩ :=
      e.injective (congrArg (fun z : E => z.val) h)
    exact Subtype.ext (congrArg (fun z : {i // S i} => z.val) he)
  · have hsub : D ⊆ {i₀} := by
      intro i hi
      apply Finset.mem_singleton.mpr
      exact hother _ _ (fun h => hp ((hsame _ _ (hcoord _ hi)).mp h)) hp (hcoord _ hi)
    exact (Finset.card_le_card hsub).trans (by simpa using Nat.succ_le_of_lt ha)

set_option maxHeartbeats 1000000 in
theorem upper_construct {m n a b w : Nat} (G : SimpleGraph (Fin m))
    (side : Fin m → Bool)
    (hside : ∀ i j, G.Adj i j → side i ≠ side j)
    (ht : ∃ i, side i = true) (hf : ∃ i, side i = false) (ha : 0 < a) (hb : 0 < b)
    (hn : let l := (Finset.univ.filter (fun i => side i = true)).card
          let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
          m + 1 + h ≤ n)
    (hw : let l := (Finset.univ.filter (fun i => side i = true)).card
          let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
          n - 1 + (Finset.univ.filter
            (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card + h ≤ w) :
    ∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
      Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
      (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
        (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
         ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
  let T : Finset (Fin m) := Finset.univ.filter (fun i => side i = true)
  let S : Finset (Fin m) := Finset.univ.filter (fun i => side i = false)
  let l := T.card
  let r := S.card
  have hcT : Fintype.card (UpSide side true) = l := by simp [l,T,UpSide,Fintype.card_subtype]
  have hcS : Fintype.card (UpSide side false) = r := by simp [r,S,UpSide,Fintype.card_subtype]
  have hdis : Disjoint T S := Finset.disjoint_left.mpr (by
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    simp [h₁] at h₂)
  have hUnion : T ∪ S = Finset.univ := by
    ext i
    cases h : side i <;> simp [T,S,h]
  have hr : r = m - l := by
    have h := Finset.card_union_of_disjoint hdis
    rw [hUnion] at h
    simp at h
    change m = l + r at h
    omega
  have hl₀ : 0 < l := by
    obtain ⟨i,hi⟩ := ht
    exact Finset.card_pos.mpr ⟨i,by simp [T,hi]⟩
  have hr₀ : 0 < r := by
    obtain ⟨i,hi⟩ := hf
    exact Finset.card_pos.mpr ⟨i,by simp [S,hi]⟩
  let p := (l + a - 1) / a - 1
  let q := (r + b - 1) / b - 1
  have hp : (l + a - 1) / a = p + 1 := by
    have h := up_div_lt_ceil ha hl₀
    simp only [Nat.zero_div] at h
    omega
  have hq : (r + b - 1) / b = q + 1 := by
    have h := up_div_lt_ceil hb hr₀
    simp only [Nat.zero_div] at h
    omega
  have hn' : m + 1 + (p + q) ≤ n := by
    change m + 1 + ((l + a - 1) / a + (m - l + b - 1) / b - 2) ≤ n at hn
    rw [← hr, hp, hq] at hn
    omega
  have hw' : n - 1 + (upEdges G).card + (p + q) ≤ w := by
    change n - 1 + (upEdges G).card + ((l + a - 1) / a + (m - l + b - 1) / b - 2) ≤ w at hw
    rw [← hr, hp, hq] at hw
    omega
  let k := n - (m + 1 + (p + q))
  let U := UpV m p q k
  have hcU : Fintype.card U = n := by
    simp [U,UpV]
    omega
  let ef : UpSide side true ≃ Fin l := Fintype.equivOfCardEq (hcT.trans (Fintype.card_fin l).symm)
  let eg : UpSide side false ≃ Fin r := Fintype.equivOfCardEq (hcS.trans (Fintype.card_fin r).symm)
  let f (i : UpSide side true) : Option (Fin p) := upBucket ha hp (ef i)
  let g (i : UpSide side false) : Option (Fin q) := upBucket hb hq (eg i)
  let uPos : Fin m → U × U := upPos f g
  let e : U ≃ Fin n := Fintype.equivOfCardEq (hcU.trans (Fintype.card_fin n).symm)
  let B : Finset (U × U) := Finset.univ.filter (fun z => upBg G side z.1 z.2)
  let E := (e.prodCongr e).toEmbedding
  let pos (i : Fin m) : Fin n × Fin n := E (uPos i)
  let F := B.map E
  have hF (x y : U) : (e x,e y) ∈ F ↔ upBg G side x y := by
    change E (x,y) ∈ B.map E ↔ _
    simp [B]
  have hX (X : Finset (Fin m)) (x y : U) :
      (e x,e y) ∈ X.image pos ↔ ∃ i ∈ X, uPos i = (x,y) := by
    change E (x,y) ∈ X.image (fun i => E (uPos i)) ↔ _
    simp
  have hLive (X : Finset (Fin m)) (x y : U) :
      (e x,e y) ∈ F ∪ X.image pos ↔ upLive G f g X x y := by
    rw [Finset.mem_union, hF, hX]
    rfl
  refine ⟨pos,F,fun _ _ h => upPos_injective f g (E.injective h),?_,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro z hz hpos
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hpos
    exact upPos_not_bg G f g i ((hF (uPos i).1 (uPos i).2).mp hz)
  · have hh := upBg_card (p := p) (q := q) (k := k) G side
    change B.card ≤ Fintype.card U - 1 + (upEdges G).card + (p + q) at hh
    rw [hcU] at hh
    exact (Finset.card_map E).le.trans (hh.trans hw')
  · intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    have row : (Finset.univ.filter (fun i => (uPos i).1 = z)).card ≤ a := by
      refine up_coord_fiber ha (fun i => side i = true) ef (fun i => (uPos i).1) z ?_ ?_ ?_
      · intro i j h
        change (upPos (k := k) f g i).1 = (upPos f g j).1 at h
        cases hi : side i <;> cases hj : side j <;> simp [*]
        · rw [upPos_false f g hi,upPos_true f g hj] at h
          exact upFirst_ne_core _ _ h.symm
        · rw [upPos_true f g hi,upPos_false f g hj] at h
          exact upFirst_ne_core _ _ h
      · intro ⟨i,hi⟩ ⟨j,hj⟩ h
        change (upPos (k := k) f g i).1 = (upPos f g j).1 at h
        rw [upPos_true f g hi,upPos_true f g hj] at h
        exact upBucket_eq (upFirst_injective h)
      · intro i j hi hj h
        change (upPos (k := k) f g i).1 = (upPos f g j).1 at h
        rw [upPos_false f g (upFalse hi),upPos_false f g (upFalse hj)] at h
        simpa [upCore] using h
    have col : (Finset.univ.filter (fun i => (uPos i).2 = z)).card ≤ b := by
      refine up_coord_fiber hb (fun i => side i = false) eg (fun i => (uPos i).2) z ?_ ?_ ?_
      · intro i j h
        change (upPos (k := k) f g i).2 = (upPos f g j).2 at h
        cases hi : side i <;> cases hj : side j <;> simp [*]
        · rw [upPos_false f g hi,upPos_true f g hj] at h
          exact upLast_ne_core _ _ h
        · rw [upPos_true f g hi,upPos_false f g hj] at h
          exact upLast_ne_core _ _ h.symm
      · intro ⟨i,hi⟩ ⟨j,hj⟩ h
        change (upPos (k := k) f g i).2 = (upPos f g j).2 at h
        rw [upPos_false f g hi,upPos_false f g hj] at h
        exact upBucket_eq (upLast_injective h)
      · intro i j hi hj h
        have hi' : side i = true := by cases h' : side i <;> simp_all
        have hj' : side j = true := by cases h' : side j <;> simp_all
        change (upPos (k := k) f g i).2 = (upPos f g j).2 at h
        rw [upPos_true f g hi',upPos_true f g hj'] at h
        simpa [upCore] using h
    constructor
    · simpa [pos,E,Equiv.prodCongr] using row
    · simpa [pos,E,Equiv.prodCongr] using col
  · intro X
    constructor
    · rintro ⟨σ,hσ⟩
      let τ := (e.trans σ).trans e.symm
      have htσ (x : U) : upLive G f g X x (τ x) := by
        apply (hLive X x (τ x)).mp
        simpa [τ] using hσ (e x)
      exact up_perm_edge τ htσ
    · rintro ⟨i,hi,j,hj,hij⟩
      have hex : ∃ τ : Equiv.Perm U, ∀ x, upLive G f g X x (τ x) := by
        have hne := hside i j hij
        cases hsi : side i
        · have hsj : side j = true := by cases hsj : side j <;> simp_all
          exact up_edge_perm hsj hsi hj hi hij.symm
        · have hsj : side j = false := upFalse (fun h => hne (hsi.trans h.symm))
          exact up_edge_perm hsi hsj hi hj hij
      obtain ⟨τ,htτ⟩ := hex
      refine ⟨(e.symm.trans τ).trans e, ?_⟩
      intro z
      obtain ⟨z,rfl⟩ := e.surjective z
      simpa using (hLive X z (τ z)).mpr (htτ z)

end UpperConstruction

end PEqualNP.Outside.L_pcx_550_aux

open PEqualNP.Outside.L_pcx_550_aux

theorem PEqualNP.Outside.L_pcx_550 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (m n a b w : Nat) (G : SimpleGraph (Fin m)), 6 < m → 0 < a → 0 < b →
      (∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) →
      (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
      (∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) →
      let edges := (Finset.univ.filter
        (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
      (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
        (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
          (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
        ∀ X : Finset (Fin m),
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) ↔
        ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
          let l := (Finset.univ.filter (fun i => side i = true)).card
          let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
          m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m n a b w G hm ha hb hdeg htri hc4 edges
  constructor
  · rintro ⟨pos, F, hpos, hdisj, hF, hcap, hchar⟩
    have hminor := @main_std m n G (fun _ _ => Classical.propDecidable _) hm
      (fun i => by convert hdeg i) htri (fun i j hij => by convert hc4 i j hij)
      pos F hpos (by convert hdisj) (fun X _ => by convert hchar X)
    dsimp only [edges]
    convert (@lower_count n m a b w G (fun _ _ => Classical.propDecidable _) pos F
      ?_ ha hb hF hminor) using 1
    · congr!
    · intro r
      convert hcap r using 1 <;> congr!
  · rintro ⟨side, hside, hn, hw⟩
    obtain ⟨ht, hf⟩ := @sides_nonempty m G (fun _ _ => Classical.propDecidable _)
      ((Nat.zero_lt_succ 5).trans hm) (fun i => by convert hdeg i) side hside
    have hw' := hw
    dsimp only [edges] at hw'
    convert (upper_construct (n := n) (w := w) G side hside ht hf ha hb ?_ ?_) using 1
    · congr!
    · convert hn using 1 <;> congr!
    · convert hw' using 1 <;> congr!
