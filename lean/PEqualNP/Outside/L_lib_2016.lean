import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2016 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 0 < k →
  let W := Fin k → Bool
  let Mask := Finset (Fin k × Bool)
  let pins := fun (w : W) (p : Mask) => ∀ f ∈ p, w f.1 = f.2
  let inside := fun (w : W) (S : Mask) => ∀ i, (i,w i) ∈ S
  let accept := fun (S T : Mask) => ∃ w, inside w S ∧ inside w T
  ∀ P : Finset Mask, (∀ p ∈ P, ∃ w : W, pins w p) →
    let pay := fun (w : W) (i : Fin k) =>
      (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)).card
    let replies := fun (S : Mask) => P.filter (fun p => ∃ w, inside w S ∧ pins w p)
    ∀ loss gain : Nat,
      let margin := ∀ w i, loss+gain < pay w i
      let near := fun (S : Mask) (Y : Finset Mask) => Y ⊆ P ∧
        (replies S \ Y).card ≤ loss ∧ (Y \ replies S).card ≤ gain
      (margin ↔ ∃ read : Finset Mask → Mask → Prop,
        ∀ S Y, near S Y → ∀ T, read Y T ↔ accept S T) ∧
      (margin → ∀ S Y, near S Y → ∀ i v,
        gain < (Y.filter (fun p => (i,v) ∈ p)).card ↔
          ∃ w, inside w S ∧ w i = v)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k _ W Mask pins inside accept P _ pay replies loss gain margin near
  have h2 : margin → ∀ S Y, near S Y → ∀ i v,
      gain < (Y.filter (fun p => (i,v) ∈ p)).card ↔ ∃ w, inside w S ∧ w i = v := by
    intro hm S Y hn i v
    obtain ⟨_, hl, hg⟩ := hn
    constructor
    · intro hc
      by_contra hne
      have hsub : Y.filter (fun p => (i,v) ∈ p) ⊆ Y \ replies S := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_sdiff]
        refine ⟨hp.1, ?_⟩
        intro hr
        obtain ⟨_, w, hw, hpw⟩ := Finset.mem_filter.1 hr
        exact hne ⟨w, hw, hpw _ hp.2⟩
      have := Finset.card_le_card hsub
      linarith
    · rintro ⟨w, hw, rfl⟩
      have hpay : loss + gain < (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)).card := hm w i
      have hA : (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)) ∩ Y ⊆
          Y.filter (fun p => (i,w i) ∈ p) := by
        intro p hp
        rw [Finset.mem_inter, Finset.mem_filter] at hp
        exact Finset.mem_filter.2 ⟨hp.2, hp.1.2.1⟩
      have hB : (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)) \ Y ⊆ replies S \ Y := by
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter] at hp
        exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hp.1.1, w, hw, hp.1.2.2⟩, hp.2⟩
      have e := Finset.card_sdiff_add_card_inter
        (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)) Y
      have := Finset.card_le_card hA
      have := Finset.card_le_card hB
      linarith
  refine ⟨⟨fun hm => ?_, fun ⟨read, hread⟩ => ?_⟩, h2⟩
  · refine ⟨fun Y T => ∃ w : W, (∀ i, gain < (Y.filter (fun p => (i, w i) ∈ p)).card) ∧
      inside w T, ?_⟩
    intro S Y hn T
    constructor
    · rintro ⟨w, hw, hT⟩
      refine ⟨w, fun i => ?_, hT⟩
      obtain ⟨w', hw', he⟩ := (h2 hm S Y hn i (w i)).1 (hw i)
      have := hw' i
      rw [he] at this
      exact this
    · rintro ⟨w, hS, hT⟩
      exact ⟨w, fun i => (h2 hm S Y hn i (w i)).2 ⟨w, hS, rfl⟩, hT⟩
  · by_contra hm
    have hm' : ∃ w i, pay w i ≤ loss + gain := by
      by_contra hc
      apply hm
      intro w i
      by_contra h
      exact hc ⟨w, i, Nat.le_of_not_lt h⟩
    obtain ⟨w, i, hwi⟩ := hm'
    let w' : W := Function.update w i (!w i)
    have hw'i : w' i = !w i := Function.update_self _ _ _
    have hw'j : ∀ j, j ≠ i → w' j = w j := fun j hj => Function.update_of_ne hj _ _
    let S1 : Mask := Finset.univ.image (fun j => (j, w' j))
    let S2 : Mask := insert (i, w i) S1
    let T : Mask := Finset.univ.image (fun j => (j, w j))
    have in1 : ∀ v : W, inside v S1 → v = w' := by
      intro v h
      funext j
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (h j)
      rw [Prod.mk.injEq] at ha
      rw [← ha.2, ha.1]
    have inT : ∀ v : W, inside v T → v = w := by
      intro v h
      funext j
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (h j)
      rw [Prod.mk.injEq] at ha
      rw [← ha.2, ha.1]
    have w'S1 : inside w' S1 := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    have wT : inside w T := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    have w'S2 : inside w' S2 := fun j => Finset.mem_insert_of_mem (w'S1 j)
    have wS2 : inside w S2 := by
      intro j
      by_cases hj : j = i
      · subst hj
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have := w'S1 j
        rw [hw'j j hj] at this
        exact this
    have in2 : ∀ v : W, inside v S2 → v = w ∨ v = w' := by
      intro v h
      have off : ∀ j, j ≠ i → v j = w' j := by
        intro j hj
        rcases Finset.mem_insert.1 (h j) with he | he
        · exact absurd (Prod.mk.injEq _ _ _ _ ▸ he).1 hj
        · obtain ⟨a, _, ha⟩ := Finset.mem_image.1 he
          rw [Prod.mk.injEq] at ha
          rw [← ha.2, ha.1]
      by_cases hvi : v i = w' i
      · right
        funext j
        by_cases hj : j = i
        · subst hj
          exact hvi
        · exact off j hj
      · left
        funext j
        by_cases hj : j = i
        · subst hj
          rw [hw'i] at hvi
          cases h1 : v j <;> cases h2 : w j <;> simp_all
        · rw [off j hj, hw'j j hj]
    have hsub : replies S1 ⊆ replies S2 := by
      intro p hp
      obtain ⟨hpP, v, hv, hpv⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨hpP, v, fun j => Finset.mem_insert_of_mem (hv j), hpv⟩
    have hD : replies S2 \ replies S1 ⊆ P.filter (fun p => (i,w i) ∈ p ∧ pins w p) := by
      intro p hp
      obtain ⟨hp2, hp1⟩ := Finset.mem_sdiff.1 hp
      obtain ⟨hpP, v, hv, hpv⟩ := Finset.mem_filter.1 hp2
      have nw' : ¬ pins w' p := fun h => hp1 (Finset.mem_filter.2 ⟨hpP, w', w'S1, h⟩)
      have pw : pins w p := by
        rcases in2 v hv with rfl | rfl
        · exact hpv
        · exact absurd hpv nw'
      refine Finset.mem_filter.2 ⟨hpP, ?_, pw⟩
      by_contra hni
      apply nw'
      intro f hf
      by_cases hfi : f.1 = i
      · exfalso
        apply hni
        have := pw f hf
        rw [hfi] at this
        have hf' : f = (i, w i) := Prod.ext hfi this.symm
        rw [← hf']
        exact hf
      · rw [hw'j _ hfi]
        exact pw f hf
    have hDc : (replies S2 \ replies S1).card ≤ loss + gain :=
      le_trans (Finset.card_le_card hD) hwi
    obtain ⟨A, hAD, hAc⟩ := Finset.exists_subset_card_eq
      (min_le_right gain (replies S2 \ replies S1).card)
    have hYP : replies S1 ∪ A ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _)
        (hAD.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
    have n1 : near S1 (replies S1 ∪ A) := by
      refine ⟨hYP, ?_, ?_⟩
      · rw [Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_left]
        simp
      · have h3 : (replies S1 ∪ A) \ replies S1 ⊆ A := by
          intro x hx
          rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hx).1 with h | h
          · exact absurd h (Finset.mem_sdiff.1 hx).2
          · exact h
        have := Finset.card_le_card h3
        have := min_le_left gain (replies S2 \ replies S1).card
        linarith
    have n2 : near S2 (replies S1 ∪ A) := by
      refine ⟨hYP, ?_, ?_⟩
      · have h3 : replies S2 \ (replies S1 ∪ A) ⊆ (replies S2 \ replies S1) \ A := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
          exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩, hx.2.2⟩
        have e := Finset.card_sdiff_add_card_inter (replies S2 \ replies S1) A
        rw [Finset.inter_eq_right.2 hAD] at e
        have := Finset.card_le_card h3
        rcases min_choice gain (replies S2 \ replies S1).card with hmn | hmn <;>
          rw [hmn] at hAc <;> linarith
      · rw [Finset.sdiff_eq_empty_iff_subset.2
          (Finset.union_subset hsub (hAD.trans Finset.sdiff_subset))]
        simp
    have hiff := (hread S1 _ n1 T).symm.trans (hread S2 _ n2 T)
    obtain ⟨v, hv1, hvT⟩ := hiff.2 ⟨w, wS2, wT⟩
    have e1 := in1 v hv1
    have e2 := inT v hvT
    have := congrFun (e1.symm.trans e2) i
    rw [hw'i] at this
    cases h : w i <;> simp_all
