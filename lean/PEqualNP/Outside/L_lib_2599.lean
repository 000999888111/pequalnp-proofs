import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2599_aux

theorem prune {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Z : Finset ι) (key : ι → κ) (T : Finset κ) :
    ∃ Z' : Finset ι, Z' ⊆ Z ∧ (∀ e ∈ Z', key e ∈ T) ∧
      (∀ e ∈ Z', ∀ f ∈ Z', key e = key f → e = f) ∧
      Z.card ≤ Z'.card + ∑ i, ((Z.filter (fun e => key e = i)).card - (if i ∈ T then 1 else 0)) := by
  let F := fun i => Z.filter (fun e => key e = i)
  let pick : κ → Finset ι := fun i => if h : (F i).Nonempty then {h.choose} else ∅
  have keyof : ∀ e ∈ T.biUnion pick, ∃ i, i ∈ T ∧ ∃ h : (F i).Nonempty, e = h.choose ∧ key e = i := by
    intro e he
    obtain ⟨i, hiT, hi⟩ := Finset.mem_biUnion.1 he
    simp only [pick] at hi
    split_ifs at hi with h
    · rw [Finset.mem_singleton] at hi
      refine ⟨i, hiT, h, hi, ?_⟩
      rw [hi]
      exact (Finset.mem_filter.1 h.choose_spec).2
    · simp at hi
  refine ⟨T.biUnion pick, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, -, h, rfl, -⟩ := keyof e he
    exact (Finset.mem_filter.1 h.choose_spec).1
  · intro e he
    obtain ⟨i, hiT, h, -, hk⟩ := keyof e he
    rw [hk]
    exact hiT
  · intro e he f hf hef
    obtain ⟨i, -, h, rfl, hki⟩ := keyof e he
    obtain ⟨j, -, h', rfl, hkj⟩ := keyof f hf
    have hij : i = j := hki.symm.trans (hef.trans hkj)
    subst hij
    rfl
  · have hZ : Z.card = ∑ i, (F i).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (key e))
    have hZ' : (T.biUnion pick).card = ∑ i, ((T.biUnion pick).filter (fun e => key e = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (key e))
    rw [hZ, hZ', ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hFi : (F i).card = (Z.filter (fun e => key e = i)).card := rfl
    by_cases hiT : i ∈ T
    · by_cases hne : (F i).Nonempty
      · have h1 : 1 ≤ ((T.biUnion pick).filter (fun e => key e = i)).card := by
          apply Finset.card_pos.2
          refine ⟨hne.choose, ?_⟩
          rw [Finset.mem_filter, Finset.mem_biUnion]
          refine ⟨⟨i, hiT, ?_⟩, (Finset.mem_filter.1 hne.choose_spec).2⟩
          simp only [pick, dif_pos hne, Finset.mem_singleton]
        rw [if_pos hiT]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : (F i).card = 0 := by rw [hne, Finset.card_empty]
        omega
    · rw [if_neg hiT]
      omega

theorem sub_le_dist_sq (a a' t : ℕ) (h : a ≤ a') : a - t ≤ (Nat.dist a' t)^2 := by
  have h1 : a - t ≤ Nat.dist a' t := by
    unfold Nat.dist
    omega
  have h2 : Nat.dist a' t ≤ (Nat.dist a' t)^2 := Nat.le_self_pow (by norm_num) _
  omega

end PEqualNP.Outside.L_lib_2599_aux

open PEqualNP.Outside.L_lib_2599_aux in
theorem PEqualNP.Outside.L_lib_2599 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r s : Nat) (G : Finset (Fin r × Fin s)) (I : Finset (Fin r)) (J : Finset (Fin s)),
  I.card = J.card →
  let cost := fun Z : Finset (Fin r × Fin s) =>
    (Z \ G).card +
      (∑ i : Fin r, (Nat.dist (Z.filter (fun e => e.1 = i)).card (if i ∈ I then 1 else 0))^2) +
      ∑ j : Fin s, (Nat.dist (Z.filter (fun e => e.2 = j)).card (if j ∈ J then 1 else 0))^2
  let legal := fun M : Finset (Fin r × Fin s) =>
    M ⊆ G ∧ (∀ e ∈ M, e.1 ∈ I ∧ e.2 ∈ J) ∧
      ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f
  ∀ b : Nat,
    (∃ Z : Finset (Fin r × Fin s), Z.card = I.card ∧ cost Z ≤ b) ↔
      ∃ M : Finset (Fin r × Fin s), legal M ∧ I.card ≤ M.card + b) := by
  intro r s G I J hIJ cost legal b
  constructor
  · rintro ⟨Z, hZ, hc⟩
    have hc' : (Z \ G).card +
        (∑ i : Fin r, (Nat.dist (Z.filter (fun e => e.1 = i)).card (if i ∈ I then 1 else 0))^2) +
        (∑ j : Fin s, (Nat.dist (Z.filter (fun e => e.2 = j)).card (if j ∈ J then 1 else 0))^2) ≤ b := by
      convert hc
    have h1 : (Z \ G).card + (Z ∩ G).card = Z.card := Finset.card_sdiff_add_card_inter Z G
    obtain ⟨Y, hYs, hYI, hYinj, hYc⟩ := prune (Z ∩ G) Prod.fst I
    obtain ⟨M, hMs, hMJ, hMinj, hMc⟩ := prune Y Prod.snd J
    have hrow : ∑ i : Fin r, (((Z ∩ G).filter (fun e => e.1 = i)).card - (if i ∈ I then 1 else 0)) ≤
        ∑ i : Fin r, (Nat.dist (Z.filter (fun e => e.1 = i)).card (if i ∈ I then 1 else 0))^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply sub_le_dist_sq
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
    have hcol : ∑ j : Fin s, ((Y.filter (fun e => e.2 = j)).card - (if j ∈ J then 1 else 0)) ≤
        ∑ j : Fin s, (Nat.dist (Z.filter (fun e => e.2 = j)).card (if j ∈ J then 1 else 0))^2 := by
      apply Finset.sum_le_sum
      intro j _
      apply sub_le_dist_sq
      exact Finset.card_le_card (Finset.filter_subset_filter _ (hYs.trans Finset.inter_subset_left))
    refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      exact (Finset.mem_inter.1 (hYs (hMs he))).2
    · intro e he
      exact ⟨hYI e (hMs he), hMJ e he⟩
    · intro e he f hf h
      rcases h with h | h
      · exact hYinj e (hMs he) f (hMs hf) h
      · exact hMinj e he f hf h
    · omega
  · rintro ⟨M, ⟨hMG, hMIJ, hMm⟩, hMb⟩
    have injR : Set.InjOn Prod.fst (M : Set (Fin r × Fin s)) :=
      fun e he f hf h => hMm e he f hf (Or.inl h)
    have injC : Set.InjOn Prod.snd (M : Set (Fin r × Fin s)) :=
      fun e he f hf h => hMm e he f hf (Or.inr h)
    have hRM : (M.image Prod.fst).card = M.card := Finset.card_image_of_injOn injR
    have hCM : (M.image Prod.snd).card = M.card := Finset.card_image_of_injOn injC
    have hRI : M.image Prod.fst ⊆ I := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      exact (hMIJ e he).1
    have hCJ : M.image Prod.snd ⊆ J := by
      intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
      exact (hMIJ e he).2
    let A := I \ M.image Prod.fst
    let B := J \ M.image Prod.snd
    have hA : A.card + M.card = I.card := by
      have := Finset.card_sdiff_add_card_eq_card hRI
      rw [hRM] at this
      exact this
    have hB : B.card + M.card = J.card := by
      have := Finset.card_sdiff_add_card_eq_card hCJ
      rw [hCM] at this
      exact this
    have hAB : Fintype.card A = Fintype.card B := by
      rw [Fintype.card_coe, Fintype.card_coe]
      omega
    let eq := Fintype.equivOfCardEq hAB
    let P : Finset (Fin r × Fin s) := A.attach.image (fun a : A => ((a : Fin r), ((eq a : B) : Fin s)))
    have memP : ∀ x, x ∈ P ↔ ∃ a : A, x = ((a : Fin r), ((eq a : B) : Fin s)) := by
      intro x
      simp only [P, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    have hPcard : P.card = A.card := by
      simp only [P]
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Prod.ext_iff.1 h).1),
        Finset.card_attach]
    have notR : ∀ a : A, (a : Fin r) ∉ M.image Prod.fst := fun a => (Finset.mem_sdiff.1 a.2).2
    have inI : ∀ a : A, (a : Fin r) ∈ I := fun a => (Finset.mem_sdiff.1 a.2).1
    have notC : ∀ c : B, (c : Fin s) ∉ M.image Prod.snd := fun c => (Finset.mem_sdiff.1 c.2).2
    have inJ : ∀ c : B, (c : Fin s) ∈ J := fun c => (Finset.mem_sdiff.1 c.2).1
    have hdisj : Disjoint M P := by
      rw [Finset.disjoint_left]
      intro x hxM hxP
      obtain ⟨a, rfl⟩ := (memP x).1 hxP
      exact notR a (Finset.mem_image.2 ⟨_, hxM, rfl⟩)
    let Z := M ∪ P
    have memZ : ∀ x, x ∈ Z ↔ x ∈ M ∨ x ∈ P := fun x => Finset.mem_union
    have hZcard : Z.card = I.card := by
      have : Z.card = M.card + P.card := Finset.card_union_of_disjoint hdisj
      rw [this, hPcard]
      omega
    have rowc : ∀ i : Fin r, (Z.filter (fun e => e.1 = i)).card = if i ∈ I then 1 else 0 := by
      intro i
      by_cases hiR : i ∈ M.image Prod.fst
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hiR
        rw [if_pos (hMIJ e he).1, Finset.card_eq_one]
        refine ⟨e, ?_⟩
        ext x
        rw [Finset.mem_filter, memZ, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hxe⟩
          · exact hMm x hx e he (Or.inl hxe)
          · obtain ⟨a, rfl⟩ := (memP x).1 hx
            exact absurd (Finset.mem_image.2 ⟨e, he, hxe.symm⟩) (notR a)
        · rintro rfl
          exact ⟨Or.inl he, rfl⟩
      · by_cases hiI : i ∈ I
        · have hiA : i ∈ A := Finset.mem_sdiff.2 ⟨hiI, hiR⟩
          rw [if_pos hiI, Finset.card_eq_one]
          refine ⟨(i, ((eq ⟨i, hiA⟩ : B) : Fin s)), ?_⟩
          ext x
          rw [Finset.mem_filter, memZ, Finset.mem_singleton]
          constructor
          · rintro ⟨hx | hx, hxe⟩
            · exact absurd (Finset.mem_image.2 ⟨x, hx, hxe⟩) hiR
            · obtain ⟨a, rfl⟩ := (memP x).1 hx
              have ha : a = ⟨i, hiA⟩ := Subtype.ext hxe
              rw [ha]
          · rintro rfl
            exact ⟨Or.inr ((memP _).2 ⟨⟨i, hiA⟩, rfl⟩), rfl⟩
        · rw [if_neg hiI]
          apply Finset.card_eq_zero.2
          apply Finset.filter_eq_empty_iff.2
          intro x hx hxi
          rcases (memZ x).1 hx with h | h
          · exact hiI (hxi ▸ (hMIJ x h).1)
          · obtain ⟨a, rfl⟩ := (memP x).1 h
            exact hiI (hxi ▸ inI a)
    have colc : ∀ j : Fin s, (Z.filter (fun e => e.2 = j)).card = if j ∈ J then 1 else 0 := by
      intro j
      by_cases hjC : j ∈ M.image Prod.snd
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hjC
        rw [if_pos (hMIJ e he).2, Finset.card_eq_one]
        refine ⟨e, ?_⟩
        ext x
        rw [Finset.mem_filter, memZ, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hxe⟩
          · exact hMm x hx e he (Or.inr hxe)
          · obtain ⟨a, rfl⟩ := (memP x).1 hx
            exact absurd (Finset.mem_image.2 ⟨e, he, hxe.symm⟩) (notC (eq a))
        · rintro rfl
          exact ⟨Or.inl he, rfl⟩
      · by_cases hjJ : j ∈ J
        · have hjB : j ∈ B := Finset.mem_sdiff.2 ⟨hjJ, hjC⟩
          rw [if_pos hjJ, Finset.card_eq_one]
          refine ⟨(((eq.symm ⟨j, hjB⟩ : A) : Fin r), j), ?_⟩
          ext x
          rw [Finset.mem_filter, memZ, Finset.mem_singleton]
          constructor
          · rintro ⟨hx | hx, hxe⟩
            · exact absurd (Finset.mem_image.2 ⟨x, hx, hxe⟩) hjC
            · obtain ⟨a, rfl⟩ := (memP x).1 hx
              have hb : eq a = ⟨j, hjB⟩ := Subtype.ext hxe
              have ha : a = eq.symm ⟨j, hjB⟩ := by rw [← hb, Equiv.symm_apply_apply]
              rw [ha, Equiv.apply_symm_apply]
          · rintro rfl
            refine ⟨Or.inr ((memP _).2 ⟨eq.symm ⟨j, hjB⟩, ?_⟩), rfl⟩
            rw [Equiv.apply_symm_apply]
        · rw [if_neg hjJ]
          apply Finset.card_eq_zero.2
          apply Finset.filter_eq_empty_iff.2
          intro x hx hxj
          rcases (memZ x).1 hx with h | h
          · exact hjJ (hxj ▸ (hMIJ x h).2)
          · obtain ⟨a, rfl⟩ := (memP x).1 h
            exact hjJ (hxj ▸ inJ (eq a))
    have hZG : (Z \ G).card ≤ P.card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases (memZ x).1 hx.1 with h | h
      · exact absurd (hMG h) hx.2
      · exact h
    refine ⟨Z, hZcard, ?_⟩
    have key : (Z \ G).card +
        (∑ i : Fin r, (Nat.dist (Z.filter (fun e => e.1 = i)).card (if i ∈ I then 1 else 0))^2) +
        (∑ j : Fin s, (Nat.dist (Z.filter (fun e => e.2 = j)).card (if j ∈ J then 1 else 0))^2) ≤ b := by
      simp only [rowc, colc, Nat.dist_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Finset.sum_const_zero]
      omega
    convert key
