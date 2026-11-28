import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1714

open Finset

theorem greedy {V : Type*} [Fintype V] (adj : V → V → Prop) (hsymm : ∀ a b, adj a b → adj b a)
    (d : ℕ) (hdeg : ∀ a, ∀ s : Finset V, (∀ b ∈ s, adj a b) → s.card ≤ d) :
    ∃ col : V → Fin (d+1), ∀ a b, a ≠ b → adj a b → col a ≠ col b := by
  classical
  suffices h : ∀ s : Finset V, ∃ col : V → Fin (d+1),
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj a b → col a ≠ col b by
    obtain ⟨col, hcol⟩ := h univ
    exact ⟨col, fun a b hab h => hcol a (mem_univ a) b (mem_univ b) hab h⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨col, hcol⟩ := ih
    have hTcard : ((s.filter (adj x)).image col).card < (univ : Finset (Fin (d+1))).card := by
      rw [card_univ, Fintype.card_fin]
      calc ((s.filter (adj x)).image col).card ≤ (s.filter (adj x)).card := card_image_le
        _ ≤ d := hdeg x _ (fun b hb => (mem_filter.1 hb).2)
        _ < d + 1 := Nat.lt_succ_self d
    obtain ⟨c0, -, hc0⟩ := exists_mem_notMem_of_card_lt_card hTcard
    refine ⟨Function.update col x c0, ?_⟩
    intro a ha b hb hab hadj
    rw [mem_insert] at ha hb
    by_cases hax : a = x
    · subst hax
      have hbs : b ∈ s := hb.resolve_left (Ne.symm hab)
      have hbx : b ≠ a := Ne.symm hab
      rw [Function.update_self, Function.update_of_ne hbx]
      intro h
      apply hc0
      rw [h]
      exact mem_image_of_mem col (mem_filter.2 ⟨hbs, hadj⟩)
    · by_cases hbx : b = x
      · subst hbx
        have has : a ∈ s := ha.resolve_left hax
        rw [Function.update_self, Function.update_of_ne hax]
        intro h
        apply hc0
        rw [← h]
        exact mem_image_of_mem col (mem_filter.2 ⟨has, hsymm _ _ hadj⟩)
      · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hcol a (ha.resolve_left hax) b (hb.resolve_left hbx) hab hadj

theorem main (k a m r B L : ℕ) (c : Fin k → Fin m) (p : Fin k → Fin r)
    (hc : ∀ i, (univ.filter (fun u => c u = i)).card ≤ B)
    (hp : ∀ j, (univ.filter (fun u => p u = j)).card ≤ L)
    (S : Finset (Fin k → Fin a))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ i,
      (univ.filter (fun u => c u = i ∧ x u ≠ y u)).card = 0 ∨
        L < (univ.filter (fun u => c u = i ∧ x u ≠ y u)).card)
    (lists : (j : Fin r) → Finset ({u : Fin k // p u = j} → Fin a))
    (Q : Finset (Fin k → Fin a))
    (hQ : ∀ x, x ∈ Q ↔ ∀ j, (fun u : {u : Fin k // p u = j} => x u.val) ∈ lists j) :
    (S ∩ Q).card ^ (L*(B-1)+1) ≤ Q.card ^ (L*(B-1)+1-1) := by
  classical

  let adj : Fin r → Fin r → Prop := fun j j' => j ≠ j' ∧ ∃ u v, c u = c v ∧ p u = j ∧ p v = j'
  have hsymm : ∀ a b, adj a b → adj b a := by
    rintro a b ⟨hne, u, v, h1, h2, h3⟩
    exact ⟨Ne.symm hne, v, u, h1.symm, h3, h2⟩
  have hdeg : ∀ j, ∀ s : Finset (Fin r), (∀ j' ∈ s, adj j j') → s.card ≤ L*(B-1) := by
    intro j s hs
    calc s.card ≤ (((univ.filter (fun u => p u = j)).biUnion
            (fun u => (univ.filter (fun v => c v = c u)).erase u)).image p).card := by
          apply card_le_card
          intro j' hj'
          obtain ⟨hne, u, v, huv, hu, hv⟩ := hs j' hj'
          rw [mem_image]
          refine ⟨v, ?_, hv⟩
          rw [mem_biUnion]
          refine ⟨u, by simp [hu], ?_⟩
          rw [mem_erase, mem_filter]
          refine ⟨?_, mem_univ _, huv.symm⟩
          rintro rfl
          exact hne (hu.symm.trans hv)
      _ ≤ ((univ.filter (fun u => p u = j)).biUnion
            (fun u => (univ.filter (fun v => c v = c u)).erase u)).card := card_image_le
      _ ≤ ∑ u ∈ univ.filter (fun u => p u = j),
            ((univ.filter (fun v => c v = c u)).erase u).card := card_biUnion_le
      _ ≤ ∑ u ∈ univ.filter (fun u => p u = j), (B - 1) := by
          apply sum_le_sum
          intro u _
          rw [card_erase_of_mem (by simp)]
          exact Nat.sub_le_sub_right (hc (c u)) 1
      _ = (univ.filter (fun u => p u = j)).card * (B-1) := by rw [sum_const, smul_eq_mul]
      _ ≤ L * (B-1) := Nat.mul_le_mul_right _ (hp j)
  obtain ⟨col, hcol⟩ := greedy adj hsymm (L*(B-1)) hdeg
  have key : ∀ u v, c u = c v → col (p u) = col (p v) → p u = p v := by
    intro u v huv hcc
    by_contra hne
    exact hcol (p u) (p v) hne ⟨hne, u, v, huv, rfl, rfl⟩ hcc

  have hrestr_inj : ∀ κ : Fin (L*(B-1)+1), ∀ x ∈ S ∩ Q, ∀ y ∈ S ∩ Q,
      (∀ u, col (p u) ≠ κ → x u = y u) → x = y := by
    intro κ x hx y hy hagree
    rw [mem_inter] at hx hy
    funext u
    by_contra hxy
    rcases hS x hx.1 y hy.1 (c u) with h0 | hlt
    · have hmem : u ∈ univ.filter (fun v => c v = c u ∧ x v ≠ y v) := by simp [hxy]
      rw [card_eq_zero] at h0
      rw [h0] at hmem
      simp at hmem
    · apply absurd hlt
      rw [not_lt]
      refine le_trans (card_le_card ?_) (hp (p u))
      intro v hv
      rw [mem_filter] at hv ⊢
      refine ⟨mem_univ _, ?_⟩
      obtain ⟨-, hcv, hxyv⟩ := hv
      have hcu : col (p u) = κ := by
        by_contra h; exact hxy (hagree u h)
      have hcv' : col (p v) = κ := by
        by_contra h; exact hxyv (hagree v h)
      exact (key u v hcv.symm (hcu.trans hcv'.symm)).symm

  have hbound : ∀ κ : Fin (L*(B-1)+1),
      (S ∩ Q).card ≤ ∏ j ∈ univ.filter (fun j => col j ≠ κ), (lists j).card := by
    intro κ
    rcases (S ∩ Q).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    · let t : (j : Fin r) → Finset ({u : Fin k // p u = j} → Fin a) :=
        fun j => if col j = κ then {fun u => x0 u.val} else lists j
      let ψ : (Fin k → Fin a) → ((j : Fin r) → {u : Fin k // p u = j} → Fin a) :=
        fun x j u => if col j = κ then x0 u.val else x u.val
      calc (S ∩ Q).card ≤ (Fintype.piFinset t).card := by
            apply card_le_card_of_injOn ψ
            · intro x hx
              rw [mem_coe] at hx
              rw [mem_coe, Fintype.mem_piFinset]
              intro j
              by_cases hj : col j = κ
              · simp [t, ψ, hj]
              · simp only [t, ψ, hj, ite_false]
                exact ((hQ x).1 (mem_inter.1 hx).2) j
            · intro x hx y hy hxy
              apply hrestr_inj κ x hx y hy
              intro u hu
              have := congr_fun (congr_fun hxy (p u)) ⟨u, rfl⟩
              simpa [ψ, hu] using this
        _ = ∏ j, (t j).card := Fintype.card_piFinset t
        _ = ∏ j ∈ univ.filter (fun j => col j ≠ κ), (lists j).card := by
            rw [prod_filter]
            apply prod_congr rfl
            intro j _
            by_cases hj : col j = κ
            · simp [t, hj]
            · simp [t, hj]

  have hQcard : ∏ j, (lists j).card ≤ Q.card := by
    calc ∏ j, (lists j).card = (Fintype.piFinset lists).card := (Fintype.card_piFinset lists).symm
      _ ≤ Q.card := by
        apply card_le_card_of_injOn
          (fun f : (j : Fin r) → {u : Fin k // p u = j} → Fin a => fun u => f (p u) ⟨u, rfl⟩)
        · intro f hf
          rw [mem_coe, Fintype.mem_piFinset] at hf
          rw [mem_coe, hQ]
          intro j
          convert hf j using 1
          funext ⟨u, hu⟩
          subst hu
          rfl
        · intro f _ g _ hfg
          funext j ⟨u, hu⟩
          subst hu
          exact congr_fun hfg u
  have hD1 : ∀ j : Fin r,
      (univ.filter (fun κ : Fin (L*(B-1)+1) => col j ≠ κ)).card = L*(B-1) := by
    intro j
    rw [filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rfl
  calc (S ∩ Q).card ^ (L*(B-1)+1) = ∏ κ : Fin (L*(B-1)+1), (S ∩ Q).card := by
        rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ κ : Fin (L*(B-1)+1), ∏ j ∈ univ.filter (fun j => col j ≠ κ), (lists j).card :=
        prod_le_prod (fun κ _ => hbound κ)
    _ = ∏ j : Fin r, ∏ κ ∈ univ.filter (fun κ => col j ≠ κ), (lists j).card := by
        simp only [prod_filter]
        exact prod_comm
    _ = ∏ j : Fin r, (lists j).card ^ (L*(B-1)) := by
        apply prod_congr rfl
        intro j _
        rw [prod_const, hD1]
    _ = (∏ j : Fin r, (lists j).card) ^ (L*(B-1)) := prod_pow _ _ _
    _ ≤ Q.card ^ (L*(B-1)) := Nat.pow_le_pow_left hQcard _
    _ = Q.card ^ (L*(B-1)+1-1) := by rw [Nat.add_sub_cancel]

end PEqualNP.Outside.L_lib_1714

theorem PEqualNP.Outside.L_lib_1714 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k a m r B L : Nat, 1 ≤ B → 1 ≤ L →
  ∀ (c : Fin k → Fin m) (p : Fin k → Fin r),
  (∀ i, ((Finset.univ : Finset (Fin k)).filter (fun u => c u = i)).card ≤ B) →
  (∀ j, ((Finset.univ : Finset (Fin k)).filter (fun u => p u = j)).card ≤ L) →
  ∀ S : Finset (Fin k → Fin a),
    (∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin m,
      let h := ((Finset.univ : Finset (Fin k)).filter (fun u => c u = i ∧ x u ≠ y u)).card
      h = 0 ∨ L < h) →
    ∀ lists : (j : Fin r) → Finset ({u : Fin k // p u = j} → Fin a),
      let Q := (Finset.univ : Finset (Fin k → Fin a)).filter
        (fun x => ∀ j, (fun u : {u : Fin k // p u = j} => x u.val) ∈ lists j)
      let D := L*(B-1)+1
      (S ∩ Q).card ^ D ≤ Q.card ^ (D-1)) := by
  intro k a m r B L _ _ c p hc hp S hS lists Q D
  convert PEqualNP.Outside.L_lib_1714.main k a m r B L c p
    (fun i => by convert hc i) (fun j => by convert hp j) S
    (fun x hx y hy i => by convert hS x hx y hy i) lists Q
    (fun x => by simp [Q])

