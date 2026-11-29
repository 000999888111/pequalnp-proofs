import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3023 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b k h : Nat, 0 < a → a ≤ b → 0 < k → h ≤ k →
  let V := Sum (Fin a) (Fin b)
  let seeds := (Finset.univ : Finset (Fin k))
  let d : V → Nat := Sum.elim (fun _ => h) (fun _ => k - h)
  let feasible := fun B : Nat => ∃ M : Fin k → Finset V,
    (∀ i, (M i).card ≤ B ∧ ∀ r : Fin a, ∀ c : Fin b,
      Sum.inl r ∈ M i ∨ Sum.inr c ∈ M i) ∧
    ∀ v, d v ≤ (seeds.filter (fun i => v ∈ M i)).card
  let test := fun (T : Finset V) =>
    T.card = 1 ∨ ∃ (r : Fin a) (c : Fin b), T = {Sum.inl r, Sum.inr c}
  let packing := fun (P : Finset (Finset V)) =>
    (∀ T ∈ P, test T) ∧ ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T
  let D := a*h + b*(k-h)
  let price := min b (a + (b*(k-h) + k - 1)/k)
  IsLeast {B : Nat | feasible B} price ∧
    IsGreatest {w : Nat | ∃ P : Finset (Finset V), packing P ∧ w = P.sum (fun T => T.sum d)} D ∧
    price ≤ (4*D + 3*k - 1)/(3*k) ∧
    (∀ s : Nat, 0 < s → a = 2*s → b = 4*s → k = 2 → h = 1 → 3*k*price = 4*D)) := by
  intro a b k h ha hab hk hhk V seeds d feasible test packing D price

  have hsum : (Finset.univ : Finset V).sum d = D := by
    simp [d, D, V, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have rowsCard : ∀ S : Finset V, (∀ r : Fin a, (Sum.inl r : V) ∈ S) →
        a + ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ S)).card ≤ S.card := by
      intro S hS
      have hsub : (Finset.univ : Finset (Fin a)).disjSum
          ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ S)) ⊆ S := by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨r, -, rfl⟩ | ⟨cc, hc, rfl⟩
        · exact hS r
        · exact (Finset.mem_filter.1 hc).2
      have := Finset.card_le_card hsub
      rwa [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at this
    have colsCard : ∀ S : Finset V, (∀ cc : Fin b, (Sum.inr cc : V) ∈ S) → b ≤ S.card := by
      intro S hS
      have hsub : (∅ : Finset (Fin a)).disjSum (Finset.univ : Finset (Fin b)) ⊆ S := by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨r, hr, rfl⟩ | ⟨cc, -, rfl⟩
        · simp at hr
        · exact hS cc
      have := Finset.card_le_card hsub
      rwa [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add] at this
    have hdm := Nat.div_add_mod (b * (k - h) + k - 1) k
    have hml := Nat.mod_lt (b * (k - h) + k - 1) hk
    simp only [price]
    generalize (b * (k - h) + k - 1) / k = c at hdm ⊢
    generalize (b * (k - h) + k - 1) % k = r at hdm hml
    have hc_lo : b * (k - h) ≤ k * c := by
      generalize k * c = Y at hdm ⊢
      generalize b * (k - h) = X at hdm ⊢
      omega
    refine ⟨?_, ?_⟩
    ·
      have hbpos : 0 < b := lt_of_lt_of_le ha hab
      rcases le_total b (a + c) with hbc | hbc
      ·
        rw [min_eq_left hbc]
        refine ⟨fun i => if i.val < h then (Finset.univ : Finset (Fin a)).disjSum
            ((Finset.univ : Finset (Fin (b - a))).map (Fin.castLEEmb (Nat.sub_le b a)))
          else (∅ : Finset (Fin a)).disjSum (Finset.univ : Finset (Fin b)), fun i => ⟨?_, ?_⟩, ?_⟩
        · by_cases hi : i.val < h
          · dsimp only
            rw [if_pos hi]
            have e := Finset.card_disjSum (Finset.univ : Finset (Fin a))
              ((Finset.univ : Finset (Fin (b - a))).map (Fin.castLEEmb (Nat.sub_le b a)))
            rw [Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at e
            omega
          · dsimp only
            rw [if_neg hi]
            have e := Finset.card_disjSum (∅ : Finset (Fin a)) (Finset.univ : Finset (Fin b))
            rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at e
            omega
        · intro r cc
          by_cases hi : i.val < h
          · left; dsimp only; rw [if_pos hi]; exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
          · right; dsimp only; rw [if_neg hi]; exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)
        · rintro (r | cc)
          · show h ≤ _
            calc h = ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < h)).card := by
                  rw [Fin.card_filter_val_lt]; omega
              _ ≤ _ := Finset.card_le_card (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  rw [Finset.filter_congr_decidable, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  dsimp only; rw [if_pos hi]; exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _))
          · show k - h ≤ _
            calc k - h = ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ i.val < h)).card := by
                  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun i : Fin k => i.val < h)
                  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at this; omega
              _ ≤ _ := Finset.card_le_card (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  rw [Finset.filter_congr_decidable, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  dsimp only; rw [if_neg hi]; exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _))
      ·
        rw [min_eq_right hbc]
        have hkc : b * (k - h) ≤ c * k := by rw [Nat.mul_comm c]; exact hc_lo
        let col : ℕ → Fin b := fun s => ⟨(s / (k - h)) % b, Nat.mod_lt _ hbpos⟩
        let cols : Fin k → Finset (Fin b) := fun i =>
          ((Finset.range (b * (k - h))).filter (fun s => s % k = i.val)).image col
        refine ⟨fun i => (Finset.univ : Finset (Fin a)).disjSum (cols i), fun i => ⟨?_, ?_⟩, ?_⟩
        · have e := Finset.card_disjSum (Finset.univ : Finset (Fin a)) (cols i)
          rw [Finset.card_univ, Fintype.card_fin] at e
          dsimp only
          rw [e]
          have hcard : ((Finset.range (b * (k - h))).filter (fun s => s % k = i.val)).card ≤ c := by
            calc _ ≤ (Finset.range c).card := by
                  apply Finset.card_le_card_of_injOn (fun s => s / k)
                  · intro s hs
                    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs
                    simp only [Finset.coe_range, Set.mem_Iio]
                    rw [Nat.div_lt_iff_lt_mul hk]
                    exact lt_of_lt_of_le hs.1 hkc
                  · intro s hs t ht hst
                    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs ht
                    have e1 := Nat.div_add_mod s k
                    have e2 := Nat.div_add_mod t k
                    simp only at hst
                    rw [hs.2] at e1
                    rw [ht.2] at e2
                    rw [← e1, ← e2, hst]
              _ = c := Finset.card_range c
          have hci : (cols i).card ≤ c := le_trans Finset.card_image_le hcard
          omega
        · intro r cc
          left
          exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
        · rintro (r | cc)
          · show h ≤ _
            calc h ≤ k := hhk
              _ = (Finset.univ : Finset (Fin k)).card := by simp
              _ ≤ _ := Finset.card_le_card (fun i _ => by
                  rw [Finset.filter_congr_decidable, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, Finset.inl_mem_disjSum.2 (Finset.mem_univ _)⟩)
          · show k - h ≤ _
            have hcc : cc.val < b := cc.isLt
            calc k - h = (Finset.range (k - h)).card := (Finset.card_range _).symm
              _ ≤ _ := by
                apply Finset.card_le_card_of_injOn (fun j => (⟨(cc.val * (k - h) + j) % k, Nat.mod_lt _ hk⟩ : Fin k))
                · intro j hj
                  simp only [Finset.coe_range, Set.mem_Iio] at hj
                  rw [Finset.mem_coe, Finset.filter_congr_decidable, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, Finset.inr_mem_disjSum.2 ?_⟩
                  simp only [cols, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
                  refine ⟨cc.val * (k - h) + j, ⟨?_, rfl⟩, ?_⟩
                  · calc cc.val * (k - h) + j < cc.val * (k - h) + (k - h) := by omega
                      _ = (cc.val + 1) * (k - h) := by ring
                      _ ≤ b * (k - h) := Nat.mul_le_mul_right _ hcc
                  · apply Fin.ext
                    simp only [col]
                    have hkh : 0 < k - h := by omega
                    rw [Nat.mul_comm, Nat.mul_add_div hkh, Nat.div_eq_of_lt hj, add_zero, Nat.mod_eq_of_lt hcc]
                · intro j1 hj1 j2 hj2 hj
                  simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
                  simp only [Fin.mk.injEq] at hj
                  have hm := Nat.ModEq.add_left_cancel' (cc.val * (k - h)) hj
                  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : j1 < k), Nat.mod_eq_of_lt (by omega : j2 < k)] at hm
                  exact hm
    · rintro B ⟨M, hM, hd⟩
      by_cases hcol : ∃ i, ∀ cc : Fin b, (Sum.inr cc : V) ∈ M i
      · obtain ⟨i, hi⟩ := hcol
        exact le_trans (min_le_left _ _) ((colsCard _ hi).trans (hM i).1)
      · push Not at hcol
        have hrow : ∀ i, ∀ r : Fin a, (Sum.inl r : V) ∈ M i := by
          intro i r
          obtain ⟨cc, hcc⟩ := hcol i
          rcases (hM i).2 r cc with h' | h'
          · exact h'
          · exact absurd h' hcc
        apply le_trans (min_le_right _ _)
        by_contra hlt
        push Not at hlt
        have hx : ∀ i : Fin k,
            ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ M i)).card + 1 ≤ c := by
          intro i
          have h1 := rowsCard (M i) (hrow i)
          have h2 := (hM i).1
          omega
        have hsum : b * (k - h) ≤
            ∑ i : Fin k, ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ M i)).card := by
          have hswap : ∑ i : Fin k, ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ M i)).card =
              ∑ cc : Fin b, ((Finset.univ : Finset (Fin k)).filter (fun i => (Sum.inr cc : V) ∈ M i)).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          rw [hswap]
          calc b * (k - h) = ∑ _cc : Fin b, (k - h) := by simp
            _ ≤ ∑ cc : Fin b, ((Finset.univ : Finset (Fin k)).filter (fun i => (Sum.inr cc : V) ∈ M i)).card :=
              Finset.sum_le_sum (fun cc _ => by convert hd (Sum.inr cc); rfl)
        have hle : ∑ i : Fin k, ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ M i)).card
            ≤ k * (c - 1) := by
          have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k))
            (fun i => ((Finset.univ : Finset (Fin b)).filter (fun cc => (Sum.inr cc : V) ∈ M i)).card) (c - 1)
            (fun i _ => by have := hx i; omega)
          simpa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this
        have hc1 : 1 ≤ c := by have := hx ⟨0, hk⟩; omega
        have hY : k ≤ k * c := Nat.le_mul_of_pos_right k hc1
        have hlt2 : k * (c - 1) < b * (k - h) := by
          rw [Nat.mul_sub_one]
          generalize k * c = Y at hdm hc_lo hY ⊢
          generalize b * (k - h) = X at hdm hc_lo ⊢
          omega
        omega
  ·
    refine ⟨⟨(Finset.univ : Finset V).image (fun v => ({v} : Finset V)), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro T hT
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hT
      exact Or.inl (Finset.card_singleton v)
    · intro S hS T hT hST
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hT
      have hvw : v ≠ w := fun h => hST (by rw [h])
      simpa [Finset.disjoint_singleton] using hvw
    · rw [Finset.sum_image (fun v _ w _ h => Finset.singleton_injective h)]
      simp only [Finset.sum_singleton]
      exact hsum.symm
    · rintro w ⟨P, ⟨-, hdisj⟩, rfl⟩
      have hpw : (P : Set (Finset V)).PairwiseDisjoint id := by
        intro S hS T hT hST
        exact hdisj S hS T hT hST
      have hb := Finset.sum_biUnion (f := d) hpw
      simp only [id] at hb
      rw [← hb, ← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  ·
    have key : ∀ (A B H G C : ℤ), 0 < A → A ≤ B → 0 ≤ H → 0 ≤ G → 0 < H + G →
        C * (H + G) + 1 ≤ B * G + (H + G) → B * G ≤ C * (H + G) →
        min B (A + C) * (3 * (H + G)) + 1 ≤ 4 * (A * H + B * G) + 3 * (H + G) := by
      intro A B H G C hA hAB hH hG hK hc1 hc2
      rcases le_total B (A + C) with hc | hc
      · rw [min_eq_left hc]
        nlinarith [sq_nonneg (B - 2 * A), mul_nonneg hH hG, mul_nonneg (sub_nonneg.2 hAB) hH,
          mul_nonneg (sub_nonneg.2 hAB) hG, mul_le_mul_of_nonneg_left hc (le_of_lt hK), mul_nonneg hA.le hH,
          mul_nonneg hA.le hG]
      · rw [min_eq_right hc]
        nlinarith [sq_nonneg (B - 2 * A), mul_nonneg hH hG, mul_nonneg (sub_nonneg.2 hAB) hH,
          mul_nonneg (sub_nonneg.2 hAB) hG, mul_le_mul_of_nonneg_left hc (le_of_lt hK), mul_nonneg hA.le hH,
          mul_nonneg hA.le hG]
    have hk3 : 0 < 3 * k := by omega
    rw [Nat.le_div_iff_mul_le hk3]
    apply Nat.le_sub_of_add_le
    have hkg : k = h + (k - h) := by omega
    simp only [price, D]
    generalize hgdef : k - h = g
    rw [hgdef] at hkg
    rw [hkg]
    have hpos : 0 < h + g := by omega
    have hdm := Nat.div_add_mod (b * g + (h + g) - 1) (h + g)
    have hml := Nat.mod_lt (b * g + (h + g) - 1) hpos
    generalize (b * g + (h + g) - 1) / (h + g) = c at hdm ⊢
    generalize (b * g + (h + g) - 1) % (h + g) = r at hdm hml
    have h1 : c * (h + g) + 1 ≤ b * g + (h + g) := by
      rw [Nat.mul_comm c]
      generalize (h + g) * c = Y at hdm ⊢
      generalize b * g = X at hdm ⊢
      omega
    have h2 : b * g ≤ c * (h + g) := by
      rw [Nat.mul_comm c]
      generalize (h + g) * c = Y at hdm ⊢
      generalize b * g = X at hdm ⊢
      omega
    have := key a b h g c (by exact_mod_cast ha) (by exact_mod_cast hab) (by positivity) (by positivity)
      (by exact_mod_cast hpos) (by exact_mod_cast h1) (by exact_mod_cast h2)
    exact_mod_cast this
  · intro s _ hasa hbsb hk2 hh1
    subst hasa hbsb hk2 hh1
    simp only [D, price]
    omega
