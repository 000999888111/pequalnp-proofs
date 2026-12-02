import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_239 : ∀ (v w L k s : ℕ) (B : Fin L → Fin w → Fin v) (t : Fin L) (h x : Fin (v * (v - 1) / 2) → Bool) (y : Fin (w * (w - 1) / 2) → Bool), 1 ≤ s → s < k → (∀ u : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) → (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) → (∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₁ c₁ = B t a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₂ c₁ = B t b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j)) → (¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → (∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ((∃ K : Finset (Fin w), K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) := by
  classical
  intro v w L k s B t h x y hs hsk hmono hdis hlocal hsupp hfree hyx hx
  have hm : StrictMono (B t) := fun _ _ hab => hmono t _ _ hab
  constructor
  · rintro ⟨K,hcard,hK⟩
    refine ⟨K.image (B t), (Finset.card_image_of_injective _ hm.injective).trans hcard, ?_⟩
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hyx a b (hm.lt_iff_lt.mp hij) (hK a ha b hb (hm.lt_iff_lt.mp hij))
  · rintro ⟨K,hcard,hK⟩
    let P := Finset.univ.filter (fun a : Fin w => B t a ∈ K)
    let Q := K \ P.image (B t)
    have hp (a : Fin w) : a ∈ P ↔ B t a ∈ K := by simp [P]
    have hQ (z : Fin v) (hz : z ∈ Q) (c : Fin w) : B t c ≠ z := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨c,(hp c).mpr (Finset.mem_sdiff.mp hz).1,rfl⟩)
    have hprev (i : Fin v) (hi : i ∈ K) (j : Fin v) (hj : j ∈ K) (hne : i ≠ j)
        (hout : i ∈ Q ∨ j ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = i ∧ B u d = j := by
      have aux (a b : Fin v) (ha : a ∈ K) (hb : b ∈ K) (hab : a < b) (ho : a ∈ Q ∨ b ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = a ∧ B u d = b := by
        rcases hx a b hab (hK a ha b hb hab) with hh | ⟨c,d,_,hc,hd,_⟩
        · exact hsupp a b hab hh
        · rcases ho with ho | ho
          · exact False.elim (hQ _ ho c hc)
          · exact False.elim (hQ _ ho d hd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact aux i j hi hj hlt hout
      · obtain ⟨u,hu,c,d,hc,hd⟩ := aux j i hj hi hgt hout.symm
        exact ⟨u,hu,d,c,hd,hc⟩
    have hpair : ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
      by_contra! hn
      apply hfree
      refine ⟨K,hcard,?_⟩
      intro i hi j hj hij
      rcases hx i j hij (hK i hi j hj hij) with hh | ⟨a,b,hab,rfl,rfl,_⟩
      · exact hh
      · exact False.elim ((Fin.ne_of_lt hab) (hn a ((hp _).mpr hi) b ((hp _).mpr hj)))
    have hsmall : Q.card < s := by
      by_contra! hlarge
      obtain ⟨S,hSQ,hSc⟩ := Finset.exists_subset_card_eq hlarge
      obtain ⟨a,ha,b,hb,hab⟩ := hpair
      apply hlocal a b hab S hSc (fun z hz => hQ z (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp ha) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) a) (.inr (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp hb) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) b) (.inr (hSQ hz))
      · intro i hi j hj hne
        exact hprev _ (Finset.mem_sdiff.mp (hSQ hi)).1 _ (Finset.mem_sdiff.mp (hSQ hj)).1 hne (.inl (hSQ hi))
    have hsub : P.image (B t) ⊆ K := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (hp _).mp ha
    have hcount : Q.card = k - P.card := by
      rw [show Q = K \ P.image (B t) from rfl, Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hm.injective,hcard]
    obtain ⟨R,hRP,hR⟩ := Finset.exists_subset_card_eq (show k-s+1 ≤ P.card by omega)
    refine ⟨R,hR,?_⟩
    intro a ha b hb hab
    have hg := hm (show a < b from hab)
    rcases hx _ _ hg (hK _ ((hp _).mp (hRP ha)) _ ((hp _).mp (hRP hb)) hg) with hh | ⟨c,d,_,hc,hd,he⟩
    · obtain ⟨u,hu,c,d,hc,hd⟩ := hsupp _ _ hg hh
      exact False.elim (hdis t u (Ne.symm (Fin.ne_of_lt hu)) a b c d (Fin.ne_of_lt hab) hc.symm hd.symm)
    · simpa [hm.injective hc, hm.injective hd] using he
