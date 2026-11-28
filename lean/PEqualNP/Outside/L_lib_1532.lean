import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1532

open Relation

theorem hall_side {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (L0 : Finset α) (R0 : Finset β)
    (hcov : ∀ e ∈ G, e.1 ∈ L0 ∨ e.2 ∈ R0)
    (hmin : ∀ (L' : Finset α) (R' : Finset β), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      L0.card + R0.card ≤ L'.card + R'.card) :
    ∃ M : Finset (α × β), M ⊆ G ∧ (∀ e ∈ M, e.1 ∈ L0 ∧ e.2 ∉ R0) ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧
      M.card = L0.card := by
  classical
  let t : L0 → Finset β := fun a => Finset.univ.filter (fun b => (a.1, b) ∈ G ∧ b ∉ R0)
  have hall : ∀ s : Finset L0, s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hlt
    have hlt' : (s.biUnion t).card < s.card := Nat.lt_of_not_le hlt
    let S : Finset α := s.map (Function.Embedding.subtype _)
    have hS : S ⊆ L0 := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
      exact x.2
    have hc := hmin (L0 \ S) (R0 ∪ s.biUnion t) (by
      intro e he
      by_cases h : e.1 ∈ S
      · right
        by_cases hr : e.2 ∈ R0
        · exact Finset.mem_union_left _ hr
        · apply Finset.mem_union_right
          obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp h
          rw [Finset.mem_biUnion]
          refine ⟨x, hx, ?_⟩
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          have : x.1 = e.1 := hxe
          rw [this]
          exact ⟨he, hr⟩
      · rcases hcov e he with h1 | h1
        · left; exact Finset.mem_sdiff.mpr ⟨h1, h⟩
        · right; exact Finset.mem_union_left _ h1)
    have h1 : (L0 \ S).card = L0.card - S.card := Finset.card_sdiff_of_subset hS
    have h2 : (R0 ∪ s.biUnion t).card ≤ R0.card + (s.biUnion t).card := Finset.card_union_le _ _
    have h3 : S.card = s.card := Finset.card_map _
    have h4 : S.card ≤ L0.card := Finset.card_le_card hS
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hft' : ∀ x : L0, (x.1, f x) ∈ G ∧ f x ∉ R0 := by
    intro x
    have := hft x
    simpa [t] using this
  refine ⟨L0.attach.image (fun x => (x.1, f x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact (hft' x).1
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨x.2, (hft' x).2⟩
  · intro e he e' he' h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp he'
    have : x = x' := Subtype.ext h
    rw [this]
  · intro e he e' he' h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp he'
    have : x = x' := hf h
    rw [this]
  · rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.fst h))]
    exact Finset.card_attach

theorem konig {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (L0 : Finset α) (R0 : Finset β)
    (hcov : ∀ e ∈ G, e.1 ∈ L0 ∨ e.2 ∈ R0)
    (hmin : ∀ (L' : Finset α) (R' : Finset β), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      L0.card + R0.card ≤ L'.card + R'.card) :
    ∃ M : Finset (α × β), M ⊆ G ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧
      M.card = L0.card + R0.card := by
  classical
  obtain ⟨M1, h1G, h1LR, h1f, h1s, h1c⟩ := hall_side G L0 R0 hcov hmin
  obtain ⟨M2, h2G, h2LR, h2f, h2s, h2c⟩ := hall_side (G.image Prod.swap) R0 L0
    (by
      intro e he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      exact (hcov g hg).symm)
    (by
      intro R' L' hc
      have := hmin L' R' (by
        intro g hg
        exact (hc g.swap (Finset.mem_image_of_mem _ hg)).symm)
      omega)
  have hdis : Disjoint M1 (M2.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro e he he2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he2
    exact (h2LR d hd).2 (h1LR _ he).1
  refine ⟨M1 ∪ M2.image Prod.swap, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact h1G h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨g, hg, hgd⟩ := Finset.mem_image.mp (h2G hd)
      rw [← hgd]
      simpa using hg
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h0 | h0 <;> rcases Finset.mem_union.mp he' with h0' | h0'
    · exact h1f e h0 e' h0' h
    · exfalso
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0'
      have : d.2 ∈ L0 := by
        rw [← show e.1 = d.2 from h]
        exact (h1LR e h0).1
      exact (h2LR d hd).2 this
    · exfalso
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0
      have : d.2 ∈ L0 := by
        rw [show d.2 = e'.1 from h]
        exact (h1LR e' h0').1
      exact (h2LR d hd).2 this
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp h0'
      rw [h2s d hd d' hd' h]
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h0 | h0 <;> rcases Finset.mem_union.mp he' with h0' | h0'
    · exact h1s e h0 e' h0' h
    · exfalso
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0'
      have : d.1 ∈ R0 := (h2LR d hd).1
      rw [← show e.2 = d.1 from h] at this
      exact (h1LR e h0).2 this
    · exfalso
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0
      have : d.1 ∈ R0 := (h2LR d hd).1
      rw [show d.1 = e'.2 from h] at this
      exact (h1LR e' h0').2 this
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp h0'
      rw [h2f d hd d' hd' h]
  · rw [Finset.card_union_of_disjoint hdis, h1c,
      Finset.card_image_of_injective _ Prod.swap_injective, h2c]

abbrev Sol {α β : Type} (G M : Finset (α × β)) (R : Finset β) : Prop :=
  (∀ b ∈ R, ∃ a, (a, b) ∈ M) ∧ ∀ e ∈ G, (∃ b, (e.1, b) ∈ M ∧ b ∉ R) ∨ e.2 ∈ R

abbrev Arc {α β : Type} (G M : Finset (α × β)) (b1 b2 : β) : Prop :=
  b1 ≠ b2 ∧ ∃ a, (a, b1) ∈ M ∧ (a, b2) ∈ G

theorem count {α β : Type} [DecidableEq α] [DecidableEq β] (M : Finset (α × β))
    (L : Finset α) (R : Finset β)
    (hf : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') (hs : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')
    (hc : ∀ e ∈ M, e.1 ∈ L ∨ e.2 ∈ R) (hle : L.card + R.card ≤ M.card) :
    (∀ e ∈ M, e.1 ∈ L → e.2 ∉ R) ∧ (∀ a ∈ L, ∃ b, (a, b) ∈ M) ∧ (∀ b ∈ R, ∃ a, (a, b) ∈ M) := by
  classical
  set M1 := M.filter (fun e => e.1 ∈ L) with hM1
  set M2 := M.filter (fun e => e.2 ∈ R) with hM2
  have i1 : (M1.image Prod.fst).card = M1.card := Finset.card_image_of_injOn
    (fun e he e' he' h => hf e (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1 e'
      (Finset.mem_filter.mp (Finset.mem_coe.mp he')).1 h)
  have i2 : (M2.image Prod.snd).card = M2.card := Finset.card_image_of_injOn
    (fun e he e' he' h => hs e (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1 e'
      (Finset.mem_filter.mp (Finset.mem_coe.mp he')).1 h)
  have s1 : M1.image Prod.fst ⊆ L := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp he).2
  have s2 : M2.image Prod.snd ⊆ R := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp he).2
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have u : M ⊆ M1 ∪ M2 := by
    intro e he
    rcases hc e he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
  have cu := Finset.card_le_card u
  have ui := Finset.card_union_add_card_inter M1 M2
  have hi : (M1 ∩ M2).card = 0 := by omega
  have e1 : M1.image Prod.fst = L := Finset.eq_of_subset_of_card_le s1 (by omega)
  have e2 : M2.image Prod.snd = R := Finset.eq_of_subset_of_card_le s2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro e he h1 h2
    have : e ∈ M1 ∩ M2 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he, h1⟩, Finset.mem_filter.mpr ⟨he, h2⟩⟩
    rw [Finset.card_eq_zero] at hi
    rw [hi] at this
    exact Finset.notMem_empty _ this
  · intro a ha
    rw [← e1] at ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨e.2, (Finset.mem_filter.mp he).1⟩
  · intro b hb
    rw [← e2] at hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨e.1, (Finset.mem_filter.mp he).1⟩

theorem min_to_sol {α β : Type} [DecidableEq α] [DecidableEq β] (G M : Finset (α × β))
    (hMG : M ⊆ G)
    (hf : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') (hs : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')
    (L : Finset α) (R : Finset β)
    (hcov : ∀ e ∈ G, e.1 ∈ L ∨ e.2 ∈ R) (hle : L.card + R.card ≤ M.card) : Sol G M R := by
  obtain ⟨k1, k2, k3⟩ := count M L R hf hs (fun e he => hcov e (hMG he)) hle
  refine ⟨k3, fun e he => ?_⟩
  rcases hcov e he with h | h
  · left
    obtain ⟨b, hb⟩ := k2 e.1 h
    exact ⟨b, hb, k1 _ hb h⟩
  · right
    exact h

theorem sol_to_min {α β : Type} [DecidableEq α] [DecidableEq β] (G M : Finset (α × β))
    (hall : ∀ (L' : Finset α) (R' : Finset β), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      M.card ≤ L'.card + R'.card)
    (R : Finset β) (hR : Sol G M R) :
    (∀ e ∈ G, e.1 ∈ (M.filter (fun e => e.2 ∉ R)).image Prod.fst ∨ e.2 ∈ R) ∧
    ∀ (L' : Finset α) (R' : Finset β), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      ((M.filter (fun e => e.2 ∉ R)).image Prod.fst).card + R.card ≤ L'.card + R'.card := by
  refine ⟨fun e he => ?_, fun L' R' h => ?_⟩
  · rcases hR.2 e he with ⟨b, hb, hbR⟩ | h
    · left
      exact Finset.mem_image.mpr ⟨(e.1, b), Finset.mem_filter.mpr ⟨hb, hbR⟩, rfl⟩
    · right
      exact h
  · have c1 := Finset.card_image_le (s := M.filter (fun e => e.2 ∉ R)) (f := Prod.fst)
    have sR : R ⊆ (M.filter (fun e => e.2 ∈ R)).image Prod.snd := by
      intro b hb
      obtain ⟨a, hab⟩ := hR.1 b hb
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hab, hb⟩, rfl⟩
    have c2 := Finset.card_le_card sR
    have c3 := Finset.card_image_le (s := M.filter (fun e => e.2 ∈ R)) (f := Prod.snd)
    have c4 := Finset.card_filter_add_card_filter_not (s := M) (fun e => e.2 ∈ R)
    have c5 := hall L' R' h
    omega

theorem sol_arc {α β : Type} (G M : Finset (α × β))
    (hf : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e')
    (R : Finset β) (hR : Sol G M R) (b1 b2 : β) (h : Arc G M b1 b2) (hb : b1 ∈ R) : b2 ∈ R := by
  obtain ⟨_, a, ha1, ha2⟩ := h
  rcases hR.2 _ ha2 with ⟨b, hb', hbR⟩ | h
  · have h2 : b = b1 := (Prod.mk.inj (hf _ hb' _ ha1 rfl)).2
    exact absurd (by rw [h2]; exact hb) hbR
  · exact h

theorem sol_reach {α β : Type} (G M : Finset (α × β))
    (hf : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e')
    (R : Finset β) (hR : Sol G M R) {b1 b2 : β} (h : ReflTransGen (Arc G M) b1 b2) :
    b1 ∈ R → b2 ∈ R := by
  induction h with
  | refl => exact id
  | tail _ hbc ih => exact fun hb => sol_arc G M hf R hR _ _ hbc (ih hb)

theorem sol_join {α β : Type} [DecidableEq β] (G M : Finset (α × β))
    (hf : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e')
    (R0 R1 U : Finset β) (h0 : Sol G M R0) (h1 : Sol G M R1)
    (hU : ∀ b1 b2, Arc G M b1 b2 → b1 ∈ U → b2 ∈ U) : Sol G M (R0 ∪ (R1 ∩ U)) := by
  refine ⟨fun b hb => ?_, fun e he => ?_⟩
  · rcases Finset.mem_union.mp hb with h | h
    · exact h0.1 b h
    · exact h1.1 b (Finset.mem_inter.mp h).1
  · rcases h0.2 e he with ⟨b0, hb0, hb0R⟩ | h
    · by_cases hb0' : b0 ∈ R1 ∩ U
      · right
        obtain ⟨hb0R1, hb0U⟩ := Finset.mem_inter.mp hb0'
        rcases h1.2 e he with ⟨b1, hb1, hb1R⟩ | h
        · exfalso
          have : b1 = b0 := (Prod.mk.inj (hf _ hb1 _ hb0 rfl)).2
          exact hb1R (by rw [this]; exact hb0R1)
        · apply Finset.mem_union_right
          refine Finset.mem_inter.mpr ⟨h, ?_⟩
          by_cases heq : b0 = e.2
          · rw [← heq]
            exact hb0U
          · exact hU b0 e.2 ⟨heq, e.1, hb0, he⟩ hb0U
      · left
        refine ⟨b0, hb0, ?_⟩
        intro hm
        rcases Finset.mem_union.mp hm with h | h
        · exact hb0R h
        · exact hb0' h
    · right
      exact Finset.mem_union_left _ h

theorem charge {β : Type} (D : β → β → Prop) {m n : ℕ} (A : Finset (Fin m × Fin n))
    (hrect : ∀ i i' j j', (i,j) ∈ A → (i',j) ∈ A → (i,j') ∈ A → (i',j') ∈ A → i = i' ∨ j = j')
    (s : Fin m → β) (t : Fin n → β)
    (H1 : ∀ i j, ReflTransGen D (s i) (t j) ↔ (i, j) ∈ A)
    (H2 : ∀ i i', ReflTransGen D (s i') (s i) → i' = i)
    (H3 : ∀ j j', ReflTransGen D (t j) (t j') → j = j')
    (H4 : ∀ i j, s i ≠ t j) :
    ∀ i j, (i, j) ∈ A → ∃ y z, D y z ∧
      (ReflTransGen D (s i) y ∧ ∀ i', ReflTransGen D (s i') y → i' = i) ∧
      (ReflTransGen D z (t j) ∧ ∀ j', ReflTransGen D z (t j') → j' = j) := by
  intro i j hij
  have hr := (H1 i j).mpr hij
  have htg : TransGen D (s i) (t j) := by
    rcases reflTransGen_iff_eq_or_transGen.mp hr with h | h
    · exact absurd h.symm (H4 i j)
    · exact h
  have key : ∀ y, TransGen D y (t j) →
      (ReflTransGen D (s i) y ∧ ∀ i', ReflTransGen D (s i') y → i' = i) →
      ∃ y z, D y z ∧
        (ReflTransGen D (s i) y ∧ ∀ i', ReflTransGen D (s i') y → i' = i) ∧
        (ReflTransGen D z (t j) ∧ ∀ j', ReflTransGen D z (t j') → j' = j) := by
    intro y hy
    induction hy using Relation.TransGen.head_induction_on with
    | single h =>
      intro hg
      exact ⟨_, _, h, hg, ReflTransGen.refl, fun j' hj' => (H3 j j' hj').symm⟩
    | @head a c h' h ih =>
      intro hg
      by_cases hc : ∀ i', ReflTransGen D (s i') c → i' = i
      · exact ih ⟨hg.1.tail h', hc⟩
      · obtain ⟨i', hi', hne⟩ : ∃ i', ReflTransGen D (s i') c ∧ i' ≠ i := by
          by_contra hcon
          exact hc (fun i' hi' => by
            by_contra hne
            exact hcon ⟨i', hi', hne⟩)
        refine ⟨_, _, h', hg, h.to_reflTransGen, fun j' hj' => ?_⟩
        have e1 : (i, j') ∈ A := (H1 i j').mp ((hg.1.tail h').trans hj')
        have e2 : (i', j') ∈ A := (H1 i' j').mp (hi'.trans hj')
        have e3 : (i', j) ∈ A := (H1 i' j).mp (hi'.trans h.to_reflTransGen)
        rcases hrect i i' j j' hij e3 e1 e2 with h5 | h5
        · exact absurd h5.symm hne
        · exact h5.symm
  exact key _ htg ⟨ReflTransGen.refl, fun i' h => H2 i i' h⟩

theorem upper (m n : ℕ) (A : Finset (Fin m × Fin n)) :
    ∃ (G : Finset (Fin (m+n) × Fin (m+n))) (p : (Fin m ⊕ Fin n) → Fin (m+n)),
      G.card ≤ m + n + A.card ∧ Function.Injective p ∧
      ∀ X : Finset (Fin m ⊕ Fin n),
        (∀ e ∈ A, Sum.inl e.1 ∈ X → Sum.inr e.2 ∈ X) ↔
        ∃ (L : Finset (Fin (m+n))) (R : Finset (Fin (m+n))),
          (∀ e ∈ G, e.1 ∈ L ∨ e.2 ∈ R) ∧
          (∀ (L' : Finset (Fin (m+n))) (R' : Finset (Fin (m+n))),
            (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') → L.card+R.card ≤ L'.card+R'.card) ∧
          ∀ v, v ∈ X ↔ p v ∈ R := by
  classical
  let q : (Fin m ⊕ Fin n) ≃ Fin (m+n) := finSumFinEquiv
  let G : Finset (Fin (m+n) × Fin (m+n)) := Finset.univ.image (fun k => (k, k)) ∪
    A.image (fun e => (q (Sum.inl e.1), q (Sum.inr e.2)))
  have hrail : ∀ k, (k, k) ∈ G := fun k =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hinc : ∀ e ∈ A, (q (Sum.inl e.1), q (Sum.inr e.2)) ∈ G := fun e he =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hG : ∀ g ∈ G, g.1 = g.2 ∨ ∃ e ∈ A, g = (q (Sum.inl e.1), q (Sum.inr e.2)) := by
    intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      left
      rfl
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      right
      exact ⟨e, he, rfl⟩
  have hlow : ∀ (L' R' : Finset (Fin (m+n))), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      m + n ≤ L'.card + R'.card := by
    intro L' R' h
    have : (Finset.univ : Finset (Fin (m+n))) ⊆ L' ∪ R' := by
      intro k _
      exact Finset.mem_union.mpr (h _ (hrail k))
    have h1 := Finset.card_le_card this
    have h2 := Finset.card_union_le L' R'
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  refine ⟨G, q, ?_, q.injective, ?_⟩
  · have h1 := Finset.card_union_le (Finset.univ.image (fun k : Fin (m+n) => (k, k)))
      (A.image (fun e => (q (Sum.inl e.1), q (Sum.inr e.2))))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (m+n))))
      (f := fun k => (k, k))
    have h3 := Finset.card_image_le (s := A) (f := fun e => (q (Sum.inl e.1), q (Sum.inr e.2)))
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    show (Finset.univ.image (fun k => (k, k)) ∪
      A.image (fun e => (q (Sum.inl e.1), q (Sum.inr e.2)))).card ≤ m + n + A.card
    omega
  · intro X
    constructor
    · intro hX
      refine ⟨Finset.univ.filter (fun k => q.symm k ∉ X),
        Finset.univ.filter (fun k => q.symm k ∈ X), ?_, ?_, ?_⟩
      · intro g hg
        rcases hG g hg with h | ⟨e, he, rfl⟩
        · rw [h]
          by_cases hx : q.symm g.2 ∈ X <;> simp [hx]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          by_cases hx : Sum.inl e.1 ∈ X
          · right
            exact hX e he hx
          · left
            exact hx
      · intro L' R' h
        have := hlow L' R' h
        have e1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (m+n)))) (fun k => q.symm k ∈ X)
        simp only [Finset.card_univ, Fintype.card_fin] at e1
        omega
      · intro v
        simp
    · rintro ⟨L, R, hc, hm, hpr⟩ e he hx
      have hle := hm Finset.univ ∅ (fun g _ => Or.inl (Finset.mem_univ _))
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero] at hle
      have hu : (Finset.univ : Finset (Fin (m+n))) ⊆ L ∪ R := fun k _ =>
        Finset.mem_union.mpr (hc _ (hrail k))
      have h1 := Finset.card_le_card hu
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_union_add_card_inter L R
      have hi : L ∩ R = ∅ := Finset.card_eq_zero.mp (by omega)
      have hR : q (Sum.inl e.1) ∈ R := (hpr _).mp hx
      have hnL : q (Sum.inl e.1) ∉ L := fun hL => by
        have : q (Sum.inl e.1) ∈ L ∩ R := Finset.mem_inter.mpr ⟨hL, hR⟩
        rw [hi] at this
        exact Finset.notMem_empty _ this
      rcases hc _ (hinc e he) with h | h
      · exact absurd h hnL
      · exact (hpr _).mpr h

theorem lower {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m n : ℕ) (A : Finset (Fin m × Fin n))
    (hrect : ∀ i i' j j', (i,j) ∈ A → (i',j) ∈ A → (i,j') ∈ A → (i',j') ∈ A → i = i' ∨ j = j')
    (G : Finset (α × β)) (p : (Fin m ⊕ Fin n) → β) (hp : Function.Injective p)
    (H : ∀ X : Finset (Fin m ⊕ Fin n),
        (∀ e ∈ A, Sum.inl e.1 ∈ X → Sum.inr e.2 ∈ X) ↔
        ∃ (L : Finset α) (R : Finset β),
          (∀ e ∈ G, e.1 ∈ L ∨ e.2 ∈ R) ∧
          (∀ (L' : Finset α) (R' : Finset β),
            (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') → L.card+R.card ≤ L'.card+R'.card) ∧
          ∀ v, v ∈ X ↔ p v ∈ R) :
    m + n + A.card ≤ G.card := by
  classical
  obtain ⟨L1, R1, hc1, hm1, _⟩ := (H Finset.univ).mp (fun _ _ _ => Finset.mem_univ _)
  obtain ⟨M, hMG, hf, hs, hMc⟩ := konig G L1 R1 hc1 hm1
  have hall : ∀ (L' : Finset α) (R' : Finset β), (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') →
      M.card ≤ L'.card + R'.card := by
    intro L' R' h
    rw [hMc]
    exact hm1 L' R' h
  have T : ∀ X : Finset (Fin m ⊕ Fin n), (∀ e ∈ A, Sum.inl e.1 ∈ X → Sum.inr e.2 ∈ X) ↔
      ∃ R, Sol G M R ∧ ∀ v, v ∈ X ↔ p v ∈ R := by
    intro X
    rw [H X]
    constructor
    · rintro ⟨L, R, hc, hm, hpr⟩
      exact ⟨R, min_to_sol G M hMG hf hs L R hc (by rw [hMc]; exact hm L1 R1 hc1), hpr⟩
    · rintro ⟨R, hR, hpr⟩
      obtain ⟨hc, hm⟩ := sol_to_min G M hall R hR
      exact ⟨_, R, hc, hm, hpr⟩
  have sound : ∀ u w, ReflTransGen (Arc G M) (p u) (p w) → ∀ X : Finset (Fin m ⊕ Fin n),
      (∀ e ∈ A, Sum.inl e.1 ∈ X → Sum.inr e.2 ∈ X) → u ∈ X → w ∈ X := by
    intro u w hr X hX hu
    obtain ⟨R, hR, hpr⟩ := (T X).mp hX
    exact (hpr w).mpr (sol_reach G M hf R hR hr ((hpr u).mp hu))
  obtain ⟨Rt, hRt, hpt⟩ := (T Finset.univ).mp (fun _ _ _ => Finset.mem_univ _)
  obtain ⟨R0, hR0, hp0⟩ := (T ∅).mp (fun _ _ h => absurd h (Finset.notMem_empty _))
  have H1 : ∀ i j, ReflTransGen (Arc G M) (p (Sum.inl i)) (p (Sum.inr j)) ↔ (i, j) ∈ A := by
    intro i j
    constructor
    · intro hr
      have := sound _ _ hr
        (Finset.univ.filter (fun v => v = Sum.inl i ∨ ∃ j', v = Sum.inr j' ∧ (i, j') ∈ A)) (by
          intro e he hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with hx | ⟨j', hj', _⟩
          · right
            refine ⟨e.2, rfl, ?_⟩
            have : e.1 = i := Sum.inl_injective hx
            rw [← this]
            exact he
          · exact absurd hj' Sum.inl_ne_inr) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      rcases this with h | ⟨j', hj', hA⟩
      · exact absurd h Sum.inr_ne_inl
      · rw [Sum.inr_injective hj']
        exact hA
    · intro hA
      let U : Finset β := Finset.univ.filter (fun b => ReflTransGen (Arc G M) (p (Sum.inl i)) b)
      have hU : ∀ b1 b2, Arc G M b1 b2 → b1 ∈ U → b2 ∈ U := by
        intro b1 b2 h hb
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.tail h
      have hS := sol_join G M hf R0 Rt U hR0 hRt hU
      have hX := (T (Finset.univ.filter (fun v => p v ∈ R0 ∪ (Rt ∩ U)))).mpr
        ⟨_, hS, fun v => by simp⟩
      have := hX (i, j) hA (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Finset.mem_union_right
        refine Finset.mem_inter.mpr ⟨(hpt _).mp (Finset.mem_univ _), ?_⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ReflTransGen.refl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_inter] at this
      rcases this with h | ⟨_, h⟩
      · exact absurd ((hp0 _).mpr h) (Finset.notMem_empty _)
      · simpa [U] using h
  have H2 : ∀ i i', ReflTransGen (Arc G M) (p (Sum.inl i')) (p (Sum.inl i)) → i' = i := by
    intro i i' hr
    have := sound _ _ hr (Finset.univ.filter (fun v => v = Sum.inl i' ∨ ∃ j, v = Sum.inr j))
      (by intro e _ _; simp) (by simp)
    simp at this
    exact this.symm
  have H3 : ∀ j j', ReflTransGen (Arc G M) (p (Sum.inr j)) (p (Sum.inr j')) → j = j' := by
    intro j j' hr
    have := sound _ _ hr {Sum.inr j} (by intro e _ h; simp at h) (by simp)
    simp at this
    exact this.symm
  have H4 : ∀ i j, p (Sum.inl i) ≠ p (Sum.inr j) := fun i j h => Sum.inl_ne_inr (hp h)
  have hch := charge (Arc G M) A hrect (fun i => p (Sum.inl i)) (fun j => p (Sum.inr j))
    H1 H2 H3 H4
  have hA : A.card ≤ (G \ M).card := by
    have hex : ∀ x : A, ∃ g : α × β, g ∈ G \ M ∧ ∃ y, (g.1, y) ∈ M ∧
        (ReflTransGen (Arc G M) (p (Sum.inl x.1.1)) y ∧
          ∀ i', ReflTransGen (Arc G M) (p (Sum.inl i')) y → i' = x.1.1) ∧
        (ReflTransGen (Arc G M) g.2 (p (Sum.inr x.1.2)) ∧
          ∀ j', ReflTransGen (Arc G M) g.2 (p (Sum.inr j')) → j' = x.1.2) := by
      intro x
      obtain ⟨y, z, ⟨hyz, a, hay, haz⟩, hg1, hg2⟩ := hch x.1.1 x.1.2 x.2
      refine ⟨(a, z), Finset.mem_sdiff.mpr ⟨haz, fun hm => hyz ?_⟩, y, hay, hg1, hg2⟩
      exact (Prod.mk.inj (hf _ hay _ hm rfl)).2
    choose φ hφ using hex
    calc A.card = A.attach.card := Finset.card_attach.symm
      _ ≤ (G \ M).card := Finset.card_le_card_of_injOn φ (fun x _ => (hφ x).1) (by
          intro x _ x' _ hxx
          obtain ⟨_, y, hy, ⟨_, gi⟩, ⟨_, gj⟩⟩ := hφ x
          obtain ⟨_, y', hy', ⟨ri', _⟩, ⟨rj', _⟩⟩ := hφ x'
          rw [← hxx] at hy' rj'
          have hyy : y' = y := (Prod.mk.inj (hf _ hy' _ hy rfl)).2
          rw [hyy] at ri'
          apply Subtype.ext
          exact Prod.ext (gi _ ri').symm (gj _ rj').symm)
  have hpM : m + n ≤ M.card := by
    have sub : Finset.univ.image p ⊆ M.image Prod.snd := by
      intro b hb
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨a, ha⟩ := hRt.1 _ ((hpt v).mp (Finset.mem_univ _))
      exact Finset.mem_image.mpr ⟨(a, p v), ha, rfl⟩
    have c1 := Finset.card_le_card sub
    have c2 := Finset.card_image_le (s := M) (f := Prod.snd)
    rw [Finset.card_image_of_injective _ hp] at c1
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at c1
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hMG
  omega

end PEqualNP.Outside.L_lib_1532

theorem PEqualNP.Outside.L_lib_1532 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (m n B : Nat) (A : Finset (Fin m × Fin n)),
    (∀ i i' j j', (i,j) ∈ A → (i',j) ∈ A → (i,j') ∈ A → (i',j') ∈ A →
      i = i' ∨ j = j') →
    (m+n+A.card ≤ B ↔
      ∃ (l r : Nat) (G : Finset (Fin l × Fin r)) (p : (Fin m ⊕ Fin n) → Fin r),
        G.card ≤ B ∧ Function.Injective p ∧
        ∀ X : Finset (Fin m ⊕ Fin n),
          (∀ e ∈ A, Sum.inl e.1 ∈ X → Sum.inr e.2 ∈ X) ↔
          ∃ (L : Finset (Fin l)) (R : Finset (Fin r)),
            (∀ e ∈ G, e.1 ∈ L ∨ e.2 ∈ R) ∧
            (∀ (L' : Finset (Fin l)) (R' : Finset (Fin r)),
              (∀ e ∈ G, e.1 ∈ L' ∨ e.2 ∈ R') → L.card+R.card ≤ L'.card+R'.card) ∧
            ∀ v, v ∈ X ↔ p v ∈ R) := by
  intro m n B A hrect
  constructor
  · intro hB
    obtain ⟨G, p, hG, hp, H⟩ := PEqualNP.Outside.L_lib_1532.upper m n A
    exact ⟨m+n, m+n, G, p, le_trans hG hB, hp, H⟩
  · rintro ⟨l, r, G, p, hG, hp, H⟩
    exact le_trans (PEqualNP.Outside.L_lib_1532.lower m n A hrect G p hp H) hG
