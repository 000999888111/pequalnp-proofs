import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2843

def Adj {n : ℕ} (E : Finset (Fin n × Fin n)) (u v : Fin n) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

theorem pair_inj {n : ℕ} {e e' : Fin n × Fin n} {x w : Fin n} (a : e.1 < e.2) (b : e'.1 < e'.2)
    (h : (e.1 = x ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = x))
    (h' : (e'.1 = x ∧ e'.2 = w) ∨ (e'.1 = w ∧ e'.2 = x)) : e = e' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
  · exfalso; rw [h1, h2] at a; rw [h3, h4] at b; exact lt_asymm a b
  · exfalso; rw [h1, h2] at a; rw [h3, h4] at b; exact lt_asymm a b
  · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)

theorem star {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hsq : ∀ a b c d : Fin n, a ≠ b → c ≠ d → Adj E a c → Adj E a d → Adj E b c → ¬Adj E b d)
    (L R : Finset (Fin n)) (hcov : ∀ u ∈ L, ∀ v ∈ R, Adj E u v) : L.card ≤ 1 ∨ R.card ≤ 1 := by
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h.1
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 h.2
  exact hsq a b c d hab hcd (hcov a ha c hc) (hcov a ha d hd) (hcov b hb c hc) (hcov b hb d hd)

theorem decomp {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hsq : ∀ a b c d : Fin n, a ≠ b → c ≠ d → Adj E a c → Adj E a d → Adj E b c → ¬Adj E b d)
    (L R : Finset (Fin n)) (hL : L.Nonempty) (hR : R.Nonempty) (hd : Disjoint L R)
    (hcov : ∀ u ∈ L, ∀ v ∈ R, Adj E u v) :
    ∃ c : Fin n, ∃ S : Finset (Fin n), c ∉ S ∧ S.Nonempty ∧ L.card + R.card = S.card + 1 ∧
      (∀ u v, ((u ∈ L ∧ v ∈ R) ∨ (v ∈ L ∧ u ∈ R)) ↔ ((u = c ∧ v ∈ S) ∨ (v = c ∧ u ∈ S))) ∧
      (∀ x, (x ∈ L ∨ x ∈ R) ↔ (x = c ∨ x ∈ S)) := by
  rcases star hsq L R hcov with h | h
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (le_antisymm h (Finset.card_pos.2 hL))
    subst hc
    refine ⟨c, R, ?_, hR, by rw [Finset.card_singleton, Nat.add_comm], ?_, ?_⟩
    · exact Finset.disjoint_singleton_left.1 hd
    · intro u v; simp only [Finset.mem_singleton]
    · intro x; simp only [Finset.mem_singleton]
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (le_antisymm h (Finset.card_pos.2 hR))
    subst hc
    refine ⟨c, L, ?_, hL, by rw [Finset.card_singleton], ?_, ?_⟩
    · exact Finset.disjoint_singleton_right.1 hd
    · intro u v; simp only [Finset.mem_singleton]; tauto
    · intro x; simp only [Finset.mem_singleton]; tauto

theorem lower {n : ℕ} (E : Finset (Fin n × Fin n)) (cap : Fin n → ℕ) (B : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2)
    (hsq : ∀ a b c d : Fin n, a ≠ b → c ≠ d → Adj E a c → Adj E a d → Adj E b c → ¬Adj E b d)
    (H : Finset (Fin n))
    (hH : ∀ v (N : Finset (Fin n)), (∀ w, w ∈ N ↔ Adj E v w) → (v ∈ H ↔ cap v < N.card))
    (k : ℕ) (L R : Fin k → Finset (Fin n))
    (hv : ∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i))
    (hc : ∀ u v, Adj E u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i))
    (hk : ∀ v, ∀ S : Finset (Fin k), (∀ i, i ∈ S ↔ v ∈ L i ∨ v ∈ R i) → S.card ≤ cap v)
    (hB : ∑ i, ((L i).card + (R i).card) ≤ B) :
    (∀ T ⊆ H, ∀ F : Finset (Fin n × Fin n), (∀ e, e ∈ F ↔ e ∈ E ∧ e.1 ∈ T ∧ e.2 ∈ T) →
        F.card ≤ ∑ v ∈ T, (cap v - 1)) ∧
      ∃ C : Finset (Fin n), Disjoint C H ∧ (∀ e ∈ E, e.1 ∉ H → e.2 ∉ H → e.1 ∈ C ∨ e.2 ∈ C) ∧
        E.card + H.card + C.card ≤ B := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hA : ∀ u v, ¬ Adj E u v := fun u v h => by
      obtain ⟨i, _⟩ := (hc u v).1 h
      exact i.elim0
    have hE0 : E = ∅ := Finset.eq_empty_of_forall_notMem
      (fun e he => hA e.1 e.2 (Or.inl (by simpa using he)))
    have hH0 : H = ∅ := Finset.eq_empty_of_forall_notMem (fun v hv => by
      have := (hH v ∅ (fun w => by simp [hA v w])).1 hv
      simp at this)
    subst hE0 hH0
    refine ⟨fun T hT F hF => ?_, ∅, by simp, by simp, by simp⟩
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun e he => by simpa using ((hF e).1 he).1)
    simp [this]
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin n) := by
    obtain ⟨x, _⟩ := (hv ⟨0, by omega⟩).1
    exact ⟨x⟩
  have hblk : ∀ i, ∃ c : Fin n, ∃ S : Finset (Fin n), c ∉ S ∧ S.Nonempty ∧
      (L i).card + (R i).card = S.card + 1 ∧
      (∀ u v, ((u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ↔ ((u = c ∧ v ∈ S) ∨ (v = c ∧ u ∈ S))) ∧
      (∀ x, (x ∈ L i ∨ x ∈ R i) ↔ (x = c ∨ x ∈ S)) := by
    intro i
    exact decomp hsq (L i) (R i) (hv i).1 (hv i).2.1 (hv i).2.2
      (fun u hu v hv' => (hc u v).2 ⟨i, Or.inl ⟨hu, hv'⟩⟩)
  choose c S hcS hSne hcard hiff hmem using hblk
  have hasg : ∀ e ∈ E, ∃ i, ∃ w, w ∈ S i ∧ ((e.1 = c i ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = c i)) := by
    intro e he
    obtain ⟨i, hi⟩ := (hc e.1 e.2).1 (Or.inl (by simpa using he))
    rcases (hiff i e.1 e.2).1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, e.2, h2, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨i, e.1, h2, Or.inr ⟨rfl, h1⟩⟩
  choose! ai aw haw hae using hasg
  have inj : ∀ e ∈ E, ∀ e' ∈ E, ai e = ai e' → aw e = aw e' → e = e' := by
    intro e he e' he' h1 h2
    have h := hae e he
    rw [h1, h2] at h
    exact pair_inj (hE e he) (hE e' he') h (hae e' he')
  set Z := Finset.univ.image c with hZdef
  have hHZ : H ⊆ Z := by
    intro v hvH
    by_contra hvZ
    have hN : ∀ w, w ∈ Finset.univ.filter (fun w => Adj E v w) ↔ Adj E v w := by
      intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt := (hH v _ hN).1 hvH
    have hex : ∀ w ∈ Finset.univ.filter (fun w => Adj E v w), ∃ i, v ∈ S i ∧ w = c i := by
      intro w hw
      obtain ⟨i, hi⟩ := (hc v w).1 ((hN w).1 hw)
      rcases (hiff i v w).1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h1.symm⟩) hvZ
      · exact ⟨i, h2, h1⟩
    choose! g hg1 hg2 using hex
    have hle : (Finset.univ.filter (fun w => Adj E v w)).card ≤
        (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card := by
      apply Finset.card_le_card_of_injOn g
      · intro w hw
        rw [Finset.mem_coe] at hw
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hmem (g w) v).2 (Or.inr (hg1 w hw))⟩
      · intro w hw w' hw' h
        rw [Finset.mem_coe] at hw hw'
        calc w = c (g w) := hg2 w hw
          _ = c (g w') := by rw [h]
          _ = w' := (hg2 w' hw').symm
    have := hk v (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i))
      (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    omega
  have hsumS : E.card ≤ ∑ i, (S i).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun e => (⟨ai e, aw e⟩ : Σ _ : Fin k, Fin n))
    · intro e he
      rw [Finset.mem_coe] at he
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, haw e he⟩
    · intro e he e' he' h
      rw [Finset.mem_coe] at he he'
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact inj e he e' he' h.1 h.2
  have hZ : Z.card ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := c)
    simpa using this
  have hcost : ∑ i, ((L i).card + (R i).card) = ∑ i, (S i).card + k := by
    rw [Finset.sum_congr rfl (fun i _ => hcard i), Finset.sum_add_distrib]
    simp
  refine ⟨?_, Z \ H, Finset.sdiff_disjoint, ?_, ?_⟩
  · intro T hT F hF
    have hcapT : ∀ v ∈ T, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ cap v - 1 := by
      intro v hv
      obtain ⟨i0, -, hi0⟩ := Finset.mem_image.1 (hHZ (hT hv))
      have h1 := hk v (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i))
        (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      have h2 : insert i0 (Finset.univ.filter (fun i => v ∈ S i)) ⊆
          Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i) := by
        intro i hi
        rw [Finset.mem_insert, Finset.mem_filter] at hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hi with hi | ⟨-, hi⟩
        · rw [hi]; exact (hmem i0 v).2 (Or.inl hi0.symm)
        · exact (hmem i v).2 (Or.inr hi)
      have h3 : i0 ∉ Finset.univ.filter (fun i => v ∈ S i) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        rw [← hi0] at h
        exact hcS i0 h
      have := Finset.card_le_card h2
      rw [Finset.card_insert_of_notMem h3] at this
      omega
    calc F.card ≤ (T.sigma (fun v => Finset.univ.filter (fun i => v ∈ S i))).card := by
          apply Finset.card_le_card_of_injOn (fun e => (⟨aw e, ai e⟩ : Σ _ : Fin n, Fin k))
          · intro e he
            rw [Finset.mem_coe] at he
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
            obtain ⟨heE, h1, h2⟩ := (hF e).1 he
            refine ⟨?_, Finset.mem_univ _, haw e heE⟩
            rcases hae e heE with ⟨_, h4⟩ | ⟨h3, _⟩
            · show aw e ∈ T
              rw [← h4]; exact h2
            · show aw e ∈ T
              rw [← h3]; exact h1
          · intro e he e' he' h
            rw [Finset.mem_coe] at he he'
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact inj e ((hF e).1 he).1 e' ((hF e').1 he').1 h.2 h.1
      _ = ∑ v ∈ T, (Finset.univ.filter (fun i => v ∈ S i)).card := Finset.card_sigma _ _
      _ ≤ ∑ v ∈ T, (cap v - 1) := Finset.sum_le_sum hcapT
  · intro e he h1 h2
    have hm : c (ai e) ∈ Z := Finset.mem_image.2 ⟨ai e, Finset.mem_univ _, rfl⟩
    rcases hae e he with ⟨h3, _⟩ | ⟨_, h4⟩
    · left; rw [Finset.mem_sdiff, h3]; exact ⟨hm, h3 ▸ h1⟩
    · right; rw [Finset.mem_sdiff, h4]; exact ⟨hm, h4 ▸ h2⟩
  · have := Finset.card_sdiff_add_card_eq_card hHZ
    omega


theorem orient {n : ℕ} (E : Finset (Fin n × Fin n)) (cap : Fin n → ℕ) (H : Finset (Fin n))
    (hall : ∀ T ⊆ H, ∀ F : Finset (Fin n × Fin n), (∀ e, e ∈ F ↔ e ∈ E ∧ e.1 ∈ T ∧ e.2 ∈ T) →
        F.card ≤ ∑ v ∈ T, (cap v - 1)) :
    ∃ lf : Fin n × Fin n → Fin n, (∀ e, lf e = e.1 ∨ lf e = e.2) ∧
      ∀ v, ((E.filter (fun e => e.1 ∈ H ∧ e.2 ∈ H)).filter (fun e => lf e = v)).card ≤ cap v - 1 := by
  classical
  set I := E.filter (fun e => e.1 ∈ H ∧ e.2 ∈ H) with hI
  let sl : Fin n → Finset (Σ _ : Fin n, ℕ) := fun v =>
    ({v} : Finset (Fin n)).sigma (fun w => Finset.range (cap w - 1))
  have hsl : ∀ v (p : Σ _ : Fin n, ℕ), p ∈ sl v ↔ p.1 = v ∧ p.2 < cap p.1 - 1 := by
    intro v p
    simp only [sl, Finset.mem_sigma, Finset.mem_singleton, Finset.mem_range]
  let t : I → Finset (Σ _ : Fin n, ℕ) := fun e => sl e.1.1 ∪ sl e.1.2
  have hHall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    set W := s.image (fun e => e.1.1) ∪ s.image (fun e => e.1.2) with hW
    have hWH : W ⊆ H := by
      intro v hv
      rw [hW, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
      rcases hv with ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
      · exact ((Finset.mem_filter.1 e.2).2).1
      · exact ((Finset.mem_filter.1 e.2).2).2
    have hF := hall W hWH (E.filter (fun e => e.1 ∈ W ∧ e.2 ∈ W)) (fun e => Finset.mem_filter)
    have hs : s.card ≤ (E.filter (fun e => e.1 ∈ W ∧ e.2 ∈ W)).card := by
      apply Finset.card_le_card_of_injOn (fun e => e.1)
      · intro e he
        rw [Finset.mem_coe] at he
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨(Finset.mem_filter.1 e.2).1, ?_, ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      · intro a _ b _ h
        exact Subtype.ext h
    have hsub : W.sigma (fun w => Finset.range (cap w - 1)) ⊆ s.biUnion t := by
      intro p hp
      rw [Finset.mem_sigma, Finset.mem_range] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [Finset.mem_biUnion]
      rw [hW, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp1
      rcases hp1 with ⟨e, he, h⟩ | ⟨e, he, h⟩
      · refine ⟨e, he, ?_⟩
        exact Finset.mem_union_left _ ((hsl _ p).2 ⟨h.symm, hp2⟩)
      · refine ⟨e, he, ?_⟩
        exact Finset.mem_union_right _ ((hsl _ p).2 ⟨h.symm, hp2⟩)
    calc s.card ≤ _ := hs
      _ ≤ _ := hF
      _ = (W.sigma (fun w => Finset.range (cap w - 1))).card := by
          rw [Finset.card_sigma]; simp only [Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  have hft' : ∀ e : I, ((f e).1 = e.1.1 ∨ (f e).1 = e.1.2) ∧ (f e).2 < cap (f e).1 - 1 := by
    intro e
    have := hft e
    simp only [t, Finset.mem_union, hsl] at this
    tauto
  refine ⟨fun e => if he : e ∈ I then (f ⟨e, he⟩).1 else e.1, ?_, ?_⟩
  · intro e
    beta_reduce
    by_cases he : e ∈ I
    · rw [dif_pos he]
      exact (hft' ⟨e, he⟩).1
    · rw [dif_neg he]
      exact Or.inl rfl
  · intro v
    calc _ ≤ (Finset.range (cap v - 1)).card := by
          apply Finset.card_le_card_of_injOn (fun e => if he : e ∈ I then (f ⟨e, he⟩).2 else 0)
          · intro e he
            rw [Finset.mem_coe, Finset.mem_filter] at he
            obtain ⟨heI, hv⟩ := he
            beta_reduce at hv
            rw [dif_pos heI] at hv
            rw [Finset.mem_coe, Finset.mem_range]
            show (if he : e ∈ I then (f ⟨e, he⟩).2 else 0) < cap v - 1
            rw [dif_pos heI, ← hv]
            exact (hft' ⟨e, heI⟩).2
          · intro a ha b hb h
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            obtain ⟨haI, hav⟩ := ha
            obtain ⟨hbI, hbv⟩ := hb
            beta_reduce at hav hbv h
            rw [dif_pos haI] at hav
            rw [dif_pos hbI] at hbv
            simp only [dif_pos haI, dif_pos hbI] at h
            have : f ⟨a, haI⟩ = f ⟨b, hbI⟩ := by
              apply Sigma.ext
              · rw [hav, hbv]
              · exact heq_of_eq h
            exact congrArg Subtype.val (hfi this)
      _ = cap v - 1 := Finset.card_range _

theorem construct {n : ℕ} (E : Finset (Fin n × Fin n)) (cap : Fin n → ℕ) (B : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2) (cen oth : Fin n × Fin n → Fin n)
    (hco : ∀ e ∈ E, (cen e = e.1 ∧ oth e = e.2) ∨ (cen e = e.2 ∧ oth e = e.1))
    (hcap : ∀ v, (E.filter (fun e => oth e = v)).card ≤ cap v ∧
      (v ∈ E.image cen → (E.filter (fun e => oth e = v)).card + 1 ≤ cap v))
    (hB : E.card + (E.image cen).card ≤ B) :
    ∃ k : ℕ, ∃ L R : Fin k → Finset (Fin n),
      (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i)) ∧
      (∀ u v, Adj E u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ∧
      (∀ v, ∀ S : Finset (Fin k), (∀ i, i ∈ S ↔ v ∈ L i ∨ v ∈ R i) → S.card ≤ cap v) ∧
      ∑ i, ((L i).card + (R i).card) ≤ B := by
  classical
  set Z := E.image cen with hZ
  set R0 : Fin n → Finset (Fin n) := fun z => (E.filter (fun e => cen e = z)).image oth with hR0
  have hR0m : ∀ z x, x ∈ R0 z ↔ ∃ e ∈ E, cen e = z ∧ oth e = x := by
    intro z x
    simp only [hR0, Finset.mem_image, Finset.mem_filter, and_assoc]
  have hne : ∀ e ∈ E, cen e ≠ oth e := by
    intro e he h
    have := hE e he
    rcases hco e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h; rw [h] at this; exact lt_irrefl _ this
    · rw [h1, h2] at h; rw [h] at this; exact lt_irrefl _ this
  set eZ := Z.equivFin with heZ
  set z : Fin Z.card → Fin n := fun i => (eZ.symm i).1 with hzdef
  have hzZ : ∀ i, z i ∈ Z := fun i => (eZ.symm i).2
  have hzinj : ∀ i j, z i = z j → i = j := by
    intro i j h
    exact eZ.symm.injective (Subtype.ext h)
  have hzsurj : ∀ x ∈ Z, ∃ i, z i = x := by
    intro x hx
    refine ⟨eZ ⟨x, hx⟩, ?_⟩
    simp only [hzdef, Equiv.symm_apply_apply]
  have hedge : ∀ e ∈ E, ∃ i, (e.1 = z i ∧ e.2 ∈ R0 (z i)) ∨ (e.2 = z i ∧ e.1 ∈ R0 (z i)) := by
    intro e he
    obtain ⟨i, hi⟩ := hzsurj (cen e) (Finset.mem_image_of_mem cen he)
    refine ⟨i, ?_⟩
    rw [hi]
    rcases hco e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, (hR0m _ _).2 ⟨e, he, rfl, h2⟩⟩
    · exact Or.inr ⟨h1.symm, (hR0m _ _).2 ⟨e, he, rfl, h2⟩⟩
  refine ⟨Z.card, fun i => {z i}, fun i => R0 (z i), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · obtain ⟨e, he, hce⟩ := Finset.mem_image.1 (hzZ i)
      exact ⟨oth e, (hR0m _ _).2 ⟨e, he, hce, rfl⟩⟩
    · rw [Finset.disjoint_singleton_left, hR0m]
      rintro ⟨e, he, h1, h2⟩
      exact hne e he (h1.trans h2.symm)
  · intro u v
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨i, hi⟩ := hedge _ h
        refine ⟨i, ?_⟩
        simp only [Finset.mem_singleton]
        exact hi
      · obtain ⟨i, hi⟩ := hedge _ h
        refine ⟨i, ?_⟩
        simp only [Finset.mem_singleton]
        exact hi.symm
    · rintro ⟨i, hi⟩
      simp only [Finset.mem_singleton] at hi
      have key : ∀ a b, a = z i → b ∈ R0 (z i) → Adj E a b := by
        intro a b ha hb
        obtain ⟨e, he, h1, h2⟩ := (hR0m _ _).1 hb
        rw [← ha] at h1
        rcases hco e he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · left
          have : e = (a, b) := Prod.ext (h3.symm.trans h1) (h4.symm.trans h2)
          rw [← this]; exact he
        · right
          have : e = (b, a) := Prod.ext (h4.symm.trans h2) (h3.symm.trans h1)
          rw [← this]; exact he
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact key u v h1 h2
      · have := key v u h1 h2
        rcases this with h | h
        · exact Or.inr h
        · exact Or.inl h
  · intro v S hS
    set Fv := E.filter (fun e => oth e = v) with hFv
    set S1 := Finset.univ.filter (fun i => z i = v) with hS1
    set S2 := Finset.univ.filter (fun i => v ∈ R0 (z i)) with hS2
    have hsub : S ⊆ S1 ∪ S2 := by
      intro i hi
      rw [hS i, Finset.mem_singleton] at hi
      rw [Finset.mem_union, hS1, hS2, Finset.mem_filter, Finset.mem_filter]
      rcases hi with hi | hi
      · exact Or.inl ⟨Finset.mem_univ _, hi.symm⟩
      · exact Or.inr ⟨Finset.mem_univ _, hi⟩
    have hS2c : S2.card ≤ Fv.card := by
      have hex : ∀ i ∈ S2, ∃ e ∈ E, cen e = z i ∧ oth e = v := by
        intro i hi
        rw [hS2, Finset.mem_filter] at hi
        exact (hR0m _ _).1 hi.2
      haveI : Nonempty (Fin n) := ⟨v⟩
      choose! g hg1 hg2 hg3 using hex
      apply Finset.card_le_card_of_injOn g
      · intro i hi
        rw [Finset.mem_coe] at hi
        rw [Finset.mem_coe, hFv, Finset.mem_filter]
        exact ⟨hg1 i hi, hg3 i hi⟩
      · intro i hi j hj h
        rw [Finset.mem_coe] at hi hj
        apply hzinj
        rw [← hg2 i hi, ← hg2 j hj, h]
    have hS1c : S1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [hS1, Finset.mem_filter] at hi hj
      exact hzinj i j (hi.2.trans hj.2.symm)
    have hcu := Finset.card_le_card hsub
    have hcu2 := Finset.card_union_le S1 S2
    by_cases hvZ : v ∈ Z
    · have := (hcap v).2 hvZ
      rw [← hFv] at this
      omega
    · have hS1e : S1.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [hS1, Finset.mem_filter] at hi
        exact hvZ (hi.2 ▸ hzZ i)
      have := (hcap v).1
      rw [← hFv] at this
      omega
  · have h1 : ∑ i, (({z i} : Finset (Fin n)).card + (R0 (z i)).card) =
        ∑ x ∈ Z, (1 + (R0 x).card) := by
      simp only [Finset.card_singleton]
      rw [← Finset.sum_coe_sort Z (fun x => 1 + (R0 x).card)]
      exact Equiv.sum_comp eZ.symm (fun x : Z => 1 + (R0 x.1).card)
    have h2 : ∑ x ∈ Z, (R0 x).card ≤ ∑ x ∈ Z, (E.filter (fun e => cen e = x)).card :=
      Finset.sum_le_sum (fun x _ => Finset.card_image_le)
    have h3 := Finset.card_eq_sum_card_image cen E
    rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hZ] at h3
    omega

theorem upper {n : ℕ} (E : Finset (Fin n × Fin n)) (cap : Fin n → ℕ) (B : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2) (hcap1 : ∀ v, 1 ≤ cap v) (H : Finset (Fin n))
    (hH : ∀ v (N : Finset (Fin n)), (∀ w, w ∈ N ↔ Adj E v w) → (v ∈ H ↔ cap v < N.card))
    (hall : ∀ T ⊆ H, ∀ F : Finset (Fin n × Fin n), (∀ e, e ∈ F ↔ e ∈ E ∧ e.1 ∈ T ∧ e.2 ∈ T) →
        F.card ≤ ∑ v ∈ T, (cap v - 1))
    (C : Finset (Fin n)) (hCH : Disjoint C H)
    (hC : ∀ e ∈ E, e.1 ∉ H → e.2 ∉ H → e.1 ∈ C ∨ e.2 ∈ C)
    (hB : E.card + H.card + C.card ≤ B) :
    ∃ k : ℕ, ∃ L R : Fin k → Finset (Fin n),
      (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i)) ∧
      (∀ u v, Adj E u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ∧
      (∀ v, ∀ S : Finset (Fin k), (∀ i, i ∈ S ↔ v ∈ L i ∨ v ∈ R i) → S.card ≤ cap v) ∧
      ∑ i, ((L i).card + (R i).card) ≤ B := by
  classical
  obtain ⟨lf, hlf, hlfc⟩ := orient E cap H hall
  set cen : Fin n × Fin n → Fin n := fun e =>
    if e.1 ∈ H ∧ e.2 ∈ H then (if lf e = e.1 then e.2 else e.1)
    else if e.1 ∈ H then e.1 else if e.2 ∈ H then e.2 else if e.1 ∈ C then e.1 else e.2 with hcen
  set oth : Fin n × Fin n → Fin n := fun e => if cen e = e.1 then e.2 else e.1 with hoth
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := fun e he => ne_of_lt (hE e he)
  have hc12 : ∀ e, cen e = e.1 ∨ cen e = e.2 := by
    intro e
    simp only [hcen]
    split_ifs <;> simp
  have hco : ∀ e ∈ E, (cen e = e.1 ∧ oth e = e.2) ∨ (cen e = e.2 ∧ oth e = e.1) := by
    intro e he
    by_cases h : cen e = e.1
    · left
      refine ⟨h, ?_⟩
      simp only [hoth]
      rw [if_pos h]
    · right
      refine ⟨(hc12 e).resolve_left h, ?_⟩
      simp only [hoth]
      rw [if_neg h]
  have hcenHC : ∀ e ∈ E, cen e ∈ H ∪ C := by
    intro e he
    rw [Finset.mem_union]
    simp only [hcen]
    by_cases h1 : e.1 ∈ H <;> by_cases h2 : e.2 ∈ H
    · rw [if_pos ⟨h1, h2⟩]
      left
      split_ifs <;> assumption
    · rw [if_neg (fun h => h2 h.2), if_pos h1]
      exact Or.inl h1
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_pos h2]
      exact Or.inl h2
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2]
      split_ifs with h3
      · exact Or.inr h3
      · exact Or.inr ((hC e he h1 h2).resolve_left h3)
  have hothH : ∀ e ∈ E, oth e ∈ H → (e.1 ∈ H ∧ e.2 ∈ H) ∧ lf e = oth e := by
    intro e he hoH
    have hb : e.1 ∈ H ∧ e.2 ∈ H := by
      by_contra hb
      rcases hco e he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h4] at hoH
        apply hb
        refine ⟨?_, hoH⟩
        by_contra h1
        have : cen e = e.2 := by
          simp only [hcen]
          rw [if_neg hb, if_neg h1, if_pos hoH]
        exact hne e he (h3.symm.trans this)
      · rw [h4] at hoH
        have : cen e = e.1 := by
          simp only [hcen]
          rw [if_neg hb, if_pos hoH]
        exact hne e he (this.symm.trans h3)
    refine ⟨hb, ?_⟩
    have hcb : cen e = if lf e = e.1 then e.2 else e.1 := by
      simp only [hcen]
      rw [if_pos hb]
    by_cases h : lf e = e.1
    · rw [if_pos h] at hcb
      rcases hco e he with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact absurd (h3.symm.trans hcb) (hne e he)
      · rw [h4, h]
    · rw [if_neg h] at hcb
      have h' := (hlf e).resolve_left h
      rcases hco e he with ⟨_, h4⟩ | ⟨h3, _⟩
      · rw [h4, h']
      · exact absurd (hcb.symm.trans h3) (hne e he)
  apply construct E cap B hE cen oth hco
  · intro v
    by_cases hv : v ∈ H
    · have hsub : E.filter (fun e => oth e = v) ⊆
          (E.filter (fun e => e.1 ∈ H ∧ e.2 ∈ H)).filter (fun e => lf e = v) := by
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨heE, hev⟩ := he
        have := hothH e heE (hev ▸ hv)
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨heE, this.1⟩, this.2.trans hev⟩
      have h1 := Finset.card_le_card hsub
      have h2 := hlfc v
      have h3 := hcap1 v
      exact ⟨by omega, fun _ => by omega⟩
    · set N := Finset.univ.filter (fun w => Adj E v w) with hN
      have hNm : ∀ w, w ∈ N ↔ Adj E v w := by
        intro w
        rw [hN, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      have hdeg : N.card ≤ cap v := by
        have := hH v N hNm
        exact not_lt.1 (fun h => hv (this.2 h))
      set G := E.filter (fun e => e.1 = v ∨ e.2 = v) with hG
      have key : ∀ e : Fin n × Fin n, (e.1 = v ∨ e.2 = v) →
          (e.1 = v ∧ e.2 = (if e.1 = v then e.2 else e.1)) ∨
            (e.1 = (if e.1 = v then e.2 else e.1) ∧ e.2 = v) := by
        intro e he
        by_cases h1 : e.1 = v
        · left; rw [if_pos h1]; exact ⟨h1, rfl⟩
        · right; rw [if_neg h1]; exact ⟨rfl, he.resolve_left h1⟩
      have hGN : G.card ≤ N.card := by
        apply Finset.card_le_card_of_injOn (fun e => if e.1 = v then e.2 else e.1)
        · intro e he
          rw [Finset.mem_coe, hG, Finset.mem_filter] at he
          rw [Finset.mem_coe, hNm]
          obtain ⟨heE, h⟩ := he
          beta_reduce
          by_cases h1 : e.1 = v
          · rw [if_pos h1]
            left
            rw [← h1]
            exact heE
          · rw [if_neg h1]
            right
            have h2 := h.resolve_left h1
            rw [← h2]
            exact heE
        · intro a ha b hb h
          rw [Finset.mem_coe, hG, Finset.mem_filter] at ha hb
          beta_reduce at h
          have kb := key b hb.2
          rw [← h] at kb
          exact pair_inj (hE a ha.1) (hE b hb.1) (key a ha.2) kb
      have hFG : E.filter (fun e => oth e = v) ⊆ G := by
        intro e he
        rw [Finset.mem_filter] at he
        rw [hG, Finset.mem_filter]
        refine ⟨he.1, ?_⟩
        rcases hco e he.1 with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr (h.symm.trans he.2)
        · exact Or.inl (h.symm.trans he.2)
      refine ⟨le_trans (Finset.card_le_card hFG) (hGN.trans hdeg), fun hvZ => ?_⟩
      obtain ⟨e0, he0, hce0⟩ := Finset.mem_image.1 hvZ
      have h0 : e0 ∉ E.filter (fun e => oth e = v) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        rcases hco e0 he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne e0 he0 (h1.symm.trans (hce0.trans (h.symm.trans h2)))
        · exact hne e0 he0 (h2.symm.trans (h.trans (hce0.symm.trans h1)))
      have hins : insert e0 (E.filter (fun e => oth e = v)) ⊆ G := by
        intro e he
        rw [Finset.mem_insert] at he
        rcases he with he | he
        · rw [he, hG, Finset.mem_filter]
          refine ⟨he0, ?_⟩
          rcases hco e0 he0 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl (h1.symm.trans hce0)
          · exact Or.inr (h1.symm.trans hce0)
        · exact hFG he
      have := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem h0] at this
      omega
  · have hZ : (E.image cen).card ≤ H.card + C.card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le H C)
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      exact hcenHC e he
    omega

theorem mem_filter_g {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

end PEqualNP.Outside.L_lib_2843

theorem PEqualNP.Outside.L_lib_2843 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ (E : Finset (V × V)) (cap : V → Nat) (B : Nat),
  (∀ e ∈ E, e.1 < e.2) → (∀ v, 1 ≤ cap v) →
  let adj := fun u v : V => (u,v) ∈ E ∨ (v,u) ∈ E
  (∀ a b c d, a ≠ b → c ≠ d → adj a c → adj a d → adj b c → ¬adj b d) →
  let realizes := fun (A : V → V → Prop) (cap : V → Nat) (budget : Nat) =>
    ∃ k : Nat, ∃ L R : Fin k → Finset V,
      (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i)) ∧
      (∀ u v, A u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ∧
      (∀ v, (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card ≤ cap v) ∧
      Finset.univ.sum (fun i => (L i).card + (R i).card) ≤ budget
  let H := Finset.univ.filter (fun v => cap v < (Finset.univ.filter (adj v)).card)
  realizes adj cap B ↔
    (∀ T ⊆ H, (E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)).card ≤ T.sum (fun v => cap v - 1)) ∧
    ∃ C : Finset V, Disjoint C H ∧ (∀ e ∈ E, e.1 ∉ H → e.2 ∉ H → e.1 ∈ C ∨ e.2 ∈ C) ∧
      E.card + H.card + C.card ≤ B) := by
  intro n V E cap B hE hcap adj hsq realizes H
  have hHm : ∀ v, v ∈ H ↔ _ := fun v => by
    simp only [H]
    exact PEqualNP.Outside.L_lib_2843.mem_filter_g.trans (and_iff_right (Finset.mem_univ v))
  have hHN : ∀ v (N : Finset (Fin n)), (∀ w, w ∈ N ↔ PEqualNP.Outside.L_lib_2843.Adj E v w) →
      (v ∈ H ↔ cap v < N.card) := by
    intro v N hN
    rw [hHm v]
    refine Iff.of_eq (congrArg (cap v < ·) (congrArg Finset.card ?_))
    ext w
    rw [PEqualNP.Outside.L_lib_2843.mem_filter_g, hN]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  clear_value H
  constructor
  · intro hr
    obtain ⟨k, L, R, hv, hc, hk, hB⟩ := hr
    obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_lib_2843.lower E cap B hE hsq H hHN k L R hv hc
      (fun v S hS => by
        have h := hk v
        convert h using 2
        ext i
        rw [hS, PEqualNP.Outside.L_lib_2843.mem_filter_g]
        exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩) hB
    exact ⟨fun T hT => h1 T hT _ (fun e => PEqualNP.Outside.L_lib_2843.mem_filter_g), h2⟩
  · rintro ⟨h1, C, hC1, hC2, hC3⟩
    obtain ⟨k, L, R, hv, hc, hk, hB⟩ := PEqualNP.Outside.L_lib_2843.upper E cap B hE hcap H hHN
      (fun T hT F hF => by
        have h := h1 T hT
        convert h using 2
        ext e
        rw [hF, PEqualNP.Outside.L_lib_2843.mem_filter_g]) C hC1 hC2 hC3
    exact ⟨k, L, R, hv, hc, fun v => hk v _ (fun i => by
      rw [PEqualNP.Outside.L_lib_2843.mem_filter_g]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩), hB⟩
