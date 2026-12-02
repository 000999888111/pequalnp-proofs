import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_545

open Classical in
noncomputable def HX {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (X : Finset (Fin m)) : Prop :=
  ∀ S : Finset (Fin n),
    S.card ≤ (N S ∪ (X.filter (fun i => act i ∧ ro i ∈ S)).image co).card

def crs {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i : Fin m) (S : Finset (Fin n)) : Prop :=
  act i ∧ ro i ∈ S ∧ co i ∉ N S

open Classical in
noncomputable def nbB {n : ℕ} (B : Fin n → Fin n → Prop) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun c => ∃ r ∈ S, B r c)

lemma nbB_union {n : ℕ} (B : Fin n → Fin n → Prop) (S T : Finset (Fin n)) :
    nbB B (S ∪ T) = nbB B S ∪ nbB B T := by
  classical
  ext c
  simp only [nbB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨r, hr | hr, hb⟩
    · exact Or.inl ⟨r, hr, hb⟩
    · exact Or.inr ⟨r, hr, hb⟩
  · rintro (⟨r, hr, hb⟩ | ⟨r, hr, hb⟩)
    · exact ⟨r, Or.inl hr, hb⟩
    · exact ⟨r, Or.inr hr, hb⟩

open Classical in
lemma h_biUnion {n m : ℕ} (B : Fin n → Fin n → Prop) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (X : Finset (Fin m)) (S : Finset (Fin n)) :
    S.biUnion (fun r => Finset.univ.filter
      (fun c => B r c ∨ ∃ i ∈ X, act i ∧ ro i = r ∧ co i = c)) =
      nbB B S ∪ (X.filter (fun i => act i ∧ ro i ∈ S)).image co := by
  classical
  ext c
  simp only [nbB, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, hb | ⟨i, hi, ha, rfl, rfl⟩⟩
    · exact Or.inl ⟨r, hr, hb⟩
    · exact Or.inr ⟨i, ⟨hi, ha, hr⟩, rfl⟩
  · rintro (⟨r, hr, hb⟩ | ⟨i, ⟨hi, ha, hr⟩, rfl⟩)
    · exact ⟨r, hr, Or.inl hb⟩
    · exact ⟨ro i, hr, Or.inr ⟨i, hi, ha, rfl, rfl⟩⟩

lemma hall_iff {n m : ℕ} (B : Fin n → Fin n → Prop) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (X : Finset (Fin m)) :
    (∃ p : Equiv.Perm (Fin n), ∀ r, B r (p r) ∨ ∃ i ∈ X, act i ∧ ro i = r ∧ co i = p r) ↔
      HX (nbB B) act ro co X := by
  classical
  have key := Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun r : Fin n => Finset.univ.filter
      (fun c => B r c ∨ ∃ i ∈ X, act i ∧ ro i = r ∧ co i = c))
  have hx : HX (nbB B) act ro co X ↔ ∀ S : Finset (Fin n), S.card ≤ (S.biUnion (fun r =>
      Finset.univ.filter (fun c => B r c ∨ ∃ i ∈ X, act i ∧ ro i = r ∧ co i = c))).card := by
    unfold HX
    refine forall_congr' (fun S => ?_)
    rw [h_biUnion B act ro co X S]
  rw [hx, key]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, p.injective, fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp r
  · rintro ⟨f, hf, hm⟩
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun r => ?_⟩
    have := hm r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    simpa using this

open Classical in
lemma h_mem {n m : ℕ} (act : Fin m → Prop) (ro co : Fin m → Fin n) (i j : Fin m)
    (S : Finset (Fin n)) (c : Fin n) :
    c ∈ ((({i, j} : Finset (Fin m)).filter (fun k => act k ∧ ro k ∈ S)).image co) ↔
      (act i ∧ ro i ∈ S ∧ co i = c) ∨ (act j ∧ ro j ∈ S ∧ co j = c) := by
  classical
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, ⟨rfl | rfl, ha, hr⟩, rfl⟩
    · exact Or.inl ⟨ha, hr, rfl⟩
    · exact Or.inr ⟨ha, hr, rfl⟩
  · rintro (⟨ha, hr, rfl⟩ | ⟨ha, hr, rfl⟩)
    · exact ⟨i, ⟨Or.inl rfl, ha, hr⟩, rfl⟩
    · exact ⟨j, ⟨Or.inr rfl, ha, hr⟩, rfl⟩

lemma h_get {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m) (h : HX N act ro co {i, j})
    (S T : Finset (Fin n))
    (hT : ∀ c, c ∈ N S ∨ (act i ∧ ro i ∈ S ∧ co i = c) ∨ (act j ∧ ro j ∈ S ∧ co j = c) →
      c ∈ T) : S.card ≤ T.card := by
  classical
  unfold HX at h
  refine le_trans ?_ (Finset.card_le_card (s := N S ∪
    ((({i, j} : Finset (Fin m)).filter (fun k => act k ∧ ro k ∈ S)).image co)) ?_)
  · convert h S using 2
  · intro c hc
    rw [Finset.mem_union, h_mem] at hc
    exact hT c hc

open Classical in
lemma h_put {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m)
    (S T : Finset (Fin n)) (hc : S.card ≤ T.card)
    (hT : ∀ c, c ∈ T →
      c ∈ N S ∨ (act i ∧ ro i ∈ S ∧ co i = c) ∨ (act j ∧ ro j ∈ S ∧ co j = c)) :
    S.card ≤ (N S ∪
      ((({i, j} : Finset (Fin m)).filter (fun k => act k ∧ ro k ∈ S)).image co)).card := by
  classical
  refine le_trans hc (Finset.card_le_card ?_)
  intro c hc
  rw [Finset.mem_union, h_mem]
  exact hT c hc

lemma pair_le {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m) (h : HX N act ro co {i, j})
    (S : Finset (Fin n)) : S.card ≤ (N S).card + 2 := by
  classical
  have h1 := h_get N act ro co i j h S (insert (co i) (insert (co j) (N S))) (by
    intro c hc
    simp only [Finset.mem_insert]
    rcases hc with hc | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact Or.inr (Or.inr hc)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
  have h2 := Finset.card_insert_le (co i) (insert (co j) (N S))
  have h3 := Finset.card_insert_le (co j) (N S)
  omega

lemma pair_nec1 {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m) (h : HX N act ro co {i, j})
    (S : Finset (Fin n)) (hS : (N S).card < S.card) :
    crs N act ro co i S ∨ crs N act ro co j S := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hi, hj⟩ := hcon
  have h1 := h_get N act ro co i j h S (N S) (by
    intro c hc
    rcases hc with hc | ⟨ha, hr, rfl⟩ | ⟨ha, hr, rfl⟩
    · exact hc
    · by_contra hn
      exact hi ⟨ha, hr, hn⟩
    · by_contra hn
      exact hj ⟨ha, hr, hn⟩)
  omega

lemma pair_nec2 {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m) (h : HX N act ro co {i, j})
    (S : Finset (Fin n)) (hS : (N S).card + 2 ≤ S.card) :
    crs N act ro co i S ∧ crs N act ro co j S ∧ co i ≠ co j := by
  classical
  have hone : ∀ d : Fin n, ¬ (∀ c, c ∈ N S ∨ (act i ∧ ro i ∈ S ∧ co i = c) ∨
      (act j ∧ ro j ∈ S ∧ co j = c) → c ∈ insert d (N S)) := by
    intro d hd
    have h1 := h_get N act ro co i j h S (insert d (N S)) hd
    have h2 := Finset.card_insert_le d (N S)
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra hi
    refine hone (co j) (fun c hc => ?_)
    simp only [Finset.mem_insert]
    rcases hc with hc | ⟨ha, hr, rfl⟩ | ⟨ha, hr, rfl⟩
    · exact Or.inr hc
    · right
      by_contra hn
      exact hi ⟨ha, hr, hn⟩
    · exact Or.inl rfl
  · by_contra hj
    refine hone (co i) (fun c hc => ?_)
    simp only [Finset.mem_insert]
    rcases hc with hc | ⟨ha, hr, rfl⟩ | ⟨ha, hr, rfl⟩
    · exact Or.inr hc
    · exact Or.inl rfl
    · right
      by_contra hn
      exact hj ⟨ha, hr, hn⟩
  · intro heq
    refine hone (co i) (fun c hc => ?_)
    simp only [Finset.mem_insert]
    rcases hc with hc | ⟨ha, hr, rfl⟩ | ⟨ha, hr, rfl⟩
    · exact Or.inr hc
    · exact Or.inl rfl
    · exact Or.inl heq.symm

lemma pair_suff {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n)) (act : Fin m → Prop)
    (ro co : Fin m → Fin n) (i j : Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (N S).card ∨
      (S.card ≤ (N S).card + 1 ∧ (crs N act ro co i S ∨ crs N act ro co j S)) ∨
      (S.card ≤ (N S).card + 2 ∧ crs N act ro co i S ∧ crs N act ro co j S ∧ co i ≠ co j)) :
    HX N act ro co {i, j} := by
  classical
  have goal : ∀ S : Finset (Fin n), S.card ≤ (N S ∪
      ((({i, j} : Finset (Fin m)).filter (fun k => act k ∧ ro k ∈ S)).image co)).card := by
    intro S
    rcases h S with h0 | ⟨h1, hc | hc⟩ | ⟨h2, hi, hj, hne⟩
    · exact h_put N act ro co i j S (N S) h0 (fun c hc => Or.inl hc)
    · obtain ⟨ha, hr, hn⟩ := hc
      refine h_put N act ro co i j S (insert (co i) (N S)) ?_ ?_
      · rw [Finset.card_insert_of_notMem hn]
        exact h1
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Or.inr (Or.inl ⟨ha, hr, rfl⟩)
        · exact Or.inl hc
    · obtain ⟨ha, hr, hn⟩ := hc
      refine h_put N act ro co i j S (insert (co j) (N S)) ?_ ?_
      · rw [Finset.card_insert_of_notMem hn]
        exact h1
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Or.inr (Or.inr ⟨ha, hr, rfl⟩)
        · exact Or.inl hc
    · obtain ⟨ha, hr, hn⟩ := hi
      obtain ⟨ha2, hr2, hn2⟩ := hj
      refine h_put N act ro co i j S (insert (co i) (insert (co j) (N S))) ?_ ?_
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hn2]
        · exact h2
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hne, hn⟩
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Or.inr (Or.inl ⟨ha, hr, rfl⟩)
        · rcases Finset.mem_insert.1 hc with rfl | hc
          · exact Or.inr (Or.inr ⟨ha2, hr2, rfl⟩)
          · exact Or.inl hc
  unfold HX
  intro S
  convert goal S using 2

lemma c1_mono {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (S T : Finset (Fin n)) (h : S ⊆ T) :
    N S ⊆ N T := by
  have h1 := hU S T
  rw [Finset.union_eq_right.2 h] at h1
  rw [h1]
  exact Finset.subset_union_left

lemma c1_tight {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T)
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 1) (S T : Finset (Fin n))
    (hS : S.card = (N S).card + 1) (hT : T.card = (N T).card + 1) :
    (S ∩ T).card = (N (S ∩ T)).card + 1 ∧ (S ∪ T).card = (N (S ∪ T)).card + 1 := by
  classical
  have h1 := Finset.card_union_add_card_inter S T
  have h2 := Finset.card_union_add_card_inter (N S) (N T)
  have h3 : (N (S ∩ T)).card ≤ (N S ∩ N T).card :=
    Finset.card_le_card (Finset.subset_inter (c1_mono N hU _ _ Finset.inter_subset_left)
      (c1_mono N hU _ _ Finset.inter_subset_right))
  have h4 := hle (S ∪ T)
  have h5 := hle (S ∩ T)
  rw [hU S T] at h4 ⊢
  omega

lemma core_one {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (act : Fin m → Prop) (ro co : Fin m → Fin n)
    (hirr : ∀ i, ¬ HX N act ro co {i, i})
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 1) :
    ∃ c : Fin m → Bool, ∀ i j, HX N act ro co {i, j} → c i ≠ c j := by
  classical
  by_cases ht : ∃ S : Finset (Fin n), S.card = (N S).card + 1
  · have hne : ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => S.card = (N S).card + 1)).Nonempty := by
      obtain ⟨S, hS⟩ := ht
      exact ⟨S, by simp [hS]⟩
    obtain ⟨Smin, hmin, hmin2⟩ := Finset.exists_min_image _ (fun S : Finset (Fin n) => S.card) hne
    obtain ⟨Smax, hmax, hmax2⟩ := Finset.exists_max_image _ (fun S : Finset (Fin n) => S.card) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin hmin2 hmax hmax2
    have hminsub : ∀ S : Finset (Fin n), S.card = (N S).card + 1 → Smin ⊆ S := by
      intro S hS
      have h1 := (c1_tight N hU hle Smin S hmin hS).1
      have h2 := hmin2 _ h1
      have h3 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left) h2
      rw [← h3]
      exact Finset.inter_subset_right
    have hmaxsub : ∀ S : Finset (Fin n), S.card = (N S).card + 1 → S ⊆ Smax := by
      intro S hS
      have h1 := (c1_tight N hU hle Smax S hmax hS).2
      have h2 := hmax2 _ h1
      have h3 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left) h2
      rw [h3]
      exact Finset.subset_union_right
    have key : ∀ k, crs N act ro co k Smin → crs N act ro co k Smax → False := by
      intro k h1 h2
      refine hirr k (pair_suff N act ro co k k (fun S => ?_))
      by_cases hS : S.card ≤ (N S).card
      · exact Or.inl hS
      · have hS2 : S.card = (N S).card + 1 := by
          have := hle S
          omega
        refine Or.inr (Or.inl ⟨hle S, Or.inl ⟨h1.1, hminsub S hS2 h1.2.1, fun hmem => ?_⟩⟩)
        exact h2.2.2 (c1_mono N hU _ _ (hmaxsub S hS2) hmem)
    refine ⟨fun i => decide (crs N act ro co i Smin), fun i j h => ?_⟩
    have h1 := pair_nec1 N act ro co i j h Smin (by omega)
    have h2 := pair_nec1 N act ro co i j h Smax (by omega)
    by_cases hi : crs N act ro co i Smin <;> by_cases hj : crs N act ro co j Smin
    · rcases h2 with h2 | h2
      · exact (key i hi h2).elim
      · exact (key j hj h2).elim
    · simp [hi, hj]
    · simp [hi, hj]
    · rcases h1 with h1 | h1
      · exact (hi h1).elim
      · exact (hj h1).elim
  · refine ⟨fun _ => false, fun i j _ => ?_⟩
    refine (hirr i (pair_suff N act ro co i i (fun S => Or.inl ?_))).elim
    have h1 := hle S
    have h2 : S.card ≠ (N S).card + 1 := fun h => ht ⟨S, h⟩
    omega

lemma c2_col {V : Type} (K P Q : V → Prop) (adj : V → V → Prop)
    (hK : ∀ i j, adj i j → K i ∧ K j)
    (hP : ∀ i j, P i → P j → ¬ adj i j) (hQ : ∀ i j, Q i → Q j → ¬ adj i j)
    (hPQ : ∀ i, K i → P i ∨ Q i) :
    ∃ c : V → Bool, ∀ i j, adj i j → c i ≠ c j := by
  classical
  refine ⟨fun i => decide (P i), fun i j h heq => ?_⟩
  have hiff : P i ↔ P j := by simpa using heq
  by_cases hi : P i
  · exact hP i j hi (hiff.1 hi) h
  · have hj : ¬ P j := fun hj => hi (hiff.2 hj)
    exact hQ i j ((hPQ i (hK i j h).1).resolve_left hi)
      ((hPQ j (hK i j h).2).resolve_left hj) h

lemma c2_caseS {V : Type} (K : V → Prop) (R C adj : V → V → Prop)
    (Rs : ∀ i j, R i j → R j i) (Rt : ∀ i j k, R i j → R j k → R i k)
    (Cs : ∀ i j, C i j → C j i) (Ct : ∀ i j k, C i j → C j k → C i k)
    (hadj : ∀ i j, adj i j ↔ K i ∧ K j ∧ ¬ R i j ∧ ¬ C i j)
    (htri : ∀ i j k, adj i j → adj j k → ¬ adj k i)
    (a b w1 w4 : V) (nRab : ¬ R a b) (nCab : ¬ C a b) (Kb : K b) (K1 : K w1) (K4 : K w4)
    (h1a : ¬ R w1 a) (h1b : ¬ R w1 b) (h4a : ¬ C w4 a) (h4b : ¬ C w4 b)
    (c1 : C w1 a) (r4 : R w4 a) : False :=
  htri w1 w4 b
    ((hadj _ _).2 ⟨K1, K4, fun h => h1a (Rt _ _ _ h r4), fun h => h4a (Ct _ _ _ (Cs _ _ h) c1)⟩)
    ((hadj _ _).2 ⟨K4, Kb, fun h => nRab (Rt _ _ _ (Rs _ _ r4) h), h4b⟩)
    ((hadj _ _).2 ⟨Kb, K1, fun h => h1b (Rs _ _ h), fun h => nCab (Cs _ _ (Ct _ _ _ h c1))⟩)

lemma c2_caseA {V : Type} (K : V → Prop) (R C adj : V → V → Prop)
    (Rs : ∀ i j, R i j → R j i) (Rt : ∀ i j k, R i j → R j k → R i k)
    (Cs : ∀ i j, C i j → C j i) (Ct : ∀ i j k, C i j → C j k → C i k)
    (hadj : ∀ i j, adj i j ↔ K i ∧ K j ∧ ¬ R i j ∧ ¬ C i j)
    (htri : ∀ i j k, adj i j → adj j k → ¬ adj k i)
    (a b w1 w3 w4 : V) (nRab : ¬ R a b) (nCab : ¬ C a b) (Ka : K a) (Kb : K b)
    (K1 : K w1) (K3 : K w3) (K4 : K w4)
    (h1a : ¬ R w1 a) (h1b : ¬ R w1 b) (h3a : ¬ C w3 a) (h3b : ¬ R w3 b)
    (h4a : ¬ C w4 a) (h4b : ¬ C w4 b)
    (c1 : C w1 a) (r4 : R w4 b) (h3 : R w3 a ∨ C w3 b) : False := by
  have a14 : adj w1 w4 := (hadj _ _).2
    ⟨K1, K4, fun h => h1b (Rt _ _ _ h r4), fun h => h4a (Ct _ _ _ (Cs _ _ h) c1)⟩
  rcases h3 with r3 | c3
  · have a31 : adj w3 w1 := (hadj _ _).2
      ⟨K3, K1, fun h => h1a (Rt _ _ _ (Rs _ _ h) r3), fun h => h3a (Ct _ _ _ h c1)⟩
    by_cases c34 : C w3 w4
    · exact htri w3 w1 b a31
        ((hadj _ _).2 ⟨K1, Kb, h1b, fun h => nCab (Ct _ _ _ (Cs _ _ c1) h)⟩)
        ((hadj _ _).2 ⟨Kb, K3, fun h => h3b (Rs _ _ h),
          fun h => h4b (Ct _ _ _ (Cs _ _ c34) (Cs _ _ h))⟩)
    · exact htri w3 w1 w4 a31 a14
        ((hadj _ _).2 ⟨K4, K3, fun h => h3b (Rt _ _ _ (Rs _ _ h) r4), fun h => c34 (Cs _ _ h)⟩)
  · have a43 : adj w4 w3 := (hadj _ _).2
      ⟨K4, K3, fun h => h3b (Rt _ _ _ (Rs _ _ h) r4), fun h => h4b (Ct _ _ _ h c3)⟩
    by_cases r31 : R w3 w1
    · exact htri w3 a w4
        ((hadj _ _).2 ⟨K3, Ka, fun h => h1a (Rt _ _ _ (Rs _ _ r31) h), h3a⟩)
        ((hadj _ _).2 ⟨Ka, K4, fun h => nRab (Rt _ _ _ h r4), fun h => h4a (Cs _ _ h)⟩) a43
    · exact htri w3 w1 w4
        ((hadj _ _).2 ⟨K3, K1, r31, fun h => h3a (Ct _ _ _ h c1)⟩) a14 a43

lemma comb {V : Type} (K : V → Prop) (R C adj : V → V → Prop)
    (Rs : ∀ i j, R i j → R j i) (Rt : ∀ i j k, R i j → R j k → R i k)
    (Cs : ∀ i j, C i j → C j i) (Ct : ∀ i j k, C i j → C j k → C i k)
    (hadj : ∀ i j, adj i j ↔ K i ∧ K j ∧ ¬ R i j ∧ ¬ C i j)
    (htri : ∀ i j k, adj i j → adj j k → ¬ adj k i) :
    ∃ c : V → Bool, ∀ i j, adj i j → c i ≠ c j := by
  classical
  by_cases hex : ∃ a b, adj a b
  swap
  · exact ⟨fun _ => false, fun i j h => (hex ⟨i, j, h⟩).elim⟩
  obtain ⟨a, b, hab⟩ := hex
  obtain ⟨Ka, Kb, nRab, nCab⟩ := (hadj a b).1 hab
  have hKK : ∀ i j, adj i j → K i ∧ K j :=
    fun i j h => ⟨((hadj i j).1 h).1, ((hadj i j).1 h).2.1⟩
  have hPR : ∀ x i j, R i x → R j x → ¬ adj i j :=
    fun x i j h1 h2 h => ((hadj i j).1 h).2.2.1 (Rt _ _ _ h1 (Rs _ _ h2))
  have hPC : ∀ x i j, C i x → C j x → ¬ adj i j :=
    fun x i j h1 h2 h => ((hadj i j).1 h).2.2.2 (Ct _ _ _ h1 (Cs _ _ h2))
  by_contra hcon
  have e1 : ¬ ∀ i, K i → R i a ∨ R i b := fun h => hcon
    (c2_col K (fun i => R i a) (fun i => R i b) adj hKK (hPR a) (hPR b) h)
  have e2 : ¬ ∀ i, K i → R i a ∨ C i b := fun h => hcon
    (c2_col K (fun i => R i a) (fun i => C i b) adj hKK (hPR a) (hPC b) h)
  have e3 : ¬ ∀ i, K i → C i a ∨ R i b := fun h => hcon
    (c2_col K (fun i => C i a) (fun i => R i b) adj hKK (hPC a) (hPR b) h)
  have e4 : ¬ ∀ i, K i → C i a ∨ C i b := fun h => hcon
    (c2_col K (fun i => C i a) (fun i => C i b) adj hKK (hPC a) (hPC b) h)
  push Not at e1 e2 e3 e4
  obtain ⟨w1, K1, h1a, h1b⟩ := e1
  obtain ⟨w2, K2, h2a, h2b⟩ := e2
  obtain ⟨w3, K3, h3a, h3b⟩ := e3
  obtain ⟨w4, K4, h4a, h4b⟩ := e4
  have nRba : ¬ R b a := fun h => nRab (Rs _ _ h)
  have nCba : ¬ C b a := fun h => nCab (Cs _ _ h)
  have t1 : C w1 a ∨ C w1 b := by
    by_contra hn
    push Not at hn
    exact htri a b w1 hab
      ((hadj _ _).2 ⟨Kb, K1, fun h => h1b (Rs _ _ h), fun h => hn.2 (Cs _ _ h)⟩)
      ((hadj _ _).2 ⟨K1, Ka, h1a, hn.1⟩)
  have t4 : R w4 a ∨ R w4 b := by
    by_contra hn
    push Not at hn
    exact htri a b w4 hab
      ((hadj _ _).2 ⟨Kb, K4, fun h => hn.2 (Rs _ _ h), fun h => h4b (Cs _ _ h)⟩)
      ((hadj _ _).2 ⟨K4, Ka, hn.1, h4a⟩)
  have t3 : R w3 a ∨ C w3 b := by
    by_contra hn
    push Not at hn
    exact htri a b w3 hab
      ((hadj _ _).2 ⟨Kb, K3, fun h => h3b (Rs _ _ h), fun h => hn.2 (Cs _ _ h)⟩)
      ((hadj _ _).2 ⟨K3, Ka, hn.1, h3a⟩)
  have t2 : R w2 b ∨ C w2 a := by
    by_contra hn
    push Not at hn
    exact htri a b w2 hab
      ((hadj _ _).2 ⟨Kb, K2, fun h => hn.1 (Rs _ _ h), fun h => h2b (Cs _ _ h)⟩)
      ((hadj _ _).2 ⟨K2, Ka, h2a, hn.2⟩)
  rcases t1 with c1 | c1 <;> rcases t4 with r4 | r4
  · exact c2_caseS K R C adj Rs Rt Cs Ct hadj htri a b w1 w4 nRab nCab Kb K1 K4
      h1a h1b h4a h4b c1 r4
  · exact c2_caseA K R C adj Rs Rt Cs Ct hadj htri a b w1 w3 w4 nRab nCab Ka Kb K1 K3 K4
      h1a h1b h3a h3b h4a h4b c1 r4 t3
  · exact c2_caseA K R C adj Rs Rt Cs Ct hadj htri b a w1 w2 w4 nRba nCba Kb Ka K1 K2 K4
      h1b h1a h2b h2a h4b h4a c1 r4 t2
  · exact c2_caseS K R C adj Rs Rt Cs Ct hadj htri b a w1 w4 nRba nCba Ka K1 K4
      h1b h1a h4b h4a c1 r4

lemma c2_mono {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) {S T : Finset (Fin n)} (h : S ⊆ T) :
    N S ⊆ N T := by
  have e : N T = N S ∪ N T := by
    rw [← hU, Finset.union_eq_right.2 h]
  rw [e]
  exact Finset.subset_union_left

lemma c2_ni {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (S T : Finset (Fin n)) :
    N (S ∩ T) ⊆ N S ∩ N T :=
  Finset.subset_inter (c2_mono N hU Finset.inter_subset_left)
    (c2_mono N hU Finset.inter_subset_right)

lemma c2_nu {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (S T : Finset (Fin n)) :
    (N (S ∪ T)).card + (N S ∩ N T).card = (N S).card + (N T).card := by
  rw [hU]
  exact Finset.card_union_add_card_inter _ _

lemma c2_super {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (S T : Finset (Fin n)) :
    S.card + T.card + (N (S ∪ T)).card + (N (S ∩ T)).card ≤
      (S ∪ T).card + (S ∩ T).card + (N S).card + (N T).card := by
  have h1 := Finset.card_union_add_card_inter S T
  have h2 := c2_nu N hU S T
  have h3 := Finset.card_le_card (c2_ni N hU S T)
  omega

lemma c2_ext {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T)
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (S0 : Finset (Fin n)) (h0 : S0.card = (N S0).card + 2) :
    ∃ Sm Sp : Finset (Fin n), Sm.card = (N Sm).card + 2 ∧ Sp.card = (N Sp).card + 2 ∧
      ∀ S : Finset (Fin n), S.card = (N S).card + 2 → Sm ⊆ S ∧ S ⊆ Sp := by
  classical
  have hF : ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => S.card = (N S).card + 2)).Nonempty := ⟨S0, by simp [h0]⟩
  obtain ⟨Sm, hSm, hmin⟩ := Finset.exists_min_image _ (fun S : Finset (Fin n) => S.card) hF
  obtain ⟨Sp, hSp, hmax⟩ := Finset.exists_max_image _ (fun S : Finset (Fin n) => S.card) hF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSm hSp hmin hmax
  refine ⟨Sm, Sp, hSm, hSp, fun S hS => ⟨?_, ?_⟩⟩
  · have h1 := c2_super N hU Sm S
    have h2 := hle (Sm ∪ S)
    have h3 := hle (Sm ∩ S)
    have h4 : (Sm ∩ S).card = (N (Sm ∩ S)).card + 2 := by omega
    have h5 := hmin _ h4
    have h6 : Sm ∩ S = Sm := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h5
    rw [← h6]
    exact Finset.inter_subset_right
  · have h1 := c2_super N hU S Sp
    have h2 := hle (S ∪ Sp)
    have h3 := hle (S ∩ Sp)
    have h4 : (S ∪ Sp).card = (N (S ∪ Sp)).card + 2 := by omega
    have h5 := hmax _ h4
    have h6 : Sp = S ∪ Sp := Finset.eq_of_subset_of_card_le Finset.subset_union_right h5
    rw [h6]
    exact Finset.subset_union_left

lemma c2_tri {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T)
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (Sm Sp : Finset (Fin n)) (hm : Sm.card = (N Sm).card + 2)
    (hmin : ∀ S : Finset (Fin n), S.card = (N S).card + 2 → Sm ⊆ S ∧ S ⊆ Sp)
    (S : Finset (Fin n)) (hS : S.card = (N S).card + 1) : Sm ⊆ S ∨ S ⊆ Sp := by
  classical
  have h1 := c2_super N hU S Sm
  have h2 := hle (S ∪ Sm)
  have h3 := hle (S ∩ Sm)
  by_cases h4 : (S ∩ Sm).card = (N (S ∩ Sm)).card + 2
  · left
    exact (hmin _ h4).1.trans Finset.inter_subset_left
  · right
    have h5 : (S ∪ Sm).card = (N (S ∪ Sm)).card + 2 := by omega
    exact Finset.subset_union_left.trans (hmin _ h5).2

lemma c2_Rt {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T)
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (Sm Sp : Finset (Fin n))
    (hmin : ∀ S : Finset (Fin n), S.card = (N S).card + 2 → Sm ⊆ S ∧ S ⊆ Sp)
    (S1 S2 : Finset (Fin n)) (h1 : S1.card = (N S1).card + 1)
    (h2 : S2.card = (N S2).card + 1) (y : Fin n) (hy : y ∈ Sm) (y1 : y ∉ S1) (y2 : y ∉ S2) :
    (S1 ∩ S2).card = (N (S1 ∩ S2)).card + 1 := by
  classical
  have h3 := c2_super N hU S1 S2
  have h4 := hle (S1 ∪ S2)
  have h5 := hle (S1 ∩ S2)
  have h6 : (S1 ∪ S2).card ≠ (N (S1 ∪ S2)).card + 2 := by
    intro h
    have := (hmin _ h).1 hy
    rcases Finset.mem_union.1 this with h | h
    · exact y1 h
    · exact y2 h
  have h7 : (S1 ∩ S2).card ≠ (N (S1 ∩ S2)).card + 2 := by
    intro h
    exact y1 (Finset.mem_inter.1 ((hmin _ h).1 hy)).1
  omega

lemma c2_Ct {n : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T)
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (Sm Sp : Finset (Fin n))
    (hmin : ∀ S : Finset (Fin n), S.card = (N S).card + 2 → Sm ⊆ S ∧ S ⊆ Sp)
    (S1 S2 : Finset (Fin n)) (h1 : S1.card = (N S1).card + 1)
    (h2 : S2.card = (N S2).card + 1) (x y : Fin n) (hx : x ∈ N S1) (hxp : x ∉ N Sp)
    (y1 : y ∈ N S1) (y2 : y ∈ N S2) (hyp : y ∉ N Sp) :
    (S1 ∪ S2).card = (N (S1 ∪ S2)).card + 1 := by
  classical
  have h3 := Finset.card_union_add_card_inter S1 S2
  have h4 := c2_nu N hU S1 S2
  have h5 := Finset.card_le_card (c2_ni N hU S1 S2)
  have h6 := hle (S1 ∪ S2)
  have h7 := hle (S1 ∩ S2)
  have h8 : (S1 ∪ S2).card ≠ (N (S1 ∪ S2)).card + 2 := by
    intro h
    exact hxp (c2_mono N hU (hmin _ h).2 (c2_mono N hU Finset.subset_union_left hx))
  have h9 : ¬ (S1 ∪ S2).card ≤ (N (S1 ∪ S2)).card := by
    intro h
    have h10 : (S1 ∩ S2).card = (N (S1 ∩ S2)).card + 2 := by omega
    have h11 : (N S1 ∩ N S2).card ≤ (N (S1 ∩ S2)).card := by omega
    have h12 := Finset.eq_of_subset_of_card_le (c2_ni N hU S1 S2) h11
    have h13 : y ∈ N (S1 ∩ S2) := by
      rw [h12]
      exact Finset.mem_inter.2 ⟨y1, y2⟩
    exact hyp (c2_mono N hU (hmin _ h10).2 h13)
  omega

lemma c2_main {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (act : Fin m → Prop) (ro co : Fin m → Fin n)
    (htri : ∀ i j k, HX N act ro co {i, j} → HX N act ro co {j, k} →
      ¬ HX N act ro co {k, i})
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (Sm Sp : Finset (Fin n)) (hm : Sm.card = (N Sm).card + 2)
    (hp : Sp.card = (N Sp).card + 2)
    (hmin : ∀ S : Finset (Fin n), S.card = (N S).card + 2 → Sm ⊆ S ∧ S ⊆ Sp) :
    ∃ c : Fin m → Bool, ∀ i j, HX N act ro co {i, j} → c i ≠ c j := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Fin m → Prop, ∀ i, K i ↔ (act i ∧ ro i ∈ Sm ∧ co i ∉ N Sp) :=
    ⟨_, fun _ => Iff.rfl⟩
  refine comb K
    (fun i j => K i ∧ K j ∧ ∃ S : Finset (Fin n), S.card = (N S).card + 1 ∧ S ⊆ Sp ∧
      ro i ∉ S ∧ ro j ∉ S)
    (fun i j => K i ∧ K j ∧ (co i = co j ∨ ∃ S : Finset (Fin n),
      S.card = (N S).card + 1 ∧ Sm ⊆ S ∧ co i ∈ N S ∧ co j ∈ N S))
    (fun i j => HX N act ro co {i, j}) ?_ ?_ ?_ ?_ ?_ htri
  · rintro i j ⟨ki, kj, S, t, s, hi, hj⟩
    exact ⟨kj, ki, S, t, s, hj, hi⟩
  · rintro i j k ⟨ki, kj, S1, t1, s1, i1, j1⟩ ⟨-, kk, S2, t2, s2, j2, k2⟩
    exact ⟨ki, kk, S1 ∩ S2,
      c2_Rt N hU hle Sm Sp hmin S1 S2 t1 t2 (ro j) ((hK j).1 kj).2.1 j1 j2,
      Finset.inter_subset_left.trans s1, fun h => i1 (Finset.mem_inter.1 h).1,
      fun h => k2 (Finset.mem_inter.1 h).2⟩
  · rintro i j ⟨ki, kj, h | ⟨S, t, s, a, b⟩⟩
    · exact ⟨kj, ki, Or.inl h.symm⟩
    · exact ⟨kj, ki, Or.inr ⟨S, t, s, b, a⟩⟩
  · rintro i j k ⟨ki, kj, h1 | ⟨S1, t1, s1, a1, b1⟩⟩ ⟨-, kk, h2 | ⟨S2, t2, s2, a2, b2⟩⟩
    · exact ⟨ki, kk, Or.inl (h1.trans h2)⟩
    · refine ⟨ki, kk, Or.inr ⟨S2, t2, s2, ?_, b2⟩⟩
      rw [h1]
      exact a2
    · refine ⟨ki, kk, Or.inr ⟨S1, t1, s1, a1, ?_⟩⟩
      rw [← h2]
      exact b1
    · refine ⟨ki, kk, Or.inr ⟨S1 ∪ S2, ?_, s1.trans Finset.subset_union_left, ?_, ?_⟩⟩
      · exact c2_Ct N hU hle Sm Sp hmin S1 S2 t1 t2 (co i) (co j) a1 ((hK i).1 ki).2.2
          b1 a2 ((hK j).1 kj).2.2
      · rw [hU]
        exact Finset.mem_union_left _ a1
      · rw [hU]
        exact Finset.mem_union_right _ b2
  · intro i j
    constructor
    · intro h
      obtain ⟨⟨ai, ri, -⟩, ⟨aj, rj, -⟩, hne⟩ := pair_nec2 N act ro co i j h Sm (by omega)
      obtain ⟨⟨-, -, ci⟩, ⟨-, -, cj⟩, -⟩ := pair_nec2 N act ro co i j h Sp (by omega)
      refine ⟨(hK i).2 ⟨ai, ri, ci⟩, (hK j).2 ⟨aj, rj, cj⟩, ?_, ?_⟩
      · rintro ⟨-, -, S, t, s, hi, hj⟩
        rcases pair_nec1 N act ro co i j h S (by omega) with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact hi h
        · exact hj h
      · rintro ⟨-, -, h' | ⟨S, t, s, a, b⟩⟩
        · exact hne h'
        · rcases pair_nec1 N act ro co i j h S (by omega) with ⟨-, -, h⟩ | ⟨-, -, h⟩
          · exact h a
          · exact h b
    · rintro ⟨ki, kj, nR, nC⟩
      obtain ⟨ai, ri, ci⟩ := (hK i).1 ki
      obtain ⟨aj, rj, cj⟩ := (hK j).1 kj
      apply pair_suff
      intro S
      have hS := hle S
      by_cases hf : S.card = (N S).card + 2
      · right
        right
        obtain ⟨s1, s2⟩ := hmin S hf
        exact ⟨hS, ⟨ai, s1 ri, fun h => ci (c2_mono N hU s2 h)⟩,
          ⟨aj, s1 rj, fun h => cj (c2_mono N hU s2 h)⟩, fun h => nC ⟨ki, kj, Or.inl h⟩⟩
      by_cases ht : S.card = (N S).card + 1
      · right
        left
        refine ⟨by omega, ?_⟩
        rcases c2_tri N hU hle Sm Sp hm hmin S ht with hs | hs
        · by_cases a : co i ∈ N S
          · by_cases b : co j ∈ N S
            · exact (nC ⟨ki, kj, Or.inr ⟨S, ht, hs, a, b⟩⟩).elim
            · exact Or.inr ⟨aj, hs rj, b⟩
          · exact Or.inl ⟨ai, hs ri, a⟩
        · by_cases a : ro i ∈ S
          · exact Or.inl ⟨ai, a, fun h => ci (c2_mono N hU hs h)⟩
          · by_cases b : ro j ∈ S
            · exact Or.inr ⟨aj, b, fun h => cj (c2_mono N hU hs h)⟩
            · exact (nR ⟨ki, kj, S, ht, hs, a, b⟩).elim
      · left
        omega

lemma core_two {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (act : Fin m → Prop) (ro co : Fin m → Fin n)
    (htri : ∀ i j k, HX N act ro co {i, j} → HX N act ro co {j, k} →
      ¬ HX N act ro co {k, i})
    (hle : ∀ S : Finset (Fin n), S.card ≤ (N S).card + 2)
    (S0 : Finset (Fin n)) (h0 : S0.card = (N S0).card + 2) :
    ∃ c : Fin m → Bool, ∀ i j, HX N act ro co {i, j} → c i ≠ c j := by
  obtain ⟨Sm, Sp, hm, hp, hmin⟩ := c2_ext N hU hle S0 h0
  exact c2_main N hU act ro co htri hle Sm Sp hm hp hmin

lemma core {n m : ℕ} (N : Finset (Fin n) → Finset (Fin n))
    (hU : ∀ S T, N (S ∪ T) = N S ∪ N T) (act : Fin m → Prop) (ro co : Fin m → Fin n)
    (hirr : ∀ i, ¬ HX N act ro co {i, i})
    (htri : ∀ i j k, HX N act ro co {i, j} → HX N act ro co {j, k} →
      ¬ HX N act ro co {k, i}) :
    ∃ c : Fin m → Bool, ∀ i j, HX N act ro co {i, j} → c i ≠ c j := by
  classical
  by_cases hex : ∃ i j, HX N act ro co {i, j}
  · obtain ⟨a, b, hab⟩ := hex
    have hle := pair_le N act ro co a b hab
    by_cases h2 : ∃ S0 : Finset (Fin n), S0.card = (N S0).card + 2
    · obtain ⟨S0, h0⟩ := h2
      exact core_two N hU act ro co htri hle S0 h0
    · refine core_one N hU act ro co hirr (fun S => ?_)
      have h1 := hle S
      have h3 : S.card ≠ (N S).card + 2 := fun h => h2 ⟨S, h⟩
      omega
  · exact ⟨fun _ => false, fun i j h => (hex ⟨i, j, h⟩).elim⟩

lemma one_query {n m : ℕ} (G : SimpleGraph (Fin m))
    (tri : ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (B : Fin n → Fin n → Prop) (act : Fin m → Prop) (ro co : Fin m → Fin n)
    (hrej : ∀ X : Finset (Fin m),
      (∃ p : Equiv.Perm (Fin n), ∀ r, B r (p r) ∨ ∃ i ∈ X, act i ∧ ro i = r ∧ co i = p r) →
        ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) :
    ∃ c : Fin m → Bool, ∀ i j,
      (∃ p : Equiv.Perm (Fin n), ∀ r, B r (p r) ∨ ∃ k ∈ ({i, j} : Finset (Fin m)),
        act k ∧ ro k = r ∧ co k = p r) → c i ≠ c j := by
  classical
  have hG : ∀ i j, HX (nbB B) act ro co {i, j} → G.Adj i j := by
    intro i j h
    obtain ⟨x, hx, y, hy, hxy⟩ := hrej {i, j} ((hall_iff B act ro co {i, j}).2 h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (G.ne_of_adj hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (G.ne_of_adj hxy rfl).elim
  obtain ⟨c, hc⟩ := core (nbB B) (nbB_union B) act ro co
    (fun i h => G.ne_of_adj (hG i i h) rfl)
    (fun i j k h1 h2 h3 => tri i j k (hG _ _ h1) (hG _ _ h2) (hG _ _ h3))
  exact ⟨c, fun i j h => hc i j ((hall_iff B act ro co {i, j}).1 h)⟩

lemma lower {m t n : ℕ} (G : SimpleGraph (Fin m))
    (tri : ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (pos : Fin m → Fin n × Fin n) (Fm : Fin n × Fin n → Prop)
    (Hm : Fin t → Fin n × Fin n → Prop)
    (h : ∀ X : Finset (Fin m),
      (∃ h : Fin t, ∃ p : Equiv.Perm (Fin n),
        ∀ r, (Fm (r, p r) ∨ ∃ i ∈ X, pos i = (r, p r)) ∧ Hm h (r, p r)) ↔
      ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) :
    ∃ c : Fin m → Fin (2 ^ t), ∀ i j, G.Adj i j → c i ≠ c j := by
  classical
  have key : ∀ q : Fin t, ∃ c : Fin m → Bool, ∀ i j,
      (∃ p : Equiv.Perm (Fin n), ∀ r, (Fm (r, p r) ∧ Hm q (r, p r)) ∨
        ∃ k ∈ ({i, j} : Finset (Fin m)),
          Hm q (pos k) ∧ (pos k).1 = r ∧ (pos k).2 = p r) → c i ≠ c j := by
    intro q
    refine one_query G tri (fun r c => Fm (r, c) ∧ Hm q (r, c)) (fun k => Hm q (pos k))
      (fun k => (pos k).1) (fun k => (pos k).2) ?_
    intro X hX
    obtain ⟨p, hp⟩ := hX
    refine (h X).1 ⟨q, p, fun r => ?_⟩
    rcases hp r with ⟨h1, h2⟩ | ⟨k, hk, h1, h2, h3⟩
    · exact ⟨Or.inl h1, h2⟩
    · have e : pos k = (r, p r) := Prod.ext h2 h3
      exact ⟨Or.inr ⟨k, hk, e⟩, e ▸ h1⟩
  choose cc hcc using key
  have hcard : Fintype.card (Fin t → Bool) = Fintype.card (Fin (2 ^ t)) := by
    simp
  let e : (Fin t → Bool) ≃ Fin (2 ^ t) := Fintype.equivOfCardEq hcard
  refine ⟨fun i => e (fun q => cc q i), fun i j hij heq => ?_⟩
  have h1 : (fun q => cc q i) = (fun q => cc q j) := e.injective heq
  obtain ⟨q, p, hp⟩ := (h {i, j}).2
    ⟨i, by simp, j, by simp, hij⟩
  refine hcc q i j ⟨p, fun r => ?_⟩ (congrFun h1 q)
  rcases hp r with ⟨h2 | ⟨k, hk, h3⟩, h4⟩
  · exact Or.inl ⟨h2, h4⟩
  · refine Or.inr ⟨k, hk, ?_, ?_, ?_⟩
    · rw [h3]
      exact h4
    · rw [h3]
    · rw [h3]

def u_bg {m t : ℕ} (G : SimpleGraph (Fin m)) (bit : Fin t → Fin m → Bool) (h : Fin t)
    (a b : Fin (2 * m + 1)) : Prop :=
  (a = b ∧ a.val < 2 * m) ∨
  (a.val = 2 * m ∧ ∃ i : Fin m, b.val = i.val ∧ bit h i = true) ∨
  (∃ j : Fin m, a.val = m + j.val ∧ b.val = 2 * m ∧ bit h j = false) ∨
  (∃ i j : Fin m, a.val = m + i.val ∧ b.val = j.val ∧ G.Adj i j ∧ bit h i = true ∧
    bit h j = false)

def u_pos (m : ℕ) (i : Fin m) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨i.val, by omega⟩, ⟨m + i.val, by omega⟩)

lemma u_pos_eq {m : ℕ} (k : Fin m) (r s : Fin (2 * m + 1)) :
    u_pos m k = (r, s) ↔ r.val = k.val ∧ s.val = m + k.val := by
  unfold u_pos
  rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

lemma u_fwd {m t : ℕ} (G : SimpleGraph (Fin m)) (bit : Fin t → Fin m → Bool)
    (X : Finset (Fin m)) (h : Fin t) (p : Equiv.Perm (Fin (2 * m + 1)))
    (H : ∀ r, u_bg G bit h r (p r) ∨ ∃ k ∈ X, u_pos m k = (r, p r)) :
    ∃ i ∈ X, ∃ j ∈ X, G.Adj i j := by
  classical
  have hval : ∀ a b : Fin (2 * m + 1), (p a).val = (p b).val → a.val = b.val := by
    intro a b hab
    rw [p.injective (Fin.ext hab)]
  obtain ⟨z, hz⟩ : ∃ z : Fin (2 * m + 1), z.val = 2 * m := ⟨⟨2 * m, by omega⟩, rfl⟩
  obtain ⟨i, hpz, hbi⟩ : ∃ i : Fin m, (p z).val = i.val ∧ bit h i = true := by
    rcases H z with (⟨_, h2⟩ | ⟨_, i, hi, hbi⟩ | ⟨j, h1, _⟩ | ⟨i, j, h1, _⟩) | ⟨k, _, hk⟩
    · omega
    · exact ⟨i, hi, hbi⟩
    · have := j.isLt
      omega
    · have := i.isLt
      omega
    · rw [u_pos_eq] at hk
      have := k.isLt
      omega
  have hi := i.isLt
  obtain ⟨ui, hui⟩ : ∃ a : Fin (2 * m + 1), a.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
  have hiX : i ∈ X ∧ (p ui).val = m + i.val := by
    rcases H ui with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, _⟩ | ⟨i', j, h1, _⟩) | ⟨k, hkX, hk⟩
    · have h3 : (p ui).val = ui.val := by rw [← h1]
      have := hval z ui (by omega)
      omega
    · omega
    · omega
    · omega
    · rw [u_pos_eq] at hk
      have hki : k = i := Fin.ext (by omega)
      subst hki
      exact ⟨hkX, hk.2⟩
  obtain ⟨hiX, hpui⟩ := hiX
  obtain ⟨wi, hwi⟩ : ∃ a : Fin (2 * m + 1), a.val = m + i.val := ⟨⟨m + i.val, by omega⟩, rfl⟩
  obtain ⟨j, hpwi, hadj⟩ : ∃ j : Fin m, (p wi).val = j.val ∧ G.Adj i j := by
    rcases H wi with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, _, h3⟩ | ⟨i', j, h1, h2, h3, _⟩) |
      ⟨k, hkX, hk⟩
    · have h3 : (p wi).val = wi.val := by rw [← h1]
      have := hval ui wi (by omega)
      omega
    · omega
    · have hji : j = i := Fin.ext (by omega)
      subst hji
      rw [hbi] at h3
      exact absurd h3 (by simp)
    · have hii : i' = i := Fin.ext (by omega)
      subst hii
      exact ⟨j, h2, h3⟩
    · rw [u_pos_eq] at hk
      have := k.isLt
      omega
  have hj := j.isLt
  obtain ⟨uj, huj⟩ : ∃ a : Fin (2 * m + 1), a.val = j.val := ⟨⟨j.val, by omega⟩, rfl⟩
  have hjX : j ∈ X := by
    rcases H uj with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j', h1, _⟩ | ⟨i', j', h1, _⟩) | ⟨k, hkX, hk⟩
    · have h3 : (p uj).val = uj.val := by rw [← h1]
      have := hval wi uj (by omega)
      omega
    · omega
    · omega
    · omega
    · rw [u_pos_eq] at hk
      have hkj : k = j := Fin.ext (by omega)
      subst hkj
      exact hkX
  exact ⟨i, hiX, j, hjX, hadj⟩

def u_g (m a b : ℕ) (x : ℕ) : ℕ :=
  if x = 2 * m then a else if x = a then m + a else if x = m + a then b
  else if x = b then m + b else if x = m + b then 2 * m else x

lemma u_g_lt (m a b x : ℕ) (ha : a < m) (hb : b < m) (hx : x < 2 * m + 1) :
    u_g m a b x < 2 * m + 1 := by
  unfold u_g
  split_ifs <;> omega

lemma u_g_inj (m a b x y : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (h : u_g m a b x = u_g m a b y) : x = y := by
  unfold u_g at h
  split_ifs at h <;> omega

lemma u_perm (m a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin (2 * m + 1)), ∀ r, (p r).val = u_g m a b r.val := by
  classical
  have hinj : Function.Injective
      (fun r : Fin (2 * m + 1) => (⟨u_g m a b r.val, u_g_lt m a b r.val ha hb r.isLt⟩ :
        Fin (2 * m + 1))) := by
    intro x y hxy
    rw [Fin.ext_iff] at hxy
    exact Fin.ext (u_g_inj m a b x.val y.val ha hb hab hxy)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun r => rfl⟩

lemma u_bwd {m t : ℕ} (G : SimpleGraph (Fin m)) (bit : Fin t → Fin m → Bool)
    (X : Finset (Fin m)) (h : Fin t) (i j : Fin m) (hi : i ∈ X) (hj : j ∈ X)
    (hadj : G.Adj i j) (hbi : bit h i = true) (hbj : bit h j = false) :
    ∃ p : Equiv.Perm (Fin (2 * m + 1)),
      ∀ r, u_bg G bit h r (p r) ∨ ∃ k ∈ X, u_pos m k = (r, p r) := by
  classical
  have hne : i.val ≠ j.val := fun e => G.ne_of_adj hadj (Fin.ext e)
  have him := i.isLt
  have hjm := j.isLt
  obtain ⟨p, hp⟩ := u_perm m i.val j.val him hjm hne
  refine ⟨p, fun r => ?_⟩
  have hr := r.isLt
  have hpr := hp r
  unfold u_g at hpr
  by_cases h1 : r.val = 2 * m
  · rw [if_pos h1] at hpr
    exact Or.inl (Or.inr (Or.inl ⟨h1, i, hpr, hbi⟩))
  rw [if_neg h1] at hpr
  by_cases h2 : r.val = i.val
  · rw [if_pos h2] at hpr
    exact Or.inr ⟨i, hi, (u_pos_eq i r (p r)).2 ⟨h2, hpr⟩⟩
  rw [if_neg h2] at hpr
  by_cases h3 : r.val = m + i.val
  · rw [if_pos h3] at hpr
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i, j, h3, hpr, hadj, hbi, hbj⟩)))
  rw [if_neg h3] at hpr
  by_cases h4 : r.val = j.val
  · rw [if_pos h4] at hpr
    exact Or.inr ⟨j, hj, (u_pos_eq j r (p r)).2 ⟨h4, hpr⟩⟩
  rw [if_neg h4] at hpr
  by_cases h5 : r.val = m + j.val
  · rw [if_pos h5] at hpr
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨j, h5, hpr, hbj⟩)))
  rw [if_neg h5] at hpr
  exact Or.inl (Or.inl ⟨(Fin.ext hpr).symm, by omega⟩)

lemma u_nobg {m t : ℕ} (G : SimpleGraph (Fin m)) (bit : Fin t → Fin m → Bool) (h : Fin t)
    (i : Fin m) : ¬ u_bg G bit h (u_pos m i).1 (u_pos m i).2 := by
  have hi := i.isLt
  have e1 : (u_pos m i).1.val = i.val := rfl
  have e2 : (u_pos m i).2.val = m + i.val := rfl
  rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, _⟩ | ⟨i', j, h1, _⟩)
  · rw [Fin.ext_iff] at h1
    omega
  · omega
  · omega
  · omega

lemma upper {m t : ℕ} (G : SimpleGraph (Fin m)) (c : Fin m → Fin (2 ^ t))
    (hc : ∀ i j, G.Adj i j → c i ≠ c j) :
    ∃ (pos : Fin m → Fin (2 * m + 1) × Fin (2 * m + 1))
      (Fm : Fin (2 * m + 1) × Fin (2 * m + 1) → Prop)
      (Hm : Fin t → Fin (2 * m + 1) × Fin (2 * m + 1) → Prop),
      Function.Injective pos ∧ (∀ i, ¬ Fm (pos i)) ∧
      ∀ X : Finset (Fin m),
        ((∃ h : Fin t, ∃ p : Equiv.Perm (Fin (2 * m + 1)),
          ∀ r, (Fm (r, p r) ∨ ∃ i ∈ X, pos i = (r, p r)) ∧ Hm h (r, p r)) ↔
        ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
  classical
  obtain ⟨emb⟩ : Nonempty (Fin (2 ^ t) ↪ (Fin t → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  have hbit : ∀ i j, G.Adj i j → ∃ h, emb (c i) h ≠ emb (c j) h := by
    intro i j hij
    exact Function.ne_iff.1 (fun e => hc i j hij (emb.injective e))
  have hF : ∀ i, ¬ ∃ h, u_bg G (fun h i => emb (c i) h) h (u_pos m i).1 (u_pos m i).2 :=
    fun i ⟨h, hh⟩ => u_nobg G _ h i hh
  refine ⟨u_pos m, fun e => ∃ h, u_bg G (fun h i => emb (c i) h) h e.1 e.2,
    fun h e => u_bg G (fun h i => emb (c i) h) h e.1 e.2 ∨ ∃ i, u_pos m i = e, ?_, hF, ?_⟩
  · intro a b hab
    have h1 := congrArg (fun e => e.1.val) hab
    exact Fin.ext h1
  · intro X
    constructor
    · rintro ⟨h, p, hp⟩
      refine u_fwd G (fun h i => emb (c i) h) X h p (fun r => ?_)
      rcases hp r with ⟨h1, h2 | ⟨i, hi⟩⟩
      · exact Or.inl h2
      · rcases h1 with h1 | h1
        · rw [← hi] at h1
          exact (hF i h1).elim
        · exact Or.inr h1
    · rintro ⟨i, hi, j, hj, hadj⟩
      obtain ⟨h, hh⟩ := hbit i j hadj
      have key : ∃ p : Equiv.Perm (Fin (2 * m + 1)),
          ∀ r, u_bg G (fun h i => emb (c i) h) h r (p r) ∨ ∃ k ∈ X, u_pos m k = (r, p r) := by
        cases hbi : emb (c i) h
        · cases hbj : emb (c j) h
          · rw [hbi, hbj] at hh
            exact (hh rfl).elim
          · exact u_bwd G (fun h i => emb (c i) h) X h j i hj hi hadj.symm hbj hbi
        · cases hbj : emb (c j) h
          · exact u_bwd G (fun h i => emb (c i) h) X h i j hi hj hadj hbi hbj
          · rw [hbi, hbj] at hh
            exact (hh rfl).elim
      obtain ⟨p, hp⟩ := key
      refine ⟨h, p, fun r => ?_⟩
      rcases hp r with h1 | ⟨k, hk, hk2⟩
      · exact ⟨Or.inl ⟨h, h1⟩, Or.inl h1⟩
      · exact ⟨Or.inr ⟨k, hk, hk2⟩, Or.inr ⟨k, hk2⟩⟩

end PEqualNP.Outside.L_pcx_545

theorem PEqualNP.Outside.L_pcx_545 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m t : Nat) (G : SimpleGraph (Fin m)),
  (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
  let fits := fun (n : Nat) =>
    ∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
      (H : Fin t → Finset (Fin n × Fin n)),
      Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧
      ∀ X : Finset (Fin m),
        ((∃ h : Fin t, ∃ p : Equiv.Perm (Fin n),
          ∀ r, (r, p r) ∈ ((F ∪ X.image pos) ∩ H h)) ↔
        ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)
  let colors : Prop := ∃ c : Fin m → Fin (2^t), ∀ i j, G.Adj i j → c i ≠ c j
  ((∃ n, fits n) ↔ colors) ∧ (colors → fits (2*m+1))) := by
  classical
  intro m t G tri fits colors
  have low : ∀ n, fits n → colors := by
    rintro n ⟨pos, F, H, -, -, hX⟩
    refine PEqualNP.Outside.L_pcx_545.lower G tri pos (fun e => e ∈ F) (fun h e => e ∈ H h) ?_
    intro X
    rw [← hX X]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
  have up : colors → fits (2 * m + 1) := by
    rintro ⟨c, hc⟩
    obtain ⟨pos, Fm, Hm, hinj, hdis, hX⟩ := PEqualNP.Outside.L_pcx_545.upper G c hc
    refine ⟨pos, Finset.univ.filter Fm, fun h => Finset.univ.filter (Hm h), hinj, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro e he he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at he he2
      obtain ⟨i, rfl⟩ := he2
      exact hdis i he
    · intro X
      rw [← hX X]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
  exact ⟨⟨fun ⟨n, h⟩ => low n h, fun h => ⟨_, up h⟩⟩, up⟩
