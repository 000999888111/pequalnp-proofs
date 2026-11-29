import Mathlib

namespace PEqualNP.Outside.L_lib_1510_aux

open Classical

def cover {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def opt {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) : Prop :=
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w

def bip {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

def sig {m q N : Nat} (p : Fin m × Fin (2 * q) → Fin N) (C : Finset (Fin N)) :
    Finset (Fin m × Fin (2 * q)) :=
  Finset.univ.filter (fun i => p i ∈ C)

def target {m q : Nat} (X : Finset (Fin m × Fin (2 * q))) : Prop :=
  ∀ i : Fin m, (Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X)).card = q

noncomputable def latMeet {N : Nat} (D S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  (C1 ∩ D) ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ (((C1 ∪ C2) \ S) \ D)

noncomputable def latJoin {N : Nat} (D S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  (C1 ∩ D) ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ (((C1 ∩ C2) \ S) \ D)

lemma mem_latMeet_D {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hx : x ∈ D) :
    x ∈ latMeet D S C1 C2 ↔ x ∈ C1 := by
  simp [latMeet, hx]

lemma mem_latMeet_S {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hxD : x ∉ D) (hxS : x ∈ S) :
    x ∈ latMeet D S C1 C2 ↔ x ∈ C1 ∧ x ∈ C2 := by
  simp [latMeet, hxD, hxS]

lemma mem_latMeet_R {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hxD : x ∉ D) (hxS : x ∉ S) :
    x ∈ latMeet D S C1 C2 ↔ x ∈ C1 ∨ x ∈ C2 := by
  simp [latMeet, hxD, hxS]

lemma mem_latJoin_D {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hx : x ∈ D) :
    x ∈ latJoin D S C1 C2 ↔ x ∈ C1 := by
  simp [latJoin, hx]

lemma mem_latJoin_S {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hxD : x ∉ D) (hxS : x ∈ S) :
    x ∈ latJoin D S C1 C2 ↔ x ∈ C1 ∨ x ∈ C2 := by
  simp [latJoin, hxD, hxS]

lemma mem_latJoin_R {N : Nat} {D S C1 C2 : Finset (Fin N)} {x : Fin N} (hxD : x ∉ D) (hxS : x ∉ S) :
    x ∈ latJoin D S C1 C2 ↔ x ∈ C1 ∧ x ∈ C2 := by
  simp [latJoin, hxD, hxS]

lemma latMeet_cover {N : Nat} {G : Finset (Fin N × Fin N)} {D S C1 C2 : Finset (Fin N)}
    (hbip : bip G D S) (hc1 : cover G C1) (hc2 : cover G C2) (hD : C1 ∩ D = C2 ∩ D) :
    cover G (latMeet D S C1 C2) := by
  intro e he
  have h1 := hc1 e he
  have h2 := hc2 e he
  by_cases h1D : e.1 ∈ D
  · by_cases h1c1 : e.1 ∈ C1
    · exact Or.inl ((mem_latMeet_D h1D).mpr h1c1)
    · have h1c2 : e.1 ∉ C2 := by
        intro hm
        have : e.1 ∈ C1 ∩ D := by rw [hD]; exact Finset.mem_inter.mpr ⟨hm, h1D⟩
        exact h1c1 (Finset.mem_inter.mp this).1
      have h2c1 : e.2 ∈ C1 := h1.resolve_left h1c1
      have h2c2 : e.2 ∈ C2 := h2.resolve_left h1c2
      by_cases h2D : e.2 ∈ D
      · exact Or.inr ((mem_latMeet_D h2D).mpr h2c1)
      · by_cases h2S : e.2 ∈ S
        · exact Or.inr ((mem_latMeet_S h2D h2S).mpr ⟨h2c1, h2c2⟩)
        · exact Or.inr ((mem_latMeet_R h2D h2S).mpr (Or.inl h2c1))
  · by_cases h2D : e.2 ∈ D
    · by_cases h2c1 : e.2 ∈ C1
      · exact Or.inr ((mem_latMeet_D h2D).mpr h2c1)
      · have h2c2 : e.2 ∉ C2 := by
          intro hm
          have : e.2 ∈ C1 ∩ D := by rw [hD]; exact Finset.mem_inter.mpr ⟨hm, h2D⟩
          exact h2c1 (Finset.mem_inter.mp this).1
        have h1c1 : e.1 ∈ C1 := h1.resolve_right h2c1
        have h1c2 : e.1 ∈ C2 := h2.resolve_right h2c2
        by_cases h1S : e.1 ∈ S
        · exact Or.inl ((mem_latMeet_S h1D h1S).mpr ⟨h1c1, h1c2⟩)
        · exact Or.inl ((mem_latMeet_R h1D h1S).mpr (Or.inl h1c1))
    · have hb := hbip e he h1D h2D
      by_cases h1S : e.1 ∈ S
      · have h2S : e.2 ∉ S := fun hm => (hb.mp h1S) hm
        by_cases h1c1 : e.1 ∈ C1
        · by_cases h1c2 : e.1 ∈ C2
          · exact Or.inl ((mem_latMeet_S h1D h1S).mpr ⟨h1c1, h1c2⟩)
          · exact Or.inr ((mem_latMeet_R h2D h2S).mpr (Or.inr (h2.resolve_left h1c2)))
        · exact Or.inr ((mem_latMeet_R h2D h2S).mpr (Or.inl (h1.resolve_left h1c1)))
      · have h2S : e.2 ∈ S := by tauto
        by_cases h2c1 : e.2 ∈ C1
        · by_cases h2c2 : e.2 ∈ C2
          · exact Or.inr ((mem_latMeet_S h2D h2S).mpr ⟨h2c1, h2c2⟩)
          · exact Or.inl ((mem_latMeet_R h1D h1S).mpr (Or.inr (h2.resolve_right h2c2)))
        · exact Or.inl ((mem_latMeet_R h1D h1S).mpr (Or.inl (h1.resolve_right h2c1)))

lemma latJoin_cover {N : Nat} {G : Finset (Fin N × Fin N)} {D S C1 C2 : Finset (Fin N)}
    (hbip : bip G D S) (hc1 : cover G C1) (hc2 : cover G C2) (hD : C1 ∩ D = C2 ∩ D) :
    cover G (latJoin D S C1 C2) := by
  intro e he
  have h1 := hc1 e he
  have h2 := hc2 e he
  by_cases h1D : e.1 ∈ D
  · by_cases h1c1 : e.1 ∈ C1
    · exact Or.inl ((mem_latJoin_D h1D).mpr h1c1)
    · have h1c2 : e.1 ∉ C2 := by
        intro hm
        have : e.1 ∈ C1 ∩ D := by rw [hD]; exact Finset.mem_inter.mpr ⟨hm, h1D⟩
        exact h1c1 (Finset.mem_inter.mp this).1
      have h2c1 : e.2 ∈ C1 := h1.resolve_left h1c1
      have h2c2 : e.2 ∈ C2 := h2.resolve_left h1c2
      by_cases h2D : e.2 ∈ D
      · exact Or.inr ((mem_latJoin_D h2D).mpr h2c1)
      · by_cases h2S : e.2 ∈ S
        · exact Or.inr ((mem_latJoin_S h2D h2S).mpr (Or.inl h2c1))
        · exact Or.inr ((mem_latJoin_R h2D h2S).mpr ⟨h2c1, h2c2⟩)
  · by_cases h2D : e.2 ∈ D
    · by_cases h2c1 : e.2 ∈ C1
      · exact Or.inr ((mem_latJoin_D h2D).mpr h2c1)
      · have h2c2 : e.2 ∉ C2 := by
          intro hm
          have : e.2 ∈ C1 ∩ D := by rw [hD]; exact Finset.mem_inter.mpr ⟨hm, h2D⟩
          exact h2c1 (Finset.mem_inter.mp this).1
        have h1c1 : e.1 ∈ C1 := h1.resolve_right h2c1
        have h1c2 : e.1 ∈ C2 := h2.resolve_right h2c2
        by_cases h1S : e.1 ∈ S
        · exact Or.inl ((mem_latJoin_S h1D h1S).mpr (Or.inl h1c1))
        · exact Or.inl ((mem_latJoin_R h1D h1S).mpr ⟨h1c1, h1c2⟩)
    · have hb := hbip e he h1D h2D
      by_cases h1S : e.1 ∈ S
      · have h2S : e.2 ∉ S := fun hm => (hb.mp h1S) hm
        by_cases h2c1 : e.2 ∈ C1
        · by_cases h2c2 : e.2 ∈ C2
          · exact Or.inr ((mem_latJoin_R h2D h2S).mpr ⟨h2c1, h2c2⟩)
          · exact Or.inl ((mem_latJoin_S h1D h1S).mpr (Or.inr (h2.resolve_right h2c2)))
        · exact Or.inl ((mem_latJoin_S h1D h1S).mpr (Or.inl (h1.resolve_right h2c1)))
      · have h2S : e.2 ∈ S := by tauto
        by_cases h1c1 : e.1 ∈ C1
        · by_cases h1c2 : e.1 ∈ C2
          · exact Or.inl ((mem_latJoin_R h1D h1S).mpr ⟨h1c1, h1c2⟩)
          · exact Or.inr ((mem_latJoin_S h2D h2S).mpr (Or.inr (h2.resolve_left h1c2)))
        · exact Or.inr ((mem_latJoin_S h2D h2S).mpr (Or.inl (h1.resolve_left h1c1)))

lemma latMeet_join_sum {N : Nat} (w : Fin N → Nat) (D S C1 C2 : Finset (Fin N))
    (hD : C1 ∩ D = C2 ∩ D) :
    (latMeet D S C1 C2).sum w + (latJoin D S C1 C2).sum w = C1.sum w + C2.sum w := by
  have hsum : ∀ X : Finset (Fin N), X.sum w = ∑ x : Fin N, (if x ∈ X then w x else 0) :=
    fun X => by rw [← Finset.sum_filter]; congr 1; ext x; simp
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hxD : x ∈ D
  · have h12 : x ∈ C1 ↔ x ∈ C2 := by
      have h1 : x ∈ C1 ↔ x ∈ C1 ∩ D := by simp [hxD]
      have h2 : x ∈ C2 ↔ x ∈ C2 ∩ D := by simp [hxD]
      rw [h1, h2, hD]
    by_cases h1 : x ∈ C1
    · have h2 := h12.mp h1
      simp [mem_latMeet_D hxD, mem_latJoin_D hxD, h1, h2]
    · have h2 : x ∉ C2 := fun hm => h1 (h12.mpr hm)
      simp [mem_latMeet_D hxD, mem_latJoin_D hxD, h1, h2]
  · by_cases hxS : x ∈ S
    · by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;>
        simp [mem_latMeet_S hxD hxS, mem_latJoin_S hxD hxS, h1, h2] <;> try omega
    · by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;>
        simp [mem_latMeet_R hxD hxS, mem_latJoin_R hxD hxS, h1, h2] <;> try omega

lemma latMeet_opt {N : Nat} {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {D S C1 C2 : Finset (Fin N)}
    (hbip : bip G D S) (h1 : opt G w C1) (h2 : opt G w C2) (hD : C1 ∩ D = C2 ∩ D) :
    opt G w (latMeet D S C1 C2) := by
  have hmc := latMeet_cover hbip h1.1 h2.1 hD
  have hjc := latJoin_cover hbip h1.1 h2.1 hD
  have hsum := latMeet_join_sum w D S C1 C2 hD
  have hle1 : C1.sum w ≤ (latMeet D S C1 C2).sum w := h1.2 _ hmc
  have hle2 : C2.sum w ≤ (latJoin D S C1 C2).sum w := h2.2 _ hjc
  refine ⟨hmc, fun B hB => ?_⟩
  have h1B : C1.sum w ≤ B.sum w := h1.2 B hB
  omega

lemma latJoin_opt {N : Nat} {G : Finset (Fin N × Fin N)} {w : Fin N → Nat}
    {D S C1 C2 : Finset (Fin N)}
    (hbip : bip G D S) (h1 : opt G w C1) (h2 : opt G w C2) (hD : C1 ∩ D = C2 ∩ D) :
    opt G w (latJoin D S C1 C2) := by
  have hmc := latMeet_cover hbip h1.1 h2.1 hD
  have hjc := latJoin_cover hbip h1.1 h2.1 hD
  have hsum := latMeet_join_sum w D S C1 C2 hD
  have hle1 : C1.sum w ≤ (latMeet D S C1 C2).sum w := h1.2 _ hmc
  have hle2 : C2.sum w ≤ (latJoin D S C1 C2).sum w := h2.2 _ hjc
  refine ⟨hjc, fun B hB => ?_⟩
  have h2B : C2.sum w ≤ B.sum w := h2.2 B hB
  omega

lemma choose_ge_middle_sub {q r : Nat} (hq : 0 < q) (hr : r < q - q / 2) :
    q.choose (q / 2) ≤ (2 * q - r).choose q := by
  have h1 : q.choose (q / 2) ≤ (q / 2 + (q - r)).choose (q / 2) :=
    Nat.choose_le_choose (q / 2) (by omega)
  have h2 : (q / 2 + (q - r)).choose (q / 2) = (q / 2 + (q - r)).choose (q - r) := by
    rw [← Nat.choose_symm (by omega : q / 2 ≤ q / 2 + (q - r)), show q / 2 + (q - r) - q / 2 = q - r by omega]
  have h3 : (q / 2 + (q - r)).choose (q - r) ≤ (2 * q - r).choose (q - r) :=
    Nat.choose_le_choose (q - r) (by omega)
  have h4 : (2 * q - r).choose (q - r) = (2 * q - r).choose q := by
    rw [← Nat.choose_symm (by omega : q - r ≤ 2 * q - r), show 2 * q - r - (q - r) = q by omega]
  omega

lemma exists_target_sep {m q : Nat} (hq : 0 < q) (v1 v2 : Fin m × Fin (2 * q)) (hne : v1 ≠ v2) :
    ∃ X : Finset (Fin m × Fin (2 * q)), target X ∧ v1 ∈ X ∧ v2 ∉ X := by
  have hblock : ∀ (a b : Fin (2 * q)) (hab : a ≠ b),
      ∃ T : Finset (Fin (2 * q)), T.card = q ∧ a ∈ T ∧ b ∉ T := by
    intro a b hab
    have hcard_rest : ((Finset.univ : Finset (Fin (2 * q))).erase a |>.erase b).card = 2 * q - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (by rw [hcard_rest]; omega :
      q - 1 ≤ ((Finset.univ : Finset (Fin (2 * q))).erase a |>.erase b).card)
    refine ⟨insert a R, ?_, Finset.mem_insert_self _ _, ?_⟩
    · have haR : a ∉ R := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hRsub hm))).1 rfl
      rw [Finset.card_insert_of_notMem haR, hRcard]; omega
    · intro hm
      rcases Finset.mem_insert.mp hm with rfl | hbR
      · exact hab rfl
      · exact (Finset.mem_erase.mp (hRsub hbR)).1 rfl
  have hany : ∃ T : Finset (Fin (2 * q)), T.card = q := by
    obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq (by rw [Finset.card_fin]; omega :
      q ≤ (Finset.univ : Finset (Fin (2 * q))).card)
    exact ⟨T, hTcard⟩
  have hhas : ∀ a : Fin (2 * q), ∃ T : Finset (Fin (2 * q)), T.card = q ∧ a ∈ T := by
    intro a
    have : ∃ b : Fin (2 * q), a ≠ b := by
      by_cases ha : a.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨b, hab⟩ := this
    obtain ⟨T, hTc, haT, _⟩ := hblock a b hab
    exact ⟨T, hTc, haT⟩
  have havoid : ∀ b : Fin (2 * q), ∃ T : Finset (Fin (2 * q)), T.card = q ∧ b ∉ T := by
    intro b
    have : ∃ a : Fin (2 * q), a ≠ b := by
      by_cases hb : b.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨a, hab⟩ := this
    obtain ⟨T, hTc, _, hbT⟩ := hblock a b hab
    exact ⟨T, hTc, hbT⟩
  obtain ⟨T0, hT0⟩ := hany
  by_cases hi : v1.1 = v2.1
  · have hne2 : v1.2 ≠ v2.2 := fun h => hne (Prod.ext hi h)
    obtain ⟨T1, hT1c, hv1T, hv2T⟩ := hblock v1.2 v2.2 hne2
    let X : Finset (Fin m × Fin (2 * q)) :=
      Finset.univ.filter (fun z => if z.1 = v1.1 then z.2 ∈ T1 else z.2 ∈ T0)
    refine ⟨X, ?_, ?_, ?_⟩
    · intro i
      have heq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X) =
          if i = v1.1 then T1 else T0 := by
        ext j; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> rfl
      rw [heq]; split_ifs <;> assumption
    · simp [X, hv1T]
    · simp [X, hi.symm, hv2T]
  · obtain ⟨T1, hT1c, hv1T⟩ := hhas v1.2
    obtain ⟨T2, hT2c, hv2T⟩ := havoid v2.2
    let X : Finset (Fin m × Fin (2 * q)) :=
      Finset.univ.filter (fun z => if z.1 = v1.1 then z.2 ∈ T1 else if z.1 = v2.1 then z.2 ∈ T2 else z.2 ∈ T0)
    refine ⟨X, ?_, ?_, ?_⟩
    · intro i
      have heq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X) =
          if i = v1.1 then T1 else if i = v2.1 then T2 else T0 := by
        ext j; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> rfl
      rw [heq]; split_ifs <;> assumption
    · simp [X, hv1T]
    · simp [X, Ne.symm hi, hv2T]

lemma dir1_bound {m q d : Nat} (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin m × Fin (2 * q) → Fin N) (D S : Finset (Fin N))
    (hD : D.card ≤ d) (hbip : bip G D S)
    (hsurj : ∀ X : Finset (Fin m × Fin (2 * q)), target X ↔ ∃ C, opt G w C ∧ sig p C = X) :
    (q.choose (q / 2)) ^ m ≤ 2 ^ d := by
  by_cases hq0 : q = 0
  · subst hq0; simp [Nat.one_le_two_pow]
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hinj : Function.Injective p := by
    intro v1 v2 hp
    by_contra hne
    obtain ⟨X, hXt, hv1, hv2⟩ := exists_target_sep hq v1 v2 hne
    obtain ⟨C, _, rfl⟩ := (hsurj X).mp hXt
    simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    rw [hp] at hv1
    exact hv2 hv1
  let Di := fun i : Fin m => Finset.univ.filter (fun j : Fin (2 * q) => p (i, j) ∈ D)
  let Si := fun i : Fin m => Finset.univ.filter (fun j : Fin (2 * q) => p (i, j) ∈ S ∧ p (i, j) ∉ D)
  let Ri := fun i : Fin m => Finset.univ.filter (fun j : Fin (2 * q) => p (i, j) ∉ S ∧ p (i, j) ∉ D)
  have hpart_disj : ∀ i : Fin m, Disjoint (Di i) (Si i) ∧ Disjoint (Di i) (Ri i) ∧ Disjoint (Si i) (Ri i) := by
    intro i
    refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 => ?_,
            Finset.disjoint_left.mpr fun j hj1 hj2 => ?_,
            Finset.disjoint_left.mpr fun j hj1 hj2 => ?_⟩ <;>
      simp only [Di, Si, Ri, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2 <;> tauto
  have hpart_sum : ∀ i : Fin m, (Di i).card + (Si i).card + (Ri i).card = 2 * q := by
    intro i
    have hunion : Di i ∪ Si i ∪ Ri i = Finset.univ := by
      ext j
      simp only [Di, Si, Ri, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    have hdisj1 : Disjoint (Di i ∪ Si i) (Ri i) :=
      Finset.disjoint_union_left.mpr ⟨(hpart_disj i).2.1, (hpart_disj i).2.2⟩
    have hcard_u : (Di i ∪ Si i ∪ Ri i).card = 2 * q := by rw [hunion, Finset.card_fin]
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint (hpart_disj i).1] at hcard_u
    exact hcard_u
  have hblockFam : ∀ i : Fin m, ∃ (useMeet : Bool) (F : Finset (Finset (Fin (2 * q)))),
      q.choose (q / 2) ≤ F.card ∧ (∀ T ∈ F, T.card = q) ∧
      (∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → T1 ∩ Di i = T2 ∩ Di i →
        (if useMeet then
          (Finset.univ.filter (fun j : Fin (2 * q) =>
            if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2)).card < q
        else
          (Finset.univ.filter (fun j : Fin (2 * q) =>
            if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∨ j ∈ T2 else j ∈ T1 ∧ j ∈ T2)).card < q)) := by
    have hcase : ∀ (i : Fin m) (B C : Finset (Fin (2 * q))) (useMeet : Bool),
        Disjoint (Di i) B → Disjoint (Di i) C → Disjoint B C →
        (Di i).card + B.card + C.card = 2 * q → C.card ≤ B.card →
        (∀ j, j ∈ B ↔ (if useMeet then j ∈ Si i else j ∈ Ri i)) →
        (∀ j, j ∈ C ↔ (if useMeet then j ∈ Ri i else j ∈ Si i)) →
        ∃ F : Finset (Finset (Fin (2 * q))),
          q.choose (q / 2) ≤ F.card ∧ (∀ T ∈ F, T.card = q) ∧
          (∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → T1 ∩ Di i = T2 ∩ Di i →
            (if useMeet then
              (Finset.univ.filter (fun j : Fin (2 * q) =>
                if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2)).card < q
            else
              (Finset.univ.filter (fun j : Fin (2 * q) =>
                if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∨ j ∈ T2 else j ∈ T1 ∧ j ∈ T2)).card < q)) := by
      intro i B C useMeet hDB hDC hBC hsum hCB hBiff hCiff
      have hsub_make : ∀ (L : Finset (Fin (2 * q))) (k : Nat),
          L ⊆ C → L.card ≤ q → k + L.card = q →
          q.choose (q / 2) ≤ ((Di i ∪ B).card).choose k →
          ∃ F : Finset (Finset (Fin (2 * q))),
            q.choose (q / 2) ≤ F.card ∧ (∀ T ∈ F, T.card = q) ∧
            (∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → T1 ∩ Di i = T2 ∩ Di i →
              (Finset.univ.filter (fun j : Fin (2 * q) =>
                if j ∈ Di i then j ∈ T1 else if j ∈ B then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2)).card < q) := by
        intro L k hLsub _ hkL hk_cho
        let F := ((Di i ∪ B).powersetCard k).image (fun U => U ∪ L)
        refine ⟨F, ?_, ?_, ?_⟩
        · have hinjU : Set.InjOn (fun U : Finset (Fin (2 * q)) => U ∪ L) ((Di i ∪ B).powersetCard k) := by
            intro U1 hU1 U2 hU2 heq
            have h1sub : U1 ⊆ Di i ∪ B := (Finset.mem_powersetCard.mp hU1).1
            have h2sub : U2 ⊆ Di i ∪ B := (Finset.mem_powersetCard.mp hU2).1
            have hUBL : Disjoint (Di i ∪ B) L :=
              Finset.disjoint_of_subset_right hLsub (Finset.disjoint_union_left.mpr ⟨hDC, hBC⟩)
            have hd1 : Disjoint U1 L := Finset.disjoint_of_subset_left h1sub hUBL
            have hd2 : Disjoint U2 L := Finset.disjoint_of_subset_left h2sub hUBL
            ext x
            have hx := Finset.ext_iff.mp heq x
            constructor <;> intro hxU
            · exact (Finset.mem_union.mp (hx.mp (Finset.mem_union_left L hxU))).resolve_right
                (Finset.disjoint_left.mp hd1 hxU)
            · exact (Finset.mem_union.mp (hx.mpr (Finset.mem_union_left L hxU))).resolve_right
                (Finset.disjoint_left.mp hd2 hxU)
          rw [Finset.card_image_of_injOn hinjU, Finset.card_powersetCard]
          exact hk_cho
        · intro T hT
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
          have hU' := Finset.mem_powersetCard.mp hU
          have hd : Disjoint U L := Finset.disjoint_of_subset_left hU'.1
            (Finset.disjoint_of_subset_right hLsub (Finset.disjoint_union_left.mpr ⟨hDC, hBC⟩))
          rw [Finset.card_union_of_disjoint hd, hU'.2, hkL]
        · intro T1 hT1 T2 hT2 hne hDeq
          obtain ⟨U1, hU1, rfl⟩ := Finset.mem_image.mp hT1
          obtain ⟨U2, hU2, rfl⟩ := Finset.mem_image.mp hT2
          have hU1' := Finset.mem_powersetCard.mp hU1
          have hU2' := Finset.mem_powersetCard.mp hU2
          have hUne : U1 ≠ U2 := fun h => hne (by rw [h])
          have hU12_lt : (U1 ∩ U2).card < k := by
            by_contra hge
            have hle : (U1 ∩ U2).card ≤ U1.card := Finset.card_le_card Finset.inter_subset_left
            have hs1 : U1 ∩ U2 = U1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have hs2 : U1 ∩ U2 = U2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hUne (hs1.symm.trans hs2)
          have hsub : Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ U1 ∪ L else if j ∈ B then j ∈ U1 ∪ L ∧ j ∈ U2 ∪ L else j ∈ U1 ∪ L ∨ j ∈ U2 ∪ L)
              ⊆ (U1 ∩ U2) ∪ L := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases hjD : j ∈ Di i
            · simp only [hjD, ↓reduceIte] at hj
              have hj2 : j ∈ U2 ∪ L :=
                (Finset.mem_inter.mp ((Finset.ext_iff.mp hDeq j).mp (Finset.mem_inter.mpr ⟨hj, hjD⟩))).1
              have hjL : j ∉ L := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right hLsub hDC) hjD
              exact Finset.mem_union_left L (Finset.mem_inter.mpr
                ⟨(Finset.mem_union.mp hj).resolve_right hjL, (Finset.mem_union.mp hj2).resolve_right hjL⟩)
            · simp only [hjD, ↓reduceIte] at hj
              by_cases hjB : j ∈ B
              · simp only [hjB, ↓reduceIte] at hj
                have hjL : j ∉ L := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right hLsub hBC) hjB
                exact Finset.mem_union_left L (Finset.mem_inter.mpr
                  ⟨(Finset.mem_union.mp hj.1).resolve_right hjL, (Finset.mem_union.mp hj.2).resolve_right hjL⟩)
              · simp only [hjB, ↓reduceIte] at hj
                rcases hj with h1 | h2
                · rcases Finset.mem_union.mp h1 with h1U | h1L
                  · exact absurd (hU1'.1 h1U) (by simp [hjD, hjB])
                  · exact Finset.mem_union_right _ h1L
                · rcases Finset.mem_union.mp h2 with h2U | h2L
                  · exact absurd (hU2'.1 h2U) (by simp [hjD, hjB])
                  · exact Finset.mem_union_right _ h2L
          calc (Finset.univ.filter _).card ≤ ((U1 ∩ U2) ∪ L).card := Finset.card_le_card hsub
            _ ≤ (U1 ∩ U2).card + L.card := Finset.card_union_le _ _
            _ < k + L.card := by omega
            _ = q := hkL
      have wrap : ∀ F : Finset (Finset (Fin (2 * q))),
          (∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → T1 ∩ Di i = T2 ∩ Di i →
            (Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ T1 else if j ∈ B then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2)).card < q) →
          (∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → T1 ∩ Di i = T2 ∩ Di i →
            (if useMeet then
              (Finset.univ.filter (fun j : Fin (2 * q) =>
                if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2)).card < q
            else
              (Finset.univ.filter (fun j : Fin (2 * q) =>
                if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∨ j ∈ T2 else j ∈ T1 ∧ j ∈ T2)).card < q)) := by
        intro F hF T1 hT1 T2 hT2 hne hDeq
        have hlt := hF T1 hT1 T2 hT2 hne hDeq
        cases useMeet
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have heq : Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∨ j ∈ T2 else j ∈ T1 ∧ j ∈ T2) =
              Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ T1 else if j ∈ B then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjD : j ∈ Di i
            · simp [hjD]
            · have hjD' : p (i, j) ∉ D := by simpa [Di] using hjD
              have hB_eq : j ∈ B ↔ j ∉ Si i := by
                rw [hBiff j]; simp only [Bool.false_eq_true, ↓reduceIte]
                simp only [Si, Ri, Finset.mem_filter, Finset.mem_univ, true_and]
                tauto
              by_cases hjS : j ∈ Si i <;> simp [hjD, hjS, hB_eq]
          rwa [heq]
        · simp only [↓reduceIte]
          have heq : Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ T1 else if j ∈ Si i then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2) =
              Finset.univ.filter (fun j : Fin (2 * q) =>
              if j ∈ Di i then j ∈ T1 else if j ∈ B then j ∈ T1 ∧ j ∈ T2 else j ∈ T1 ∨ j ∈ T2) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjD : j ∈ Di i
            · simp [hjD]
            · have hB_eq : j ∈ B ↔ j ∈ Si i := by simpa using hBiff j
              simp [hjD, hB_eq]
          rwa [heq]
      by_cases hCbig : q - q / 2 ≤ C.card
      · obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hCbig
        have hk_cho : q.choose (q / 2) ≤ (Di i ∪ B).card.choose (q / 2) := by
          rw [Finset.card_union_of_disjoint hDB]
          exact Nat.choose_le_choose (q / 2) (by omega)
        obtain ⟨F, hFc, hFT, hFlt⟩ := hsub_make L (q / 2) hLsub (by omega) (by omega) hk_cho
        exact ⟨F, hFc, hFT, wrap F hFlt⟩
      · have hClt : C.card < q - q / 2 := by omega
        have hk_cho : q.choose (q / 2) ≤ (Di i ∪ B).card.choose (q - C.card) := by
          rw [Finset.card_union_of_disjoint hDB, show (Di i).card + B.card = 2 * q - C.card by omega]
          rw [← Nat.choose_symm (by omega : q - C.card ≤ 2 * q - C.card), show 2 * q - C.card - (q - C.card) = q by omega]
          exact choose_ge_middle_sub hq hClt
        obtain ⟨F, hFc, hFT, hFlt⟩ := hsub_make C (q - C.card) Finset.Subset.rfl (by omega) (by omega) hk_cho
        exact ⟨F, hFc, hFT, wrap F hFlt⟩
    intro i
    by_cases hSR : (Ri i).card ≤ (Si i).card
    · obtain ⟨F, hF⟩ := hcase i (Si i) (Ri i) true (hpart_disj i).1 (hpart_disj i).2.1
        (hpart_disj i).2.2 (hpart_sum i) hSR (fun _ => by simp) (fun _ => by simp)
      exact ⟨true, F, hF⟩
    · obtain ⟨F, hF⟩ := hcase i (Ri i) (Si i) false (hpart_disj i).2.1 (hpart_disj i).1
        (hpart_disj i).2.2.symm (by have := hpart_sum i; omega) (by omega)
        (fun _ => by simp) (fun _ => by simp)
      exact ⟨false, F, hF⟩
  choose useMeet F hFcard hFT hFlt using hblockFam
  let ProdSet : Finset (Finset (Fin m × Fin (2 * q))) :=
    Finset.univ.filter (fun X => ∀ i : Fin m, Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X) ∈ F i)
  have hProd_target : ∀ X ∈ ProdSet, target X := by
    intro X hX i
    simp only [ProdSet, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    exact hFT i _ (hX i)
  have hProd_card : (q.choose (q / 2)) ^ m ≤ ProdSet.card := by
    let PiFam : Finset (∀ i ∈ (Finset.univ : Finset (Fin m)), Finset (Fin (2 * q))) := Finset.univ.pi F
    have hPi_card : PiFam.card = ∏ i : Fin m, (F i).card := by
      simp [PiFam, Finset.card_pi]
    let toProd : (∀ i ∈ (Finset.univ : Finset (Fin m)), Finset (Fin (2 * q))) → Finset (Fin m × Fin (2 * q)) :=
      fun g => Finset.univ.filter (fun z => z.2 ∈ g z.1 (Finset.mem_univ z.1))
    have himg : PiFam.image toProd ⊆ ProdSet := by
      intro X hX
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hX
      simp only [ProdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have heq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ toProd g) =
          g i (Finset.mem_univ i) := by
        ext j; simp [toProd]
      rw [heq]
      exact Finset.mem_pi.mp hg i (Finset.mem_univ i)
    have hinjPi : Set.InjOn toProd PiFam := by
      intro g1 _ g2 _ heq
      ext i _ j
      have hx := Finset.ext_iff.mp heq (i, j)
      simpa [toProd] using hx
    calc (q.choose (q / 2)) ^ m = ∏ _ : Fin m, q.choose (q / 2) := by simp
      _ ≤ ∏ i : Fin m, (F i).card := Finset.prod_le_prod' (fun i _ => hFcard i)
      _ = PiFam.card := hPi_card.symm
      _ = (PiFam.image toProd).card := (Finset.card_image_of_injOn hinjPi).symm
      _ ≤ ProdSet.card := Finset.card_le_card himg
  have hwit : ∀ X ∈ ProdSet, ∃ C, opt G w C ∧ sig p C = X :=
    fun X hX => (hsurj X).mp (hProd_target X hX)
  choose cov hcov using hwit
  let mapD : Finset (Fin m × Fin (2 * q)) → Finset (Fin N) :=
    fun X => if h : X ∈ ProdSet then cov X h ∩ D else ∅
  have hmapD_sub : ∀ X ∈ ProdSet, mapD X ∈ D.powerset := by
    intro X hX
    simp only [mapD, dif_pos hX, Finset.mem_powerset]
    exact Finset.inter_subset_right
  have hmapD_inj : Set.InjOn mapD ProdSet := by
    intro X1 hX1 X2 hX2 heq
    rw [Finset.mem_coe] at hX1 hX2
    by_contra hne
    have hDeq : cov X1 hX1 ∩ D = cov X2 hX2 ∩ D := by
      dsimp only [mapD] at heq
      rw [dif_pos hX1, dif_pos hX2] at heq
      exact heq
    have hex_i : ∃ i : Fin m,
        Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X1) ≠
        Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X2) := by
      by_contra hall
      push_neg at hall
      apply hne
      ext ⟨i, j⟩
      have := Finset.ext_iff.mp (hall i) j
      simpa using this
    obtain ⟨i, hi⟩ := hex_i
    have hX1F : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X1) ∈ F i :=
      (Finset.mem_filter.mp hX1).2 i
    have hX2F : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X2) ∈ F i :=
      (Finset.mem_filter.mp hX2).2 i
    have hDi_eq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X1) ∩ Di i =
        Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X2) ∩ Di i := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Di]
      have hs1 := (hcov X1 hX1).2
      have hs2 := (hcov X2 hX2).2
      rw [← hs1, ← hs2]
      simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hc, hd⟩
      · exact ⟨(Finset.mem_inter.mp (Finset.ext_iff.mp hDeq (p (i, j)) |>.mp (Finset.mem_inter.mpr ⟨hc, hd⟩))).1, hd⟩
      · exact ⟨(Finset.mem_inter.mp (Finset.ext_iff.mp hDeq (p (i, j)) |>.mpr (Finset.mem_inter.mpr ⟨hc, hd⟩))).1, hd⟩
    have hflt := hFlt i _ hX1F _ hX2F hi hDi_eq
    by_cases hum : useMeet i = true
    · rw [if_pos hum] at hflt
      let Cm := latMeet D S (cov X1 hX1) (cov X2 hX2)
      have hCm_opt : opt G w Cm := latMeet_opt hbip (hcov X1 hX1).1 (hcov X2 hX2).1 hDeq
      have hCm_t : ∃ C, opt G w C ∧ sig p C = sig p Cm := ⟨Cm, hCm_opt, rfl⟩
      have htarg : target (sig p Cm) := by

        exact (hsurj (sig p Cm)).mpr ⟨Cm, hCm_opt, rfl⟩
      have hcard_q := htarg i
      have hsub_eq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ sig p Cm) =
          Finset.univ.filter (fun j : Fin (2 * q) =>
            if j ∈ Di i then j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1)
            else if j ∈ Si i then
              j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1) ∧ j ∈ Finset.univ.filter (fun j => (i, j) ∈ X2)
            else j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1) ∨ j ∈ Finset.univ.filter (fun j => (i, j) ∈ X2)) := by
        ext j
        have hs1 := (hcov X1 hX1).2
        have hs2 := (hcov X2 hX2).2
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hs1, ← hs2]
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and, Di, Si]
        by_cases hjD : p (i, j) ∈ D
        · simp [hjD, mem_latMeet_D hjD, Cm]
        · by_cases hjS : p (i, j) ∈ S
          · simp [hjD, hjS, mem_latMeet_S hjD hjS, Cm]
          · simp [hjD, hjS, mem_latMeet_R hjD hjS, Cm]
      rw [hsub_eq] at hcard_q
      omega
    · have humf : useMeet i = false := Bool.eq_false_iff.mpr hum
      rw [if_neg hum] at hflt
      let Cj := latJoin D S (cov X1 hX1) (cov X2 hX2)
      have hCj_opt : opt G w Cj := latJoin_opt hbip (hcov X1 hX1).1 (hcov X2 hX2).1 hDeq
      have htarg : target (sig p Cj) := (hsurj (sig p Cj)).mpr ⟨Cj, hCj_opt, rfl⟩
      have hcard_q := htarg i
      have hsub_eq : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ sig p Cj) =
          Finset.univ.filter (fun j : Fin (2 * q) =>
            if j ∈ Di i then j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1)
            else if j ∈ Si i then
              j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1) ∨ j ∈ Finset.univ.filter (fun j => (i, j) ∈ X2)
            else j ∈ Finset.univ.filter (fun j => (i, j) ∈ X1) ∧ j ∈ Finset.univ.filter (fun j => (i, j) ∈ X2)) := by
        ext j
        have hs1 := (hcov X1 hX1).2
        have hs2 := (hcov X2 hX2).2
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hs1, ← hs2]
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and, Di, Si]
        by_cases hjD : p (i, j) ∈ D
        · simp [hjD, mem_latJoin_D hjD, Cj]
        · by_cases hjS : p (i, j) ∈ S
          · simp [hjD, hjS, mem_latJoin_S hjD hjS, Cj]
          · simp [hjD, hjS, mem_latJoin_R hjD hjS, Cj]
      rw [hsub_eq] at hcard_q
      omega
  calc (q.choose (q / 2)) ^ m ≤ ProdSet.card := hProd_card
    _ = (ProdSet.image mapD).card := (Finset.card_image_of_injOn hmapD_inj).symm
    _ ≤ D.powerset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmapD_sub)
    _ = 2 ^ D.card := Finset.card_powerset D
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hD

def coversBlock {m q : Nat} (σ : Equiv.Perm (Fin q)) (X : Finset (Fin m × Fin (2 * q))) (i : Fin m) : Prop :=
  ∀ j : Fin q, ((i, ⟨j.val, by omega⟩) ∈ X) ↔ ((i, ⟨q + (σ j).val, by omega⟩) ∉ X)

def coversAll {m q : Nat} (π : Fin m → Equiv.Perm (Fin q)) (X : Finset (Fin m × Fin (2 * q))) : Prop :=
  ∀ i : Fin m, coversBlock (π i) X i

lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) : Fintype.card (α ≃ β) = Nat.factorial (Fintype.card α) := by
  have e : α ≃ β := Fintype.equivOfCardEq h
  have e2 : (α ≃ β) ≃ Equiv.Perm α :=
    { toFun := fun f => f.trans e.symm
      invFun := fun g => g.trans e
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr e2, Fintype.card_perm]

lemma card_coversBlock {m q : Nat} (X : Finset (Fin m × Fin (2 * q))) (ht : target X) (i : Fin m) :
    q.choose (q / 2) * (Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => coversBlock σ X i)).card ≥ Nat.factorial q := by
  let A : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => (i, ⟨j.val, by omega⟩) ∈ X)
  let B : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => (i, ⟨q + j.val, by omega⟩) ∉ X)
  have hAB : A.card = B.card := by
    let X_i := Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X)
    have hXi_card : X_i.card = q := ht i
    let X_lo := X_i.filter (fun j : Fin (2 * q) => j.val < q)
    let X_hi := X_i.filter (fun j : Fin (2 * q) => q ≤ j.val)
    have hsum : X_lo.card + X_hi.card = q := by
      have hunion : X_lo ∪ X_hi = X_i := by
        ext j; simp only [X_lo, X_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h; by_cases hj : j.val < q
          · exact Or.inl ⟨h, hj⟩
          · exact Or.inr ⟨h, by omega⟩
      have hdisj : Disjoint X_lo X_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hu : (X_lo ∪ X_hi).card = q := by rw [hunion, hXi_card]
      rw [Finset.card_union_of_disjoint hdisj] at hu
      exact hu
    have hA_eq : A.card = X_lo.card := by
      refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [X_lo, X_i, hj]
      · intro j1 _ j2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; exact this
      · intro j hj; simp only [X_lo, X_i, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj.2⟩, by simp [A, hj.1], by ext; rfl⟩
    have hB_eq : B.card = q - X_hi.card := by
      let Y_hi := (Finset.univ.filter (fun j : Fin (2 * q) => q ≤ j.val)) \ X_hi
      have hY_card : Y_hi.card = q - X_hi.card := by
        have hsub : X_hi ⊆ Finset.univ.filter (fun j : Fin (2 * q) => q ≤ j.val) :=
          fun j hj => by simp only [X_hi, Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
        rw [Finset.card_sdiff_of_subset hsub]
        have hhalf : (Finset.univ.filter (fun j : Fin (2 * q) => q ≤ j.val)).card = (Finset.univ : Finset (Fin q)).card := by
          refine Finset.card_bij (fun j _ => ⟨j.val - q, by omega⟩) ?_ ?_ ?_
          · intro j _; simp
          · intro j1 hj1 j2 hj2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            ext; have := congrArg Fin.val heq; dsimp at this; omega
          · intro r _; exact ⟨⟨q + r.val, by omega⟩, by simp, by ext; simp⟩
        rw [Finset.card_univ, Fintype.card_fin] at hhalf
        rw [hhalf]
      rw [← hY_card]
      refine Finset.card_bij (fun j _ => ⟨q + j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [Y_hi, X_hi, X_i, hj]
      · intro j1 _ j2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro j hj
        simp only [Y_hi, Finset.mem_sdiff, X_hi, X_i, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - q, by omega⟩, ?_, by ext; simp; omega⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨q + (j.val - q), by omega⟩ : Fin (2 * q)) = j := by ext; simp; omega
        rw [this]
        intro hm
        exact hj.2 ⟨hm, hj.1⟩
    omega
  have hAc_eq : (Aᶜ : Finset (Fin q)).card = (Bᶜ : Finset (Fin q)).card := by
    simp only [Finset.card_compl, Finset.card_fin, hAB]
  let Goods := Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => coversBlock σ X i)
  have heq_type : { σ : Equiv.Perm (Fin q) // σ ∈ Goods } ≃ ((↥A ≃ ↥B) × (↥(Aᶜ) ≃ ↥(Bᶜ))) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hmem : ∀ j : Fin q, j ∈ A ↔ σ j ∈ B := by
          intro j
          have hc := (Finset.mem_filter.mp hσ).2 j
          simpa [A, B] using hc
        ({ toFun := fun ⟨j, hj⟩ => ⟨σ j, (hmem j).mp hj⟩
           invFun := fun ⟨k, hk⟩ => ⟨σ.symm k, (hmem (σ.symm k)).mpr (by simpa using hk)⟩
           left_inv := fun ⟨j, _⟩ => by ext; simp
           right_inv := fun ⟨k, _⟩ => by ext; simp },
         { toFun := fun ⟨j, hj⟩ => ⟨σ j, by
             simp only [Finset.mem_compl] at hj ⊢
             exact fun hm => hj ((hmem j).mpr hm)⟩
           invFun := fun ⟨k, hk⟩ => ⟨σ.symm k, by
             simp only [Finset.mem_compl] at hk ⊢
             exact fun hm => hk (by simpa using (hmem (σ.symm k)).mp hm)⟩
           left_inv := fun ⟨j, _⟩ => by ext; simp
           right_inv := fun ⟨k, _⟩ => by ext; simp })
      invFun := fun ⟨f, g⟩ =>
        ⟨{ toFun := fun j => if hj : j ∈ A then (f ⟨j, hj⟩).1 else (g ⟨j, Finset.mem_compl.mpr hj⟩).1
           invFun := fun k => if hk : k ∈ B then (f.symm ⟨k, hk⟩).1 else (g.symm ⟨k, Finset.mem_compl.mpr hk⟩).1
           left_inv := fun j => by
             by_cases hj : j ∈ A
             · simp [hj, (f ⟨j, hj⟩).2]
             · have hg : (g ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ B :=
                 Finset.mem_compl.mp (g ⟨j, Finset.mem_compl.mpr hj⟩).2
               simp [hj, hg]
           right_inv := fun k => by
             by_cases hk : k ∈ B
             · simp [hk, (f.symm ⟨k, hk⟩).2]
             · have hg : (g.symm ⟨k, Finset.mem_compl.mpr hk⟩).1 ∉ A :=
                 Finset.mem_compl.mp (g.symm ⟨k, Finset.mem_compl.mpr hk⟩).2
               simp [hk, hg] },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
           simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
           by_cases hj : j ∈ A
           · have hf := (f ⟨j, hj⟩).2
             simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hf
             simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
             simp [hj, hf]
           · have hg := Finset.mem_compl.mp (g ⟨j, Finset.mem_compl.mpr hj⟩).2
             simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hg
             simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
             simp [hj, hg]⟩⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext j; simp only [Equiv.coe_fn_mk]; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        ext x <;> simp only [Equiv.coe_fn_mk]
        · simp [x.2]
        · simp [Finset.mem_compl.mp x.2] }
  have hGoods_card : Goods.card = Nat.factorial A.card * Nat.factorial (q - A.card) := by
    rw [← Fintype.card_coe Goods, Fintype.card_congr heq_type, Fintype.card_prod]
    have h1 : Fintype.card (↥A ≃ ↥B) = Nat.factorial A.card := by
      simpa only [Fintype.card_coe] using
        card_equiv_of_card_eq (α := ↥A) (β := ↥B) (by simpa only [Fintype.card_coe] using hAB)
    have h2 : Fintype.card (↥(Aᶜ) ≃ ↥(Bᶜ)) = Nat.factorial (Aᶜ).card := by
      simpa only [Fintype.card_coe] using
        card_equiv_of_card_eq (α := ↥(Aᶜ)) (β := ↥(Bᶜ)) (by simpa only [Fintype.card_coe] using hAc_eq)
    rw [h1, h2, Finset.card_compl, Fintype.card_fin]
  rw [hGoods_card]
  have hAle : A.card ≤ q := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
  have hcho := Nat.choose_mul_factorial_mul_factorial hAle
  have hmid : q.choose A.card ≤ q.choose (q / 2) := Nat.choose_le_middle A.card q
  calc Nat.factorial q = q.choose A.card * (Nat.factorial A.card * Nat.factorial (q - A.card)) := by rw [← hcho]; ring
    _ ≤ q.choose (q / 2) * (Nat.factorial A.card * Nat.factorial (q - A.card)) := Nat.mul_le_mul_right _ hmid

lemma card_coversAll {m q : Nat} (X : Finset (Fin m × Fin (2 * q))) (ht : target X) :
    (q.choose (q / 2)) ^ m *
      (Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin q) => coversAll π X)).card ≥
      Fintype.card (Fin m → Equiv.Perm (Fin q)) := by
  let S : ∀ i : Fin m, Finset (Equiv.Perm (Fin q)) :=
    fun i => Finset.univ.filter (fun σ : Equiv.Perm (Fin q) => coversBlock σ X i)
  let toFun : (∀ i ∈ (Finset.univ : Finset (Fin m)), Equiv.Perm (Fin q)) → (Fin m → Equiv.Perm (Fin q)) :=
    fun g i => g i (Finset.mem_univ i)
  have hfilt : Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin q) => coversAll π X) =
      (Finset.univ.pi S).image toFun := by
    ext π
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_pi, S, Finset.mem_filter, coversAll]
    constructor
    · intro h
      refine ⟨fun i _ => π i, fun i _ => h i, ?_⟩
      ext i; rfl
    · rintro ⟨g, hg, hπ⟩
      rw [← hπ]
      intro i
      exact hg i True.intro
  have hinj : Set.InjOn toFun (Finset.univ.pi S) := by
    intro g1 _ g2 _ heq
    funext i _
    exact Equiv.ext fun x => congrArg (fun f => (f i) x) heq
  rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  calc (Nat.factorial q) ^ m = ∏ _ : Fin m, Nat.factorial q := by simp
    _ ≤ ∏ i : Fin m, (q.choose (q / 2) * (S i).card) :=
        Finset.prod_le_prod' (fun i _ => card_coversBlock X ht i)
    _ = (q.choose (q / 2)) ^ m * ∏ i : Fin m, (S i).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

lemma bernoulli_nat {M : Nat} (hM : 2 ≤ M) : 2 * (M - 1) ^ M < M ^ M := by
  have hpow : M ^ M = ((M - 1) + 1) ^ M := by congr 1; omega
  have hmem0 : M - 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hne : M - 1 ≠ M := by omega
  have hsum : (∑ k ∈ Finset.range (M + 1), (M - 1) ^ k * 1 ^ (M - k) * M.choose k) ≥
      (M - 1) ^ (M - 1) * 1 ^ (M - (M - 1)) * M.choose (M - 1) +
      (M - 1) ^ M * 1 ^ (M - M) * M.choose M := by
    have hsub : {M - 1, M} ⊆ Finset.range (M + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc _ ≥ ∑ k ∈ ({M - 1, M} : Finset Nat), (M - 1) ^ k * 1 ^ (M - k) * M.choose k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [Finset.sum_pair hne]
  simp only [one_pow, mul_one, Nat.choose_self] at hsum
  have hch : M.choose (M - 1) = M := by
    rw [← Nat.choose_symm (by omega : M - 1 ≤ M), show M - (M - 1) = 1 by omega, Nat.choose_one_right]
  rw [hch] at hsum
  have hpos : 0 < (M - 1) ^ (M - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hM1 : M - 1 + 1 = M := by omega
  have hmul_eq : (M - 1) ^ M = (M - 1) * (M - 1) ^ (M - 1) := by
    calc (M - 1) ^ M = (M - 1) ^ (M - 1 + 1) := by rw [hM1]
      _ = (M - 1) * (M - 1) ^ (M - 1) := by rw [pow_succ']
  have hlt1 : 2 * (M - 1) ^ M < (2 * M - 1) * (M - 1) ^ (M - 1) := by
    rw [hmul_eq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hle2 : (2 * M - 1) * (M - 1) ^ (M - 1) ≤ M ^ M := by
    have hsum_eq : ∑ k ∈ Finset.range (M + 1), (M - 1) ^ k * M.choose k = M ^ M := by
      have hadd := add_pow (M - 1) 1 M
      simp only [one_pow, mul_one, Nat.cast_id] at hadd
      rw [← hadd, ← hpow]
    rw [hsum_eq, mul_comm ((M - 1) ^ (M - 1)) M] at hsum
    calc (2 * M - 1) * (M - 1) ^ (M - 1)
        = (M + (M - 1)) * (M - 1) ^ (M - 1) := by congr 1; omega
      _ = M * (M - 1) ^ (M - 1) + (M - 1) * (M - 1) ^ (M - 1) := add_mul _ _ _
      _ ≤ M ^ M := by rw [← hmul_eq]; exact hsum
  omega

lemma greedy_matchings {m q K : Nat} (hm : 0 < m) (hq : 0 < q)
    (hK : (2 * m * q + 1) * (q.choose (q / 2)) ^ m ≤ K) :
    ∃ f : Fin K → (Fin m → Equiv.Perm (Fin q)),
      ∀ X : Finset (Fin m × Fin (2 * q)), target X → ∃ idx : Fin K, coversAll (f idx) X := by
  let B := q.choose (q / 2)
  let M := B ^ m
  have hB_pos : 0 < B := Nat.choose_pos (Nat.div_le_self q 2)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.ne_of_gt hB_pos))
  let T : Finset (Finset (Fin m × Fin (2 * q))) := Finset.univ.filter target
  have hT_le : T.card ≤ 2 ^ (2 * m * q) := by
    calc T.card ≤ (Finset.univ : Finset (Finset (Fin m × Fin (2 * q)))).card := Finset.card_le_univ T
      _ = 2 ^ Fintype.card (Fin m × Fin (2 * q)) := by rw [Finset.card_univ, Fintype.card_finset]
      _ = 2 ^ (2 * m * q) := by simp [Fintype.card_prod]; ring_nf
  have hstep : ∀ U : Finset (Finset (Fin m × Fin (2 * q))), U ⊆ T → U.Nonempty →
      ∃ π : Fin m → Equiv.Perm (Fin q), M * (U.filter (fun X => ¬ coversAll π X)).card ≤ (M - 1) * U.card := by
    intro U hUT hUne
    have hsum : M * ∑ π : Fin m → Equiv.Perm (Fin q), (U.filter (fun X => coversAll π X)).card ≥
        U.card * Fintype.card (Fin m → Equiv.Perm (Fin q)) := by
      have hswap : ∑ π : Fin m → Equiv.Perm (Fin q), (U.filter (fun X => coversAll π X)).card =
          ∑ X ∈ U, (Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin q) => coversAll π X)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc ∑ X ∈ U, M * (Finset.univ.filter (fun π => coversAll π X)).card
          ≥ ∑ _ ∈ U, Fintype.card (Fin m → Equiv.Perm (Fin q)) :=
            Finset.sum_le_sum fun X hX => card_coversAll X (Finset.mem_filter.mp (hUT hX)).2
        _ = U.card * Fintype.card (Fin m → Equiv.Perm (Fin q)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hPi_pos : 0 < Fintype.card (Fin m → Equiv.Perm (Fin q)) := Fintype.card_pos
    have hex : ∃ π : Fin m → Equiv.Perm (Fin q),
        M * (U.filter (fun X => coversAll π X)).card ≥ U.card := by
      by_contra hall
      push_neg at hall
      have hlt : ∑ π : Fin m → Equiv.Perm (Fin q), M * (U.filter (fun X => coversAll π X)).card <
          ∑ _ : Fin m → Equiv.Perm (Fin q), U.card :=
        Finset.sum_lt_sum (fun π _ => Nat.le_of_lt (hall π)) ⟨fun _ => Equiv.refl _, Finset.mem_univ _, hall _⟩
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card _) U.card] at hlt
      omega
    obtain ⟨π, hπ⟩ := hex
    refine ⟨π, ?_⟩
    have hsplit : (U.filter (fun X => coversAll π X)).card + (U.filter (fun X => ¬ coversAll π X)).card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have hmul : M * (U.filter (fun X => coversAll π X)).card + M * (U.filter (fun X => ¬ coversAll π X)).card = M * U.card := by
      rw [← mul_add, hsplit]
    have : M * U.card = (M - 1) * U.card + U.card := by
      rw [← Nat.add_one_mul (M - 1) U.card, Nat.sub_add_cancel hM_pos]
    omega
  have hiter : ∀ (t : Nat), ∃ (g : Fin t → (Fin m → Equiv.Perm (Fin q))) (Ut : Finset (Finset (Fin m × Fin (2 * q)))),
      Ut ⊆ T ∧ (∀ X ∈ T, X ∉ Ut → ∃ idx : Fin t, coversAll (g idx) X) ∧
      M ^ t * Ut.card ≤ (M - 1) ^ t * T.card := by
    intro t
    induction t with
    | zero =>
      exact ⟨Fin.elim0, T, Finset.Subset.rfl, fun _ _ h => absurd ‹_› h, by simp⟩
    | succ t ih =>
      obtain ⟨g, Ut, hUtT, hcov, hcard⟩ := ih
      by_cases hne : Ut.Nonempty
      · obtain ⟨π, hπ⟩ := hstep Ut hUtT hne
        let Ut1 := Ut.filter (fun X => ¬ coversAll π X)
        let g1 : Fin (t + 1) → (Fin m → Equiv.Perm (Fin q)) :=
          Fin.snoc g π
        refine ⟨g1, Ut1, (Finset.filter_subset _ _).trans hUtT, ?_, ?_⟩
        · intro X hXT hXnot
          by_cases hXin : X ∈ Ut
          · have : coversAll π X := by
              by_contra hnc
              exact hXnot (Finset.mem_filter.mpr ⟨hXin, hnc⟩)
            exact ⟨Fin.last t, by simpa [g1] using this⟩
          · obtain ⟨idx, hidx⟩ := hcov X hXT hXin
            exact ⟨idx.castSucc, by simpa [g1] using hidx⟩
        · calc M ^ (t + 1) * Ut1.card = M ^ t * (M * Ut1.card) := by ring
            _ ≤ M ^ t * ((M - 1) * Ut.card) := Nat.mul_le_mul_left _ hπ
            _ = (M - 1) * (M ^ t * Ut.card) := by ring
            _ ≤ (M - 1) * ((M - 1) ^ t * T.card) := Nat.mul_le_mul_left _ hcard
            _ = (M - 1) ^ (t + 1) * T.card := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        refine ⟨Fin.snoc g (fun _ => Equiv.refl _), ∅, Finset.empty_subset _, ?_, by simp⟩
        intro X hXT _
        obtain ⟨idx, hidx⟩ := hcov X hXT (by simp)
        exact ⟨idx.castSucc, by simpa using hidx⟩
  obtain ⟨f, UK, _, hcovK, hcardK⟩ := hiter K
  have hUK_empty : UK.card = 0 := by
    by_cases hM1 : M = 1
    · have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
      have hzero : (M - 1) ^ K = 0 := by rw [hM1]; simp [Nat.ne_of_gt hKpos]
      rw [hzero, zero_mul] at hcardK
      have hMpow : 0 < M ^ K := Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.ne_of_gt hM_pos))
      nlinarith
    · have hM2 : 2 ≤ M := by omega
      have hbern : 2 * (M - 1) ^ M < M ^ M := bernoulli_nat hM2
      have h2mq : 0 < 2 * m * q := by positivity
      have hpow_strict : 2 ^ (2 * m * q) * (M - 1) ^ (2 * m * q * M) < M ^ (2 * m * q * M) := by
        have hlt_pow : (2 * (M - 1) ^ M) ^ (2 * m * q) < (M ^ M) ^ (2 * m * q) :=
          Nat.pow_lt_pow_left hbern (Nat.ne_of_gt h2mq)
        simpa only [mul_pow, ← pow_mul, mul_comm M (2 * m * q)] using hlt_pow
      have hK_ge : 2 * m * q * M ≤ K := by
        calc 2 * m * q * M ≤ (2 * m * q + 1) * M := by nlinarith
          _ ≤ K := hK
      have hM_ge_sub : (M - 1) ^ (K - 2 * m * q * M) ≤ M ^ (K - 2 * m * q * M) :=
        Nat.pow_le_pow_left (Nat.sub_le M 1) _
      have hsplit1 : (M - 1) ^ K = (M - 1) ^ (2 * m * q * M) * (M - 1) ^ (K - 2 * m * q * M) := by
        rw [← pow_add, Nat.add_sub_cancel' hK_ge]
      have hsplit2 : M ^ K = M ^ (2 * m * q * M) * M ^ (K - 2 * m * q * M) := by
        rw [← pow_add, Nat.add_sub_cancel' hK_ge]
      have hlt_final : (M - 1) ^ K * T.card < M ^ K := by
        calc (M - 1) ^ K * T.card ≤ (M - 1) ^ K * 2 ^ (2 * m * q) := Nat.mul_le_mul_left _ hT_le
          _ = (2 ^ (2 * m * q) * (M - 1) ^ (2 * m * q * M)) * (M - 1) ^ (K - 2 * m * q * M) := by
              rw [hsplit1]; ring
          _ < M ^ (2 * m * q * M) * (M - 1) ^ (K - 2 * m * q * M) :=
              Nat.mul_lt_mul_of_pos_right hpow_strict (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
          _ ≤ M ^ (2 * m * q * M) * M ^ (K - 2 * m * q * M) :=
              Nat.mul_le_mul_left _ hM_ge_sub
          _ = M ^ K := hsplit2.symm
      by_contra hne
      have h1 : 1 ≤ UK.card := Nat.pos_of_ne_zero hne
      have h2 : M ^ K ≤ M ^ K * UK.card := Nat.le_mul_of_pos_right _ h1
      omega
  refine ⟨f, fun X hXt => ?_⟩
  have hXnot : X ∉ UK := fun hm => by
    have := Finset.card_pos.mpr ⟨X, hm⟩; omega
  exact hcovK X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXt⟩) hXnot

def ordEdge {N : Nat} (u v : Fin N) : Fin N × Fin N :=
  if u.val ≤ v.val then (u, v) else (v, u)

lemma ordEdge_lt {N : Nat} {u v : Fin N} (hne : u ≠ v) : (ordEdge u v).1 < (ordEdge u v).2 := by
  simp only [ordEdge]
  split_ifs with h
  · exact lt_of_le_of_ne h hne
  · exact Nat.lt_of_not_le h

lemma mem_cover_ordEdge {N : Nat} {u v : Fin N} {C : Finset (Fin N)}
    (hc : (ordEdge u v).1 ∈ C ∨ (ordEdge u v).2 ∈ C) : u ∈ C ∨ v ∈ C := by
  simp only [ordEdge] at hc
  split_ifs at hc
  · exact hc
  · exact hc.symm

lemma mem_ordEdge_iff {N : Nat} {u v : Fin N} {S : Finset (Fin N)} :
    ((ordEdge u v).1 ∈ S ↔ (ordEdge u v).2 ∉ S) ↔ (u ∈ S ↔ v ∉ S) := by
  simp only [ordEdge]
  split_ifs <;> tauto

lemma ordEdge_not_D {N : Nat} {u v : Fin N} {D : Finset (Fin N)} :
    ((ordEdge u v).1 ∉ D ∧ (ordEdge u v).2 ∉ D) ↔ (u ∉ D ∧ v ∉ D) := by
  simp only [ordEdge]
  split_ifs <;> tauto

lemma dir2_construct {m q d : Nat} (hm : 0 < m) (hq : 0 < q)
    (hbound : (2 * m * q + 1) * (q.choose (q / 2)) ^ m ≤ 2 ^ d) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin m × Fin (2 * q) → Fin N) (D S : Finset (Fin N)),
      D.card ≤ d ∧ bip G D S ∧ (∀ e ∈ G, e.1 < e.2) ∧
      ∀ X, target X ↔ ∃ C, opt G w C ∧ sig p C = X := by
  obtain ⟨f, hf⟩ := greedy_matchings hm hq hbound
  let K := 2 ^ d
  let eK : Finset (Fin d) ≃ Fin K := Fintype.equivFinOfCardEq (by simp [K])
  let offD := 2 * m * q
  let offXp := offD + d
  let offY := offXp + d
  let offA := offY + d
  let offB := offA + K * m * q
  let N := offB + K * m * q
  let p : Fin m × Fin (2 * q) → Fin N := fun ⟨i, j⟩ =>
    ⟨i.val * (2 * q) + j.val, by
      have hi := i.isLt; have hj := j.isLt
      have hsub : i.val * (2 * q) + j.val < 2 * m * q := by
        calc i.val * (2 * q) + j.val < i.val * (2 * q) + 2 * q := by omega
          _ = (i.val + 1) * (2 * q) := by ring
          _ ≤ m * (2 * q) := Nat.mul_le_mul_right _ hi
          _ = 2 * m * q := by ring
      dsimp only [N, offB, offA, offY, offXp, offD]; omega⟩
  let dV : Fin d → Fin N := fun t => ⟨offD + t.val, by dsimp only [N, offB, offA, offY, offXp]; omega⟩
  let xpV : Fin d → Fin N := fun t => ⟨offXp + t.val, by dsimp only [N, offB, offA, offY]; omega⟩
  let yV : Fin d → Fin N := fun t => ⟨offY + t.val, by dsimp only [N, offB, offA]; omega⟩
  let pairIdx : Fin K → Fin m → Fin q → Nat :=
    fun idx i r => idx.val * (m * q) + i.val * q + r.val
  have hpair_lt : ∀ idx i r, pairIdx idx i r < K * m * q := by
    intro idx i r
    have h1 := idx.isLt; have h2 := i.isLt; have h3 := r.isLt
    dsimp only [pairIdx]
    have h23 : i.val * q + r.val < m * q := by
      calc i.val * q + r.val < i.val * q + q := by omega
        _ = (i.val + 1) * q := by ring
        _ ≤ m * q := Nat.mul_le_mul_right _ h2
    calc idx.val * (m * q) + i.val * q + r.val < idx.val * (m * q) + m * q := by omega
      _ = (idx.val + 1) * (m * q) := by ring
      _ ≤ K * (m * q) := Nat.mul_le_mul_right _ h1
      _ = K * m * q := by ring
  let aV : Fin K → Fin m → Fin q → Fin N :=
    fun idx i r => ⟨offA + pairIdx idx i r, by have := hpair_lt idx i r; dsimp only [N, offB]; omega⟩
  let bV : Fin K → Fin m → Fin q → Fin N :=
    fun idx i r => ⟨offB + pairIdx idx i r, by have := hpair_lt idx i r; dsimp only [N]; omega⟩
  let uPort : Fin m → Fin q → Fin N := fun i r => p (i, ⟨r.val, by omega⟩)
  let vPort : Fin K → Fin m → Fin q → Fin N :=
    fun idx i r => p (i, ⟨q + (f idx i r).val, by omega⟩)
  let D : Finset (Fin N) := Finset.univ.image dV
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun z : Fin N =>
      (z.val < offD ∧ z.val % (2 * q) < q) ∨
      (offXp ≤ z.val ∧ z.val < offY) ∨
      offB ≤ z.val)
  let Wx : Nat := 4 * m * q * K + 1
  let w : Fin N → Nat := fun z =>
    if z.val < offD then 1
    else if z.val < offXp then 2 * Wx
    else if z.val < offA then Wx
    else 2
  let E_d1 : Finset (Fin N × Fin N) := Finset.univ.image (fun t : Fin d => ordEdge (dV t) (xpV t))
  let E_d2 : Finset (Fin N × Fin N) := Finset.univ.image (fun t : Fin d => ordEdge (dV t) (yV t))
  let E_ua : Finset (Fin N × Fin N) := Finset.univ.image (fun z : Fin K × Fin m × Fin q =>
    ordEdge (uPort z.2.1 z.2.2) (aV z.1 z.2.1 z.2.2))
  let E_ab : Finset (Fin N × Fin N) := Finset.univ.image (fun z : Fin K × Fin m × Fin q =>
    ordEdge (aV z.1 z.2.1 z.2.2) (bV z.1 z.2.1 z.2.2))
  let E_bv : Finset (Fin N × Fin N) := Finset.univ.image (fun z : Fin K × Fin m × Fin q =>
    ordEdge (bV z.1 z.2.1 z.2.2) (vPort z.1 z.2.1 z.2.2))
  let E_selD_a : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun z : (Fin K × Fin m × Fin q) × Fin d => z.2 ∈ eK.symm z.1.1)).image
      (fun z => ordEdge (dV z.2) (aV z.1.1 z.1.2.1 z.1.2.2))
  let E_selD_b : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun z : (Fin K × Fin m × Fin q) × Fin d => z.2 ∈ eK.symm z.1.1)).image
      (fun z => ordEdge (dV z.2) (bV z.1.1 z.1.2.1 z.1.2.2))
  let E_selX_a : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun z : (Fin K × Fin m × Fin q) × Fin d => z.2 ∉ eK.symm z.1.1)).image
      (fun z => ordEdge (xpV z.2) (aV z.1.1 z.1.2.1 z.1.2.2))
  let E_selY_b : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun z : (Fin K × Fin m × Fin q) × Fin d => z.2 ∉ eK.symm z.1.1)).image
      (fun z => ordEdge (yV z.2) (bV z.1.1 z.1.2.1 z.1.2.2))
  let G : Finset (Fin N × Fin N) :=
    E_d1 ∪ E_d2 ∪ E_ua ∪ E_ab ∪ E_bv ∪ E_selD_a ∪ E_selD_b ∪ E_selX_a ∪ E_selY_b
  have hD_card : D.card ≤ d := (Finset.card_image_le).trans (by simp)
  have hp_inj : Function.Injective p := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
    have hval := congrArg Fin.val heq
    dsimp only [p] at hval
    have hj1 := j1.isLt; have hj2 := j2.isLt
    have hi : i1.val = i2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : i1.val * (2 * q) + j1.val < i2.val * (2 * q) + j2.val := by
          calc i1.val * (2 * q) + j1.val < i1.val * (2 * q) + 2 * q := by omega
            _ = (i1.val + 1) * (2 * q) := by ring
            _ ≤ i2.val * (2 * q) := Nat.mul_le_mul_right _ hlt
            _ ≤ i2.val * (2 * q) + j2.val := by omega
        omega
      · have : i2.val * (2 * q) + j2.val < i1.val * (2 * q) + j1.val := by
          calc i2.val * (2 * q) + j2.val < i2.val * (2 * q) + 2 * q := by omega
            _ = (i2.val + 1) * (2 * q) := by ring
            _ ≤ i1.val * (2 * q) := Nat.mul_le_mul_right _ hgt
            _ ≤ i1.val * (2 * q) + j1.val := by omega
        omega
    have hj : j1.val = j2.val := by rw [hi] at hval; omega
    ext <;> assumption
  have hpair_inj : ∀ {idx1 idx2 i1 i2 r1 r2}, pairIdx idx1 i1 r1 = pairIdx idx2 i2 r2 →
      idx1 = idx2 ∧ i1 = i2 ∧ r1 = r2 := by
    intro idx1 idx2 i1 i2 r1 r2 heq
    dsimp only [pairIdx] at heq
    have hr1 := r1.isLt; have hr2 := r2.isLt
    have hi1 := i1.isLt; have hi2 := i2.isLt
    have hidx : idx1.val = idx2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : idx1.val * (m * q) + i1.val * q + r1.val < idx2.val * (m * q) + i2.val * q + r2.val := by
          calc idx1.val * (m * q) + i1.val * q + r1.val < idx1.val * (m * q) + i1.val * q + q := by omega
            _ = idx1.val * (m * q) + (i1.val + 1) * q := by ring
            _ ≤ idx1.val * (m * q) + m * q := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi1) _
            _ = (idx1.val + 1) * (m * q) := by ring
            _ ≤ idx2.val * (m * q) := Nat.mul_le_mul_right _ hlt
            _ ≤ idx2.val * (m * q) + i2.val * q + r2.val := by omega
        omega
      · have : idx2.val * (m * q) + i2.val * q + r2.val < idx1.val * (m * q) + i1.val * q + r1.val := by
          calc idx2.val * (m * q) + i2.val * q + r2.val < idx2.val * (m * q) + i2.val * q + q := by omega
            _ = idx2.val * (m * q) + (i2.val + 1) * q := by ring
            _ ≤ idx2.val * (m * q) + m * q := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi2) _
            _ = (idx2.val + 1) * (m * q) := by ring
            _ ≤ idx1.val * (m * q) := Nat.mul_le_mul_right _ hgt
            _ ≤ idx1.val * (m * q) + i1.val * q + r1.val := by omega
        omega
    rw [hidx] at heq
    have hi : i1.val = i2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : i1.val * q + r1.val < i2.val * q + r2.val := by
          calc i1.val * q + r1.val < i1.val * q + q := by omega
            _ = (i1.val + 1) * q := by ring
            _ ≤ i2.val * q := Nat.mul_le_mul_right _ hlt
            _ ≤ i2.val * q + r2.val := by omega
        omega
      · have : i2.val * q + r2.val < i1.val * q + r1.val := by
          calc i2.val * q + r2.val < i2.val * q + q := by omega
            _ = (i2.val + 1) * q := by ring
            _ ≤ i1.val * q := Nat.mul_le_mul_right _ hgt
            _ ≤ i1.val * q + r1.val := by omega
        omega
    have hr : r1.val = r2.val := by rw [hi] at heq; omega
    exact ⟨Fin.ext hidx, Fin.ext hi, Fin.ext hr⟩
  have hu_S : ∀ i r, uPort i r ∈ S := by
    intro i r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, uPort, p]
    left
    have hi := i.isLt; have hr := r.isLt
    have hlt : i.val * (2 * q) + r.val < offD := by
      have : i.val * (2 * q) + r.val < (i.val + 1) * (2 * q) := by linarith
      have : (i.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ hi
      dsimp only [offD]; linarith
    refine ⟨hlt, ?_⟩
    rw [add_comm (i.val * (2 * q)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact hr
  have hv_nS : ∀ idx i r, vPort idx i r ∉ S := by
    intro idx i r hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, vPort, p] at hmem
    have hi := i.isLt; have hf := (f idx i r).isLt
    have hlt : i.val * (2 * q) + (q + (f idx i r).val) < offD := by
      have : i.val * (2 * q) + (q + (f idx i r).val) < (i.val + 1) * (2 * q) := by linarith
      have : (i.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ hi
      dsimp only [offD]; linarith
    dsimp only [offXp, offY, offB, offA, offD] at hmem hlt
    rcases hmem with ⟨_, hmod⟩ | ⟨h1, _⟩ | h2
    · rw [add_comm (i.val * (2 * q)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · omega
    · omega
  have hxp_S : ∀ t, xpV t ∈ S := fun t => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, xpV]; right; left; dsimp only [offY]; omega
  have hy_nS : ∀ t, yV t ∉ S := fun t hm => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, yV] at hm
    dsimp only [offXp, offY, offB, offA, offD] at hm; omega
  have ha_nS : ∀ idx i r, aV idx i r ∉ S := fun idx i r hm => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, aV] at hm
    have := hpair_lt idx i r; dsimp only [offXp, offY, offB, offA, offD] at hm; omega
  have hb_S : ∀ idx i r, bV idx i r ∈ S := fun idx i r => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, bV]
    right; right; omega
  have hd_mem : ∀ t, dV t ∈ D := fun t => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hlt_edges : ∀ e ∈ G, e.1 < e.2 := by
    intro e he
    simp only [G, Finset.mem_union] at he
    rcases he with (((((((he | he) | he) | he) | he) | he) | he) | he) | he <;>
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he <;> apply ordEdge_lt <;> intro hval <;>
      have hv := congrArg Fin.val hval <;>
      dsimp only [dV, xpV, yV, uPort, p, aV, bV, vPort, offB, offA, offY, offXp, offD] at hv
    · omega
    · omega
    · have : z.2.1.val * (2 * q) + z.2.2.val < 2 * m * q := by
        have h1 : z.2.1.val * (2 * q) + z.2.2.val < (z.2.1.val + 1) * (2 * q) := by linarith [z.2.2.isLt]
        have h2 : (z.2.1.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ z.2.1.isLt
        linarith
      omega
    · have := hpair_lt z.1 z.2.1 z.2.2; omega
    · have : z.2.1.val * (2 * q) + (q + (f z.1 z.2.1 z.2.2).val) < 2 * m * q := by
        have h1 : z.2.1.val * (2 * q) + (q + (f z.1 z.2.1 z.2.2).val) < (z.2.1.val + 1) * (2 * q) := by
          linarith [(f z.1 z.2.1 z.2.2).isLt]
        have h2 : (z.2.1.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ z.2.1.isLt
        linarith
      omega
    · omega
    · omega
    · omega
    · omega
  have hbip_G : bip G D S := by
    intro e he h1D h2D
    simp only [G, Finset.mem_union] at he
    rcases he with (((((((he | he) | he) | he) | he) | he) | he) | he) | he <;>
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
    · exfalso; exact (ordEdge_not_D.mp ⟨h1D, h2D⟩).1 (hd_mem z)
    · exfalso; exact (ordEdge_not_D.mp ⟨h1D, h2D⟩).1 (hd_mem z)
    · exact mem_ordEdge_iff.mpr (iff_of_true (hu_S z.2.1 z.2.2) (ha_nS z.1 z.2.1 z.2.2))
    · exact mem_ordEdge_iff.mpr (iff_of_false (ha_nS z.1 z.2.1 z.2.2) (not_not.mpr (hb_S z.1 z.2.1 z.2.2)))
    · exact mem_ordEdge_iff.mpr (iff_of_true (hb_S z.1 z.2.1 z.2.2) (hv_nS z.1 z.2.1 z.2.2))
    · exfalso; exact (ordEdge_not_D.mp ⟨h1D, h2D⟩).1 (hd_mem z.2)
    · exfalso; exact (ordEdge_not_D.mp ⟨h1D, h2D⟩).1 (hd_mem z.2)
    · exact mem_ordEdge_iff.mpr (iff_of_true (hxp_S z.2) (ha_nS z.1.1 z.1.2.1 z.1.2.2))
    · exact mem_ordEdge_iff.mpr (iff_of_false (hy_nS z.2) (not_not.mpr (hb_S z.1.1 z.1.2.1 z.1.2.2)))
  let optW : Nat := 2 * d * Wx + (K - 1) * (4 * m * q) + 3 * m * q
  have hsum_parts : ∀ C : Finset (Fin N),
      C.sum w =
        (∑ i : Fin m, ∑ r : Fin q,
          ((if uPort i r ∈ C then 1 else 0) +
           (if p (i, ⟨q + r.val, by omega⟩) ∈ C then 1 else 0))) +
        (∑ t : Fin d, ((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0))) +
        (∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q,
          ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0))) := by
    intro C
    let f_port : Fin m × Fin (2 * q) → Fin N := p
    let portS : Finset (Fin N) := Finset.univ.image p
    let dS : Finset (Fin N) := Finset.univ.image dV
    let xpS : Finset (Fin N) := Finset.univ.image xpV
    let yS : Finset (Fin N) := Finset.univ.image yV
    let aS : Finset (Fin N) := Finset.univ.image (fun z : Fin K × Fin m × Fin q => aV z.1 z.2.1 z.2.2)
    let bS : Finset (Fin N) := Finset.univ.image (fun z : Fin K × Fin m × Fin q => bV z.1 z.2.1 z.2.2)
    have hsplit : (Finset.univ : Finset (Fin N)) = portS ∪ dS ∪ xpS ∪ yS ∪ aS ∪ bS := by
      ext z
      simp only [portS, dS, xpS, yS, aS, bS, Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      dsimp only [N, offB, offA, offY, offXp, offD] at *
      by_cases h1 : z.val < 2 * m * q
      · left; left; left; left; left
        have h1' : z.val < (2 * q) * m := by
          have : (2 * q) * m = 2 * m * q := by ring
          omega
        refine ⟨(⟨z.val / (2 * q), Nat.div_lt_of_lt_mul h1'⟩, ⟨z.val % (2 * q), Nat.mod_lt _ (by omega)⟩), Fin.ext ?_⟩
        dsimp [p]; rw [mul_comm (z.val / (2 * q)) (2 * q)]; exact Nat.div_add_mod z.val (2 * q)
      · by_cases h2 : z.val < 2 * m * q + d
        · left; left; left; left; right; exact ⟨⟨z.val - 2 * m * q, by omega⟩, Fin.ext (by dsimp [dV, offD]; omega)⟩
        · by_cases h3 : z.val < 2 * m * q + d + d
          · left; left; left; right; exact ⟨⟨z.val - (2 * m * q + d), by omega⟩, Fin.ext (by dsimp [xpV, offXp, offD]; omega)⟩
          · by_cases h4 : z.val < 2 * m * q + d + d + d
            · left; left; right; exact ⟨⟨z.val - (2 * m * q + d + d), by omega⟩, Fin.ext (by dsimp [yV, offY, offXp, offD]; omega)⟩
            · by_cases h5 : z.val < 2 * m * q + d + d + d + K * m * q
              · left; right
                let rem := z.val - (2 * m * q + d + d + d)
                have hrem_add : rem + (2 * m * q + d + d + d) = z.val := Nat.sub_add_cancel (by omega)
                have hrem_lt : rem < (m * q) * K := by
                  have hmul : (m * q) * K = K * m * q := by ring
                  omega
                let idx : Fin K := ⟨rem / (m * q), Nat.div_lt_of_lt_mul hrem_lt⟩
                let rem2 := rem % (m * q)
                have hrem2_lt : rem2 < q * m := by
                  calc rem2 = rem % (m * q) := rfl
                    _ < m * q := Nat.mod_lt _ (by positivity)
                    _ = q * m := mul_comm m q
                let i : Fin m := ⟨rem2 / q, Nat.div_lt_of_lt_mul hrem2_lt⟩
                let r : Fin q := ⟨rem2 % q, Nat.mod_lt _ hq⟩
                refine ⟨(idx, i, r), Fin.ext ?_⟩
                dsimp only [aV, pairIdx, idx, i, r, rem2, rem, offA, offY, offXp, offD]
                have hrem : (z.val - (2 * m * q + d + d + d)) / (m * q) * (m * q) + (z.val - (2 * m * q + d + d + d)) % (m * q) = z.val - (2 * m * q + d + d + d) := by
                  rw [mul_comm]; exact Nat.div_add_mod _ _
                have hrem2 : ((z.val - (2 * m * q + d + d + d)) % (m * q)) / q * q + ((z.val - (2 * m * q + d + d + d)) % (m * q)) % q = (z.val - (2 * m * q + d + d + d)) % (m * q) := by
                  rw [mul_comm]; exact Nat.div_add_mod _ _
                rw [add_assoc (_ * (m * q)), hrem2, hrem]; omega
              · right
                let rem := z.val - (2 * m * q + d + d + d + K * m * q)
                have hrem_add : rem + (2 * m * q + d + d + d + K * m * q) = z.val := Nat.sub_add_cancel (by omega)
                have hrem_lt : rem < (m * q) * K := by
                  have hz := z.isLt
                  have hmul : (m * q) * K = K * m * q := by ring
                  omega
                let idx : Fin K := ⟨rem / (m * q), Nat.div_lt_of_lt_mul hrem_lt⟩
                let rem2 := rem % (m * q)
                have hrem2_lt : rem2 < q * m := by
                  calc rem2 = rem % (m * q) := rfl
                    _ < m * q := Nat.mod_lt _ (by positivity)
                    _ = q * m := mul_comm m q
                let i : Fin m := ⟨rem2 / q, Nat.div_lt_of_lt_mul hrem2_lt⟩
                let r : Fin q := ⟨rem2 % q, Nat.mod_lt _ hq⟩
                refine ⟨(idx, i, r), Fin.ext ?_⟩
                dsimp only [bV, pairIdx, idx, i, r, rem2, rem, offB, offA, offY, offXp, offD]
                have hrem : (z.val - (2 * m * q + d + d + d + K * m * q)) / (m * q) * (m * q) + (z.val - (2 * m * q + d + d + d + K * m * q)) % (m * q) = z.val - (2 * m * q + d + d + d + K * m * q) := by
                  rw [mul_comm]; exact Nat.div_add_mod _ _
                have hrem2 : ((z.val - (2 * m * q + d + d + d + K * m * q)) % (m * q)) / q * q + ((z.val - (2 * m * q + d + d + d + K * m * q)) % (m * q)) % q = (z.val - (2 * m * q + d + d + d + K * m * q)) % (m * q) := by
                  rw [mul_comm]; exact Nat.div_add_mod _ _
                rw [add_assoc (_ * (m * q)), hrem2, hrem]; omega
    have hsumC : C.sum w = ∑ z : Fin N, if z ∈ C then w z else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext z; simp
    rw [hsumC]
    have hdisj : ∀ (S1 S2 : Finset (Fin N)), Disjoint S1 S2 →
        (∑ z ∈ S1 ∪ S2, (if z ∈ C then w z else 0)) =
        (∑ z ∈ S1, (if z ∈ C then w z else 0)) + (∑ z ∈ S2, (if z ∈ C then w z else 0)) :=
      fun _ _ h => Finset.sum_union h
    have hsum_port : ∑ z ∈ portS, (if z ∈ C then w z else 0) =
        ∑ i : Fin m, ∑ r : Fin q,
          ((if uPort i r ∈ C then 1 else 0) + (if p (i, ⟨q + r.val, by omega⟩) ∈ C then 1 else 0)) := by
      rw [Finset.sum_image (fun x _ y _ h => hp_inj h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsplit_j : ∑ j : Fin (2 * q), (if p (i, j) ∈ C then w (p (i, j)) else 0) =
          (∑ r : Fin q, if p (i, ⟨r.val, by omega⟩) ∈ C then 1 else 0) +
          (∑ r : Fin q, if p (i, ⟨q + r.val, by omega⟩) ∈ C then 1 else 0) := by
        have hw1 : ∀ j : Fin (2 * q), w (p (i, j)) = 1 := fun j => by
          dsimp only [w, p, offD]
          have hlt : i.val * (2 * q) + j.val < 2 * m * q := by
            have h1 := i.isLt; have h2 := j.isLt
            have h3 : i.val * (2 * q) + j.val < (i.val + 1) * (2 * q) := by linarith
            have h4 : (i.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ h1
            linarith
          rw [if_pos hlt]
        simp_rw [hw1]
        have hsum2q : ∀ g : Fin (2 * q) → Nat,
            ∑ j : Fin (2 * q), g j =
              (∑ r : Fin q, g ⟨r.val, by omega⟩) + (∑ r : Fin q, g ⟨q + r.val, by omega⟩) := by
          intro g
          let f1 : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
            { toFun := Sum.elim (fun r => ⟨r.val, by omega⟩) (fun r => ⟨q + r.val, by omega⟩)
              invFun := fun j => if h : j.val < q then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - q, by omega⟩
              left_inv := fun x => by cases x with | inl r => simp | inr r => simp [show ¬(q + r.val < q) by omega]
              right_inv := fun j => by by_cases h : j.val < q <;> ext <;> simp [h]; omega }
          rw [← Fintype.sum_equiv f1 (fun x => g (f1 x)) g (fun _ => rfl), Fintype.sum_sum_type]
          rfl
        exact hsum2q _
      rw [hsplit_j, ← Finset.sum_add_distrib]
    have hsum_d : ∑ z ∈ dS, (if z ∈ C then w z else 0) = ∑ t : Fin d, if dV t ∈ C then 2 * Wx else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [dV] at this; omega))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [w, dV, offXp, offD]; split_ifs <;> omega
    have hsum_xp : ∑ z ∈ xpS, (if z ∈ C then w z else 0) = ∑ t : Fin d, if xpV t ∈ C then Wx else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [xpV] at this; omega))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [w, xpV, offA, offY, offXp, offD]; split_ifs <;> omega
    have hsum_y : ∑ z ∈ yS, (if z ∈ C then w z else 0) = ∑ t : Fin d, if yV t ∈ C then Wx else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [yV] at this; omega))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [w, yV, offA, offY, offXp, offD]; split_ifs <;> omega
    have hsum_a : ∑ z ∈ aS, (if z ∈ C then w z else 0) =
        ∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q, if aV idx i r ∈ C then 2 else 0 := by
      rw [Finset.sum_image]
      · simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        dsimp only [w, aV, offA, offY, offXp, offD]; have := hpair_lt idx i r; split_ifs <;> omega
      · intro x _ y _ heq
        have hval := congrArg Fin.val heq; dsimp [aV] at hval
        obtain ⟨h1, h2, h3⟩ := hpair_inj (by omega : pairIdx x.1 x.2.1 x.2.2 = pairIdx y.1 y.2.1 y.2.2)
        ext <;> simp [h1, h2, h3]
    have hsum_b : ∑ z ∈ bS, (if z ∈ C then w z else 0) =
        ∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q, if bV idx i r ∈ C then 2 else 0 := by
      rw [Finset.sum_image]
      · simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        dsimp only [w, bV, offB, offA, offY, offXp, offD]; have := hpair_lt idx i r; split_ifs <;> omega
      · intro x _ y _ heq
        have hval := congrArg Fin.val heq; dsimp [bV] at hval
        obtain ⟨h1, h2, h3⟩ := hpair_inj (by omega : pairIdx x.1 x.2.1 x.2.2 = pairIdx y.1 y.2.1 y.2.2)
        ext <;> simp [h1, h2, h3]
    have hdisj_int : ∀ (S1 S2 : Finset (Fin N)) (lo1 hi1 lo2 hi2 : Nat),
        hi1 ≤ lo2 →
        (∀ z ∈ S1, lo1 ≤ z.val ∧ z.val < hi1) →
        (∀ z ∈ S2, lo2 ≤ z.val ∧ z.val < hi2) →
        Disjoint S1 S2 := by
      intro S1 S2 lo1 hi1 lo2 hi2 hle h1 h2
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have := h1 z hz1; have := h2 z hz2; omega
    have hp_rng : ∀ z ∈ portS, 0 ≤ z.val ∧ z.val < offD := by
      rintro z hz; obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hz
      dsimp [p, offD]
      have h1 : i.val * (2 * q) + j.val < (i.val + 1) * (2 * q) := by linarith [j.isLt]
      have h2 : (i.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ i.isLt
      exact ⟨Nat.zero_le _, by linarith⟩
    have hd_rng : ∀ z ∈ dS, offD ≤ z.val ∧ z.val < offXp := by
      rintro z hz; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz; dsimp [dV, offXp, offD]; omega
    have hxp_rng : ∀ z ∈ xpS, offXp ≤ z.val ∧ z.val < offY := by
      rintro z hz; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz; dsimp [xpV, offY, offXp]; omega
    have hy_rng : ∀ z ∈ yS, offY ≤ z.val ∧ z.val < offA := by
      rintro z hz; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz; dsimp [yV, offA, offY]; omega
    have ha_rng : ∀ z ∈ aS, offA ≤ z.val ∧ z.val < offB := by
      rintro z hz; obtain ⟨⟨idx, i, r⟩, _, rfl⟩ := Finset.mem_image.mp hz
      have := hpair_lt idx i r; dsimp [aV, offB, offA]; omega
    have hb_rng : ∀ z ∈ bS, offB ≤ z.val ∧ z.val < N := by
      rintro z hz; obtain ⟨⟨idx, i, r⟩, _, rfl⟩ := Finset.mem_image.mp hz
      have := hpair_lt idx i r; dsimp [bV, N, offB]; omega
    have hd1 : Disjoint portS dS := hdisj_int _ _ 0 offD offD offXp le_rfl hp_rng hd_rng
    have hd2 : Disjoint (portS ∪ dS) xpS := hdisj_int _ _ 0 offXp offXp offY le_rfl
      (fun z hz => by
        simp only [Finset.mem_union] at hz
        rcases hz with h | h
        · have := hp_rng z h; dsimp [offXp, offD] at *; omega
        · exact ⟨by have := hd_rng z h; omega, (hd_rng z h).2⟩) hxp_rng
    have hd3 : Disjoint (portS ∪ dS ∪ xpS) yS := hdisj_int _ _ 0 offY offY offA le_rfl
      (fun z hz => by
        simp only [Finset.mem_union] at hz
        rcases hz with (h | h) | h
        · have := hp_rng z h; dsimp [offY, offXp, offD] at *; omega
        · have := hd_rng z h; dsimp [offY, offXp] at *; omega
        · exact ⟨by have := hxp_rng z h; omega, (hxp_rng z h).2⟩) hy_rng
    have hd4 : Disjoint (portS ∪ dS ∪ xpS ∪ yS) aS := hdisj_int _ _ 0 offA offA offB le_rfl
      (fun z hz => by
        simp only [Finset.mem_union] at hz
        rcases hz with ((h | h) | h) | h
        · have := hp_rng z h; dsimp [offA, offY, offXp, offD] at *; omega
        · have := hd_rng z h; dsimp [offA, offY, offXp] at *; omega
        · have := hxp_rng z h; dsimp [offA, offY] at *; omega
        · exact ⟨by have := hy_rng z h; omega, (hy_rng z h).2⟩) ha_rng
    have hd5 : Disjoint (portS ∪ dS ∪ xpS ∪ yS ∪ aS) bS := hdisj_int _ _ 0 offB offB N le_rfl
      (fun z hz => by
        simp only [Finset.mem_union] at hz
        rcases hz with (((h | h) | h) | h) | h
        · have := hp_rng z h; dsimp [offB, offA, offY, offXp, offD] at *; omega
        · have := hd_rng z h; dsimp [offB, offA, offY, offXp] at *; omega
        · have := hxp_rng z h; dsimp [offB, offA, offY] at *; omega
        · have := hy_rng z h; dsimp [offB, offA] at *; omega
        · exact ⟨by have := ha_rng z h; omega, (ha_rng z h).2⟩) hb_rng
    rw [hsplit, hdisj _ _ hd5, hdisj _ _ hd4, hdisj _ _ hd3, hdisj _ _ hd2, hdisj _ _ hd1]
    rw [hsum_port, hsum_d, hsum_xp, hsum_y, hsum_a, hsum_b]
    have hBCD : (∑ t : Fin d, if dV t ∈ C then 2 * Wx else 0) +
        (∑ t : Fin d, if xpV t ∈ C then Wx else 0) +
        (∑ t : Fin d, if yV t ∈ C then Wx else 0) =
        ∑ t : Fin d, ((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hEF : (∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q, if aV idx i r ∈ C then 2 else 0) +
        (∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q, if bV idx i r ∈ C then 2 else 0) =
        ∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q, ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    have hreassoc : ∀ A B C D E F : Nat,
        ((((A + B) + C) + D) + E) + F = (A + ((B + C) + D)) + (E + F) := fun A B C D E F => by omega
    rw [hreassoc, hBCD, hEF]
  have hcov_lb : ∀ C : Finset (Fin N), cover G C →
      optW ≤ C.sum w ∧
      (C.sum w = optW →
        let AC := Finset.univ.filter (fun t : Fin d => dV t ∈ C)
        let idx0 := eK AC
        (∀ t : Fin d, (xpV t ∈ C ↔ dV t ∉ C) ∧ (yV t ∈ C ↔ dV t ∉ C)) ∧
        (∀ i : Fin m, ∀ r : Fin q, uPort i r ∈ C ↔ vPort idx0 i r ∉ C)) := by
    intro C hC
    let AC : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => dV t ∈ C)
    let idx0 : Fin K := eK AC
    have hD_t : ∀ t : Fin d,
        2 * Wx ≤ (if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0) ∧
        (((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0)) < 3 * Wx →
          (xpV t ∈ C ↔ dV t ∉ C) ∧ (yV t ∈ C ↔ dV t ∉ C)) := by
      intro t
      have he1 : ordEdge (dV t) (xpV t) ∈ G := by
        simp only [G, E_d1, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; left; left; left; exact ⟨t, Finset.mem_univ _, rfl⟩
      have he2 : ordEdge (dV t) (yV t) ∈ G := by
        simp only [G, E_d2, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; left; left; right; exact ⟨t, Finset.mem_univ _, rfl⟩
      have hc1 := mem_cover_ordEdge (hC _ he1)
      have hc2 := mem_cover_ordEdge (hC _ he2)
      have hWx_pos : 0 < Wx := by
        dsimp only [Wx]
        have hK_pos : 0 < K := pow_pos (by decide) _
        positivity
      by_cases hd : dV t ∈ C
      · constructor
        · rw [if_pos hd]
          exact le_add_of_le_of_nonneg (Nat.le_add_right _ _) (Nat.zero_le _)
        · intro hlt
          rw [if_pos hd] at hlt
          have hx : xpV t ∉ C := by
            intro hx_in
            rw [if_pos hx_in] at hlt
            have : 2 * Wx + Wx ≤ 2 * Wx + Wx + (if yV t ∈ C then Wx else 0) := Nat.le_add_right _ _
            linarith
          have hy : yV t ∉ C := by
            intro hy_in
            rw [if_pos hy_in] at hlt
            have : 2 * Wx + Wx ≤ 2 * Wx + (if xpV t ∈ C then Wx else 0) + Wx := by
              have := Nat.zero_le (if xpV t ∈ C then Wx else 0)
              linarith
            linarith
          simp [hd, hx, hy]
      · have hx : xpV t ∈ C := hc1.resolve_left hd
        have hy : yV t ∈ C := hc2.resolve_left hd
        rw [if_neg hd, if_pos hx, if_pos hy]
        constructor
        · have : 0 + Wx + Wx = 2 * Wx := by ring
          rw [this]
        · intro _; simp [hd, hx, hy]
    have hSumD : 2 * d * Wx ≤ ∑ t : Fin d,
        ((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0)) := by
      calc 2 * d * Wx = ∑ _ : Fin d, 2 * Wx := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun t _ => (hD_t t).1
    have hAB_ne : ∀ idx : Fin K, idx ≠ idx0 →
        (∀ t : Fin d, (xpV t ∈ C ↔ dV t ∉ C) ∧ (yV t ∈ C ↔ dV t ∉ C)) →
        ∀ i r, aV idx i r ∈ C ∧ bV idx i r ∈ C := by
      intro idx hne hxy i r
      have hAne : eK.symm idx ≠ AC := fun h => hne (eK.symm.injective (h.trans (eK.symm_apply_apply AC).symm))
      have hex_t : ∃ t : Fin d, (t ∈ eK.symm idx ∧ dV t ∉ C) ∨ (t ∉ eK.symm idx ∧ dV t ∈ C) := by
        by_contra hall
        push Not at hall
        apply hAne; ext t
        simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and]
        have ht := hall t
        exact ⟨ht.1, fun h => by by_contra h1; exact ht.2 h1 h⟩
      obtain ⟨t, ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩⟩ := hex_t
      · have hea : ordEdge (dV t) (aV idx i r) ∈ G := by
          simp only [G, E_selD_a, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          left; left; left; right; exact ⟨((idx, i, r), t), ht1, rfl⟩
        have heb : ordEdge (dV t) (bV idx i r) ∈ G := by
          simp only [G, E_selD_b, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          left; left; right; exact ⟨((idx, i, r), t), ht1, rfl⟩
        exact ⟨(mem_cover_ordEdge (hC _ hea)).resolve_left ht2,
               (mem_cover_ordEdge (hC _ heb)).resolve_left ht2⟩
      · have hxp : xpV t ∉ C := fun hm => ((hxy t).1.mp hm) ht2
        have hyp : yV t ∉ C := fun hm => ((hxy t).2.mp hm) ht2
        have hea : ordEdge (xpV t) (aV idx i r) ∈ G := by
          simp only [G, E_selX_a, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          left; right; exact ⟨((idx, i, r), t), ht1, rfl⟩
        have heb : ordEdge (yV t) (bV idx i r) ∈ G := by
          simp only [G, E_selY_b, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          right; exact ⟨((idx, i, r), t), ht1, rfl⟩
        exact ⟨(mem_cover_ordEdge (hC _ hea)).resolve_left hxp,
               (mem_cover_ordEdge (hC _ heb)).resolve_left hyp⟩
    have hPort_idx0 : ∀ i r,
        3 ≤ (if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
          ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0)) ∧
        (((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
          ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0)) = 3) →
          (uPort i r ∈ C ↔ vPort idx0 i r ∉ C)) := by
      intro i r
      have hua : ordEdge (uPort i r) (aV idx0 i r) ∈ G := by
        simp only [G, E_ua, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; left; right; exact ⟨(idx0, i, r), Finset.mem_univ _, rfl⟩
      have hab : ordEdge (aV idx0 i r) (bV idx0 i r) ∈ G := by
        simp only [G, E_ab, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; right; exact ⟨(idx0, i, r), Finset.mem_univ _, rfl⟩
      have hbv : ordEdge (bV idx0 i r) (vPort idx0 i r) ∈ G := by
        simp only [G, E_bv, Finset.mem_union, Finset.mem_image]
        left; left; left; left; right; exact ⟨(idx0, i, r), Finset.mem_univ _, rfl⟩
      have c1 := mem_cover_ordEdge (hC _ hua)
      have c2 := mem_cover_ordEdge (hC _ hab)
      have c3 := mem_cover_ordEdge (hC _ hbv)
      by_cases ha : aV idx0 i r ∈ C <;> by_cases hb : bV idx0 i r ∈ C
      · rw [if_pos ha, if_pos hb]
        exact ⟨by omega, fun h => by omega⟩
      · have hv : vPort idx0 i r ∈ C := c3.resolve_left hb
        rw [if_pos ha, if_neg hb, if_pos hv]
        by_cases hu : uPort i r ∈ C
        · rw [if_pos hu]; exact ⟨by omega, fun h => by omega⟩
        · rw [if_neg hu]; exact ⟨by omega, fun _ => by simp [hu, hv]⟩
      · have hu : uPort i r ∈ C := c1.resolve_right ha
        rw [if_neg ha, if_pos hb, if_pos hu]
        by_cases hv : vPort idx0 i r ∈ C
        · rw [if_pos hv]; exact ⟨by omega, fun h => by omega⟩
        · rw [if_neg hv]; exact ⟨by omega, fun _ => by simp [hu, hv]⟩
      · exfalso; exact c2.elim ha hb
    have hport_perm : (∑ i : Fin m, ∑ r : Fin q,
        ((if uPort i r ∈ C then 1 else 0) + (if p (i, ⟨q + r.val, by omega⟩) ∈ C then 1 else 0))) =
        ∑ i : Fin m, ∑ r : Fin q,
          ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_add_distrib]
      congr 1
      exact (Fintype.sum_equiv (f idx0 i) _ (fun r => if p (i, ⟨q + r.val, by omega⟩) ∈ C then 1 else 0)
        (fun _ => rfl)).symm
    by_cases hD_good : ∀ t : Fin d, (xpV t ∈ C ↔ dV t ∉ C) ∧ (yV t ∈ C ↔ dV t ∉ C)
    · have hSumOther : (K - 1) * (4 * m * q) ≤ ∑ idx ∈ (Finset.univ : Finset (Fin K)).erase idx0,
          ∑ i : Fin m, ∑ r : Fin q, ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0)) := by
        have hterm : ∀ idx ∈ (Finset.univ : Finset (Fin K)).erase idx0,
            4 * m * q ≤ ∑ i : Fin m, ∑ r : Fin q,
              ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0)) := by
          intro idx hidx
          have hne := (Finset.mem_erase.mp hidx).1
          have heq : ∑ i : Fin m, ∑ r : Fin q, ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0)) =
              ∑ _ : Fin m, ∑ _ : Fin q, 4 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
            have := hAB_ne idx hne hD_good i r
            simp [this.1, this.2]
          rw [heq]; simp [Finset.sum_const, smul_eq_mul]; exact le_of_eq (by ring)
        calc (K - 1) * (4 * m * q) = ∑ _ ∈ (Finset.univ : Finset (Fin K)).erase idx0, 4 * m * q := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm
      have hSumIdx0 : 3 * m * q ≤
          (∑ i : Fin m, ∑ r : Fin q, ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0))) +
          (∑ i : Fin m, ∑ r : Fin q, ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0))) := by
        simp only [← Finset.sum_add_distrib]
        calc 3 * m * q = ∑ _ : Fin m, ∑ _ : Fin q, 3 := by simp [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ i : Fin m, ∑ r : Fin q,
              ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
                ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0))) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => (hPort_idx0 i r).1
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_add_distrib]
      have hKsplit : (∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q,
          ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0))) =
          (∑ i : Fin m, ∑ r : Fin q, ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0))) +
          (∑ idx ∈ (Finset.univ : Finset (Fin K)).erase idx0, ∑ i : Fin m, ∑ r : Fin q,
            ((if aV idx i r ∈ C then 2 else 0) + (if bV idx i r ∈ C then 2 else 0))) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ idx0)).symm
      rw [hsum_parts, hport_perm, hKsplit]
      constructor
      · dsimp only [optW]; omega
      · intro hweq
        refine ⟨hD_good, fun i r => (hPort_idx0 i r).2 ?_⟩
        have h3mq : (∑ i : Fin m, ∑ r : Fin q,
            ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
              ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0)))) = 3 * m * q := by
          have : (∑ i : Fin m, ∑ r : Fin q,
              ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
                ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0)))) =
              (∑ i : Fin m, ∑ r : Fin q, ((if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0))) +
              (∑ i : Fin m, ∑ r : Fin q, ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0))) := by
            simp only [Finset.sum_add_distrib]
          dsimp only [optW] at hweq
          omega
        by_contra hne_uv
        have hgt3 : 3 < (if uPort i r ∈ C then 1 else 0) + (if vPort idx0 i r ∈ C then 1 else 0) +
            ((if aV idx0 i r ∈ C then 2 else 0) + (if bV idx0 i r ∈ C then 2 else 0)) := by
          have h1 := (hPort_idx0 i r).1
          omega
        have hstrict_r : (∑ _ : Fin q, 3) < ∑ r' : Fin q,
            ((if uPort i r' ∈ C then 1 else 0) + (if vPort idx0 i r' ∈ C then 1 else 0) +
              ((if aV idx0 i r' ∈ C then 2 else 0) + (if bV idx0 i r' ∈ C then 2 else 0))) :=
          Finset.sum_lt_sum (fun r' _ => (hPort_idx0 i r').1) ⟨r, Finset.mem_univ _, hgt3⟩
        have hstrict_m : (∑ _ : Fin m, ∑ _ : Fin q, 3) < ∑ i' : Fin m, ∑ r' : Fin q,
            ((if uPort i' r' ∈ C then 1 else 0) + (if vPort idx0 i' r' ∈ C then 1 else 0) +
              ((if aV idx0 i' r' ∈ C then 2 else 0) + (if bV idx0 i' r' ∈ C then 2 else 0))) :=
          Finset.sum_lt_sum (fun i' _ => Finset.sum_le_sum fun r' _ => (hPort_idx0 i' r').1)
            ⟨i, Finset.mem_univ _, hstrict_r⟩
        simp [Finset.sum_const, smul_eq_mul] at hstrict_m
        rw [show m * (q * 3) = 3 * m * q by ring] at hstrict_m
        omega
    · obtain ⟨t0, ht0⟩ := not_forall.mp hD_good
      have hge3 : 3 * Wx ≤ (if dV t0 ∈ C then 2 * Wx else 0) + (if xpV t0 ∈ C then Wx else 0) +
          (if yV t0 ∈ C then Wx else 0) := by
        by_contra hlt
        exact ht0 ((hD_t t0).2 (by omega))
      have hSumD_big : (2 * d + 1) * Wx ≤ ∑ t : Fin d,
          ((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0)) := by
        calc (2 * d + 1) * Wx = 3 * Wx + (d - 1) * (2 * Wx) := by
              have hdt : 0 < d := Fin.pos t0
              cases d with | zero => exact absurd hdt (by omega) | succ d' => simp; ring
          _ = 3 * Wx + ∑ _ ∈ (Finset.univ : Finset (Fin d)).erase t0, 2 * Wx := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul]
          _ ≤ ((if dV t0 ∈ C then 2 * Wx else 0) + (if xpV t0 ∈ C then Wx else 0) + (if yV t0 ∈ C then Wx else 0)) +
              ∑ t ∈ (Finset.univ : Finset (Fin d)).erase t0,
                ((if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0)) :=
              Nat.add_le_add hge3 (Finset.sum_le_sum fun t _ => (hD_t t).1)
          _ = _ := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
              (fun t => (if dV t ∈ C then 2 * Wx else 0) + (if xpV t ∈ C then Wx else 0) + (if yV t ∈ C then Wx else 0))
              (Finset.mem_univ t0)
      have hstrict_W : optW < C.sum w := by
        rw [hsum_parts]
        have hKpos : 1 ≤ K := Nat.one_le_pow d 2 (by omega)
        have h1 : optW < (2 * d + 1) * Wx := by
          dsimp only [optW, Wx]
          have hsub2 : (K - 1) * (4 * m * q) + 4 * m * q = 4 * m * q * K := by
            calc (K - 1) * (4 * m * q) + 4 * m * q = ((K - 1) + 1) * (4 * m * q) := by ring
              _ = K * (4 * m * q) := by rw [Nat.sub_add_cancel hKpos]
              _ = 4 * m * q * K := by ring
          have hm1 : 1 ≤ m * q := Nat.mul_pos hm hq
          have h34 : 3 * m * q < 4 * m * q + 1 := by linarith
          calc 2 * d * (4 * m * q * K + 1) + (K - 1) * (4 * m * q) + 3 * m * q
              < 2 * d * (4 * m * q * K + 1) + (K - 1) * (4 * m * q) + (4 * m * q + 1) := Nat.add_lt_add_left h34 _
            _ = 2 * d * (4 * m * q * K + 1) + ((K - 1) * (4 * m * q) + 4 * m * q) + 1 := by ring
            _ = 2 * d * (4 * m * q * K + 1) + 4 * m * q * K + 1 := by rw [hsub2]
            _ = (2 * d + 1) * (4 * m * q * K + 1) := by ring
        have h2 : (2 * d + 1) * Wx ≤ C.sum w := by
          rw [hsum_parts]
          have := hSumD_big
          omega
        omega
      exact ⟨Nat.le_of_lt hstrict_W, fun hweq => absurd hweq (Nat.ne_of_lt hstrict_W).symm⟩
  have h_attain : ∀ X, target X → ∃ CX : Finset (Fin N), cover G CX ∧ CX.sum w = optW ∧ sig p CX = X := by
    intro X hXt
    obtain ⟨idx0, hcov0⟩ := hf X hXt
    let A0 := eK.symm idx0
    let CX : Finset (Fin N) :=
      Finset.univ.filter (fun z : Fin N =>
        (∃ i : Fin m, ∃ j : Fin (2 * q), z = p (i, j) ∧ (i, j) ∈ X) ∨
        (∃ t : Fin d, z = dV t ∧ t ∈ A0) ∨
        (∃ t : Fin d, (z = xpV t ∨ z = yV t) ∧ t ∉ A0) ∨
        (∃ idx : Fin K, ∃ i : Fin m, ∃ r : Fin q, idx ≠ idx0 ∧ (z = aV idx i r ∨ z = bV idx i r)) ∨
        (∃ i : Fin m, ∃ r : Fin q,
          (z = bV idx0 i r ∧ (i, ⟨r.val, by omega⟩) ∈ X) ∨
          (z = aV idx0 i r ∧ (i, ⟨r.val, by omega⟩) ∉ X)))
    have hp_lt_offD : ∀ i : Fin m, ∀ j : Fin (2 * q), (p (i, j)).val < offD := fun i j => by
      dsimp only [p, offD]
      have h1 : i.val * (2 * q) + j.val < (i.val + 1) * (2 * q) := by linarith [j.isLt]
      have h2 : (i.val + 1) * (2 * q) ≤ m * (2 * q) := Nat.mul_le_mul_right _ i.isLt
      linarith
    have hp_mem_CX : ∀ i j, p (i, j) ∈ CX ↔ (i, j) ∈ X := by
      intro i j
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i', j', heq, hX⟩ | ⟨t, heq, _⟩ | ⟨t, heq | heq, _⟩ | ⟨idx, i', r, _, heq | heq⟩ | ⟨i', r, ⟨heq, _⟩ | ⟨heq, _⟩⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hp_inj heq); exact hX
        all_goals (have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i j; dsimp only [p, dV, xpV, yV, aV, bV, offB, offA, offY, offXp, offD] at hv hlt; omega)
      · intro hX; left; exact ⟨i, j, rfl, hX⟩
    have hd_mem_CX : ∀ t, dV t ∈ CX ↔ t ∈ A0 := by
      intro t
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, j, heq, _⟩ | ⟨t', heq, ht'⟩ | ⟨t', heq | heq, _⟩ | ⟨idx, i, r, _, heq | heq⟩ | ⟨i, r, ⟨heq, _⟩ | ⟨heq, _⟩⟩)
        · have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i j; dsimp only [p, dV, offXp, offD] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [dV] at hv; obtain rfl : t = t' := Fin.ext (by omega); exact ht'
        all_goals (have hv := congrArg Fin.val heq; dsimp only [dV, xpV, yV, aV, bV, offB, offA, offY, offXp, offD] at hv; omega)
      · intro ht; right; left; exact ⟨t, rfl, ht⟩
    have hxp_mem_CX : ∀ t, xpV t ∈ CX ↔ t ∉ A0 := by
      intro t
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, j, heq, _⟩ | ⟨t', heq, _⟩ | ⟨t', heq | heq, ht'⟩ | ⟨idx, i, r, _, heq | heq⟩ | ⟨i, r, ⟨heq, _⟩ | ⟨heq, _⟩⟩)
        · have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i j; dsimp only [p, xpV, offXp, offD] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [dV, xpV, offXp] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [xpV] at hv; obtain rfl : t = t' := Fin.ext (by omega); exact ht'
        all_goals (have hv := congrArg Fin.val heq; dsimp only [xpV, yV, aV, bV, offB, offA, offY, offXp, offD] at hv; omega)
      · intro ht; right; right; left; exact ⟨t, Or.inl rfl, ht⟩
    have hy_mem_CX : ∀ t, yV t ∈ CX ↔ t ∉ A0 := by
      intro t
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, j, heq, _⟩ | ⟨t', heq, _⟩ | ⟨t', heq | heq, ht'⟩ | ⟨idx, i, r, _, heq | heq⟩ | ⟨i, r, ⟨heq, _⟩ | ⟨heq, _⟩⟩)
        · have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i j; dsimp only [p, yV, offY, offXp, offD] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [dV, yV, offY, offXp] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [xpV, yV, offY] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [yV] at hv; obtain rfl : t = t' := Fin.ext (by omega); exact ht'
        all_goals (have hv := congrArg Fin.val heq; dsimp only [yV, aV, bV, offB, offA, offY, offXp, offD] at hv; omega)
      · intro ht; right; right; left; exact ⟨t, Or.inr rfl, ht⟩
    have ha_mem_CX : ∀ idx i r, aV idx i r ∈ CX ↔ (idx ≠ idx0 ∨ (i, ⟨r.val, by omega⟩) ∉ X) := by
      intro idx i r
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i', j', heq, _⟩ | ⟨t, heq, _⟩ | ⟨t, heq | heq, _⟩ | ⟨idx', i', r', hne, heq | heq⟩ | ⟨i', r', ⟨heq, _⟩ | ⟨heq, hnot⟩⟩)
        · have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i' j'; dsimp only [p, aV, offA, offY, offXp, offD] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [dV, aV, offA, offY, offXp] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [xpV, aV, offA, offY] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [yV, aV, offA] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [aV] at hv
          obtain ⟨rfl, rfl, rfl⟩ := hpair_inj (by omega : pairIdx idx i r = pairIdx idx' i' r')
          exact Or.inl hne
        · have hv := congrArg Fin.val heq; have hlt := hpair_lt idx i r; dsimp only [aV, bV, offB, offA] at hv hlt; omega
        · have hv := congrArg Fin.val heq; have hlt := hpair_lt idx i r; dsimp only [aV, bV, offB, offA] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [aV] at hv
          obtain ⟨_, rfl, rfl⟩ := hpair_inj (by omega : pairIdx idx i r = pairIdx idx0 i' r')
          exact Or.inr hnot
      · rintro (hne | hnot)
        · right; right; right; left; exact ⟨idx, i, r, hne, Or.inl rfl⟩
        · by_cases hidx : idx = idx0
          · subst hidx; right; right; right; right; exact ⟨i, r, Or.inr ⟨rfl, hnot⟩⟩
          · right; right; right; left; exact ⟨idx, i, r, hidx, Or.inl rfl⟩
    have hb_mem_CX : ∀ idx i r, bV idx i r ∈ CX ↔ (idx ≠ idx0 ∨ (i, ⟨r.val, by omega⟩) ∈ X) := by
      intro idx i r
      simp only [CX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i', j', heq, _⟩ | ⟨t, heq, _⟩ | ⟨t, heq | heq, _⟩ | ⟨idx', i', r', hne, heq | heq⟩ | ⟨i', r', ⟨heq, hin⟩ | ⟨heq, _⟩⟩)
        · have hv := congrArg Fin.val heq; have hlt := hp_lt_offD i' j'; dsimp only [p, bV, offB, offA, offY, offXp, offD] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [dV, bV, offB, offA, offY, offXp] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [xpV, bV, offB, offA, offY] at hv; omega
        · have hv := congrArg Fin.val heq; dsimp only [yV, bV, offB, offA] at hv; omega
        · have hv := congrArg Fin.val heq; have hlt := hpair_lt idx' i' r'; dsimp only [aV, bV, offB, offA] at hv hlt; omega
        · have hv := congrArg Fin.val heq; dsimp only [bV] at hv
          obtain ⟨rfl, rfl, rfl⟩ := hpair_inj (by omega : pairIdx idx i r = pairIdx idx' i' r')
          exact Or.inl hne
        · have hv := congrArg Fin.val heq; dsimp only [bV] at hv
          obtain ⟨_, rfl, rfl⟩ := hpair_inj (by omega : pairIdx idx i r = pairIdx idx0 i' r')
          exact Or.inr hin
        · have hv := congrArg Fin.val heq; have hlt := hpair_lt idx0 i' r'; dsimp only [aV, bV, offB, offA] at hv hlt; omega
      · rintro (hne | hin)
        · right; right; right; left; exact ⟨idx, i, r, hne, Or.inr rfl⟩
        · by_cases hidx : idx = idx0
          · subst hidx; right; right; right; right; exact ⟨i, r, Or.inl ⟨rfl, hin⟩⟩
          · right; right; right; left; exact ⟨idx, i, r, hidx, Or.inr rfl⟩
    have hCX_cov : cover G CX := by
      have ordEdge_cover_of : ∀ {u v : Fin N}, u ∈ CX ∨ v ∈ CX →
          (ordEdge u v).1 ∈ CX ∨ (ordEdge u v).2 ∈ CX := by
        intro u v h
        simp only [ordEdge]; split_ifs
        · exact h
        · exact h.symm
      intro e he
      simp only [G, Finset.mem_union] at he
      rcases he with (((((((he | he) | he) | he) | he) | he) | he) | he) | he
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        apply ordEdge_cover_of
        by_cases ht : t ∈ A0
        · exact Or.inl ((hd_mem_CX t).mpr ht)
        · exact Or.inr ((hxp_mem_CX t).mpr ht)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        apply ordEdge_cover_of
        by_cases ht : t ∈ A0
        · exact Or.inl ((hd_mem_CX t).mpr ht)
        · exact Or.inr ((hy_mem_CX t).mpr ht)
      · obtain ⟨⟨idx, i, r⟩, _, rfl⟩ := Finset.mem_image.mp he
        apply ordEdge_cover_of
        by_cases hu : (i, ⟨r.val, by omega⟩) ∈ X
        · exact Or.inl ((hp_mem_CX _ _).mpr hu)
        · exact Or.inr ((ha_mem_CX idx i r).mpr (Or.inr hu))
      · obtain ⟨⟨idx, i, r⟩, _, rfl⟩ := Finset.mem_image.mp he
        apply ordEdge_cover_of
        by_cases hu : (i, ⟨r.val, by omega⟩) ∈ X
        · exact Or.inr ((hb_mem_CX idx i r).mpr (Or.inr hu))
        · exact Or.inl ((ha_mem_CX idx i r).mpr (Or.inr hu))
      · obtain ⟨⟨idx, i, r⟩, _, rfl⟩ := Finset.mem_image.mp he
        apply ordEdge_cover_of
        by_cases hidx : idx = idx0
        · rcases hidx with rfl
          by_cases hu : (i, ⟨r.val, by omega⟩) ∈ X
          · exact Or.inl ((hb_mem_CX idx i r).mpr (Or.inr hu))
          · have hv : (i, ⟨q + (f idx i r).val, by omega⟩) ∈ X := by
              by_contra hnv
              exact hu ((hcov0 i r).mpr hnv)
            exact Or.inr ((hp_mem_CX _ _).mpr hv)
        · exact Or.inl ((hb_mem_CX idx i r).mpr (Or.inl hidx))
      · obtain ⟨⟨⟨idx, i, r⟩, t⟩, ht, rfl⟩ := Finset.mem_image.mp he
        have htA : t ∈ eK.symm idx := (Finset.mem_filter.mp ht).2
        apply ordEdge_cover_of
        by_cases hidx : idx = idx0
        · rcases hidx with rfl
          exact Or.inl ((hd_mem_CX t).mpr htA)
        · exact Or.inr ((ha_mem_CX idx i r).mpr (Or.inl hidx))
      · obtain ⟨⟨⟨idx, i, r⟩, t⟩, ht, rfl⟩ := Finset.mem_image.mp he
        have htA : t ∈ eK.symm idx := (Finset.mem_filter.mp ht).2
        apply ordEdge_cover_of
        by_cases hidx : idx = idx0
        · rcases hidx with rfl
          exact Or.inl ((hd_mem_CX t).mpr htA)
        · exact Or.inr ((hb_mem_CX idx i r).mpr (Or.inl hidx))
      · obtain ⟨⟨⟨idx, i, r⟩, t⟩, ht, rfl⟩ := Finset.mem_image.mp he
        have htA : t ∉ eK.symm idx := (Finset.mem_filter.mp ht).2
        apply ordEdge_cover_of
        by_cases hidx : idx = idx0
        · rcases hidx with rfl
          exact Or.inl ((hxp_mem_CX t).mpr htA)
        · exact Or.inr ((ha_mem_CX idx i r).mpr (Or.inl hidx))
      · obtain ⟨⟨⟨idx, i, r⟩, t⟩, ht, rfl⟩ := Finset.mem_image.mp he
        have htA : t ∉ eK.symm idx := (Finset.mem_filter.mp ht).2
        apply ordEdge_cover_of
        by_cases hidx : idx = idx0
        · rcases hidx with rfl
          exact Or.inl ((hy_mem_CX t).mpr htA)
        · exact Or.inr ((hb_mem_CX idx i r).mpr (Or.inl hidx))
    have hCX_sum : CX.sum w = optW := by
      rw [hsum_parts]
      have hport_CX : (∑ i : Fin m, ∑ r : Fin q,
          ((if uPort i r ∈ CX then 1 else 0) + (if p (i, ⟨q + r.val, by omega⟩) ∈ CX then 1 else 0))) = m * q := by
        have h1 : ∀ i, (∑ r : Fin q, ((if uPort i r ∈ CX then 1 else 0) +
            (if p (i, ⟨q + r.val, by omega⟩) ∈ CX then 1 else 0))) = q := by
          intro i
          have hXi := hXt i
          have hp_eq : (∑ r : Fin q, ((if uPort i r ∈ CX then 1 else 0) +
              (if p (i, ⟨q + r.val, by omega⟩) ∈ CX then 1 else 0))) =
              (Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X)).card := by
            simp only [Finset.card_filter]
            have hsum2q : ∀ g : Fin (2 * q) → Nat,
                ∑ j : Fin (2 * q), g j =
                  (∑ r : Fin q, g ⟨r.val, by omega⟩) + (∑ r : Fin q, g ⟨q + r.val, by omega⟩) := by
              intro g
              let f1 : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
                { toFun := Sum.elim (fun r => ⟨r.val, by omega⟩) (fun r => ⟨q + r.val, by omega⟩)
                  invFun := fun j => if h : j.val < q then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - q, by omega⟩
                  left_inv := fun x => by cases x with | inl r => simp | inr r => simp [show ¬(q + r.val < q) by omega]
                  right_inv := fun j => by by_cases h : j.val < q <;> ext <;> simp [h]; omega }
              rw [← Fintype.sum_equiv f1 (fun x => g (f1 x)) g (fun _ => rfl), Fintype.sum_sum_type]
              rfl
            rw [hsum2q, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [uPort, hp_mem_CX]
          rw [hp_eq, hXi]
        simp_rw [h1]
        simp [Finset.sum_const, smul_eq_mul]
      have hD_CX : (∑ t : Fin d, ((if dV t ∈ CX then 2 * Wx else 0) +
          (if xpV t ∈ CX then Wx else 0) + (if yV t ∈ CX then Wx else 0))) = 2 * d * Wx := by
        have ht : ∀ t : Fin d, ((if dV t ∈ CX then 2 * Wx else 0) +
            (if xpV t ∈ CX then Wx else 0) + (if yV t ∈ CX then Wx else 0)) = 2 * Wx := by
          intro t
          rw [if_congr (hd_mem_CX t) rfl rfl, if_congr (hxp_mem_CX t) rfl rfl, if_congr (hy_mem_CX t) rfl rfl]
          by_cases h : t ∈ A0 <;> simp [h] <;> ring
        simp_rw [ht]; simp [Finset.sum_const, smul_eq_mul]; ring
      have hK_CX : (∑ idx : Fin K, ∑ i : Fin m, ∑ r : Fin q,
          ((if aV idx i r ∈ CX then 2 else 0) + (if bV idx i r ∈ CX then 2 else 0))) =
          (K - 1) * (4 * m * q) + 2 * m * q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
        have h0 : (∑ i : Fin m, ∑ r : Fin q, ((if aV idx0 i r ∈ CX then 2 else 0) +
            (if bV idx0 i r ∈ CX then 2 else 0))) = 2 * m * q := by
          have hinner : ∀ i : Fin m, (∑ r : Fin q, ((if aV idx0 i r ∈ CX then 2 else 0) +
              (if bV idx0 i r ∈ CX then 2 else 0))) = 2 * q := by
            intro i
            have : ∀ r : Fin q, ((if aV idx0 i r ∈ CX then 2 else 0) +
                (if bV idx0 i r ∈ CX then 2 else 0)) = 2 := by
              intro r
              rw [if_congr (ha_mem_CX idx0 i r) rfl rfl, if_congr (hb_mem_CX idx0 i r) rfl rfl]
              by_cases h : (i, ⟨r.val, by omega⟩) ∈ X <;> simp [h]
            simp_rw [this]; simp [Finset.sum_const, smul_eq_mul]; ring
          simp_rw [hinner]; simp [Finset.sum_const, smul_eq_mul]; ring
        have hother : (∑ idx ∈ (Finset.univ : Finset (Fin K)).erase idx0, ∑ i : Fin m, ∑ r : Fin q,
            ((if aV idx i r ∈ CX then 2 else 0) + (if bV idx i r ∈ CX then 2 else 0))) =
            (K - 1) * (4 * m * q) := by
          have hterm : ∀ idx ∈ (Finset.univ : Finset (Fin K)).erase idx0,
              (∑ i : Fin m, ∑ r : Fin q, ((if aV idx i r ∈ CX then 2 else 0) +
                (if bV idx i r ∈ CX then 2 else 0))) = 4 * m * q := by
            intro idx hidx
            have hne := (Finset.mem_erase.mp hidx).1
            have : ∀ i r, ((if aV idx i r ∈ CX then 2 else 0) + (if bV idx i r ∈ CX then 2 else 0)) = 4 := by
              intro i r
              simp [(ha_mem_CX idx i r).mpr (Or.inl hne), (hb_mem_CX idx i r).mpr (Or.inl hne)]
            simp_rw [this]; simp [Finset.sum_const, smul_eq_mul]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_fin, smul_eq_mul]
        rw [h0, hother]; ring
      rw [hport_CX, hD_CX, hK_CX]
      dsimp only [optW]; ring
    refine ⟨CX, hCX_cov, hCX_sum, ?_⟩
    ext ⟨i, j⟩
    simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and, hp_mem_CX]
  refine ⟨N, G, w, p, D, S, hD_card, hbip_G, hlt_edges, ?_⟩
  intro X
  constructor
  · intro hXt
    obtain ⟨CX, hCX_cov, hCX_sum, hCX_sig⟩ := h_attain X hXt
    exact ⟨CX, ⟨hCX_cov, fun B hB => by rw [hCX_sum]; exact (hcov_lb B hB).1⟩, hCX_sig⟩
  · rintro ⟨C, hCopt, rfl⟩
    let X0 : Finset (Fin m × Fin (2 * q)) := Finset.univ.filter (fun z => z.2.val < q)
    have hX0t : target X0 := by
      intro i
      have hfilt : Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ X0) =
          Finset.univ.filter (fun j : Fin (2 * q) => j.val < q) := by
        ext j; simp [X0]
      rw [hfilt]
      conv_rhs => rw [← Finset.card_fin q]
      refine Finset.card_bij (fun j hj => (⟨j.val, by simp only [Finset.mem_filter] at hj; exact hj.2⟩ : Fin q)) ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) heq)
      · intro r _; exact ⟨⟨r.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact r.isLt, by ext; rfl⟩
    obtain ⟨CX0, hCX0_cov, hCX0_sum, _⟩ := h_attain X0 hX0t
    have hsum_eq : C.sum w = optW := by
      have h1 := (hcov_lb C hCopt.1).1
      have h2 := hCopt.2 CX0 hCX0_cov
      omega
    have huv := ((hcov_lb C hCopt.1).2 hsum_eq).2
    let idx0 := eK (Finset.univ.filter (fun t : Fin d => dV t ∈ C))
    intro i
    let X_i := Finset.univ.filter (fun j : Fin (2 * q) => (i, j) ∈ sig p C)
    let X_lo := X_i.filter (fun j : Fin (2 * q) => j.val < q)
    let X_hi := X_i.filter (fun j : Fin (2 * q) => q ≤ j.val)
    have hdisj : Disjoint X_lo X_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : X_lo ∪ X_hi = X_i := by
      ext j; simp only [X_lo, X_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases hj : j.val < q
        · exact Or.inl ⟨h, hj⟩
        · exact Or.inr ⟨h, by omega⟩
    let A_lo : Finset (Fin q) := Finset.univ.filter (fun r : Fin q => uPort i r ∈ C)
    have hlo_eq : X_lo.card = A_lo.card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro j hj
        simp only [X_lo, X_i, sig, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [A_lo, uPort, hj.1]
      · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) heq)
      · intro r hr
        simp only [A_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r.val, by omega⟩, by simp [X_lo, X_i, sig, uPort] at hr ⊢; exact hr, by ext; rfl⟩
    have hhi_eq : X_hi.card = (A_loᶜ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun j hj => (f idx0 i).symm ⟨j.val - q, by
        have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [X_hi, X_i, sig, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_compl, A_lo, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hu
        have hnot := (huv i _).mp hu
        apply hnot
        have heqj : (⟨q + (f idx0 i ((f idx0 i).symm ⟨j.val - q, by omega⟩)).val, by omega⟩ : Fin (2 * q)) = j := by
          ext; simp; omega
        dsimp only [vPort]; rw [heqj]; exact hj.1
      · intro j1 hj1 j2 hj2 heq
        simp only [X_hi, X_i, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hq1 : q ≤ j1.val := hj1.2
        have hq2 : q ≤ j2.val := hj2.2
        have heqv := congrArg (Fin.val : Fin q → ℕ) ((f idx0 i).symm.injective heq)
        dsimp only at heqv
        exact Fin.ext (by omega)
      · intro r hr
        simp only [Finset.mem_compl, A_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hv : vPort idx0 i r ∈ C := by
          by_contra hnv
          exact hr ((huv i r).mpr hnv)
        refine ⟨⟨q + (f idx0 i r).val, by omega⟩, ?_, ?_⟩
        · simp only [X_hi, X_i, sig, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, by omega⟩
        · ext; simp
    change X_i.card = q
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hlo_eq, hhi_eq, Finset.card_compl, Fintype.card_fin]
    have hle : A_lo.card ≤ q := by simpa using Finset.card_le_univ A_lo
    omega

end PEqualNP.Outside.L_lib_1510_aux

theorem PEqualNP.Outside.L_lib_1510 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let opt := fun {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (C : Finset (Fin N)) =>
  cover G C ∧ ∀ B, cover G B → C.sum w ≤ B.sum w
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
∀ (m q d : Nat),
let V := Fin m × Fin (2*q)
let target := fun (X : Finset V) => ∀ i : Fin m, (Finset.univ.filter (fun j : Fin (2*q) => (i,j) ∈ X)).card=q
let sig := fun {N : Nat} (p : V → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i : V => p i ∈ C)
let host := fun (one : Bool) => ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
  (p : V → Fin N) (D S : Finset (Fin N)), D.card ≤ d ∧ bip G D S ∧ (∀ e ∈ G, e.1<e.2) ∧
  (∀ X, target X ↔ ∃ C, opt G w C ∧ sig p C=X) ∧
  (one=true → Function.Injective p ∧ (∀ v, 0<w v) ∧
    ∀ B C, opt G w B → opt G w C → sig p B=sig p C → B=C)
let B := q.choose (q/2)
(host false → B^m ≤ 2^d) ∧ ((2*m*q+1)*B^m ≤ 2^d → host false) := by
  classical
  intro cover opt bip view m q d V target sig host B
  constructor
  · rintro ⟨N, G, w, p, D, S, hD, hbip, _, hsurj, _⟩
    have hbip' : PEqualNP.Outside.L_lib_1510_aux.bip G D S := fun e he h1 h2 => hbip e he h1 h2
    have hsurj' : ∀ X : Finset (Fin m × Fin (2 * q)),
        PEqualNP.Outside.L_lib_1510_aux.target X ↔
          ∃ C, PEqualNP.Outside.L_lib_1510_aux.opt G w C ∧ PEqualNP.Outside.L_lib_1510_aux.sig p C = X := by
      intro X
      have ht_eq : PEqualNP.Outside.L_lib_1510_aux.target X ↔ target X := by
        dsimp only [PEqualNP.Outside.L_lib_1510_aux.target, target]
        refine forall_congr' fun i => iff_of_eq (congrArg (· = q) (congrArg Finset.card ?_))
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsig_eq : ∀ C, PEqualNP.Outside.L_lib_1510_aux.sig p C = sig p C := fun C => by
        ext v; simp [PEqualNP.Outside.L_lib_1510_aux.sig, sig]
      rw [ht_eq, hsurj X]
      exact exists_congr fun C => and_congr Iff.rfl (by rw [hsig_eq C])
    exact PEqualNP.Outside.L_lib_1510_aux.dir1_bound N G w p D S hD hbip' hsurj'
  · intro hbound
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨0, ∅, fun _ => 0, fun x => x.2.elim0, ∅, ∅, by simp, fun _ he => by simp at he, fun _ he => by simp at he, ?_, fun h => by cases h⟩
      intro X
      constructor
      · intro _
        refine ⟨∅, ⟨fun _ he => by simp at he, fun _ _ => Nat.zero_le _⟩, ?_⟩
        ext ⟨i, j⟩; exact j.elim0
      · rintro ⟨_, _, rfl⟩ i
        apply Finset.card_eq_zero.mpr
        ext j; exact j.elim0
    · by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, ∅, fun _ => 0, fun x => x.1.elim0, ∅, ∅, by simp, fun _ he => by simp at he, fun _ he => by simp at he, ?_, fun h => by cases h⟩
        intro X
        constructor
        · intro _
          refine ⟨∅, ⟨fun _ he => by simp at he, fun _ _ => Nat.zero_le _⟩, ?_⟩
          ext ⟨i, j⟩; exact i.elim0
        · rintro ⟨_, _, rfl⟩ i; exact i.elim0
      · have hm : 0 < m := Nat.pos_of_ne_zero hm0
        have hq : 0 < q := Nat.pos_of_ne_zero hq0
        obtain ⟨N, G, w, p, D, S, hD, hbip, hlt, hsurj⟩ :=
          PEqualNP.Outside.L_lib_1510_aux.dir2_construct hm hq hbound
        have hbip' : bip G D S := fun e he h1 h2 => hbip e he h1 h2
        have hsurj' : ∀ X : Finset V, target X ↔ ∃ C, opt G w C ∧ sig p C = X := by
          intro X
          have ht_eq : target X ↔ PEqualNP.Outside.L_lib_1510_aux.target X := by
            dsimp only [PEqualNP.Outside.L_lib_1510_aux.target, target]
            refine forall_congr' fun i => iff_of_eq (congrArg (· = q) (congrArg Finset.card ?_))
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsig_eq : ∀ C, sig p C = PEqualNP.Outside.L_lib_1510_aux.sig p C := fun C => by
            ext v; simp [PEqualNP.Outside.L_lib_1510_aux.sig, sig]
          rw [ht_eq, hsurj X]
          exact exists_congr fun C => and_congr Iff.rfl (by rw [hsig_eq C])
        exact ⟨N, G, w, p, D, S, hD, hbip', hlt, hsurj', fun h => by cases h⟩
